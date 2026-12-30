# Table 1: semidefinite relaxation of the max-cut problem (7) without and with the 3-cycle equations (8), random instances.
# The optimal value comes from dynamic programming over all subsets. The solver works with floating point numbers.
# Usage: python3 sdp_bounds.py instances n1,n2,...      (needs numpy, scipy and clarabel)
import numpy as np, clarabel, itertools, sys, time
from scipy import sparse
def cost(P,c,l):   # P linear order
    s=0.0; n=len(P); pos=np.cumsum([l[v] for v in P]); z={v:pos[i]-l[v]/2 for i,v in enumerate(P)}
    return sum(c[i][j]*abs(z[i]-z[j]) for i in range(n) for j in range(i+1,n))
def opt(c,l):
    n=len(l); N=1<<n; cut=np.zeros(N)
    for S in range(N):
        a=[i for i in range(n) if S>>i&1]; b=[i for i in range(n) if not S>>i&1]
        cut[S]=sum(c[i][j] for i in a for j in b)
    D=np.full(N,1e18); D[0]=0
    for S in range(1,N):
        for k in range(n):
            if S>>k&1: U=S^(1<<k); D[S]=min(D[S],D[U]+l[k]*(cut[U]+cut[S])/2)
    return D[N-1]
def model(c,l):
    n=len(l); idx={p:i for i,p in enumerate(itertools.combinations(range(n),2))}; m=len(idx)
    def e(i,j): return (idx[(i,j)],1.0) if i<j else (idx[(j,i)],-1.0)
    Q=np.zeros((m,m)); K=sum(l)*sum(c[i][j] for i,j in idx)/2
    for (i,j) in idx:
        for k in range(n):
            if k in (i,j): continue
            a,s=e(i,k); b,t=e(k,j); w=l[k]*c[i][j]*s*t/2     # C = K + sum w * y_a y_b
            Q[a,b]+=w/2; Q[b,a]+=w/2
    return K,Q,idx,e
def sdp(Q,eqs,ineqs=()):
    m=len(Q); r2=np.sqrt(2); tri={}; cnt=0
    for j in range(m):
        for i in range(j+1): tri[(i,j)]=cnt; cnt+=1
    q=np.zeros(cnt)
    for (i,j),t in tri.items(): q[t]=Q[i,j]*(1 if i==j else r2)
    rows=[];cols=[];vals=[];b=[];r=0
    for i in range(m): rows.append(r);cols.append(tri[(i,i)]);vals.append(1.0);b.append(1.0);r+=1
    for terms,rhs in eqs:
        for (i,j),v in terms: i,j=min(i,j),max(i,j); rows.append(r);cols.append(tri[(i,j)]);vals.append(v/r2)
        b.append(rhs);r+=1
    neq=r
    for terms,rhs in ineqs:      # terms <= rhs
        for (i,j),v in terms: i,j=min(i,j),max(i,j); rows.append(r);cols.append(tri[(i,j)]);vals.append(v/r2)
        b.append(rhs);r+=1
    nin=r-neq
    for t in range(cnt): rows.append(r+t);cols.append(t);vals.append(-1.0);b.append(0.0)
    A=sparse.csc_matrix((vals,(rows,cols)),shape=(r+cnt,cnt)); cones=[clarabel.ZeroConeT(neq)]
    if nin: cones.append(clarabel.NonnegativeConeT(nin))
    cones.append(clarabel.PSDTriangleConeT(m)); st=clarabel.DefaultSettings(); st.verbose=False
    s=clarabel.DefaultSolver(sparse.csc_matrix((cnt,cnt)),q,A,np.array(b),cones,st).solve()
    X=np.zeros((m,m))
    for (i,j),t in tri.items(): X[i,j]=X[j,i]=s.x[t]/(1 if i==j else r2)
    return s.obj_val,X,str(s.status)
def quicksort(T,l,rng,E=None):   # T[u][v]=1: u before v
    n=len(T); E=list(range(n)) if E is None else E
    if len(E)<=1: return E
    w=np.array([l[v] for v in E],float); p=E[rng.choice(len(E),p=w/w.sum())]
    return quicksort(T,l,rng,[u for u in E if u!=p and T[u][p]])+[p]+quicksort(T,l,rng,[u for u in E if u!=p and T[p][u]])
if __name__=='__main__':
    rng=np.random.default_rng(1)
    for n in map(int,sys.argv[2].split(',')):
        gap0=[];gap1=[];best=[];viol=[];before=[];after=[];t0=time.time()
        for it in range(int(sys.argv[1])):
            l=rng.integers(1,10,n).tolist(); c=np.triu(rng.integers(0,10,(n,n)),1); c=(c+c.T).tolist()
            K,Q,idx,e=model(c,l); O=opt(c,l); eq=[]
            for i,j,k in itertools.combinations(range(n),3):
                a,b_,d=idx[(i,j)],idx[(j,k)],idx[(i,k)]; eq.append(([((a,b_),1.0),((a,d),-1.0),((b_,d),-1.0)],-1.0))
            v0,X0,s0=sdp(Q,[]); v1,X1,s1=sdp(Q,eq); assert s0==s1=='Solved',(s0,s1)
            gap0.append(100*(O-(K+v0))/O); gap1.append(100*(O-(K+v1))/O)
            w,V=np.linalg.eigh(X0); G=V*np.sqrt(np.maximum(w,0)); B=1e18
            for r in range(100):
                y=np.sign(G@rng.standard_normal(len(w))); T=np.zeros((n,n),int)
                for (i,j),t in idx.items(): T[i][j]=y[t]>0; T[j][i]=y[t]<=0
                kv=K+y@Q@y; P=quicksort(T,l,rng); kn=cost(P,c,l); dk=sum(1 for i,j,k in itertools.combinations(range(n),3) if T[i][j]==T[j][k]==T[k][i])
                viol.append(dk>0); before.append(kv/O); after.append(kn/O); B=min(B,kn)
            best.append(B/O)
        print(f'n={n} pairs={n*(n-1)//2}: gap of the max-cut SDP {np.mean(gap0):.2f} %, with the 3-cycle equations {np.mean(gap1):.3f} %; hyperplane rounding: {100*np.mean(viol):.0f} % not transitive, cost/optimum before Quicksort {np.mean(before):.4f}, after {np.mean(after):.4f}, best of 100 {np.mean(best):.5f}; {time.time()-t0:.0f} s',flush=True)
