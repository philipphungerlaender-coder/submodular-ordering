# Checks the statements of the paper literally with exact fractions on random instances (n = 3 to 6).
# Usage: python3 check_statements.py [seed]      (a few seconds, only the standard library)
import itertools, random, sys
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def tournament(n):
    T=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): T[i][j]=random.randint(0,1); T[j][i]=1-T[i][j]
    return T
def all_tournaments(n):
    P=list(itertools.combinations(range(n),2))
    for bits in range(1<<len(P)):
        T=[[0]*n for _ in range(n)]
        for t,(i,j) in enumerate(P): T[i][j]=bits>>t&1; T[j][i]=1-T[i][j]
        yield T
def order(P): n=len(P); pos={v:i for i,v in enumerate(P)}; return [[int(pos[i]<pos[j]) if i!=j else 0 for j in range(n)] for i in range(n)]
def out(T,v,closed=False): return frozenset([u for u in range(len(T)) if T[v][u]]+([v] if closed else []))
def into(T,v): return frozenset(u for u in range(len(T)) if T[u][v])
def pivot_step(T,p):
    n=len(T); V=into(T,p); H=out(T,p); S=[r[:] for r in T]
    for a in V:
        for b in H: S[a][b]=1; S[b][a]=0
    return S
def submod(n):   # sum of a directed cut, a rank over F2, min(k,|A∩M|), a covering function and an additive function
    c=[[random.randint(0,3) if i!=j else 0 for j in range(n)] for i in range(n)]; vec=[random.randrange(1,16) for _ in range(n)]; add=[random.randint(-6,6) for _ in range(n)]
    M=frozenset(i for i in range(n) if random.random()<.6); k=random.randint(1,3); nb=[frozenset(j for j in range(n) if random.random()<.4) for _ in range(n)]; g=[random.randint(0,3) for _ in range(4)]
    def rank(A):
        B=[]
        for v in A:
            x=vec[v]
            for b in B: x=min(x,x^b)
            if x: B.append(x)
        return len(B)
    def f(A): return g[0]*sum(c[u][v] for v in A for u in range(n) if u not in A)+g[1]*rank(A)+g[2]*min(k,len(A&M))+g[3]*len(A.union(*[nb[v] for v in A]) if A else A)+sum(add[v] for v in A)
    return {A:f(A) for r in range(n+1) for A in map(frozenset,itertools.combinations(range(n),r))}
def C(T,c,l):
    n=len(T); s=F(0)
    for u in range(n):
        for v in range(n):
            if u!=v and T[u][v]: s+=F(c[u][v]*(l[u]+l[v]),2)
    return s+sum(l[z]*c[u][v] for z in range(n) for u in range(n) for v in range(n) if u!=v and T[u][z] and T[z][v])
def layout(P,c,l):
    s=F(0); x={}; p=F(0)
    for v in P: x[v]=p+F(l[v],2); p+=l[v]
    return sum(c[P[i]][P[j]]*(x[P[j]]-x[P[i]]) for i in range(len(P)) for j in range(i+1,len(P)))
def outcomes(T,E,l):   # all orders that weighted Quicksort can produce, with their probabilities
    if len(E)<=1: return {tuple(E):F(1)}
    W=sum(l[v] for v in E); R={}
    for p in E:
        q=F(l[p],W) if W else F(int(p==E[0]))
        if q==0: continue
        for a,x in outcomes(T,[u for u in E if u!=p and T[u][p]],l).items():
            for b,y in outcomes(T,[u for u in E if u!=p and T[p][u]],l).items(): k=a+(p,)+b; R[k]=R.get(k,0)+q*x*y
    return R
count={}
def ok(name,b):
    count[name]=count.get(name,0)+1
    if not b: print('ERROR in',name); sys.exit(1)
for it in range(300):
    n=random.randint(4,6); T=tournament(n); w=[random.choice([0,1,2,3,5]) for _ in range(n)]; f=submod(n); W=sum(w)
    ok('f submodular',all(f[A|B]+f[A&B]<=f[A]+f[B] for A in f for B in f))
    for closed in (False,True):
        M=[out(T,v,closed) for v in range(n)]; phi=lambda S: sum(w[v]*f[out(S,v,closed)] for v in range(n))
        for p in range(n):
            S=pivot_step(T,p)
            for q in range(n):
                if q==p: ok('(4) pivot',out(S,p,closed)==M[p])
                else: ok('(4)',out(S,q,closed)==(M[q]|M[p] if T[q][p] else M[q]&M[p]))
        d=lambda u,v:f[M[u]]+f[M[v]]-f[M[u]|M[v]]-f[M[u]&M[v]]
        ok('Lemma 3',sum(w[p]*phi(pivot_step(T,p)) for p in range(n))==W*phi(T)-sum(w[u]*w[v]*d(u,v) for u in range(n) for v in range(n) if T[u][v]))
        E=outcomes(T,list(range(n)),w); ok('distribution',sum(E.values())==1)
        ok('Theorem 1',sum(q*phi(order(P)) for P,q in E.items())<=phi(T))
    # layout, costs that depend on the direction
    c=[[random.choice([0,0,1,2,5]) if i!=j else 0 for j in range(n)] for i in range(n)]; l=[random.choice([0,1,2,3,7]) for _ in range(n)]
    P=list(range(n)); random.shuffle(P); ok('(5) cost of a layout',C(order(P),c,l)==layout(P,c,l))
    cut=lambda A: sum(c[u][v] for v in A for u in range(n) if u not in A)
    ok('C = half of the sum',C(T,c,l)==F(1,2)*sum(l[z]*(cut(out(T,z))+cut(out(T,z,True))) for z in range(n)))
    A=frozenset(i for i in range(n) if random.random()<.5); B=frozenset(i for i in range(n) if random.random()<.5)
    ok('(6)',cut(A)+cut(B)-cut(A|B)-cut(A&B)==sum(c[u][v]+c[v][u] for u in A-B for v in B-A))
    s=[[c[min(i,j)][max(i,j)] for j in range(n)] for i in range(n)]; y=[[0 if i==j else 2*T[i][j]-1 for j in range(n)] for i in range(n)]
    ok('(7)',C(T,s,l)==F(sum(l)*sum(s[i][j] for i in range(n) for j in range(i)),2)+F(1,2)*sum(s[u][v]*l[z]*y[u][z]*y[z][v] for u in range(n) for v in range(u) for z in range(n) if z not in(u,v)))
    tr=all(not(T[i][j] and T[j][k] and T[k][i]) for i,j,k in itertools.permutations(range(n),3))
    ok('(8)',tr==all(y[u][v]*y[v][z]+y[v][z]*y[z][u]+y[z][u]*y[u][v]==-1 for u,v,z in itertools.permutations(range(n),3)))
    # Proposition 6
    free=[(u,v) for u in range(n) for v in range(n) if T[u][v] and not any(T[v][z] and T[z][u] for z in range(n))]
    for P in outcomes(T,list(range(n)),w): ok('Proposition 6',all(P.index(u)<P.index(v) for u,v in free))
for it in range(25):
    n=random.choice([3,4,5,5]); sym=it%2; c=[[random.choice([0,1,2,5]) if i!=j else 0 for j in range(n)] for i in range(n)]
    if sym: c=[[c[min(i,j)][max(i,j)] for j in range(n)] for i in range(n)]
    l=[random.choice([0,1,2,3]) for _ in range(n)]; l[0]=1; L=sum(l); Cs=min(layout(P,c,l) for P in itertools.permutations(range(n))); b=lambda u,v:F(c[u][v]+c[v][u],2); m=None
    for T in all_tournaments(n):
        K=C(T,c,l); m=K if m is None else min(m,K); pr=F(0)
        for u,v,z in itertools.permutations(range(n),3):
            if u<v and u<z and T[u][v] and T[v][z] and T[z][u]: pr+=b(u,v)*l[z]*(l[u]+l[v])+b(v,z)*l[u]*(l[v]+l[z])+b(z,u)*l[v]*(l[z]+l[u])
        ok('Theorem 5 (all tournaments)',K>=Cs+pr/L)
    ok('Theorem 4 (minimum)',m==Cs)
    # prescribed pairs: 3-cycle constraints only for triples that contain a pair in Q
    P=list(range(n)); random.shuffle(P); Q=[(P[i],P[j]) for i in range(n) for j in range(i+1,n) if random.random()<.35]
    a=min(layout(R,c,l) for R in itertools.permutations(range(n)) if all(R.index(u)<R.index(v) for u,v in Q))
    e=min(C(T,c,l) for T in all_tournaments(n) if all(T[u][v] for u,v in Q) and not any(T[v][z] and T[z][u] for u,v in Q for z in range(n)))
    ok('prescribed pairs',a==e)
# examples in Section 4
for it in range(60):
    n=5; G=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): G[i][j]=G[j][i]=random.randint(0,1)
    M=[frozenset(A) for r in range(n+1) for A in itertools.combinations(range(n),r)]
    sc={A:sum(1 for u in range(n) if u not in A and any(G[u][v] for v in A)) for A in M}; ok('SumCut submodular',all(sc[A|B]+sc[A&B]<=sc[A]+sc[B] for A in M for B in M))
    H=[frozenset(random.sample(range(n),random.randint(2,4))) for _ in range(5)]; hc={A:sum(1 for e in H if e&A and e-A) for A in M}; ok('hypergraph submodular',all(hc[A|B]+hc[A&B]<=hc[A]+hc[B] for A in M for B in M))
    P=list(range(n)); random.shuffle(P); pos={v:i for i,v in enumerate(P)}
    ok('hypergraph, sum of the spans',sum(hc[out(order(P),v)] for v in range(n))==sum(max(pos[v] for v in e)-min(pos[v] for v in e) for e in H))
    ok('linear arrangement',sum(sum(G[u][v] for v in A for u in range(n) if u not in A) for A in (out(order(P),v) for v in range(n)))==sum(abs(pos[u]-pos[v]) for u in range(n) for v in range(u) if G[u][v]))
    w=[random.randint(1,5) for _ in range(n)]; g=[random.randint(1,5) for _ in range(n)]; t=0; z=0
    for v in P: t+=w[v]; z+=g[v]*t
    ok('scheduling, additive case',z==sum(w[v]*sum(g[u] for u in out(order(P),v,True)) for v in range(n)))
D=[[0,1,0],[0,0,1],[1,0,0]]; neg=[[0 if i==j else -1 for j in range(3)] for i in range(3)]
ok('Limits, example 1',C(D,neg,[1]*3)==-6 and all(layout(P,neg,[1]*3)==-4 for P in itertools.permutations(range(3))))
ok('Limits, example 2',min(sum(1 for i in range(3) for j in range(i+1,3) if D[P[j]][P[i]]) for P in itertools.permutations(range(3)))==1)
ok('Limits, example 3',max(len(out(D,v)) for v in range(3))==1)
for k,v in count.items(): print(f'{k}: {v} samples, no exception')
