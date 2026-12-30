// Single-row facility layout as an unconstrained quadratic problem: tabu search that changes one of the C(n,2) variables in
// each step, compared with the optimal value over all orders (dynamic programming over subsets, 2^n states).
// Usage: tabu_search n instances seconds_per_instance seed.   Lengths 1..9, symmetric costs 0..9, integers (twice the cost).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef chrono::steady_clock Clock;
int n; int c[32][32], l[32];
ll dp(){ size_t N=(size_t)1<<n; vector<int> cut(N,0); vector<ll> D(N,LLONG_MAX); 
  for(size_t S=1;S<N;S++){ int k=__builtin_ctzll(S); size_t U=S&(S-1); int d=0; for(int j=0;j<n;j++) if(j!=k) d+= (U>>j&1)? -c[k][j]: c[k][j]; cut[S]=cut[U]+d; }
  D[0]=0; for(size_t S=1;S<N;S++){ ll b=LLONG_MAX; for(size_t R=S;R;R&=R-1){ int k=__builtin_ctzll(R); size_t U=S^((size_t)1<<k); b=min(b,D[U]+(ll)l[k]*(cut[U]+cut[S])); } D[S]=b; }
  return D[N-1]; }                                  // twice the cost
ll value(const vector<vector<int>>&y){ ll s=0; for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j&&y[i][j]>0){ s+=(ll)c[i][j]*(l[i]+l[j]); }
  for(int k=0;k<n;k++) for(int i=0;i<n;i++) if(i!=k&&y[i][k]>0) for(int j=0;j<n;j++) if(j!=k&&j!=i&&y[k][j]>0) s+=2LL*l[k]*c[i][j]; return s; }
int main(int argc,char**argv){ n=atoi(argv[1]); int inst=atoi(argv[2]); double lim=atof(argv[3]); mt19937_64 rng(atoi(argv[4]));
  int found=0; double tmax=0,tsum=0; int nontrans=0;
  for(int it=0;it<inst;it++){ for(int i=0;i<n;i++){ l[i]=1+rng()%9; c[i][i]=0; for(int j=0;j<i;j++) c[i][j]=c[j][i]=rng()%10; }
    ll opt=dp(); int m=n*(n-1)/2; ll best=LLONG_MAX; double t=-1; ll steps=0; int starts=0; bool trans=true; auto t0=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-t0).count();};
    while(elapsed()<lim && best>opt){ starts++; vector<vector<int>> y(n,vector<int>(n,0)); for(int i=0;i<n;i++) for(int j=0;j<i;j++){ y[i][j]=rng()&1?1:-1; y[j][i]=-y[i][j]; }
      vector<vector<ll>> G(n,vector<ll>(n,0)); for(int a=0;a<n;a++) for(int b=0;b<n;b++) if(a!=b) for(int v=0;v<n;v++) if(v!=a&&v!=b) G[a][b]+=(ll)c[a][v]*l[b]*y[b][v]-(ll)c[b][v]*l[a]*y[a][v];
      ll cur=value(y); vector<vector<ll>> tabu(n,vector<ll>(n,0)); ll local=cur; ll since=0;
      for(ll s=1; since<200LL*m && best>opt; s++){ since++; steps++; if((s&1023)==0 && elapsed()>lim) break;
        ll bd=LLONG_MAX; int ba=-1,bb=-1,cnt=0; for(int a=0;a<n;a++) for(int b=0;b<a;b++){ ll d=-2*y[a][b]*G[a][b]; if(tabu[a][b]>s && cur+d>=best) continue; if(d<bd){bd=d;ba=a;bb=b;cnt=1;} else if(d==bd && rng()%++cnt==0){ba=a;bb=b;} }
        if(ba<0) continue; int a=ba,b=bb; int dy=-2*y[a][b]; y[a][b]=-y[a][b]; y[b][a]=-y[a][b]; cur+=bd; tabu[a][b]=s+m/20+rng()%10;
        for(int v=0;v<n;v++) if(v!=a&&v!=b){ G[v][a]+=(ll)c[v][b]*l[a]*dy; G[a][v]=-G[v][a]; G[v][b]-=(ll)c[v][a]*l[b]*dy; G[b][v]=-G[v][b]; }
        if(cur<local){local=cur;since=0;} if(cur<best){ best=cur; t=elapsed(); if(value(y)!=cur){puts("internal error");return 1;} trans=true; for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) if(i!=j&&j!=k&&i!=k&&y[i][j]>0&&y[j][k]>0&&y[k][i]>0) trans=false; } } }
    if(best<opt){ puts("CONTRADICTION: a tournament is better than every order"); return 1; }
    bool ok=best==opt; found+=ok; if(ok){tmax=max(tmax,t);tsum+=t;} nontrans+=!trans;
    printf("n=%d instance %d: optimum %.1f, tabu search %.1f %s after %.3f s, %lld changes, %d starts, result %s\n",n,it,opt/2.0,best/2.0,ok?"=":">",t,steps,starts,trans?"transitive":"with a 3-cycle"); fflush(stdout); }
  printf("n=%d (%d variables): %d of %d optimal, %.3f s on average, at most %.3f s, %d results with a 3-cycle\n",n,n*(n-1)/2,found,inst,tsum/max(1,found),tmax,nontrans); }
