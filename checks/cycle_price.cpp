// Theorem 5 for all tournaments: L*C(T) >= L*C^* + sum over the directed 3-cycles a->b->d->a of
//   cb_ab l_d (l_a+l_b) + cb_bd l_a (l_b+l_d) + cb_da l_b (l_d+l_a),   cb_xy = (c_xy+c_yx)/2, c >= 0, l >= 0
// Usage: cycle_price n instances seed symmetric(0 or 1)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 R; int rnd(int a,int b){return a+R()%(b-a+1);}
int main(int ac,char**v){int n=atoi(v[1]),instances=atoi(v[2]);R.seed(atoi(v[3]));int sym=atoi(v[4]);int P=n*(n-1)/2;
 vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});
 ll bad=0,equal=0,total=0;
 for(int it=0;it<instances;it++){
  vector<vector<ll>> c(n,vector<ll>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)c[i][j]=rnd(0,2)?rnd(1,9):0;
  if(sym)for(int i=0;i<n;i++)for(int j=0;j<i;j++)c[i][j]=c[j][i];
  vector<ll> l(n);ll L=0;for(auto&x:l){x=rnd(0,4)?rnd(1,9):0;L+=x;} if(!L){l[0]=1;L=1;}
  // 2*C(T) = sum_v l_v ( f(N+(v)) + f(N+[v]) ), f(S) = cost of all pairs (outside of S, S)
  vector<ll> f(1<<n,0);for(int S=0;S<(1<<n);S++)for(int i=0;i<n;i++)if(!(S>>i&1))for(int j=0;j<n;j++)if(S>>j&1)f[S]+=c[i][j];
  vector<ll> D(1<<n,LLONG_MAX/4);D[0]=0;for(int S=1;S<(1<<n);S++)for(int k=0;k<n;k++)if(S>>k&1){int U=S^(1<<k);D[S]=min(D[S],D[U]+l[k]*(f[U]+f[S]));}
  ll O=D[(1<<n)-1];
  for(ll m=0;m<(1ll<<P);m++){vector<int>N(n,0);for(int t=0;t<P;t++){int i=E[t].first,j=E[t].second;if(m>>t&1)N[i]|=1<<j;else N[j]|=1<<i;}
   ll K=0;for(int k=0;k<n;k++)K+=l[k]*(f[N[k]]+f[N[k]|1<<k]);
   ll S=0;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(N[a]>>b&1)for(int d=0;d<n;d++)if((N[b]>>d&1)&&(N[d]>>a&1)&&a<b&&a<d){
     // directed 3-cycle a->b->d->a, with g(x,y) = 2*cb_xy
     auto g=[&](int x,int y){return c[x][y]+c[y][x];};
     S+=g(a,b)*l[d]*(l[a]+l[b])+g(b,d)*l[a]*(l[b]+l[d])+g(d,a)*l[b]*(l[d]+l[a]);}
   // K = 2*C(T), O = 2*C^*, S = 2*(sum over the 3-cycles)
   total++; if(L*K<L*O+S)bad++; else if(L*K==L*O+S)equal++;
  }}
 printf("n=%d symmetric=%d: %lld tournaments, violations %lld, equality %lld\n",n,sym,total,bad,equal);}
