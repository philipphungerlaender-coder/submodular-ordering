// Minimum over all tournaments against the minimum over all linear orders, for the cost sum_k w_k (f(N+(k)) + g(N+[k])).
// Usage: all_tournaments n mode instances seed
// mode 0: f, g random submodular functions (sums of cut functions, directed cut functions, rank functions over F_2, min(k,|S cap A|), additive)
// mode 1: single-row facility layout with costs c >= 0
// mode 2: control, layout with some negative costs (here tournaments can be better)
// mode 3: control, a different submodular function f_k for every element (here tournaments can be better)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 R;
int n; int rnd(int a,int b){return a+R()%(b-a+1);}
vector<ll> subm(){ // random submodular function on 2^n (not monotone)
  vector<ll> f(1<<n,0); int parts=rnd(1,4);
  for(int t=0;t<parts;t++){int a=rnd(0,4);
    if(a==0){ // weighted cut
      vector<vector<int>> c(n,vector<int>(n,0)); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c[i][j]=rnd(0,2)?rnd(0,6):0;
      for(int S=0;S<(1<<n);S++)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(((S>>i)^(S>>j))&1)f[S]+=c[i][j];}
    else if(a==1){ // directed cut
      for(int r=0;r<n*2;r++){int i=rnd(0,n-1),j=rnd(0,n-1),w=rnd(0,5); if(i!=j)for(int S=0;S<(1<<n);S++)if((S>>i&1)&&!(S>>j&1))f[S]+=w;}}
    else if(a==2){ // min(k,|S cap A|), weighted
      for(int r=0;r<3;r++){int A=rnd(0,(1<<n)-1),k=rnd(1,3),w=rnd(1,6);for(int S=0;S<(1<<n);S++)f[S]+=w*min(k,__builtin_popcount(S&A));}}
    else if(a==3){ // rank over F_2
      vector<int> v(n);for(auto&x:v)x=rnd(0,15);int w=rnd(1,6);
      for(int S=0;S<(1<<n);S++){vector<int> b;int r=0;for(int i=0;i<n;i++)if(S>>i&1){int x=v[i];for(int y:b)x=min(x,x^y);if(x){b.push_back(x);r++;}}f[S]+=w*r;}}
    else { // additive, also negative
      vector<int> v(n);for(auto&x:v)x=rnd(-9,9);for(int S=0;S<(1<<n);S++)for(int i=0;i<n;i++)if(S>>i&1)f[S]+=v[i];}
  } return f;}
int main(int c,char**v){n=atoi(v[1]);int mode=atoi(v[2]),instances=atoi(v[3]);R.seed(atoi(v[4]));
 int P=n*(n-1)/2;vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});
 vector<int> perm(n);int better=0;
 for(int it=0;it<instances;it++){
  vector<ll> w(n);for(auto&x:w)x=rnd(0,3)?rnd(1,9):0; if(accumulate(w.begin(),w.end(),0ll)==0)w[0]=1;
  vector<vector<ll>> K(n,vector<ll>(1<<n,0)); // costs K[k][N+(k)]
  if(mode==0){auto f=subm(),g=subm();for(int k=0;k<n;k++)for(int S=0;S<(1<<n);S++)if(!(S>>k&1))K[k][S]=w[k]*(f[S]+g[S|1<<k]);}
  else if(mode==3){for(int k=0;k<n;k++){auto f=subm();for(int S=0;S<(1<<n);S++)if(!(S>>k&1))K[k][S]=f[S];}}
  else{vector<vector<ll>> C(n,vector<ll>(n,0));for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)C[i][j]=C[j][i]=mode==2?rnd(-6,9):(rnd(0,2)?rnd(1,9):0);
   for(int k=0;k<n;k++)for(int S=0;S<(1<<n);S++)if(!(S>>k&1)){ll s=0;for(int i=0;i<n;i++)if(i!=k&&!(S>>i&1))for(int j=0;j<n;j++)if(S>>j&1)s+=C[i][j];K[k][S]=w[k]*s;}}
  // orders: dynamic programming over the set of the later elements
  vector<ll> D(1<<n,LLONG_MAX/4);D[0]=0;for(int S=1;S<(1<<n);S++)for(int k=0;k<n;k++)if(S>>k&1)D[S]=min(D[S],D[S^(1<<k)]+K[k][S^(1<<k)]);
  ll mo=D[(1<<n)-1],mt=LLONG_MAX;
  // tournaments: Gray code
  vector<int> N(n,0);for(auto&e:E)N[e.second]|=1<<e.first; ll s=0;for(int k=0;k<n;k++)s+=K[k][N[k]]; mt=s;
  for(ll m=1;m<(1ll<<P);m++){auto e=E[__builtin_ctzll(m)];int i=e.first,j=e.second;s-=K[i][N[i]]+K[j][N[j]];N[i]^=1<<j;N[j]^=1<<i;s+=K[i][N[i]]+K[j][N[j]];if(s<mt)mt=s;}
  if(mt<mo)better++;
 }
 printf("n=%d mode %d: %d instances, a tournament is better than every order: %d\n",n,mode,instances,better);}
