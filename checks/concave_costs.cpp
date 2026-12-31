// Compares the minimum of sum_v psi_v(f(N+(v))) + chi_v(f(N+[v])) over all tournaments with the minimum over all linear orders,
// for random submodular functions f and random functions psi_v, chi_v. Usage: ./concave_costs n instances seed
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
int main(int argc, char** argv) {
  const int n = atoi(argv[1]), instances = atoi(argv[2]);
  mt19937_64 rng(atoi(argv[3]));
  uniform_real_distribution<double> U(0, 1);
  const int pairs = n * (n - 1) / 2, sets = 1 << n;
  vector<int> order(n);
  for (int mode = 0; mode < 3; mode++) {  // 0: concave and nondecreasing, 1: nondecreasing, 2: concave
    int exceptions = 0;
    for (int t = 0; t < instances; t++) {
      // submodular function: weighted coverage, a cut function and an additive function with both signs
      vector<double> f(sets, 0.0);
      const int m = 1 + rng() % 6;
      for (int j = 0; j < m; j++) {
        const int s = 1 + rng() % (sets - 1);
        const double w = floor(1 + 9 * U(rng));
        for (int A = 0; A < sets; A++) if (A & s) f[A] += w;
      }
      const int cuts = rng() % 6;
      for (int j = 0; j < cuts; j++) {
        const int u = rng() % n, v = rng() % n;
        const double w = floor(1 + 9 * U(rng));
        if (u != v) for (int A = 0; A < sets; A++) if ((A >> u & 1) != (A >> v & 1)) f[A] += w;
      }
      for (int v = 0; v < n; v++) {
        const double w = floor(-4 + 9 * U(rng));
        for (int A = 0; A < sets; A++) if (A >> v & 1) f[A] += w;
      }
      const double lo = *min_element(f.begin(), f.end()), hi = *max_element(f.begin(), f.end());
      // the cost of an element v with successors A: psi_v(f(A)) + chi_v(f(A + v))
      vector<vector<double>> cost(n, vector<double>(sets, 0.0));
      for (int v = 0; v < n; v++) for (int part = 0; part < 2; part++) {
        const double cap = floor(lo + (hi - lo) * U(rng)), a = floor(4 * U(rng)), b = floor(4 * U(rng));
        for (int A = 0; A < sets; A++) {
          const double x = f[part ? A | 1 << v : A];
          cost[v][A] += mode == 0 ? a * min(x, cap) + b * x : mode == 1 ? a * (x >= cap) + b * (x > cap) : a * min(x, cap) - b * x;
        }
      }
      double best_t = 1e100, best_o = 1e100;
      vector<int> out(n);
      for (long c = 0; c < (1L << pairs); c++) {
        fill(out.begin(), out.end(), 0);
        int k = 0;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++, k++) if (c >> k & 1) out[i] |= 1 << j; else out[j] |= 1 << i;
        double s = 0;
        for (int v = 0; v < n; v++) s += cost[v][out[v]];
        best_t = min(best_t, s);
      }
      for (int i = 0; i < n; i++) order[i] = i;
      do {
        double s = 0;
        int after = 0;
        for (int i = n - 1; i >= 0; i--) { s += cost[order[i]][after]; after |= 1 << order[i]; }
        best_o = min(best_o, s);
      } while (next_permutation(order.begin(), order.end()));
      if (best_t < best_o - 1e-9) exceptions++;
    }
    const char* name[3] = {"concave and nondecreasing", "nondecreasing (steps)", "concave"};
    printf("n = %d, %-27s %5d instances, %4d exceptions\n", n, name[mode], instances, exceptions);
  }
}
