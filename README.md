# Ordering problems with submodular costs need no transitivity constraints

[![Lean proof](https://github.com/philipphungerlaender-coder/submodular-ordering/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/submodular-ordering/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25809037.svg)](https://doi.org/10.5281/zenodo.25809037)

**Status: proved.** The theorems on this page have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly the statements in [`Challenge.lean`](Challenge.lean).

Many ordering problems have a model with one binary variable for every pair of elements. In this model, 3-cycle constraints make sure that the variables describe a linear order. Without them, the feasible solutions are all tournaments: exactly one of u → v and v → u holds for any two elements, but cycles are allowed.

## Results

For an element v let N⁺(v) be the set of all elements that v beats. In a linear order these are the elements after v.

**Orders are at least as good as tournaments.** Let the weights w(v) be nonnegative. For every tournament T on a finite set there is a probability distribution on the linear orders, which depends only on T and w, such that a random order π satisfies

> E Σ w(v) f(N⁺_π(v)) ≤ Σ w(v) f(N⁺_T(v))

for every submodular function f on the subsets, and the same holds for the sets N⁺[v] = N⁺(v) ∪ {v}. So the minimum of such a cost over all tournaments is attained by a linear order, and the 3-cycle constraints can be omitted.

Two special cases were known before. For additive functions f, this is a result about scheduling on a single machine (Queyranne and Schulz 1994; with precedence constraints: Ambühl and Mastrolilli 2009). For the minimum linear arrangement problem, it was conjectured by Pelsmajer, Schaefer and Štefankovič (2011) and proved in December 2026 by [Denktaş](https://doi.org/10.5281/zenodo.25349310) and by [Janfaza and Qaempanah](https://arxiv.org/abs/2612.36378).

**The single-row facility layout problem is an unconstrained max-cut problem.** Departments with lengths ℓ(v) ≥ 0 are placed next to each other on a line, and the sum of the distances between their centers, multiplied by symmetric costs c(u,v) = c(v,u) ≥ 0, has to be minimized. With one variable y(u,v) = −y(v,u) ∈ {−1, 1} for every pair, the smallest value of

> L/2 · Σ c(u,v) + ½ · Σ c(u,v) ℓ(z) y(u,z) y(z,v)

over **all** choices of the variables is the optimal value of the layout problem (L is the sum of the lengths; the sums are over all pairs {u,v} and all z ≠ u, v). No constraints and no penalty terms are needed. (In the max-cut problem, the edge weights have both signs.) If all lengths are 1, this is the minimum linear arrangement problem. There is an analogous result for costs that depend on the direction.

**Directed 3-cycles have a price.** Every tournament costs at least as much as an optimal layout plus a nonnegative term for each of its directed 3-cycles. If all costs and lengths are positive, then every optimal solution of the unconstrained problem is a linear order.

**Prescribed pairs.** If u → v is an arc of T that lies on no directed 3-cycle, then u is before v in every order that has a positive probability in the distribution above. So if some pairs have a prescribed order, then only the 3-cycle constraints that contain such a pair are needed. For additive functions f, that is, for the sum of weighted completion times on a single machine with precedence constraints, this is the theorem of Ambühl and Mastrolilli, who proved a conjecture of Correa and Schulz (2005).

**Concave functions of submodular costs.** Let f be submodular. For every tournament T there is a probability distribution on the linear orders such that a random order π satisfies

> E f(N⁺_π(v)) ≤ f(N⁺_T(v)) and E f(N⁺_π[v]) ≤ f(N⁺_T[v]) for all elements v at the same time.

Here the distribution depends on f, but there are no weights. So a linear order is also optimal if the objective function is a concave and nondecreasing function of these numbers. This can describe economies of scale: also for the single-row facility layout problem in which a total flow of x over a point of the line costs h(x) per unit of length, with a concave and nondecreasing function h, the 3-cycle constraints are not needed. The same holds for concave and nondecreasing functions of several costs of the form Σ_v w_v (f(N⁺(v)) + g(N⁺[v])) with the same weights, for example if a distance of x between the centers of u and v costs c_uv h(x) and c_uv = c_vu.

The proof is short: sort the tournament with Quicksort and choose every pivot with probability proportional to its weight. The paper is in [`paper/`](paper/submodular-ordering.pdf). It also contains more examples (SumCut, scheduling, Landau's theorem), limits of the result, and a comparison of two semidefinite relaxations. These parts are not part of the formal proof.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/submodular-ordering
cd submodular-ordering
lake exe cache get
lake build
```

`lake build` takes less than a minute on two processor cores. The library uses Lean 4.34.1 and Mathlib.

To trust the results, it is enough to read `Challenge.lean`: twelve short definitions and 25 statements. The full check with comparator (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Theorem in [`Challenge.lean`](Challenge.lean) (namespace `TournamentOrders`) | Paper |
|---|---|
| `exists_distribution` | Theorem 1 |
| `exists_order_le`, `exists_best_order` | Corollary 2 (without the number of evaluations) |
| `exists_order_lt`, `transitive_of_optimal` | Section 2, "When all optimal tournaments are linear orders" |
| `directedLayoutCost_eq` | the cost (5) is the cost of the layout |
| `exists_directed_layout_le`, `exists_best_directed_layout`, `exists_layout_distribution` | Theorem 4 (the last one says that there is such a distribution, without mentioning Quicksort) |
| `layoutCost_eq`, `directedLayoutCost_of_symm`, `exists_layout_le`, `exists_best_layout` | Theorem 4 for costs with c(u,v) = c(v,u) |
| `layout_sign` | Theorem 4 with the variables y(u,v), the max-cut problem (7) |
| `layoutCost_one` | lengths 1: minimum linear arrangement |
| `exists_best_directed_layout_cycles`, `exists_best_layout_cycles` | Theorem 5 |
| `exists_layout_lt`, `transitive_of_optimal_layout`, `transitive_of_optimal_directed_layout` | Section 3, after Theorem 5 |
| `exists_distribution_forced`, `exists_order_le_forced` | Proposition 6 (in the same form) |
| `exists_distribution_elements`, `exists_best_order_concave` | Theorem 7 |
| `exists_best_order_concave_costs` | Corollary 8 |

In the Lean files, the departments are called facilities, and Quicksort is called KwikSort. The files in `Submodular/`: `Defs.lean` (definitions), `KwikSort.lean` (one step of Quicksort, the distribution), `Orders.lean` (Theorem 1 and Corollary 2), `Layout.lean` and `Directed.lean` (Theorem 4), `Cycles.lean` (Theorem 5), `Concave.lean` (Theorem 7 and Corollary 8).

## Programs

The programs in [`checks/`](checks) are independent of the formal proof.

| File | Content |
|---|---|
| `check_statements.py` | checks the statements of the paper on random instances with exact fractions |
| `all_tournaments.cpp`, `all_tournaments.txt` | minimum over all tournaments against minimum over all orders, for n = 5, 6, 7 (3000, 1500 and 60 instances, seed 1); two control experiments where tournaments can be better |
| `concave_costs.cpp`, `concave_costs.txt` | Theorem 7(b) for sums of functions of one variable: minimum over all tournaments against minimum over all orders, for n = 4, 5, 6 (2000, 2000 and 300 instances); two control experiments with functions that are only concave or only nondecreasing |
| `concave_distances.py`, `concave_distances.txt` | The example after Corollary 8 (layout with concave costs of the distances): minimum over all tournaments against minimum over all orders, for n = 4 and n = 5 (400 and 60 instances) |
| `cycle_price.cpp`, `cycle_price.txt` | Theorem 5 for all tournaments with 4, 5 and 6 elements (400, 60 and 6 instances, seed 1) |
| `sdp_bounds.py`, `sdp_bounds.txt` | Table 1: semidefinite bounds with and without the 3-cycle equations (ten instances for each n ≤ 10, five for n = 12 and n = 15) |
| `tabu_search.cpp`, `tabu_search.txt` | tabu search for the unconstrained problem with 25 departments (ten instances, seed 4). The program first computes the optimal value with dynamic programming, and the search stops when it reaches this value; the times are the times of the search |

## Citation

> P. Hungerländer, *Ordering problems with submodular costs need no transitivity constraints*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25809037

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the programs and the Lean proof, searched the literature and drafted the text. The other arguments come mainly from earlier work, which is cited in the paper. Claude Fable 5.2 (Anthropic), GPT-6.3 Astra (OpenAI) and Gemini 4 Neon (Google) checked a draft in separate sessions. A first version of Theorem 7 was found by Claude Fable 5.2. The theorem was added after these checks and then checked by Claude Fable 5.2, GPT-6.3 Astra and Claude Opus 5.6 in separate sessions; Corollary 8 goes back to two of them. The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files and programs: Apache License 2.0, see [`LICENSE`](LICENSE). Paper: CC BY 4.0.
