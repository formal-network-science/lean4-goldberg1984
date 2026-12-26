# Goldberg 1984, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-goldberg1984/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-goldberg1984/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Andrew V. Goldberg (1984), "Finding a Maximum Density Subgraph", Technical Report UCB/CSD
84/171, University of California, Berkeley, <https://www2.eecs.berkeley.edu/Pubs/TechRpts/1984/Archive/CSD-84-171.pdf>. It
belongs to the hub [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs)
(Dense subgraphs), in the collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The density of a graph is its number of edges over its number of vertices. The paper finds a subgraph of maximum density
`D` by a binary search: for a guess `g`, a minimum cut in a network with two more nodes than the graph tells whether
`g ≤ D` or `g ≥ D`, and `O(log n)` guesses are enough. The method extends to weights on the edges and on the vertices,
rational or real.

Every mathematical claim that the paper makes itself is formalized and proved, the running times included, and so is
every result that its proofs cite: Karzanov's algorithm, that of Sleator and Tarjan with its dynamic trees, and Megiddo's
method. The running times are theorems about programs of a random-access machine with unit costs, which this repository
defines. The method and the bounds of the paper stand. In the versions with weights, a capacity, a bound, the first
interval of the search and its precision are wrong as printed, and are corrected here (E8, E9, E14, E16 below).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, pp. 1–2: the average degree, directed graphs | proved; for directed graphs with parallel edges (E1) |
| Section 2, pp. 2–4: the network, the capacity of a cut, Theorem 1 | proved |
| Section 3, pp. 4–5: the values of `D`, Theorem 2, the algorithm | proved, for a graph with an edge (E4) |
| Section 4, pp. 5–6: Theorem 3, the times with the algorithms of Karzanov and of Sleator and Tarjan | proved; the printed bound of Theorem 3 under a condition on `M` (E6) |
| Section 5, pp. 6–8: rational and real weights on the edges, multigraphs | proved, with a corrected capacity (E8), bound (E9) and first interval (E13) |
| Section 6, pp. 8–9: weights on the vertices, two densities | proved, with a corrected first interval (E14) and a corrected precision (E16) |
| Cited results: the max-flow min-cut theorem, Karzanov, Sleator and Tarjan, Megiddo | proved |

## Main results

`n` and `m` are the numbers of vertices and edges, `g` is a guess, `D` is the maximum density, `(S, T)` is a cut with the
source `s` in `S`, and `V₁` is `S - {s}`. The weights of the edges are nonnegative, `w(E)` and `v(V)` are the sums of the
weights of the edges and of the vertices, and `l` is the length of the input. All of these results are in the Challenge, [`Challenge.lean`](palomar/Goldberg1984/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 2, p. 3 | [`cutCapacity_eq`](Goldberg1984/Section2.lean#L110) | the capacity of a cut is `m n + 2 \|V₁\| (g - D₁)`, where `D₁` is the density of the subgraph induced by `V₁` |
| Theorem 1 | [`theorem1`](Goldberg1984/Section2.lean#L157), [`remark_theorem1`](Goldberg1984/Section2.lean#L176) | for a minimum cut, `V₁ ≠ ∅` gives `g ≤ D`, and `V₁ = ∅` gives `g ≥ D`; when `S` is maximal, `V₁ ≠ ∅` if and only if `g ≤ D` |
| Theorem 2 | [`theorem2`](Goldberg1984/Section3.lean#L84) | a subgraph of density `D'` is of maximum density if no subgraph has a density of at least `D' + 1 / (n (n - 1))` |
| Section 3, p. 5 | [`algorithm_terminates`](Goldberg1984/Section3.lean#L150), [`algorithm_isMaximum`](Goldberg1984/Section3.lean#L161), [`algorithm_iterations`](Goldberg1984/Section3.lean#L196) | for a graph with an edge, the algorithm ends, and returns a subgraph of maximum density after `⌊log₂ (m n (n - 1))⌋ + 1` minimum cuts |
| Theorem 3 | [`theorem3`](Goldberg1984/RunningTimes/Section4.lean#L83), [`theorem3_printed`](Goldberg1984/RunningTimes/Section4.lean#L119) | with minimum cuts in time `M(v, e)`, the time is `O(M(n + 2, 2 n + 2 m) log n)`, and `O(M(n, n + m) log n)` when `M` grows by a constant factor at most from `(v, e)` to `(v + 2, 2 e)` |
| Section 4, pp. 5–6 | [`running_time_karzanov`](Goldberg1984/RunningTimes/Section4.lean#L138), [`running_time_sleatorTarjan`](Goldberg1984/RunningTimes/Section4.lean#L153) | time `O(n³ log n)`, and time `O(n (n + m) log n log (n + m))` |
| Section 5, pp. 6–7 | [`rational_weights`](Goldberg1984/RunningTimes/Section5.lean#L88), [`rational_weights_karzanov`](Goldberg1984/RunningTimes/Section5.lean#L129) | rational weights: `O(l)` minimum cuts, and time `O(l n³) ≤ O(l⁴)` |
| Section 5, pp. 7–8 | [`real_weights`](Goldberg1984/RunningTimes/Section5.lean#L153), [`real_weights_karzanov`](Goldberg1984/RunningTimes/Section5.lean#L173) | real weights: time `O(p M)` for minimum cuts with `p` comparisons, and time `O(n⁶)` |
| Section 6, p. 9 | [`nodeWeighted_rational`](Goldberg1984/RunningTimes/Section6.lean#L74), [`nodeWeighted_real`](Goldberg1984/RunningTimes/Section6.lean#L145), [`ratio_rational`](Goldberg1984/RunningTimes/Section6.lean#L189), [`ratio_real`](Goldberg1984/RunningTimes/Section6.lean#L286), and the same with Karzanov's algorithm | the same for the density `(w(E) + v(V)) / n` and, when the weights of the vertices are positive, for the density `w(E) / v(V)` |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Goldberg1984/REPORT.md),
Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E16 | For the density `w(E) / v(V)`, the paper changes only the network. With the precision `1 / (n (n - 1))` the search can return a wrong answer. For integer weights the precision `1 / (B (B - 1))` is enough, `B` the total weight of the vertices |
| E8 | For weighted graphs, the capacity `m` of the arcs from the source leads to negative capacities. With `W`, the sum of the weights of the edges, there are none |
| E14 | With weights on the vertices, `D` need not be in the interval `[0, W]` in which the search starts |
| E9 | The bound of `W` by the product of the denominators and the nonzero numerators fails. The consequence `W ≤ 2^l` is true |
| E6 | The printed bound of Theorem 3 needs `M` to grow by a constant factor at most from `(v, e)` to `(v + 2, 2 e)` |
| E11, E12 | Section 5 uses a "remark to Theorem 1" that the paper does not contain, and a maximal set `S`, which takes one more search |

The full list is in [`REPORT.md`](docs/Goldberg1984/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's;
where the paper has a gap, or gives no argument, one is added (Section 7).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses
  from the libraries it requires beyond Mathlib, depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof
  cites. Those that it uses besides, with the reasons, are in
  [`route_differences.tsv`](docs/Goldberg1984/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs, the programs, the findings and the account of the literature were checked against the scan
  of the paper and against the sources that were read, by AI reviewers other than their writers. No person has reviewed
  the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | simple graphs and their subgraphs, multigraphs, finite sums, the real numbers |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (`cslib-frontier`) | the max-flow min-cut theorem for real capacities |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs) (`NetSciDenseSubgraphs`) | the libraries of the collection and of the hub, which every paper of the hub requires |

The machine and the logic of its programs are adapted from
[lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992) (Apache-2.0).

## Palomar

The submission is in [`palomar/Goldberg1984/`](palomar/Goldberg1984):
[`Challenge.lean`](palomar/Goldberg1984/Challenge.lean) states the theorems of record in Mathlib's vocabulary,
[`Solution.lean`](palomar/Goldberg1984/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Goldberg1984/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Goldberg1984/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Goldberg1984/`](Goldberg1984) | the paper's library: `Defs` (the definitions of the Challenge), `Networks`, `General` and `Densities` (the arguments that the versions have in common), and one module for each section of the paper with mathematics but Section 4, which is in `RunningTimes/` |
| [`Goldberg1984/RunningTimes/`](Goldberg1984/RunningTimes) | the running times of Sections 4 to 6 |
| [`Goldberg1984/Programs/`](Goldberg1984/Programs) | the programs: the construction of the network, the binary search, the search with a parameter; the lower bound for the time of a minimum cut |
| [`Goldberg1984/Machine/`](Goldberg1984/Machine) | a logic for the programs and their running times |
| [`Goldberg1984/Basic/`](Goldberg1984/Basic) | general mathematics |
| [`Goldberg1984/External/`](Goldberg1984/External) | the cited results, one directory for each source |
| [`palomar/Goldberg1984/`](palomar/Goldberg1984) | the Palomar submission |
| [`docs/Goldberg1984/`](docs/Goldberg1984) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Picard and Queyranne found maximum density subgraphs by at most `n` minimum cuts (1982, the paper's reference [5]), and
  stated the bound of `O(log n)` minimum cuts, without a proof, in a [report of 1979](https://publications.polymtl.ca/6192/)
  that the paper does not mention. Gallo, Grigoriadis and Tarjan (1989) solve the problem in the time of one maximum
  flow, and Charikar (2000) by a linear program, with a greedy method within a factor 2.
- No other formalization of the algorithm was found. The full account, with sources, is in
  [`REPORT.md`](docs/Goldberg1984/REPORT.md), Section 10; what could come next is in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le, who
  maintains it. Details in [`CREDITS.md`](docs/Goldberg1984/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
