# Audit of the paper and the formalization

Paper: A. V. Goldberg, *Finding a Maximum Density Subgraph*, Technical Report UCB/CSD 84/171, Computer Science Division,
University of California, Berkeley, 1984,
<https://www2.eecs.berkeley.edu/Pubs/TechRpts/1984/Archive/CSD-84-171.pdf>. The audit was made against the scan of the
report, which has no TeX source. Page numbers are those printed in the report. Every claim has a label of this
formalization, after the number of a theorem (`thm:1`) or, for a claim without one, after its section (`sec5:sum`). The
label is in the docstring of the Lean statement and in [`paper_routes.tsv`](paper_routes.tsv). Numbers in brackets are
the paper's references, listed in Section 2.

`n` and `m` are the numbers of vertices and edges of the graph `G`, `D` is the maximum density of a subgraph, and `V₁` is
`S - {s}` for a cut `(S, T)`.

Status of the formalization:

- Every mathematical claim that the paper makes itself is stated and proved: the network and Theorem 1, the algorithm
  and Theorem 2, the running times with Theorem 3, and the versions for weights on the edges and on the nodes, rational
  or real. The claims that are false as printed are proved in the closest correct form (E5, E8, E9, E14, E16), and Theorem 3 is
  proved both with the bound of its proof and, under a condition on `M`, with the printed bound (E6).
- The running times are theorems about programs of a random-access machine, which the formalization defines: a bound
  `O(f)` says that one program and one constant work for every input (Section 6).
- Every result that the paper's proofs cite is proved, in [`Goldberg1984/External/`](../../Goldberg1984/External): the
  max-flow min-cut theorem, Karzanov's algorithm, that of Sleator and Tarjan with its dynamic trees, and Megiddo's
  method (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library, and of the modules it uses from the libraries it requires beyond Mathlib, depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`Challenge.lean`](../../palomar/Goldberg1984/Challenge.lean), states the theorems of record. Comparator
  accepts the Solution, [`Solution.lean`](../../palomar/Goldberg1984/Solution.lean), against it.
- The proofs follow the paper's. Section 7 lists the steps where the paper gives no argument, or one that fails.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | with the capacity `m` of Section 2 on the arcs from the source, the networks of weighted graphs have negative capacities (E8); the bound of `W` by the product of the denominators and the nonzero numerators fails (E9); with weights on the nodes, `D` need not be in the first interval of the search (E14); for the ratio of the weights, the precision `1 / (n (n - 1))` can give a wrong answer (E16); the first interval for real weights contains guesses with negative capacities (E13); the printed number of iterations is only an upper bound (E5) |
| Gaps | the associated undirected graph of a directed one needs parallel edges (E1); the proof of Theorem 1 overlooks the subgraphs that are not induced (E2); `V₁` can be empty at the end of the algorithm (E4); the bounds of Theorem 3 and of Section 5 for real weights are printed with the sizes of `G`, which needs a condition on them (E6); no reason is given why the minimum cut is the dominating step (E7); the "remark to Theorem 1" is not in the paper (E11); how Karzanov's algorithm gives a maximal `S` is not said (E12); which operations the times count is not said (E10) |
| Missing hypotheses | two vertices, and an edge (E3, E4); positive weights of the nodes for the second density (E15) |
| Redundant hypotheses | the sign of the guess in Theorem 1 (Section 5) |
| Cited results | used correctly; for the maximal `S`, more than Karzanov's article states (E12) |

The method and the bounds of the paper stand. The errors that affect the algorithm are in the versions for weighted
graphs, and are repaired by changing the capacity of the arcs from the source, the first interval or the precision. The
others are in the number of iterations (E5) and in a bound used for it (E9), and what the paper deduces from them holds.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The max-flow min-cut theorem | Section 1, p. 1, "we assume familiarity with"; it is why a minimum cut can be found by flows | Ford and Fulkerson (1956), <https://doi.org/10.4153/CJM-1956-045-5>; the paper refers to the book of Lawler [2] | [`External.MaxFlowMinCut.isMinimumCut_iff_flow`](../../Goldberg1984/External/MaxFlowMinCut.lean#L38) | from the theorem of CSLib Frontier for real capacities: a flow of maximum value, which exists by the duality of linear programs, in the place of the source's compactness, and the cut of the nodes that the source reaches in its residual network, which is that of the labelled nodes in a second article of Ford and Fulkerson (1957), <https://doi.org/10.4153/cjm-1957-024-0> |
| A minimum cut in time `O(v³)`, with a maximal `S` and only additions and comparisons | Section 4, p. 5; Sections 5 and 6, pp. 6–9 | Karzanov (1974) [1] | [`External.Karzanov1974.exists_minimumCut_program`](../../Goldberg1984/External/Karzanov1974/MinimumCut.lean#L21) | the source's, by preflows; the article gives no proofs, and they are supplied. The article finds a maximum flow; the minimum cut and its maximal `S` come from a search at the end (E12) |
| A minimum cut in time `O(v e log v)` | Section 4, pp. 5–6 | Sleator's dissertation (1980) [6], read in the article of Sleator and Tarjan (1983), <https://doi.org/10.1016/0022-0000(83)90006-5> | [`External.SleatorTarjan1983.exists_minimumCut_program`](../../Goldberg1984/External/SleatorTarjan1983/MinimumCut.lean#L39) | the source's blocking flow; its correctness, which the article does not discuss, is supplied. The dynamic trees are the splay trees of Sleator and Tarjan (1985), <https://doi.org/10.1145/3828.3835> |
| The reduction of a maximum flow to one blocking flow for each distance | not cited: both algorithms above rest on it | Dinitz (1970) | [`External.Dinitz1970.exists_minimumCut_program`](../../Goldberg1984/External/Dinitz1970/MinimumCut.lean#L429) | the source's phases, with one blocking flow for each distance as in Karzanov's article; that the distance increases is proved as in Dinitz's account of 2006, <https://doi.org/10.1007/11685654_10> |
| The search with a parameter: `p` comparisons and `q` additions give the time `O(p (p + q))` | Section 5, pp. 7–8 | Megiddo (1979) [3], Section 2, <https://doi.org/10.1287/moor.4.4.414> | [`External.Megiddo1979.exists_simulation`](../../Goldberg1984/External/Megiddo1979/Parametric.lean#L33) | the source's algorithm, for any additive program and any test of a value |

Each directory of [`External/`](../../Goldberg1984/External) has a README with the source, the statement, the
argument and its differences from the source.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Finite networks have minimum cuts, and one whose `S` contains all the others | Section 5, p. 7, "a maximal S-set" | [`Network.exists_isMinimumCut`](../../Goldberg1984/Networks.lean#L28), [`Network.exists_maximal_isMinimumCut`](../../Goldberg1984/Networks.lean#L62), [`Network.subset_of_maximal`](../../Goldberg1984/Networks.lean#L57) |
| `∑ d_i` over `V₁` counts each edge inside `V₁` twice and each edge that leaves it once | Section 2, p. 3 | [`two_mul_edgeWeight_induced`](../../Goldberg1984/General.lean#L185) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Karzanov [1] | Sections 4 to 6 | correct for the time and for the operations; the article finds a maximum flow, and the paper does not say how a maximal `S` comes from it (E12) |
| Sleator and Tarjan [6] | Section 4 | correct: a graph with many isolated vertices also has the arcs of the source and the sink, so that `v = O(e)` |
| Megiddo [3] | Section 5 | correct, with a first interval on which the capacities are nonnegative (E13) |

Lawler [2] and Papadimitriou and Steiglitz [4] are given as references for network flows, and Picard and Queyranne [5]
for an earlier solution of the same problem. No proof uses them.

## 3. Errors and gaps in the paper

### E1. Directed graphs (p. 1)

"We can find a maximum density subgraph of a directed graph by applying the algorithm to the associated undirected
graph." If the undirected graph is simple, this fails: two opposite arcs become one edge. Take the six vertices of a
path `a, b, c`, with both arcs between `a` and `b` and between `b` and `c`, and of a directed cycle on three other
vertices. The path has the density `4 / 3` and the cycle the density `1`, but in the simple graph they have the densities
`2 / 3` and `1` ([`undirected_simple_fails`](../../Goldberg1984/Section1.lean#L154)). The claim holds with two parallel edges for two opposite arcs, which is a
weight `2` in the terms of Section 5. This is how it is proved ([`directed_isMaximum`](../../Goldberg1984/Section1.lean#L112)).

### E2. The proof of Theorem 1 (pp. 3–4)

For a subgraph `(V', E')` of density `D' > g`, the paper gives the capacity of the cut `({s} ∪ V', …)` as
`m |V| + 2 |V'| (g - D')`. This is the capacity only when the subgraph is induced; otherwise the capacity is less, since
the subgraph induced by `V'` is denser. The conclusion needs `≤` only ([`cutCapacity_le_of_subgraph`](../../Goldberg1984/Section2.lean#L128)). The paper then
writes `C' ≤ C_s`, and concludes that the cut with `V₁ = ∅` "would not be a min-cut": for this the inequality must be
strict, and it is, because `D' > g`.

### E3. The smallest distance (p. 4)

"The smallest distance between the two different possib[l]e values of `D` is `1 / (n (n - 1))`." This needs `n ≥ 2` and
`m ≥ 1`. For `n = 1` the number has no meaning, and for `m = 0` there is one possible value. Theorem 2 holds in both
cases, with the convention `1 / 0 = 0` for `n = 1`. The paper's argument shows that the distance is at least this number,
which is all that Theorem 2 needs. The values `1 / (n - 1)` and `1 / n` attain it
([`smallest_difference`](../../Goldberg1984/Section3.lean#L56)).

### E4. The set `V₁` can be empty (pp. 4–5)

"During the execution of the algorithm, `V₁` contains vertices of a subgraph of `G` with density greater than or equal to
`l`." At the start `V₁` is empty, and it stays empty until a cut has `S ≠ {s}`; the empty set has no density. So the
paper's argument for the result of the algorithm, by Theorem 2, supposes that `V₁` is not empty at the end. This is true
when `G` has an edge: if no guess was raised, then `l = 0`, and every subgraph has a density less than `1 / (n (n - 1))`,
but `G` itself has the density `m / n ≥ 1 / n`. When `G` has no edges, `u - l = 0` at the start, and the algorithm returns
the empty graph, which has no density ([`algorithm_eq_empty`](../../Goldberg1984/Section3.lean#L188)). In Section 5 the same happens when all the weights are `0`.
The programs of the formalization start with `V₁ = {0}`, and are right in these cases too.

Blumenstock (2020), Section 3.3, reports a related mistake: for the guess `g = D`, the cut `S = {s}` is minimum and gives
no subgraph of density `D`. The algorithm as printed is right in this case: Theorem 1 gives `g ≥ D` for an empty `V₁`, so
that `D` stays in the interval, and the loop stops only when the interval is shorter than `1 / (n (n - 1))`, a strict
inequality, after which Theorem 2 applies to the last `V₁` that was not empty. This is part of what [`algorithm_isMaximum`](../../Goldberg1984/Section3.lean#L161)
proves. In Section 5, for real weights, the case `g = D` does need another minimum cut (E11, E12).

### E5. The number of iterations (p. 5)

The proof of Theorem 3 says that the loop is executed `⌈log₂ ((m + 1) n (n - 1))⌉` times. The number is
`⌊log₂ (m n (n - 1))⌋ + 1` ([`algorithm_iterations`](../../Goldberg1984/Section3.lean#L196)), which can be less: for `n = 3` and `m = 2` it is `4`, and the printed
one is `5`. The printed number is an upper bound ([`algorithm_iterations_le`](../../Goldberg1984/Section3.lean#L216)), and this is what the proof uses.

### E6. The bound of Theorem 3 (p. 5)

The network has `n + 2` vertices and `2 n + 2 m` arcs, so that the proof gives the time `O(M(n + 2, 2 n + 2 m) log n)`.
The printed bound `O(M(n, n + m) log n)` follows if `M` grows by a constant factor at most from `(v, e)` to
`(v + 2, 2 e)`, for `2 ≤ v ≤ e`, which the paper does not say. This is true of the bounds of the paper, which are of the form
`v^a e^b log^c v`, and false, for example, of `M(v, e) = 2^(v + e)`. Theorem 3 is proved in both forms: [`theorem3`](../../Goldberg1984/RunningTimes/Section4.lean#L83)
without a condition, and [`theorem3_printed`](../../Goldberg1984/RunningTimes/Section4.lean#L119) with it.

The bound of p. 8 for real weights, `O(p(n, m) (p(n, m) + q(n, m)))` for `p` comparisons and `q` additions, has the same
gap if `n` and `m` are the sizes of `G`. It is proved with the sizes of the network, `n + 2` and `2 n + 2 m`
([`real_weights`](../../Goldberg1984/RunningTimes/Section5.lean#L153)).

### E7. The dominating step (p. 5)

"Inside the loop, finding min-cut is the dominating step." The other steps take a time proportional to `n + m`, so that
this says that `M(n + 2, 2 n + 2 m)` is at least in proportion to `n + m`. It holds because a program must read the
capacities. The paper gives no argument, and the formalization supplies one ([`exists_le_time`](../../Goldberg1984/Programs/LowerBound.lean#L23)): on a network with one
minimum cut, of capacity `0`, that at least half of the edges of `G` cross, a program that leaves the capacity of an arc
across this cut unread gives the same answer when this capacity is raised to `3`, and the answer is then wrong.

### E8. The capacities for weighted graphs (p. 6)

"The network is constructed as before except the capacities of the edges that correspond to the edges of `G` are equal to
the weights", and `d_i` is a sum of weights. The capacity of the arcs from the source is then still `m`, the number of
edges, and `m + 2 g - d_i` can be negative. For a triangle whose edges have the weight `8`, the first guess is `12`. It is
greater than `D = 8`, so that the algorithm lowers `u` to `12` whatever minimum cut it finds. Its next guess is `6`, and the
capacity of the arcs to the sink is then `3 + 2 · 6 - 16 < 0` ([`weighted_not_isProper_of_edges`](../../Goldberg1984/Section5.lean#L206)). The algorithms for minimum cuts need nonnegative capacities, as the paper says
itself on p. 7. With the sum `W` of the weights in the place of `m`, all the capacities are nonnegative
([`weighted_isProper`](../../Goldberg1984/Section5.lean#L172)), and the results hold; Section 6 of the paper introduces a number `m'` for this purpose.
Blumenstock (2020), Section 3.3, also takes a larger constant for this reason.

### E9. The bound of `W` (p. 6)

"`W` is no greater than the product of all denominators and non-zero numerators of the weights in the original problem."
For three edges of weight `1 = 1 / 1`, `W = 3` and the product is `1` ([`printed_bound_false`](../../Goldberg1984/Section5.lean#L355)). What the paper needs is
`W ≤ 2^l`, for the length `l` of the input, and this is true ([`scaled_sum_le_two_pow`](../../Goldberg1984/Section5.lean#L389)): the sum of the integers `p` is at
most the product of the numbers `1 + p`, and `1 + p` is at most `2` to the power of the length of `p` in base `2`.

### E10. The size of the numbers (pp. 6–7)

The time `O(l n³)` for rational weights counts the operations on the capacities. After the multiplication by the product
of the denominators, these are numbers of up to about `l` digits, so that the time in operations on digits is greater.
The paper does not say which operations it counts. The formalization counts an operation on real numbers as one step.

### E11. "The remark to Theorem 1" (p. 7)

Section 5 uses "the remark to Theorem 1", and there is no remark near Theorem 1. The use shows what is meant: if `S` is
maximal among the sets of minimum cuts, then `V₁` is not empty if and only if `g ≤ D`, the case `g = D` included. This is
proved as [`remark_theorem1`](../../Goldberg1984/Section2.lean#L176), by the paper's formula for the capacity of a cut: for `g = D`, the cut of a subgraph of
maximum density has the same capacity as the cut `S = {s}`, and so both are minimum.

### E12. A maximal `S` (p. 7)

"We also require the algorithm to produce a maximal S-set of the min-cut […]. Karzanov algorithm is an example of such an
algorithm." Karzanov's article finds a maximum flow and does not speak of cuts. The set of the nodes that the source
reaches in the residual network, which is the usual choice, is the smallest set `S` of a minimum cut. The largest one is
the set of the nodes from which the sink cannot be reached, and takes one more search, whose time does not change the
bound. This search is part of the programs here ([`External.Dinitz1970.maximal_isMinimumCut`](../../Goldberg1984/External/Dinitz1970/MinimumCut.lean#L314)).

### E13. The first interval for real weights (p. 7)

The interval of uncertainty is "initially, `[-∞, ∞]`". The network has negative capacities for small guesses, so that the
algorithm for the minimum cut does not apply to them. The search can start from a guess that is at most `D` and for which
the capacities are nonnegative, such as `0`.

### E14. The first interval for weights on the nodes (pp. 8–9)

"It is straightforward to see that all the above results go through." The search of Section 5 starts with the interval
`[0, W]`. With weights on the nodes, `D` can be outside: in a graph without edges whose nodes have the weight `5`, `D = 5`
and `W = 0`, and with the weight `-1`, `D = -1` ([`nodeWeighted_start`](../../Goldberg1984/Section6.lean#L178)). The paper does not restrict the sign of the
weights of the nodes. The search is right when it starts with an interval that contains `D`
([`nodeWeighted_algorithm_isMaximum`](../../Goldberg1984/Section6.lean#L153)), and the programs find one from the weights.

### E15. The ratio of the weights (p. 9)

The second density, the sum of the weights of the edges over the sum of the weights of the nodes, is defined only if the
second sum is not `0`, and the reduction needs it to be positive for every set of nodes: otherwise the term
`2 g v(V₁)` of the capacity does not grow with `g`. The paper does not say that the weights of the nodes are positive.

### E16. The precision for the ratio of the weights (p. 9)

"The algorithm can be modified to handle this definition as well by changing capacities of the edges going into the sink."
This is not enough: the end of the search must change too. For integer weights, two values of this density have
denominators up to the sum `B` of the weights of the nodes, so that they can be as near as `1 / (B (B - 1))`, and not only
`1 / (n (n - 1))`. For one edge of weight `1` between two nodes of weight `3`, `D = 1 / 6`. The search from `[0, 1]` with
the precision `1 / 2` makes the guesses `1 / 2` and `1 / 4`, finds `S = {s}` both times, and returns the empty set
([`ratio_precision`](../../Goldberg1984/Section6.lean#L293)). With the precision `1 / (B (B - 1))` the algorithm is right ([`ratio_algorithm_isMaximum`](../../Goldberg1984/Section6.lean#L250)), and for
rational weights the time has the same bound ([`ratio_rational`](../../Goldberg1984/RunningTimes/Section6.lean#L189)). For real weights the search does not depend on a
precision.

### E17. Typos

- p. 2: "enables us to decide whether our a binary search for `D` and to find" lacks some words: whether the guess is too
  big or too small, which gives a binary search.
- p. 3: in the display and in the sentence after it, the sum of `1` over `i ∈ V₁`, `j ∈ V₂` is over the edges `{i, j}`
  only. So is the sum of `w_ij` on p. 9.
- pp. 2 and 8: "`c_ij = 0` for `{i, j} ∉ E_N`" is about the ordered pair `(i, j)`.
- p. 3: "`c(S_s, T_s) = m |V| + 2 |V₁| (g - D₁)`" is the capacity of `(S, T)`, and in the proof of Theorem 1
  "`(S_s, T_S)`" should be `(S_s, T_s)`.
- p. 3: "The following theorem that gives a way to tell" should be without "that".
- p. 4: "the number of vertices of for some subgraph" has an "of" too many, and "possibe" stands twice for "possible".
- pp. 6 to 8: "Karsanov" for "Karzanov".
- p. 8: "`c_ij = w_ij`, `{i, j} ∈ V`" should have `E` for `V`.
- p. 9: "various of generalizations" for "various generalizations".
- p. 10: the title of [3] ends in "Functions", that of [4] lacks its beginning, "Combinatorial Optimization:", and that of
  [5] lacks its beginning, "A Network Flow Solution to Some Nonlinear 0-1 Programming Problems".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 4, the smallest distance | `n ≥ 2` and `m ≥ 1` (E3) | `m = 0`: the only value is `0` | hypotheses of [`smallest_difference`](../../Goldberg1984/Section3.lean#L56) |
| p. 5, the result of the algorithm | `G` has an edge (E4) | no edges: the algorithm returns the empty graph | hypothesis of [`algorithm_isMaximum`](../../Goldberg1984/Section3.lean#L161) |
| p. 5, the algorithm | `n ≥ 2` | `n = 1`: the precision `1 / (n (n - 1))` has no meaning | hypothesis of [`algorithm_terminates`](../../Goldberg1984/Section3.lean#L150) and [`theorem3`](../../Goldberg1984/RunningTimes/Section4.lean#L83) |
| p. 5, Theorem 3 as printed | `M` grows by a constant factor at most from `(v, e)` to `(v + 2, 2 e)`, for `2 ≤ v ≤ e` (E6) | `M(v, e) = 2^(v + e)`: one minimum cut in the network may take `2^(3 n + 2 m + 2)` steps, and the printed bound is `O(2^(2 n + m) log n)` | hypothesis of [`theorem3_printed`](../../Goldberg1984/RunningTimes/Section4.lean#L119) |
| p. 9, the second density | the weights of the nodes are positive (E15) | all the weights of the nodes `0`: there is no density | hypothesis of the `ratio_…` theorems |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 1 | the guess `g` is nonnegative, as Section 2 supposes for its networks: the comparison of the capacities of the cuts does not use the sign of the capacities | [`theorem1`](../../Goldberg1984/Section2.lean#L157) has no hypothesis on `g` |
| Theorem 1 for weighted graphs and for Section 6 | the capacities are nonnegative (p. 7), for which Section 6 introduces `m'` (p. 8) | [`weighted_theorem1`](../../Goldberg1984/Section5.lean#L253), [`nodeWeighted_theorem1`](../../Goldberg1984/Section6.lean#L119) and [`ratio_theorem1`](../../Goldberg1984/Section6.lean#L210) hold for every number in the place of `m` |
| The remark to Theorem 1 | the same as for Theorem 1 | [`remark_theorem1`](../../Goldberg1984/Section2.lean#L176) has no hypothesis on `g` |

## 6. How the formalization reads the paper

- A graph is a simple graph on a finite set of vertices (Mathlib's `SimpleGraph`), and its subgraphs are Mathlib's
  subgraphs, which have a set of vertices and a set of edges and need not be induced. A subgraph without vertices has no
  density: [`IsMaximum`](../../palomar/Goldberg1984/Challenge.lean#L86) asks for a vertex. `D` is the supremum of the densities of the subgraphs with a vertex, which is
  attained.
- A network has a set of arcs, capacities, a source and a sink. A cut `(S, T)` is given by `S`. The network of a guess is
  one definition, [`guessNetwork`](../../palomar/Goldberg1984/Challenge.lean#L156), with weights `w` on the edges, `a` and `b` on the nodes, and the number `M` that the
  paper calls `m`, `W` or `m'`. Section 2 is the case `w = 1`, `a = 0`, `b = 1` and `M = m`.
- The algorithm is an inductive definition of its executions, [`Algorithm`](../../palomar/Goldberg1984/Challenge.lean#L188). The paper leaves open which minimum cut is
  found, so that the theorems hold for every choice. [`Step`](../../Goldberg1984/General.lean#L381) is one execution of the loop.
- A running time is the number of steps of a program on a random-access machine ([`Runs`](../../palomar/Goldberg1984/Challenge.lean#L299)). The memory has registers and
  arrays of natural numbers, which can be addresses, and of real numbers. An assignment or a test is one step. On natural
  numbers a program can only add or subtract one, so that a natural number cannot serve to do many steps at once. The
  four operations on real numbers have unit cost, whatever the size of the numbers, and there is no rounding, no floor and
  no conversion of a real number to a natural one.
- A bound `O(f)` says that there are one program and one constant that work for every graph. `log n` is the integer part
  of the logarithm in base `2`, which is at least `1` for `n ≥ 2`.
- The time `M(v, e)` of Theorem 3 is any function such that a given program finds a minimum cut in at most `M(v, e)` steps
  in every network with `v` vertices and `e` arcs. The theorem gives one program for each such program.
- The bound `O(v e log v)` of Sleator and Tarjan is `O(v (v + e) log v)`, which is the same when `v = O(e)`, as in the
  networks of the paper: a network can have fewer arcs than nodes.
- The length `l` of the input of Section 5 is any number that is at least `n` and at least the total length of the
  numerators and the denominators in base `2`.
- "Only additions and comparisons" (Section 5) allows subtractions, which Karzanov's algorithm makes, and excludes
  products, quotients and constants other than `0` ([`Program.IsAdditive`](../../palomar/Goldberg1984/Challenge.lean#L287)).
- For real weights, `O(p (p + q))` is `O(p M)`, where `M` is the number of all the steps of the program for the minimum
  cut and `p` that of its comparisons, both at `(n + 2, 2 n + 2 m)` (E6): a program also takes steps that are neither
  additions nor comparisons of capacities.
- Multigraphs are Mathlib's, with named edges and without loops. A directed graph is a set of arcs without loops.

### Corrections of statements

- The networks of weighted graphs have the capacity `W` on the arcs from the source (E8).
- `W` is bounded by the product of the denominators and of the numbers `1 + p` (E9).
- The search for weights on the nodes starts with an interval that contains `D` (E14).
- The search for the ratio of the weights stops at the precision `1 / (B (B - 1))` (E16).
- The associated undirected graph of a directed graph has the weight `2` on the edge of two opposite arcs (E1).
- The printed bound of Theorem 3 has a condition on `M`, and the bound for real weights has the sizes of the network (E6).

## 7. Departures from the paper's proofs

At these steps the paper's argument has a gap or an error, and the formalization repairs the step and keeps the rest of
the argument:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 1, `g ≥ D` for `V₁ = ∅` | the capacity of the cut of a subgraph `(V', E')` is `m \|V\| + 2 \|V'\| (g - D') ≤ m \|V\|` | the capacity is at most this number ([`cutCapacity_le_of_subgraph`](../../Goldberg1984/Section2.lean#L128)), which is less than `m \|V\|` | the equality is false for a subgraph that is not induced, and with `≤` the cut `S = {s}` could still be minimum | E2 |
| The result of the algorithm | Theorem 2 for the last `V₁` | the same, after a proof that `V₁` is not empty when `G` has an edge ([`algorithm_isMaximum`](../../Goldberg1984/Section3.lean#L161)), or when `W > 0` ([`weighted_algorithm_isMaximum`](../../Goldberg1984/Section5.lean#L303)) | the argument has no subgraph when no guess was raised | E4 |
| The binary searches of Theorem 3 and of Sections 5 and 6, as programs | the first value of `V₁` is the empty set | it is `{0}` | without edges, or with the weights `0`, the empty set would be the result, and it has no density | E4 |
| Theorem 3 as printed | from `M(n + 2, 2 n + 2 m)` to `M(n, n + m)` without a word | the condition on the growth of `M` ([`theorem3_printed`](../../Goldberg1984/RunningTimes/Section4.lean#L119)) | the step is false for some `M` | E6 |
| Section 5, the network | the arcs from the source have the capacity `m` | they have the capacity `W` ([`weighted_isProper`](../../Goldberg1984/Section5.lean#L172)) | some capacities are negative with `m` | E8 |
| Section 5, `W ≤ 2^l` | `W` is at most the product of the denominators and of the nonzero numerators `p` | `W` is at most the product of the denominators and of the numbers `1 + p` ([`scaled_sum_le`](../../Goldberg1984/Section5.lean#L339)) | the printed bound is false | E9 |
| Section 5, real weights | the first interval is `[-∞, ∞]` | it goes from the density of one vertex to a number greater than `D` (`exists_real_search`) | the capacities are negative for small guesses, and the registers of the machine hold real numbers, so that the upper end is finite too | E13 |
| Section 6, first density | the search of Section 5 | the first interval goes from the weight of one vertex to `W + A`, for the sum `A` of the absolute values of the weights of the vertices, and `V₁` starts with this vertex (`exists_search_from_vertex`) | `D` can be outside `[0, W]` | E14 |
| Section 6, second density | only the capacities change | the precision changes too ([`ratio_theorem2`](../../Goldberg1984/Section6.lean#L227)), and for rational weights the number of guesses is `O(l)` because `W B (B - 1) ≤ 2^(3 l)` ([`ratio_rational`](../../Goldberg1984/RunningTimes/Section6.lean#L189)) | the search can give a wrong answer with the precision of Section 3 | E16 |

For these claims the paper gives no argument, or says that they are clear or similar, and the argument is the
formalization's:

| Claim | The formalization's argument |
| --- | --- |
| A directed graph and its associated undirected graph (p. 1) | they have the same numbers of vertices and edges, when two opposite arcs give two parallel edges (E1) |
| The smallest distance is `1 / (n (n - 1))`, and not only at least this (p. 4) | `1 / (n - 1)` and `1 / n` attain it (E3) |
| Theorem 2 for a graph without edges (p. 4) | every density is `0`: there are no two different values (E3) |
| "Finding min-cut is the dominating step" (p. 5) | a program must read the capacities of the arcs across a cut that at least half of the edges cross ([`exists_le_time`](../../Goldberg1984/Programs/LowerBound.lean#L23), E7) |
| The number of iterations (p. 5) | each one halves the interval |
| Multigraphs and integer weights are equivalent (p. 6) | the weight of an edge is the number of its parallel copies |
| "The remark to Theorem 1" (p. 7) | for `g = D`, the cut of a subgraph of maximum density has the capacity of the cut `S = {s}` ([`remark_theorem1`](../../Goldberg1984/Section2.lean#L176), E11) |
| "There is only one plausible value of `g`" (p. 7) | if one set `V₁` comes from all the guesses between `x` and `y`, the remark to Theorem 1 at one guess on each side of `D` excludes `x < D < y` ([`maximum_eq_of_interval`](../../Goldberg1984/Section5.lean#L421)) |
| "The subgraph is produced even if the maximal density is equal to `x`" (p. 7) | the remark to Theorem 1 for `g = D` ([`isMaximum_of_maximal`](../../Goldberg1984/Section5.lean#L444)) |
| The time `O(p (p + q))` covers the work outside the minimum cuts (p. 8) | a program that finds the maximal `S` makes at least one comparison ([`one_le_comparisons`](../../Goldberg1984/Programs/LowerBound/Comparisons.lean#L19)) |
| "All the above results go through" (p. 9), and "the reader can verify" (p. 9) | the arguments of Sections 2, 3 and 5 for the density `(w(E₁) + a(V₁)) / b(V₁)` with `b > 0` ([`General.lean`](../../Goldberg1984/General.lean), [`Densities.lean`](../../Goldberg1984/Densities.lean)), of which every density of the paper is a case |

Theorem 1 and the invariant of the algorithm for graphs without weights are proved with the formulas of Sections 2 and 3.
The comparison of a subgraph with the one induced by its vertices, the sums for the capacity and the remark to Theorem 1
come from the general density.

The cited results follow their sources, with the differences that the README of each directory of
[`External/`](../../Goldberg1984/External/README.md) lists. The main ones are:

- *Dinitz.* One blocking flow is found for each distance, as in Karzanov's article, so that the distance increases by
  the argument that Dinitz gave in 2006, and not by the lemma of 1970, which is about one path. The minimum cut with a
  maximal `S` is supplied.
- *Karzanov.* The article states its lemmas without proofs. They are supplied, with a variant of Lemma 2.
- *Sleator and Tarjan.* The article does not discuss the correctness, which is supplied. Step 5 of the algorithm
  asks for the least cost on the path from the source also when the source has become a root, where it is not defined:
  the program tests this. The dynamic trees are those of the authors' article of 1985, with costs on the edges and ranks
  rounded down.
- *Megiddo.* The simulation goes on when a test finds the unknown value, where the source stops.

## 8. What each result depends on

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `sec1:average-degree` | [`density_eq_half_averageDegree`](../../Goldberg1984/Section1.lean#L42) | none |
| `sec1:equivalent` | [`isMaximum_density_iff_averageDegree`](../../Goldberg1984/Section1.lean#L49) | none |
| `sec1:directed.density` | [`directed_density`](../../Goldberg1984/Section1.lean#L98) | none |
| `sec1:directed` | [`directed_isMaximum`](../../Goldberg1984/Section1.lean#L112) | none |
| `sec1:directed.simple` | [`undirected_simple_fails`](../../Goldberg1984/Section1.lean#L154) | none |
| `cited:max-flow-min-cut` | [`External.MaxFlowMinCut.isMinimumCut_iff_flow`](../../Goldberg1984/External/MaxFlowMinCut.lean#L38) | none |
| `sec2:degree` | [`weightedDegree_one_le`](../../Goldberg1984/Section2.lean#L14) | none |
| `sec2:nonnegative` | [`network_isProper`](../../Goldberg1984/Section2.lean#L22) | none |
| `sec2:guess` | [`algorithm_guess_nonneg`](../../Goldberg1984/Section3.lean#L121) | none |
| `sec2:empty` | [`cutCapacity_of_innerNodes_eq_empty`](../../Goldberg1984/Section2.lean#L27) | none |
| `sec2:capacity.sum` | [`cutCapacity_eq_sum`](../../Goldberg1984/Section2.lean#L48) | none |
| `sec2:capacity` | [`cutCapacity_eq_degrees`](../../Goldberg1984/Section2.lean#L75) | none |
| `sec2:twice` | [`sum_degrees_sub`](../../Goldberg1984/Section2.lean#L91) | none |
| `sec2:density.induced` | [`density_induced_eq`](../../Goldberg1984/Section2.lean#L102) | none |
| `sec2:density` | [`cutCapacity_eq`](../../Goldberg1984/Section2.lean#L110) | none |
| `thm:1.cut` | [`cutCapacity_le_of_subgraph`](../../Goldberg1984/Section2.lean#L128) | none |
| `thm:1.first` | [`le_density_of_isMinimumCut`](../../Goldberg1984/Section2.lean#L140) | none |
| `thm:1` | [`theorem1`](../../Goldberg1984/Section2.lean#L157) | none |
| `sec3:values.density` | [`density_mem`](../../Goldberg1984/Section3.lean#L16) | none |
| `sec3:values` | [`maximum_density_mem`](../../Goldberg1984/Section3.lean#L23) | none |
| `sec3:interval` | [`maximum_density_mem_Icc`](../../Goldberg1984/Section3.lean#L31) | none |
| `sec3:difference.eq` | [`difference_of_eq`](../../Goldberg1984/Section3.lean#L41) | none |
| `sec3:difference.ne` | [`difference_of_ne`](../../Goldberg1984/Section3.lean#L48) | none |
| `sec3:difference` | [`smallest_difference`](../../Goldberg1984/Section3.lean#L56) | none |
| `thm:2` | [`theorem2`](../../Goldberg1984/Section3.lean#L84) | none |
| `sec3:invariant` | [`algorithm_invariant`](../../Goldberg1984/Section3.lean#L109) | none |
| `sec3:end` | [`algorithm_end`](../../Goldberg1984/Section3.lean#L140) | none |
| `sec3:terminates` | [`algorithm_terminates`](../../Goldberg1984/Section3.lean#L150) | none |
| `sec3:algorithm` | [`algorithm_isMaximum`](../../Goldberg1984/Section3.lean#L161) | none |
| `sec3:no-edges` | [`algorithm_eq_empty`](../../Goldberg1984/Section3.lean#L188) | none |
| `thm:3.iterations.exact` | [`algorithm_iterations`](../../Goldberg1984/Section3.lean#L196) | none |
| `thm:3.iterations` | [`algorithm_iterations_le`](../../Goldberg1984/Section3.lean#L216) | none |
| `thm:3.log` | [`algorithm_iterations_le_log`](../../Goldberg1984/Section3.lean#L224) | none |
| `thm:3.vertices` | [`card_node`](../../Goldberg1984/RunningTimes/Section4.lean#L22) | none |
| `thm:3.edges` | [`ncard_arcs_network`](../../Goldberg1984/RunningTimes/Section4.lean#L37) | none |
| `thm:3.dominating` | [`exists_le_time`](../../Goldberg1984/Programs/LowerBound.lean#L23) | none |
| `thm:3` | [`theorem3`](../../Goldberg1984/RunningTimes/Section4.lean#L83) | none |
| `thm:3.printed` | [`theorem3_printed`](../../Goldberg1984/RunningTimes/Section4.lean#L119) | none |
| `cited:karzanov` | [`External.Karzanov1974.exists_minimumCut_program`](../../Goldberg1984/External/Karzanov1974/MinimumCut.lean#L21) | none |
| `sec4:karzanov` | [`running_time_karzanov`](../../Goldberg1984/RunningTimes/Section4.lean#L138) | Karzanov |
| `cited:sleator-tarjan` | [`External.SleatorTarjan1983.exists_minimumCut_program`](../../Goldberg1984/External/SleatorTarjan1983/MinimumCut.lean#L39) | none |
| `sec4:sleator-tarjan` | [`running_time_sleatorTarjan`](../../Goldberg1984/RunningTimes/Section4.lean#L153) | Sleator and Tarjan |
| `sec4:sparse` | [`sleatorTarjan_isLittleO`](../../Goldberg1984/RunningTimes/Section4.lean#L185) | none |
| `sec4:sparse.linear` | [`sleatorTarjan_isLittleO_of_linear`](../../Goldberg1984/RunningTimes/Section4.lean#L199) | none |
| `sec5:multigraph` | [`multigraph_density`](../../Goldberg1984/Section5.lean#L38) | none |
| `sec5:multigraph.maximum` | [`multigraph_isMaximum`](../../Goldberg1984/Section5.lean#L86) | none |
| `sec5:multigraph.converse` | [`exists_multigraph`](../../Goldberg1984/Section5.lean#L98) | none |
| `sec5:scaling` | [`isMaximum_weightedDensity_mul`](../../Goldberg1984/Section5.lean#L146) | none |
| `sec5:integer` | [`scaled_weight_integer`](../../Goldberg1984/Section5.lean#L156) | none |
| `sec5:nonnegative` | [`weighted_isProper`](../../Goldberg1984/Section5.lean#L172) | none |
| `sec5:negative` | [`weighted_not_isProper`](../../Goldberg1984/Section5.lean#L179) | none |
| `sec5:capacity-m` | [`weighted_not_isProper_of_edges`](../../Goldberg1984/Section5.lean#L206) | none |
| `sec5:capacity` | [`weighted_cutCapacity`](../../Goldberg1984/Section5.lean#L243) | none |
| `sec5:theorem1` | [`weighted_theorem1`](../../Goldberg1984/Section5.lean#L253) | none |
| `sec5:stop` | [`weighted_theorem2`](../../Goldberg1984/Section5.lean#L270) | none |
| `sec5:sum` | [`weightedDensity_le`](../../Goldberg1984/Section5.lean#L287) | none |
| `sec5:algorithm` | [`weighted_algorithm_isMaximum`](../../Goldberg1984/Section5.lean#L303) | none |
| `sec5:product` | [`scaled_sum_le`](../../Goldberg1984/Section5.lean#L339) | none |
| `sec5:product.printed` | [`printed_bound_false`](../../Goldberg1984/Section5.lean#L355) | none |
| `sec5:length.product` | [`scaled_product_le_two_pow`](../../Goldberg1984/Section5.lean#L368) | none |
| `sec5:length` | [`scaled_sum_le_two_pow`](../../Goldberg1984/Section5.lean#L389) | none |
| `sec5:iterations` | [`weighted_iterations`](../../Goldberg1984/Section5.lean#L396) | none |
| `sec5:rational` | [`rational_weights`](../../Goldberg1984/RunningTimes/Section5.lean#L88) | none |
| `sec5:rational.karzanov` | [`rational_weights_karzanov`](../../Goldberg1984/RunningTimes/Section5.lean#L129) | Karzanov |
| `sec5:remark` | [`remark_theorem1`](../../Goldberg1984/Section2.lean#L176) | none |
| `sec5:remark.weighted` | [`weighted_remark_theorem1`](../../Goldberg1984/Section5.lean#L261) | none |
| `sec5:remark.weighted, other form` | [`innerNodes_nonempty_iff_of_maximal`](../../Goldberg1984/General.lean#L353) | none |
| `sec5:linear` | [`External.Megiddo1979.eval_realExpr`](../../Goldberg1984/External/Megiddo1979/Lines.lean#L198) | none |
| `sec5:critical` | [`External.Megiddo1979.isCritical_subsingleton`](../../Goldberg1984/External/Megiddo1979/Lines.lean#L222) | none |
| `sec5:branch` | [`External.Megiddo1979.holds_iff_of_not_isCritical`](../../Goldberg1984/External/Megiddo1979/Lines.lean#L235) | none |
| `sec5:plausible` | [`maximum_eq_of_interval`](../../Goldberg1984/Section5.lean#L421) | none |
| `sec5:final` | [`isMaximum_of_maximal`](../../Goldberg1984/Section5.lean#L444) | none |
| `cited:megiddo` | [`External.Megiddo1979.exists_simulation`](../../Goldberg1984/External/Megiddo1979/Parametric.lean#L33) | none |
| `sec5:real` | [`real_weights`](../../Goldberg1984/RunningTimes/Section5.lean#L153) | Megiddo |
| `sec5:real.karzanov` | [`real_weights_karzanov`](../../Goldberg1984/RunningTimes/Section5.lean#L173) | Karzanov, Megiddo |
| `sec6:nonnegative` | [`exists_isProper`](../../Goldberg1984/Section6.lean#L24) | none |
| `sec6:capacity.sum` | [`nodeWeighted_cutCapacity_sum`](../../Goldberg1984/Section6.lean#L39) | none |
| `sec6:twice` | [`nodeWeighted_twice`](../../Goldberg1984/Section6.lean#L93) | none |
| `sec6:density` | [`nodeWeighted_density`](../../Goldberg1984/Section6.lean#L101) | none |
| `sec6:capacity` | [`nodeWeighted_cutCapacity`](../../Goldberg1984/Section6.lean#L110) | none |
| `sec6:theorem1` | [`nodeWeighted_theorem1`](../../Goldberg1984/Section6.lean#L119) | none |
| `sec6:theorem2` | [`nodeWeighted_theorem2`](../../Goldberg1984/Section6.lean#L130) | none |
| `sec6:start` | [`nodeWeighted_start`](../../Goldberg1984/Section6.lean#L178) | none |
| `sec6:algorithm` | [`nodeWeighted_algorithm_isMaximum`](../../Goldberg1984/Section6.lean#L153) | none |
| `sec6:rational` | [`nodeWeighted_rational`](../../Goldberg1984/RunningTimes/Section6.lean#L74) | none |
| `sec6:rational.karzanov` | [`nodeWeighted_rational_karzanov`](../../Goldberg1984/RunningTimes/Section6.lean#L121) | Karzanov |
| `sec6:real` | [`nodeWeighted_real`](../../Goldberg1984/RunningTimes/Section6.lean#L145) | Megiddo |
| `sec6:real.karzanov` | [`nodeWeighted_real_karzanov`](../../Goldberg1984/RunningTimes/Section6.lean#L168) | Karzanov, Megiddo |
| `sec6:ratio.capacity` | [`ratio_cutCapacity`](../../Goldberg1984/Section6.lean#L201) | none |
| `sec6:ratio.theorem1` | [`ratio_theorem1`](../../Goldberg1984/Section6.lean#L210) | none |
| `sec6:ratio.theorem2` | [`ratio_theorem2`](../../Goldberg1984/Section6.lean#L227) | none |
| `sec6:ratio.precision` | [`ratio_precision`](../../Goldberg1984/Section6.lean#L293) | none |
| `sec6:ratio.algorithm` | [`ratio_algorithm_isMaximum`](../../Goldberg1984/Section6.lean#L250) | none |
| `sec6:ratio.rational` | [`ratio_rational`](../../Goldberg1984/RunningTimes/Section6.lean#L189) | none |
| `sec6:ratio.rational.karzanov` | [`ratio_rational_karzanov`](../../Goldberg1984/RunningTimes/Section6.lean#L261) | Karzanov |
| `sec6:ratio.real` | [`ratio_real`](../../Goldberg1984/RunningTimes/Section6.lean#L286) | Megiddo |
| `sec6:ratio.real.karzanov` | [`ratio_real_karzanov`](../../Goldberg1984/RunningTimes/Section6.lean#L310) | Karzanov, Megiddo |

This table comes from [`scripts/Audit.lean`](../../scripts/Audit.lean). Karzanov's algorithm and that of Sleator and
Tarjan rest on [`External.Dinitz1970.exists_minimumCut_program`](../../Goldberg1984/External/Dinitz1970/MinimumCut.lean#L429). No proof uses the max-flow min-cut theorem: the programs
find minimum cuts, and the correctness of the phases is proved with the residual capacities of the cuts.

[`scripts/route_check.py`](../../scripts/route_check.py) compares these proofs with
[`paper_routes.tsv`](paper_routes.tsv): every proof uses, directly or through other results, those that the paper's proof
cites. The results that it uses besides are in [`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

- The solution of Picard and Queyranne [5], "in the worst case, `n` min-cut computations on networks with `n + 2` nodes"
  (p. 1): a citation for comparison, which no proof uses.
- That "many other algorithms for max-flow computation" use only additions and comparisons (p. 7), and the references for
  network flows [2] and [4], which only give context.

## 10. The paper in the literature

From the paper's own account and a search on 2026-12-26: Crossref, OpenAlex and arXiv for the papers that the report
cites and those that cite it, the web, the repository of Polytechnique Montréal, the Archive of Formal Proofs, GitHub and
the Palomar registry. The works that prove or claim something about the paper's results were read in the parts that
concern them, and the closest ones are listed. The published texts of Picard and Queyranne were not accessible: their
technical reports were read instead. No erratum and no journal version of the paper was found.

### Before the paper

- J. M. W. Rhys (1970), <https://doi.org/10.1287/mnsc.17.3.200>, and M. L. Balinski (1970),
  <https://doi.org/10.1287/mnsc.17.3.230>, solve the selection of projects that share fixed costs by a minimum cut. With
  the edges as projects and the vertices as costs, this is the question whether a density exceeds a guess. J.-C. Picard
  and H. D. Ratliff (1975), <https://doi.org/10.1002/net.3230050405>, describe a class of problems in variables with the
  values 0 and 1 that a minimum cut solves.
- W. Dinkelbach (1967), <https://doi.org/10.1287/mnsc.13.7.492>, maximizes a ratio by a sequence of problems with a
  parameter, each one with the ratio of the last solution.
- E. L. Lawler (Annals of Discrete Mathematics, 1978), <https://doi.org/10.1016/S0167-5060(08)70323-6>, finds a closed set
  of maximum ratio in a directed graph by a binary search with minimum cuts, as Picard and Queyranne describe it on p. 32
  of their report of November 1979. With the edges and the vertices of `G` as the nodes, the density is such a ratio. The
  article itself was not accessible.
- J.-C. Picard and M. Queyranne (Networks, 1982; report of April 1979), <https://doi.org/10.1002/net.3230120206>,
  <https://publications.polymtl.ca/5991/>, apply Dinkelbach's iteration to ratios of polynomials in variables with the
  values 0 and 1, among them the density of a graph, with at most `n` minimum cuts. This is reference [5].
- The same authors (INFOR, November 1982; report of November 1979), <https://doi.org/10.1080/03155986.1982.11731876>,
  <https://publications.polymtl.ca/6192/>, say on p. 34 of the report that the maximum density "can be solved in
  `O(log₂|V|)` iterations […] by using binary search", each with a minimum cut in a network with at most `|V| + 2` nodes,
  in time `O(|V|³ log|V|)`. They do not write out the network for the density, and give no proof of the bound. Section 7
  of the report (pp. 24–26) turns the maximization of a quadratic polynomial in variables with the values 0 and 1, whose
  quadratic coefficients are nonnegative, into a minimum cut in a network with two more nodes than variables, and the
  paper's network is a case of it, up to a factor and a constant. The paper does not mention this work. Its bound on the
  number of minimum cuts was therefore known, and its reference [5] covers real weights, with at most `n` minimum cuts.
  The sources read do not have the capacities `m` and `m + 2 g - d_i`, the precision `1 / (n (n - 1))`, the proofs, the
  bound for sparse graphs, or the use of Megiddo's method.

### Concurrent work

- W. H. Cunningham (Journal of the ACM, 1985; received in January 1984), <https://doi.org/10.1145/3828.3829>, computes the
  strength of a network, a ratio with the rank of the graph in the place of the number of vertices, by at most `|V|`
  "attack problems", each solved with `|E|` minimum cuts. For unit strengths, a binary search with `O(log|V|)` tests by
  matroid partitioning is enough. The article cites the survey of Picard and Queyranne, and not the paper.

No other algorithm for the maximum density itself from the years 1983 to 1985 was found.

### Since the paper

- G. Gallo, M. D. Grigoriadis and R. E. Tarjan (SIAM Journal on Computing, 1989), <https://doi.org/10.1137/0218003>, find
  a maximum density subgraph in the time of one computation of a maximum flow, `O(n m log (n² / m))`, with weights on the
  edges and the nodes as well.
- M. Charikar (APPROX 2000), <https://doi.org/10.1007/3-540-44436-X_10>, gives a linear program whose value is `D`, and
  shows that removing a vertex of least degree again and again gives a subgraph of density at least `D / 2`.
- S. Khuller and B. Saha (ICALP 2009), <https://doi.org/10.1007/978-3-642-02927-1_50>, treat another density for directed
  graphs, `|E(S, T)| / √(|S| |T|)`, with a network and a binary search like those of the paper.
- C. Tsourakakis (WWW 2015), <https://doi.org/10.1145/2736277.2741098>, counts triangles or larger cliques in the place of
  edges, and needs another network. Y. Kawase and A. Miyauchi (Algorithmica, 2018),
  <https://doi.org/10.1007/s00453-017-0400-7>, put a function of the number of vertices in the denominator.
- N. Tatti (ACM Transactions on Knowledge Discovery from Data, 2019), <https://doi.org/10.1145/3344210>, uses the minimum
  cuts of the paper's networks for all the guesses, which are nested, to decompose the graph by density.
- M. Blumenstock (dissertation, Mainz, 2020),
  <https://openscience.ub.uni-mainz.de/server/api/core/bitstreams/5abb9fe1-a703-4f1e-b4c7-f2aaa99a4c70/content>, rereads
  the paper's proofs, and treats the guess `g = D` (E4) and the constant of the weighted network (E8).
- C. Ma, Y. Fang, R. Cheng, L. V. S. Lakshmanan, W. Zhang and X. Lin (ACM Transactions on Database Systems, 2021),
  <https://doi.org/10.1145/3483940>, compute the density of Khuller and Saha with fewer guesses of the ratio `|S| / |T|` in
  practice, and with the bound `n²` for the worst case.
- C. Chekuri, K. Quanrud and M. R. Torres (SODA 2022), <https://doi.org/10.1137/1.9781611977073.64>, find a subgraph of
  density at least `(1 - ε) D` by flows in nearly linear time, and prove that a repeated version of the greedy method
  converges to `D`.
- With the maximum flow algorithms of almost linear time, of L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg and
  S. Sachdeva (FOCS 2022), <https://doi.org/10.1109/FOCS54457.2022.00064>, and J. van den Brand and others (FOCS 2023),
  <https://doi.org/10.1109/FOCS57990.2023.00037>, Theorem 3 gives a time `(n + m)^(1 + o(1))` for graphs without weights.
  E. Harb, K. Quanrud and C. Chekuri (NeurIPS 2022),
  <https://proceedings.neurips.cc/paper_files/paper/2022/hash/ac8fbba029dadca99d6b8c3f913d3ed6-Abstract-Conference.html>,
  get such a bound for the decomposition by density.
- T. Lanciano, A. Miyauchi, A. Fazzone and F. Bonchi (ACM Computing Surveys, 2024),
  <https://doi.org/10.1145/3653298>, survey the problem and its variants.

### Formalizations

No formalization of the paper's algorithm was found, nor of another exact algorithm for the maximum density, of Karzanov's
algorithm or of Megiddo's method. Of the results that the paper uses:

- [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (Lean 4) has the max-flow min-cut theorem, which is
  used here (Section 2), the phases of Dinitz's algorithm without a running time, a minimum cut by the relabel-to-front
  method in time `O(|V|³)` on a word RAM for integral capacities, the amortized analysis of splay trees, and, for a
  problem on markets, an iteration on a ratio with a bound on its number of maximum flows.
- [atlas-lean](https://github.com/facebookresearch/atlas-lean) (Lean 4) has the lemma on the phases of Dinitz's algorithm,
  the algorithm of Edmonds and Karp with a minimum cut for integral capacities, the amortized analysis of splay trees, and
  link-cut trees, as a specification and as a program with pointers, whose amortized time it states without a proof.
- The Archive of Formal Proofs (Isabelle) has flow networks and the algorithm of Edmonds and Karp, by P. Lammich and
  S. R. Sefidgar, <https://doi.org/10.1007/978-3-319-43144-4_14>, push-relabel algorithms by the same authors,
  <https://doi.org/10.1007/s10817-017-9442-4>, and splay trees with their amortized time, by T. Nipkow and H. Brinkop,
  <https://doi.org/10.1007/s10817-018-9459-3>.

None of them was used here. The machine and its program logic are adapted from
[lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992).

## 11. What's next

### Open directions

- *Real weights in almost linear time.* The maximum flow algorithms of almost linear time (Section 10) need integral
  capacities whose size is bounded by a polynomial in the size of the network. For real weights, the best bound found is
  that of Gallo, Grigoriadis and Tarjan, of the order of `n m log (n² / m)`. One maximum flow with real capacities takes
  `O(n m)` operations (J. B. Orlin, STOC 2013, <https://doi.org/10.1145/2488608.2488705>), and a better power of `n m` is an
  open problem, on which D. Dadush, J. B. Orlin, A. Sidford and L. A. Végh (SODA 2026),
  <https://doi.org/10.1137/1.9781611978971.7>, make progress for special networks. The aim is an exact algorithm for the
  density with `(n + m)^(1 + o(1))` operations on real numbers. For the first density of Section 6 it would also decide
  whether demands `b_i` with the sum `0` can be routed in an undirected network with real capacities `c_e`: with the
  weights `2 c_e` on the edges and `B - b_i` less the sum of `c_e` over the edges at `i` on the nodes, the density of a set
  `X` is `B` less `(c(∂X) + b(X)) / |X|`, where `c(∂X)` is the capacity of the edges that leave `X`, so that the maximum
  density is `B` if and only if they can.
- *The cost in operations on digits.* The bound `O(l n³)` of Section 5 counts additions and comparisons of numbers of
  `O(l)` digits (E10), so that it gives `O(l² n³)` operations on digits. The aim is a better bound. `D` itself can need
  about `l` digits, for example when the denominators of the weights are different primes, so that long numbers cannot be
  avoided altogether. For integral capacities up to `U`, the maximum flow algorithms of almost linear time take
  `m^(1 + o(1)) log U`.
- *The other density of directed graphs.* For `|E(S, T)| / √(|S| |T|)`, Khuller and Saha compute one flow with a parameter
  for each of the `O(n²)` values of `|S| / |T|`, and ask how to avoid the guess of this ratio. No exact algorithm with a
  better bound for the worst case was found (Section 10). The aim is one, or a reason why there is none.

### Simpler proofs

| Result | The paper's argument | A simpler one | What it saves | Checked |
| --- | --- | --- | --- | --- |
| Theorem 1 and the remark to it | the capacity of a cut with `V₁ ≠ ∅` in terms of the density `D₁`, after a division by `\|V₁\|`, and the cut `S = {s}` apart | without the division, `c(S, T) = m \|V\| + 2 (g \|V₁\| - e(V₁))` for every cut, where `e(V₁)` is the number of edges inside `V₁`. A minimum cut is then a set `V₁` with the least value of `g \|V₁\| - e(V₁)`, which is `0` for `V₁ = ∅`: this least value is negative if and only if `g < D`, and for `g = D` it is `0`, also at a subgraph of maximum density | the case `V₁ = ∅`, and the separate argument for the remark | the formula in Lean ([`cutCapacity_guessNetwork`](../../Goldberg1984/General.lean#L233)), the rest on paper |
| The versions of Sections 5 and 6 | one after the other, "it is straightforward to see that all the above results go through" | one argument for the density `(w(E₁) + a(V₁)) / b(V₁)` with `b > 0`, for any precision `δ` that separates two values of it | the repetition | in Lean ([`general_theorem1`](../../Goldberg1984/Densities.lean#L112), [`isMaximum_of_search`](../../Goldberg1984/Densities.lean#L176)) |
| The algorithm for real weights | Megiddo's method, with one minimum cut for each comparison of the algorithm for the minimum cut: `O(n⁶)` | the iteration of Picard and Queyranne, the paper's reference [5], in the paper's network with `W` on the arcs from the source (E8). The first guess is the density of `G`, the next one is the density of the last `V₁`, and the iteration stops when the least capacity is `W n`. Since `w(A) - g \|A\|`, for the weight `w(A)` of the edges inside `A`, is supermodular in `A` and the guesses increase, each set is strictly inside the last one, whatever minimum cuts are found. There are at most `n` of them, and the time is `O(n⁴)`. Gallo, Grigoriadis and Tarjan (Section 10) run this iteration in the time of one flow | the simulation, the maximal set `S`, and the condition that the algorithm for the minimum cut only adds and compares | on paper |
| The number of minimum cuts for graphs without weights | a binary search, whose precision comes from Theorem 2 | the same iteration, which takes at most `3 + 3 log n / log (27/4)` minimum cuts, about `1.09 log₂ n + 3`. Let `S_1, S_2, …` be its sets with a positive value `h_i = e(S_i) - g \|S_i\|`, and `r_i = \|S_{i+1}\| / \|S_i\|`. Then `h_{i+1} ≤ (1 - r_i) h_i`, the first value is at most `D n`, and the last one is at least `1 / a`, for the size `a ≥ 2 D` of the set before the last. So the product of the numbers `r_i² (1 - r_i)`, without the last `i`, is at least `2 / n³`, and each one is at most `4 / 27` | Theorem 2 and the precision, and the case of an empty `V₁` at the end | on paper |

### The formalization

- [`Goldberg1984/External/`](../../Goldberg1984/External/README.md) has verified programs, with their running times, for a
  blocking flow (Karzanov, and Sleator and Tarjan) and for a minimum cut from blocking flows. They are stated for any
  network, and another formalization that needs minimum cuts can use them. A program for a maximum flow would need the
  flow as its result: the programs here keep only the residual capacities.
- The specification of the dynamic trees, [`DynamicTrees.lean`](../../Goldberg1984/External/SleatorTarjan1983/DynamicTrees.lean),
  does not depend on flows, and the simulation of Megiddo,
  [`Parametric.lean`](../../Goldberg1984/External/Megiddo1979/Parametric.lean), holds for every program that only adds,
  subtracts and compares.
- [`Goldberg1984/Machine/`](../../Goldberg1984/Machine) extends the machine of lean4-nagamochi1992 with the
  subtraction, multiplication and division of real numbers, a count of the comparisons, a renaming of the memory that runs one program inside another
  ([`Rename.lean`](../../Goldberg1984/Machine/Rename.lean)), and a bound for what a program can read
  ([`Reads.lean`](../../Goldberg1984/Machine/Reads.lean)). It is about programs only, and could become a library that the
  papers with algorithms share, once the definitions of the machine are apart from those of the paper in
  [`Defs.lean`](../../Goldberg1984/Defs.lean).
- [`Goldberg1984/Basic/`](../../Goldberg1984/Basic/README.md) has lemmas on sums over the edges of a simple graph and on
  fractions with bounded denominators, which could go to Mathlib, next to `SimpleGraph.DegreeSum` and in the files on
  ordered fields.
- The iteration of Picard and Queyranne, with its bound of `n` minimum cuts, could be proved with
  [`Densities.lean`](../../Goldberg1984/Densities.lean) and the programs of
  [`Programs/`](../../Goldberg1984/Programs), and would give the bound `O(n⁴)` in the place of `O(n⁶)` for real weights.
