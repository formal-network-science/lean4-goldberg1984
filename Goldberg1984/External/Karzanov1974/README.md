# Karzanov's algorithm

A. V. Karzanov, "Determining the maximal flow in a network by the method of preflows", Soviet
Mathematics Doklady 15 (1974) 434–437. The Russian original is «Нахождение максимального потока в сети
методом предпотоков», Доклады Академии наук СССР 215 (1974) 49–52, and the lemmas and the properties below
have the numbers of the original. The article gives a blocking flow of the network of the
shortest paths, for a network with `n` vertices, in `O(n²)` steps. By Dinitz's reduction to at most
`n - 1` such problems, a maximum flow is found in `O(n³)` steps.

## The use in the paper

Section 4 of the paper takes from it a minimum capacity cut in a network with `k` vertices in `O(k³)`
steps, and gets a maximum density subgraph in `O(n³ log n)` time. Sections 5 and 6 use it in the same way
for weighted graphs.

| Statement | Lean |
| --- | --- |
| a blocking flow in the layered network of a residual network with `k` nodes and `A` arcs, in `O(k² + A)` steps | `exists_blockingFlow_program` in [`BlockingFlow.lean`](BlockingFlow.lean) |
| a minimum cut `(S, T)` with a maximal set `S`, in a network with `v` vertices, in `O(v³)` steps | `exists_minimumCut_program` in [`MinimumCut.lean`](MinimumCut.lean) |

Both programs only add, subtract and compare capacities. The first statement is that of the article. The
second one comes from it by the phases of [`Dinitz1970`](../Dinitz1970/README.md), with at most `v²` arcs, one
for each pair of nodes. The article speaks of a maximum flow and not of cuts: the minimum cut and its maximal
set `S` are supplied there.

## The argument

A preflow is a function on the arcs, between `0` and the capacities (P1), for which at least as much enters
a node as leaves it (P2), and for which the nodes with an excess (P3) and the source (P4) are blocked: each
path from them to the sink has a saturated arc. A preflow without excess is a blocking flow.

The algorithm first saturates the arcs that leave the source. An iteration then has two parts:

1. The nodes send their excess, in the order of the levels. Each one fills its arcs one after the other,
   and passes over those that are saturated or closed. Each amount sent is an *addition*, and a node has
   the list of the additions that it received.
2. In the last level that has nodes with an excess, these nodes are balanced: the arcs that enter them are
   closed, and they return their excess by undoing their additions, from the last one backwards.

The algorithm stops when no node has an excess.

| Source | Lean |
| --- | --- |
| P1 and P2 | the fields `nonneg`, `le`, `excess` and `excess_nonneg` of `Good` |
| P3, P4, and the statement 2°: closed arcs are blocked | `Good.blocked`, for the nodes that have passed over all their arcs |
| if a preflow has no excess, it is a blocking flow | `Good.isBlockingFlow` |
| Lemma 1, that these properties are kept, and that blocked nodes stay blocked | `Good.send`, `Good.pass`, `Good.close`, `Good.undo`, `Good.forget`, and `wp_advance` and `wp_balance` for the two parts of an iteration; a node that has passed over all its arcs keeps this property |
| Lemma 1, statement 1°: after an iteration, no node has an excess in the levels from the balanced one on | the field `visited` of `Balancing` |
| Lemma 1, statement 3°: the arcs in the list of a node, except perhaps the first one, have no flow | not needed |
| Lemma 2: only additions of the last iteration that reached the level are undone | a variant: only additions made since the node was last seen without an excess are undone (the field `excess_le` of `Good`, and `Good.exists_fresh`) |
| Theorem: each node is balanced at most once | `Balancing.node`, `wp_balance` |
| Lemma 3: an arc is saturated by an addition at most once, and a node makes at most one addition that does not saturate an arc in an iteration | `State.saved`, `wp_tryArc`, `wp_sendExcess` |

The article states its lemmas without proofs. The proofs here rest on two invariants. An arc that its tail
has passed over is saturated or closed, and a closed node has passed over all its arcs, so that a path of
unsaturated arcs from a closed node, or from the source, only meets closed nodes and does not reach the
sink. For Lemma 2, the state of the proof has the list of the additions made to a node since it was last seen
without an excess, which the program does not keep: its lists have all the additions, as in the source. What
the other nodes received since then from a node, with its excess, is at most what it received since then. So a node with an excess can return all of it by undoing these additions, and none of
them comes from a node that was balanced before, because a balanced node sends nothing.

For the time, each node costs a constant in each part of an iteration, there are at most `k + 1`
iterations, and the other steps are paid by the arcs that are passed over and by the additions that are
undone.

The programs differ from the source in these points:

- The nodes may include dead ends, which are on no shortest path from the source to the sink. Their excess
  is balanced as that of the other nodes.
- The first part of an iteration visits the nodes of every level. The source starts at the level before the
  one that was balanced last. The nodes of the levels before have nothing to send.
- A closed arc is passed over when its tail reaches it. The source takes it out of the list of its tail at
  once.
- An addition that is undone in part leaves the list. The list is not used again, because its node is
  balanced only once.

| Module | Contents |
| --- | --- |
| [`Preflow.lean`](Preflow.lean) | the states of the algorithm and its elementary steps, as mathematics |
| [`Code.lean`](Code.lean) | the program |
| [`Representation.lean`](Representation.lean) | the states in the memory of the machine, and the steps that are saved for the arcs and the additions |
| [`Steps.lean`](Steps.lean) | sending flow, undoing an addition, and balancing a node |
| [`Start.lean`](Start.lean) | the initial values and the arcs that leave the source |
| [`Iteration.lean`](Iteration.lean) | the two parts of an iteration |
| [`BlockingFlow.lean`](BlockingFlow.lean) | the program finds a blocking flow in `O(k² + A)` steps |
| [`MinimumCut.lean`](MinimumCut.lean) | a minimum cut in `O(v³)` steps |
