# Minimum cuts by blocking flows

E. A. Dinitz (Dinic), "Algorithm for solution of a problem of maximum flow in networks with power
estimation", Soviet Mathematics Doklady 11 (1970) 1277–1280. The flow is increased along shortest
paths of the residual network. All of them are in the *referent*, the union of the shortest paths from
the source to the sink, which loses arcs until no path is left in it, and the distance from the source
to the sink then increases. The number of different distances is at most the number of nodes.

Dinitz increases the flow along one path at a time. Karzanov (1974) finds the sum of the flows of one
distance by another method: a blocking flow of the layered network, which is the referent with its dead
ends. The programs here are organized in this way, with one blocking flow for each distance.

The paper takes the running time `M(v, e)` of a minimum cut computation from Karzanov and from Sleator
and Tarjan (Sections 4 and 5). Both algorithms are methods for the blocking flow of a phase of Dinitz's
algorithm, so that this directory has what they share. `exists_minimumCut_program` in
[`MinimumCut.lean`](MinimumCut.lean) says: from a program that finds a blocking flow in a residual
network with `k` nodes and `A` arcs in `T(k, A)` steps, one gets a program that finds a minimum cut
`(S, T)` in a network with `v` vertices and `e` edges in `O(v (T(v, 2 e) + v + e))` steps. Its set `S` is
maximal, as the remark to Theorem 1 and Section 5 ask, and it only adds, subtracts and compares
capacities, as Megiddo's method in Section 5 asks.

## The argument

- [`BlockingFlow.lean`](BlockingFlow.lean): the residual network, its levels, the layered network and
  its blocking flows, their places in the memory of the machine, and the specification
  `FindsBlockingFlow` of a program for a phase.
- [`Phases.lean`](Phases.lean): the mathematics. A flow of value `x` takes `x` from the residual capacity
  of each cut (`cap_augment`), so that the residual capacities of the cuts are their capacities minus the
  value of the flow found so far. A blocking flow increases the distance from the source to the sink
  (`IsBlockingFlow.level_sink_lt`). The argument is that of Dinitz's lemma, applied to all the paths of
  one distance at once: the arcs that the flow adds to the residual network are opposite to arcs of the
  layered network, so that they lead from a level to the previous one, and a path of the same length
  would be a path of the layered network without a saturated arc.
- [`Search.lean`](Search.lean): the breadth-first search, with a queue and the lists of the arcs that
  leave the nodes, in `O(k + A)` steps.
- [`Build.lean`](Build.lean): the residual network of the flow zero. The arc `e` gives the arcs `2 e` and
  `2 e + 1`, which are the reverses of each other.
- [`MinimumCut.lean`](MinimumCut.lean): the program. The distance from the source to the sink is less
  than `v` as long as the source reaches the sink, and each phase increases it, which bounds the number of
  phases by `v`. When the source does not reach the sink, some cut has the residual capacity `0`, so that
  the minimum cuts are the cuts that no arc of positive residual capacity leaves. A search from the sink
  through the reverse arcs finds the nodes that reach it, and the other nodes are the largest set of such a
  cut (`maximal_isMinimumCut`).
