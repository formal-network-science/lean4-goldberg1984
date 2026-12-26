# Minimum cuts by blocking flows

E. A. Dinitz (Dinic), "Algorithm for solution of a problem of maximum flow in networks with power
estimation", Soviet Mathematics Doklady 11 (1970) 1277–1280. The flow is increased along shortest
paths of the residual network. All of them are in the *referent*, the union of the shortest paths from
the source to the sink, which loses arcs until no path is left in it, and the distance from the source
to the sink then increases. The number of different distances is at most the number of nodes.

The paper takes the running time `M(v, e)` of a minimum cut computation from Karzanov and from Sleator
and Tarjan (Sections 4 and 5). Both algorithms find a blocking flow for each distance, so that this
directory has what they share. `exists_minimumCut_program` in
[`MinimumCut.lean`](MinimumCut.lean) says: from a program that finds a blocking flow in a residual
network with `k` nodes and `A` arcs in `T(k, A)` steps, one gets a program that finds a minimum cut
`(S, T)` in a network with `v` vertices and `e` edges in `O(v (T(v, 2 e) + v + e))` steps. Its set `S` is
maximal, and it only adds, subtracts and compares capacities, as Section 5 of the paper asks.

## The argument

- [`BlockingFlow.lean`](BlockingFlow.lean): the residual network, its levels, the layered network and
  its blocking flows, their places in the memory of the machine, and the specification
  `FindsBlockingFlow` of a program for a phase.
- [`Phases.lean`](Phases.lean): the mathematics. A flow of value `x` takes `x` from the residual capacity
  of each cut (`cap_augment`), so that the residual capacities of the cuts are their capacities minus the
  value of the flow found so far. A blocking flow increases the distance from the source to the sink
  (`IsBlockingFlow.level_sink_lt`): the arcs that the flow adds to the residual network are opposite to
  arcs of the layered network, so that they lead from a level to the previous one, and a path of the same
  length would be a path of the layered network without a saturated arc.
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

## Differences from the source

Y. Dinitz describes his algorithm and its later forms in "Dinitz' algorithm: the original version and
Even's version", Lecture Notes in Computer Science 3895 (2006) 218–240,
<https://doi.org/10.1007/11685654_10>.

- Dinitz increases the flow along one path at a time. The sum of the flows of one distance is a blocking
  flow, and Karzanov (1974) finds it by another method. The programs here find one blocking flow for each
  distance, since both algorithms that the paper cites do so.
- For this reason the distance increases by another argument than that of the lemma of 1970, which is about
  one path. The argument here follows the levels of the network before the flow, as the account of 2006
  does (Section 2.3, Proposition 1). The statement for a blocking flow is that of Even and Itai, by the
  same account (Section 3).
- The layered network has the arcs of all the shortest paths from the source, up to the level of the sink,
  and so has dead ends. The referent has none, nor has the network of Karzanov. One search instead of two
  is enough for it. By the account of 2006, this form too is that of Even and Itai.
- The article finds a maximum flow. The residual capacities of the cuts, the search from the sink and the
  maximal set `S` are supplied here, for Section 5 of the paper.
