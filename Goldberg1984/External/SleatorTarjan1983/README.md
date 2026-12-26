# Minimum cuts with dynamic trees

D. D. Sleator and R. E. Tarjan, "A data structure for dynamic trees", Journal of Computer and System
Sciences 26 (1983) 362-391, <https://doi.org/10.1016/0022-0000(83)90006-5>. The part used here is the
passage "Network Flow" of its Section 6: with trees that support the operations `root`, `cost`,
`mincost`, `update`, `link` and `cut` in `O(log n)` amortized time, a blocking flow of an acyclic
network with `n` vertices and `m` edges is found in `O(m log n)` time, and a maximum flow in
`O(n m log n)` time.

## The use in the paper

Section 4 of the paper takes the time `M(v, e) = O(v e log v)` of a minimum cut computation from
D. D. Sleator's dissertation (Stanford University, 1980). The dissertation was not accessible, and the
algorithm here is that of the article above. The paper gets a maximum density subgraph in `O(n (n + m) log(n) log(n + m))` time.

`exists_minimumCut_program` in [`MinimumCut.lean`](MinimumCut.lean) says: there is a program that finds
a minimum cut `(S, T)` with a maximal set `S`, in every network with `v` vertices and `e` arcs, in
`O(v (v + e) log v)` steps. This is `O(v e log v)` when `v = O(e)`, as in the networks of the paper.
The program only adds, subtracts and compares capacities.

## The algorithm for a blocking flow

It is stated in [`BlockingFlow.lean`](BlockingFlow.lean) as `exists_blockingFlow_program`, for the
layered network of a phase of Dinitz's algorithm ([`Dinitz1970`](../Dinitz1970/README.md)) with `k`
nodes and `A` arcs: `O((k + A) log k)` steps. The source has it for any acyclic network, in `O(m log n)`
time (p. 388). The forest has at most one arc out of each node, the one
on which the search for a path to the sink advances, and the cost of an edge is the unused capacity of
its arc.

| Step of the source | Lean |
| --- | --- |
| Step 1: `v = root(s)` | `step`, `wp_step` |
| Step 2: select an edge `(v, w)` out of `v`, and `link(v, w, capacity)` | `extend`, `wp_extend`, `SearchInv.link` |
| Step 3: when `v` has no edge left, delete the edges into `v` and cut those of the forest | `retreat`, `wp_retreat`, `SearchInv.die`, `SearchInv.cut` |
| Step 3, when `v = s`: compute the unused capacity of the edges of the forest, and stop | `finish`, `wp_finish`, `SearchInv.isBlockingFlow` |
| Step 4: `u = mincost(s)`, `update(s, -cost(u))` | `augment`, `wp_augment`, `SearchInv.augment` |
| Step 5: while the least cost on the path from `s` is `0`, cut its edge | `saturate`, `wp_saturate`, `SearchInv.cut` |
| "the algorithm requires `O(m)` dynamic tree operations" | `potential`, `potential_le`, `blockingFlow_spec` |

The source leaves the correctness to the reader. The invariant is `SearchInv`: the values
`capacity - cost` on the edges of the forest and the recorded values on the other arcs are a flow, and an
arc of the layered network that has been examined is an edge of the forest, or saturated, or leads to a
dead node, one that is not the sink and whose arcs have all been examined and are not in the forest. An
unsaturated arc of a dead node leads to a dead node. At the end the source is dead, so that a path of
unsaturated arcs from the source does not reach the sink.

For the time, each arc is examined, joined to the forest and deleted at most once, each node dies at most
once, and each augmentation deletes an arc. The potential of the search counts what is left of each.

The program differs from the text of the source in these points:

- After a deletion in Step 5, the source may have become a root, and `mincost(s)` is not defined for a
  root. The program tests this and goes to Step 1.
- Step 3 deletes all the edges into `v`. The program marks `v` as dead, so that Step 2 leaves an edge
  into it when it examines it, and it goes through the edges into `v` only to cut those of the forest.
- Whether an arc of the residual network is in the layered network is tested when it is examined.

## The dynamic trees

[`DynamicTrees.lean`](DynamicTrees.lean) says what the operations do and what they cost, as the
structure `DynamicTrees`: the programs of the operations, the relation between the memory and the forest
that it holds, and the amortized times. `exists_blockingFlow_program` holds for every such structure,
and `nonempty_dynamicTrees` in [`Construction.lean`](Construction.lean) says that there is one. The
operations `parent` and `evert` of the source are left out, since the algorithm does not use them.

The source partitions each tree into solid paths, and keeps the paths as biased binary trees. The trees
here are those of a later article of the same authors, "Self-adjusting binary search trees", Journal of the
ACM 32 (1985) 652-686, <https://doi.org/10.1145/3828.3835>, Section 6: the solid paths are kept as splay
trees, and the amortized time comes from the access lemma (Lemma 1) for the virtual trees that the splay
trees form together.

| Step | Lean |
| --- | --- |
| a forest as a virtual tree, with one binary tree for each solid path | `Represents`, `Rep` |
| rotations keep the symmetric order | `rotProg`, [`Splay/Rotate.lean`](Splay/Rotate.lean) |
| the access lemma | its steps in [`Splay/Access.lean`](Splay/Access.lean), and `splayProg_within` in [`Splay/Programs.lean`](Splay/Programs.lean) for a splaying |
| `expose(v)`: one solid path from `v` to the root | `exposeProg`, [`LinkCut/Expose.lean`](LinkCut/Expose.lean) |
| the operations `root`, `cost`, `mincost`, `update`, `link`, `cut` | [`LinkCut/Operations.lean`](LinkCut/Operations.lean), [`LinkCut/Changes.lean`](LinkCut/Changes.lean) |

The trees differ from those of the second article in these points:

- The rank of a node is the binary logarithm of its size rounded down, because the potentials here are
  natural numbers, like the numbers of steps. By a remark of the article (p. 659), the first analysis of its
  authors had this logarithm ("Self-adjusting binary trees", STOC 1983, 235-245,
  <https://doi.org/10.1145/800061.808752>).
- The costs belong to the edges, as in the article of 1983, and not to the nodes. The cost of an edge is
  stored at its lower node, and the root of a tree has none. So `mincost` moves the root of the tree to the
  root of the binary tree of the path, and reads the least cost of the other nodes, which its right child
  stores. The `find min` of 1985 walks down to the node of least cost and splays it.
- `expose` also cuts off the part of the solid path below its node, as that of 1983 does (p. 369), so that the
  binary tree of the node has only the path to the root.
- The symmetric order of a binary tree goes from the top of its path to the bottom. The article has the
  opposite order, and says that Tarjan's book of 1983 has this one (p. 678).
- The first two passes of a splaying in the virtual tree are one loop.
- Each node also stores the first node of its binary tree, which gives `root` without a walk, and the
  first node of least cost.

| Module | Contents |
| --- | --- |
| [`Flow/Paths.lean`](Flow/Paths.lean) | the path from a node to the root of its tree |
| [`Flow/Invariant.lean`](Flow/Invariant.lean) | the invariant of the search, and the steps that preserve it |
| [`Flow/Potential.lean`](Flow/Potential.lean) | the number of the operations |
| [`Flow/Code.lean`](Flow/Code.lean) | the program |
| [`Flow/State.lean`](Flow/State.lean) | the state of the search in the memory |
| [`Flow/Extend.lean`](Flow/Extend.lean) | Step 2 |
| [`Flow/Retreat.lean`](Flow/Retreat.lean) | Step 3 |
| [`Flow/Augment.lean`](Flow/Augment.lean) | Steps 4 and 5 |
| [`Flow/Search.lean`](Flow/Search.lean) | the preparation, the loop, and the flow at the end |
| [`Splay/Tree.lean`](Splay/Tree.lean) | virtual trees, the sizes of their nodes and their symmetric orders |
| [`Splay/Rotate.lean`](Splay/Rotate.lean) | rotations |
| [`Splay/Access.lean`](Splay/Access.lean) | the potential, and the access lemma for each step of a splaying |
| [`Splay/Memory.lean`](Splay/Memory.lean) | the virtual trees in the memory |
| [`Splay/Programs.lean`](Splay/Programs.lean) | the programs for a rotation and for splaying, and the access lemma for a splaying |
| [`LinkCut/Paths.lean`](LinkCut/Paths.lean) | the solid paths of a virtual tree |
| [`LinkCut/Expose.lean`](LinkCut/Expose.lean) | the program `expose` and its amortized time |
| [`LinkCut/Forest.lean`](LinkCut/Forest.lean) | the paths of a forest, and its changes |
| [`LinkCut/Operations.lean`](LinkCut/Operations.lean) | `root`, `cost`, `mincost` and `update` |
| [`LinkCut/Changes.lean`](LinkCut/Changes.lean) | the initial forest, `link` and `cut` |
| [`DynamicTrees.lean`](DynamicTrees.lean) | the operations and their times |
| [`Construction.lean`](Construction.lean) | dynamic trees exist |
| [`BlockingFlow.lean`](BlockingFlow.lean) | the theorem on blocking flows |
| [`MinimumCut.lean`](MinimumCut.lean) | the theorem on minimum cuts |
