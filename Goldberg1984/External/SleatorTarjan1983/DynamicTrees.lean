module

public import Goldberg1984.Machine.Rename

/-! # Dynamic trees

Sleator and Tarjan, "A data structure for dynamic trees", J. Comput. System Sci. 26 (1983), 362-391.
A forest of rooted trees on the nodes `0, …, k - 1`, where each node that is not a root has a cost,
the cost of the edge to its parent, with operations that take `O(log k)` amortized time. This file
says what the operations do and what they cost. The programs of the operations read and assign the
registers `b.x.v` and `b.x.w` (nodes), `b.x.c` (a cost) and `b.x.k` (the number of nodes), and names
with the prefix `b.y.`.

The operations are those that the network flow algorithm of the article uses. `min` and `add` are
its `mincost` and `update`; `min` also gives the least cost, and `cut` does not give the cost of the
edge that it removes. Its operations `parent` and `evert` are left out. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984

/-- A forest: the parents of the nodes, and their costs. -/
structure Forest where
  parent : ℕ → Option ℕ
  cost : ℕ → ℝ

namespace Forest

/-- `l` is the path from `v` to the root of its tree. -/
inductive IsPath (F : Forest) : ℕ → List ℕ → Prop
  | root {v : ℕ} (h : F.parent v = none) : IsPath F v [v]
  | step {v w : ℕ} {l : List ℕ} (h : F.parent v = some w) (rest : IsPath F w l) :
      IsPath F v (v :: l)

/-- `F` is a forest on the nodes `0, …, k - 1`. -/
structure IsForest (F : Forest) (k : ℕ) : Prop where
  lt : ∀ v w, F.parent v = some w → v < k ∧ w < k
  path : ∀ v < k, ∃ l, F.IsPath v l

/-- The forest after `link(v, w, c)`: the root `v` becomes a child of `w`, with the cost `c`. -/
def link (F : Forest) (v w : ℕ) (c : ℝ) : Forest where
  parent := Function.update F.parent v (some w)
  cost := Function.update F.cost v c

/-- The forest after `cut(v)`: `v` becomes a root. -/
def cut (F : Forest) (v : ℕ) : Forest where
  parent := Function.update F.parent v none
  cost := F.cost

/-- The forest after `update(v, c)`: `c` is added to the costs on the path `l` from `v` to its
root. -/
noncomputable def add (F : Forest) (l : List ℕ) (c : ℝ) : Forest where
  parent := F.parent
  cost x := if x ∈ l.dropLast then F.cost x + c else F.cost x

end Forest

/-- The names of the operations: those of their arguments and of the data structure. -/
def treeNames : Set String := named "b.x." ∪ named "b.y."

/-- The operation `P` takes the memory `s`, which holds a forest with the potential `φ`, to one with
the property `R`, in the amortized time `T`. -/
def Amortized (P : Program) (s : Memory) (φ T : ℕ) (R : Memory → ℕ → Prop) : Prop :=
  ∃ t q s' φ', Runs P s t q s' ∧ t + φ' ≤ φ + T ∧ R s' φ'

/-- Dynamic trees: a program for each operation, and the relation `Rep k s F φ` between the memory
`s` and the forest `F` on `k` nodes that it holds, with the potential `φ`. -/
structure DynamicTrees where
  init : Program
  root : Program
  cost : Program
  min : Program
  add : Program
  link : Program
  cut : Program
  Rep : ℕ → Memory → Forest → ℕ → Prop
  /-- The constant of the running times. -/
  C : ℕ
  isAdditive : ∀ P ∈ [init, root, cost, min, add, link, cut], P.IsAdditive
  writesIn : ∀ P ∈ [init, root, cost, min, add, link, cut], P.WritesIn treeNames
  /-- The arguments of the operations are not part of the representation. -/
  congr : ∀ {k s s' F φ}, Rep k s F φ → AgreeOff (named "b.y.")ᶜ s s' → Rep k s' F φ
  isForest : ∀ {k s F φ}, Rep k s F φ → F.IsForest k
  init_spec : ∀ s, Amortized init s 0 (C * (s.nat "b.x.k" + 1)) fun s' φ' =>
    ∀ F : Forest, (∀ v, F.parent v = none) → Rep (s.nat "b.x.k") s' F φ'
  root_spec : ∀ {k s F φ l}, Rep k s F φ → s.nat "b.x.v" < k → F.IsPath (s.nat "b.x.v") l →
    Amortized root s φ (C * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' F φ' ∧ l.getLast? = some (s'.nat "b.x.w")
  cost_spec : ∀ {k s F φ}, Rep k s F φ → s.nat "b.x.v" < k → F.parent (s.nat "b.x.v") ≠ none →
    Amortized cost s φ (C * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' F φ' ∧ s'.real "b.x.c" = F.cost (s.nat "b.x.v")
  /-- `mincost(v)`: the node closest to the root with the least cost. -/
  min_spec : ∀ {k s F φ l}, Rep k s F φ → s.nat "b.x.v" < k → F.IsPath (s.nat "b.x.v") l →
    F.parent (s.nat "b.x.v") ≠ none →
      Amortized min s φ (C * (Nat.log 2 k + 1)) fun s' φ' =>
        Rep k s' F φ' ∧ s'.real "b.x.c" = F.cost (s'.nat "b.x.w") ∧
          ∃ l₁ l₂, l.dropLast = l₁ ++ s'.nat "b.x.w" :: l₂ ∧
            (∀ x ∈ l₁, F.cost (s'.nat "b.x.w") ≤ F.cost x) ∧
              ∀ x ∈ l₂, F.cost (s'.nat "b.x.w") < F.cost x
  add_spec : ∀ {k s F φ l}, Rep k s F φ → s.nat "b.x.v" < k → F.IsPath (s.nat "b.x.v") l →
    Amortized add s φ (C * (Nat.log 2 k + 1)) fun s' φ' => Rep k s' (F.add l (s.real "b.x.c")) φ'
  link_spec : ∀ {k s F φ l}, Rep k s F φ → s.nat "b.x.v" < k → s.nat "b.x.w" < k →
    F.parent (s.nat "b.x.v") = none → F.IsPath (s.nat "b.x.w") l → s.nat "b.x.v" ∉ l →
      Amortized link s φ (C * (Nat.log 2 k + 1)) fun s' φ' =>
        Rep k s' (F.link (s.nat "b.x.v") (s.nat "b.x.w") (s.real "b.x.c")) φ'
  cut_spec : ∀ {k s F φ}, Rep k s F φ → s.nat "b.x.v" < k → F.parent (s.nat "b.x.v") ≠ none →
    Amortized cut s φ (C * (Nat.log 2 k + 1)) fun s' φ' => Rep k s' (F.cut (s.nat "b.x.v")) φ'

end External.SleatorTarjan1983
