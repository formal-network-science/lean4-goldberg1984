module

public import Goldberg1984.Section3
public import Goldberg1984.Programs.BinarySearch
public import Goldberg1984.External.Karzanov1974.MinimumCut
public import Goldberg1984.External.SleatorTarjan1983.MinimumCut
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs

/-! # The running times of Section 4

The programs read the graph as `Memory.HoldsGraph` says, and mark the vertices of `V₁` in the array
`S`. -/

@[expose] public section

namespace Goldberg1984

/-- **Section 4** (`thm:3.vertices`). The network of Section 2 has `n + 2` vertices. -/
theorem card_node {V : Type*} [Finite V] : Nat.card (Node V) = Nat.card V + 2 := by
  sorry

/-- **Section 4** (`thm:3.edges`). The network of Section 2 has `2 m + 2 n` edges. -/
theorem ncard_arcs_network {V : Type*} [Finite V] (G : SimpleGraph V) (g : ℝ) :
    (network G g).arcs.ncard = 2 * G.edgeSet.ncard + 2 * Nat.card V := by
  sorry

/-- **Theorem 3** (`thm:3`). Let `M(v, e)` be the time required to find a minimum capacity cut in a
network with `v` vertices and `e` edges. Then the algorithm runs in time `O(M(n + 2, 2 n + 2 m) log
n)`, which is the bound of its proof. The program returns the result of a run of the algorithm, and
also a maximum density subgraph when `G` has no edges, where the algorithm returns the empty graph.
-/
theorem theorem3 {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M (n + 2) (2 * (n + G.edgeSet.ncard)) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  sorry

/-- **Theorem 3** (`thm:3.printed`). As printed: the time is `O(M(n, n + m) log n)`, when `M`
satisfies the condition that the paper uses, that it grows by a constant factor at most from `(v,
e)` to `(v + 2, 2 e)`. -/
theorem theorem3_printed {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) {c : ℕ}
    (hM : ∀ v e, 2 ≤ v → v ≤ e → M (v + 2) (2 * e) ≤ c * M v e) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M n (n + G.edgeSet.ncard) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  sorry

/-- **Section 4** (`sec4:karzanov`). With Karzanov's algorithm, "we can find a maximum density
subgraph in time `O(n³ log n)`". -/
theorem running_time_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n ^ 3 * Nat.log 2 n) ∧ IsMaximum density (induced G (s'.marked n)) := by
  sorry

/-- **Section 4** (`sec4:sleator-tarjan`). With the algorithm of Sleator and Tarjan, the time is
`O(n (n + m) log n log (n + m))`. -/
theorem running_time_sleatorTarjan :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n * (n + G.edgeSet.ncard) * Nat.log 2 n * Nat.log 2 (n + G.edgeSet.ncard)) ∧
          IsMaximum density (induced G (s'.marked n)) := by
  sorry

/-- **Section 4** (`sec4:sparse`). The second bound "is better for sparse graphs": it is of a
smaller order than `n³ log n` when `(n + m) log (n + m)` is of a smaller order than `n²`. -/
theorem sleatorTarjan_isLittleO {m : ℕ → ℕ}
    (hm : (fun n : ℕ => ((n + m n : ℕ) : ℝ) * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 2) :
    (fun n : ℕ => (n : ℝ) * (n + m n) * Real.logb 2 n * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 3 * Real.logb 2 n := by
  sorry

/-- **Section 4** (`sec4:sparse.linear`). In particular the second bound is better when the number
of edges is at most in proportion to that of the vertices. -/
theorem sleatorTarjan_isLittleO_of_linear {m : ℕ → ℕ} {c : ℕ} (hm : ∀ n, m n ≤ c * n) :
    (fun n : ℕ => (n : ℝ) * (n + m n) * Real.logb 2 n * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 3 * Real.logb 2 n := by
  sorry

end Goldberg1984
