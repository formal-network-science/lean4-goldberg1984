module

public import Goldberg1984.Section2

/-! # Section 3: the algorithm -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}

/-- **Section 3** (`sec3:values.density`). The density of a subgraph is one of the numbers `m' / n'`
with `0 ≤ m' ≤ m` and `1 ≤ n' ≤ n`. -/
theorem density_mem [Finite V] {H : G.Subgraph} (hH : H.verts.Nonempty) :
    ∃ m' n' : ℕ, m' ≤ G.edgeSet.ncard ∧ 1 ≤ n' ∧ n' ≤ Nat.card V ∧ density H = m' / n' := by
  sorry

/-- **Section 3** (`sec3:values`). `D ∈ {m' / n' | 0 ≤ m' ≤ m, 1 ≤ n' ≤ n}`. -/
theorem maximum_density_mem [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ m' n' : ℕ, m' ≤ G.edgeSet.ncard ∧ 1 ≤ n' ∧ n' ≤ Nat.card V ∧
      maximum (density (G := G)) = m' / n' := by
  sorry

/-- **Section 3** (`sec3:interval`). "`D` lies between `0` and `m`." -/
theorem maximum_density_mem_Icc [Finite V] [Nonempty V] (G : SimpleGraph V) :
    maximum (density (G := G)) ∈ Set.Icc (0 : ℝ) G.edgeSet.ncard := by
  sorry

/-- **Section 3** (`sec3:difference.eq`). The difference of two possible values with the same
denominator. -/
theorem difference_of_eq {n m₁ m₂ n₁ : ℕ} (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n)
    (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₁) : 1 / (n : ℝ) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₁| := by
  sorry

/-- **Section 3** (`sec3:difference.ne`). The difference of two possible values with different
denominators. -/
theorem difference_of_ne {n m₁ m₂ n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n) (h₂ : 1 ≤ n₂)
    (h₂' : n₂ ≤ n) (hn : n₁ ≠ n₂) (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₂) :
    1 / ((n : ℝ) * (n - 1)) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₂| := by
  sorry

/-- **Section 3** (`sec3:difference`). "The smallest distance between two different possible values
of `D` is `1 / (n (n - 1))`", for a graph with an edge. -/
theorem smallest_difference {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsLeast {x : ℝ | ∃ m₁ n₁ m₂ n₂ : ℕ, m₁ ≤ m ∧ 1 ≤ n₁ ∧ n₁ ≤ n ∧ m₂ ≤ m ∧ 1 ≤ n₂ ∧ n₂ ≤ n ∧
      (m₁ : ℝ) / n₁ ≠ m₂ / n₂ ∧ x = |(m₁ : ℝ) / n₁ - m₂ / n₂|} (1 / ((n : ℝ) * (n - 1))) := by
  sorry

/-- **Theorem 2** (`thm:2`). If `G'` is a subgraph of `G` with density `D'`, and no subgraph of `G`
has a density greater than or equal to `D' + 1 / (n (n - 1))`, then `G'` is a maximum density
subgraph. -/
theorem theorem2 [Finite V] {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      density G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ density H) :
    IsMaximum density G' := by
  sorry

/-- **Section 3** (`sec3:invariant`). "During the execution of the algorithm, `V₁` contains vertices
of a subgraph of `G` with density greater than or equal to `l`", as soon as it is not empty; it is
empty only while `l = 0`. And `D` stays between `l` and `u`. -/
theorem algorithm_invariant [Finite V] [Nonempty V] {l u : ℝ}
    (h : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
      (0, G.edgeSet.ncard, ∅) (l, u, V₁)) :
    ((l = 0 ∧ V₁ = ∅) ∨ (V₁.Nonempty ∧ l ≤ density (induced G V₁))) ∧
      l ≤ maximum (density (G := G)) ∧ maximum (density (G := G)) ≤ u := by
  sorry

/-- **Section 3** (`sec3:end`). "When the algorithm terminates, we know that there is no subgraph
with density `l + 1 / (n (n - 1))` or greater." -/
theorem algorithm_end [Finite V] [Nonempty V] {l u : ℝ}
    (h : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
      (0, G.edgeSet.ncard, ∅) (l, u, V₁))
    (hlu : u - l < 1 / (Nat.card V * (Nat.card V - 1))) {H : G.Subgraph}
    (hH : H.verts.Nonempty) : density H < l + 1 / (Nat.card V * (Nat.card V - 1)) := by
  sorry

/-- **Section 3** (`sec3:terminates`). The algorithm terminates, whatever minimum cuts it finds. -/
theorem algorithm_terminates [Finite V] (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ∃ i V₁, Algorithm G i V₁ := by
  sorry

/-- **Section 3** (`sec3:algorithm`). "The subgraph returned is a maximum density subgraph", for a
graph with an edge. -/
theorem algorithm_isMaximum [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    IsMaximum density (induced G V₁) := by
  sorry

/-- **Section 3** (`sec3:no-edges`). Without edges, the algorithm returns the empty set. -/
theorem algorithm_eq_empty (hG : G.edgeSet = ∅) (hn : 2 ≤ Nat.card V) (h : Algorithm G i V₁) :
    i = 0 ∧ V₁ = ∅ := by
  sorry

/-- **Section 4** (`thm:3.iterations.exact`). The number of executions of the loop is `⌊log₂ (m n (n
- 1))⌋ + 1`. -/
theorem algorithm_iterations [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i = Nat.log 2 (G.edgeSet.ncard * (Nat.card V * (Nat.card V - 1))) + 1 := by
  sorry

/-- **Section 4** (`thm:3.iterations`). The number of executions of the loop is at most the printed
`⌈log₂ ((m + 1) n (n - 1))⌉`. -/
theorem algorithm_iterations_le [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i ≤ Nat.clog 2 ((G.edgeSet.ncard + 1) * (Nat.card V * (Nat.card V - 1))) := by
  sorry

/-- **Section 4** (`thm:3.log`). The loop is executed `O(log n)` times. -/
theorem algorithm_iterations_le_log [Finite V] (hn : 2 ≤ Nat.card V) (h : Algorithm G i V₁) :
    i ≤ 8 * Nat.log 2 (Nat.card V) := by
  sorry

end Goldberg1984
