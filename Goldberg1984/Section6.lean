module

public import Goldberg1984.Section5

/-! # Section 6: weights on the nodes

The running times are in `RunningTimes/Section6.lean`.

The first density is `(w(E₁) + v(V₁)) / |V₁|`, and the second one is `w(E₁) / v(V₁)`. -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {v : V → ℝ} {M g l u : ℝ}
  {S : Set (Node V)} {i : ℕ} {V₀ V₁ : Set V}

/-! ### The first density -/

/-- **Section 6** (`sec6:nonnegative`). There is a number `m'` "such that all capacities are
nonnegative", for every guess from `l` on. -/
theorem exists_isProper [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (a : V → ℝ) {b : V → ℝ}
    (hb : ∀ i, 0 ≤ b i) (l : ℝ) :
    ∃ M : ℝ, ∀ g, l ≤ g → (guessNetwork G w a b M g).IsProper := by
  sorry

/-- **Section 6** (`sec6:capacity`). The capacity of a cut: `m' |V| + 2 |V₁| (g - D₁)`. -/
theorem nodeWeighted_cutCapacity [Finite V] (hS : (guessNetwork G w v (fun _ => 1) M g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w v (fun _ => 1) M g).cutCapacity S = M * Nat.card V +
      2 * (innerNodes S).ncard * (g - nodeWeightedDensity w v (induced G (innerNodes S))) := by
  sorry

/-- **Section 6** (`sec6:theorem1`). Theorem 1 for the first density, with the remark for a maximal
`S`. -/
theorem nodeWeighted_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : (guessNetwork G w v (fun _ => 1) M g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (nodeWeightedDensity (G := G) w v)) ∧
      (innerNodes S = ∅ → maximum (nodeWeightedDensity (G := G) w v) ≤ g) ∧
        (Maximal (guessNetwork G w v (fun _ => 1) M g).IsMinimumCut S →
          ((innerNodes S).Nonempty ↔ g ≤ maximum (nodeWeightedDensity (G := G) w v))) := by
  sorry

/-- **Section 6** (`sec6:theorem2`). Theorem 2 for the first density, with integer weights. -/
theorem nodeWeighted_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z)
    (hv : ∀ i, ∃ z : ℤ, v i = z) {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      nodeWeightedDensity w v G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤
        nodeWeightedDensity w v H) :
    IsMaximum (nodeWeightedDensity w v) G' := by
  sorry

/-- **Section 6** (`sec6:algorithm`). The algorithm for the first density, with integer weights: it
returns a maximum density subgraph, when it starts with an interval that contains `D`, and with a
set `V₁` whose density is at least `l`. -/
theorem nodeWeighted_algorithm_isMaximum [Finite V] (hn : 2 ≤ Nat.card V)
    (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hv : ∀ i, ∃ z : ℤ, v i = z)
    (hV₀ : V₀.Nonempty) (hl : l ≤ nodeWeightedDensity w v (induced G V₀))
    (hu : maximum (nodeWeightedDensity (G := G) w v) ≤ u)
    (h : Search (guessNetwork G w v (fun _ => 1) M) (1 / (Nat.card V * (Nat.card V - 1))) i l u
      V₀ V₁) :
    IsMaximum (nodeWeightedDensity w v) (induced G V₁) := by
  sorry

/-! ### The second density -/

/-- **Section 6** (`sec6:ratio.capacity`). The capacity of a cut for the second density: `m' |V| + 2
v(V₁) (g - D₁)`. -/
theorem ratio_cutCapacity [Finite V] (hv : ∀ i, 0 < v i)
    (hS : (guessNetwork G w (fun _ => 0) v M g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w (fun _ => 0) v M g).cutCapacity S = M * Nat.card V +
      2 * (∑ᶠ i ∈ innerNodes S, v i) * (g - ratioDensity w v (induced G (innerNodes S))) := by
  sorry

/-- **Section 6** (`sec6:ratio.theorem1`). Theorem 1 for the second density, with the remark for a
maximal `S`. -/
theorem ratio_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hv : ∀ i, 0 < v i)
    (hS : (guessNetwork G w (fun _ => 0) v M g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (ratioDensity (G := G) w v)) ∧
      (innerNodes S = ∅ → maximum (ratioDensity (G := G) w v) ≤ g) ∧
        (Maximal (guessNetwork G w (fun _ => 0) v M g).IsMinimumCut S →
          ((innerNodes S).Nonempty ↔ g ≤ maximum (ratioDensity (G := G) w v))) := by
  sorry

/-- **Section 6** (`sec6:ratio.theorem2`). Theorem 2 for the second density, with integer weights:
the total weight `B` of the nodes takes the place of their number. -/
theorem ratio_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z)
    (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z) {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      ratioDensity w v G' + 1 / ((∑ᶠ i, v i) * ((∑ᶠ i, v i) - 1)) ≤ ratioDensity w v H) :
    IsMaximum (ratioDensity w v) G' := by
  sorry

/-- **Section 6** (`sec6:ratio.algorithm`). The algorithm for the second density, with integer
weights. -/
theorem ratio_algorithm_isMaximum [Finite V] (hn : 2 ≤ Nat.card V)
    (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z)
    (hV₀ : V₀.Nonempty) (hl : l ≤ ratioDensity w v (induced G V₀))
    (hu : maximum (ratioDensity (G := G) w v) ≤ u)
    (h : Search (guessNetwork G w (fun _ => 0) v M) (1 / ((∑ᶠ i, v i) * ((∑ᶠ i, v i) - 1))) i l u
      V₀ V₁) :
    IsMaximum (ratioDensity w v) (induced G V₁) := by
  sorry

end Goldberg1984
