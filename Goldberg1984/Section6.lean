module

public import Goldberg1984.Section5
public import Mathlib.Data.Set.Finite.Lattice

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
  obtain ⟨M, hM⟩ :=
    (Set.finite_range fun i => weightedDegree G w i + 2 * a i - 2 * l * b i).bddAbove
  refine ⟨max M 0, fun g hg => guessNetwork_isProper hw (le_max_right _ _) fun i => ?_⟩
  have h1 : weightedDegree G w i + 2 * a i - 2 * l * b i ≤ M := hM (Set.mem_range_self i)
  have h2 := mul_le_mul_of_nonneg_right hg (hb i)
  linarith [le_max_left M 0]

/-- **Section 6** (`sec6:capacity`). The capacity of a cut: `m' |V| + 2 |V₁| (g - D₁)`. -/
theorem nodeWeighted_cutCapacity [Finite V] (hS : (guessNetwork G w v (fun _ => 1) M g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w v (fun _ => 1) M g).cutCapacity S = M * Nat.card V +
      2 * (innerNodes S).ncard * (g - nodeWeightedDensity w v (induced G (innerNodes S))) := by
  rw [cutCapacity_guessNetwork_eq (fun _ => one_pos) hS hV, nodeWeight_one,
    nodeWeightedDensity_eq_generalDensity]
  rfl

/-- **Section 6** (`sec6:theorem1`). Theorem 1 for the first density, with the remark for a maximal
`S`. -/
theorem nodeWeighted_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : (guessNetwork G w v (fun _ => 1) M g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (nodeWeightedDensity (G := G) w v)) ∧
      (innerNodes S = ∅ → maximum (nodeWeightedDensity (G := G) w v) ≤ g) ∧
        (Maximal (guessNetwork G w v (fun _ => 1) M g).IsMinimumCut S →
          ((innerNodes S).Nonempty ↔ g ≤ maximum (nodeWeightedDensity (G := G) w v))) := by
  rw [nodeWeightedDensity_eq_generalDensity]
  have h := general_theorem1 hw (fun _ => one_pos) hS
  exact ⟨h.1, h.2, fun hS' => innerNodes_nonempty_iff_of_maximal hw (fun _ => one_pos) hS'⟩

/-- **Section 6** (`sec6:theorem2`). Theorem 2 for the first density, with integer weights. -/
theorem nodeWeighted_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z)
    (hv : ∀ i, ∃ z : ℤ, v i = z) {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      nodeWeightedDensity w v G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤
        nodeWeightedDensity w v H) :
    IsMaximum (nodeWeightedDensity w v) G' := by
  refine isMaximum_of_gap (fun H H' hH hH' hlt => ?_) h h'
  obtain ⟨p₁, h₁⟩ := exists_int_edgeWeight hw H
  obtain ⟨p₂, h₂⟩ := exists_int_edgeWeight hw H'
  obtain ⟨q₁, h₃⟩ := exists_int_nodeWeight hv H
  obtain ⟨q₂, h₄⟩ := exists_int_nodeWeight hv H'
  rw [nodeWeightedDensity, nodeWeightedDensity, h₁, h₂, h₃, h₄, ← Int.cast_add,
    ← Int.cast_add] at hlt ⊢
  exact div_add_one_div_le_div (one_le_ncard_verts hH) (ncard_verts_le_card H)
    (one_le_ncard_verts hH') (ncard_verts_le_card H') hlt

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
  have hne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    rw [hz]
    exact Nat.cast_nonneg z
  have hw' : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z := fun e he =>
    let ⟨z, hz⟩ := hw e he
    ⟨z, by rw [hz, Int.cast_natCast]⟩
  have hD : l ≤ maximum (nodeWeightedDensity (G := G) w v) :=
    hl.trans (le_maximum (H := induced G V₀) _ hV₀)
  have stop := fun (H : G.Subgraph) (hH : H.verts.Nonempty) => nodeWeighted_theorem2 hw' hv hH
  rw [nodeWeightedDensity_eq_generalDensity] at hl hu hD stop ⊢
  exact isMaximum_of_search hw₀ (fun _ => one_pos) h hD hu (.inl ⟨hV₀, hl⟩) stop

/-! ### The second density -/

/-- **Section 6** (`sec6:ratio.capacity`). The capacity of a cut for the second density: `m' |V| + 2
v(V₁) (g - D₁)`. -/
theorem ratio_cutCapacity [Finite V] (hv : ∀ i, 0 < v i)
    (hS : (guessNetwork G w (fun _ => 0) v M g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w (fun _ => 0) v M g).cutCapacity S = M * Nat.card V +
      2 * (∑ᶠ i ∈ innerNodes S, v i) * (g - ratioDensity w v (induced G (innerNodes S))) := by
  rw [cutCapacity_guessNetwork_eq hv hS hV, ratioDensity_eq_generalDensity]
  rfl

/-- **Section 6** (`sec6:ratio.theorem1`). Theorem 1 for the second density, with the remark for a
maximal `S`. -/
theorem ratio_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hv : ∀ i, 0 < v i)
    (hS : (guessNetwork G w (fun _ => 0) v M g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (ratioDensity (G := G) w v)) ∧
      (innerNodes S = ∅ → maximum (ratioDensity (G := G) w v) ≤ g) ∧
        (Maximal (guessNetwork G w (fun _ => 0) v M g).IsMinimumCut S →
          ((innerNodes S).Nonempty ↔ g ≤ maximum (ratioDensity (G := G) w v))) := by
  rw [ratioDensity_eq_generalDensity]
  have h := general_theorem1 hw hv hS
  exact ⟨h.1, h.2, fun hS' => innerNodes_nonempty_iff_of_maximal hw hv hS'⟩

/-- **Section 6** (`sec6:ratio.theorem2`). Theorem 2 for the second density, with integer weights:
the total weight `B` of the nodes takes the place of their number. -/
theorem ratio_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z)
    (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z) {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      ratioDensity w v G' + 1 / ((∑ᶠ i, v i) * ((∑ᶠ i, v i) - 1)) ≤ ratioDensity w v H) :
    IsMaximum (ratioDensity w v) G' := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∑ᶠ i, v i = B := by
    rw [← finsum_mem_univ]
    exact exists_nat_finsum_mem fun i _ => (hv i).imp fun _ h => h.2
  rw [hB] at h'
  refine isMaximum_of_gap (fun H H' hH hH' hlt => ?_) h h'
  obtain ⟨p₁, h₁⟩ := exists_int_edgeWeight hw H
  obtain ⟨p₂, h₂⟩ := exists_int_edgeWeight hw H'
  obtain ⟨n₁, h₃, h₃', h₃''⟩ := exists_nat_nodeWeight hv hB hH
  obtain ⟨n₂, h₄, h₄', h₄''⟩ := exists_nat_nodeWeight hv hB hH'
  rw [ratioDensity, ratioDensity, h₁, h₂, h₃, h₄] at hlt ⊢
  exact div_add_one_div_le_div h₃' h₃'' h₄' h₄'' hlt

/-- **Section 6** (`sec6:ratio.algorithm`). The algorithm for the second density, with integer
weights. -/
theorem ratio_algorithm_isMaximum [Finite V] (hn : 2 ≤ Nat.card V)
    (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z)
    (hV₀ : V₀.Nonempty) (hl : l ≤ ratioDensity w v (induced G V₀))
    (hu : maximum (ratioDensity (G := G) w v) ≤ u)
    (h : Search (guessNetwork G w (fun _ => 0) v M) (1 / ((∑ᶠ i, v i) * ((∑ᶠ i, v i) - 1))) i l u
      V₀ V₁) :
    IsMaximum (ratioDensity w v) (induced G V₁) := by
  have hne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    rw [hz]
    exact Nat.cast_nonneg z
  have hw' : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z := fun e he =>
    let ⟨z, hz⟩ := hw e he
    ⟨z, by rw [hz, Int.cast_natCast]⟩
  have hv₀ : ∀ i, 0 < v i := fun i => by
    obtain ⟨z, hz, h⟩ := hv i
    rw [h]
    exact_mod_cast hz
  have hD : l ≤ maximum (ratioDensity (G := G) w v) :=
    hl.trans (le_maximum (H := induced G V₀) _ hV₀)
  have stop := fun (H : G.Subgraph) (hH : H.verts.Nonempty) => ratio_theorem2 hw' hv hH
  rw [ratioDensity_eq_generalDensity] at hl hu hD stop ⊢
  exact isMaximum_of_search hw₀ hv₀ h hD hu (.inl ⟨hV₀, hl⟩) stop

end Goldberg1984
