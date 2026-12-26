module

public import Goldberg1984.Basic.Arithmetic
public import Goldberg1984.Basic.Finsum
public import Goldberg1984.General

/-! # The values of the densities, and the end of the search

The arguments that Sections 3, 5 and 6 have in common: the numerators and the denominators of the
densities, Theorem 1 for general weights, and the correctness of the binary search from Theorem 2.
-/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {v a b : V → ℝ} {M g δ l u : ℝ}
  {S : Set (Node V)} {V₀ V₁ : Set V} {H H' : G.Subgraph} {i : ℕ}

/-! ### Numerators and denominators -/

/-- The denominator of a density is at least `1`. -/
theorem one_le_ncard_verts [Finite V] (hH : H.verts.Nonempty) : 1 ≤ H.verts.ncard :=
  (Set.ncard_pos H.verts.toFinite).2 hH

/-- The denominator of a density is at most `n`. -/
theorem ncard_verts_le_card [Finite V] (H : G.Subgraph) : H.verts.ncard ≤ Nat.card V := by
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- A graph with an edge has at least two vertices. -/
theorem two_le_card_of_edge [Finite V] (hG : G.edgeSet.Nonempty) : 2 ≤ Nat.card V := by
  obtain ⟨e, he⟩ := hG
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := (G.mem_edgeSet.1 he).ne
    rw [← Set.ncard_pair hxy, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- The weight of the edges of a subgraph is at most that of all edges. -/
theorem edgeWeight_le_total [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (H : G.Subgraph) :
    edgeWeight w H ≤ ∑ᶠ e ∈ G.edgeSet, w e :=
  finsum_mem_le_of_subset H.edgeSet_subset hw

/-- `d_i ≤ W`, the sum of the weights of all edges. -/
theorem weightedDegree_le_total [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (i : V) :
    weightedDegree G w i ≤ ∑ᶠ e ∈ G.edgeSet, w e := by
  have hinj : Set.InjOn (fun j => s(i, j)) (G.neighborSet i) :=
    fun _ _ _ _ h => Sym2.congr_right.1 h
  rw [weightedDegree, ← finsum_mem_image (f := w) hinj]
  refine finsum_mem_le_of_subset ?_ hw
  rintro _ ⟨j, hj, rfl⟩
  exact hj

/-- The density of the whole graph is the sum of the weights of all edges over the number of
vertices. -/
theorem weightedDensity_top (w : Sym2 V → ℝ) :
    weightedDensity w (⊤ : G.Subgraph) = (∑ᶠ e ∈ G.edgeSet, w e) / Nat.card V := by
  rw [weightedDensity, edgeWeight, SimpleGraph.Subgraph.edgeSet_top,
    SimpleGraph.Subgraph.verts_top, Set.ncard_univ]

/-- The sum of integers is an integer. -/
theorem exists_int_finsum_mem {α : Type*} {s : Set α} {f : α → ℝ}
    (hf : ∀ x ∈ s, ∃ z : ℤ, f x = z) : ∃ z : ℤ, ∑ᶠ x ∈ s, f x = z := by
  refine finsum_mem_induction (fun x : ℝ => ∃ z : ℤ, x = z) ⟨0, by simp⟩ ?_ hf
  rintro x y ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨p + q, by push_cast; rfl⟩

/-- The sum of natural numbers is a natural number. -/
theorem exists_nat_finsum_mem {α : Type*} {s : Set α} {f : α → ℝ}
    (hf : ∀ x ∈ s, ∃ z : ℕ, f x = z) : ∃ z : ℕ, ∑ᶠ x ∈ s, f x = z := by
  refine finsum_mem_induction (fun x : ℝ => ∃ z : ℕ, x = z) ⟨0, by simp⟩ ?_ hf
  rintro x y ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨p + q, by push_cast; rfl⟩

/-- For natural numbers `v` other than `0`, the weight of the vertices of a subgraph is a number
between `1` and the weight of all vertices. -/
theorem exists_nat_nodeWeight [Finite V] (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z) {B : ℕ}
    (hB : ∑ᶠ i, v i = B) (hH : H.verts.Nonempty) :
    ∃ z : ℕ, nodeWeight v H = z ∧ 1 ≤ z ∧ z ≤ B := by
  have hv₁ : ∀ i, 1 ≤ v i := fun i => by
    obtain ⟨z, hz, h⟩ := hv i
    rw [h]
    exact_mod_cast hz
  have hv₀ : ∀ i, 0 ≤ v i := fun i => zero_le_one.trans (hv₁ i)
  obtain ⟨z, hz⟩ : ∃ z : ℕ, nodeWeight v H = z :=
    exists_nat_finsum_mem fun i _ => (hv i).imp fun _ h => h.2
  refine ⟨z, hz, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hH
    have h1 := finsum_mem_le_of_subset (Set.singleton_subset_iff.2 hi) fun j _ => hv₀ j
    rw [finsum_mem_singleton] at h1
    have h2 : (1 : ℝ) ≤ z := hz ▸ (hv₁ i).trans h1
    exact_mod_cast h2
  · have h1 := finsum_mem_le_of_subset (Set.subset_univ H.verts) fun j _ => hv₀ j
    rw [finsum_mem_univ, hB] at h1
    have h2 : (z : ℝ) ≤ B := hz ▸ h1
    exact_mod_cast h2

/-- With integer weights, the weight of the edges of a subgraph is an integer. -/
theorem exists_int_edgeWeight (hw : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z) (H : G.Subgraph) :
    ∃ z : ℤ, edgeWeight w H = z :=
  exists_int_finsum_mem fun e he => hw e (H.edgeSet_subset he)

/-- With integer weights, the weight of the vertices of a subgraph is an integer. -/
theorem exists_int_nodeWeight (hv : ∀ i, ∃ z : ℤ, v i = z) (H : G.Subgraph) :
    ∃ z : ℤ, nodeWeight v H = z :=
  exists_int_finsum_mem fun i _ => hv i

/-! ### Theorem 1 -/

/-- **Theorem 1** for general weights: if `V₁ ≠ ∅`, then `g ≤ D`, and if `V₁ = ∅`, then `D ≤ g`. -/
theorem general_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (hS : (guessNetwork G w a b M g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (generalDensity (G := G) w a b)) ∧
      (innerNodes S = ∅ → maximum (generalDensity (G := G) w a b) ≤ g) :=
  ⟨fun hV => (le_generalDensity_of_isMinimumCut hb hS hV).trans
      (le_maximum (H := induced G (innerNodes S)) _ hV),
    fun hV => maximum_le fun _ hH => generalDensity_le_of_isMinimumCut hw hb hS hV hH⟩

/-- When `d_i + 2 a_i ≤ 2 g b_i` at every node, every subgraph has a density of at most `g`: the sum
over the vertices of a subgraph is at least twice its weight. -/
theorem generalDensity_le_of_weightedDegree_le [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (h : ∀ i, weightedDegree G w i + 2 * a i ≤ 2 * g * b i)
    (hH : H.verts.Nonempty) : generalDensity w a b H ≤ g := by
  refine (generalDensity_le_induced hw hb H).trans ?_
  rw [generalDensity, div_le_iff₀ (nodeWeight_pos (H := induced G H.verts) hb hH)]
  have h1 := two_mul_edgeWeight_induced (G := G) w H.verts
  have h2 : 0 ≤ ∑ᶠ p ∈ {p : V × V | p.1 ∈ H.verts ∧ p.2 ∉ H.verts ∧ G.Adj p.1 p.2},
      w s(p.1, p.2) :=
    finsum_nonneg fun p => finsum_nonneg fun hp => hw _ hp.2.2
  have h3 : ∑ᶠ i ∈ H.verts, weightedDegree G w i + 2 * nodeWeight a (induced G H.verts) ≤
      2 * g * nodeWeight b (induced G H.verts) := by
    classical
    have := Fintype.ofFinite V
    simp only [nodeWeight, finsum_mem_eq_sum_ite, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ H.verts <;> simp [induced, hi, h i]
  linarith

/-- When no subgraph has a density greater than `g`, the cut with `V₁ = ∅` is a minimum cut. -/
theorem isMinimumCut_source [Finite V] (hb : ∀ i, 0 < b i)
    (h : ∀ H : G.Subgraph, H.verts.Nonempty → generalDensity w a b H ≤ g) :
    (guessNetwork G w a b M g).IsMinimumCut {.source} := by
  refine ⟨isCut_source, fun S hS => ?_⟩
  rw [cutCapacity_guessNetwork_of_empty isCut_source innerNodes_source]
  rcases (innerNodes S).eq_empty_or_nonempty with hV | hV
  · rw [cutCapacity_guessNetwork_of_empty hS hV]
  · rw [cutCapacity_guessNetwork_eq hb hS hV]
    have h1 : 0 < nodeWeight b (induced G (innerNodes S)) := nodeWeight_pos hb hV
    have h2 := h (induced G (innerNodes S)) hV
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))

/-! ### The end of the search -/

/-- The loop is not executed when the first interval is shorter than `δ`. -/
theorem Search.eq_of_lt {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁)
    (hlu : u - l < δ) : i = 0 ∧ V₁ = V₀ := by
  cases h with
  | stop _ => exact ⟨rfl, rfl⟩
  | lower large _ _ _ => exact absurd large hlu.not_ge
  | raise large _ _ _ => exact absurd large hlu.not_ge

/-- A subgraph is of maximum density when every greater density is greater by `δ` at least, and no
subgraph is denser by `δ`: the argument of Theorem 2. -/
theorem isMaximum_of_gap {d : G.Subgraph → ℝ}
    (hgap : ∀ H H' : G.Subgraph, H.verts.Nonempty → H'.verts.Nonempty → d H < d H' →
      d H + δ ≤ d H') (h : H.verts.Nonempty)
    (h' : ¬ ∃ H' : G.Subgraph, H'.verts.Nonempty ∧ d H + δ ≤ d H') : IsMaximum d H := by
  refine ⟨h, fun H' hH' => ?_⟩
  by_contra hlt
  exact h' ⟨H', hH', hgap H H' h hH' (not_le.1 hlt)⟩

/-- The set `V₁` at the end of the search induces a subgraph of maximum density, if the search
starts with an interval that contains `D`, and if Theorem 2 (`stop`) holds for the precision `δ`.
The first value of `V₁` does not matter when `D ≥ l + δ`, because a guess is raised. -/
theorem isMaximum_of_search [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (h : Search (guessNetwork G w a b M) δ i l u V₀ V₁)
    (hl : l ≤ maximum (generalDensity (G := G) w a b))
    (hu : maximum (generalDensity (G := G) w a b) ≤ u)
    (h₀ : (V₀.Nonempty ∧ l ≤ generalDensity w a b (induced G V₀)) ∨
      l + δ ≤ maximum (generalDensity (G := G) w a b))
    (stop : ∀ H : G.Subgraph, H.verts.Nonempty → (¬ ∃ H' : G.Subgraph, H'.verts.Nonempty ∧
      generalDensity w a b H + δ ≤ generalDensity w a b H') → IsMaximum (generalDensity w a b) H) :
    IsMaximum (generalDensity w a b) (induced G V₁) := by
  obtain ⟨l', u', hlu, hsteps⟩ := h.exists_reflTransGen
  obtain ⟨hV₁, -, hu'⟩ := invariant
    (fun hS hV => le_generalDensity_of_isMinimumCut (a := a) hb hS hV)
    (fun hS => general_theorem1 hw hb hS) hl hu hsteps
  have hD : V₁.Nonempty ∧ l' ≤ generalDensity w a b (induced G V₁) := by
    rcases hV₁ with ⟨rfl, rfl⟩ | hV₁
    · rcases h₀ with h₀ | h₀
      · exact h₀
      · linarith
    · exact hV₁
  refine stop _ hD.1 ?_
  rintro ⟨H, hH, hle⟩
  have h1 := le_maximum (generalDensity (G := G) w a b) hH
  linarith [hD.2]

end Goldberg1984
