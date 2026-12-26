module

public import Goldberg1984.Section3
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FinCases

/-! # Section 5: weighted graphs

The running times are in `RunningTimes/Section5.lean`. -/

@[expose] public section

namespace Goldberg1984

open Graph

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {W g δ : ℝ} {S : Set (Node V)} {i : ℕ}
  {V₁ : Set V}

/-! ### Multigraphs -/

/-- The pairs of vertices of a multigraph that are joined by an edge. -/
def underlying {β : Type*} (K : Graph V β) : SimpleGraph V :=
  .fromRel fun i j => ∃ e, K.IsLink e i j

/-- The number of parallel edges between two vertices. -/
noncomputable def multiplicity {β : Type*} (K : Graph V β) (e : Sym2 V) : ℝ :=
  {f | ∃ i j, e = s(i, j) ∧ K.IsLink f i j}.ncard

/-- **Section 5** (`sec5:multigraph`). "Multigraphs in the context of the problem are equivalent to
integer weighted graphs": a subgraph `H` of a multigraph without loops is at most as dense as the
subgraph that its vertices induce in the weighted graph, and as dense if it has all the edges
between its vertices. Loops are excluded because the weighted graph has none. -/
theorem multigraph_density [Finite V] {β : Type*} [Finite β] {K H : Graph V β}
    (hK : ∀ e i, ¬ K.IsLink e i i) (hH : H ≤ K) :
    (E(H).ncard : ℝ) / V(H).ncard ≤ weightedDensity (multiplicity K) (induced (underlying K) V(H)) ∧
      ((∀ e i j, i ∈ V(H) → j ∈ V(H) → K.IsLink e i j → e ∈ E(H)) →
        (E(H).ncard : ℝ) / V(H).ncard =
          weightedDensity (multiplicity K) (induced (underlying K) V(H))) := by
  set F : Set β := ⋃ e ∈ (induced (underlying K) V(H)).edgeSet,
    {f | ∃ i j, e = s(i, j) ∧ K.IsLink f i j} with hF
  have hsum : edgeWeight (multiplicity K) (induced (underlying K) V(H)) = F.ncard := by
    have h1 := finsum_mem_biUnion (f := fun _ : β => (1 : ℝ))
      (I := (induced (underlying K) V(H)).edgeSet)
      (t := fun e => {f | ∃ i j, e = s(i, j) ∧ K.IsLink f i j}) ?_ (Set.toFinite _)
      fun _ _ => Set.toFinite _
    · rw [finsum_mem_const, mul_one] at h1
      rw [hF, h1]
      refine finsum_mem_congr rfl fun e _ => ?_
      rw [finsum_mem_const, mul_one, multiplicity]
    · intro e _ e' _ hee
      refine Set.disjoint_left.2 ?_
      rintro f ⟨i, j, rfl, hf⟩ ⟨i', j', rfl, hf'⟩
      exact hee (hf.isLink_iff_sym2_eq.1 hf')
  have hsub : E(H) ⊆ F := by
    intro f hf
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet hf
    have hxy' : K.IsLink f x y := hxy.mono hH
    have hne : x ≠ y := by
      rintro rfl
      exact hK f x hxy'
    have hadj : (underlying K).Adj x y := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl ⟨f, hxy'⟩⟩
    refine Set.mem_biUnion (x := s(x, y)) ?_ ⟨x, y, rfl, hxy'⟩
    exact ⟨hxy.left_mem, hxy.right_mem, hadj⟩
  constructor
  · rw [weightedDensity, hsum]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard hsub F.toFinite
  · intro hall
    have hsub' : F ⊆ E(H) := by
      intro f hf
      obtain ⟨e, he, i, j, rfl, hij⟩ := Set.mem_iUnion₂.1 hf
      exact hall f i j he.1 he.2.1 hij
    rw [weightedDensity, hsum, hsub.antisymm hsub']
    rfl

/-- **Section 5** (`sec5:multigraph.maximum`). A solution for the weighted graph gives a solution
for the multigraph: if the vertices `V₁` of a multigraph `K` induce a maximum density subgraph of
the weighted graph, then the subgraph of `K` with the vertices `V₁` and all the edges between them
has the maximum density among the subgraphs of `K`. Loops are excluded. The condition `V₁ ⊆ V(K)` is
there because the weighted graph has all elements of `V` as vertices. -/
theorem multigraph_isMaximum [Finite V] {β : Type*} [Finite β] {K : Graph V β}
    (hK : ∀ e i, ¬ K.IsLink e i i) (hV : V₁ ⊆ V(K))
    (h : IsMaximum (weightedDensity (multiplicity K)) (induced (underlying K) V₁)) {H : Graph V β}
    (hH : H ≤ K) (hne : V(H).Nonempty) :
    (E(H).ncard : ℝ) / V(H).ncard ≤ (E(K.induce V₁).ncard : ℝ) / V₁.ncard := by
  have h₁ := (multigraph_density hK (induce_le hV)).2 fun e i j hi hj hij =>
    (show (K.induce V₁).IsLink e i j from ⟨hij, hi, hj⟩).edge_mem
  exact ((multigraph_density hK hH).1.trans (h.2 _ hne)).trans h₁.ge

/-- **Section 5** (`sec5:multigraph.converse`). Every graph `G` with positive integers as weights
comes from a finite multigraph without loops: `G` joins the pairs of vertices that the multigraph
joins, and the weight of an edge is the number of parallel edges. -/
theorem exists_multigraph [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : ∃ (k : ℕ) (K : Graph V (Fin k)), V(K) = Set.univ ∧
      (∀ e i, ¬ K.IsLink e i i) ∧ underlying K = G ∧ ∀ e ∈ G.edgeSet, multiplicity K e = w e := by
  obtain ⟨k, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Σ e : G.edgeSet, Fin (w e))
  let K : Graph V (Fin k) :=
    { vertexSet := Set.univ
      IsLink := fun f i j => ((φ.symm f).1 : Sym2 V) = s(i, j)
      isLink_symm := fun f _ => ⟨fun i j h => h.trans Sym2.eq_swap⟩
      eq_or_eq_of_isLink_of_isLink := fun f x y x' y' h h' => by
        rcases Sym2.eq_iff.1 (h.symm.trans h') with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
      left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _ }
  have hlink (f : Fin k) (i j : V) : K.IsLink f i j ↔ ((φ.symm f).1 : Sym2 V) = s(i, j) := .rfl
  have hadj {f : Fin k} {i j : V} (h : K.IsLink f i j) : G.Adj i j := by
    have h1 := (φ.symm f).1.2
    rwa [(hlink f i j).1 h] at h1
  refine ⟨k, K, rfl, fun f i h => G.irrefl (hadj h), ?_, fun e he => ?_⟩
  · ext i j
    rw [underlying, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨f, h⟩ | ⟨f, h⟩⟩
      · exact hadj h
      · exact (hadj h).symm
    · intro h
      exact ⟨h.ne, .inl ⟨φ ⟨⟨s(i, j), h⟩, ⟨0, hw _ h⟩⟩, by rw [hlink, Equiv.symm_apply_apply]⟩⟩
  · have h1 : {f | ∃ i j, e = s(i, j) ∧ K.IsLink f i j} =
        Set.range fun x : Fin (w e) => φ ⟨⟨e, he⟩, x⟩ := by
      ext f
      constructor
      · rintro ⟨i, j, rfl, h⟩
        rw [hlink] at h
        obtain ⟨⟨⟨e', he'⟩, x⟩, rfl⟩ := φ.surjective f
        rw [Equiv.symm_apply_apply] at h
        obtain rfl : e' = s(i, j) := h
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        induction e using Sym2.ind with
        | _ i j => exact ⟨i, j, rfl, by rw [hlink, Equiv.symm_apply_apply]⟩
    have h2 : Function.Injective fun x : Fin (w e) => φ ⟨⟨e, he⟩, x⟩ := fun x y hxy => by
      simpa using φ.injective hxy
    rw [multiplicity, h1, ← Set.image_univ, Set.ncard_image_of_injective _ h2, Set.ncard_univ,
      Nat.card_fin]

/-! ### Rational weights -/

/-- **Section 5** (`sec5:scaling`). The problem with the weights multiplied by a positive number is
equivalent. -/
theorem isMaximum_weightedDensity_mul [Finite V] {c : ℝ} (hc : 0 < c) (H : G.Subgraph) :
    IsMaximum (weightedDensity fun e => c * w e) H ↔ IsMaximum (weightedDensity w) H := by
  have key (H : G.Subgraph) : weightedDensity (fun e => c * w e) H = c * weightedDensity w H := by
    rw [weightedDensity, weightedDensity, edgeWeight, edgeWeight,
      ← mul_finsum_mem' _ _ (Set.toFinite _),
      mul_div_assoc]
  simp only [IsMaximum, key, mul_le_mul_iff_right₀ hc]

/-- **Section 5** (`sec5:integer`). "By multiplying all weights of the edges by the product of
denominators of weights, we obtain an equivalent problem with integer weights." -/
theorem scaled_weight_integer [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) :
    ∀ e ∈ G.edgeSet, ∃ z : ℕ, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) = z := by
  classical
  intro e he
  have he' : e ∈ G.edgeSet.toFinite.toFinset := (Set.Finite.mem_toFinset _).2 he
  have hqe : (q e : ℝ) ≠ 0 := by exact_mod_cast (hq e he).ne'
  refine ⟨(∏ f ∈ G.edgeSet.toFinite.toFinset.erase e, q f) * p e, ?_⟩
  rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite, ← Finset.mul_prod_erase _ _ he',
    Nat.cast_mul, Nat.cast_prod]
  field_simp

/-- **Section 5** (`sec5:nonnegative`). The capacities are nonnegative because the weights are, with
the sum `W` of all weights as the capacity of the arcs from the source.

Departure from the paper: the paper keeps the capacity `m` of Section 2, with which a capacity can
be negative (`weighted_not_isProper_of_edges`). -/
theorem weighted_isProper [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hg : 0 ≤ g) :
    (guessNetwork G w (fun _ => 0) (fun _ => 1) (∑ᶠ e ∈ G.edgeSet, w e) g).IsProper := by
  refine guessNetwork_isProper hw (finsum_nonneg fun e => finsum_nonneg (hw e)) fun i => ?_
  have := weightedDegree_le_total hw i
  linarith

/-- **Section 5** (`sec5:negative`). With a negative weight, a capacity is negative. -/
theorem weighted_not_isProper {i j : V} (hij : G.Adj i j) (hw : w s(i, j) < 0) (a b : V → ℝ)
    (M g : ℝ) : ¬ (guessNetwork G w a b M g).IsProper := by
  intro h
  have h1 := h.capacity_nonneg (.vertex i) (.vertex j)
  simp only [guessNetwork, hij, ite_true] at h1
  exact hw.not_ge h1

/-- The vertices of a triangle whose edges have the weight `c` have the degree `2 c`. -/
theorem weightedDegree_top_three (c : ℝ) (i : Fin 3) :
    weightedDegree (⊤ : SimpleGraph (Fin 3)) (fun _ => c) i = 2 * c := by
  have h : (⊤ : SimpleGraph (Fin 3)).neighborSet i = {i + 1, i + 2} := by
    ext x
    fin_cases i <;> fin_cases x <;> simp
  have h' : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  rw [weightedDegree, h, finsum_mem_pair h', two_mul]

/-- A triangle has three edges. -/
theorem ncard_edgeSet_top_three : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rfl

/-- **Section 5** (`sec5:capacity-m`). With the capacity `m` of Section 2 for the arcs from the
source, a capacity can be negative. For a triangle whose edges have the weight `8`, the first guess
is `12`, which is greater than `D = 8`, so that the algorithm lowers `u` to `12`, whatever minimum
cut it finds. Its next guess is `6`, and the capacity of the arcs to the sink is then
`3 + 2 · 6 - 16 < 0`. -/
theorem weighted_not_isProper_of_edges : ∃ (G : SimpleGraph (Fin 3)) (w : Sym2 (Fin 3) → ℝ),
    (∀ e, 0 ≤ w e) ∧
      (∀ x, Step (guessNetwork G w (fun _ => 0) (fun _ => 1) G.edgeSet.ncard)
        (1 / (Nat.card (Fin 3) * (Nat.card (Fin 3) - 1))) (0, ∑ᶠ e ∈ G.edgeSet, w e, ∅) x ↔
          x = (0, 12, ∅)) ∧
        ¬ (guessNetwork G w (fun _ => 0) (fun _ => 1) G.edgeSet.ncard ((12 + 0) / 2)).IsProper := by
  refine ⟨⊤, fun _ => 8, fun _ => by norm_num, fun x => ?_, fun h => ?_⟩
  · have hW : ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, (8 : ℝ) = 24 := by
      rw [finsum_mem_const, ncard_edgeSet_top_three]
      norm_num
    have hg : ((24 : ℝ) + 0) / 2 = 12 := by norm_num
    have hD (H : (⊤ : SimpleGraph (Fin 3)).Subgraph) (hH : H.verts.Nonempty) :
        generalDensity (fun _ => 8) (fun _ => 0) (fun _ => 1) H ≤ 8 :=
      generalDensity_le_of_weightedDegree_le (fun _ _ => by norm_num) (fun _ => one_pos)
        (fun i => by rw [weightedDegree_top_three]; norm_num) hH
    rw [hW]
    constructor
    · intro hx
      cases hx with
      | lower _ _ _ => rw [hg]
      | raise _ cut ne =>
        have hV := Set.ne_empty_iff_nonempty.1 fun h => ne ((innerNodes_eq_empty_iff cut.1).1 h)
        have h1 := (le_generalDensity_of_isMinimumCut (fun _ => one_pos) cut hV).trans (hD _ hV)
        norm_num at h1
    · rintro rfl
      have h1 := Step.lower (V₁ := (∅ : Set (Fin 3))) (l := 0) (u := 24)
        (δ := 1 / (Nat.card (Fin 3) * (Nat.card (Fin 3) - 1)))
        (𝒩 := guessNetwork (⊤ : SimpleGraph (Fin 3)) (fun _ => 8) (fun _ => 0) (fun _ => 1)
          (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard) (by rw [Nat.card_fin]; norm_num)
        (isMinimumCut_source (fun _ => one_pos) fun H hH => (hD H hH).trans (by norm_num)) rfl
      rwa [hg] at h1
  · have h1 := h.capacity_nonneg (.vertex 0) .sink
    simp only [guessNetwork] at h1
    rw [ncard_edgeSet_top_three, weightedDegree_top_three] at h1
    norm_num at h1

/-- **Section 5** (`sec5:capacity`). The capacity of a cut in the network of a weighted graph. -/
theorem weighted_cutCapacity [Finite V]
    (hS : (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).cutCapacity S = W * Nat.card V +
      2 * (innerNodes S).ncard * (g - weightedDensity w (induced G (innerNodes S))) := by
  rw [cutCapacity_guessNetwork_eq (fun _ => one_pos) hS hV, nodeWeight_one,
    weightedDensity_eq_generalDensity]
  rfl

/-- **Section 5** (`sec5:theorem1`). Theorem 1 for weighted graphs. -/
theorem weighted_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (weightedDensity (G := G) w)) ∧
      (innerNodes S = ∅ → maximum (weightedDensity (G := G) w) ≤ g) := by
  rw [weightedDensity_eq_generalDensity]
  exact general_theorem1 hw (fun _ => one_pos) hS

/-- **Section 5** (`sec5:remark.weighted`). The remark to Theorem 1, for weighted graphs. -/
theorem weighted_remark_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : Maximal (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (weightedDensity (G := G) w) := by
  rw [weightedDensity_eq_generalDensity]
  exact innerNodes_nonempty_iff_of_maximal hw (fun _ => one_pos) hS

/-- **Section 5** (`sec5:stop`). Theorem 2 for integer weights: "since the weights are integers, we
can stop the binary search when the size of the interval of uncertainty is less than
`1 / (n (n - 1))`". -/
theorem weighted_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) {G' : G.Subgraph}
    (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      weightedDensity w G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ weightedDensity w H) :
    IsMaximum (weightedDensity w) G' := by
  refine isMaximum_of_gap (fun H H' hH hH' hlt => ?_) h h'
  have hw' : ∀ e ∈ G.edgeSet, ∃ z : ℤ, w e = z := fun e he =>
    let ⟨z, hz⟩ := hw e he
    ⟨z, by rw [hz, Int.cast_natCast]⟩
  obtain ⟨m₁, h₁⟩ := exists_int_edgeWeight hw' H
  obtain ⟨m₂, h₂⟩ := exists_int_edgeWeight hw' H'
  rw [weightedDensity, weightedDensity, h₁, h₂] at hlt ⊢
  exact div_add_one_div_le_div (one_le_ncard_verts hH) (ncard_verts_le_card H)
    (one_le_ncard_verts hH') (ncard_verts_le_card H') hlt

/-- **Section 5** (`sec5:sum`). "The density of any subgraph of `G` does not exceed `W`, the sum of
weights of all edges." -/
theorem weightedDensity_le [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (H : G.Subgraph) :
    weightedDensity w H ≤ ∑ᶠ e ∈ G.edgeSet, w e := by
  have h1 : 0 ≤ edgeWeight w H := finsum_nonneg fun e => finsum_nonneg fun he =>
    hw e (H.edgeSet_subset he)
  have h2 := edgeWeight_le_total hw H
  rcases Nat.eq_zero_or_pos H.verts.ncard with h | h
  · rw [weightedDensity, h, Nat.cast_zero, div_zero]
    exact h1.trans h2
  · exact (div_le_self h1 (by exact_mod_cast h)).trans h2

/-- **Section 5** (`sec5:algorithm`). The algorithm for integer weights, whose search starts with
`u = W`, returns a maximum density subgraph, unless all the weights are `0`.

Departure from the paper: as in Section 3, the paper does not consider that `V₁` could still be
empty at the end. It is not when `W > 0`, because the density of `G` is then at least `1 / n`. When
all the weights are `0`, the search returns the empty set. -/
theorem weighted_algorithm_isMaximum [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z)
    (hW : 0 < ∑ᶠ e ∈ G.edgeSet, w e)
    (h : Search (guessNetwork G w (fun _ => 0) (fun _ => 1) (∑ᶠ e ∈ G.edgeSet, w e))
      (1 / (Nat.card V * (Nat.card V - 1))) i 0 (∑ᶠ e ∈ G.edgeSet, w e) ∅ V₁) :
    IsMaximum (weightedDensity w) (induced G V₁) := by
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    rw [hz]
    exact Nat.cast_nonneg z
  have hG : G.edgeSet.Nonempty := nonempty_of_finsum_mem_ne_zero hW.ne'
  have hn := two_le_card_of_edge hG
  have hne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  have hW₁ : 1 ≤ ∑ᶠ e ∈ G.edgeSet, w e := by
    obtain ⟨z, hz⟩ := exists_nat_finsum_mem hw
    rw [hz] at hW ⊢
    exact_mod_cast hW
  have hD : 1 / ((Nat.card V : ℝ) * (Nat.card V - 1)) ≤
      maximum (weightedDensity (G := G) w) := by
    refine (one_div_mul_pred_le _).trans ?_
    refine le_trans ?_ (le_maximum (H := (⊤ : G.Subgraph)) _ Set.univ_nonempty)
    rw [weightedDensity_top]
    exact div_le_div_of_nonneg_right hW₁ (Nat.cast_nonneg _)
  have hu : maximum (weightedDensity (G := G) w) ≤ ∑ᶠ e ∈ G.edgeSet, w e :=
    maximum_le fun H _ => weightedDensity_le hw₀ H
  have hδ := one_div_mul_pred_pos hn
  have stop := fun (H : G.Subgraph) (hH : H.verts.Nonempty) => weighted_theorem2 hw hH
  rw [weightedDensity_eq_generalDensity] at hD hu stop ⊢
  exact isMaximum_of_search hw₀ (fun _ => one_pos) h (hδ.le.trans hD) hu
    (.inr (by rwa [zero_add])) stop

/-- **Section 5** (`sec5:product`). The sum `W` of the integer weights is at most the product of the
denominators `q` and of the numbers `1 + p`, for the numerators `p`.

Departure from the paper: the paper has the product of the denominators and the nonzero numerators,
which can be less than `W` (`printed_bound_false`). It gives no argument. The one here is that a sum
of natural numbers `p` is at most the product of the numbers `1 + p`. -/
theorem scaled_sum_le [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) :
    ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) ≤
      ∏ᶠ e ∈ G.edgeSet, ((q e : ℝ) * (1 + p e)) := by
  have hs := G.edgeSet.toFinite
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finprod_mem_eq_finite_toFinset_prod _ hs,
    finprod_mem_eq_finite_toFinset_prod _ hs, ← Finset.mul_sum, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  calc ∑ e ∈ hs.toFinset, (p e : ℝ) / q e ≤ ∑ e ∈ hs.toFinset, (p e : ℝ) := by
        refine Finset.sum_le_sum fun e he => div_le_self (Nat.cast_nonneg _) ?_
        exact_mod_cast hq e (hs.mem_toFinset.1 he)
    _ ≤ ∑ e ∈ hs.toFinset, (p e : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ ∏ e ∈ hs.toFinset, (1 + (p e : ℝ)) :=
        sum_add_one_le_prod_one_add _ fun _ _ => Nat.cast_nonneg _

/-- **Section 5** (`sec5:product.printed`). The printed bound, the product of the denominators and
of the numerators other than `0`, is less than `W` for three edges of weight `1`. -/
theorem printed_bound_false : ∃ (G : SimpleGraph (Fin 3)) (p q : Sym2 (Fin 3) → ℕ),
    (∀ e ∈ G.edgeSet, 0 < q e ∧ 0 < p e) ∧ ∏ᶠ e ∈ G.edgeSet, ((q e : ℝ) * p e) <
      ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) := by
  refine ⟨⊤, fun _ => 1, fun _ => 1, fun _ _ => ⟨one_pos, one_pos⟩, ?_⟩
  have h3 : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  simp only [Nat.cast_one, mul_one, div_one, finprod_mem_one, finsum_mem_const, h3]
  norm_num

/-- **Section 5** (`sec5:length.product`). "The product is less than or equal to `2^l`", for the
product of the denominators `q` and of the numbers `1 + p`, and a length `l` of the input that is at
least the total length of the numerators and the denominators in base `2`. -/
theorem scaled_product_le_two_pow [Finite V] (p q : Sym2 V → ℕ) {l : ℕ}
    (hl : ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l) :
    ∏ᶠ e ∈ G.edgeSet, ((q e : ℝ) * (1 + p e)) ≤ 2 ^ l := by
  have hs := G.edgeSet.toFinite
  rw [finsum_mem_eq_finite_toFinset_sum _ hs] at hl
  rw [finprod_mem_eq_finite_toFinset_prod _ hs]
  calc ∏ e ∈ hs.toFinset, ((q e : ℝ) * (1 + p e)) ≤
        ∏ e ∈ hs.toFinset, (2 : ℝ) ^ (Nat.size (p e) + Nat.size (q e)) := by
        refine Finset.prod_le_prod₀ (fun e _ => by positivity) fun e _ => ?_
        have h1 : (q e : ℝ) ≤ 2 ^ Nat.size (q e) := by exact_mod_cast (Nat.lt_size_self (q e)).le
        have h2 : 1 + (p e : ℝ) ≤ 2 ^ Nat.size (p e) := by
          rw [add_comm]
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self (p e))
        rw [pow_add, mul_comm]
        exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
    _ = 2 ^ ∑ e ∈ hs.toFinset, (Nat.size (p e) + Nat.size (q e)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ l := pow_le_pow_right₀ one_le_two hl

/-- **Section 5** (`sec5:length`). `W ≤ 2^l`, for a length `l` of the input that is at least the
total length of the numerators and the denominators in base `2`. -/
theorem scaled_sum_le_two_pow [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) {l : ℕ}
    (hl : ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l) :
    ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) ≤ 2 ^ l :=
  (scaled_sum_le p q hq).trans (scaled_product_le_two_pow p q hl)

/-- **Section 5** (`sec5:iterations`). "The number of iterations of the algorithm is
`O(log (n (n - 1) 2^l)) = O(l)`", when `l ≥ n`. -/
theorem weighted_iterations [Finite V] {W : ℝ} {l : ℕ} (hW : W ≤ 2 ^ l) (hl : Nat.card V ≤ l)
    (hn : 2 ≤ Nat.card V) {𝒩 : ℝ → Network (Node V)}
    (h : Search 𝒩 (1 / (Nat.card V * (Nat.card V - 1))) i 0 W ∅ V₁) :
    i ≤ Nat.log 2 (Nat.card V * (Nat.card V - 1) * 2 ^ l) + 1 ∧ i ≤ 4 * l := by
  have hδ := one_div_mul_pred_pos hn
  have key : i ≤ Nat.log 2 (Nat.card V * (Nat.card V - 1) * 2 ^ l) + 1 := by
    rcases lt_or_ge (W - 0) (1 / ((Nat.card V : ℝ) * (Nat.card V - 1))) with hlt | hge
    · rw [(h.eq_of_lt hlt).1]
      exact Nat.zero_le _
    · rw [Search.iterations h hδ hge]
      refine Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_le_of_le ?_)) 1
      have hn' : (2 : ℝ) ≤ Nat.card V := by exact_mod_cast hn
      rw [sub_zero, div_div_eq_mul_div, div_one, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      exact mul_le_mul_of_nonneg_left hW (mul_nonneg (by linarith) (by linarith))
  exact ⟨key, key.trans (log_add_one_le_four_mul hn hl)⟩

/-! ### Real weights -/

/-- **Section 5** (`sec5:plausible`). "We know that there is only one plausible value of `g` in the
interval of uncertainty": if one set `V₁` comes from minimum cuts with a maximal `S` for every `g`
between `x` and `y`, where `x ≤ D < y`, then `D = x`.

The paper gives no argument. If `x < D`, one guess is between `x` and `D`, where `V₁` is nonempty,
and another between `D` and `y`, where it is empty. -/
theorem maximum_eq_of_interval [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    {a b : V → ℝ} (hb : ∀ i, 0 < b i) {M x y : ℝ}
    (hx : x ≤ maximum (generalDensity (G := G) w a b))
    (hy : maximum (generalDensity (G := G) w a b) < y)
    (h : ∀ g ∈ Set.Ioo x y, ∃ S, Maximal (guessNetwork G w a b M g).IsMinimumCut S ∧
      innerNodes S = V₁) : maximum (generalDensity (G := G) w a b) = x := by
  refine le_antisymm ?_ hx
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨S, hS, hV⟩ := h ((x + maximum (generalDensity (G := G) w a b)) / 2)
    ⟨by linarith, by linarith⟩
  obtain ⟨S', hS', hV'⟩ := h ((maximum (generalDensity (G := G) w a b) + y) / 2)
    ⟨by linarith, by linarith⟩
  have h1 := (innerNodes_nonempty_iff_of_maximal hw hb hS).2 (by linarith)
  rw [hV, ← hV'] at h1
  have h2 := (innerNodes_nonempty_iff_of_maximal hw hb hS').1 h1
  linarith

/-- **Section 5** (`sec5:final`). "The subgraph is produced even if the maximal density is equal to
`x`": a minimum cut with a maximal `S` for `g = D` gives a maximum density subgraph.

The paper refers to the choice of a maximal `S`. By the remark to Theorem 1, `V₁` is then nonempty,
and by the proof of Theorem 1, it induces a subgraph of density at least `g`. -/
theorem isMaximum_of_maximal [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    {a b : V → ℝ} (hb : ∀ i, 0 < b i) {M : ℝ}
    (hS : Maximal (guessNetwork G w a b M (maximum (generalDensity (G := G) w a b))).IsMinimumCut
      S) : IsMaximum (generalDensity w a b) (induced G (innerNodes S)) := by
  have hV := (innerNodes_nonempty_iff_of_maximal hw hb hS).2 le_rfl
  have h1 := le_generalDensity_of_isMinimumCut hb hS.prop hV
  have hV' : (induced G (innerNodes S)).verts.Nonempty := hV
  exact (isMaximum_iff_eq_maximum _ hV').2 ((le_maximum _ hV').antisymm h1)

end Goldberg1984
