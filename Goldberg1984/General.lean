module

public import Goldberg1984.Basic.EdgeSum
public import Goldberg1984.Networks
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.LinearCombination

/-! # The reduction with weights on the edges and the nodes

The arguments of Sections 2 and 3 for the density `(w(E₁) + a(V₁)) / b(V₁)` of a subgraph
`(V₁, E₁)`, with weights `w` on the edges, and `a` and `b > 0` on the nodes. The density of
Section 1 has `w = 1`, `a = 0` and `b = 1`, that of Section 5 has `a = 0` and `b = 1`, and those of
Section 6 have `b = 1`, and `a = 0`. -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {a b : V → ℝ} {M g δ l u : ℝ}
  {S : Set (Node V)} {V₀ V₁ : Set V} {H : G.Subgraph} {i : ℕ}

/-- The density of `H` for the weights `w` of the edges, and `a` and `b` of the nodes. -/
noncomputable def generalDensity (w : Sym2 V → ℝ) (a b : V → ℝ) (H : G.Subgraph) : ℝ :=
  (edgeWeight w H + nodeWeight a H) / nodeWeight b H

/-- The number of vertices is the sum of the weights `1` of the vertices. -/
theorem nodeWeight_one [Finite V] (H : G.Subgraph) :
    nodeWeight (fun _ => 1) H = H.verts.ncard := by
  rw [nodeWeight, finsum_mem_const, mul_one]

theorem nodeWeight_zero (H : G.Subgraph) : nodeWeight (fun _ => 0) H = 0 :=
  finsum_mem_zero _

/-- The number of edges is the sum of the weights `1` of the edges. -/
theorem edgeWeight_one [Finite V] (H : G.Subgraph) :
    edgeWeight (fun _ => 1) H = H.edgeSet.ncard := by
  rw [edgeWeight, finsum_mem_const, mul_one]

theorem density_eq_generalDensity [Finite V] :
    (density : G.Subgraph → ℝ) = generalDensity (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
  funext H
  rw [density, generalDensity, nodeWeight_one, nodeWeight_zero, edgeWeight_one, add_zero]

theorem weightedDensity_eq_generalDensity [Finite V] (w : Sym2 V → ℝ) :
    (weightedDensity w : G.Subgraph → ℝ) = generalDensity w (fun _ => 0) (fun _ => 1) := by
  funext H
  rw [weightedDensity, generalDensity, nodeWeight_one, nodeWeight_zero, add_zero]

theorem nodeWeightedDensity_eq_generalDensity [Finite V] (w : Sym2 V → ℝ) (v : V → ℝ) :
    (nodeWeightedDensity w v : G.Subgraph → ℝ) = generalDensity w v (fun _ => 1) := by
  funext H
  rw [nodeWeightedDensity, generalDensity, nodeWeight_one]

theorem ratioDensity_eq_generalDensity (w : Sym2 V → ℝ) (v : V → ℝ) :
    (ratioDensity w v : G.Subgraph → ℝ) = generalDensity w (fun _ => 0) v := by
  funext H
  rw [ratioDensity, generalDensity, nodeWeight_zero, add_zero]

/-- The densities of the subgraphs of a finite graph are bounded. -/
theorem bddAbove_densities [Finite V] (d : G.Subgraph → ℝ) :
    BddAbove (d '' {H | H.verts.Nonempty}) :=
  (Set.toFinite _).bddAbove

/-- For any density, a subgraph is of maximum density if and only if its density is `D`. -/
theorem isMaximum_iff_eq_maximum [Finite V] (d : G.Subgraph → ℝ) (hH : H.verts.Nonempty) :
    IsMaximum d H ↔ d H = maximum d := by
  constructor
  · intro h
    refine le_antisymm (le_csSup (bddAbove_densities d) ⟨H, hH, rfl⟩)
      (csSup_le ⟨_, H, hH, rfl⟩ ?_)
    rintro _ ⟨H', hH', rfl⟩
    exact h.2 H' hH'
  · intro h
    exact ⟨hH, fun H' hH' => h ▸ le_csSup (bddAbove_densities d) ⟨H', hH', rfl⟩⟩

theorem exists_isMaximum [Finite V] [Nonempty V] (d : G.Subgraph → ℝ) :
    ∃ H : G.Subgraph, IsMaximum d H := by
  obtain ⟨H, hH, hmax⟩ := Set.exists_max_image {H : G.Subgraph | H.verts.Nonempty} d
    (Set.toFinite _) ⟨⊤, Set.univ_nonempty⟩
  exact ⟨H, hH, hmax⟩

theorem le_maximum [Finite V] (d : G.Subgraph → ℝ) (hH : H.verts.Nonempty) : d H ≤ maximum d :=
  le_csSup (bddAbove_densities d) ⟨H, hH, rfl⟩

theorem maximum_le [Nonempty V] {d : G.Subgraph → ℝ} {x : ℝ}
    (h : ∀ H : G.Subgraph, H.verts.Nonempty → d H ≤ x) : maximum d ≤ x := by
  refine csSup_le ⟨_, ⊤, Set.univ_nonempty, rfl⟩ ?_
  rintro _ ⟨H, hH, rfl⟩
  exact h H hH

/-- The weight of a nonempty set of nodes is positive. -/
theorem nodeWeight_pos [Finite V] (hb : ∀ i, 0 < b i) (hH : H.verts.Nonempty) :
    0 < nodeWeight b H := by
  obtain ⟨i, hi⟩ := hH
  refine (hb i).trans_le ?_
  have h := finsum_mem_le_of_subset (Set.singleton_subset_iff.2 hi) fun j _ => (hb j).le
  rwa [finsum_mem_singleton] at h

/-- A subgraph has at most the edge weight of the subgraph induced by its vertices. -/
theorem edgeWeight_le_induced [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (H : G.Subgraph) :
    edgeWeight w H ≤ edgeWeight w (induced G H.verts) :=
  finsum_mem_le_of_subset (SimpleGraph.Subgraph.edgeSet_mono
    SimpleGraph.Subgraph.le_induce_top_verts) fun e he =>
      hw e (SimpleGraph.Subgraph.edgeSet_subset _ he)

/-- A subgraph is at most as dense as the subgraph induced by its vertices. -/
theorem generalDensity_le_induced [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (H : G.Subgraph) : generalDensity w a b H ≤ generalDensity w a b (induced G H.verts) :=
  div_le_div_of_nonneg_right (add_le_add_left (edgeWeight_le_induced hw H) _)
    (finsum_nonneg fun i => finsum_nonneg fun _ => (hb i).le)

/-! ### The network -/

/-- The number of arcs of the network. -/
theorem ncard_arcs_guessNetwork [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b : V → ℝ)
    (M g : ℝ) :
    (guessNetwork G w a b M g).arcs.ncard = 2 * (Nat.card V + G.edgeSet.ncard) := by
  have h : (guessNetwork G w a b M g).arcs =
      Prod.map Node.vertex Node.vertex '' {p : V × V | (⊤ : G.Subgraph).Adj p.1 p.2} ∪
        (Set.range (fun i : V => (Node.source, Node.vertex i)) ∪
          Set.range (fun i : V => (Node.vertex i, Node.sink))) := by
    ext p
    constructor
    · rintro (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact .inl ⟨(i, j), hij, rfl⟩
      · exact .inr (.inl ⟨i, rfl⟩)
      · exact .inr (.inr ⟨i, rfl⟩)
    · rintro (⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact .inl ⟨p.1, p.2, hp, rfl⟩
      · exact .inr (.inl ⟨i, rfl⟩)
      · exact .inr (.inr ⟨i, rfl⟩)
  have hv : Function.Injective (Node.vertex : V → Node V) := fun i j h => by cases h; rfl
  have h1 : Disjoint (α := Set (Node V × Node V))
      (Set.range fun i : V => (Node.source, Node.vertex i))
      (Set.range fun i : V => (Node.vertex i, Node.sink)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    cases hj
  have h2 : Disjoint (α := Set (Node V × Node V))
      (Prod.map Node.vertex Node.vertex '' {p : V × V | (⊤ : G.Subgraph).Adj p.1 p.2})
      (Set.range (fun i : V => (Node.source, Node.vertex i)) ∪
        Set.range (fun i : V => (Node.vertex i, Node.sink))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ (⟨j, hj⟩ | ⟨j, hj⟩) <;> cases hj
  rw [h, Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq h1 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (hv.prodMap hv), ← two_mul_ncard_edgeSet,
    SimpleGraph.Subgraph.edgeSet_top, ← Set.image_univ, ← Set.image_univ,
    Set.ncard_image_of_injective _ fun i j h => hv (congrArg Prod.snd h),
    Set.ncard_image_of_injective _ fun i j h => hv (congrArg Prod.fst h), Set.ncard_univ]
  ring

/-- The capacities are nonnegative when `M` is large enough for the guess `g`. -/
theorem guessNetwork_isProper (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hM : 0 ≤ M)
    (h : ∀ i, weightedDegree G w i + 2 * a i ≤ M + 2 * g * b i) :
    (guessNetwork G w a b M g).IsProper where
  source_ne_sink h := by cases h
  loopless i := by
    rintro (⟨i, j, hij, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
    · cases h
      exact G.irrefl hij
    · cases h
    · cases h
  capacity_nonneg
    | .vertex i, .vertex j => by
      by_cases hij : G.Adj i j
      · simpa [guessNetwork, hij] using hw _ hij
      · simp [guessNetwork, hij]
    | .source, .vertex _ => hM
    | .vertex i, .sink => by
      have := h i
      simp only [guessNetwork]
      linarith
    | .source, .source | .source, .sink | .sink, _ | .vertex _, .source => le_rfl
  capacity_eq_zero
    | .vertex i, .vertex j, h => by
      have hij : ¬ G.Adj i j := fun hij => h (.inl ⟨i, j, hij, rfl⟩)
      simp [guessNetwork, hij]
    | .source, .vertex i, h => (h (.inr (.inl ⟨i, rfl⟩))).elim
    | .vertex i, .sink, h => (h (.inr (.inr ⟨i, rfl⟩))).elim
    | .source, .source, _ | .source, .sink, _ | .sink, _, _ | .vertex _, .source, _ => rfl

/-- Twice the weight of the edges of the subgraph induced by `V₁` is the sum of the `d_i` over
`i ∈ V₁` minus the capacities of the arcs from `V₁` to `V₂`. -/
theorem two_mul_edgeWeight_induced [Finite V] (w : Sym2 V → ℝ) (V₁ : Set V) :
    2 * edgeWeight w (induced G V₁) = ∑ᶠ i ∈ V₁, weightedDegree G w i -
      ∑ᶠ p ∈ {p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}, w s(p.1, p.2) := by
  classical
  have := Fintype.ofFinite V
  rw [edgeWeight, two_mul_finsum_edgeSet, eq_sub_iff_add_eq]
  simp only [weightedDegree, finsum_mem_eq_sum_ite, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases hi : i ∈ V₁
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ V₁ <;> by_cases hij : G.Adj i j <;> simp [induced, hi, hj, hij]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j _ => by simp [induced, hi]

/-- A sum over the nodes of the network. -/
theorem sum_node [Fintype V] [Fintype (Node V)] (f : Node V → ℝ) :
    ∑ x, f x = f .source + f .sink + ∑ i, f (.vertex i) := by
  classical
  have h : (Finset.univ : Finset (Node V)) =
      insert .source (insert .sink (Finset.univ.image Node.vertex)) := by
    ext x
    cases x <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image fun i _ j _ h => by cases h; rfl, add_assoc]

/-- The capacity of a cut is the sum of the capacities of the arcs from the source to `V₂`, from
`V₁` to the sink, and from `V₁` to `V₂`. -/
theorem cutCapacity_guessNetwork_eq_add [Finite V] (hS : (guessNetwork G w a b M g).IsCut S) :
    (guessNetwork G w a b M g).cutCapacity S = ∑ᶠ _j ∈ (innerNodes S)ᶜ, M +
      ∑ᶠ i ∈ innerNodes S, (M + 2 * g * b i - weightedDegree G w i - 2 * a i) +
        ∑ᶠ p ∈ {p : V × V | p.1 ∈ innerNodes S ∧ p.2 ∉ innerNodes S ∧ G.Adj p.1 p.2},
          w s(p.1, p.2) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Node V)
  have hs : Node.source ∈ S := hS.1
  have ht : Node.sink ∉ S := hS.2
  rw [Network.cutCapacity_eq_sum, Fintype.sum_prod_type, sum_node]
  simp only [sum_node, finsum_mem_eq_sum_ite, Fintype.sum_prod_type]
  simp [hs, ht, guessNetwork, innerNodes, Finset.sum_add_distrib, add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : Node.vertex i ∈ S <;> by_cases hj : Node.vertex j ∈ S <;> simp [hi, hj]

/-- The capacity of a cut, without a division. -/
theorem cutCapacity_guessNetwork [Finite V] (hS : (guessNetwork G w a b M g).IsCut S) :
    (guessNetwork G w a b M g).cutCapacity S = M * Nat.card V +
      2 * (g * nodeWeight b (induced G (innerNodes S)) - edgeWeight w (induced G (innerNodes S)) -
        nodeWeight a (induced G (innerNodes S))) := by
  have h1 : ∑ᶠ _j ∈ (innerNodes S)ᶜ, M +
      ∑ᶠ i ∈ innerNodes S, (M + 2 * g * b i - weightedDegree G w i - 2 * a i) =
        M * Nat.card V + 2 * g * nodeWeight b (induced G (innerNodes S)) -
          ∑ᶠ i ∈ innerNodes S, weightedDegree G w i -
            2 * nodeWeight a (induced G (innerNodes S)) := by
    classical
    have := Fintype.ofFinite V
    have h2 : M * Nat.card V = ∑ _i : V, M := by simp [mul_comm]
    simp only [nodeWeight, finsum_mem_eq_sum_ite, h2, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ innerNodes S <;> simp [induced, hi]
  rw [cutCapacity_guessNetwork_eq_add hS, h1]
  linear_combination two_mul_edgeWeight_induced (G := G) w (innerNodes S)

/-- The cut with `V₁ = ∅` has the capacity `M |V|`. -/
theorem cutCapacity_guessNetwork_of_empty [Finite V] (hS : (guessNetwork G w a b M g).IsCut S)
    (hV : innerNodes S = ∅) : (guessNetwork G w a b M g).cutCapacity S = M * Nat.card V := by
  have h (v : V → ℝ) : nodeWeight v (induced G ∅) = 0 := finsum_mem_empty
  have h' : edgeWeight w (induced G ∅) = 0 := by
    have : (induced G ∅).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => simp [induced]
    rw [edgeWeight, this, finsum_mem_empty]
  rw [cutCapacity_guessNetwork hS, hV, h, h, h']
  ring

/-- The capacity of a cut is `M |V| + 2 b(V₁) (g - D₁)`, for the density `D₁` of the subgraph
induced by `V₁`. -/
theorem cutCapacity_guessNetwork_eq [Finite V] (hb : ∀ i, 0 < b i)
    (hS : (guessNetwork G w a b M g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w a b M g).cutCapacity S = M * Nat.card V +
      2 * nodeWeight b (induced G (innerNodes S)) *
        (g - generalDensity w a b (induced G (innerNodes S))) := by
  have h : nodeWeight b (induced G (innerNodes S)) ≠ 0 := (nodeWeight_pos hb hV).ne'
  rw [cutCapacity_guessNetwork hS, generalDensity]
  field_simp
  ring

/-- `({s}, V ∪ {t})` is a cut. -/
theorem isCut_source : (guessNetwork G w a b M g).IsCut {.source} :=
  ⟨rfl, fun h => by cases h⟩

/-- For `S = {s}`, the set `V₁` is empty. -/
theorem innerNodes_source : innerNodes ({.source} : Set (Node V)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by cases h

/-- `(V₁ ∪ {s}, V₂ ∪ {t})` is a cut. -/
theorem isCut_insert (V₁ : Set V) :
    (guessNetwork G w a b M g).IsCut (insert .source (Node.vertex '' V₁)) :=
  ⟨.inl rfl, fun h => by rcases h with h | ⟨i, -, h⟩ <;> cases h⟩

/-- The set `V₁` of the cut `(V₁ ∪ {s}, V₂ ∪ {t})`. -/
theorem innerNodes_insert (V₁ : Set V) :
    innerNodes (insert .source (Node.vertex '' V₁)) = V₁ := by
  ext i
  simp [innerNodes]

/-- The cut of the set of vertices of a subgraph `H` has at most the capacity
`M |V| + 2 b(H) (g - D')`, where `D'` is the density of `H`. -/
theorem cutCapacity_guessNetwork_insert_le [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (hH : H.verts.Nonempty) (M g : ℝ) :
    (guessNetwork G w a b M g).cutCapacity (insert .source (Node.vertex '' H.verts)) ≤
      M * Nat.card V + 2 * nodeWeight b H * (g - generalDensity w a b H) := by
  have h := cutCapacity_guessNetwork_eq (w := w) (a := a) (M := M) (g := g) hb
    (isCut_insert (G := G) H.verts) (by rwa [innerNodes_insert])
  rw [innerNodes_insert] at h
  rw [h]
  have h1 := generalDensity_le_induced (a := a) hw hb H
  have h2 : 0 ≤ 2 * nodeWeight b H := by linarith [nodeWeight_pos hb hH]
  have h3 : nodeWeight b (induced G H.verts) = nodeWeight b H := rfl
  rw [h3]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left h1 g) h2]

/-- Theorem 1, first case: `V₁ ≠ ∅` gives a subgraph of density at least `g`. -/
theorem le_generalDensity_of_isMinimumCut [Finite V] (hb : ∀ i, 0 < b i)
    (hS : (guessNetwork G w a b M g).IsMinimumCut S) (hV : (innerNodes S).Nonempty) :
    g ≤ generalDensity w a b (induced G (innerNodes S)) := by
  have h := hS.2 _ isCut_source
  rw [cutCapacity_guessNetwork_of_empty isCut_source innerNodes_source,
    cutCapacity_guessNetwork_eq hb hS.1 hV] at h
  have h1 : 0 < nodeWeight b (induced G (innerNodes S)) := nodeWeight_pos hb hV
  by_contra! h2
  linarith [mul_pos (mul_pos two_pos h1) (sub_pos.2 h2)]

/-- Theorem 1, second case: when `V₁ = ∅`, no subgraph has a density greater than `g`. -/
theorem generalDensity_le_of_isMinimumCut [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (hS : (guessNetwork G w a b M g).IsMinimumCut S) (hV : innerNodes S = ∅)
    (hH : H.verts.Nonempty) : generalDensity w a b H ≤ g := by
  by_contra! h
  have h1 := hS.2 _ (isCut_insert H.verts)
  rw [cutCapacity_guessNetwork_of_empty hS.1 hV] at h1
  have h2 := cutCapacity_guessNetwork_insert_le (a := a) hw hb hH M g
  linarith [mul_pos (mul_pos two_pos (nodeWeight_pos hb hH)) (sub_pos.2 h)]

/-- The set `S = {s}` is the one with `V₁ = ∅`. -/
theorem innerNodes_eq_empty_iff (hS : (guessNetwork G w a b M g).IsCut S) :
    innerNodes S = ∅ ↔ S = {.source} := by
  constructor
  · intro h
    ext x
    cases x with
    | source => exact ⟨fun _ => rfl, fun _ => hS.1⟩
    | sink => exact ⟨fun h' => (hS.2 h').elim, fun h' => by cases h'⟩
    | vertex i =>
      exact ⟨fun h' => (Set.eq_empty_iff_forall_notMem.1 h i h').elim, fun h' => by cases h'⟩
  · rintro rfl
    exact innerNodes_source

/-- **Section 5** (`sec5:remark.weighted`). The remark to Theorem 1, for all the weights: for a
minimum cut with a maximal `S`, `V₁ ≠ ∅` if and only if `g ≤ D`. -/
theorem innerNodes_nonempty_iff_of_maximal [Finite V] [Nonempty V]
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (hS : Maximal (guessNetwork G w a b M g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (generalDensity (G := G) w a b) := by
  constructor
  · intro hV
    exact (le_generalDensity_of_isMinimumCut hb hS.1 hV).trans (le_maximum _ hV)
  · intro hg
    by_contra! hV
    obtain ⟨H, hH⟩ := exists_isMaximum (G := G) (generalDensity w a b)
    rw [← (isMaximum_iff_eq_maximum _ hH.1).1 hH] at hg
    have h1 := cutCapacity_guessNetwork_insert_le (a := a) hw hb hH.1 M g
    have h2 := mul_nonneg (mul_nonneg two_pos.le (nodeWeight_pos hb hH.1).le) (sub_nonneg.2 hg)
    have h3 : (guessNetwork G w a b M g).IsMinimumCut (insert .source (Node.vertex '' H.verts)) :=
      ⟨isCut_insert _, fun S' hS' => by
        have h4 := hS.1.2 S' hS'
        rw [cutCapacity_guessNetwork_of_empty hS.1.1 hV] at h4
        linarith⟩
    have h4 : S ⊆ insert .source (Node.vertex '' H.verts) := by
      rw [(innerNodes_eq_empty_iff hS.1.1).1 hV]
      exact Set.singleton_subset_iff.2 (.inl rfl)
    obtain ⟨i, hi⟩ := hH.1
    exact Set.eq_empty_iff_forall_notMem.1 hV i (hS.2 h3 h4 (.inr ⟨i, hi, rfl⟩))

/-! ### The binary search -/

/-- One execution of the body of the loop: from the values `(l, u, V₁)` of the variables to the next
ones. -/
inductive Step (𝒩 : ℝ → Network (Node V)) (δ : ℝ) : ℝ × ℝ × Set V → ℝ × ℝ × Set V → Prop
  | lower {l u : ℝ} {V₁ : Set V} {S : Set (Node V)} (large : δ ≤ u - l)
      (cut : (𝒩 ((u + l) / 2)).IsMinimumCut S) (eq : S = {.source}) :
      Step 𝒩 δ (l, u, V₁) (l, (u + l) / 2, V₁)
  | raise {l u : ℝ} {V₁ : Set V} {S : Set (Node V)} (large : δ ≤ u - l)
      (cut : (𝒩 ((u + l) / 2)).IsMinimumCut S) (ne : S ≠ {.source}) :
      Step 𝒩 δ (l, u, V₁) ((u + l) / 2, u, innerNodes S)

/-- The runs of the algorithm are sequences of executions of the body of the loop. -/
theorem search_iff {𝒩 : ℝ → Network (Node V)} :
    Search 𝒩 δ i l u V₀ V₁ ↔ ∃ l' u', u' - l' < δ ∧ ∃ x : ℕ → ℝ × ℝ × Set V,
      x 0 = (l, u, V₀) ∧ x i = (l', u', V₁) ∧ ∀ j < i, Step 𝒩 δ (x j) (x (j + 1)) := by
  constructor
  · have key {i : ℕ} {l u l₁ u₁ : ℝ} {V₀ V₂ V₁ : Set V}
        (hstep : Step 𝒩 δ (l, u, V₀) (l₁, u₁, V₂))
        (h : ∃ l' u', u' - l' < δ ∧ ∃ x : ℕ → ℝ × ℝ × Set V, x 0 = (l₁, u₁, V₂) ∧
          x i = (l', u', V₁) ∧ ∀ j < i, Step 𝒩 δ (x j) (x (j + 1))) :
        ∃ l' u', u' - l' < δ ∧ ∃ x : ℕ → ℝ × ℝ × Set V, x 0 = (l, u, V₀) ∧
          x (i + 1) = (l', u', V₁) ∧ ∀ j < i + 1, Step 𝒩 δ (x j) (x (j + 1)) := by
      obtain ⟨l', u', hlu, x, h0, hi, hx⟩ := h
      refine ⟨l', u', hlu, fun j => j.casesOn (l, u, V₀) x, rfl, hi, fun j hj => ?_⟩
      cases j with
      | zero => exact Eq.subst (motive := Step 𝒩 δ (l, u, V₀)) h0.symm hstep
      | succ j => exact hx j (Nat.lt_of_succ_lt_succ hj)
    intro h
    induction h with
    | stop small =>
      exact ⟨_, _, small, fun _ => _, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | lower large cut eq _ ih => exact key (.lower large cut eq) ih
    | raise large cut ne _ ih => exact key (.raise large cut ne) ih
  · rintro ⟨l', u', hlu, x, h0, hi, hx⟩
    induction i generalizing l u V₀ x with
    | zero =>
      obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ u = u' ∧ V₀ = V₁ := by
        simpa only [Prod.mk.injEq] using h0.symm.trans hi
      exact .stop hlu
    | succ i ih =>
      have h1 := hx 0 i.succ_pos
      have h2 {l₁ u₁ : ℝ} {V₂ : Set V} (h : x 1 = (l₁, u₁, V₂)) : Search 𝒩 δ i l₁ u₁ V₂ V₁ :=
        ih (fun j => x (j + 1)) h hi fun j hj => hx (j + 1) (Nat.succ_lt_succ hj)
      rw [h0] at h1
      generalize h3 : x (0 + 1) = y at h1
      cases h1 with
      | lower large cut eq => exact .lower large cut eq (h2 h3)
      | raise large cut ne => exact .raise large cut ne (h2 h3)

/-- A run of the algorithm is a sequence of executions of the body of the loop, which ends when the
interval is shorter than `δ`. -/
theorem Search.exists_reflTransGen {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) :
    ∃ l' u', u' - l' < δ ∧ Relation.ReflTransGen (Step 𝒩 δ) (l, u, V₀) (l', u', V₁) := by
  obtain ⟨l', u', hlu, x, h0, hi, hx⟩ := search_iff.1 h
  refine ⟨l', u', hlu, h0 ▸ hi ▸ ?_⟩
  have (j : ℕ) (hj : j ≤ i) : Relation.ReflTransGen (Step 𝒩 δ) (x 0) (x j) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).tail (hx j hj)
  exact this i le_rfl

/-- The invariant of the loop: `V₁` keeps its first value while `l` does, and afterwards it is
nonempty and induces a subgraph of density at least `l`; and `D` is between `l` and `u`. -/
theorem invariant [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (hl : l ≤ maximum (generalDensity (G := G) w a b))
    (hu : maximum (generalDensity (G := G) w a b) ≤ u) {l' u' : ℝ}
    (h : Relation.ReflTransGen (Step (guessNetwork G w a b M) δ) (l, u, V₀) (l', u', V₁)) :
    ((l' = l ∧ V₁ = V₀) ∨ (V₁.Nonempty ∧ l' ≤ generalDensity w a b (induced G V₁))) ∧
      l' ≤ maximum (generalDensity (G := G) w a b) ∧
        maximum (generalDensity (G := G) w a b) ≤ u' := by
  generalize hy : ((l', u', V₁) : ℝ × ℝ × Set V) = y at h
  induction h generalizing l' u' V₁ with
  | refl =>
    obtain ⟨rfl, rfl, rfl⟩ : l' = l ∧ u' = u ∧ V₁ = V₀ := by simpa only [Prod.mk.injEq] using hy
    exact ⟨.inl ⟨rfl, rfl⟩, hl, hu⟩
  | tail _ hstep ih =>
    cases hstep with
    | lower large cut eq =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hy
      obtain ⟨h1, h2, -⟩ := ih rfl
      exact ⟨h1, h2, maximum_le fun H hH => generalDensity_le_of_isMinimumCut hw hb cut
        ((innerNodes_eq_empty_iff cut.1).2 eq) hH⟩
    | raise large cut ne =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hy
      obtain ⟨-, -, h3⟩ := ih rfl
      have hV := Set.ne_empty_iff_nonempty.1 fun h => ne ((innerNodes_eq_empty_iff cut.1).1 h)
      have h1 := le_generalDensity_of_isMinimumCut hb cut hV
      exact ⟨.inr ⟨hV, h1⟩, h1.trans (le_maximum _ hV), h3⟩

/-- The algorithm terminates, whatever minimum cuts it finds. -/
theorem exists_search [Finite V] {𝒩 : ℝ → Network (Node V)}
    (h𝒩 : ∀ g, (𝒩 g).source ≠ (𝒩 g).sink) (hδ : 0 < δ) (l u : ℝ) (V₀ : Set V) :
    ∃ i V₁, Search 𝒩 δ i l u V₀ V₁ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, u - l < 2 ^ k * δ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((u - l) / δ) one_lt_two
    exact ⟨k, (div_lt_iff₀ hδ).1 hk⟩
  induction k generalizing l u V₀ with
  | zero => exact ⟨0, V₀, .stop (by simpa using hk)⟩
  | succ k ih =>
    by_cases hlu : u - l < δ
    · exact ⟨0, V₀, .stop hlu⟩
    · obtain ⟨S, hS⟩ := Network.exists_isMinimumCut (h𝒩 ((u + l) / 2))
      rw [pow_succ] at hk
      by_cases h : S = {.source}
      · obtain ⟨i, V₁, hi⟩ := ih l ((u + l) / 2) V₀ (by linarith)
        exact ⟨i + 1, V₁, .lower (not_lt.1 hlu) hS h hi⟩
      · obtain ⟨i, V₁, hi⟩ := ih ((u + l) / 2) u (innerNodes S) (by linarith)
        exact ⟨i + 1, V₁, .raise (not_lt.1 hlu) hS h hi⟩

/-- Each execution of the body of the loop halves the interval, which is shorter than `δ` for the
first time at the end. -/
theorem Search.lt_and_le {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) :
    u - l < 2 ^ i * δ ∧ ∀ k, i = k + 1 → 2 ^ k * δ ≤ u - l := by
  have key {i : ℕ} {x : ℝ} (hx : δ ≤ x)
      (h : x / 2 < 2 ^ i * δ ∧ ∀ k, i = k + 1 → 2 ^ k * δ ≤ x / 2) :
      x < 2 ^ (i + 1) * δ ∧ ∀ k, i + 1 = k + 1 → 2 ^ k * δ ≤ x := by
    refine ⟨by rw [pow_succ]; linarith [h.1], fun k hk => ?_⟩
    obtain rfl : i = k := Nat.succ_injective hk
    cases i with
    | zero => simpa using hx
    | succ i => rw [pow_succ]; linarith [h.2 i rfl]
  induction h with
  | stop small => exact ⟨by simpa using small, fun k hk => by cases hk⟩
  | @lower i l u _ _ _ large _ _ _ ih =>
    exact key large (by rwa [show (u + l) / 2 - l = (u - l) / 2 by ring] at ih)
  | @raise i l u _ _ _ large _ _ _ ih =>
    exact key large (by rwa [show u - (u + l) / 2 = (u - l) / 2 by ring] at ih)

/-- The number of executions of the loop does not depend on the minimum cuts. -/
theorem Search.iterations {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) (hδ : 0 < δ)
    (hlu : δ ≤ u - l) : i = Nat.log 2 ⌊(u - l) / δ⌋₊ + 1 := by
  obtain ⟨h1, h2⟩ := h.lt_and_le
  cases i with
  | zero => exact absurd h1 (by simpa using hlu)
  | succ k =>
    have h3 : (0 : ℝ) ≤ (u - l) / δ := div_nonneg (hδ.le.trans hlu) hδ.le
    rw [Nat.log_eq_of_pow_le_of_lt_pow (m := k)]
    · rw [Nat.le_floor_iff h3, le_div_iff₀ hδ]
      exact_mod_cast h2 k rfl
    · rw [Nat.floor_lt h3, div_lt_iff₀ hδ]
      exact_mod_cast h1

/-- The first value of `V₁` is the result when no guess was raised, and otherwise it does not
matter. -/
theorem Search.of_start {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) (V₂ : Set V) :
    Search 𝒩 δ i l u V₂ V₁ ∨ (V₁ = V₀ ∧ Search 𝒩 δ i l u V₂ V₂) := by
  induction h with
  | stop small => exact .inr ⟨rfl, .stop small⟩
  | lower large cut eq _ ih =>
    exact ih.imp (.lower large cut eq) fun h => ⟨h.1, .lower large cut eq h.2⟩
  | raise large cut ne rest _ => exact .inl (.raise large cut ne rest)

/-- The algorithm returns a subgraph of maximum density, if it starts with an interval that contains
`D`, and different densities differ by `δ` at least. -/
theorem Search.isMaximum [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (h : Search (guessNetwork G w a b M) δ i l u V₀ V₁)
    (hl : l ≤ maximum (generalDensity (G := G) w a b))
    (hu : maximum (generalDensity (G := G) w a b) ≤ u)
    (hδ : ∀ H H' : G.Subgraph, H.verts.Nonempty → H'.verts.Nonempty →
      generalDensity w a b H < generalDensity w a b H' →
        generalDensity w a b H + δ ≤ generalDensity w a b H')
    (h₀ : (V₀.Nonempty ∧ l ≤ generalDensity w a b (induced G V₀)) ∨
      l + δ ≤ maximum (generalDensity (G := G) w a b)) :
    IsMaximum (generalDensity w a b) (induced G V₁) := by
  obtain ⟨l', u', hlu, hsteps⟩ := h.exists_reflTransGen
  obtain ⟨h1, -, h3⟩ := invariant hw hb hl hu hsteps
  have h4 : V₁.Nonempty ∧ l' ≤ generalDensity w a b (induced G V₁) := by
    rcases h1 with ⟨rfl, rfl⟩ | h1
    · exact h₀.elim id fun h₀ => by linarith
    · exact h1
  refine ⟨h4.1, fun H hH => ?_⟩
  by_contra! h5
  linarith [hδ _ _ h4.1 hH h5, le_maximum (generalDensity w a b) hH, h4.2]

end Goldberg1984
