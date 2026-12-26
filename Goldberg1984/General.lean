module

public import Goldberg1984.Networks

/-! # The reduction with weights on the edges and the nodes

The arguments of Sections 2 and 3 for the density `(w(E₁) + a(V₁)) / b(V₁)` of a subgraph
`(V₁, E₁)`, with weights `w` on the edges, and `a` and `b > 0` on the nodes. The density of Section 1
has `w = 1`, `a = 0` and `b = 1`, that of Section 5 has `a = 0` and `b = 1`, and those of Section 6
have `b = 1`, and `a = 0`. -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {a b : V → ℝ} {M g δ l u : ℝ}
  {S : Set (Node V)} {V₀ V₁ : Set V} {H : G.Subgraph} {i : ℕ}

/-- The density of `H` for the weights `w` of the edges, and `a` and `b` of the nodes. -/
noncomputable def generalDensity (w : Sym2 V → ℝ) (a b : V → ℝ) (H : G.Subgraph) : ℝ :=
  (edgeWeight w H + nodeWeight a H) / nodeWeight b H

theorem density_eq_generalDensity [Finite V] :
    (density : G.Subgraph → ℝ) = generalDensity (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
  sorry

theorem weightedDensity_eq_generalDensity [Finite V] (w : Sym2 V → ℝ) :
    (weightedDensity w : G.Subgraph → ℝ) = generalDensity w (fun _ => 0) (fun _ => 1) := by
  sorry

theorem nodeWeightedDensity_eq_generalDensity [Finite V] (w : Sym2 V → ℝ) (v : V → ℝ) :
    (nodeWeightedDensity w v : G.Subgraph → ℝ) = generalDensity w v (fun _ => 1) := by
  sorry

theorem ratioDensity_eq_generalDensity (w : Sym2 V → ℝ) (v : V → ℝ) :
    (ratioDensity w v : G.Subgraph → ℝ) = generalDensity w (fun _ => 0) v := by
  sorry

/-- For any density, a subgraph is of maximum density if and only if its density is `D`. -/
theorem isMaximum_iff_eq_maximum [Finite V] (d : G.Subgraph → ℝ) (hH : H.verts.Nonempty) :
    IsMaximum d H ↔ d H = maximum d := by
  sorry

theorem exists_isMaximum [Finite V] [Nonempty V] (d : G.Subgraph → ℝ) :
    ∃ H : G.Subgraph, IsMaximum d H := by
  sorry

theorem le_maximum [Finite V] (d : G.Subgraph → ℝ) (hH : H.verts.Nonempty) : d H ≤ maximum d := by
  sorry

theorem maximum_le [Nonempty V] {d : G.Subgraph → ℝ} {x : ℝ}
    (h : ∀ H : G.Subgraph, H.verts.Nonempty → d H ≤ x) : maximum d ≤ x := by
  sorry

/-- A subgraph is at most as dense as the subgraph induced by its vertices. -/
theorem generalDensity_le_induced [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (H : G.Subgraph) : generalDensity w a b H ≤ generalDensity w a b (induced G H.verts) := by
  sorry

/-- The number of arcs of the network. -/
theorem ncard_arcs_guessNetwork [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b : V → ℝ)
    (M g : ℝ) :
    (guessNetwork G w a b M g).arcs.ncard = 2 * (Nat.card V + G.edgeSet.ncard) := by
  sorry

/-- The capacities are nonnegative when `M` is large enough for the guess `g`. -/
theorem guessNetwork_isProper (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hM : 0 ≤ M)
    (h : ∀ i, weightedDegree G w i + 2 * a i ≤ M + 2 * g * b i) :
    (guessNetwork G w a b M g).IsProper := by
  sorry

/-- Twice the weight of the edges of the subgraph induced by `V₁` is the sum of the `d_i` over
`i ∈ V₁` minus the capacities of the arcs from `V₁` to `V₂`. -/
theorem two_mul_edgeWeight_induced [Finite V] (w : Sym2 V → ℝ) (V₁ : Set V) :
    2 * edgeWeight w (induced G V₁) = ∑ᶠ i ∈ V₁, weightedDegree G w i -
      ∑ᶠ p ∈ {p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}, w s(p.1, p.2) := by
  sorry

/-- The capacity of a cut, without a division. -/
theorem cutCapacity_guessNetwork [Finite V] (hS : (guessNetwork G w a b M g).IsCut S) :
    (guessNetwork G w a b M g).cutCapacity S = M * Nat.card V +
      2 * (g * nodeWeight b (induced G (innerNodes S)) - edgeWeight w (induced G (innerNodes S)) -
        nodeWeight a (induced G (innerNodes S))) := by
  sorry

/-- The capacity of a cut is `M |V| + 2 b(V₁) (g - D₁)`, for the density `D₁` of the subgraph
induced by `V₁`. -/
theorem cutCapacity_guessNetwork_eq [Finite V] (hb : ∀ i, 0 < b i)
    (hS : (guessNetwork G w a b M g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w a b M g).cutCapacity S = M * Nat.card V +
      2 * nodeWeight b (induced G (innerNodes S)) *
        (g - generalDensity w a b (induced G (innerNodes S))) := by
  sorry

/-- Theorem 1, first case: `V₁ ≠ ∅` gives a subgraph of density at least `g`. -/
theorem le_generalDensity_of_isMinimumCut [Finite V] (hb : ∀ i, 0 < b i)
    (hS : (guessNetwork G w a b M g).IsMinimumCut S) (hV : (innerNodes S).Nonempty) :
    g ≤ generalDensity w a b (induced G (innerNodes S)) := by
  sorry

/-- Theorem 1, second case: when `V₁ = ∅`, no subgraph has a density greater than `g`. -/
theorem generalDensity_le_of_isMinimumCut [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hb : ∀ i, 0 < b i) (hS : (guessNetwork G w a b M g).IsMinimumCut S) (hV : innerNodes S = ∅)
    (hH : H.verts.Nonempty) : generalDensity w a b H ≤ g := by
  sorry

/-- For a minimum cut with a maximal `S`, `V₁ ≠ ∅` if and only if `g ≤ D`. -/
theorem innerNodes_nonempty_iff_of_maximal [Finite V] [Nonempty V]
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (hS : Maximal (guessNetwork G w a b M g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (generalDensity (G := G) w a b) := by
  sorry

/-- The set `S = {s}` is the one with `V₁ = ∅`. -/
theorem innerNodes_eq_empty_iff (hS : (guessNetwork G w a b M g).IsCut S) :
    innerNodes S = ∅ ↔ S = {.source} := by
  sorry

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
  sorry

/-- The invariant of the loop: `V₁` keeps its first value while `l` does, and afterwards it is
nonempty and induces a subgraph of density at least `l`; and `D` is between `l` and `u`. -/
theorem invariant [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i)
    (hl : l ≤ maximum (generalDensity (G := G) w a b))
    (hu : maximum (generalDensity (G := G) w a b) ≤ u) {l' u' : ℝ}
    (h : Relation.ReflTransGen (Step (guessNetwork G w a b M) δ) (l, u, V₀) (l', u', V₁)) :
    ((l' = l ∧ V₁ = V₀) ∨ (V₁.Nonempty ∧ l' ≤ generalDensity w a b (induced G V₁))) ∧
      l' ≤ maximum (generalDensity (G := G) w a b) ∧
        maximum (generalDensity (G := G) w a b) ≤ u' := by
  sorry

/-- The algorithm terminates, whatever minimum cuts it finds. -/
theorem exists_search [Finite V] {𝒩 : ℝ → Network (Node V)}
    (h𝒩 : ∀ g, (𝒩 g).source ≠ (𝒩 g).sink) (hδ : 0 < δ) (l u : ℝ) (V₀ : Set V) :
    ∃ i V₁, Search 𝒩 δ i l u V₀ V₁ := by
  sorry

/-- The number of executions of the loop does not depend on the minimum cuts. -/
theorem Search.iterations {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) (hδ : 0 < δ)
    (hlu : δ ≤ u - l) : i = Nat.log 2 ⌊(u - l) / δ⌋₊ + 1 := by
  sorry

/-- The first value of `V₁` is the result when no guess was raised, and otherwise it does not
matter. -/
theorem Search.of_start {𝒩 : ℝ → Network (Node V)} (h : Search 𝒩 δ i l u V₀ V₁) (V₂ : Set V) :
    Search 𝒩 δ i l u V₂ V₁ ∨ (V₁ = V₀ ∧ Search 𝒩 δ i l u V₂ V₂) := by
  sorry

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
  sorry

end Goldberg1984
