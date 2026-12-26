module

public import Goldberg1984.General

/-! # Section 1: the density of a graph

The density is half the average degree, and the algorithm also applies to directed graphs. -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V}

/-- The average degree of a graph, for a subgraph `H` of `G`. -/
noncomputable def averageDegree (H : G.Subgraph) : ℝ :=
  (∑ᶠ i ∈ H.verts, ((H.neighborSet i).ncard : ℝ)) / H.verts.ncard

/-- The sum of the degrees of the vertices is twice the number of edges. -/
theorem sum_ncard_neighborSet [Finite V] (H : G.Subgraph) :
    ∑ᶠ i ∈ H.verts, ((H.neighborSet i).ncard : ℝ) = 2 * H.edgeSet.ncard := by
  have h (i : V) :
      (H.neighborSet i).ncard = {p ∈ {p : V × V | H.Adj p.1 p.2} | p.1 = i}.ncard := by
    rw [← Set.ncard_image_of_injective (H.neighborSet i) (Prod.mk_right_injective i)]
    congr 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨j, hj, h⟩
      cases h
      exact ⟨hj, rfl⟩
    · rintro ⟨hxy, rfl⟩
      exact ⟨y, hxy, rfl⟩
  simp_rw [h]
  rw [finsum_mem_ncard_fiber _ Prod.fst H.verts fun p hp => H.edge_vert hp,
    ← two_mul_ncard_edgeSet]
  push_cast
  rfl

/-- **Section 1** (`sec1:average-degree`). "The density of a graph is half the average degree." -/
theorem density_eq_half_averageDegree [Finite V] (H : G.Subgraph) :
    density H = averageDegree H / 2 := by
  rw [density, averageDegree, sum_ncard_neighborSet]
  ring

/-- **Section 1** (`sec1:equivalent`). "The problem is equivalent to that of finding a maximum
average degree subgraph of a graph." -/
theorem isMaximum_density_iff_averageDegree [Finite V] (H : G.Subgraph) :
    IsMaximum density H ↔ IsMaximum averageDegree H := by
  have h (x y : ℝ) : x / 2 ≤ y / 2 ↔ x ≤ y := div_le_div_iff_of_pos_right two_pos
  simp only [IsMaximum, density_eq_half_averageDegree, h]

/-! ### Directed graphs

The undirected graph associated with a directed graph has an edge for each arc, so that two arcs
`(i, j)` and `(j, i)` give two parallel edges. It is the simple graph of the pairs with an arc, with
the weights of `arcWeight` (Section 5). -/

/-- A subgraph of the directed graph with the arcs `A`: a set of vertices and a set of arcs between
them. -/
structure IsDirectedSubgraph (A : Set (V × V)) (V₁ : Set V) (A₁ : Set (V × V)) : Prop where
  subset : A₁ ⊆ A
  mem : ∀ p ∈ A₁, p.1 ∈ V₁ ∧ p.2 ∈ V₁

/-- The pairs of vertices that are joined by an arc. -/
def undirected (A : Set (V × V)) : SimpleGraph V := .fromRel fun i j => (i, j) ∈ A

/-- The number of arcs, `1` or `2`, between the ends of an edge. -/
noncomputable def arcWeight (A : Set (V × V)) (e : Sym2 V) : ℝ :=
  {p ∈ A | s(p.1, p.2) = e}.ncard

/-- The weight of the edges of the subgraph induced by `V₁` in the associated undirected graph is
the number of arcs between the vertices of `V₁`. -/
theorem edgeWeight_arcWeight [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) (V₁ : Set V) :
    edgeWeight (arcWeight A) (induced (undirected A) V₁) =
      {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁}.ncard := by
  rw [← finsum_mem_ncard_fiber {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁} (fun p => s(p.1, p.2))
    (induced (undirected A) V₁).edgeSet, edgeWeight]
  · refine finsum_mem_congr rfl fun e he => ?_
    rw [arcWeight]
    congr 2
    ext p
    constructor
    · rintro ⟨hp, rfl⟩
      exact ⟨⟨hp, he.1, he.2.1⟩, rfl⟩
    · exact fun hp => ⟨hp.1.1, hp.2⟩
  · rintro ⟨i, j⟩ ⟨hp, hi, hj⟩
    have hij : i ≠ j := fun h => hA i (by rwa [← h] at hp)
    have h : (undirected A).Adj i j := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, .inl hp⟩
    exact ⟨hi, hj, h⟩

/-- **Section 1** (`sec1:directed.density`). A directed subgraph is at most as dense as the subgraph
induced by its vertices in the associated undirected graph, and as dense if it has all the arcs
between its vertices. -/
theorem directed_density [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) {V₁ : Set V}
    {A₁ : Set (V × V)} (h : IsDirectedSubgraph A V₁ A₁) :
    (A₁.ncard : ℝ) / V₁.ncard ≤ weightedDensity (arcWeight A) (induced (undirected A) V₁) ∧
      (A₁ = {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁} →
        (A₁.ncard : ℝ) / V₁.ncard = weightedDensity (arcWeight A) (induced (undirected A) V₁)) := by
  rw [weightedDensity, edgeWeight_arcWeight hA]
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    (Nat.cast_nonneg _), fun h' => h' ▸ rfl⟩
  exact fun p hp => ⟨h.subset hp, h.mem p hp⟩

/-- **Section 1** (`sec1:directed`). "We can find a maximum density subgraph of a directed graph by
applying the algorithm to the associated undirected graph." -/
theorem directed_isMaximum [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) {V₁ : Set V}
    (h : IsMaximum (weightedDensity (arcWeight A)) (induced (undirected A) V₁)) {V₂ : Set V}
    {A₂ : Set (V × V)} (h₂ : IsDirectedSubgraph A V₂ A₂) (hV : V₂.Nonempty) :
    (A₂.ncard : ℝ) / V₂.ncard ≤
      ({p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁}.ncard : ℝ) / V₁.ncard := by
  have h₁ : IsDirectedSubgraph A V₁ {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁} :=
    ⟨fun _ hp => hp.1, fun _ hp => hp.2⟩
  rw [(directed_density hA h₁).2 rfl]
  exact (directed_density hA h₂).1.trans (h.2 _ hV)

end Goldberg1984
