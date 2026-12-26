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

/-- **Section 1** (`sec1:average-degree`). "The density of a graph is half the average degree." -/
theorem density_eq_half_averageDegree [Finite V] (H : G.Subgraph) :
    density H = averageDegree H / 2 := by
  sorry

/-- **Section 1** (`sec1:equivalent`). "The problem is equivalent to that of finding a maximum
average degree subgraph of a graph." -/
theorem isMaximum_density_iff_averageDegree [Finite V] (H : G.Subgraph) :
    IsMaximum density H ↔ IsMaximum averageDegree H := by
  sorry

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

/-- **Section 1** (`sec1:directed.density`). A directed subgraph is at most as dense as the subgraph
induced by its vertices in the associated undirected graph, and as dense if it has all the arcs
between its vertices. -/
theorem directed_density [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) {V₁ : Set V}
    {A₁ : Set (V × V)} (h : IsDirectedSubgraph A V₁ A₁) :
    (A₁.ncard : ℝ) / V₁.ncard ≤ weightedDensity (arcWeight A) (induced (undirected A) V₁) ∧
      (A₁ = {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁} →
        (A₁.ncard : ℝ) / V₁.ncard = weightedDensity (arcWeight A) (induced (undirected A) V₁)) := by
  sorry

/-- **Section 1** (`sec1:directed`). "We can find a maximum density subgraph of a directed graph by
applying the algorithm to the associated undirected graph." -/
theorem directed_isMaximum [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) {V₁ : Set V}
    (h : IsMaximum (weightedDensity (arcWeight A)) (induced (undirected A) V₁)) {V₂ : Set V}
    {A₂ : Set (V × V)} (h₂ : IsDirectedSubgraph A V₂ A₂) (hV : V₂.Nonempty) :
    (A₂.ncard : ℝ) / V₂.ncard ≤
      ({p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁}.ncard : ℝ) / V₁.ncard := by
  sorry

end Goldberg1984
