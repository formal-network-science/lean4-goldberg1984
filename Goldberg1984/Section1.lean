module

public import Goldberg1984.General
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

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
the weights of `arcWeight` (Section 5). The directed graph has no loops `(i, i)`, because the graphs
of the paper have none. -/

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
between its vertices. The hypothesis `hA` excludes loops, which the undirected graph does not
represent. -/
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
applying the algorithm to the associated undirected graph." The hypothesis `hA` excludes loops,
which the undirected graph does not represent. The weights of the edges, that is, the parallel
edges, are necessary: see `undirected_simple_fails`. -/
theorem directed_isMaximum [Finite V] {A : Set (V × V)} (hA : ∀ i, (i, i) ∉ A) {V₁ : Set V}
    (h : IsMaximum (weightedDensity (arcWeight A)) (induced (undirected A) V₁)) {V₂ : Set V}
    {A₂ : Set (V × V)} (h₂ : IsDirectedSubgraph A V₂ A₂) (hV : V₂.Nonempty) :
    (A₂.ncard : ℝ) / V₂.ncard ≤
      ({p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁}.ncard : ℝ) / V₁.ncard := by
  have h₁ : IsDirectedSubgraph A V₁ {p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁} :=
    ⟨fun _ hp => hp.1, fun _ hp => hp.2⟩
  rw [(directed_density hA h₁).2 rfl]
  exact (directed_density hA h₂).1.trans (h.2 _ hV)

/-- The arcs of the disjoint union of the path `0, 1, 2`, with both arcs for each edge, and of the
directed triangle `3, 4, 5`. -/
def pathAndTriangle : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (3, 4), (4, 5), (5, 3)}

/-- A neighbor of each vertex except `1`, whose value is `1` itself. Every edge joins a vertex to
this neighbor, so that a subgraph has at most as many edges as vertices. -/
private def next : Fin 6 → Fin 6
  | 3 => 4
  | 4 => 5
  | 5 => 3
  | _ => 1

private theorem edgeSet_subset_image_next (H : (undirected (V := Fin 6) pathAndTriangle).Subgraph) :
    H.edgeSet ⊆ (fun i => s(i, next i)) '' H.verts := by
  have key : ∀ i j : Fin 6, i ≠ j → ((i, j) ∈ pathAndTriangle ∨ (j, i) ∈ pathAndTriangle) →
      j = next i ∨ i = next j := by decide
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hij : H.Adj i j := he
    have h := (SimpleGraph.fromRel_adj _ _ _).1 (H.adj_sub hij)
    rcases key i j h.1 (by simpa using h.2) with h' | h'
    · exact ⟨i, H.edge_vert hij, by rw [h']⟩
    · exact ⟨j, H.edge_vert hij.symm, by rw [h', Sym2.eq_swap]⟩

/-- **Section 1** (`sec1:directed.simple`). The associated undirected graph needs its parallel
edges: for the simple graph of the pairs of vertices with an arc, the claim fails. A directed graph
without loops can have a set of vertices `V₁` that induces the only subgraph of maximum density of
the simple graph, and a set `V₂` that has more arcs per vertex. In the disjoint union of a path on
three vertices with both arcs for each edge, and of a directed triangle, the triangle has density
`1` and the path density `2 / 3` in the simple graph, but the path has `4 / 3` arcs per vertex. -/
theorem undirected_simple_fails :
    ∃ (A : Set (Fin 6 × Fin 6)) (V₁ V₂ : Set (Fin 6)), (∀ i, (i, i) ∉ A) ∧
      (∀ H : (undirected A).Subgraph, IsMaximum density H ↔ H = induced (undirected A) V₁) ∧
        V₂.Nonempty ∧ ({p ∈ A | p.1 ∈ V₁ ∧ p.2 ∈ V₁}.ncard : ℝ) / V₁.ncard <
          ({p ∈ A | p.1 ∈ V₂ ∧ p.2 ∈ V₂}.ncard : ℝ) / V₂.ncard := by
  have hle (H : (undirected (V := Fin 6) pathAndTriangle).Subgraph) :
      H.edgeSet.ncard ≤ H.verts.ncard :=
    (Set.ncard_le_ncard (edgeSet_subset_image_next H) (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))
  -- The subgraphs with as many edges as vertices.
  have heq (H : (undirected (V := Fin 6) pathAndTriangle).Subgraph) (hH : H.verts.Nonempty)
      (h : H.verts.ncard ≤ H.edgeSet.ncard) : H = induced _ {3, 4, 5} := by
    have h1 : H.edgeSet = (fun i => s(i, next i)) '' H.verts :=
      Set.eq_of_subset_of_ncard_le (edgeSet_subset_image_next H)
        ((Set.ncard_image_le (Set.toFinite _)).trans h) (Set.toFinite _)
    have h2 (i : Fin 6) (hi : i ∈ H.verts) : H.Adj i (next i) :=
      SimpleGraph.Subgraph.mem_edgeSet.1 (h1 ▸ ⟨i, hi, rfl⟩)
    have h3 (i : Fin 6) (hi : i ∈ H.verts) : next i ∈ H.verts := H.edge_vert (h2 i hi).symm
    have h4 : (1 : Fin 6) ∉ H.verts := fun h => (h2 1 h).ne rfl
    have h5 : H.verts = {3, 4, 5} := by
      have h30 : (0 : Fin 6) ∉ H.verts := fun h => h4 (h3 0 h)
      have h32 : (2 : Fin 6) ∉ H.verts := fun h => h4 (h3 2 h)
      have h34 : (3 : Fin 6) ∈ H.verts → (4 : Fin 6) ∈ H.verts := h3 3
      have h45 : (4 : Fin 6) ∈ H.verts → (5 : Fin 6) ∈ H.verts := h3 4
      have h53 : (5 : Fin 6) ∈ H.verts → (3 : Fin 6) ∈ H.verts := h3 5
      have h6 : (3 : Fin 6) ∈ H.verts := by
        obtain ⟨i, hi⟩ := hH
        fin_cases i
        exacts [(h30 hi).elim, (h4 hi).elim, (h32 hi).elim, hi, h53 (h45 hi), h53 hi]
      ext i
      fin_cases i <;> simp [h30, h4, h32, h6, h34 h6, h45 (h34 h6)]
    refine le_antisymm (h5 ▸ SimpleGraph.Subgraph.le_induce_top_verts) (And.intro h5.ge ?_)
    intro i j hij
    have h6 := edgeSet_subset_image_next _ (SimpleGraph.Subgraph.mem_edgeSet.2 hij)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h1, h5]
    exact h6
  have hT : ({3, 4, 5} : Set (Fin 6)).ncard = 3 := by
    rw [show ({3, 4, 5} : Set (Fin 6)) = ↑({3, 4, 5} : Finset (Fin 6)) by simp,
      Set.ncard_coe_finset]
    rfl
  have hP : ({0, 1, 2} : Set (Fin 6)).ncard = 3 := by
    rw [show ({0, 1, 2} : Set (Fin 6)) = ↑({0, 1, 2} : Finset (Fin 6)) by simp,
      Set.ncard_coe_finset]
    rfl
  -- The triangle has the density `1` in the simple graph.
  have h1 : density (induced (undirected (V := Fin 6) pathAndTriangle) {3, 4, 5}) = 1 := by
    have h2 : (({s(3, 4), s(4, 5), s(5, 3)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) ⊆
        (induced (undirected (V := Fin 6) pathAndTriangle) {3, 4, 5}).edgeSet := by
      have h3 {i j : Fin 6} (hi : i ∈ ({3, 4, 5} : Set (Fin 6)))
          (hj : j ∈ ({3, 4, 5} : Set (Fin 6))) (hij : i ≠ j) (h : (i, j) ∈ pathAndTriangle) :
          s(i, j) ∈ (induced (undirected (V := Fin 6) pathAndTriangle) {3, 4, 5}).edgeSet :=
        have h4 : (undirected (V := Fin 6) pathAndTriangle).Adj i j :=
          (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, .inl h⟩
        ⟨hi, hj, h4⟩
      intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl
      · exact h3 (by simp) (by simp) (by decide) (by decide)
      · exact h3 (by simp) (by simp) (by decide) (by decide)
      · exact h3 (by simp) (by simp) (by decide) (by decide)
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_coe_finset, show ({s(3, 4), s(4, 5), s(5, 3)} : Finset (Sym2 (Fin 6))).card = 3
      from by decide] at h3
    have h4 := hle (induced (undirected (V := Fin 6) pathAndTriangle) {3, 4, 5})
    have h5 : (induced (undirected (V := Fin 6) pathAndTriangle) {3, 4, 5}).verts = {3, 4, 5} := rfl
    rw [h5, hT] at h4
    rw [density, h5, hT, le_antisymm h4 h3]
    norm_num
  have hpos (H : (undirected (V := Fin 6) pathAndTriangle).Subgraph) (hH : H.verts.Nonempty) :
      (0 : ℝ) < H.verts.ncard := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 hH)
  have harcs (T : Finset (Fin 6)) :
      {p ∈ (pathAndTriangle : Set (Fin 6 × Fin 6)) | p.1 ∈ (T : Set (Fin 6)) ∧
        p.2 ∈ (T : Set (Fin 6))}.ncard =
          (pathAndTriangle.filter fun p => p.1 ∈ T ∧ p.2 ∈ T).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  refine ⟨pathAndTriangle, {3, 4, 5}, {0, 1, 2}, ?_, fun H => ⟨fun h => ?_, ?_⟩, ⟨0, by simp⟩, ?_⟩
  · have : ∀ i, (i, i) ∉ pathAndTriangle := by decide
    exact this
  · have h2 := h.2 (induced _ {3, 4, 5}) ⟨3, by simp [induced]⟩
    rw [h1, density, one_le_div (hpos H h.1), Nat.cast_le] at h2
    exact heq H h.1 h2
  · rintro rfl
    refine ⟨⟨3, by simp [induced]⟩, fun H hH => ?_⟩
    rw [h1, density, div_le_one (hpos H hH), Nat.cast_le]
    exact hle H
  · have h2 := harcs {3, 4, 5}
    have h3 := harcs {0, 1, 2}
    rw [show (pathAndTriangle.filter fun p => p.1 ∈ ({3, 4, 5} : Finset (Fin 6)) ∧
      p.2 ∈ ({3, 4, 5} : Finset (Fin 6))).card = 3 from by decide] at h2
    rw [show (pathAndTriangle.filter fun p => p.1 ∈ ({0, 1, 2} : Finset (Fin 6)) ∧
      p.2 ∈ ({0, 1, 2} : Finset (Fin 6))).card = 4 from by decide] at h3
    simp only [Finset.coe_insert, Finset.coe_singleton] at h2 h3
    rw [h2, h3, hT, hP]
    norm_num

end Goldberg1984
