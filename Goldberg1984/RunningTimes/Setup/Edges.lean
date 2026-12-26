module

public import Goldberg1984.Programs.Load

/-! # Sums over the edges that the memory holds

The memory numbers the edges of the graph from `0`. The sum, or the product, of the entries of an
array of numbers of the edges is that of the numbers. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s s' : Memory} {x : String} {f : Sym2 (Fin n) → ℝ}

/-- The pair of vertices that the memory has for the edge `k`. -/
def edgeAt [NeZero n] (s : Memory) (k : ℕ) : Sym2 (Fin n) :=
  s(Fin.ofNat n (s.natArray "u" k), Fin.ofNat n (s.natArray "v" k))

theorem edgeAt_eq [NeZero n] {k : ℕ} {i j : Fin n} (hu : s.natArray "u" k = i)
    (hv : s.natArray "v" k = j) : edgeAt s k = s(i, j) := by
  simp [edgeAt, hu, hv]

/-- The numbers below `m` are those of the edges, each once. -/
theorem bijOn_edgeAt [NeZero n] (h : s.HoldsGraph G) :
    Set.BijOn (edgeAt s) (Finset.range (s.nat "m")) G.edgeSet := by
  classical
  have hsub : G.edgeSet.toFinset ⊆ (Finset.range (s.nat "m")).image (edgeAt s) := by
    intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      rw [Finset.mem_image]
      obtain ⟨k, hk, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (h.adj_iff i j).mp he
      · exact ⟨k, Finset.mem_range.mpr hk, edgeAt_eq hu hv⟩
      · exact ⟨k, Finset.mem_range.mpr hk, (edgeAt_eq hu hv).trans Sym2.eq_swap⟩
  have hcard : (Finset.range (s.nat "m")).card = G.edgeSet.toFinset.card := by
    rw [Finset.card_range, h.edges, Set.ncard_eq_toFinset_card']
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans hcard.le)
  have hinj := Finset.card_image_iff.mp ((congrArg Finset.card heq.symm).trans hcard.symm)
  refine ⟨fun k hk => ?_, hinj, fun e he => ?_⟩
  · exact Set.mem_toFinset.mp (heq ▸ Finset.mem_image_of_mem _ hk)
  · obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (hsub (Set.mem_toFinset.mpr he))
    exact ⟨k, hk, hk'⟩

/-- The two ends of the edge `k` are adjacent vertices. -/
theorem exists_ends [NeZero n] (h : s.HoldsGraph G) {k : ℕ} (hk : k < s.nat "m") :
    ∃ i j : Fin n, G.Adj i j ∧ s.natArray "u" k = i ∧ s.natArray "v" k = j := by
  have hb := bijOn_edgeAt h
  have hk' : k ∈ (Finset.range (s.nat "m") : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, edgeAt s k = s(i, j) := ⟨_, _, rfl⟩
  have hadj : G.Adj i j := by
    have := hb.mapsTo hk'
    rwa [hij] at this
  obtain ⟨k', hk'', hu | hu⟩ := (h.adj_iff i j).mp hadj
  · have : k' = k := hb.injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'')) hk'
      ((edgeAt_eq hu.1 hu.2).trans hij.symm)
    exact ⟨i, j, hadj, this ▸ hu.1, this ▸ hu.2⟩
  · have : k' = k := hb.injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'')) hk'
      (((edgeAt_eq hu.1 hu.2).trans Sym2.eq_swap).trans hij.symm)
    exact ⟨j, i, hadj.symm, this ▸ hu.1, this ▸ hu.2⟩

/-- The entry `k` of an array of numbers of the edges is the number of the edge `k`. -/
theorem realArray_eq [NeZero n] (h : s.HoldsGraph G) (hf : s.HoldsEdgeArray G x f) {k : ℕ}
    (hk : k < s.nat "m") : s.realArray x k = f (edgeAt s k) := by
  obtain ⟨i, j, hij, hu, hv⟩ := exists_ends h hk
  rw [hf k hk i j hij hu hv, edgeAt_eq hu hv]

/-- The sum of an array of numbers of the edges. -/
theorem sum_edges [NeZero n] (h : s.HoldsGraph G) (hf : s.HoldsEdgeArray G x f) :
    ∑ k ∈ Finset.range (s.nat "m"), s.realArray x k = ∑ᶠ e ∈ G.edgeSet, f e := by
  rw [← finsum_mem_coe_finset]
  exact finsum_mem_eq_of_bijOn _ (bijOn_edgeAt h) fun k hk =>
    realArray_eq h hf (Finset.mem_range.mp hk)

/-- The product of an array of numbers of the edges. -/
theorem prod_edges [NeZero n] (h : s.HoldsGraph G) (hf : s.HoldsEdgeArray G x f) :
    ∏ k ∈ Finset.range (s.nat "m"), s.realArray x k = ∏ᶠ e ∈ G.edgeSet, f e := by
  rw [← finprod_mem_coe_finset]
  exact finprod_mem_eq_of_bijOn _ (bijOn_edgeAt h) fun k hk =>
    realArray_eq h hf (Finset.mem_range.mp hk)

/-! ### What the graph and the arrays depend on -/

/-- The graph in the memory depends only on the registers `n` and `m` and the arrays `u` and `v`. -/
theorem holdsGraph_congr (h : s.HoldsGraph G) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (hu : s'.natArray "u" = s.natArray "u")
    (hv : s'.natArray "v" = s.natArray "v") : s'.HoldsGraph G :=
  ⟨hn.trans h.nodes, hm.trans h.edges, by rw [hm, hu, hv]; exact h.adj_iff⟩

theorem holdsEdgeArray_congr (h : s.HoldsEdgeArray G x f) (hm : s'.nat "m" = s.nat "m")
    (hu : s'.natArray "u" = s.natArray "u") (hv : s'.natArray "v" = s.natArray "v")
    (hx : s'.realArray x = s.realArray x) : s'.HoldsEdgeArray G x f := by
  unfold Memory.HoldsEdgeArray
  rw [hm, hu, hv, hx]
  exact h

theorem holdsNodeArray_congr {f : Fin n → ℝ} (h : s.HoldsNodeArray x f)
    (hx : s'.realArray x = s.realArray x) : s'.HoldsNodeArray x f := by
  unfold Memory.HoldsNodeArray
  rw [hx]
  exact h

end Goldberg1984.Setup
