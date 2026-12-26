module

public import Mathlib.Algebra.BigOperators.Fin
public import Goldberg1984.Programs.Load.Code

/-! # The numbers of the edges of the input

The arrays `u` and `v` of a memory that holds a graph number the edges without repetition, because
there are as many numbers as edges. The sums of the weights that the program accumulates are
therefore the weighted degrees. -/

@[expose] public section

namespace Goldberg1984

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Memory}

namespace Memory.HoldsGraph

/-- The numbers of the edges `ij`, with `i` and `j` the ends in the arrays `u` and `v`. -/
theorem exists_eq_and_eq_of_adj (h : s.HoldsGraph G) {i j : Fin n} (hij : G.Adj i j) :
    ∃ e < s.nat "m", ∃ i' j' : Fin n, s(i', j') = s(i, j) ∧ s.natArray "u" e = i' ∧
      s.natArray "v" e = j' := by
  obtain ⟨e, he, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := (h.adj_iff i j).1 hij
  · exact ⟨e, he, i, j, rfl, hi, hj⟩
  · exact ⟨e, he, j, i, Sym2.eq_swap, hj, hi⟩

/-- Every number less than `m` is that of an edge, and different numbers are those of different
edges. -/
theorem exists_equiv (h : s.HoldsGraph G) :
    ∃ f : Fin (s.nat "m") ≃ G.edgeSet, ∀ e, ∃ i j : Fin n, (f e : Sym2 (Fin n)) = s(i, j) ∧
      s.natArray "u" e = i ∧ s.natArray "v" e = j := by
  classical
  have key : ∀ x : G.edgeSet, ∃ e : Fin (s.nat "m"), ∃ i j : Fin n, (x : Sym2 (Fin n)) = s(i, j) ∧
      s.natArray "u" e = i ∧ s.natArray "v" e = j := by
    rintro ⟨x, hx⟩
    induction x with
    | _ i j =>
      obtain ⟨e, he, i', j', hx', hi, hj⟩ := h.exists_eq_and_eq_of_adj hx
      exact ⟨⟨e, he⟩, i', j', hx'.symm, hi, hj⟩
  choose f hf using key
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨i, j, hx, hi, hj⟩ := hf x
    obtain ⟨i', j', hy, hi', hj'⟩ := hf y
    rw [hxy] at hi hj
    apply Subtype.ext
    rw [hx, hy, Fin.ext (hi.symm.trans hi'), Fin.ext (hj.symm.trans hj')]
  have hcard : Nat.card G.edgeSet = Nat.card (Fin (s.nat "m")) := by
    rw [Nat.card_fin, h.edges, Nat.card_coe_set_eq]
  have hbij := (Nat.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun e => ?_⟩
  have he : f ((Equiv.ofBijective f hbij).symm e) = e :=
    Equiv.ofBijective_apply_symm_apply f hbij e
  have := hf ((Equiv.ofBijective f hbij).symm e)
  rwa [he] at this

/-- Every number less than `m` is that of an edge. -/
theorem exists_adj (h : s.HoldsGraph G) {e : ℕ} (he : e < s.nat "m") :
    ∃ i j : Fin n, G.Adj i j ∧ s.natArray "u" e = i ∧ s.natArray "v" e = j := by
  obtain ⟨f, hf⟩ := h.exists_equiv
  obtain ⟨i, j, hx, hi, hj⟩ := hf ⟨e, he⟩
  exact ⟨i, j, by simpa [hx] using (f ⟨e, he⟩).2, hi, hj⟩

end Memory.HoldsGraph

/-- The sums that the program accumulates are the weighted degrees. -/
theorem Load.degreeSum_eq_weightedDegree {w : Sym2 (Fin n) → ℝ} (h : s.HoldsGraph G)
    (hw : s.HoldsEdgeArray G "w" w) (i : Fin n) :
    Load.degreeSum s (s.nat "m") i = weightedDegree G w i := by
  classical
  obtain ⟨f, hf⟩ := h.exists_equiv
  have h1 : Load.degreeSum s (s.nat "m") i =
      ∑ e : Fin (s.nat "m"), if i ∈ (f e : Sym2 (Fin n)) then w (f e) else 0 := by
    rw [Load.degreeSum, Finset.sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨a, b, hx, ha, hb⟩ := hf e
    have hab : G.Adj a b := by simpa [hx] using (f e).2
    rw [hw e e.2 a b hab ha hb, hx, ha, hb]
    simp only [Fin.val_inj, Sym2.mem_iff]
    by_cases hia : a = i
    · have : b ≠ i := fun h' => hab.ne (hia.trans h'.symm)
      simp [hia, this]
    · by_cases hib : b = i
      · simp [hia, hib]
      · simp [hia, hib, Ne.symm hia, Ne.symm hib]
  rw [h1, f.sum_comp fun x : G.edgeSet => if i ∈ (x : Sym2 (Fin n)) then w x else 0,
    weightedDegree]
  have hinj : Set.InjOn (fun j => s(i, j)) (G.neighborSet i) :=
    fun _ _ _ _ h => Sym2.congr_right.1 h
  rw [← finsum_mem_image (f := w) hinj, ← finsum_eq_sum_of_fintype,
    finsum_set_coe_eq_finsum_mem (f := fun x : Sym2 (Fin n) => if i ∈ x then w x else 0)]
  have hmem : ∀ x, x ∈ (fun j => s(i, j)) '' G.neighborSet i ↔ x ∈ G.edgeSet ∧ i ∈ x := by
    intro x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, Sym2.mem_mk_left i j⟩
    · rintro ⟨hx, j, rfl⟩
      exact ⟨j, hx, rfl⟩
  refine finsum_congr fun x => ?_
  by_cases hi : i ∈ x
  · simp only [hmem, hi, and_true, ite_true]
  · simp only [hmem, hi, and_false, ite_false, finsum_false, finsum_zero]

end Goldberg1984
