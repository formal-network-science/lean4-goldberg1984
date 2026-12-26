module

public import Goldberg1984.Machine.Notation
public import Goldberg1984.Programs.Load.Loops

/-! # The nodes marked by the program for the minimum cut

Two loops over the vertices `0, …, n - 1` of the graph, after a minimum cut whose set `S` the array
`q.S` marks: whether `S` has a vertex of the graph, and the copy of the marks of the vertices. -/

@[expose] public section

namespace Goldberg1984

/-- `f := 1` if a vertex of the graph is marked in `q.S`, and `f := 0` otherwise. -/
def findMark (f : String) : Program :=
  f ≔ 𝟎 ;; .forLt "r.i" "n" (.cond ("q.S"⟪"r.i"⟫ =ₙ 𝟏) (f ≔ 𝟏) .skip)

/-- `S := V₁`, for the set `V₁` of the vertices that `q.S` marks. -/
def copyMarks : Program := .forLt "r.i" "n" ("S"⟦"r.i"⟧ ≔ "q.S"⟪"r.i"⟫)

theorem findMark_within {f : String} (hfi : f ≠ "r.i") (hfn : f ≠ "n") (s : Memory) :
    Within (findMark f) s (4 * s.nat "n" + 3) fun s' =>
      (s'.nat f = 0 ∧ ∀ i < s.nat "n", s.natArray "q.S" i ≠ 1) ∨
        (s'.nat f = 1 ∧ ∃ i < s.nat "n", s.natArray "q.S" i = 1) := by
  have h1 : Within (f ≔ 𝟎) s 1 fun s' => s' = s.setNat f 0 := Within.setNat rfl
  refine (h1.seq (T' := (2 + 2) * s.nat "n" + 2) fun s₁ hs₁ _ => ?_).mono (by omega) fun _ h => h
  subst hs₁
  refine (Within.forLt_frame (c := 2) (fun j s' =>
    (s'.nat f = 0 ∧ ∀ i < j, s.natArray "q.S" i ≠ 1) ∨
      (s'.nat f = 1 ∧ ∃ i < j, s.natArray "q.S" i = 1)) (by simp) (by simp [hfn.symm])
    (by simp [Program.natWrites, hfi.symm]) (by simp [Program.natWrites, hfn.symm]) (by simp)
    ?_).mono le_rfl fun s' h => h.1
  intro j s' hj hi hf hI
  have hS : s'.natArray "q.S" = s.natArray "q.S" := by
    rw [hf.natArray _ (by simp [Program.forLt, Program.natArrayWrites])]
    simp
  refine Within.cond (T := 1) (fun hb => Within.setNat ?_) fun hb => ?_
  · simp only [Test.Holds, NatExpr.eval, hi, hS] at hb
    simp only [Memory.nat_setNat, ite_true, ite_eq_right hfi, NatExpr.eval]
    exact .inr ⟨trivial, j, Nat.lt_succ_self j, by omega⟩
  · simp only [Test.Holds, NatExpr.eval, hi, hS] at hb
    refine Within.of_wp (wp_skip.2 ⟨le_rfl, ?_⟩)
    simp only [Memory.nat_setNat, ite_eq_right hfi]
    rcases hI with ⟨h0, h⟩ | ⟨h0, i, hij, h⟩
    · exact .inl ⟨h0, Nat.forall_lt_succ_right.2 ⟨h, by omega⟩⟩
    · exact .inr ⟨h0, i, hij.trans (Nat.lt_succ_self j), h⟩

theorem copyMarks_within (s : Memory) : Within copyMarks s (3 * s.nat "n" + 2) fun s' =>
    ∀ i < s.nat "n", s'.natArray "S" i = s.natArray "q.S" i := by
  refine (Within.forLt_frame (c := 1) (fun j s' => ∀ i < j, s'.natArray "S" i =
    s.natArray "q.S" i) (by simp) rfl
    (by simp [Program.natWrites]) (by simp [Program.natWrites]) (by simp) ?_).mono le_rfl
    fun s' h => h.1
  intro j s' hj hi hf hI
  have hS : s'.natArray "q.S" = s.natArray "q.S" :=
    hf.natArray _ (by simp [Program.forLt, Program.natArrayWrites])
  apply Within.of_wp
  rw [wp_setNatArray]
  refine ⟨le_rfl, fun i hij => ?_⟩
  simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, NatExpr.eval, hi, hS,
    Function.update_apply]
  split_ifs with h
  · rw [h]
  · exact hI i (by omega)

end Goldberg1984
