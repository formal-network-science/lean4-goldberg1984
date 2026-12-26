module

public import Goldberg1984.External.Karzanov1974.Code
public import Goldberg1984.External.Karzanov1974.Preflow

/-! # The states in the memory of the machine

`Holds` says that the memory holds the input and a state of the algorithm. The lists of arcs are
those of the input, from the place `b.cur[x]` on, and the additions are in linked lists, of which a
state knows the first entries. The elementary steps of a state correspond to assignments. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970 Function

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {s s' : Memory}

/-! ### The input -/

/-- The memory holds the residual network and the levels. -/
structure Input (R : Residual) (lv : ℕ → ℕ) (s : Memory) : Prop where
  residual : HoldsResidual s R
  levels : HoldsLevels s R lv

/-- The input does not depend on the names with the prefix `b.`. -/
theorem Input.congr (h : Input R lv s) (h' : AgreeOff (named "b.") s s') : Input R lv s' := by
  have h1 := h'.nat _ (notMem_named "n")
  have h2 := h'.nat _ (notMem_named "m")
  have h3 := h'.nat _ (notMem_named "s")
  have h4 := h'.nat _ (notMem_named "t")
  have h5 := h'.nat _ (notMem_named "c")
  have h6 := h'.natArray _ (notMem_named "u")
  have h7 := h'.natArray _ (notMem_named "v")
  have h8 := h'.natArray _ (notMem_named "rev")
  have h9 := h'.realArray _ (notMem_named "r")
  have h10 := h'.natArray _ (notMem_named "next")
  have h11 := h'.natArray _ (notMem_named "first")
  have h12 := h'.natArray _ (notMem_named "lv")
  have h13 := h'.natArray _ (notMem_named "q")
  simp only [String.reduceAppend] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩ := h
  rw [← h1] at a1
  rw [← h2] at a2
  rw [← h3] at a3
  rw [← h4] at a4
  rw [← h5] at b2 b3 b4 b5 b6
  rw [← h6] at a5
  rw [← h7] at a6
  rw [← h8] at a7
  rw [← h9] at a8
  rw [← h10, ← h11] at a9
  rw [← h12] at b1
  rw [← h13] at b3 b4 b5 b6
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩

/-! ### Assignments outside the names of the input -/

theorem agreeOff_setNat {S : Set String} {x : String} (hx : x ∈ S) (v : ℕ) :
    AgreeOff S s (s.setNat x v) :=
  ⟨fun y hy => by rw [Memory.nat_setNat, ite_eq_right (fun h : y = x => hy (h ▸ hx))],
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOff_setNatArray {S : Set String} {x : String} (hx : x ∈ S) (i v : ℕ) :
    AgreeOff S s (s.setNatArray x i v) :=
  ⟨fun _ _ => rfl, fun y hy => by
    rw [Memory.natArray_setNatArray, ite_eq_right (fun h : y = x => hy (h ▸ hx))], fun _ _ => rfl,
    fun _ _ => rfl⟩

theorem agreeOff_setReal {S : Set String} {x : String} (hx : x ∈ S) (v : ℝ) :
    AgreeOff S s (s.setReal x v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun y hy => by rw [Memory.real_setReal, ite_eq_right (fun h : y = x => hy (h ▸ hx))],
    fun _ _ => rfl⟩

theorem agreeOff_setRealArray {S : Set String} {x : String} (hx : x ∈ S) (i : ℕ) (v : ℝ) :
    AgreeOff S s (s.setRealArray x i v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun y hy => by
    rw [Memory.realArray_setRealArray, ite_eq_right (fun h : y = x => hy (h ▸ hx))]⟩

/-! ### Lists of additions -/

/-- The list of the additions that starts at the place `p` begins with `l`. The addition `j` is that
of the amount `amt j` to the arc `arc j`, the place of the one before it is `next j`, and the
numbers of the additions are below `m`. -/
def Begins (arc next : ℕ → ℕ) (amt : ℕ → ℝ) (m : ℕ) : ℕ → List (ℕ × ℝ) → Prop
  | _, [] => True
  | p, r :: l => ∃ j < m, p = j + 1 ∧ arc j = r.1 ∧ amt j = r.2 ∧
      Begins arc next amt m (next j) l

/-- An addition that gets the next number does not change the lists. -/
theorem Begins.grow {arc next : ℕ → ℕ} {amt : ℕ → ℝ} {m p : ℕ} {l : List (ℕ × ℝ)}
    (h : Begins arc next amt m p l) (a q : ℕ) (δ : ℝ) :
    Begins (update arc m a) (update next m q) (update amt m δ) (m + 1) p l := by
  induction l generalizing p with
  | nil => trivial
  | cons r l ih =>
    obtain ⟨j, hj, hp, h1, h2, h3⟩ := h
    refine ⟨j, hj.trans (Nat.lt_succ_self m), hp, ?_, ?_, ?_⟩
    · rwa [update_of_ne hj.ne]
    · rwa [update_of_ne hj.ne]
    · rw [update_of_ne hj.ne]
      exact ih h3

/-- An addition is put at the head of a list. -/
theorem Begins.cons {arc next : ℕ → ℕ} {amt : ℕ → ℝ} {m p : ℕ} {l : List (ℕ × ℝ)}
    (h : Begins arc next amt m p l) (a : ℕ) (δ : ℝ) :
    Begins (update arc m a) (update next m p) (update amt m δ) (m + 1) (m + 1) ((a, δ) :: l) :=
  ⟨m, Nat.lt_succ_self m, rfl, by rw [update_self], by rw [update_self], by
    rw [update_self]; exact h.grow a p δ⟩

/-! ### States -/

/-- The memory holds the input and the state `σ`. -/
structure Holds (R : Residual) (lv : ℕ → ℕ) (s : Memory) (σ : State) : Prop where
  input : Input R lv s
  f : s.realArray "b.f" = σ.f
  e : s.realArray "b.e" = σ.e
  closed : ∀ x < R.k, s.natArray "b.cl" x = 0 ↔ x ∉ σ.closed
  rest : ∀ x < R.k, IsLinkedList (s.natArray "d.next") (s.natArray "b.cur" x) (σ.rest x)
  fresh : ∀ x < R.k, Begins (s.natArray "b.ra") (s.natArray "b.rn") (s.realArray "b.rd")
    (s.nat "b.m") (s.natArray "b.top" x) (σ.fresh x)

/-- A register other than the number of additions can be assigned. -/
theorem Holds.setNat (h : Holds R lv s σ) {x : String} (hx : x ∈ named "b.") (hm : "b.m" ≠ x)
    (v : ℕ) : Holds R lv (s.setNat x v) σ where
  input := h.input.congr (agreeOff_setNat hx v)
  f := h.f
  e := h.e
  closed := h.closed
  rest := h.rest
  fresh := by
    simp only [Memory.nat_setNat, ite_eq_right hm]
    exact h.fresh

theorem Holds.setReal (h : Holds R lv s σ) {x : String} (hx : x ∈ named "b.") (v : ℝ) :
    Holds R lv (s.setReal x v) σ where
  input := h.input.congr (agreeOff_setReal hx v)
  f := h.f
  e := h.e
  closed := h.closed
  rest := h.rest
  fresh := h.fresh

/-- The first remaining arc is passed over. -/
theorem Holds.pass (h : Holds R lv s σ) {x a : ℕ} {l : List ℕ} (hx : x < R.k)
    (hr : σ.rest x = a :: l) :
    Holds R lv (s.setNatArray "b.cur" x (s.natArray "d.next" a)) (σ.pass x l) where
  input := h.input.congr (agreeOff_setNatArray (mem_named "cur" rfl) _ _)
  f := h.f
  e := h.e
  closed := by simpa [State.pass] using h.closed
  rest y hy := by
    have h0 := h.rest y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hr] at h0
      simpa [State.pass] using h0.2
    · simpa [State.pass, hyx] using h0
  fresh := by simpa [State.pass] using h.fresh

/-- The entering arcs of a node are closed. -/
theorem Holds.close (h : Holds R lv s σ) (x : ℕ) :
    Holds R lv (s.setNatArray "b.cl" x 1) (σ.close x) where
  input := h.input.congr (agreeOff_setNatArray (mem_named "cl" rfl) _ _)
  f := h.f
  e := h.e
  closed y hy := by
    by_cases hyx : y = x
    · subst hyx
      simp [State.close]
    · simpa [State.close, hyx] using h.closed y hy
  rest := by simpa [State.close] using h.rest
  fresh := by simpa [State.close] using h.fresh

/-- Additions can be forgotten without an assignment. -/
theorem Holds.forget (h : Holds R lv s σ) (x : ℕ) : Holds R lv s (σ.forget x) where
  input := h.input
  f := h.f
  e := h.e
  closed := h.closed
  rest := h.rest
  fresh y hy := by
    by_cases hyx : y = x
    · subst hyx
      simp [State.forget, Begins]
    · simpa [State.forget, hyx] using h.fresh y hy

/-- The place of the first remaining arc is `0` when no arc remains. -/
theorem Holds.cur_eq_zero_iff (h : Holds R lv s σ) {x : ℕ} (hx : x < R.k) :
    s.natArray "b.cur" x = 0 ↔ σ.rest x = [] := by
  have h0 := h.rest x hx
  match hr : σ.rest x with
  | [] =>
    rw [hr, IsLinkedList] at h0
    simpa using h0
  | a :: l =>
    rw [hr, IsLinkedList] at h0
    simp [h0.1]

/-! ### The lengths of the lists -/

/-- The sum of the lengths of the lists of the nodes. -/
def size {α : Type*} (k : ℕ) (F : ℕ → List α) : ℕ := ∑ x ∈ Finset.range k, (F x).length

theorem size_update {α : Type*} {k : ℕ} (F : ℕ → List α) {x : ℕ} (hx : x < k) (l : List α) :
    size k (update F x l) + (F x).length = size k F + l.length := by
  have hx' := Finset.mem_range.2 hx
  rw [size, size, ← Finset.add_sum_erase _ _ hx', ← Finset.add_sum_erase _ _ hx', update_self,
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  omega

/-- The steps that are saved for the arcs that have not been passed over and for the additions that
have not been undone. -/
def State.saved (R : Residual) (σ : State) : ℕ := 40 * size R.k σ.rest + 15 * size R.k σ.fresh

theorem State.saved_send (hR : R.Valid) {a : ℕ} (ha : a < R.A) (ε : ℝ) (l : List ℕ) :
    (σ.send R a ε l).saved R + 40 * (σ.rest (R.tail a)).length =
      σ.saved R + 40 * l.length + 15 := by
  have h1 := size_update σ.rest (hR.tail_lt a ha) l
  have h2 := size_update σ.fresh (hR.head_lt a ha) ((a, ε) :: σ.fresh (R.head a))
  rw [List.length_cons] at h2
  simp only [State.saved, State.send]
  omega

theorem State.saved_pass {x : ℕ} (hx : x < R.k) (l : List ℕ) :
    (σ.pass x l).saved R + 40 * (σ.rest x).length = σ.saved R + 40 * l.length := by
  have h1 := size_update σ.rest hx l
  simp only [State.saved, State.pass]
  omega

theorem State.saved_undo (hR : R.Valid) {a : ℕ} (ha : a < R.A) (ε : ℝ) (l : List (ℕ × ℝ)) :
    (σ.undo R a ε l).saved R + 15 * (σ.fresh (R.head a)).length =
      σ.saved R + 15 * l.length := by
  have h2 := size_update σ.fresh (hR.head_lt a ha) l
  simp only [State.saved, State.undo]
  omega

theorem State.saved_forget {x : ℕ} (hx : x < R.k) : (σ.forget x).saved R ≤ σ.saved R := by
  have h2 := size_update σ.fresh hx []
  rw [List.length_nil] at h2
  simp only [State.saved, State.forget]
  omega

end External.Karzanov1974
