module

public import Goldberg1984.Machine.Compose
public import Goldberg1984.Machine.Loops

/-! # Filling an array, and accumulating a number

The loops that prepare the input of the search: one gives the values of an expression to the entries
of an array, and the other updates a register of real numbers for each index. Their specifications
give the whole memory at the end, so that what they keep needs no other statement. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {s : Memory} {x a n : String} {N c : ℕ} {f F : ℕ → ℝ} {e e₀ : RealExpr} {P : Program}

/-- The memory after `a[j] := f j` for every `j < N`. -/
noncomputable def setRange (s : Memory) (a : String) (N : ℕ) (f : ℕ → ℝ) : Memory :=
  { s with realArray :=
      Function.update s.realArray a fun j => if j < N then f j else s.realArray a j }

section

variable (s : Memory) (a a' : String) (N j : ℕ) (f : ℕ → ℝ)

@[simp] theorem nat_setRange : (setRange s a N f).nat = s.nat := rfl

@[simp] theorem natArray_setRange : (setRange s a N f).natArray = s.natArray := rfl

@[simp] theorem real_setRange : (setRange s a N f).real = s.real := rfl

theorem realArray_setRange_self :
    (setRange s a N f).realArray a j = if j < N then f j else s.realArray a j := by
  simp [setRange]

theorem realArray_setRange_of_ne (h : a' ≠ a) :
    (setRange s a N f).realArray a' = s.realArray a' := by
  simp [setRange, h]

theorem setRange_zero : setRange s a 0 f = s := by
  simp [setRange]

/-- One more assignment extends the range by one. -/
theorem setRange_succ :
    (setRange s a N f).setRealArray a N (f N) = setRange s a (N + 1) f := by
  simp only [setRange, Memory.setRealArray, Function.update_self, Function.update_idem]
  congr 2
  funext k
  rcases lt_trichotomy k N with h | rfl | h
  · simp [h.ne, h, h.trans (Nat.lt_succ_self N)]
  · simp
  · simp [h.ne', not_lt.mpr h.le, show ¬ k < N + 1 by omega]

theorem setNat_setRange (i : String) (v : ℕ) :
    (setRange s a N f).setNat i v = setRange (s.setNat i v) a N f := rfl

theorem setNat_setNat (i : String) (v v' : ℕ) : (s.setNat i v).setNat i v' = s.setNat i v' := by
  simp [Memory.setNat]

theorem setReal_setReal (v v' : ℝ) : (s.setReal x v).setReal x v' = s.setReal x v' := by
  simp [Memory.setReal]

theorem setNat_setReal (i : String) (v : ℕ) (r : ℝ) :
    (s.setReal x r).setNat i v = (s.setNat i v).setReal x r := rfl

end

/-! ### Filling an array -/

/-- `a[i] := e` for each `i < n`. -/
def fill (a n : String) (e : RealExpr) : Program := .forLt "i" n (a⟦"i"⟧ ≔ᵣ e)

/-- The array `a` receives the values `f` of the expression, which does not read `a`. -/
theorem within_fill (hni : n ≠ "i") (hn : s.nat n = N)
    (he : ∀ j < N, ∀ g, e.eval (setRange (s.setNat "i" j) a j g) = f j) :
    Within (fill a n e) s (3 * N + 2) fun s' => s' = setRange (s.setNat "i" N) a N f := by
  refine (Within.forLt (c := 1) (N := N)
    (fun j s' => s' = setRange (s.setNat "i" j) a j f) hni hn ?_ ?_).mono (by omega)
    fun s' h => h.1
  · exact (setRange_zero _ _ _).symm
  · rintro j _ hj hi hn' rfl
    apply Within.of_wp
    rw [wp_setRealArray]
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp
    · simpa using hn'
    · have h : NatExpr.eval (setRange (s.setNat "i" j) a j f) "i" = j := by simp
      rw [he j hj f, h, setRange_succ, setNat_setRange, setNat_setNat]

/-! ### Accumulating a number -/

/-- `x := e₀`, and then the program `P`, which updates `x`, for each `i < n`. -/
def accumulate (x n : String) (e₀ : RealExpr) (P : Program) : Program :=
  x ≔ᵣ e₀ ;; .forLt "i" n P

/-- The register `x` receives the last of the numbers `F 0, F 1, …`, when `P` computes each from the
one before in `c` steps. -/
theorem within_accumulate (hni : n ≠ "i") (hn : s.nat n = N) (h₀ : e₀.eval s = F 0)
    (hP : ∀ j < N, Within P ((s.setNat "i" j).setReal x (F j)) c fun s' =>
      s' = (s.setNat "i" j).setReal x (F (j + 1))) :
    Within (accumulate x n e₀ P) s ((c + 2) * N + 3) fun s' =>
      s' = (s.setNat "i" N).setReal x (F N) := by
  have h₁ : Within (x ≔ᵣ e₀) s 1 fun s' => s' = s.setReal x (F 0) :=
    ⟨_, _, _, .setReal s x e₀, le_rfl, by rw [h₀]; rfl⟩
  refine (h₁.seq (T' := (c + 2) * N + 2) ?_).mono (by omega) fun _ h => h
  rintro _ rfl -
  refine (Within.forLt (s := s.setReal x (F 0)) (c := c) (N := N)
    (fun j s' => s' = (s.setNat "i" j).setReal x (F j)) hni hn
    (setNat_setReal ..) ?_).mono le_rfl fun s' h => h.1
  rintro j _ hj hi hn' rfl
  refine (hP j hj).mono le_rfl ?_
  rintro _ rfl
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simpa using hn'
  · rw [setNat_setReal, setNat_setNat]

/-- The accumulation of the values of an expression. -/
theorem within_accumulate_expr (hni : n ≠ "i") (hn : s.nat n = N) (h₀ : e₀.eval s = F 0)
    (he : ∀ j < N, e.eval ((s.setNat "i" j).setReal x (F j)) = F (j + 1)) :
    Within (accumulate x n e₀ (x ≔ᵣ e)) s (3 * N + 3) fun s' =>
      s' = (s.setNat "i" N).setReal x (F N) := by
  refine within_accumulate hni hn h₀ fun j hj => ⟨_, _, _, .setReal _ x e, le_rfl, ?_⟩
  rw [he j hj]
  exact setReal_setReal ..

/-- The sum of the absolute values of an array. -/
def sumAbs (x a n : String) : Program :=
  accumulate x n .zero (.cond (a⟪"i"⟫ᵣ <ᵣ .zero) (x ≔ᵣ x -ᵣ a⟪"i"⟫ᵣ) (x ≔ᵣ x +ᵣ a⟪"i"⟫ᵣ))

/-- The register `x` receives the sum of the absolute values of the first `N` entries of the array
`a`. -/
theorem within_sumAbs (hni : n ≠ "i") (hn : s.nat n = N) :
    Within (sumAbs x a n) s (4 * N + 3) fun s' =>
      s' = (s.setNat "i" N).setReal x (∑ j ∈ Finset.range N, |s.realArray a j|) := by
  refine within_accumulate (c := 2) (F := fun k => ∑ j ∈ Finset.range k, |s.realArray a j|)
    hni hn (by simp) fun j hj => ?_
  refine Within.cond (T := 1) (fun h => ⟨_, _, _, .setReal _ x _, le_rfl, ?_⟩)
    fun h => ⟨_, _, _, .setReal _ x _, le_rfl, ?_⟩
  all_goals
    refine Eq.trans ?_ (setReal_setReal (x := x) (s.setNat "i" j)
      (∑ j ∈ Finset.range j, |s.realArray a j|) _)
    refine congrArg (Memory.setReal _ x) ?_
    simp only [Test.Holds, RealExpr.eval, NatExpr.eval, Memory.realArray_setReal,
      Memory.nat_setReal, Memory.nat_setNat, Memory.realArray_setNat, ite_true,
      Memory.real_setReal, Finset.sum_range_succ] at h ⊢
  · rw [abs_of_neg h, sub_eq_add_neg]
  · rw [abs_of_nonneg (not_lt.mp h)]

end Goldberg1984.Setup
