module

public import Goldberg1984.Machine.Basic

/-! # What a program reads of an array

In `t` steps a program reads at most `C t` entries of an array of real numbers, where `C` is the
number of accesses to arrays in its text. It runs in the same way on every memory that differs only
in the other entries of the array (`Runs.exists_reads`).

A run without comparisons of real numbers does not depend on the real numbers in the memory
(`Runs.exists_natEq`). -/

@[expose] public section

namespace Goldberg1984

/-- The number of accesses to arrays of real numbers in the text of the expression. -/
def RealExpr.accesses : RealExpr → ℕ
  | get _ _ => 1
  | add e e' | sub e e' | mul e e' | div e e' => e.accesses + e'.accesses
  | zero | one | reg _ => 0

/-- The number of accesses to arrays of real numbers in the text of the test. -/
def Test.accesses : Test → ℕ
  | realLt e e' => e.accesses + e'.accesses
  | natLt _ _ | natEq _ _ => 0

/-- The number of accesses to arrays of real numbers in the text of the program. -/
def Program.accesses : Program → ℕ
  | setReal _ e | setRealArray _ _ e => e.accesses
  | seq P Q => P.accesses + Q.accesses
  | cond b P Q => b.accesses + P.accesses + Q.accesses
  | loop b P => b.accesses + P.accesses
  | skip | setNat _ _ | setNatArray _ _ _ => 0

/-- The memories `s` and `s₂` are the same but for the entries of the array `a` of real numbers at
the indices in `U`. -/
structure Memory.EqOff (a : String) (U : Set ℕ) (s s₂ : Memory) : Prop where
  nat : s₂.nat = s.nat
  natArray : s₂.natArray = s.natArray
  real : s₂.real = s.real
  realArray : ∀ b, b ≠ a → s₂.realArray b = s.realArray b
  entries : ∀ i ∉ U, s₂.realArray a i = s.realArray a i

variable {a : String} {U : Set ℕ} {s s₂ : Memory}

theorem Memory.EqOff.natExpr_eval (h : s.EqOff a U s₂) (e : NatExpr) : e.eval s₂ = e.eval s := by
  induction e with
  | zero => rfl
  | reg x => simp only [NatExpr.eval, h.nat]
  | get b i ih => simp only [NatExpr.eval, h.natArray, ih]
  | succ e ih => simp only [NatExpr.eval, ih]
  | pred e ih => simp only [NatExpr.eval, ih]

/-- The value of an expression depends on at most as many entries of the array `a` as the
expression has accesses. -/
theorem RealExpr.exists_reads (a : String) (s : Memory) (e : RealExpr) :
    ∃ R : Finset ℕ, R.card ≤ e.accesses ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
      ∀ s₂, s.EqOff a U s₂ → e.eval s₂ = e.eval s := by
  have pair {e e' : RealExpr} {op : ℝ → ℝ → ℝ}
      (ih : ∃ R : Finset ℕ, R.card ≤ e.accesses ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
        ∀ s₂, s.EqOff a U s₂ → e.eval s₂ = e.eval s)
      (ih' : ∃ R : Finset ℕ, R.card ≤ e'.accesses ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
        ∀ s₂, s.EqOff a U s₂ → e'.eval s₂ = e'.eval s) :
      ∃ R : Finset ℕ, R.card ≤ e.accesses + e'.accesses ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
        ∀ s₂, s.EqOff a U s₂ → op (e.eval s₂) (e'.eval s₂) = op (e.eval s) (e'.eval s) := by
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨R', hR', h'⟩ := ih'
    refine ⟨R ∪ R', (Finset.card_union_le R R').trans (Nat.add_le_add hR hR'),
      fun U hU s₂ hs => ?_⟩
    rw [h U (fun i hi => hU i (Finset.mem_union_left R' hi)) s₂ hs,
      h' U (fun i hi => hU i (Finset.mem_union_right R hi)) s₂ hs]
  induction e with
  | zero => exact ⟨∅, le_rfl, fun _ _ _ _ => rfl⟩
  | one => exact ⟨∅, le_rfl, fun _ _ _ _ => rfl⟩
  | reg x => exact ⟨∅, le_rfl, fun _ _ s₂ hs => by simp only [RealExpr.eval, hs.real]⟩
  | get b i =>
    refine ⟨{i.eval s}, le_of_eq (Finset.card_singleton _), fun U hU s₂ hs => ?_⟩
    simp only [RealExpr.eval, hs.natExpr_eval]
    by_cases hb : b = a
    · rw [hb]
      exact hs.entries _ (hU _ (Finset.mem_singleton_self _))
    · rw [hs.realArray b hb]
  | add e e' ih ih' => exact pair (op := (· + ·)) ih ih'
  | sub e e' ih ih' => exact pair (op := (· - ·)) ih ih'
  | mul e e' ih ih' => exact pair (op := (· * ·)) ih ih'
  | div e e' ih ih' => exact pair (op := (· / ·)) ih ih'

/-- The result of a test depends on at most as many entries of the array `a` as the test has
accesses. -/
theorem Test.exists_reads (a : String) (s : Memory) (b : Test) :
    ∃ R : Finset ℕ, R.card ≤ b.accesses ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
      ∀ s₂, s.EqOff a U s₂ → (b.Holds s₂ ↔ b.Holds s) := by
  cases b with
  | natLt e e' =>
    exact ⟨∅, le_rfl, fun _ _ s₂ hs => by simp only [Test.Holds, hs.natExpr_eval]⟩
  | natEq e e' =>
    exact ⟨∅, le_rfl, fun _ _ s₂ hs => by simp only [Test.Holds, hs.natExpr_eval]⟩
  | realLt e e' =>
    obtain ⟨R, hR, h⟩ := e.exists_reads a s
    obtain ⟨R', hR', h'⟩ := e'.exists_reads a s
    refine ⟨R ∪ R', (Finset.card_union_le R R').trans (Nat.add_le_add hR hR'),
      fun U hU s₂ hs => ?_⟩
    simp only [Test.Holds, h U (fun i hi => hU i (Finset.mem_union_left R' hi)) s₂ hs,
      h' U (fun i hi => hU i (Finset.mem_union_right R hi)) s₂ hs]

/-! ### Assignments on two memories -/

namespace Memory.EqOff

theorem setNat (h : s.EqOff a U s₂) (x : String) (v : ℕ) :
    (s.setNat x v).EqOff a U (s₂.setNat x v) where
  nat := by simp only [Memory.setNat, h.nat]
  natArray := h.natArray
  real := h.real
  realArray := h.realArray
  entries := h.entries

theorem setNatArray (h : s.EqOff a U s₂) (b : String) (i v : ℕ) :
    (s.setNatArray b i v).EqOff a U (s₂.setNatArray b i v) where
  nat := h.nat
  natArray := by simp only [Memory.setNatArray, h.natArray]
  real := h.real
  realArray := h.realArray
  entries := h.entries

theorem setReal (h : s.EqOff a U s₂) (x : String) (v : ℝ) :
    (s.setReal x v).EqOff a U (s₂.setReal x v) where
  nat := h.nat
  natArray := h.natArray
  real := by simp only [Memory.setReal, h.real]
  realArray := h.realArray
  entries := h.entries

theorem setRealArray (h : s.EqOff a U s₂) (b : String) (i : ℕ) (v : ℝ) :
    (s.setRealArray b i v).EqOff a U (s₂.setRealArray b i v) where
  nat := h.nat
  natArray := h.natArray
  real := h.real
  realArray b' hb' := by
    simp only [realArray_setRealArray]
    split_ifs with hb
    · rw [h.realArray b (hb ▸ hb')]
    · exact h.realArray b' hb'
  entries j hj := by
    simp only [realArray_setRealArray]
    split_ifs with hb
    · subst hb
      simp only [Function.update_apply, h.entries j hj]
    · exact h.entries j hj

end Memory.EqOff

/-- A program that runs for `t` steps on `s` reads a set `R` of at most `C t` entries of the array
`a`, where `C` is the number of accesses in its text: on every memory that differs from `s` only in
other entries of `a`, it runs with the same number of steps and of comparisons, and the two final
memories differ only in these entries. -/
theorem Runs.exists_reads {P : Program} {s s' : Memory} {t q : ℕ} (a : String)
    (h : Runs P s t q s') :
    ∃ R : Finset ℕ, R.card ≤ P.accesses * t ∧ ∀ U : Set ℕ, (∀ i ∈ R, i ∉ U) →
      ∀ s₂, s.EqOff a U s₂ → ∃ s₂', Runs P s₂ t q s₂' ∧ s'.EqOff a U s₂' := by
  induction h with
  | skip s => exact ⟨∅, Nat.zero_le _, fun _ _ s₂ hs => ⟨s₂, .skip s₂, hs⟩⟩
  | setNat s x e =>
    refine ⟨∅, Nat.zero_le _, fun _ _ s₂ hs => ⟨_, .setNat s₂ x e, ?_⟩⟩
    rw [hs.natExpr_eval]
    exact hs.setNat x (e.eval s)
  | setNatArray s b i e =>
    refine ⟨∅, Nat.zero_le _, fun _ _ s₂ hs => ⟨_, .setNatArray s₂ b i e, ?_⟩⟩
    rw [hs.natExpr_eval, hs.natExpr_eval]
    exact hs.setNatArray b (i.eval s) (e.eval s)
  | setReal s x e =>
    obtain ⟨R, hR, h⟩ := e.exists_reads a s
    refine ⟨R, hR.trans (Nat.mul_one _).ge, fun U hU s₂ hs => ⟨_, .setReal s₂ x e, ?_⟩⟩
    rw [h U hU s₂ hs]
    exact hs.setReal x (e.eval s)
  | setRealArray s b i e =>
    obtain ⟨R, hR, h⟩ := e.exists_reads a s
    refine ⟨R, hR.trans (Nat.mul_one _).ge, fun U hU s₂ hs => ⟨_, .setRealArray s₂ b i e, ?_⟩⟩
    rw [h U hU s₂ hs, hs.natExpr_eval]
    exact hs.setRealArray b (i.eval s) (e.eval s)
  | @seq P Q s s' s'' t t' q q' _ _ ih ih' =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨R', hR', h'⟩ := ih'
    refine ⟨R ∪ R', (Finset.card_union_le R R').trans ?_, fun U hU s₂ hs => ?_⟩
    · simp only [Program.accesses]
      nlinarith
    · obtain ⟨s₂', hr, hs'⟩ := h U (fun i hi => hU i (Finset.mem_union_left R' hi)) s₂ hs
      obtain ⟨s₂'', hr', hs''⟩ := h' U (fun i hi => hU i (Finset.mem_union_right R hi)) s₂' hs'
      exact ⟨s₂'', .seq hr hr', hs''⟩
  | @condTrue b P Q s s' t q hb _ ih =>
    obtain ⟨R, hR, h⟩ := b.exists_reads a s
    obtain ⟨R', hR', h'⟩ := ih
    refine ⟨R ∪ R', (Finset.card_union_le R R').trans ?_, fun U hU s₂ hs => ?_⟩
    · simp only [Program.accesses]
      nlinarith
    · obtain ⟨s₂', hr, hs'⟩ := h' U (fun i hi => hU i (Finset.mem_union_right R hi)) s₂ hs
      exact ⟨s₂', .condTrue
        ((h U (fun i hi => hU i (Finset.mem_union_left R' hi)) s₂ hs).2 hb) hr, hs'⟩
  | @condFalse b P Q s s' t q hb _ ih =>
    obtain ⟨R, hR, h⟩ := b.exists_reads a s
    obtain ⟨R', hR', h'⟩ := ih
    refine ⟨R ∪ R', (Finset.card_union_le R R').trans ?_, fun U hU s₂ hs => ?_⟩
    · simp only [Program.accesses]
      nlinarith
    · obtain ⟨s₂', hr, hs'⟩ := h' U (fun i hi => hU i (Finset.mem_union_right R hi)) s₂ hs
      exact ⟨s₂', .condFalse
        (mt (h U (fun i hi => hU i (Finset.mem_union_left R' hi)) s₂ hs).1 hb) hr, hs'⟩
  | @loopTrue b P s s' s'' t t' q q' hb _ _ ih ih' =>
    obtain ⟨R, hR, h⟩ := b.exists_reads a s
    obtain ⟨R₁, hR₁, h₁⟩ := ih
    obtain ⟨R₂, hR₂, h₂⟩ := ih'
    have hcard : (R ∪ (R₁ ∪ R₂)).card ≤ R.card + (R₁.card + R₂.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    refine ⟨R ∪ (R₁ ∪ R₂), hcard.trans ?_, fun U hU s₂ hs => ?_⟩
    · simp only [Program.accesses] at hR₂ ⊢
      nlinarith
    · obtain ⟨s₂', hr, hs'⟩ := h₁ U (fun i hi => hU i (Finset.mem_union_right R
        (Finset.mem_union_left R₂ hi))) s₂ hs
      obtain ⟨s₂'', hr', hs''⟩ := h₂ U (fun i hi => hU i (Finset.mem_union_right R
        (Finset.mem_union_right R₁ hi))) s₂' hs'
      exact ⟨s₂'', .loopTrue
        ((h U (fun i hi => hU i (Finset.mem_union_left _ hi)) s₂ hs).2 hb) hr hr', hs''⟩
  | @loopFalse b P s hb =>
    obtain ⟨R, hR, h⟩ := b.exists_reads a s
    refine ⟨R, hR.trans ?_, fun U hU s₂ hs => ⟨s₂, .loopFalse (mt (h U hU s₂ hs).1 hb), hs⟩⟩
    simp only [Program.accesses, mul_one]
    exact Nat.le_add_right _ _

/-! ### Runs without comparisons of real numbers -/

/-- The memories `s` and `s₂` have the same natural numbers. -/
structure Memory.NatEq (s s₂ : Memory) : Prop where
  nat : s₂.nat = s.nat
  natArray : s₂.natArray = s.natArray

theorem Memory.NatEq.natExpr_eval (h : s.NatEq s₂) (e : NatExpr) : e.eval s₂ = e.eval s := by
  induction e with
  | zero => rfl
  | reg x => simp only [NatExpr.eval, h.nat]
  | get b i ih => simp only [NatExpr.eval, h.natArray, ih]
  | succ e ih => simp only [NatExpr.eval, ih]
  | pred e ih => simp only [NatExpr.eval, ih]

/-- A test that compares no real numbers has the same result on two memories with the same natural
numbers. -/
theorem Memory.NatEq.holds_iff (h : s.NatEq s₂) {b : Test} (hb : b.comparisons = 0) :
    b.Holds s₂ ↔ b.Holds s := by
  cases b with
  | natLt e e' => simp only [Test.Holds, h.natExpr_eval]
  | natEq e e' => simp only [Test.Holds, h.natExpr_eval]
  | realLt e e' => exact absurd hb Nat.one_ne_zero

/-- A run without comparisons of real numbers does not depend on the real numbers in the memory: on
every memory with the same natural numbers, the program runs for as many steps, and gives the same
natural numbers. -/
theorem Runs.exists_natEq {P : Program} {s s' : Memory} {t q : ℕ} (h : Runs P s t q s')
    (hq : q = 0) : ∀ s₂, s.NatEq s₂ → ∃ s₂', Runs P s₂ t 0 s₂' ∧ s'.NatEq s₂' := by
  induction h with
  | skip s => exact fun s₂ hs => ⟨s₂, .skip s₂, hs⟩
  | setNat s x e =>
    refine fun s₂ hs => ⟨_, .setNat s₂ x e, ?_, hs.natArray⟩
    simp only [hs.nat, hs.natExpr_eval]
  | setNatArray s b i e =>
    refine fun s₂ hs => ⟨_, .setNatArray s₂ b i e, hs.nat, ?_⟩
    simp only [hs.natArray, hs.natExpr_eval]
  | setReal s x e => exact fun s₂ hs => ⟨_, .setReal s₂ x e, hs.nat, hs.natArray⟩
  | setRealArray s b i e => exact fun s₂ hs => ⟨_, .setRealArray s₂ b i e, hs.nat, hs.natArray⟩
  | seq _ _ ih ih' =>
    intro s₂ hs
    obtain ⟨hq₁, hq₂⟩ := Nat.add_eq_zero_iff.1 hq
    obtain ⟨s₂', hr, hs'⟩ := ih hq₁ s₂ hs
    obtain ⟨s₂'', hr', hs''⟩ := ih' hq₂ s₂' hs'
    exact ⟨s₂'', .seq hr hr', hs''⟩
  | @condTrue b P Q _ _ _ _ hb _ ih =>
    intro s₂ hs
    obtain ⟨hq₁, hq₂⟩ := Nat.add_eq_zero_iff.1 hq
    obtain ⟨s₂', hr, hs'⟩ := ih hq₁ s₂ hs
    have hrun := Runs.condTrue (Q := Q) ((hs.holds_iff hq₂).2 hb) hr
    rw [hq₂] at hrun
    exact ⟨s₂', hrun, hs'⟩
  | @condFalse b P Q _ _ _ _ hb _ ih =>
    intro s₂ hs
    obtain ⟨hq₁, hq₂⟩ := Nat.add_eq_zero_iff.1 hq
    obtain ⟨s₂', hr, hs'⟩ := ih hq₁ s₂ hs
    have hrun := Runs.condFalse (P := P) (mt (hs.holds_iff hq₂).1 hb) hr
    rw [hq₂] at hrun
    exact ⟨s₂', hrun, hs'⟩
  | loopTrue hb _ _ ih ih' =>
    intro s₂ hs
    obtain ⟨hq', hq₃⟩ := Nat.add_eq_zero_iff.1 hq
    obtain ⟨hq₁, hq₂⟩ := Nat.add_eq_zero_iff.1 hq'
    obtain ⟨s₂', hr, hs'⟩ := ih hq₁ s₂ hs
    obtain ⟨s₂'', hr', hs''⟩ := ih' hq₂ s₂' hs'
    have hrun := Runs.loopTrue ((hs.holds_iff hq₃).2 hb) hr hr'
    rw [hq₃] at hrun
    exact ⟨s₂'', hrun, hs''⟩
  | @loopFalse b P s hb =>
    intro s₂ hs
    have hrun := Runs.loopFalse (P := P) (mt (hs.holds_iff hq).1 hb)
    rw [hq] at hrun
    exact ⟨s₂, hrun, hs⟩

end Goldberg1984
