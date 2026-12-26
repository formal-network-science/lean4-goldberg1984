module

public import Goldberg1984.External.Megiddo1979.Comparison

/-! # The simulation of a program for all the values of a parameter

Megiddo's algorithm follows a program `A`, whose real numbers are linear functions of the parameter
`g`, "simultaneously for all" `g` in an interval. The assignments are made on the constant terms and
on the slopes. At each comparison the interval is reduced to a part on which the outcome does not
depend on `g`, and the simulation takes the branch of this outcome. -/

@[expose] public section

namespace External.Megiddo1979

open Goldberg1984

/-- The simulation of a test, whose outcome is left in the register `z.o`. -/
def simulateTest (O : Program) : Test → Program
  | .natLt e e' => .cond (.natLt (e.rename ("c." ++ ·)) (e'.rename ("c." ++ ·)))
      ("z.o" ≔ 𝟏) ("z.o" ≔ 𝟎)
  | .natEq e e' => .cond (.natEq (e.rename ("c." ++ ·)) (e'.rename ("c." ++ ·)))
      ("z.o" ≔ 𝟏) ("z.o" ≔ 𝟎)
  | .realLt e e' => compare O e e'

/-- The simulation of a program: an assignment of a real number is made on the constant term and on
the slope, and a test is replaced by its outcome on the current interval. -/
def simulate (O : Program) : Program → Program
  | .skip => .skip
  | .setNat x e => .setNat ("c." ++ x) (e.rename ("c." ++ ·))
  | .setNatArray a i e =>
      .setNatArray ("c." ++ a) (i.rename ("c." ++ ·)) (e.rename ("c." ++ ·))
  | .setReal x e => .setReal ("c." ++ x) (constantTerm e) ;; .setReal ("d." ++ x) (slope e)
  | .setRealArray a i e =>
      .setRealArray ("c." ++ a) (i.rename ("c." ++ ·)) (constantTerm e) ;;
        .setRealArray ("d." ++ a) (i.rename ("c." ++ ·)) (slope e)
  | .seq P Q => simulate O P ;; simulate O Q
  | .cond b P Q => simulateTest O b ;; .cond ("z.o" =ₙ 𝟏) (simulate O P) (simulate O Q)
  | .loop b P => simulateTest O b ;; .loop ("z.o" =ₙ 𝟏) (simulate O P ;; simulateTest O b)

variable {O A P Q : Program} {I : Memory → Prop} {D x₀ y₀ g : ℝ} {t q tO T : ℕ} {s s' s₁ : Memory}
  {b : Test}

/-- The real expressions of the test are additive. -/
def TestIsAdditive (b : Test) : Prop :=
  ∀ e e', b = .realLt e e' → e.IsAdditive ∧ e'.IsAdditive

/-- After the simulation of a test, its outcome is in the register `z.o` for every `g` in the open
interval. -/
theorem simulateTest_spec (hO : Decides O I D x₀ y₀ tO) (hb : TestIsAdditive b)
    (hs : Ready I D x₀ y₀ s) : ∃ u r s', Runs (simulateTest O b) s u r s' ∧
      u ≤ 14 * (1 + b.comparisons * (tO + 1)) ∧ Narrows I D x₀ y₀ s s' ∧
        (∀ g, lineOf s' g = lineOf s g) ∧ ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
          b.Holds (lineOf s g) ↔ s'.nat "z.o" = 1 := by
  have hmo := mem_of_eq (x := "z.o") "o" (by simp)
  have hlo : ∀ s : Memory, ∀ v g, lineOf (s.setNat "z.o" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setNat_z (x := "o")
  -- the test on the names with the prefix `c.` is the same for every `g`
  have nat : ∀ b' : Test, (∀ g, b.Holds (lineOf s g) ↔ b'.Holds s) →
      Within (.cond b' ("z.o" ≔ 𝟏) ("z.o" ≔ 𝟎)) s 2 fun s' => Narrows I D x₀ y₀ s s' ∧
        (∀ g, lineOf s' g = lineOf s g) ∧ ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
          b.Holds (lineOf s g) ↔ s'.nat "z.o" = 1 := by
    intro b' hb'
    refine Within.cond (fun h => .setNat ?_) fun h => .setNat ?_
    · exact ⟨⟨hs.setNat hO hmo _, le_rfl, le_rfl⟩, hlo s _, fun g _ =>
        iff_of_true ((hb' g).2 h) (by simp)⟩
    · exact ⟨⟨hs.setNat hO hmo _, le_rfl, le_rfl⟩, hlo s _, fun g _ =>
        iff_of_false (mt (hb' g).1 h) (by simp)⟩
  cases b with
  | natLt e e' =>
    obtain ⟨u, r, s', hr, hu, h⟩ := nat (.natLt (e.rename ("c." ++ ·)) (e'.rename ("c." ++ ·)))
      fun g => by simp only [Test.Holds, eval_natExpr _ s g]
    exact ⟨u, r, s', hr, by omega, h⟩
  | natEq e e' =>
    obtain ⟨u, r, s', hr, hu, h⟩ := nat (.natEq (e.rename ("c." ++ ·)) (e'.rename ("c." ++ ·)))
      fun g => by simp only [Test.Holds, eval_natExpr _ s g]
    exact ⟨u, r, s', hr, by omega, h⟩
  | realLt e e' =>
    obtain ⟨u, r, s', hr, hu, h⟩ := compare_spec hO hs (hb e e' rfl).1 (hb e e' rfl).2
    exact ⟨u, r, s', hr, by simp only [Test.comparisons]; omega, h⟩

/-- The simulation, started on `s`, ends with an interval on which `A` runs in one way: in `t`
steps, `q` of them comparisons, for every `g` inside. It takes `O(t + q tO)` steps. -/
def Simulated (A P : Program) (I : Memory → Prop) (D x₀ y₀ : ℝ) (tO : ℕ) (s : Memory) : Prop :=
  ∃ t q u r s', Runs P s u r s' ∧ u ≤ 20 * (t + q * (tO + 1)) ∧ Narrows I D x₀ y₀ s s' ∧
    ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"), Runs A (lineOf s g) t q (lineOf s' g)

/-- The iterations of a loop that are left, when the outcome of the test is in `z.o`. The time of
the test is that of the simulation before. -/
theorem simulate_loop (hO : Decides O I D x₀ y₀ tO) (hb : TestIsAdditive b)
    (hP : ∀ {s T}, Ready I D x₀ y₀ s → (∀ g ∈ Set.Ioo (s.real "z.x") (s.real "z.y"),
      ∃ t ≤ T, ∃ q s', Runs P (lineOf s g) t q s') → Simulated P (simulate O P) I D x₀ y₀ tO s)
    (hs : Ready I D x₀ y₀ s)
    (ho : ∀ g ∈ Set.Ioo (s.real "z.x") (s.real "z.y"), b.Holds (lineOf s g) ↔ s.nat "z.o" = 1)
    (h : ∀ g ∈ Set.Ioo (s.real "z.x") (s.real "z.y"),
      ∃ t ≤ T, ∃ q s', Runs (.loop b P) (lineOf s g) t q s') :
    ∃ t q u r s', Runs (.loop ("z.o" =ₙ 𝟏) (simulate O P ;; simulateTest O b)) s u r s' ∧
      u + 14 * (1 + b.comparisons * (tO + 1)) ≤ 20 * (t + q * (tO + 1)) ∧
        Narrows I D x₀ y₀ s s' ∧ ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
          Runs (.loop b P) (lineOf s g) t q (lineOf s' g) := by
  induction T using Nat.strong_induction_on generalizing s with
  | _ T ih =>
    by_cases hz : s.nat "z.o" = 1
    · -- the body, for all `g`
      have hbody : ∀ g ∈ Set.Ioo (s.real "z.x") (s.real "z.y"),
          ∃ t ≤ T, ∃ q s', Runs P (lineOf s g) t q s' := by
        intro g hg
        obtain ⟨t, ht, q, s', hr⟩ := h g hg
        cases hr with
        | loopTrue _ body _ => exact ⟨_, by omega, _, _, body⟩
        | loopFalse test => exact absurd ((ho g hg).2 hz) test
      obtain ⟨t₁, q₁, u₁, r₁, s₁, hr₁, hu₁, hn₁, hA₁⟩ := hP hs hbody
      obtain ⟨u₂, r₂, s₂, hr₂, hu₂, hn₂, hl₂, ho₂⟩ := simulateTest_spec hO hb hn₁.ready
      -- the iterations that are left take less time
      have hrest : ∃ T' < T, ∀ g ∈ Set.Ioo (s₂.real "z.x") (s₂.real "z.y"),
          ∃ t ≤ T', ∃ q s', Runs (.loop b P) (lineOf s₂ g) t q s' := by
        have : ∀ g ∈ Set.Ioo (s₂.real "z.x") (s₂.real "z.y"),
            1 ≤ T ∧ ∃ t ≤ T - 1, ∃ q s', Runs (.loop b P) (lineOf s₂ g) t q s' := by
          intro g hg
          have hg₁ := hn₂.mem hg
          obtain ⟨t, ht, q, s', hr⟩ := h g (hn₁.mem hg₁)
          cases hr with
          | loopTrue _ body rest =>
            obtain ⟨-, -, rfl⟩ := runs_unique body (hA₁ g hg₁)
            exact ⟨by omega, _, by omega, _, _, (hl₂ g).symm ▸ rest⟩
          | loopFalse test => exact absurd ((ho g (hn₁.mem hg₁)).2 hz) test
        obtain ⟨g, hg⟩ := hn₂.ready.nonempty
        exact ⟨T - 1, by have := (this g hg).1; omega, fun g hg => (this g hg).2⟩
      obtain ⟨T', hT', hrest⟩ := hrest
      obtain ⟨t₃, q₃, u₃, r₃, s₃, hr₃, hu₃, hn₃, hA₃⟩ := ih T' hT' hn₂.ready
        (fun g hg => by rw [hl₂]; exact ho₂ g hg) hrest
      refine ⟨t₁ + t₃ + 1, q₁ + q₃ + b.comparisons, _, _, s₃,
        .loopTrue (by simpa using hz) (.seq hr₁ hr₂) hr₃, ?_, (hn₁.trans hn₂).trans hn₃, ?_⟩
      · rw [Nat.add_mul, Nat.add_mul]
        omega
      · intro g hg
        have hg₂ := hn₃.mem hg
        have hg₁ := hn₂.mem hg₂
        exact .loopTrue ((ho g (hn₁.mem hg₁)).2 hz) (hA₁ g hg₁) (hl₂ g ▸ hA₃ g hg)
    · refine ⟨1, b.comparisons, _, _, s, .loopFalse (by simpa using hz), ?_, ⟨hs, le_rfl, le_rfl⟩,
        fun g hg => .loopFalse (mt (ho g hg).1 hz)⟩
      omega

/-- **Megiddo's algorithm**: the simulation of an additive program that halts for every `g` in the
interval. -/
theorem simulate_spec (hO : Decides O I D x₀ y₀ tO) (hA : A.IsAdditive) (hs : Ready I D x₀ y₀ s)
    (h : ∀ g ∈ Set.Ioo (s.real "z.x") (s.real "z.y"),
      ∃ t ≤ T, ∃ q s', Runs A (lineOf s g) t q s') :
    Simulated A (simulate O A) I D x₀ y₀ tO s := by
  induction A generalizing s T with
  | skip => exact ⟨1, 0, _, _, s, .skip s, by omega, ⟨hs, le_rfl, le_rfl⟩, fun g _ => .skip _⟩
  | setNat x e =>
    refine ⟨1, 0, _, _, _, .setNat s _ _, by omega,
      ⟨hs.setNat hO (c_mem x) _, le_rfl, le_rfl⟩, fun g _ => ?_⟩
    have := Runs.setNat (lineOf s g) x e
    rwa [← Memory.setNat, ← lineOf_setNat, ← eval_natExpr] at this
  | setNatArray a i e =>
    refine ⟨1, 0, _, _, _, .setNatArray s _ _ _, by omega,
      ⟨⟨hO.inv _ _ hs.inv (agreeOff_setNatArray (c_mem a) _ _), hs.le, hs.lt, hs.left, hs.right⟩,
        le_rfl, le_rfl⟩, fun g _ => ?_⟩
    have := Runs.setNatArray (lineOf s g) a i e
    rwa [← Memory.setNatArray, ← lineOf_setNatArray, ← eval_natExpr, ← eval_natExpr] at this
  | setReal x e =>
    have hc (y : String) : "z." ++ y ≠ "c." ++ x := (c_ne_z x y).symm
    have hd (y : String) : "z." ++ y ≠ "d." ++ x := (d_ne_z x y).symm
    have hcx : "z.x" ≠ "c." ++ x := (by simp : "z.x" = "z." ++ "x").trans_ne (hc "x")
    have hcy : "z.y" ≠ "c." ++ x := (by simp : "z.y" = "z." ++ "y").trans_ne (hc "y")
    have hdx : "z.x" ≠ "d." ++ x := (by simp : "z.x" = "z." ++ "x").trans_ne (hd "x")
    have hdy : "z.y" ≠ "d." ++ x := (by simp : "z.y" = "z." ++ "y").trans_ne (hd "y")
    have h₁ := (hs.setReal hO (c_mem x) hcx hcy ((constantTerm e).eval s)).setReal hO (d_mem x)
      hdx hdy ((slope e).eval s)
    have hr := Runs.seq (.setReal s ("c." ++ x) (constantTerm e)) (.setReal _ ("d." ++ x) (slope e))
    rw [← Memory.setReal, ← Memory.setReal, eval_slope_setReal _ _ _ _ fun y => d_ne_c y x] at hr
    refine ⟨1, 0, _, _, _, hr, by omega, ⟨h₁, ?_, ?_⟩, fun g _ => ?_⟩
    · simp only [Memory.real_setReal, hcx, hdx, reduceIte, le_rfl]
    · simp only [Memory.real_setReal, hcy, hdy, reduceIte, le_rfl]
    · have := Runs.setReal (lineOf s g) x e
      rwa [← Memory.setReal, eval_realExpr hA, ← lineOf_setReal] at this
  | setRealArray a i e =>
    have hr := Runs.seq (.setRealArray s ("c." ++ a) (i.rename ("c." ++ ·)) (constantTerm e))
      (.setRealArray _ ("d." ++ a) (i.rename ("c." ++ ·)) (slope e))
    rw [← Memory.setRealArray, ← Memory.setRealArray, eval_slope_setRealArray,
      eval_natExpr_congr (s' := s.setRealArray _ _ _) (s := s) rfl rfl] at hr
    refine ⟨1, 0, _, _, _, hr, by omega, ⟨⟨hO.inv _ _ (hO.inv _ _ hs.inv
      (agreeOff_setRealArray (c_mem a) _ _)) (agreeOff_setRealArray (d_mem a) _ _), hs.le, hs.lt,
        hs.left, hs.right⟩, le_rfl, le_rfl⟩, fun g _ => ?_⟩
    have := Runs.setRealArray (lineOf s g) a i e
    rwa [← Memory.setRealArray, eval_realExpr hA, ← eval_natExpr, ← lineOf_setRealArray] at this
  | seq P Q ihP ihQ =>
    obtain ⟨t₁, q₁, u₁, r₁, s₁, hr₁, hu₁, hn₁, hA₁⟩ := ihP (T := T) hA.1 hs fun g hg => by
      obtain ⟨t, ht, q, s', hr⟩ := h g hg
      cases hr with
      | seq first second => exact ⟨_, by omega, _, _, first⟩
    obtain ⟨t₂, q₂, u₂, r₂, s₂, hr₂, hu₂, hn₂, hA₂⟩ := ihQ (T := T) hA.2 hn₁.ready fun g hg => by
      obtain ⟨t, ht, q, s', hr⟩ := h g (hn₁.mem hg)
      cases hr with
      | seq first second =>
        obtain ⟨-, -, rfl⟩ := runs_unique first (hA₁ g hg)
        exact ⟨_, by omega, _, _, second⟩
    refine ⟨t₁ + t₂, q₁ + q₂, _, _, s₂, .seq hr₁ hr₂, ?_, hn₁.trans hn₂,
      fun g hg => .seq (hA₁ g (hn₂.mem hg)) (hA₂ g hg)⟩
    rw [Nat.add_mul]
    omega
  | cond b P Q ihP ihQ =>
    obtain ⟨u₁, r₁, s₁, hr₁, hu₁, hn₁, hl₁, ho₁⟩ := simulateTest_spec hO hA.1 hs
    by_cases hz : s₁.nat "z.o" = 1
    · obtain ⟨t₂, q₂, u₂, r₂, s₂, hr₂, hu₂, hn₂, hA₂⟩ := ihP (T := T) hA.2.1 hn₁.ready
        fun g hg => by
          obtain ⟨t, ht, q, s', hr⟩ := h g (hn₁.mem hg)
          cases hr with
          | condTrue _ branch => exact ⟨_, by omega, _, _, (hl₁ g).symm ▸ branch⟩
          | condFalse test _ => exact absurd ((ho₁ g hg).2 hz) test
      refine ⟨t₂ + 1, q₂ + b.comparisons, _, _, s₂, .seq hr₁ (.condTrue (by simpa using hz) hr₂),
        ?_, hn₁.trans hn₂, fun g hg =>
          .condTrue ((ho₁ g (hn₂.mem hg)).2 hz) (hl₁ g ▸ hA₂ g hg)⟩
      rw [Nat.add_mul]
      omega
    · obtain ⟨t₂, q₂, u₂, r₂, s₂, hr₂, hu₂, hn₂, hA₂⟩ := ihQ (T := T) hA.2.2 hn₁.ready
        fun g hg => by
          obtain ⟨t, ht, q, s', hr⟩ := h g (hn₁.mem hg)
          cases hr with
          | condTrue test _ => exact absurd ((ho₁ g hg).1 test) hz
          | condFalse _ branch => exact ⟨_, by omega, _, _, (hl₁ g).symm ▸ branch⟩
      refine ⟨t₂ + 1, q₂ + b.comparisons, _, _, s₂, .seq hr₁ (.condFalse (by simpa using hz) hr₂),
        ?_, hn₁.trans hn₂, fun g hg =>
          .condFalse (mt (ho₁ g (hn₂.mem hg)).1 hz) (hl₁ g ▸ hA₂ g hg)⟩
      rw [Nat.add_mul]
      omega
  | loop b P ihP =>
    obtain ⟨u₁, r₁, s₁, hr₁, hu₁, hn₁, hl₁, ho₁⟩ := simulateTest_spec hO hA.1 hs
    obtain ⟨t₂, q₂, u₂, r₂, s₂, hr₂, hu₂, hn₂, hA₂⟩ := simulate_loop (T := T) hO hA.1
      (fun hs h => ihP hA.2 hs h) hn₁.ready (fun g hg => by rw [hl₁]; exact ho₁ g hg)
      (fun g hg => by rw [hl₁]; exact h g (hn₁.mem hg))
    exact ⟨t₂, q₂, _, _, s₂, .seq hr₁ hr₂, by omega, hn₁.trans hn₂,
      fun g hg => hl₁ g ▸ hA₂ g hg⟩

end External.Megiddo1979
