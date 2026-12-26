module

public import Goldberg1984.External.Megiddo1979.Lines
public import Goldberg1984.Machine.Compose
public import Goldberg1984.Machine.Notation

/-! # The comparison of two linear functions

Two linear functions of `g` compare in one way on each side of their critical value `g'`, the
solution of the equation between them. The interval of an unknown number `D` is cut at `g'` when
`g'` is inside it, by a test of whether `g' ≤ D`. On the interval that remains, the outcome of the
comparison does not depend on `g`. -/

@[expose] public section

namespace External.Megiddo1979

open Goldberg1984

/-- The memory satisfies `I`, and the interval `[x, y)` of its registers `z.x` and `z.y` contains
`D` and is inside `[x₀, y₀)`. -/
structure Ready (I : Memory → Prop) (D x₀ y₀ : ℝ) (s : Memory) : Prop where
  inv : I s
  le : s.real "z.x" ≤ D
  lt : D < s.real "z.y"
  left : x₀ ≤ s.real "z.x"
  right : s.real "z.y" ≤ y₀

/-- The program `O` decides whether the number `g'` in the register `z.g`, inside `(x₀, y₀)`, is at
most `D`, in `tO` steps. The part of the memory that `O` uses, described by `I`, is apart from the
simulation. -/
structure Decides (O : Program) (I : Memory → Prop) (D x₀ y₀ : ℝ) (tO : ℕ) : Prop where
  inv : ∀ s₁ s₂, I s₁ → AgreeOff simulationNames s₁ s₂ → I s₂
  run : ∀ s₁, I s₁ → s₁.real "z.g" ∈ Set.Ioo x₀ y₀ → Within O s₁ tO fun s₂ => I s₂ ∧
    AgreeOff simulationNamesᶜ s₁ s₂ ∧ (s₂.nat "o" = 1 ↔ s₁.real "z.g" ≤ D)

/-- A step of the simulation, from the memory `s` to `s'`: the interval of `s'` is inside that of
`s`, and still contains `D`. -/
structure Narrows (I : Memory → Prop) (D x₀ y₀ : ℝ) (s s' : Memory) : Prop where
  ready : Ready I D x₀ y₀ s'
  left : s.real "z.x" ≤ s'.real "z.x"
  right : s'.real "z.y" ≤ s.real "z.y"

variable {O : Program} {I : Memory → Prop} {D x₀ y₀ : ℝ} {tO : ℕ} {s s' s'' : Memory}

theorem Narrows.trans (h : Narrows I D x₀ y₀ s s') (h' : Narrows I D x₀ y₀ s' s'') :
    Narrows I D x₀ y₀ s s'' :=
  ⟨h'.ready, h.left.trans h'.left, h'.right.trans h.right⟩

theorem Narrows.mem (h : Narrows I D x₀ y₀ s s') {g : ℝ}
    (hg : g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y")) :
    g ∈ Set.Ioo (s.real "z.x") (s.real "z.y") :=
  ⟨h.left.trans_lt hg.1, hg.2.trans_le h.right⟩

/-- An open interval that is left is not empty. -/
theorem Ready.nonempty (h : Ready I D x₀ y₀ s) :
    (Set.Ioo (s.real "z.x") (s.real "z.y")).Nonempty :=
  Set.nonempty_Ioo.2 (h.le.trans_lt h.lt)

theorem agreeOff_setNat {S : Set String} {x : String} (hx : x ∈ S) (v : ℕ) :
    AgreeOff S s (s.setNat x v) :=
  ⟨fun y hy => by rw [Memory.nat_setNat, ite_eq_right (ne_of_mem_of_not_mem hx hy).symm],
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOff_setNatArray {S : Set String} {a : String} (ha : a ∈ S) (i v : ℕ) :
    AgreeOff S s (s.setNatArray a i v) :=
  ⟨fun _ _ => rfl, fun y hy => by
    rw [Memory.natArray_setNatArray, ite_eq_right (ne_of_mem_of_not_mem ha hy).symm],
    fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOff_setReal {S : Set String} {x : String} (hx : x ∈ S) (v : ℝ) :
    AgreeOff S s (s.setReal x v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun y hy => by rw [Memory.real_setReal, ite_eq_right (ne_of_mem_of_not_mem hx hy).symm],
    fun _ _ => rfl⟩

theorem agreeOff_setRealArray {S : Set String} {a : String} (ha : a ∈ S) (i : ℕ) (v : ℝ) :
    AgreeOff S s (s.setRealArray a i v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun y hy => by
      rw [Memory.realArray_setRealArray, ite_eq_right (ne_of_mem_of_not_mem ha hy).symm]⟩

/-- The registers `z.a`, …, that the comparison uses are among the names of the simulation. -/
theorem mem_of_eq {x : String} (y : String) (h : x = "z." ++ y) : x ∈ simulationNames :=
  h ▸ z_mem y

/-- An assignment to a register of natural numbers of the simulation. -/
theorem Ready.setNat (hO : Decides O I D x₀ y₀ tO) (h : Ready I D x₀ y₀ s) {x : String}
    (hx : x ∈ simulationNames) (v : ℕ) : Ready I D x₀ y₀ (s.setNat x v) :=
  ⟨hO.inv _ _ h.inv (agreeOff_setNat hx v), h.le, h.lt, h.left, h.right⟩

/-- An assignment to a register of real numbers of the simulation other than `z.x` and `z.y`. -/
theorem Ready.setReal (hO : Decides O I D x₀ y₀ tO) (h : Ready I D x₀ y₀ s) {x : String}
    (hx : x ∈ simulationNames) (h₁ : "z.x" ≠ x) (h₂ : "z.y" ≠ x) (v : ℝ) :
    Ready I D x₀ y₀ (s.setReal x v) := by
  refine ⟨hO.inv _ _ h.inv (agreeOff_setReal hx v), ?_, ?_, ?_, ?_⟩ <;>
    simp only [Memory.real_setReal, h₁, h₂, reduceIte]
  exacts [h.le, h.lt, h.left, h.right]

/-! ### The cut of the interval at a critical value -/

/-- The interval is cut at the number `g'` in the register `z.g`, if it is inside: it becomes
`[g', y)` when `g' ≤ D`, and `[x, g')` otherwise. -/
def cut (O : Program) : Program :=
  .cond ("z.x" <ᵣ "z.g") (.cond ("z.g" <ᵣ "z.y")
    (O ;; .cond ("o" =ₙ 𝟏) ("z.x" ≔ᵣ "z.g") ("z.y" ≔ᵣ "z.g")) .skip) .skip

/-- After the cut, the critical value is not inside the interval, which has kept `D`. At most one
call of `O` is made. -/
theorem cut_spec (hO : Decides O I D x₀ y₀ tO) (hs : Ready I D x₀ y₀ s) :
    Within (cut O) s (tO + 4) fun s' => Narrows I D x₀ y₀ s s' ∧
      (∀ g, lineOf s' g = lineOf s g) ∧ s'.real "z.g" = s.real "z.g" ∧
        s'.nat "z.o" = s.nat "z.o" ∧
          (s'.real "z.g" ≤ s'.real "z.x" ∨ s'.real "z.y" ≤ s'.real "z.g") := by
  have hzx : ∀ s : Memory, ∀ v g, lineOf (s.setReal "z.x" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setReal_z (x := "x")
  have hzy : ∀ s : Memory, ∀ v g, lineOf (s.setReal "z.y" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setReal_z (x := "y")
  have hmx := mem_of_eq (x := "z.x") "x" (by simp)
  have hmy := mem_of_eq (x := "z.y") "y" (by simp)
  have hmg := mem_of_eq (x := "z.g") "g" (by simp)
  have hmo := mem_of_eq (x := "z.o") "o" (by simp)
  apply Within.of_wp
  rw [cut, wp_cond]
  refine ⟨by omega, fun h₁ => ?_, fun h₁ => ?_⟩
  · rw [wp_cond]
    refine ⟨by omega, fun h₂ => ?_, fun h₂ => ?_⟩
    · rw [wp_seq]
      refine (hO.run s hs.inv ⟨hs.left.trans_lt h₁, lt_of_lt_of_le h₂ hs.right⟩).wp (by omega) ?_
      rintro s' k' ⟨hI, ha, ho⟩ - hk
      have ex := ha.real "z.x" (not_not.2 hmx)
      have ey := ha.real "z.y" (not_not.2 hmy)
      have eg := ha.real "z.g" (not_not.2 hmg)
      have eo := ha.nat "z.o" (not_not.2 hmo)
      simp only [Test.Holds, RealExpr.eval] at h₁ h₂
      rw [wp_cond]
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩
      · rw [wp_setReal]
        have h' : s.real "z.g" ≤ D := ho.1 h
        refine ⟨by omega, ⟨⟨hO.inv _ _ hI (agreeOff_setReal hmx _), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
          fun g => (hzx _ _ g).trans (lineOf_of_agreeOff ha), ?_, eo, .inl ?_⟩ <;>
          simp only [Memory.real_setReal, String.reduceEq, reduceIte, RealExpr.eval, ey, eg]
        exacts [h', hs.lt, hs.left.trans h₁.le, hs.right, h₁.le, le_rfl, le_rfl]
      · rw [wp_setReal]
        have h' : D < s.real "z.g" := not_le.1 fun hle => h (ho.2 hle)
        refine ⟨by omega, ⟨⟨hO.inv _ _ hI (agreeOff_setReal hmy _), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
          fun g => (hzy _ _ g).trans (lineOf_of_agreeOff ha), ?_, eo, .inr ?_⟩ <;>
          simp only [Memory.real_setReal, String.reduceEq, reduceIte, RealExpr.eval, ex, eg]
        exacts [hs.le, h', hs.left, h₂.le.trans hs.right, le_rfl, h₂.le, le_rfl]
    · rw [wp_skip]
      exact ⟨by omega, ⟨hs, le_rfl, le_rfl⟩, fun _ => rfl, rfl, rfl, .inr (not_lt.1 h₂)⟩
  · rw [wp_skip]
    exact ⟨by omega, ⟨hs, le_rfl, le_rfl⟩, fun _ => rfl, rfl, rfl, .inl (not_lt.1 h₁)⟩

/-! ### The comparison -/

/-- The comparison of the linear functions `e` and `e'`: their difference is `α + β g`. If `β = 0`,
the sign of `α` is the outcome. Otherwise the interval is cut at the critical value `- α / β`, and
the outcome depends on the side on which the critical value is. The outcome is left in the register
`z.o`. -/
def compare (O : Program) (e e' : RealExpr) : Program :=
  "z.a" ≔ᵣ constantTerm e -ᵣ constantTerm e' ;; "z.b" ≔ᵣ slope e -ᵣ slope e' ;; "z.o" ≔ 𝟎 ;;
    .cond ("z.b" <ᵣ .zero)
      ("z.g" ≔ᵣ .zero -ᵣ "z.a" /ᵣ "z.b" ;; cut O ;; .cond ("z.x" <ᵣ "z.g") .skip ("z.o" ≔ 𝟏))
      (.cond (.zero <ᵣ "z.b")
        ("z.g" ≔ᵣ .zero -ᵣ "z.a" /ᵣ "z.b" ;; cut O ;; .cond ("z.x" <ᵣ "z.g") ("z.o" ≔ 𝟏) .skip)
        (.cond ("z.a" <ᵣ .zero) ("z.o" ≔ 𝟏) .skip))

/-- A linear function with a negative slope is negative after its zero. -/
theorem neg_iff_of_neg {α β g : ℝ} (hβ : β < 0) : α + g * β < 0 ↔ 0 - α / β < g := by
  rw [zero_sub, neg_lt, lt_div_iff_of_neg hβ]
  constructor <;> intro h <;> linarith

/-- A linear function with a positive slope is negative before its zero. -/
theorem neg_iff_of_pos {α β g : ℝ} (hβ : 0 < β) : α + g * β < 0 ↔ g < 0 - α / β := by
  rw [zero_sub, lt_neg, div_lt_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- After a comparison, its outcome is the same for every `g` in the open interval. -/
theorem compare_spec (hO : Decides O I D x₀ y₀ tO) (hs : Ready I D x₀ y₀ s) {e e' : RealExpr}
    (he : e.IsAdditive) (he' : e'.IsAdditive) :
    Within (compare O e e') s (tO + 12) fun s' => Narrows I D x₀ y₀ s s' ∧
      (∀ g, lineOf s' g = lineOf s g) ∧
        ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
          (Test.realLt e e').Holds (lineOf s g) ↔ s'.nat "z.o" = 1 := by
  have hma := mem_of_eq (x := "z.a") "a" (by simp)
  have hmb := mem_of_eq (x := "z.b") "b" (by simp)
  have hmg := mem_of_eq (x := "z.g") "g" (by simp)
  have hmo := mem_of_eq (x := "z.o") "o" (by simp)
  have hla : ∀ s : Memory, ∀ v g, lineOf (s.setReal "z.a" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setReal_z (x := "a")
  have hlb : ∀ s : Memory, ∀ v g, lineOf (s.setReal "z.b" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setReal_z (x := "b")
  have hlg : ∀ s : Memory, ∀ v g, lineOf (s.setReal "z.g" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setReal_z (x := "g")
  have hlo : ∀ s : Memory, ∀ v g, lineOf (s.setNat "z.o" v) g = lineOf s g := fun _ _ _ =>
    lineOf_setNat_z (x := "o")
  obtain ⟨α, hα⟩ : ∃ α, α = (constantTerm e).eval s - (constantTerm e').eval s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (slope e).eval s - (slope e').eval s := ⟨_, rfl⟩
  have key : ∀ g, (Test.realLt e e').Holds (lineOf s g) ↔ α + g * β < 0 := by
    intro g
    simp only [Test.Holds, eval_realExpr he, eval_realExpr he', hα, hβ]
    constructor <;> intro h <;> linarith
  apply Within.of_wp
  rw [compare, wp_seq, wp_setReal]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setReal]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  simp only [RealExpr.eval, NatExpr.eval, ← hα,
    eval_slope_setReal _ s "z.a" α (fun y h => d_ne_z y "a" (h.trans (by simp))), ← hβ]
  generalize hs₁ : ((s.setReal "z.a" α).setReal "z.b" β).setNat "z.o" 0 = s₁
  have h₁ : Ready I D x₀ y₀ s₁ := hs₁ ▸ ((hs.setReal hO hma (by simp) (by simp) α).setReal hO hmb
    (by simp) (by simp) β).setNat hO hmo 0
  have l₁ : ∀ g, lineOf s₁ g = lineOf s g := fun g => by rw [← hs₁, hlo, hlb, hla]
  have a₁ : s₁.real "z.a" = α := by simp [← hs₁]
  have b₁ : s₁.real "z.b" = β := by simp [← hs₁]
  have x₁ : s₁.real "z.x" = s.real "z.x" := by simp [← hs₁]
  have y₁ : s₁.real "z.y" = s.real "z.y" := by simp [← hs₁]
  have o₁ : s₁.nat "z.o" = 0 := by simp [← hs₁]
  have n₁ : Narrows I D x₀ y₀ s s₁ := ⟨h₁, x₁.symm.le, y₁.le⟩
  clear hs₁
  -- the cut at the critical value
  have hcut : ∀ {R : Program} {k : ℕ}, tO + 7 ≤ k → (∀ s₂ k', 2 ≤ k' → Narrows I D x₀ y₀ s s₂ →
      (∀ g, lineOf s₂ g = lineOf s g) → s₂.real "z.g" = 0 - α / β → s₂.nat "z.o" = 0 →
      (s₂.real "z.g" ≤ s₂.real "z.x" ∨ s₂.real "z.y" ≤ s₂.real "z.g") →
      wp R (fun s' _ => Narrows I D x₀ y₀ s s' ∧ (∀ g, lineOf s' g = lineOf s g) ∧
        ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
          (Test.realLt e e').Holds (lineOf s g) ↔ s'.nat "z.o" = 1) s₂ k') →
      wp ("z.g" ≔ᵣ .zero -ᵣ "z.a" /ᵣ "z.b" ;; cut O ;; R)
        (fun s' _ => Narrows I D x₀ y₀ s s' ∧ (∀ g, lineOf s' g = lineOf s g) ∧
          ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
            (Test.realLt e e').Holds (lineOf s g) ↔ s'.nat "z.o" = 1) s₁ k := by
    intro R k hk hR
    rw [wp_seq, wp_setReal]
    refine ⟨by omega, ?_⟩
    simp only [RealExpr.eval, a₁, b₁]
    have h₂ : Ready I D x₀ y₀ (s₁.setReal "z.g" (0 - α / β)) :=
      h₁.setReal hO hmg (by simp) (by simp) _
    rw [wp_seq]
    refine (cut_spec hO h₂).wp (by omega) ?_
    rintro s₂ k' ⟨hn, hl, hg, ho, hor⟩ - hk'
    have n₂ : Narrows I D x₀ y₀ s (s₁.setReal "z.g" (0 - α / β)) :=
      ⟨h₂, by simp [x₁], by simp [y₁]⟩
    refine hR s₂ k' (by omega) (n₂.trans hn) (fun g => ?_) ?_ ?_ hor
    · rw [hl, hlg, l₁]
    · rw [hg]
      simp
    · rw [ho, Memory.nat_setReal, o₁]
  rw [wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · -- a negative slope
    simp only [Test.Holds, RealExpr.eval, b₁] at hb
    refine hcut (by omega) ?_
    intro s₂ k' hk n₂ l₂ g₂ o₂ hor
    rw [wp_cond]
    simp only [Test.Holds, RealExpr.eval, g₂] at hor ⊢
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · rw [wp_skip]
      refine ⟨by omega, n₂, l₂, fun g hg => ?_⟩
      have hle := hor.resolve_left (not_le.2 h)
      rw [← Test.Holds, key, neg_iff_of_neg hb, o₂]
      exact iff_of_false (not_lt.2 (hg.2.le.trans hle)) (by simp)
    · rw [wp_setNat]
      refine ⟨by omega, ⟨n₂.ready.setNat hO hmo _, n₂.left, n₂.right⟩,
        fun g => (hlo _ _ g).trans (l₂ g), fun g hg => ?_⟩
      rw [← Test.Holds, key, neg_iff_of_neg hb]
      exact iff_of_true ((not_lt.1 h).trans_lt hg.1) (by simp)
  · simp only [Test.Holds, RealExpr.eval, b₁] at hb
    rw [wp_cond]
    refine ⟨by omega, fun hb' => ?_, fun hb' => ?_⟩
    · -- a positive slope
      simp only [Test.Holds, RealExpr.eval, b₁] at hb'
      refine hcut (by omega) ?_
      intro s₂ k' hk n₂ l₂ g₂ o₂ hor
      rw [wp_cond]
      simp only [Test.Holds, RealExpr.eval, g₂] at hor ⊢
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩
      · rw [wp_setNat]
        refine ⟨by omega, ⟨n₂.ready.setNat hO hmo _, n₂.left, n₂.right⟩,
          fun g => (hlo _ _ g).trans (l₂ g), fun g hg => ?_⟩
        have hle := hor.resolve_left (not_le.2 h)
        rw [← Test.Holds, key, neg_iff_of_pos hb']
        exact iff_of_true (hg.2.trans_le hle) (by simp)
      · rw [wp_skip]
        refine ⟨by omega, n₂, l₂, fun g hg => ?_⟩
        rw [← Test.Holds, key, neg_iff_of_pos hb', o₂]
        exact iff_of_false (not_lt.2 ((not_lt.1 h).trans hg.1.le)) (by simp)
    · -- a constant difference
      simp only [Test.Holds, RealExpr.eval, b₁] at hb'
      have hβ₀ : β = 0 := le_antisymm (not_lt.1 hb') (not_lt.1 hb)
      rw [wp_cond]
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩ <;>
        simp only [Test.Holds, RealExpr.eval, a₁] at h
      · rw [wp_setNat]
        refine ⟨by omega, ⟨n₁.ready.setNat hO hmo _, n₁.left, n₁.right⟩,
          fun g => (hlo _ _ g).trans (l₁ g), fun g _ => ?_⟩
        rw [key, hβ₀, mul_zero, add_zero]
        exact iff_of_true h (by simp)
      · rw [wp_skip]
        refine ⟨by omega, n₁, l₁, fun g _ => ?_⟩
        rw [key, hβ₀, mul_zero, add_zero, o₁]
        exact iff_of_false h (by simp)

end External.Megiddo1979
