module

public import Goldberg1984.External.SleatorTarjan1983.Flow.Potential
public import Goldberg1984.External.SleatorTarjan1983.Flow.State

/-! # Steps 2 and 3 of the search

Step 2 examines the next arc out of the end of the path from the source, and extends the path by it
when it leads on. Step 3 deletes the arcs into a node from which no path leads to the sink. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984 External.Dinitz1970

variable {Y : DynamicTrees} {R : Residual} {lv : ℕ → ℕ} {F : Forest} {rem : ℕ → List ℕ}
  {pend l : List ℕ} {s : Memory} {φ x a k U E : ℕ}

/-- The state between two steps of the search, with the budget `k`. While `b.run = 1`, the potential
of the search times `U` pays for the steps to come, and `E` for what follows them. When `b.run = 0`,
the source has no edge and no arc left to examine. -/
def Next (Y : DynamicTrees) (R : Residual) (lv : ℕ → ℕ) (U E : ℕ) (s : Memory) (k : ℕ) : Prop :=
  ∃ F φ rem, State Y R lv s F φ rem [] ∧
    ((s.nat "b.run" = 1 ∧ φ + U * (potential R rem (s.natArray "b.arc")
        (s.natArray "b.dead") + 1) + E ≤ k) ∨
      (s.nat "b.run" = 0 ∧ rem R.source = [] ∧ s.natArray "b.arc" R.source = 0 ∧ φ + E ≤ k))

/-- Step 2 of the search. -/
theorem wp_extend (hU : 6 * opTime Y R + 60 ≤ U) (h : State Y R lv s F φ rem [])
    (hrun : s.nat "b.run" = 1) (hv : s.nat "b.v" = x) (hx : x < R.k) (hR : R.Valid)
    (hroot : s.natArray "b.arc" x = 0) (hrem : rem x ≠ [])
    (hk : φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E ≤
      k + opTime Y R + 7) : wp (extend Y) (Next Y R lv U E) s k := by
  obtain ⟨a, l, hrem⟩ := List.exists_cons_of_ne_nil hrem
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  have hin := h.input.holds
  obtain ⟨haA, hax, -, -⟩ := h.inv.mem x hx a (hrem ▸ List.mem_cons_self)
  have hnd := h.inv.nodup x hx
  rw [hrem, List.nodup_cons] at hnd
  have hcur := h.cur x hx
  rw [hrem] at hcur
  obtain ⟨hcx, hnext⟩ := hcur
  have hw : R.head a < R.k := hR.head_lt a haA
  have hun := unexamined_update (R := R) hrem haA hax hnd.1
  rw [Nat.mul_succ] at hk
  set arc := s.natArray "b.arc" with harc
  set dead := s.natArray "b.dead" with hdead
  simp only [extend, wp_seq, wp_setNat, wp_setNatArray, NatExpr.eval, hv, hcx,
    Nat.add_sub_cancel, Memory.nat_setNat, Memory.natArray_setNat, Memory.nat_setNatArray,
    Memory.natArray_setNatArray, ite_true, hin.head a haA, ite_false, String.reduceEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₁ := ((s.setNat "b.a" a).setNatArray "b.cur" x (s.natArray "d.next" a)).setNat "b.w"
    (R.head a) with hs₁
  have hag : AgreeOff flowNames s s₁ := by agree
  have hcur₁ : s₁.natArray "b.cur" =
      Function.update (s.natArray "b.cur") x (s.natArray "d.next" a) := by simp [hs₁]
  have hrun₁ : s₁.nat "b.run" = 1 := by simpa [hs₁] using hrun
  have harc₁ : s₁.natArray "b.arc" = arc := by simp [hs₁, harc]
  have hdead₁ : s₁.natArray "b.dead" = dead := by simp [hs₁, hdead]
  have hf₁ : s₁.realArray "b.f" = s.realArray "b.f" := by simp [hs₁]
  have hv₁ : s₁.nat "b.v" = x := by simpa [hs₁] using hv
  have hw₁ : s₁.nat "b.w" = R.head a := by simp [hs₁]
  have ha₁ : s₁.nat "b.a" = a := by simp [hs₁]
  have hlist : ∀ y < R.k, IsLinkedList (s.natArray "d.next") (s₁.natArray "b.cur" y)
      (Function.update rem x l y) := by
    intro y hy
    rw [hcur₁]
    by_cases hyx : y = x
    · subst hyx
      simpa using hnext
    · simpa [Function.update_of_ne hyx] using h.cur y hy
  have hin₁ : Input R lv s₁ := h.input.congr (hag.mono flowNames_subset)
  -- the arc is left
  have hskip : ¬ R.IsLayered lv a ∨ dead (R.head a) ≠ 0 → ∀ k', 1 ≤ k' → k ≤ k' + 8 →
      wp .skip (Next Y R lv U E) s₁ k' := by
    intro hs k' hk1 hk'
    have hst := h.change (rem' := Function.update rem x l) (pend' := []) hag hlist (by
      rw [harc₁, hdead₁, hf₁]
      exact h.inv.skip hx hrem hs)
    refine wp_skip.2 ⟨hk1, F, φ, _, hst, .inl ⟨hrun₁, ?_⟩⟩
    rw [harc₁, hdead₁]
    have hpot : potential R (Function.update rem x l) arc dead + 1 ≤ potential R rem arc dead := by
      unfold potential
      omega
    have := Nat.mul_le_mul_left U hpot
    omega
  have hrs : s₁.realArray "d.r" a = R.r a := hin₁.holds.r a haA
  have hT₁ : Test.Holds s₁ (.zero <ᵣ "d.r"⟪"b.a"⟫ᵣ) ↔ 0 < R.r a := by
    simp only [Test.Holds, RealExpr.eval, NatExpr.eval, ha₁, hrs]
  have hT₂ : Test.Holds s₁ ("d.lv"⟪"b.w"⟫ =ₙ .succ "d.lv"⟪"b.v"⟫) ↔
      lv (R.head a) = lv (R.tail a) + 1 := by
    simp only [Test.Holds, NatExpr.eval, hw₁, hv₁, hin₁.level _ hw, hin₁.level _ hx, hax]
  have hT₃ : Test.Holds s₁ ("d.lv"⟪"b.v"⟫ <ₙ "d.lv"⟪"d.t"⟫) ↔ lv (R.tail a) < lv R.sink := by
    simp only [Test.Holds, NatExpr.eval, hv₁, hin₁.level _ hx, hin₁.holds.sink,
      hin₁.level _ hR.sink_lt, hax]
  have hT₄ : Test.Holds s₁ ("b.dead"⟪"b.w"⟫ =ₙ 𝟎) ↔ dead (R.head a) = 0 := by
    simp only [Test.Holds, NatExpr.eval, hw₁, hdead₁]
  refine wp_cond.2 ⟨by omega, fun h1 => ?_, fun h1 => hskip (.inl fun h' => h1 (hT₁.2 h'.2.1)) _
    (by omega) (by omega)⟩
  refine wp_cond.2 ⟨by omega, fun h2 => ?_, fun h2 =>
    hskip (.inl fun h' => h2 (hT₂.2 h'.2.2.1)) _ (by omega) (by omega)⟩
  refine wp_cond.2 ⟨by omega, fun h3 => ?_, fun h3 =>
    hskip (.inl fun h' => h3 (hT₃.2 h'.2.2.2)) _ (by omega) (by omega)⟩
  refine wp_cond.2 ⟨by omega, fun h4 => ?_, fun h4 =>
    hskip (.inr fun h' => h4 (hT₄.2 h')) _ (by omega) (by omega)⟩
  rw [hT₁] at h1
  rw [hT₂] at h2
  rw [hT₃] at h3
  rw [hT₄] at h4
  have hlay : R.IsLayered lv a := ⟨haA, h1, h2, h3⟩
  -- the arc is joined to the path
  simp only [wp_seq, wp_setNat, wp_setNatArray, wp_setReal, NatExpr.eval, RealExpr.eval, hv₁, ha₁,
    hw₁, hrs, Memory.nat_setNat, Memory.nat_setNatArray, Memory.realArray_setNat,
    Memory.realArray_setNatArray, ite_false, String.reduceEq]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  set s₂ := (((s₁.setNatArray "b.arc" x (a + 1)).setNat "b.x.v" x).setNat "b.x.w"
    (R.head a)).setReal "b.x.c" (R.r a) with hs₂
  have hag₂ : AgreeOff flowNames s s₂ := by agree
  have hv₂ : s₂.nat "b.x.v" = x := by simp [hs₂]
  have hw₂ : s₂.nat "b.x.w" = R.head a := by simp [hs₂]
  have hc₂ : s₂.real "b.x.c" = R.r a := by simp [hs₂]
  have hrun₂ : s₂.nat "b.run" = 1 := by simpa [hs₂] using hrun₁
  have harc₂ : s₂.natArray "b.arc" = Function.update arc x (a + 1) := by simp [hs₂, harc₁]
  have hdead₂ : s₂.natArray "b.dead" = dead := by simp [hs₂, hdead₁]
  have hf₂ : s₂.realArray "b.f" = s.realArray "b.f" := by simp [hs₂, hf₁]
  have hcur₂ : s₂.natArray "b.cur" = s₁.natArray "b.cur" := by simp [hs₂]
  obtain ⟨p, hp⟩ := h.isForest.path (R.head a) hw
  have hxp : x ∉ p := fun hxp => by
    have := path_level_le (h.inv.level h.isForest) hp hxp
    rw [← hax] at this
    omega
  refine wp_op (Y.link_spec (l := p) (rep_congr h.rep hag₂) (hv₂ ▸ hx) (hw₂ ▸ hw)
    (hv₂ ▸ h.inv.root x hx hroot) (hw₂ ▸ hp) (hv₂ ▸ hxp)) (Y := Y) (by simp)
    (by omega) fun s' φ' k' hs' ha' hk' => ?_
  rw [hv₂, hw₂, hc₂] at hs'
  have harc' : s'.natArray "b.arc" = Function.update arc x (a + 1) := by
    rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)), harc₂]
  have hdead' : s'.natArray "b.dead" = dead := by
    rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)), hdead₂]
  refine ⟨_, φ', Function.update rem x l, h.op hag₂ ha' hs' (hcur₂ ▸ hlist) ?_, .inl ⟨?_, ?_⟩⟩
  · rw [harc₂, hdead₂, hf₂]
    exact h.inv.link hx hrem hroot hlay h4
  · rw [ha'.nat _ (notMem_treeNames (by decide) (by decide)), hrun₂]
  · rw [harc', hdead']
    have hed := edges_link (R := R) (arc := arc) (x := x) (a := a)
    have hpot : potential R (Function.update rem x l) (Function.update arc x (a + 1)) dead + 1 ≤
        potential R rem arc dead := by
      unfold potential
      omega
    have := Nat.mul_le_mul_left U hpot
    omega

end External.SleatorTarjan1983.Flow
