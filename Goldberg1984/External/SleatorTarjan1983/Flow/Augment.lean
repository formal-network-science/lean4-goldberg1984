module

public import Goldberg1984.External.SleatorTarjan1983.Flow.Extend

/-! # Steps 4 and 5 of the search

When the path from the source ends at the sink, the least unused capacity on it is sent through it,
and then the arcs of the path without unused capacity are deleted, at least one. In the source,
Step 5 asks for the node of least cost on the path from the source also when the source has become a
root, where the operation is not defined; the program stops the step in this case. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984 External.Dinitz1970

variable {Y : DynamicTrees} {R : Residual} {lv : ℕ → ℕ} {F : Forest} {rem : ℕ → List ℕ}
  {l : List ℕ} {s : Memory} {φ k U E : ℕ}

/-- The state while the arcs without unused capacity are deleted, with the budget `k`. An arc of
the path has no unused capacity, or an arc has been deleted, which has paid for the augmentation. -/
def Saturating (Y : DynamicTrees) (R : Residual) (lv : ℕ → ℕ) (rem : ℕ → List ℕ) (U E : ℕ)
    (s : Memory) (k : ℕ) : Prop :=
  ∃ F φ l, State Y R lv s F φ rem [] ∧ s.nat "b.run" = 1 ∧ F.IsPath R.source l ∧
    ((s.nat "b.go" = 1 ∧
      (φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 2) + E + 1 ≤ k ∨
        (φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E ≤
          k + 3 * opTime Y R + 12 ∧ ∃ x ∈ l.dropLast, F.cost x ≤ 0))) ∨
      (s.nat "b.go" = 0 ∧
        φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E + 1 ≤ k))

/-- An iteration of Step 5 of the search. -/
theorem wp_saturate (hU : 6 * opTime Y R + 60 ≤ U) (hR : R.Valid)
    (h : Saturating Y R lv rem U E s (k + 1)) (hgo : s.nat "b.go" = 1) :
    wp (saturate Y) (Saturating Y R lv rem U E) s k := by
  obtain ⟨F, φ, l, h, hrun, hl, hk⟩ := h
  simp only [hgo, true_and, one_ne_zero, false_and, or_false] at hk
  rw [Nat.mul_succ, Nat.mul_succ] at hk
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  have hin := h.input.holds
  have hs0 := hR.source_lt
  have hT : Test.Holds s ("b.arc"⟪"d.s"⟫ =ₙ 𝟎) ↔ s.natArray "b.arc" R.source = 0 := by
    simp only [Test.Holds, NatExpr.eval, hin.source]
  -- the end of the loop
  have hstop : ∀ s₁ φ₁ k₁, State Y R lv s₁ F φ₁ rem [] → s₁.nat "b.run" = 1 →
      s₁.natArray "b.arc" = s.natArray "b.arc" → s₁.natArray "b.dead" = s.natArray "b.dead" →
      (∀ x ∈ l.dropLast, 0 < F.cost x) → k + φ₁ ≤ k₁ + φ + opTime Y R + 3 →
      wp ("b.go" ≔ 𝟎) (Saturating Y R lv rem U E) s₁ k₁ := by
    intro s₁ φ₁ k₁ h₁ hrun₁ harc₁ hdead₁ hcost hk₁
    rcases hk with hk | ⟨-, x, hx, hx0⟩
    · refine wp_setNat.2 ⟨by omega, F, φ₁, l, h₁.congr (by agree) (by simp) (by simp) (by simp)
        (by simp), by simpa using hrun₁, hl, .inr ⟨by simp, ?_⟩⟩
      simp only [Memory.natArray_setNat, harc₁, hdead₁]
      rw [Nat.mul_succ]
      omega
    · exact absurd (hcost x hx) hx0.not_gt
  refine wp_cond.2 ⟨by omega, fun h0 => ?_, fun h0 => ?_⟩
  · refine hstop s φ _ h hrun rfl rfl (fun x hx => ?_) (by omega)
    exact absurd (h.inv.root _ hs0 (hT.1 h0)) (path_parent_ne_none_self hl hx)
  have hpar : F.parent R.source ≠ none := (h.inv.parent_ne_none_iff hs0).2 (mt hT.2 h0)
  simp only [wp_seq, wp_setNat, NatExpr.eval, hin.source]
  refine ⟨by omega, ?_⟩
  set s₁ := s.setNat "b.x.v" R.source with hs₁
  have hag₁ : AgreeOff flowNames s s₁ := by agree
  have hv₁ : s₁.nat "b.x.v" = R.source := by simp [hs₁]
  refine wp_op (Y.min_spec (l := l) (rep_congr h.rep hag₁) (hv₁ ▸ hs0) (hv₁ ▸ hl) (hv₁ ▸ hpar))
    (Y := Y) (by simp) (by omega)
    fun s₂ φ₂ k₂ ⟨hs₂, hc₂, l₁, l₂, hl₁₂, hle₁, hle₂⟩ ha₂ hk₂ => ?_
  have h₂ : State Y R lv s₂ F φ₂ rem [] :=
    h.op hag₁ ha₂ hs₂ (by simpa [hs₁] using h.cur) (by simpa [hs₁] using h.inv)
  obtain ⟨w, hw⟩ : ∃ w, s₂.nat "b.x.w" = w := ⟨_, rfl⟩
  rw [hw] at hc₂ hl₁₂ hle₁ hle₂
  have hwl : w ∈ l.dropLast := by rw [hl₁₂]; simp
  have hwk : w < R.k := path_lt hl h.isForest hs0 (List.mem_of_mem_dropLast hwl)
  have hwp : F.parent w ≠ none := path_parent_ne_none hl hwl
  have hw0 := h.inv.cost_nonneg hwk hwp
  have hle : ∀ x ∈ l.dropLast, F.cost w ≤ F.cost x := by
    intro x hx
    rw [hl₁₂, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    exacts [hle₁ x hx, le_rfl, (hle₂ x hx).le]
  have hnat₂ : ∀ n ∉ treeNames, n ≠ "b.x.v" → s₂.nat n = s.nat n := fun n hn hn' => by
    rw [ha₂.nat _ hn, hs₁, Memory.nat_setNat, ite_eq_right hn']
  have hrun₂ : s₂.nat "b.run" = 1 :=
    (hnat₂ _ (notMem_treeNames (by decide) (by decide)) (by decide)).trans hrun
  have hgo₂ : s₂.nat "b.go" = 1 :=
    (hnat₂ _ (notMem_treeNames (by decide) (by decide)) (by decide)).trans hgo
  have harc₂ : s₂.natArray "b.arc" = s.natArray "b.arc" := by
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  have hdead₂ : s₂.natArray "b.dead" = s.natArray "b.dead" := by
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  refine wp_cond.2 ⟨by omega, fun h1 => ?_, fun h1 => ?_⟩
  · simp only [Test.Holds, RealExpr.eval, hc₂] at h1
    exact hstop s₂ φ₂ _ h₂ hrun₂ harc₂ hdead₂ (fun x hx => h1.trans_le (hle x hx))
      (by omega)
  · simp only [Test.Holds, RealExpr.eval, hc₂, not_lt] at h1
    have hcw : F.cost w = 0 := le_antisymm h1 hw0
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ((h.inv.parent_ne_none_iff hwk).1 hwp)
    simp only [wp_seq, wp_setNat, NatExpr.eval, hw, Memory.nat_setNat, Memory.natArray_setNat,
      ite_true, harc₂, ha, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    refine ⟨by omega, by omega, ?_⟩
    set s₃ := (s₂.setNat "b.w" w).setNat "b.a" a with hs₃
    have h₃ : State Y R lv s₃ F φ₂ rem [] :=
      h₂.congr (by agree) (by simp [hs₃]) (by simp [hs₃]) (by simp [hs₃]) (by simp [hs₃])
    have harc₃ : s₃.natArray "b.arc" = s.natArray "b.arc" := by simp [hs₃, harc₂]
    have hdead₃ : s₃.natArray "b.dead" = s.natArray "b.dead" := by simp [hs₃, hdead₂]
    refine wp_record h₃ (x := w) (a := a) (by simp [hs₃]) hwk (by simp [hs₃]) (harc₃ ▸ ha)
      (by simpa [hs₃] using hc₂) (.inl hcw) (by omega)
      fun s₄ φ₄ k₄ h₄ ha₄ hnat₄ harc₄ hdead₄ hk₄ => ?_
    obtain ⟨l', hl'⟩ := h₄.isForest.path _ hs0
    refine ⟨_, φ₄, l', h₄, ?_, hl', .inl ⟨?_, .inl ?_⟩⟩
    · rw [hnat₄ _ (notMem_treeNames (by decide) (by decide))]
      simpa [hs₃] using hrun₂
    · rw [hnat₄ _ (notMem_treeNames (by decide) (by decide))]
      simpa [hs₃] using hgo₂
    · rw [harc₄, hdead₄, harc₃, hdead₃]
      have hed := edges_cut (R := R) hwk (show s.natArray "b.arc" w ≠ 0 by simp [ha])
      have hpot : potential R rem (Function.update (s.natArray "b.arc") w 0)
          (s.natArray "b.dead") + 2 + 2 ≤ potential R rem (s.natArray "b.arc")
            (s.natArray "b.dead") := by
        unfold potential
        omega
      have := Nat.mul_le_mul_left U hpot
      rw [Nat.mul_add U _ 2] at this
      omega

/-- Steps 4 and 5 of the search. -/
theorem wp_augment (hU : 6 * opTime Y R + 60 ≤ U) (h : State Y R lv s F φ rem [])
    (hrun : s.nat "b.run" = 1) (hR : R.Valid) (hl : F.IsPath R.source l)
    (ht : l.getLast? = some R.sink)
    (hk : φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E ≤
      k + opTime Y R + 7) : wp (augment Y) (Next Y R lv U E) s k := by
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  have hin := h.input.holds
  have hs0 := hR.source_lt
  obtain ⟨y, hy, -⟩ := path_exists_parent_last hl ht hR.source_ne_sink.symm
  have hpar := path_parent_ne_none_self hl hy
  have hUk := hk
  rw [Nat.mul_succ] at hUk
  simp only [augment, wp_seq, wp_setNat, NatExpr.eval, hin.source]
  refine ⟨by omega, ?_⟩
  set s₁ := s.setNat "b.x.v" R.source with hs₁
  have hag₁ : AgreeOff flowNames s s₁ := by agree
  have hv₁ : s₁.nat "b.x.v" = R.source := by simp [hs₁]
  refine wp_op (Y.min_spec (l := l) (rep_congr h.rep hag₁) (hv₁ ▸ hs0) (hv₁ ▸ hl) (hv₁ ▸ hpar))
    (Y := Y) (by simp) (by omega)
    fun s₂ φ₂ k₂ ⟨hs₂, hc₂, l₁, l₂, hl₁₂, hle₁, hle₂⟩ ha₂ hk₂ => ?_
  have h₂ : State Y R lv s₂ F φ₂ rem [] :=
    h.op hag₁ ha₂ hs₂ (by simpa [hs₁] using h.cur) (by simpa [hs₁] using h.inv)
  obtain ⟨w, hw⟩ : ∃ w, s₂.nat "b.x.w" = w := ⟨_, rfl⟩
  rw [hw] at hc₂ hl₁₂ hle₁ hle₂
  have hwl : w ∈ l.dropLast := by rw [hl₁₂]; simp
  have hwk : w < R.k := path_lt hl h.isForest hs0 (List.mem_of_mem_dropLast hwl)
  have hw0 := h.inv.cost_nonneg hwk (path_parent_ne_none hl hwl)
  have hle : ∀ x ∈ l.dropLast, F.cost w ≤ F.cost x := by
    intro x hx
    rw [hl₁₂, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    exacts [hle₁ x hx, le_rfl, (hle₂ x hx).le]
  have hrun₂ : s₂.nat "b.run" = 1 := by
    rw [ha₂.nat _ (notMem_treeNames (by decide) (by decide))]
    simpa [hs₁] using hrun
  have harc₂ : s₂.natArray "b.arc" = s.natArray "b.arc" := by
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  have hdead₂ : s₂.natArray "b.dead" = s.natArray "b.dead" := by
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  simp only [wp_seq, wp_setNat, wp_setReal, NatExpr.eval, RealExpr.eval, hc₂,
    Memory.nat_setReal, h₂.input.holds.source, zero_sub]
  refine ⟨by omega, by omega, ?_⟩
  set s₃ := (s₂.setReal "b.x.c" (-F.cost w)).setNat "b.x.v" R.source with hs₃
  have hag₃ : AgreeOff flowNames s₂ s₃ := by agree
  have hv₃ : s₃.nat "b.x.v" = R.source := by simp [hs₃]
  have hc₃ : s₃.real "b.x.c" = -F.cost w := by simp [hs₃]
  refine wp_op (Y.add_spec (l := l) (rep_congr h₂.rep hag₃) (hv₃ ▸ hs0) (hv₃ ▸ hl))
    (Y := Y) (by simp) (by omega) fun s₄ φ₄ k₄ hs₄ ha₄ hk₄ => ?_
  rw [hc₃] at hs₄
  have hinv := h₂.inv.augment hR h₂.isForest hl ht hw0 hle
  have h₄ : State Y R lv s₄ (F.add l (-F.cost w)) φ₄ rem [] :=
    h₂.op hag₃ ha₄ hs₄ (by simpa [hs₃] using h₂.cur) (by simpa [hs₃] using hinv)
  have hrun₄ : s₄.nat "b.run" = 1 := by
    rw [ha₄.nat _ (notMem_treeNames (by decide) (by decide))]
    simpa [hs₃] using hrun₂
  have harc₄ : s₄.natArray "b.arc" = s.natArray "b.arc" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), ← harc₂]
    simp [hs₃]
  have hdead₄ : s₄.natArray "b.dead" = s.natArray "b.dead" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), ← hdead₂]
    simp [hs₃]
  simp only [wp_seq, wp_setNat, NatExpr.eval]
  refine ⟨by omega, ?_⟩
  refine wp_loop (Saturating Y R lv rem U E) ⟨_, φ₄, l, h₄.congr (by agree) (by simp) (by simp)
    (by simp) (by simp), by simpa using hrun₄, path_add hl _ _, .inl ⟨by simp, .inr ⟨?_, w, hwl,
      by simp [Forest.add, hwl]⟩⟩⟩ fun s' k' hs' => ?_
  · simp only [Memory.natArray_setNat, harc₄, hdead₄]
    omega
  · have hk' : 1 ≤ k' := by
      obtain ⟨F, φ, l, -, -, -, ⟨-, hk | ⟨hk, -⟩⟩ | ⟨-, hk⟩⟩ := hs'
      · omega
      · rw [Nat.mul_succ] at hk
        omega
      · omega
    refine ⟨hk', fun hT => ?_, fun hT => ?_⟩
    · exact wp_saturate hU hR (by rwa [Nat.sub_add_cancel hk']) (by simpa using hT)
    · obtain ⟨F, φ, l, h', hrun', -, ⟨h0, -⟩ | ⟨-, hk⟩⟩ := hs'
      · exact absurd (by simpa using h0) hT
      · exact ⟨F, φ, rem, h', .inl ⟨hrun', by omega⟩⟩

end External.SleatorTarjan1983.Flow
