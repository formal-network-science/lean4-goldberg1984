module

public import Goldberg1984.External.SleatorTarjan1983.Flow.Augment
public import Goldberg1984.External.SleatorTarjan1983.Flow.Retreat

/-! # The search for a blocking flow

The steps of the algorithm of Sleator and Tarjan 1983, Section 6, put together: the preparation, the
loop of the steps, whose time the potential of the search bounds, and the record of the flow of the
arcs that are edges of the forest at the end. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984 External.Dinitz1970

variable {Y : DynamicTrees} {R : Residual} {lv : ℕ → ℕ} {F : Forest} {rem : ℕ → List ℕ}
  {f g : ℕ → ℝ} {s : Memory} {φ k U E : ℕ}

/-- Step 1 of the search, and the step that it leads to. -/
theorem wp_step (hU : 6 * opTime Y R + 60 ≤ U) (h : State Y R lv s F φ rem [])
    (hrun : s.nat "b.run" = 1) (hR : R.Valid)
    (hk : φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E ≤ k + 1) :
    wp (step Y) (Next Y R lv U E) s k := by
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  have hin := h.input.holds
  have hs0 := hR.source_lt
  obtain ⟨l, hl⟩ := h.isForest.path _ hs0
  have hUk := hk
  rw [Nat.mul_succ] at hUk
  simp only [step, wp_seq, wp_setNat, NatExpr.eval, hin.source]
  refine ⟨by omega, ?_⟩
  set s₁ := s.setNat "b.x.v" R.source with hs₁
  have hag₁ : AgreeOff flowNames s s₁ := by agree
  have hv₁ : s₁.nat "b.x.v" = R.source := by simp [hs₁]
  refine wp_op (Y.root_spec (l := l) (rep_congr h.rep hag₁) (hv₁ ▸ hs0) (hv₁ ▸ hl))
    (Y := Y) (by simp) (by omega) fun s₂ φ₂ k₂ ⟨hs₂, hx₂⟩ ha₂ hk₂ => ?_
  have h₂ : State Y R lv s₂ F φ₂ rem [] :=
    h.op hag₁ ha₂ hs₂ (by simpa [hs₁] using h.cur) (by simpa [hs₁] using h.inv)
  obtain ⟨x, hx⟩ : ∃ x, s₂.nat "b.x.w" = x := ⟨_, rfl⟩
  rw [hx] at hx₂
  have hxk : x < R.k := path_lt hl h.isForest hs0 (List.mem_of_getLast? hx₂)
  have hxroot : F.parent x = none := path_parent_last hl hx₂
  simp only [wp_seq, wp_setNat, NatExpr.eval, hx]
  refine ⟨by omega, ?_⟩
  set s₃ := s₂.setNat "b.v" x with hs₃
  have h₃ : State Y R lv s₃ F φ₂ rem [] :=
    h₂.congr (by agree) (by simp [hs₃]) (by simp [hs₃]) (by simp [hs₃]) (by simp [hs₃])
  have hrun₃ : s₃.nat "b.run" = 1 := by
    simp only [hs₃, Memory.nat_setNat, String.reduceEq, ite_false]
    rw [ha₂.nat _ (notMem_treeNames (by decide) (by decide))]
    simpa [hs₁] using hrun
  have hv₃ : s₃.nat "b.v" = x := by simp [hs₃]
  have harc₃ : s₃.natArray "b.arc" = s.natArray "b.arc" := by
    simp only [hs₃, Memory.natArray_setNat]
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  have hdead₃ : s₃.natArray "b.dead" = s.natArray "b.dead" := by
    simp only [hs₃, Memory.natArray_setNat]
    rw [ha₂.natArray _ (notMem_treeNames (by decide) (by decide)), hs₁, Memory.natArray_setNat]
  have hroot : s₃.natArray "b.arc" x = 0 := by
    by_contra h0
    exact (h₃.inv.parent_ne_none_iff hxk).2 h0 hxroot
  have hT₁ : Test.Holds s₃ ("b.v" =ₙ "d.t") ↔ x = R.sink := by
    simp only [Test.Holds, NatExpr.eval, hv₃, h₃.input.holds.sink]
  have hT₂ : Test.Holds s₃ ("b.cur"⟪"b.v"⟫ =ₙ 𝟎) ↔ rem x = [] := by
    simp only [Test.Holds, NatExpr.eval, hv₃]
    have := h₃.cur x hxk
    cases hrem : rem x with
    | nil => rw [hrem] at this; exact iff_of_true this rfl
    | cons a l =>
      rw [hrem] at this
      exact iff_of_false (by rw [this.1]; exact Nat.succ_ne_zero a) (List.cons_ne_nil a l)
  have hT₃ : Test.Holds s₃ ("b.v" =ₙ "d.s") ↔ x = R.source := by
    simp only [Test.Holds, NatExpr.eval, hv₃, h₃.input.holds.source]
  have hk₃ : ∀ k', k₂ ≤ k' + 4 → φ₂ + U * (potential R rem (s₃.natArray "b.arc")
      (s₃.natArray "b.dead") + 1) + E ≤ k' + opTime Y R + 7 := by
    intro k' hk'
    rw [harc₃, hdead₃]
    omega
  refine wp_cond.2 ⟨by omega, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hT₁] at h1
    exact wp_augment hU h₃ hrun₃ hR hl (h1 ▸ hx₂) (hk₃ _ (by omega))
  rw [hT₁] at h1
  refine wp_cond.2 ⟨by omega, fun h2 => ?_, fun h2 => ?_⟩
  · rw [hT₂] at h2
    refine wp_cond.2 ⟨by omega, fun h3 => ?_, fun h3 => ?_⟩
    · rw [hT₃] at h3
      subst h3
      refine wp_setNat.2 ⟨by omega, F, φ₂, rem, h₃.congr (by agree) (by simp) (by simp) (by simp)
        (by simp), .inr ⟨by simp, h2, by simpa using hroot, by omega⟩⟩
    · rw [hT₃] at h3
      obtain ⟨y, -, hy⟩ := path_exists_parent_last hl hx₂ h3
      exact wp_retreat hU h₃ hrun₃ hv₃ hxk hR hroot h2 h1
        (h₃.inv.dead_parent h.isForest rfl hy) (hk₃ _ (by omega))
  · rw [hT₂] at h2
    exact wp_extend hU h₃ hrun₃ hv₃ hxk hR hroot h2 (hk₃ _ (by omega))

/-! ### The preparation -/

theorem clearFlow_spec (hin : HoldsResidual s R) :
    Within clearFlow s (3 * R.A + 2) fun s' => AgreeOff flowNames s s' ∧
      ∀ a < R.A, s'.realArray "b.f" a = 0 := by
  refine (Within.forLt (c := 1) (fun j s' => AgreeOff flowNames s s' ∧
    ∀ a < j, s'.realArray "b.f" a = 0) (by decide) hin.arcs ⟨by agree, by simp⟩ ?_).mono le_rfl
    fun s' h => h.1
  rintro j s₁ - hi hn ⟨hag, hf⟩
  refine Within.of_wp (wp_setRealArray.2 ⟨le_rfl, by simpa using hi, by simpa using hn, by agree,
    fun a ha => ?_⟩)
  simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true, NatExpr.eval, hi,
    RealExpr.eval]
  by_cases haj : a = j
  · rw [haj, Function.update_self]
  · rw [Function.update_of_ne haj]
    exact hf a (by omega)

theorem clearNodes_spec (hin : HoldsResidual s R) :
    Within clearNodes s (5 * R.k + 2) fun s' => AgreeOff flowNames s s' ∧
      s'.realArray "b.f" = s.realArray "b.f" ∧ ∀ x < R.k, s'.natArray "b.arc" x = 0 ∧
        s'.natArray "b.dead" x = 0 ∧ s'.natArray "b.cur" x = s.natArray "d.first" x := by
  refine (Within.forLt (c := 3) (fun j s' => AgreeOff flowNames s s' ∧
    s'.realArray "b.f" = s.realArray "b.f" ∧ ∀ x < j, s'.natArray "b.arc" x = 0 ∧
      s'.natArray "b.dead" x = 0 ∧ s'.natArray "b.cur" x = s.natArray "d.first" x) (by decide)
    hin.nodes ⟨by agree, by simp, by simp⟩ ?_).mono le_rfl fun s' h => h.1
  rintro j s₁ - hi hn ⟨hag, hf, hx⟩
  have hfirst : s₁.natArray "d.first" = s.natArray "d.first" :=
    hag.natArray _ fun h' => notMem_named (by decide) (flowNames_subset h')
  refine Within.of_wp ?_
  simp only [wp_seq, wp_setNatArray, NatExpr.eval, hi, Memory.nat_setNatArray]
  refine ⟨by omega, by omega, by omega, trivial, hn, by agree, by simpa using hf, fun x hxj => ?_⟩
  simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, String.reduceEq, ite_true,
    ite_false, hfirst]
  by_cases hxj' : x = j
  · simp [hxj']
  · simp only [Function.update_of_ne hxj']
    exact hx x (by omega)

/-- The search starts with the potential `6 (k + A)` and that of the trees. -/
theorem wp_prepare (hR : R.Valid) (h : Input R lv s)
    (hk : 3 * R.A + 5 * R.k + Y.C * (R.k + 1) + 6 + U * (6 * (R.k + R.A) + 1) + E ≤ k) :
    wp (prepare Y ;; "b.run" ≔ 𝟏) (Next Y R lv U E) s k := by
  have hin := h.holds
  simp only [prepare, wp_seq]
  refine (clearFlow_spec hin).wp (by omega) fun s₁ k₁ ⟨hag₁, hf₁⟩ _ hk₁ => ?_
  have hin₁ := h.congr (hag₁.mono flowNames_subset)
  rw [wp_seq]
  refine (clearNodes_spec hin₁.holds).wp (by omega) fun s₂ k₂ ⟨hag₂, hf₂, hx₂⟩ _ hk₂ => ?_
  have hin₂ := hin₁.congr (hag₂.mono flowNames_subset)
  rw [wp_seq]
  refine wp_setNat.2 ⟨by omega, ?_⟩
  simp only [NatExpr.eval, hin₂.holds.nodes]
  set s₃ := s₂.setNat "b.x.k" R.k with hs₃
  have hin₃ : Input R lv s₃ := hin₂.congr (AgreeOff.mono (by agree) flowNames_subset)
  have hk₃ : s₃.nat "b.x.k" = R.k := by simp [hs₃]
  obtain ⟨t, q, s₄, φ, hr, ht, hrep⟩ := Y.init_spec s₃
  rw [hk₃] at ht hrep
  have ha₄ : AgreeOff treeNames s₃ s₄ := (Y.writesIn Y.init (by simp)).agreeOff hr
  refine ⟨t, q, s₄, hr, by omega, wp_setNat.2 ⟨by omega, ?_⟩⟩
  have hin₄ : Input R lv s₄ := hin₃.congr (ha₄.mono treeNames_subset)
  choose! rem hnd hmem hlist using hin₁.holds.lists
  have harc₄ : s₄.natArray "b.arc" = s₂.natArray "b.arc" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), hs₃, Memory.natArray_setNat]
  have hdead₄ : s₄.natArray "b.dead" = s₂.natArray "b.dead" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), hs₃, Memory.natArray_setNat]
  have hcur₄ : s₄.natArray "b.cur" = s₂.natArray "b.cur" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), hs₃, Memory.natArray_setNat]
  have hnext₄ : s₄.natArray "d.next" = s₁.natArray "d.next" := by
    rw [ha₄.natArray _ (notMem_treeNames (by decide) (by decide)), hs₃, Memory.natArray_setNat,
      hag₂.natArray _ fun h' => notMem_named (by decide) (flowNames_subset h')]
  have hf₄ : s₄.realArray "b.f" = s₁.realArray "b.f" := by
    rw [ha₄.realArray _ (notMem_treeNames (by decide) (by decide)), hs₃, Memory.realArray_setNat,
      hf₂]
  have h₄ : State Y R lv s₄ ⟨fun _ => none, fun _ => 0⟩ φ rem [] := by
    refine ⟨hin₄, hrep _ fun _ => rfl, fun x hx => ?_, .start hR (fun _ => rfl) (fun x hx => ?_)
      (fun x hx => ?_) (fun a ha => ?_) fun x hx => ⟨hnd x hx, hmem x hx⟩⟩
    · rw [hcur₄, hnext₄, (hx₂ x hx).2.2]
      exact hlist x hx
    · rw [harc₄, (hx₂ x hx).1]
    · rw [hdead₄, (hx₂ x hx).2.1]
    · rw [hf₄, hf₁ a ha]
  refine ⟨_, φ, rem, h₄.congr (by agree) (by simp) (by simp) (by simp) (by simp),
    .inl ⟨by simp, ?_⟩⟩
  have := Nat.mul_le_mul_left U (Nat.succ_le_succ (potential_le (R := R) (rem := rem)
    (arc := (s₄.setNat "b.run" (NatExpr.eval s₄ 𝟏)).natArray "b.arc")
    (dead := (s₄.setNat "b.run" (NatExpr.eval s₄ 𝟏)).natArray "b.dead")))
  simp only [Nat.succ_eq_add_one] at this
  omega

/-! ### The flow at the end -/

theorem isBlockingFlow_congr (h : R.IsBlockingFlow lv f) (hfg : ∀ a < R.A, g a = f a) :
    R.IsBlockingFlow lv g := by
  have h1 := IsFlow.congr ⟨h.nonneg, h.le, h.layered, h.conservation⟩ hfg
  refine ⟨h1.nonneg, h1.le, h1.layered, h1.conservation, fun hp => h.blocking ?_⟩
  refine Relation.ReflTransGen.mono ?_ _ _ hp
  rintro x y ⟨a, ha, h2, h3, h4⟩
  exact ⟨a, ha, h2, h3, hfg a ha.1 ▸ h4⟩

/-- The flow of the arcs of the forest is recorded. -/
theorem wp_finish (hR : R.Valid) (h : State Y R lv s F φ rem [])
    (hk : φ + (opTime Y R + 7) * R.k + 2 ≤ k) :
    wp (finish Y) (fun s' _ => ∀ a < R.A, s'.realArray "b.f" a =
      flowOf R F (s.natArray "b.arc") (s.realArray "b.f") a) s k := by
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  refine wp_forLt (fun j s' k' => ∃ φ', Input R lv s' ∧ Y.Rep R.k s' F φ' ∧
    s'.natArray "b.arc" = s.natArray "b.arc" ∧
    (∀ a < R.A, s.natArray "b.arc" (R.tail a) ≠ a + 1 ∨ R.tail a < j →
      s'.realArray "b.f" a = flowOf R F (s.natArray "b.arc") (s.realArray "b.f") a) ∧
    φ' + (opTime Y R + 7) * (R.k - j) + 1 ≤ k') (by decide) h.input.holds.nodes
    ⟨by omega, φ, h.input.congr (AgreeOff.mono (S := flowNames) (by agree) flowNames_subset),
      rep_congr h.rep (by agree), by simp, fun a ha ha' => ?_, by rw [Nat.sub_zero]; omega⟩ ?_
    fun s' k' _ _ ⟨φ', _, _, _, hf, hk'⟩ => ⟨by omega, fun a ha => hf a ha (.inr (hR.tail_lt a ha))⟩
  · rw [flowOf, ite_eq_right (ha'.resolve_right (Nat.not_lt_zero _)), Memory.realArray_setNat]
  rintro j s₁ k₁ hj hi hn ⟨φ₁, hin₁, hrep₁, harc₁, hf₁, hk₁⟩
  obtain ⟨d, hd⟩ : ∃ d, R.k - j = d + 1 := ⟨R.k - j - 1, by omega⟩
  have hd' : R.k - (j + 1) = d := by omega
  rw [hd, Nat.mul_succ] at hk₁
  refine ⟨by omega, wp_cond.2 ⟨by omega, fun hT => ?_, fun hT => ?_⟩⟩
  · simp only [Test.Holds, NatExpr.eval, hi, harc₁] at hT
    refine wp_skip.2 ⟨by omega, hi, hn, by omega, φ₁,
      hin₁.congr (AgreeOff.mono (S := flowNames) (by agree) flowNames_subset),
      rep_congr hrep₁ (by agree), by simpa using harc₁, fun a ha ha' => ?_, by rw [hd']; omega⟩
    rw [Memory.realArray_setNat]
    refine hf₁ a ha (ha'.elim .inl fun h' => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
    · exact .inr h'
    · exact .inl (by rw [h', hT]; exact (Nat.succ_ne_zero a).symm)
  · simp only [Test.Holds, NatExpr.eval, hi, harc₁] at hT
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hT
    obtain ⟨hlay, hta, hpar⟩ := h.inv.child j hj a ha
    simp only [wp_seq, wp_setNat, NatExpr.eval, hi, harc₁, ha, Nat.succ_eq_add_one,
      Nat.add_sub_cancel, Memory.nat_setNat, String.reduceEq, ite_false]
    refine ⟨by omega, by omega, ?_⟩
    set s₂ := (s₁.setNat "b.a" a).setNat "b.x.v" j with hs₂
    have hag₂ : AgreeOff flowNames s₁ s₂ := by agree
    have hv₂ : s₂.nat "b.x.v" = j := by simp [hs₂]
    refine wp_op (Y.cost_spec (rep_congr hrep₁ hag₂) (hv₂ ▸ hj) (by rw [hv₂, hpar]; simp)) (Y := Y)
      (by simp) (by omega) fun s₃ φ₃ k₃ ⟨hs₃, hc₃⟩ ha₃ hk₃ => ?_
    rw [hv₂] at hc₃
    have hin₃ : Input R lv s₃ :=
      (hin₁.congr (hag₂.mono flowNames_subset)).congr (ha₃.mono treeNames_subset)
    have hnat₃ : ∀ n ∉ treeNames, s₃.nat n = s₂.nat n := fun n hn => ha₃.nat _ hn
    have ha₃' : s₃.nat "b.a" = a := by
      rw [hnat₃ _ (notMem_treeNames (by decide) (by decide))]
      simp [hs₂]
    refine wp_setRealArray.2 ⟨by omega, ?_, hin₃.holds.nodes, by omega, φ₃,
      hin₃.congr (AgreeOff.mono (S := flowNames) (by agree) flowNames_subset),
      rep_congr hs₃ (by agree), ?_, fun b hb hb' => ?_, by rw [hd']; omega⟩
    · rw [Memory.nat_setRealArray, hnat₃ _ (notMem_treeNames (by decide) (by decide))]
      simpa [hs₂] using hi
    · rw [Memory.natArray_setNat, Memory.natArray_setRealArray,
        ha₃.natArray _ (notMem_treeNames (by decide) (by decide)), hs₂, Memory.natArray_setNat,
        Memory.natArray_setNat, harc₁]
    · simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true, NatExpr.eval,
        RealExpr.eval, ha₃', hc₃, hin₃.holds.r a hlay.1]
      by_cases hba : b = a
      · subst hba
        rw [Function.update_self, flowOf, hta, ite_eq_left ha]
      · rw [Function.update_of_ne hba, ha₃.realArray _ (notMem_treeNames (by decide) (by decide)),
          hs₂, Memory.realArray_setNat, Memory.realArray_setNat]
        refine hf₁ b hb (hb'.elim .inl fun h' => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
        · exact .inr h'
        · refine .inl fun h'' => hba ?_
          rw [h', ha] at h''
          exact (Nat.succ_injective h'').symm

/-- The program finds a blocking flow, in the time of `O(k + A)` operations on the trees. -/
theorem blockingFlow_spec (hR : R.Valid) (h : Input R lv s) :
    Within (blockingFlow Y) s (3 * R.A + 5 * R.k + Y.C * (R.k + 1) + 6 +
      (6 * opTime Y R + 60) * (6 * (R.k + R.A) + 1) + ((opTime Y R + 7) * R.k + 3)) fun s' =>
        R.IsBlockingFlow lv (s'.realArray "b.f") := by
  refine Within.of_wp ?_
  have hsplit : ∀ {Q s k}, wp (prepare Y ;; "b.run" ≔ 𝟏) (wp (.loop ("b.run" =ₙ 𝟏) (step Y) ;;
      finish Y) Q) s k → wp (blockingFlow Y) Q s k := by
    intro Q s k hw
    simpa only [blockingFlow, wp_seq, wp_seq_eq] using hw
  refine hsplit (wp_mono (wp_prepare (U := 6 * opTime Y R + 60)
    (E := (opTime Y R + 7) * R.k + 3) hR h le_rfl) fun s₁ k₁ _ h₁ => ?_)
  rw [wp_seq]
  refine wp_loop (Next Y R lv (6 * opTime Y R + 60) ((opTime Y R + 7) * R.k + 3)) h₁
    fun s₂ k₂ ⟨F, φ, rem, h₂, hk₂⟩ => ?_
  rcases hk₂ with ⟨hrun, hk⟩ | ⟨hrun, hrem, hroot, hk⟩
  · have hk' : 1 ≤ k₂ := by omega
    refine ⟨hk', fun _ => wp_step le_rfl h₂ hrun hR (by rwa [Nat.sub_add_cancel hk']), fun hT => ?_⟩
    exact absurd (by simpa using hrun) hT
  · refine ⟨by omega, fun hT => absurd hT (by simp [hrun]), fun _ => ?_⟩
    refine wp_mono (wp_finish hR h₂ (by omega)) fun s₃ k₃ _ hf => ?_
    exact isBlockingFlow_congr (h₂.inv.isBlockingFlow hR hrem hroot) hf

end External.SleatorTarjan1983.Flow
