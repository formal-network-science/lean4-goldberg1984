module

public import Goldberg1984.External.SleatorTarjan1983.Flow.Extend

/-! # Step 3 of the search

When no arc is left at the end of the path from the source, no path leads from this node to the
sink. The node dies: the arcs into it are deleted, and those that are edges of the forest are cut.
They are the reverses of the arcs out of the node, in the list of the network. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984 External.Dinitz1970

variable {Y : DynamicTrees} {R : Residual} {lv : ℕ → ℕ} {F : Forest} {rem : ℕ → List ℕ}
  {pend l : List ℕ} {s : Memory} {φ x a k U E : ℕ}

/-- The state while the arcs into the dead node `x` are deleted, with the budget `k`: `b.p` is the
beginning of the list of the reverses of the arcs that are left. -/
def Deleting (Y : DynamicTrees) (R : Residual) (lv : ℕ → ℕ) (rem : ℕ → List ℕ) (U E x : ℕ)
    (s : Memory) (k : ℕ) : Prop :=
  ∃ F φ pend, State Y R lv s F φ rem pend ∧ s.nat "b.run" = 1 ∧
    IsLinkedList (s.natArray "d.next") (s.nat "b.p") pend ∧
    (∀ a ∈ pend, a < R.A ∧ R.tail a = x) ∧ s.natArray "b.dead" x ≠ 0 ∧
    φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1 + pend.length) + E + 1 ≤
      k

/-- The deletion of an arc into the dead node. -/
theorem wp_deleteArc (hU : 6 * opTime Y R + 60 ≤ U) (hR : R.Valid)
    (h : Deleting Y R lv rem U E x s (k + 1)) (hp : 0 < s.nat "b.p") :
    wp (deleteArc Y) (Deleting Y R lv rem U E x) s k := by
  obtain ⟨F, φ, pend, h, hrun, hlist, hmem, hdx, hk⟩ := h
  obtain _ | ⟨b, l⟩ := pend
  · exact absurd hlist hp.ne'
  obtain ⟨hpb, hnext⟩ := hlist
  obtain ⟨hbA, hbx⟩ := hmem b List.mem_cons_self
  have hop : opTime Y R = Y.C * (Nat.log 2 R.k + 1) := rfl
  have hin := h.input.holds
  have hw : R.head b < R.k := hR.head_lt b hbA
  rw [List.length_cons, ← Nat.add_assoc, Nat.mul_succ] at hk
  set arc := s.natArray "b.arc" with harc
  set dead := s.natArray "b.dead" with hdead
  simp only [deleteArc, wp_seq, wp_setNat, NatExpr.eval, hpb, Nat.add_sub_cancel,
    Memory.nat_setNat, Memory.natArray_setNat, ite_true, hin.head b hbA, hin.rev b hbA, ite_false,
    String.reduceEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₁ := ((s.setNat "b.p" b).setNat "b.a" (R.rev b)).setNat "b.w" (R.head b) with hs₁
  have hag : AgreeOff flowNames s s₁ := by agree
  have hp₁ : s₁.nat "b.p" = b := by simp [hs₁]
  have ha₁ : s₁.nat "b.a" = R.rev b := by simp [hs₁]
  have hw₁ : s₁.nat "b.w" = R.head b := by simp [hs₁]
  have hrun₁ : s₁.nat "b.run" = 1 := by simpa [hs₁] using hrun
  have harc₁ : s₁.natArray "b.arc" = arc := by simp [hs₁, harc]
  have hdead₁ : s₁.natArray "b.dead" = dead := by simp [hs₁, hdead]
  have hnext₁ : s₁.natArray "d.next" = s.natArray "d.next" := by simp [hs₁]
  have h₁ : State Y R lv s₁ F φ rem (b :: l) :=
    h.congr hag (by simp [hs₁]) (by simp [hs₁]) (by simp [hs₁]) (by simp [hs₁])
  -- the end of the iteration
  have hend : ∀ s₂ F' φ' k', State Y R lv s₂ F' φ' rem (b :: l) → s₂.nat "b.run" = 1 →
      s₂.nat "b.p" = b → s₂.natArray "d.next" = s.natArray "d.next" →
      s₂.natArray "b.arc" (R.head b) ≠ R.rev b + 1 → s₂.natArray "b.dead" = dead →
      edges R (s₂.natArray "b.arc") ≤ edges R arc → k + φ' ≤ k' + φ + 2 * opTime Y R + 8 →
      wp ("b.p" ≔ "d.next"⟪"b.p"⟫) (Deleting Y R lv rem U E x) s₂ k' := by
    intro s₂ F' φ' k' h₂ hrun₂ hp₂ hnext₂ harc₂ hdead₂ hed hk'
    have hpot : potential R rem (s₂.natArray "b.arc") dead + 1 + l.length ≤
        potential R rem arc dead + 1 + l.length := by
      unfold potential
      omega
    have := Nat.mul_le_mul_left U hpot
    have h₃ : State Y R lv s₂ F' φ' rem l :=
      { h₂ with inv := h₂.inv.pend_tail hR hbA rfl harc₂ }
    refine wp_setNat.2 ⟨by omega, F', φ', l, h₃.congr ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · agree
    · simp
    · simp
    · simp
    · simp
    · simpa using hrun₂
    · simpa [hp₂, hnext₂] using hnext
    · exact fun a ha => hmem a (List.mem_cons_of_mem _ ha)
    · simpa [hdead₂] using hdx
    · simp only [Memory.natArray_setNat, hdead₂]
      omega
  refine wp_cond.2 ⟨by omega, fun hT => ?_, fun hT => wp_skip.2 ⟨by omega, ?_⟩⟩
  · simp only [Test.Holds, NatExpr.eval, hw₁, ha₁, harc₁] at hT
    simp only [wp_seq, wp_setNat, NatExpr.eval, hw₁]
    refine ⟨by omega, ?_⟩
    set s₂ := s₁.setNat "b.x.v" (R.head b) with hs₂
    have hag₂ : AgreeOff flowNames s₁ s₂ := by agree
    have hv₂ : s₂.nat "b.x.v" = R.head b := by simp [hs₂]
    have hpar : F.parent (R.head b) ≠ none := (h.inv.parent_ne_none_iff hw).2 (by simp [← harc, hT])
    refine wp_op (Y.cost_spec (rep_congr h₁.rep hag₂) (hv₂ ▸ hw) (hv₂ ▸ hpar)) (Y := Y) (by simp)
      (by omega) fun s₃ φ₃ k₃ ⟨hs₃, hc₃⟩ ha₃ hk₃ => ?_
    rw [hv₂] at hc₃
    have hinv₂ : SearchInv R lv F rem (s₂.natArray "b.arc") (s₂.natArray "b.dead")
        (s₂.realArray "b.f") (b :: l) := by
      simpa [hs₂] using h₁.inv
    have h₃ : State Y R lv s₃ F φ₃ rem (b :: l) :=
      h₁.op hag₂ ha₃ hs₃ (by simpa [hs₂] using h₁.cur) hinv₂
    have harc₃ : s₃.natArray "b.arc" = arc := by
      rw [ha₃.natArray _ (notMem_treeNames (by decide) (by decide)), hs₂, Memory.natArray_setNat,
        harc₁]
    have hdead₃ : s₃.natArray "b.dead" = dead := by
      rw [ha₃.natArray _ (notMem_treeNames (by decide) (by decide)), hs₂, Memory.natArray_setNat,
        hdead₁]
    have hnat₃ : ∀ n ∉ treeNames, n ≠ "b.x.v" → s₃.nat n = s₁.nat n := fun n hn hn' => by
      rw [ha₃.nat _ hn, hs₂, Memory.nat_setNat, ite_eq_right hn']
    refine wp_record h₃ (x := R.head b) (a := R.rev b)
      ((hnat₃ _ (notMem_treeNames (by decide) (by decide)) (by decide)).trans hw₁) hw
      ((hnat₃ _ (notMem_treeNames (by decide) (by decide)) (by decide)).trans ha₁)
      (harc₃ ▸ hT) hc₃ (.inr ?_) (by omega)
      fun s₄ φ₄ k₄ h₄ ha₄ hnat₄ harc₄ hdead₄ hk₄ => ?_
    · rwa [hdead₃, hR.head_rev b hbA, hbx]
    · refine hend s₄ _ φ₄ k₄ h₄ ?_ ?_ ?_ ?_ (hdead₄.trans hdead₃) ?_
        (by omega)
      · rw [hnat₄ _ (notMem_treeNames (by decide) (by decide)),
          hnat₃ _ (notMem_treeNames (by decide) (by decide)) (by decide), hrun₁]
      · rw [hnat₄ _ (notMem_treeNames (by decide) (by decide)),
          hnat₃ _ (notMem_treeNames (by decide) (by decide)) (by decide), hp₁]
      · rw [ha₄.natArray _ (notMem_named (by decide)),
          ha₃.natArray _ (notMem_treeNames (by decide) (by decide)), hs₂, Memory.natArray_setNat,
          hnext₁]
      · rw [harc₄, Function.update_self]
        exact (Nat.succ_ne_zero _).symm
      · rw [harc₄, harc₃]
        have := edges_cut (R := R) hw (show arc (R.head b) ≠ 0 by simp [hT])
        omega
  · refine hend s₁ F φ _ h₁ hrun₁ hp₁ hnext₁ ?_ hdead₁ (by rw [harc₁]) (by omega)
    simpa only [Test.Holds, NatExpr.eval, hw₁, ha₁] using hT

/-- Step 3 of the search. -/
theorem wp_retreat (hU : 6 * opTime Y R + 60 ≤ U) (h : State Y R lv s F φ rem [])
    (hrun : s.nat "b.run" = 1) (hv : s.nat "b.v" = x) (hx : x < R.k) (hR : R.Valid)
    (hroot : s.natArray "b.arc" x = 0) (hrem : rem x = []) (hxt : x ≠ R.sink)
    (hd : s.natArray "b.dead" x = 0)
    (hk : φ + U * (potential R rem (s.natArray "b.arc") (s.natArray "b.dead") + 1) + E ≤
      k + opTime Y R + 7) : wp (retreat Y) (Next Y R lv U E) s k := by
  have hin := h.input.holds
  obtain ⟨l, hnd, hmem, hl⟩ := hin.lists x hx
  rw [Nat.mul_succ] at hk
  have hal := alive_die (R := R) hx hd hnd fun a ha => (hmem a).1 ha
  simp only [retreat, wp_seq, wp_setNat, wp_setNatArray, NatExpr.eval, hv, Memory.nat_setNatArray,
    Memory.natArray_setNatArray, ite_false, String.reduceEq]
  refine ⟨by omega, by omega, ?_⟩
  set s₁ := (s.setNatArray "b.dead" x (0 + 1)).setNat "b.p" (s.natArray "d.first" x) with hs₁
  have hag : AgreeOff flowNames s s₁ := by agree
  have hdead₁ : s₁.natArray "b.dead" = Function.update (s.natArray "b.dead") x 1 := by simp [hs₁]
  have harc₁ : s₁.natArray "b.arc" = s.natArray "b.arc" := by simp [hs₁]
  have hinv := h.inv.die hR hx hxt hrem hroot rfl fun a ha hax => (hmem a).2 ⟨ha, hax⟩
  have h₁ : State Y R lv s₁ F φ rem l :=
    h.change hag (by simpa [hs₁] using h.cur) (by simpa [hs₁] using hinv)
  refine wp_loop (Deleting Y R lv rem U E x) ⟨F, φ, l, h₁, by simpa [hs₁] using hrun,
    by simpa [hs₁] using hl, fun a ha => (hmem a).1 ha, by simp [hs₁], ?_⟩ fun s' k' hs' => ?_
  · have hpot : potential R rem (s.natArray "b.arc") (Function.update (s.natArray "b.dead") x 1) +
        1 + l.length ≤ potential R rem (s.natArray "b.arc") (s.natArray "b.dead") := by
      unfold potential
      omega
    have := Nat.mul_le_mul_left U hpot
    rw [harc₁, hdead₁]
    omega
  · have hk' : 1 ≤ k' := by
      obtain ⟨F, φ, pend, -, -, -, -, -, hk⟩ := hs'
      omega
    refine ⟨hk', fun hT => ?_, fun hT => ?_⟩
    · exact wp_deleteArc hU hR (by rwa [Nat.sub_add_cancel hk']) (by simpa using hT)
    · obtain ⟨F, φ, pend, h', hrun', hlist, -, -, hk⟩ := hs'
      have hp : s'.nat "b.p" = 0 := by simpa using hT
      obtain rfl : pend = [] := by
        cases pend with
        | nil => rfl
        | cons b l => exact absurd (hlist.1.symm.trans hp) (Nat.succ_ne_zero b)
      refine ⟨F, φ, rem, h', .inl ⟨hrun', ?_⟩⟩
      simp only [List.length_nil, Nat.add_zero] at hk
      omega

end External.SleatorTarjan1983.Flow
