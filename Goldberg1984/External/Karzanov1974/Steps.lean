module

public import Goldberg1984.External.Karzanov1974.Representation

/-! # The elementary steps in the memory

The specifications of the programs that pass over an arc, send flow in an arc and undo an addition.
The steps are paid from the budget, and from the steps that are saved for the remaining arcs and for
the additions: each arc is passed over once, and each addition is undone at most once. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970 Function

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {s : Memory} {k : ℕ}
  {P P' : Program} {Q : Memory → ℕ → Prop} {a x : ℕ}

/-- The test of the arc `a` takes at most four steps. -/
theorem wp_ifOpen (hH : Holds R lv s σ) (hR : R.Valid) (ha : a < R.A) (hsa : s.nat "b.a" = a)
    (hsh : s.nat "b.h" = R.head a) (hsx : s.nat "b.x" = R.tail a) (hk : 4 ≤ k)
    (h : R.IsLayered lv a → R.head a ∉ σ.closed → ∀ k', k ≤ k' + 4 → wp P Q s k')
    (h' : (R.IsLayered lv a → R.head a ∈ σ.closed) → ∀ k', k ≤ k' + 4 → wp P' Q s k') :
    wp (ifOpen P P') Q s k := by
  have h1 := hH.input.residual.r a ha
  have h2 := hH.input.levels.level _ (hR.head_lt a ha)
  have h3 := hH.input.levels.level _ (hR.tail_lt a ha)
  have h4 := hH.input.levels.level _ hR.sink_lt
  have h5 := hH.input.residual.sink
  have h6 := hH.closed _ (hR.head_lt a ha)
  simp only [ifOpen, wp_cond, Test.Holds, RealExpr.eval, NatExpr.eval, hsa, hsh, hsx, h1, h2, h3,
    h4, h5, h6]
  refine ⟨by omega, fun c1 => ⟨by omega, fun c2 => ⟨by omega, fun c3 => ⟨by omega, fun c4 =>
    h ⟨ha, c1, c2, c3⟩ c4 _ (by omega), fun c4 => h' (fun _ => not_not.1 c4) _ (by omega)⟩,
    fun c3 => h' (fun hl => absurd hl.2.2.2 c3) _ (by omega)⟩,
    fun c2 => h' (fun hl => absurd hl.2.2.1 c2) _ (by omega)⟩,
    fun c1 => h' (fun hl => absurd hl.2.1 c1) _ (by omega)⟩

/-- `sendArc` sends the amount `b.w` in the arc `b.a`, in eight steps. -/
theorem wp_sendArc (hH : Holds R lv s σ) (hR : R.Valid) (ha : a < R.A) (hsa : s.nat "b.a" = a)
    (hsh : s.nat "b.h" = R.head a) (hsx : s.nat "b.x" = R.tail a) (hk : 8 ≤ k)
    (h : ∀ s' k', Holds R lv s' (σ.send R a (s.real "b.w") (σ.rest (R.tail a))) →
      Frame sendArc s s' → k ≤ k' + 8 → Q s' k') : wp sendArc Q s k := by
  refine wp_frame ?_
  have hne := hR.tail_ne_head a ha
  simp only [sendArc, record, wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray, NatExpr.eval,
    RealExpr.eval]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun hF => h _ _ ?_ hF (by omega)⟩
  refine ⟨hH.input.congr (agreeOff_of_frame hF sendArc_writesIn), ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.send, hH.f, hsa]
  · simp [State.send, hH.e, hsa, hsh, hsx, hne.symm]
  · simpa [State.send] using hH.closed
  · simpa [State.send] using hH.rest
  · intro y hy
    by_cases hyh : y = R.head a
    · subst hyh
      simpa [State.send, hsh, hsa] using (hH.fresh _ hy).cons a (s.real "b.w")
    · simpa [State.send, hsh, hsa, hyh] using (hH.fresh _ hy).grow a _ (s.real "b.w")

/-- What a node that sends its excess leaves unchanged, in the state `σ'` after the state `σ`. -/
structure Sent (lv : ℕ → ℕ) (x : ℕ) (σ σ' : State) : Prop where
  closed : σ'.closed = σ.closed
  /-- The other nodes have passed over the same arcs. -/
  rest : ∀ y, y ≠ x → σ'.rest y = σ.rest y
  /-- Only nodes of the next level receive flow. -/
  e : ∀ y, y ≠ x → lv y ≠ lv x + 1 → σ'.e y = σ.e y
  /-- Closed nodes neither send nor receive flow. -/
  e_closed : ∀ y ∈ σ.closed, σ'.e y = σ.e y

theorem Sent.refl (x : ℕ) (σ : State) : Sent lv x σ σ :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Sent.trans {σ₁ σ₂ σ₃ : State} (h : Sent lv x σ₁ σ₂) (h' : Sent lv x σ₂ σ₃) :
    Sent lv x σ₁ σ₃ :=
  ⟨h'.closed.trans h.closed, fun y hy => (h'.rest y hy).trans (h.rest y hy),
    fun y hy hl => (h'.e y hy hl).trans (h.e y hy hl),
    fun y hy => (h'.e_closed y (h.closed ▸ hy)).trans (h.e_closed y hy)⟩

theorem sent_pass (σ : State) (x : ℕ) (l : List ℕ) : Sent lv x σ (σ.pass x l) :=
  ⟨rfl, fun y hy => by simp only [State.pass, update_of_ne hy], fun _ _ _ => rfl,
    fun _ _ => rfl⟩

theorem sent_send (hR : R.Valid) (ha : R.IsLayered lv a) (hc : R.head a ∉ σ.closed)
    (hc' : R.tail a ∉ σ.closed) (ε : ℝ) (l : List ℕ) :
    Sent lv (R.tail a) σ (σ.send R a ε l) := by
  refine ⟨rfl, fun y hy => by simp only [State.send, update_of_ne hy], fun y hy hl => ?_,
    fun y hy => ?_⟩
  · rw [State.send_e hR ha.1, ite_eq_right hy.symm,
      ite_eq_right fun h : R.head a = y => hl (h ▸ ha.2.2.1)]
    ring
  · rw [State.send_e hR ha.1, ite_eq_right fun h : R.tail a = y => hc' (h ▸ hy),
      ite_eq_right fun h : R.head a = y => hc (h ▸ hy)]
    ring

/-- The first remaining arc of a node with an excess is tried. Either it is passed over, or the
excess is sent. -/
theorem wp_tryArc (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hx : x < R.k)
    (hx₁ : x ≠ R.source) (hsx : s.nat "b.x" = x) (he : 0 < σ.e x) (hr : σ.rest x ≠ [])
    {D : ℕ} (hk : σ.saved R + 32 + D ≤ k) :
    wp tryArc (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ Sent lv x σ σ' ∧
      s'.nat "b.x" = x ∧ ((σ'.e x = 0 ∧ σ'.saved R + D ≤ k') ∨ σ'.saved R + 37 + D ≤ k')) s k := by
  obtain ⟨a, l, hr⟩ := List.exists_cons_of_ne_nil hr
  obtain ⟨haA, rfl⟩ := hG.rest_mem x hx a (by simp [hr])
  have hxc : R.tail a ∉ σ.closed := fun hm => by simpa [hr] using hG.closed_rest _ hm
  have hcur := hH.rest _ hx
  rw [hr, IsLinkedList] at hcur
  have hpred : s.natArray "b.cur" (R.tail a) - 1 = a := by omega
  have hva := hH.input.residual.head a haA
  simp only [tryArc, wp_seq, wp_setNat, NatExpr.eval, hsx, hpred, Memory.natArray_setNat]
  refine ⟨by omega, by omega, ?_⟩
  have hH₂ := (hH.setNat (x := "b.a") (mem_named "a" rfl) (by simp) a).setNat (x := "b.h")
    (mem_named "h" rfl) (by simp) (R.head a)
  have hs₂ : (s.setNat "b.a" a).setNat "b.h"
      (s.natArray "d.v" ((s.setNat "b.a" a).nat "b.a")) =
        (s.setNat "b.a" a).setNat "b.h" (R.head a) := by
    rw [Memory.nat_setNat, ite_eq_left rfl, hva]
  have h1 : ((s.setNat "b.a" a).setNat "b.h" (R.head a)).nat "b.a" = a := by simp
  have h2 : ((s.setNat "b.a" a).setNat "b.h" (R.head a)).nat "b.h" = R.head a := by simp
  have h3 : ((s.setNat "b.a" a).setNat "b.h" (R.head a)).nat "b.x" = R.tail a := by simp [hsx]
  rw [hs₂]
  generalize (s.setNat "b.a" a).setNat "b.h" (R.head a) = t at hH₂ h1 h2 h3
  have hra := hH₂.input.residual.r a haA
  -- the arc is passed over
  have hpass := hH₂.pass hx hr
  refine wp_ifOpen hH₂ hR haA h1 h2 h3 (by omega) (fun hl hc k₁ hk₁ => ?_) fun hl k₁ hk₁ => ?_
  · simp only [wp_seq, wp_setReal, wp_cond, wp_setNatArray, Test.Holds, RealExpr.eval,
      NatExpr.eval, Memory.nat_setReal, Memory.natArray_setReal, Memory.realArray_setReal,
      Memory.real_setReal, ite_true, h1, h3, hra, hH₂.f, hH₂.e]
    refine ⟨by omega, by omega, fun hlt => ⟨by omega, ?_⟩, fun hge => ⟨by omega, ?_⟩⟩
    · -- the whole excess is sent
      refine wp_sendArc ((hH₂.setReal (x := "b.w") (mem_named "w" rfl) _).setReal (x := "b.w")
        (mem_named "w" rfl) _) hR haA h1 h2 h3 (by omega) fun s' k' hs' hF hk' => ?_
      rw [Memory.real_setReal, ite_eq_left rfl, hr] at hs'
      have hsaved := State.saved_send (σ := σ) hR haA (σ.e (R.tail a)) (a :: l)
      rw [hr] at hsaved
      refine ⟨_, hG.send hR hr hl hc he.le hlt.le (fun _ => le_rfl) (.inl rfl), hs',
        sent_send hR hl hc hxc _ _,
        (hF.nat _ (by simp [sendArc, record, Program.natWrites])).trans h3, .inl ⟨?_, by omega⟩⟩
      rw [State.send_e hR haA, ite_eq_left rfl, ite_eq_right (hR.tail_ne_head a haA).symm]
      ring
    · -- the arc is saturated
      have hHp := (hH₂.setReal (x := "b.w") (mem_named "w" rfl) (R.r a - σ.f a)).pass hx hr
      refine wp_sendArc hHp hR haA h1 h2 h3 (by omega) fun s' k' hs' hF hk' => ?_
      have hst : (σ.pass (R.tail a) l).send R a (R.r a - σ.f a)
          ((σ.pass (R.tail a) l).rest (R.tail a)) = σ.send R a (R.r a - σ.f a) l := by
        simp only [State.send, State.pass, update_self, update_idem]
      simp only [Memory.real_setNatArray, Memory.real_setReal, ite_true, hst] at hs'
      have hsaved := State.saved_send (σ := σ) hR haA (R.r a - σ.f a) l
      rw [hr, List.length_cons] at hsaved
      exact ⟨_, hG.send hR hr hl hc (sub_nonneg.2 (hG.le a haA)) le_rfl
        (fun _ => not_lt.1 hge) (.inr ⟨rfl, rfl⟩), hs', sent_send hR hl hc hxc _ _,
        (hF.nat _ (by simp [sendArc, record, Program.natWrites])).trans h3, .inr (by omega)⟩
  · -- the arc cannot take flow
    simp only [wp_setNatArray, NatExpr.eval, h1, h3]
    have hsaved := State.saved_pass (σ := σ) (R := R) hx l
    rw [hr, List.length_cons] at hsaved
    exact ⟨by omega, _, hG.pass hr hl, hpass, sent_pass σ _ l, h3, .inr (by omega)⟩

/-- `b.p` is `0` when the node is done, and otherwise the node has an excess and a remaining arc. -/
theorem wp_nextArc (hH : Holds R lv s σ) (hx : x < R.k) (hsx : s.nat "b.x" = x) (hk : 2 ≤ k)
    (h : ∀ s' k', Holds R lv s' σ → s'.nat "b.x" = x →
      (s'.nat "b.p" = 0 ∧ (σ.e x ≤ 0 ∨ σ.rest x = []) ∨
        0 < s'.nat "b.p" ∧ 0 < σ.e x ∧ σ.rest x ≠ []) → k ≤ k' + 2 → Q s' k') :
    wp nextArc Q s k := by
  simp only [nextArc, wp_cond, wp_setNat, Test.Holds, RealExpr.eval, NatExpr.eval, hsx, hH.e]
  refine ⟨by omega, fun he => ⟨by omega, ?_⟩, fun he => ⟨by omega, ?_⟩⟩
  · refine h _ _ (hH.setNat (mem_named "p" rfl) (by simp) _) (by simp [hsx]) ?_ (by omega)
    have h0 := hH.cur_eq_zero_iff hx
    simp only [Memory.nat_setNat, ite_true]
    by_cases hr : σ.rest x = []
    · exact .inl ⟨h0.2 hr, .inr hr⟩
    · exact .inr ⟨Nat.pos_of_ne_zero (mt h0.1 hr), he, hr⟩
  · exact h _ _ (hH.setNat (mem_named "p" rfl) (by simp) _) (by simp [hsx])
      (.inl ⟨by simp, .inl (not_lt.1 he)⟩) (by omega)

/-- A node sends its excess, until it has none or has passed over all its arcs. -/
theorem wp_sendExcess (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hx : x < R.k)
    (hx₁ : x ≠ R.source) (hsx : s.nat "b.x" = x) {D : ℕ} (hk : σ.saved R + 40 + D ≤ k) :
    wp sendExcess (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ Sent lv x σ σ' ∧
      (σ'.e x ≤ 0 ∨ σ'.rest x = []) ∧ σ'.saved R + D ≤ k') s k := by
  rw [sendExcess, wp_seq]
  refine wp_nextArc hH hx hsx (by omega) fun s₁ k₁ hH₁ hsx₁ hp₁ hk₁ => ?_
  refine wp_loop (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ Sent lv x σ σ' ∧
    s'.nat "b.x" = x ∧ ((s'.nat "b.p" = 0 ∧ (σ'.e x ≤ 0 ∨ σ'.rest x = []) ∧
      σ'.saved R + 1 + D ≤ k') ∨ (0 < s'.nat "b.p" ∧ 0 < σ'.e x ∧ σ'.rest x ≠ [] ∧
        σ'.saved R + 36 + D ≤ k'))) ?_ ?_
  · refine ⟨σ, hG, hH₁, Sent.refl x σ, hsx₁, ?_⟩
    rcases hp₁ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    exacts [.inl ⟨h1, h2, by omega⟩, .inr ⟨h1, h2, h3, by omega⟩]
  · rintro s₂ k₂ ⟨σ₂, hG₂, hH₂, hS₂, hsx₂, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩⟩
    · refine ⟨by omega, fun hb => ?_, fun _ => ⟨σ₂, hG₂, hH₂, hS₂, h2, by omega⟩⟩
      simp only [Test.Holds, NatExpr.eval, h1, lt_irrefl] at hb
    · refine ⟨by omega, fun _ => ?_, fun hb => absurd h1 hb⟩
      rw [wp_seq]
      refine wp_mono (wp_tryArc hG₂ hH₂ hR hx hx₁ hsx₂ h2 h3 (D := D + 3) (by omega)) ?_
      rintro s₃ k₃ - ⟨σ₃, hG₃, hH₃, hS₃, hsx₃, hk₃⟩
      refine wp_nextArc hH₃ hx hsx₃ (by omega) fun s₄ k₄ hH₄ hsx₄ hp₄ hk₄ =>
        ⟨σ₃, hG₃, hH₄, hS₂.trans hS₃, hsx₄, ?_⟩
      rcases hp₄ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, h2, by omega⟩
      · rcases hk₃ with ⟨he, -⟩ | hk₃
        · exact absurd h2 (by simp [he])
        · exact .inr ⟨h1, h2, h3, by omega⟩

/-! ### Balancing -/

/-- What the balancing of the node `x` leaves unchanged, in the state `σ'` after the state `σ`. -/
structure Returned (lv : ℕ → ℕ) (x : ℕ) (σ σ' : State) : Prop where
  closed : σ'.closed = σ.closed
  rest : σ'.rest = σ.rest
  /-- Only nodes of the level before receive flow. -/
  e : ∀ y, y ≠ x → lv y + 1 ≠ lv x → σ'.e y = σ.e y
  /-- Closed nodes receive no flow. -/
  e_closed : ∀ y ∈ σ.closed, y ≠ x → σ'.e y = σ.e y
  fresh : ∀ y, y ≠ x → σ'.fresh y = σ.fresh y

theorem Returned.refl (x : ℕ) (σ : State) : Returned lv x σ σ :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Returned.trans {σ₁ σ₂ σ₃ : State} (h : Returned lv x σ₁ σ₂)
    (h' : Returned lv x σ₂ σ₃) : Returned lv x σ₁ σ₃ :=
  ⟨h'.closed.trans h.closed, h'.rest.trans h.rest,
    fun y hy hl => (h'.e y hy hl).trans (h.e y hy hl),
    fun y hy hne => (h'.e_closed y (h.closed ▸ hy) hne).trans (h.e_closed y hy hne),
    fun y hy => (h'.fresh y hy).trans (h.fresh y hy)⟩

/-- `undoArc` returns the amount `b.w` in the arc `b.a`, in four steps. -/
theorem wp_undoArc (hH : Holds R lv s σ) (hR : R.Valid) (ha : a < R.A) (hsa : s.nat "b.a" = a)
    (hsh : s.nat "b.h" = R.tail a) (hsx : s.nat "b.x" = R.head a) {l : List (ℕ × ℝ)}
    (hl : Begins (s.natArray "b.ra") (s.natArray "b.rn") (s.realArray "b.rd") (s.nat "b.m")
      (s.natArray "b.rn" (s.nat "b.j")) l) (hk : 4 ≤ k)
    (h : ∀ s' k', Holds R lv s' (σ.undo R a (s.real "b.w") l) → s'.nat "b.x" = R.head a →
      k ≤ k' + 4 → Q s' k') : wp undoArc Q s k := by
  refine wp_frame ?_
  have hne := hR.tail_ne_head a ha
  simp only [undoArc, wp_seq, wp_setNatArray, wp_setRealArray, NatExpr.eval, RealExpr.eval]
  refine ⟨by omega, by omega, by omega, by omega,
    fun hF => h _ _ ?_ (by simpa using hsx) (by omega)⟩
  refine ⟨hH.input.congr (agreeOff_of_frame hF undoArc_writesIn), ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.undo, hH.f, hsa]
  · simp [State.undo, hH.e, hsh, hsx, hne.symm]
  · simpa [State.undo] using hH.closed
  · simpa [State.undo] using hH.rest
  · intro y hy
    by_cases hyh : y = R.head a
    · subst hyh
      simpa [State.undo, hsx] using hl
    · simpa [State.undo, hsx, hyh] using hH.fresh _ hy

/-- The last addition to a closed node with an excess is undone. -/
theorem wp_undoLast (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hx : x < R.k)
    (hc : x ∈ σ.closed) (hsx : s.nat "b.x" = x) (he : 0 < σ.e x)
    (ho : ∀ w < R.k, ∀ p ∈ σ.fresh w, R.tail p.1 ≠ x) {D : ℕ} (hk : σ.saved R + D ≤ k) :
    wp undoLast (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ Returned lv x σ σ' ∧
      s'.nat "b.x" = x ∧ (∀ w < R.k, ∀ p ∈ σ'.fresh w, R.tail p.1 ≠ x) ∧
        σ'.saved R + 5 + D ≤ k') s k := by
  obtain ⟨-, hs, ht⟩ := hG.closed_inner x hc
  obtain ⟨a, δ, l, hf⟩ := hG.exists_fresh hx hs ht he
  obtain ⟨hl, rfl, hδ, htc⟩ := hG.fresh_mem x hx (a, δ) (by simp [hf])
  dsimp only at hl hc hx he hs ht hsx ho hf hδ htc
  have haA := hl.1
  have hne := hR.tail_ne_head a haA
  have hB := hH.fresh _ hx
  rw [hf] at hB
  obtain ⟨j, hj, hp, hja, hjδ, hB⟩ := hB
  dsimp only at hja hjδ
  have hpred : s.natArray "b.top" (R.head a) - 1 = j := by omega
  have hua := hH.input.residual.tail a haA
  have hret : ∀ ε, Returned lv (R.head a) σ (σ.undo R a ε l) := by
    refine fun ε => ⟨rfl, rfl, fun y hy hl' => ?_, fun y hy hne' => ?_,
      fun y hy => by simp only [State.undo, update_of_ne hy]⟩
    · rw [State.undo_e hR haA, ite_eq_right hy.symm,
        ite_eq_right fun h : R.tail a = y => hl' (h ▸ hl.2.2.1.symm)]
      ring
    · rw [State.undo_e hR haA, ite_eq_right hne'.symm,
        ite_eq_right fun h : R.tail a = y => htc (h ▸ hy)]
      ring
  have hout : ∀ ε, ∀ w < R.k, ∀ p ∈ (σ.undo R a ε l).fresh w, R.tail p.1 ≠ R.head a := by
    intro ε w hw p hp
    by_cases hwa : w = R.head a
    · subst hwa
      simp only [State.undo, update_self] at hp
      exact ho _ hw p (by rw [hf]; exact List.mem_cons_of_mem _ hp)
    · simp only [State.undo, update_of_ne hwa] at hp
      exact ho w hw p hp
  have hsaved : ∀ ε, (σ.undo R a ε l).saved R + 15 = σ.saved R := by
    intro ε
    have := State.saved_undo (σ := σ) hR haA ε l
    rw [hf, List.length_cons] at this
    omega
  simp only [undoLast, wp_seq, wp_setNat, wp_setReal, wp_cond, wp_skip, NatExpr.eval,
    RealExpr.eval, Test.Holds, Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat,
    Memory.nat_setReal, Memory.realArray_setReal, Memory.real_setReal, ite_true, ite_false,
    String.reduceEq, hsx, hpred, hja, hjδ, hua, hH.e]
  have h0 := hsaved 0
  have hH₁ := ((hH.setNat (x := "b.j") (mem_named "j" rfl) (by simp) j).setNat (x := "b.a")
    (mem_named "a" rfl) (by simp) a).setNat (x := "b.h") (mem_named "h" rfl) (by simp) (R.tail a)
  have hH₂ := hH₁.setReal (x := "b.w") (mem_named "w" rfl) δ
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun hlt => ⟨by omega, ?_⟩,
    fun hge => ⟨by omega, ?_⟩⟩
  · refine wp_undoArc (hH₂.setReal (x := "b.w") (mem_named "w" rfl) _) hR haA (by simp) (by simp)
      (by simpa using hsx) (l := l) (by simpa using hB) (by omega) fun s' k' hs' hsx' hk' => ?_
    rw [Memory.real_setReal, ite_eq_left rfl] at hs'
    have := hsaved (σ.e (R.head a))
    exact ⟨_, hG.undo hR hx hc hf he.le hlt.le le_rfl (.inr rfl) ho, hs', hret _, hsx', hout _,
      by omega⟩
  · refine wp_undoArc hH₂ hR haA (by simp) (by simp) (by simpa using hsx) (l := l)
      (by simpa using hB) (by omega) fun s' k' hs' hsx' hk' => ?_
    rw [Memory.real_setReal, ite_eq_left rfl] at hs'
    have := hsaved δ
    exact ⟨_, hG.undo hR hx hc hf hδ le_rfl (not_lt.1 hge) (.inl rfl) ho, hs', hret _, hsx',
      hout _, by omega⟩

/-- A node that has passed over all its arcs is balanced: its entering arcs are closed, and its
excess goes back. The additions that are undone are those made since the node was last seen without
excess, and none of them comes from a closed node. -/
theorem wp_balanceNode (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hx : x < R.k)
    (hx₁ : x ≠ R.source) (hx₂ : x ≠ R.sink) (hsx : s.nat "b.x" = x) (hr : σ.rest x = [])
    (ho : ∀ w < R.k, ∀ p ∈ σ.fresh w, R.tail p.1 ≠ x) {D : ℕ} (hk : σ.saved R + 2 + D ≤ k) :
    wp balanceNode (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧
      Returned lv x (σ.close x) σ' ∧ σ'.e x = 0 ∧ σ'.fresh x = [] ∧ σ'.saved R + D ≤ k') s k := by
  simp only [balanceNode, wp_seq, wp_setNatArray, NatExpr.eval, hsx]
  refine ⟨by omega, ?_⟩
  refine wp_loop (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧
    Returned lv x (σ.close x) σ' ∧ s'.nat "b.x" = x ∧
      (∀ w < R.k, ∀ p ∈ σ'.fresh w, R.tail p.1 ≠ x) ∧ σ'.saved R + 1 + D ≤ k') ?_ ?_
  · exact ⟨σ.close x, hG.close hx hx₁ hx₂ hr ho, hH.close x, Returned.refl x _, by simpa using hsx,
      ho, by simp only [State.saved, State.close] at hk ⊢; omega⟩
  · rintro s₁ k₁ ⟨σ₁, hG₁, hH₁, hS₁, hsx₁, ho₁, hk₁⟩
    have hc : x ∈ σ₁.closed := by rw [hS₁.closed]; exact Finset.mem_insert_self x _
    simp only [Test.Holds, RealExpr.eval, NatExpr.eval, hH₁.e, hsx₁]
    refine ⟨by omega, fun he => ?_, fun he => ?_⟩
    · refine wp_mono (wp_undoLast hG₁ hH₁ hR hx hc hsx₁ he ho₁ (D := D) (by omega)) ?_
      rintro s₂ k₂ - ⟨σ₂, hG₂, hH₂, hS₂, hsx₂, ho₂, hk₂⟩
      exact ⟨σ₂, hG₂, hH₂, hS₁.trans hS₂, hsx₂, ho₂, by omega⟩
    · have he₀ : σ₁.e x = 0 := (not_lt.1 he).antisymm (hG₁.excess_nonneg x hx hx₁ hx₂)
      have hsaved := State.saved_forget (σ := σ₁) hx
      refine ⟨σ₁.forget x, hG₁.forget hx fun _ _ => ⟨he₀, ho₁⟩, hH₁.forget x, ⟨hS₁.closed, hS₁.rest,
        hS₁.e, hS₁.e_closed, fun y hy => ?_⟩, he₀, ?_, by omega⟩
      · simp only [State.forget, update_of_ne hy]
        exact hS₁.fresh y hy
      · simp only [State.forget, update_self]

end External.Karzanov1974
