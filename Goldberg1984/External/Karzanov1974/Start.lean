module

public import Goldberg1984.External.Karzanov1974.Steps
public import Goldberg1984.Machine.Compose

/-! # The start of the algorithm

The function is `0` on the arcs, no arc is closed or passed over, and then the arcs that leave the
source are saturated. The time is linear in the number of the nodes and of the arcs. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970 Function

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {s : Memory} {k : ℕ}

/-- The function is `0` on every arc. -/
theorem within_initArcs (h : Input R lv s) : Within initArcs s (3 * R.A + 2) fun s' =>
    Input R lv s' ∧ ∀ a < R.A, s'.realArray "b.f" a = 0 := by
  refine Within.mono (Within.forLt (c := 1) (N := R.A) (fun j s' => Input R lv s' ∧
    ∀ a < j, s'.realArray "b.f" a = 0) (by simp) h.residual.arcs
    ⟨h.congr (agreeOff_setNat (mem_named "i" rfl) _), fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    fun j s' hj hi hn hI => ?_) (by omega) fun s' hs' => hs'.1
  refine Within.of_wp ?_
  rw [wp_setRealArray]
  refine ⟨le_rfl, by simpa using hi, by simpa using hn,
    (hI.1.congr (agreeOff_setRealArray (mem_named "f" rfl) _ _)).congr
      (agreeOff_setNat (mem_named "i" rfl) _), fun a ha => ?_⟩
  simp only [NatExpr.eval, RealExpr.eval, hi, Memory.realArray_setNat,
    Memory.realArray_setRealArray, ite_true]
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
  · rw [update_of_ne ha.ne]
    exact hI.2 a ha
  · rw [update_self]

/-- No node has an excess, no arc is closed or passed over, and there are no additions. -/
theorem within_initNodes (h : Input R lv s) : Within initNodes s (6 * R.k + 2) fun s' =>
    Input R lv s' ∧ s'.realArray "b.f" = s.realArray "b.f" ∧ ∀ x < R.k,
      s'.realArray "b.e" x = 0 ∧ s'.natArray "b.cl" x = 0 ∧
        s'.natArray "b.cur" x = s'.natArray "d.first" x := by
  have hF : Within initNodes s (6 * R.k + 2) fun s' => ∀ x < R.k,
      s'.realArray "b.e" x = 0 ∧ s'.natArray "b.cl" x = 0 ∧
        s'.natArray "b.cur" x = s'.natArray "d.first" x := by
    refine Within.mono (Within.forLt (c := 4) (N := R.k) (fun j s' => ∀ x < j,
      s'.realArray "b.e" x = 0 ∧ s'.natArray "b.cl" x = 0 ∧
        s'.natArray "b.cur" x = s'.natArray "d.first" x) (by simp) h.residual.nodes
      (fun a ha => absurd ha (Nat.not_lt_zero a))
      fun j s' hj hi hn hI => ?_) (by omega) fun s' hs' => hs'.1
    refine Within.of_wp ?_
    simp only [wp_seq, wp_setRealArray, wp_setNatArray, NatExpr.eval, RealExpr.eval]
    refine ⟨by omega, by omega, by omega, by omega, by simpa using hi, by simpa using hn,
      fun x hx => ?_⟩
    simp only [hi, Memory.realArray_setNat, Memory.realArray_setNatArray, Memory.nat_setNatArray,
      Memory.realArray_setRealArray, Memory.natArray_setNat, Memory.natArray_setNatArray,
      Memory.nat_setRealArray, Memory.natArray_setRealArray, String.reduceEq, ite_true, ite_false]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · simpa only [update_of_ne hx.ne] using hI x hx
    · simp only [update_self, and_self]
  refine Within.mono hF.frame le_rfl fun s' hs' =>
    ⟨h.congr (agreeOff_of_frame hs'.2 initNodes_writesIn),
    hs'.2.realArray _ (by simp [initNodes, Program.forLt, Program.realArrayWrites]), hs'.1⟩

/-- Each arc is in the list of one node. -/
theorem size_lists (hR : R.Valid) {L : ℕ → List ℕ} (hn : ∀ x < R.k, (L x).Nodup)
    (hL : ∀ x < R.k, ∀ a, a ∈ L x ↔ a < R.A ∧ R.tail a = x) : size R.k L = R.A := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := R.tail) (s := Finset.range R.A)
    (t := Finset.range R.k) fun a ha => by
      simpa using hR.tail_lt a (by simpa using ha)
  rw [Finset.card_range] at h1
  rw [size, h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.1 hx
  rw [← List.toFinset_card_of_nodup (hn x hx')]
  congr 1
  ext a
  simp [hL x hx' a]

/-- The arcs that leave the source are saturated. -/
theorem wp_startSource (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid)
    (hc : σ.closed = ∅) {D : ℕ} (hk : σ.saved R + 3 + D ≤ k) :
    wp startSource (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ σ'.closed = ∅ ∧
      σ'.rest R.source = [] ∧ σ'.saved R + D ≤ k') s k := by
  have hsk := hR.source_lt
  simp only [startSource, wp_seq_eq, wp_setNat, NatExpr.eval, hH.input.residual.source,
    Memory.nat_setNat, Memory.natArray_setNat, ite_true]
  refine ⟨by omega, by omega, ?_⟩
  refine wp_loop (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ σ'.closed = ∅ ∧
    s'.nat "b.x" = R.source ∧ s'.nat "b.p" = s'.natArray "b.cur" R.source ∧
      σ'.saved R + 1 + D ≤ k') ?_ ?_
  · exact ⟨σ, hG, (hH.setNat (mem_named "x" rfl) (by simp) _).setNat (mem_named "p" rfl)
      (by simp) _, hc, by simp, by simp, by omega⟩
  · rintro s₁ k₁ ⟨σ₁, hG₁, hH₁, hc₁, hx₁, hp₁, hk₁⟩
    have h0 := hH₁.cur_eq_zero_iff hsk
    refine ⟨by omega, fun hb => ?_, fun hb => ⟨σ₁, hG₁, hH₁, hc₁, ?_, by omega⟩⟩
    · have hb' : 0 < s₁.natArray "b.cur" R.source := hp₁ ▸ hb
      obtain ⟨a, l, hr⟩ := List.exists_cons_of_ne_nil (mt h0.2 hb'.ne')
      obtain ⟨haA, ha⟩ := hG₁.rest_mem _ hsk a (by simp [hr])
      have hcur := hH₁.rest _ hsk
      rw [hr, IsLinkedList] at hcur
      have hpred : s₁.nat "b.p" - 1 = a := by omega
      have hva := hH₁.input.residual.head a haA
      have hsaved := State.saved_pass (σ := σ₁) (R := R) hsk l
      rw [hr, List.length_cons] at hsaved
      simp only [wp_seq_eq, wp_setNat, wp_setNatArray, NatExpr.eval, hpred, hx₁, hva,
        Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_true, ite_false]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hH₂ := ((hH₁.setNat (x := "b.a") (mem_named "a" rfl) (by simp) a).setNat (x := "b.h")
        (mem_named "h" rfl) (by simp) (R.head a)).pass hsk hr
      have h1 : (((s₁.setNat "b.a" a).setNat "b.h" (R.head a)).setNatArray "b.cur" R.source
        (s₁.natArray "d.next" a)).nat "b.a" = a := by simp
      have h2 : (((s₁.setNat "b.a" a).setNat "b.h" (R.head a)).setNatArray "b.cur" R.source
        (s₁.natArray "d.next" a)).nat "b.h" = R.head a := by simp
      have h3 : (((s₁.setNat "b.a" a).setNat "b.h" (R.head a)).setNatArray "b.cur" R.source
        (s₁.natArray "d.next" a)).nat "b.x" = R.tail a := by simp [hx₁, ha]
      simp only [Memory.natArray_setNat] at hH₂
      generalize ((s₁.setNat "b.a" a).setNat "b.h" (R.head a)).setNatArray "b.cur" R.source
        (s₁.natArray "d.next" a) = t at hH₂ h1 h2 h3
      have hra := hH₂.input.residual.r a haA
      have hnc : ∀ x, x ∉ σ₁.closed := fun x => by rw [hc₁]; exact Finset.notMem_empty x
      refine wp_ifOpen hH₂ hR haA h1 h2 h3 (by omega) (fun hl _ k₂ hk₂ => ?_) fun hl k₂ hk₂ => ?_
      · simp only [wp_seq_eq, wp_setReal, RealExpr.eval, NatExpr.eval, h1, hra, hH₂.f]
        refine ⟨by omega, ?_⟩
        refine wp_sendArc (hH₂.setReal (x := "b.w") (mem_named "w" rfl) _) hR haA h1 h2 h3
          (by omega) fun s' k' hs' hF hk' => ?_
        have hst : (σ₁.pass R.source l).send R a (R.r a - σ₁.f a)
            ((σ₁.pass R.source l).rest (R.tail a)) = σ₁.send R a (R.r a - σ₁.f a) l := by
          simp only [State.send, State.pass, ha, update_self, update_idem]
        simp only [Memory.real_setReal, ite_true] at hs'
        rw [show (σ₁.pass R.source l).f a = σ₁.f a from rfl, hst] at hs'
        have hsaved' := State.saved_send (σ := σ₁) hR haA (R.r a - σ₁.f a) l
        rw [ha, hr, List.length_cons] at hsaved'
        have hx' : s'.nat "b.x" = R.source :=
          (hF.nat _ (by simp [sendArc, record, Program.natWrites])).trans (h3.trans ha)
        rw [wp_setNat]
        refine ⟨by omega, _, hG₁.send hR (ha ▸ hr) hl (hnc _) (sub_nonneg.2 (hG₁.le a haA)) le_rfl
          (fun h => absurd ha h) (.inr ⟨rfl, rfl⟩), hs'.setNat (mem_named "p" rfl) (by simp) _,
          hc₁, by simpa using hx', by simp [NatExpr.eval, hx'], by omega⟩
      · rw [wp_skip, wp_setNat]
        exact ⟨by omega, by omega, _, hG₁.pass hr hl,
          hH₂.setNat (mem_named "p" rfl) (by simp) _, hc₁, by simp [h3, ha],
          by simp [NatExpr.eval, h3, ha], by omega⟩
    · refine h0.1 ?_
      rw [← hp₁]
      exact Nat.eq_zero_of_not_pos hb

end External.Karzanov1974
