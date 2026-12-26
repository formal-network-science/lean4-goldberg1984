module

public import Goldberg1984.External.Karzanov1974.Iteration
public import Goldberg1984.External.Karzanov1974.Start

/-! # Karzanov's blocking flow

Karzanov, "Determining the maximal flow in a network by the method of preflows", Soviet Math. Dokl.
15 (1974), 434-437: a blocking flow of the layered network by a preflow. Each iteration sends the
excesses forward level by level, and then balances the nodes with an excess in the last level that
has some. Each node is balanced at most once, and the time is `O(k²)` besides the reading of the
arcs. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {s : Memory} {k : ℕ}

/-- The time of an iteration, besides the steps that are saved for the arcs and the additions. -/
def iterationTime (n : ℕ) : ℕ := 100 * (n + 1) + 1

/-- The iterations. Each one balances a node that had not been balanced, except the last one. -/
theorem wp_iterations (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hlv : R.IsLevel lv)
    (hlt : lv R.sink < R.k) (hc : σ.closed = ∅) (hs : σ.rest R.source = [])
    (hl : 0 < s.nat "b.l") (hk : σ.saved R + iterationTime R.k * (R.k + 1) + 1 ≤ k) :
    wp (.loop (𝟎 <ₙ "b.l") (advance ;; balance))
      (fun s' _ => R.IsBlockingFlow lv (s'.realArray "b.f")) s k := by
  refine wp_loop (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧
    (∀ y ∈ σ'.closed, σ'.e y = 0) ∧ σ'.rest R.source = [] ∧
      ((s'.nat "b.l" = 0 ∧ (∀ x < R.k, x ≠ R.source → x ≠ R.sink → σ'.e x = 0) ∧ 1 ≤ k') ∨
        (0 < s'.nat "b.l" ∧
          σ'.saved R + iterationTime R.k * (R.k + 1 - σ'.closed.card) + 1 ≤ k'))) ?_ ?_
  · exact ⟨σ, hG, hH, by simp [hc], hs, .inr ⟨hl, by simpa [hc] using hk⟩⟩
  · rintro s₁ k₁ ⟨σ₁, hG₁, hH₁, hc₁, hs₁, ⟨h0, he, hk₁⟩ | ⟨h0, hk₁⟩⟩
    · refine ⟨hk₁, fun hb => absurd h0 (Nat.pos_iff_ne_zero.1 hb), fun _ => ?_⟩
      rw [hH₁.f]
      exact hG₁.isBlockingFlow hR hs₁ he
    · refine ⟨by omega, fun _ => ?_, fun hb => absurd h0 hb⟩
      have hcard : σ₁.closed.card ≤ R.k := by
        have := Finset.card_le_card (s := σ₁.closed) (t := Finset.range R.k) fun x hx =>
          Finset.mem_range.2 (hG₁.closed_inner x hx).1
        rwa [Finset.card_range] at this
      obtain ⟨n, hn⟩ : ∃ n, R.k + 1 - σ₁.closed.card = n + 1 := ⟨R.k - σ₁.closed.card, by omega⟩
      rw [hn, Nat.mul_succ] at hk₁
      have hT : iterationTime R.k = 100 * (R.k + 1) + 1 := rfl
      rw [wp_seq]
      refine wp_mono (wp_advance hG₁ hH₁ hR hlt hc₁
        (D := 50 * (R.k + 1) + iterationTime R.k * n + 1) (by omega)) ?_
      rintro s₂ k₂ - ⟨σ₂, hG₂, hH₂, hc₂, he₂, hs₂, hp₂, hk₂⟩
      refine wp_mono (wp_balance hG₂ hH₂ hR hlv hlt he₂ hp₂ (D := iterationTime R.k * n + 1)
        (by omega)) ?_
      rintro s₃ k₃ - ⟨σ₃, hG₃, hH₃, hc₃, hr₃, hl₃, hk₃⟩
      refine ⟨σ₃, hG₃, hH₃, hc₃, by rw [hr₃, hs₂, hs₁], ?_⟩
      rcases hl₃ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, h2, by omega⟩
      · refine .inr ⟨h1, ?_⟩
        rw [hc₂] at h2
        have := Nat.mul_le_mul_left (iterationTime R.k)
          (show R.k + 1 - σ₃.closed.card ≤ n by omega)
        omega

/-- `blockingFlow` finds a blocking flow in the time `O(k² + A)`. -/
theorem findsBlockingFlow : FindsBlockingFlow blockingFlow fun k A => 1000 * (k ^ 2 + A) where
  writes := blockingFlow_writesIn
  spec R lv s hR hlv hlt h₁ h₂ := by
    have hk0 : 1 ≤ R.k := Nat.one_le_of_lt hR.source_lt
    have hk1 : R.k ≤ R.k * R.k := Nat.le_mul_self R.k
    have hT : iterationTime R.k * (R.k + 1) = 100 * (R.k * R.k) + 201 * R.k + 101 := by
      rw [iterationTime]; ring
    refine Within.of_wp ?_
    simp only [blockingFlow, wp_seq_eq]
    refine (within_initArcs (lv := lv) ⟨h₁, h₂⟩).wp (by rw [sq]; omega) ?_
    rintro s₁ k₁ ⟨hI₁, hf₁⟩ - hk₁
    refine (within_initNodes hI₁).wp (by rw [sq] at hk₁; omega) ?_
    rintro s₂ k₂ ⟨hI₂, hf₂, hn₂⟩ - hk₂
    rw [sq] at hk₁
    rw [wp_setNat]
    refine ⟨by omega, ?_⟩
    have hex : ∀ x, ∃ l : List ℕ, x < R.k → l.Nodup ∧ (∀ a, a ∈ l ↔ a < R.A ∧ R.tail a = x) ∧
        IsLinkedList (s₂.natArray "d.next") (s₂.natArray "d.first" x) l := fun x =>
      if hx : x < R.k then (hI₂.residual.lists x hx).imp fun _ h _ => h
      else ⟨[], fun hx' => absurd hx' hx⟩
    choose L hL using hex
    -- the state before the first arc is used
    have hG : Good R lv (initial (s₂.realArray "b.f") (s₂.realArray "b.e") L) :=
      good_initial hR (by rw [hf₂]; exact hf₁) (fun x hx => (hn₂ x hx).1)
        fun x hx => (hL x hx).2.1
    have hH : Holds R lv (s₂.setNat "b.m" 0)
        (initial (s₂.realArray "b.f") (s₂.realArray "b.e") L) := by
      refine ⟨hI₂.congr (agreeOff_setNat (mem_named "m" rfl) _), rfl, rfl, fun x hx => ?_,
        fun x hx => ?_, fun x hx => trivial⟩
      · simp [initial, (hn₂ x hx).2.1]
      · simpa [initial, (hn₂ x hx).2.2] using (hL x hx).2.2
    have hsaved : (initial (s₂.realArray "b.f") (s₂.realArray "b.e") L).saved R = 40 * R.A := by
      have h1 := size_lists hR (fun x hx => (hL x hx).1) fun x hx => (hL x hx).2.1
      have h2 : size R.k (fun _ => ([] : List (ℕ × ℝ))) = 0 := by simp [size]
      simp only [State.saved, initial, h1, h2, Nat.mul_zero, Nat.add_zero]
    refine wp_mono (wp_startSource hG hH hR rfl (D := iterationTime R.k * (R.k + 1) + 2)
      (by omega)) ?_
    rintro s₃ k₃ - ⟨σ, hG₃, hH₃, hc₃, hs₃, hk₃⟩
    rw [wp_setNat]
    exact ⟨by omega, wp_iterations hG₃ (hH₃.setNat (mem_named "l" rfl) (by simp) _) hR hlv hlt hc₃
      hs₃ (by simp) (by omega)⟩

/-- Karzanov's program for a blocking flow. -/
theorem exists_blockingFlow_program : ∃ (B : Program) (C : ℕ), B.IsAdditive ∧
    FindsBlockingFlow B fun k A => C * (k ^ 2 + A) :=
  ⟨blockingFlow, 1000, blockingFlow_isAdditive, findsBlockingFlow⟩

end External.Karzanov1974
