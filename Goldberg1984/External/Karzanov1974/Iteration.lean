module

public import Goldberg1984.External.Karzanov1974.Steps

/-! # The iterations

An iteration has two parts. First the nodes send their excess, in the order of the levels: a node
that keeps an excess has then passed over all its arcs, so that it is blocked. Then the nodes with
an excess in the last level that has some are balanced. Such a node had not been balanced before, by
Lemma 2 of the source, hence the theorem that each node is balanced at most once. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970 Function

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {s : Memory} {k : ℕ}
  {P : Program} {Q : Memory → ℕ → Prop} {x : ℕ}

/-- The test that a node is neither the source nor the sink. -/
theorem wp_ifInner (hH : Holds R lv s σ) (hsx : s.nat "b.x" = x) (hk : 3 ≤ k)
    (h : x ≠ R.source → x ≠ R.sink → ∀ k', k ≤ k' + 2 → wp P Q s k')
    (h' : x = R.source ∨ x = R.sink → ∀ k', k ≤ k' + 3 → Q s k') : wp (ifInner P) Q s k := by
  have h1 := hH.input.residual.source
  have h2 := hH.input.residual.sink
  simp only [ifInner, wp_cond, wp_skip, Test.Holds, NatExpr.eval, hsx, h1, h2]
  exact ⟨by omega, fun h3 => ⟨by omega, h' (.inl h3) _ (by omega)⟩, fun h3 => ⟨by omega,
    fun h4 => ⟨by omega, h' (.inr h4) _ (by omega)⟩, fun h4 => h h3 h4 _ (by omega)⟩⟩

/-- **The first part of an iteration.** Afterwards, a node with an excess has passed over all its
arcs. -/
theorem wp_advance (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid)
    (hlt : lv R.sink < R.k) (hc : ∀ y ∈ σ.closed, σ.e y = 0) {D : ℕ}
    (hk : σ.saved R + 50 * (R.k + 1) + D ≤ k) :
    wp advance (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ σ'.closed = σ.closed ∧
      (∀ y ∈ σ'.closed, σ'.e y = 0) ∧ σ'.rest R.source = σ.rest R.source ∧
      (∀ x < R.k, x ≠ R.source → x ≠ R.sink → 0 < σ'.e x → σ'.rest x = []) ∧
        σ'.saved R + D ≤ k') s k := by
  have hL := hH.input.levels
  have hck := hL.count_le
  refine wp_forLt (fun j s' k' => s'.natArray "d.q" = s.natArray "d.q" ∧ ∃ σ', Good R lv σ' ∧
    Holds R lv s' σ' ∧ σ'.closed = σ.closed ∧ (∀ y ∈ σ'.closed, σ'.e y = 0) ∧
      σ'.rest R.source = σ.rest R.source ∧ (∀ i < j, s.natArray "d.q" i ≠ R.source →
        s.natArray "d.q" i ≠ R.sink → 0 < σ'.e (s.natArray "d.q" i) →
          σ'.rest (s.natArray "d.q" i) = []) ∧
        σ'.saved R + 50 * (s.nat "d.c" - j) + 1 + D ≤ k') (by simp) rfl ?_ ?_ ?_
  · refine ⟨by omega, rfl, σ, hG, hH.setNat (mem_named "i" rfl) (by simp) _, rfl, hc, rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i), by omega⟩
  · rintro j s₁ k₁ hj hi hn ⟨hq, σ₁, hG₁, hH₁, hc₁, he₁, hr₁, hI, hk₁⟩
    have hx := hL.lt j hj
    obtain ⟨d, hd⟩ : ∃ d, s.nat "d.c" - j = d + 1 := ⟨s.nat "d.c" - j - 1, by omega⟩
    have hd' : s.nat "d.c" - (j + 1) = d := by omega
    rw [hd] at hk₁
    refine ⟨by omega, ?_⟩
    rw [wp_seq, wp_setNat]
    have hev : (NatExpr.get "d.q" (.reg "b.i")).eval s₁ = s.natArray "d.q" j := by
      simp only [NatExpr.eval, hi, hq]
    rw [hev]
    refine ⟨by omega, ?_⟩
    have hH₂ := hH₁.setNat (x := "b.x") (mem_named "x" rfl) (by simp) (s.natArray "d.q" j)
    refine wp_ifInner hH₂ (x := s.natArray "d.q" j) (by simp) (by omega) (fun h1 h2 k₂ hk₂ => ?_)
      fun h1 k₂ hk₂ => ?_
    · refine wp_call (wp_sendExcess hG₁ hH₂ hR hx h1 (by simp) (D := 50 * d + 4 + D) (by omega)) ?_
      rintro s₃ k₃ ⟨σ₃, hG₃, hH₃, hS, hdone, hk₃⟩ hF
      have hF₁ := hF.nat "b.i" (by simp [sendExcess, nextArc, tryArc, ifOpen, sendArc, record,
        Program.natWrites])
      have hF₂ := hF.nat "d.c" (by simp [sendExcess, nextArc, tryArc, ifOpen, sendArc, record,
        Program.natWrites])
      have hF₃ := hF.natArray "d.q" (by simp [sendExcess, nextArc, tryArc, ifOpen, sendArc, record,
        Program.natArrayWrites])
      refine ⟨hF₁.trans (by simpa using hi), hF₂.trans (by simpa using hn), by omega,
        hF₃.trans hq, σ₃, hG₃, hH₃.setNat (mem_named "i" rfl) (by simp) _, hS.closed.trans hc₁, ?_,
        (hS.rest _ h1.symm).trans hr₁, ?_, by rw [hd']; omega⟩
      · intro y hy
        rw [hS.closed] at hy
        rw [hS.e_closed y hy, he₁ y hy]
      · intro i hij hi₁ hi₂ hei
        rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
        · have hne : s.natArray "d.q" i ≠ s.natArray "d.q" j := fun h =>
            hij.ne (hL.injOn i (hij.trans hj) j hj h)
          have hle := hL.sorted i j hij.le hj
          rw [hS.rest _ hne]
          rw [hS.e _ hne (by omega)] at hei
          exact hI i hij hi₁ hi₂ hei
        · exact hdone.resolve_left (not_le.2 hei)
    · refine ⟨by simpa using hi, by simpa using hn, by omega, hq, σ₁, hG₁,
        hH₂.setNat (mem_named "i" rfl) (by simp) _, hc₁, he₁, hr₁, fun i hij hi₁ hi₂ hei => ?_,
        by rw [hd']; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · exact hI i hij hi₁ hi₂ hei
      · exact absurd h1 (not_or.2 ⟨hi₁, hi₂⟩)
  · rintro s₁ k₁ hi hn ⟨hq, σ₁, hG₁, hH₁, hc₁, he₁, hr₁, hI, hk₁⟩
    refine ⟨by omega, σ₁, hG₁, hH₁, hc₁, he₁, hr₁, fun x hx hx₁ hx₂ he => ?_, by omega⟩
    obtain ⟨i, hi, rfl⟩ := (hL.mem_iff x hx).1 ((hG₁.level_le hx hx₁ hx₂ he).trans_lt hlt)
    exact hI i hi hx₁ hx₂ he

/-- An addition that comes from the node at the place `i` is in the list of a node at a later
place. -/
theorem Good.exists_later (hG : Good R lv σ) (hL : HoldsLevels s R lv)
    (hlt : lv R.sink < R.k) {i : ℕ} (hi : i < s.nat "d.c") {w : ℕ} (hw : w < R.k) {p : ℕ × ℝ}
    (hp : p ∈ σ.fresh w) (ht : R.tail p.1 = s.natArray "d.q" i) :
    ∃ j, i < j ∧ j < s.nat "d.c" ∧ s.natArray "d.q" j = w ∧
      lv w = lv (s.natArray "d.q" i) + 1 := by
  obtain ⟨hl, rfl, -, -⟩ := hG.fresh_mem w hw p hp
  have h1 := hl.2.2.1
  have h2 := hl.2.2.2
  obtain ⟨j, hj, hjw⟩ := (hL.mem_iff _ hw).1 (by omega)
  refine ⟨j, ?_, hj, hjw, by rw [h1, ht]⟩
  by_contra hij
  have h3 := hL.sorted j i (not_lt.1 hij) hi
  rw [hjw, ← ht] at h3
  omega

/-- What holds during the second part of an iteration, in the state `σ'`, when the places from `i`
on have been visited. The level `l` is that of the nodes that are balanced, or `0` before it is
known. The iteration started in the state `σ`, and the nodes are listed in the memory `s`. -/
structure Balancing (R : Residual) (lv : ℕ → ℕ) (s : Memory) (σ : State) (i l : ℕ)
    (σ' : State) : Prop where
  good : Good R lv σ'
  closed : ∀ y ∈ σ'.closed, σ'.e y = 0
  rest : σ'.rest = σ.rest
  /-- A node with an excess, of the level `l` or after it, has passed over all its arcs. -/
  passed : ∀ x < R.k, x ≠ R.source → x ≠ R.sink → l = 0 ∨ l ≤ lv x → 0 < σ'.e x →
    σ'.rest x = []
  /-- The nodes that have been visited, of the level `l` or after it, have no excess. -/
  visited : ∀ j, i ≤ j → j < s.nat "d.c" → l = 0 ∨ l ≤ lv (s.natArray "d.q" j) →
    σ'.fresh (s.natArray "d.q" j) = [] ∧ (s.natArray "d.q" j ≠ R.source →
      s.natArray "d.q" j ≠ R.sink → σ'.e (s.natArray "d.q" j) = 0)
  /-- The nodes that have not been visited are of the level `l` or before it. -/
  before : ∀ j < i, l = 0 ∨ lv (s.natArray "d.q" j) ≤ l
  card_le : σ.closed.card ≤ σ'.closed.card
  card_lt : l = 0 ∨ σ.closed.card < σ'.closed.card

variable {σ' : State} {i l : ℕ}

/-- No list has an addition that comes from the next node to visit, if this node is of the level `l`
or after it. -/
theorem Balancing.tail_ne (h : Balancing R lv s σ (i + 1) l σ') (hL : HoldsLevels s R lv)
    (hlt : lv R.sink < R.k) (hi : i < s.nat "d.c") (hl : l = 0 ∨ l ≤ lv (s.natArray "d.q" i)) :
    ∀ w < R.k, ∀ p ∈ σ'.fresh w, R.tail p.1 ≠ s.natArray "d.q" i := by
  intro w hw p hp ht
  obtain ⟨j, hij, hj, rfl, hlv⟩ := h.good.exists_later hL hlt hi hw hp ht
  rw [(h.visited j hij hj (hl.imp_right fun hl => by omega)).1] at hp
  exact List.not_mem_nil hp

/-- Nothing is done at a node of a level before `l`. -/
theorem Balancing.skip (h : Balancing R lv s σ (i + 1) l σ')
    (hl : ¬ (l = 0 ∨ l ≤ lv (s.natArray "d.q" i))) : Balancing R lv s σ i l σ' := by
  refine { h with visited := fun j hij hj hlj => ?_,
                  before := fun j hj => h.before j (hj.trans (Nat.lt_succ_self i)) }
  rcases hij.eq_or_lt with rfl | hij
  · exact absurd hlj hl
  · exact h.visited j hij hj hlj

/-- At a node without excess of the level `l` or after it, the additions are forgotten. -/
theorem Balancing.forget (h : Balancing R lv s σ (i + 1) l σ') (hL : HoldsLevels s R lv)
    (hlt : lv R.sink < R.k) (hi : i < s.nat "d.c") (hl : l = 0 ∨ l ≤ lv (s.natArray "d.q" i))
    (he : s.natArray "d.q" i ≠ R.source → s.natArray "d.q" i ≠ R.sink →
      σ'.e (s.natArray "d.q" i) = 0) :
    Balancing R lv s σ i l (σ'.forget (s.natArray "d.q" i)) := by
  refine ⟨h.good.forget (hL.lt i hi) fun h1 h2 => ⟨he h1 h2, h.tail_ne hL hlt hi hl⟩, h.closed,
    h.rest, h.passed, fun j hij hj hlj => ?_,
    fun j hj => h.before j (hj.trans (Nat.lt_succ_self i)), h.card_le, h.card_lt⟩
  simp only [State.forget]
  rcases hij.eq_or_lt with rfl | hij
  · exact ⟨update_self .., he⟩
  · have hne : s.natArray "d.q" j ≠ s.natArray "d.q" i := fun hq =>
      hij.ne (hL.injOn i hi j hj hq.symm)
    rw [update_of_ne hne]
    exact h.visited j hij hj hlj

/-- A node with an excess is balanced, in the last level that has one. It had not been balanced
before: this is the theorem of the source. -/
theorem Balancing.node (h : Balancing R lv s σ (i + 1) l σ') (hL : HoldsLevels s R lv)
    (hlv : R.IsLevel lv) (hi : i < s.nat "d.c")
    (hl : l = 0 ∨ l = lv (s.natArray "d.q" i)) (hx₁ : s.natArray "d.q" i ≠ R.source)
    (he : 0 < σ'.e (s.natArray "d.q" i)) {σ₂ : State} (hG₂ : Good R lv σ₂)
    (hS : Returned lv (s.natArray "d.q" i) (σ'.close (s.natArray "d.q" i)) σ₂)
    (he₂ : σ₂.e (s.natArray "d.q" i) = 0) (hf₂ : σ₂.fresh (s.natArray "d.q" i) = []) :
    Balancing R lv s σ i (lv (s.natArray "d.q" i)) σ₂ := by
  have hx := hL.lt i hi
  have hnot : s.natArray "d.q" i ∉ σ'.closed := fun hm => he.ne' (h.closed _ hm)
  have hcard : σ₂.closed.card = σ'.closed.card + 1 := by
    rw [hS.closed, State.close, Finset.card_insert_of_notMem hnot]
  have hle := h.card_le
  have hpos : lv (s.natArray "d.q" i) ≠ 0 := fun h0 => hx₁ (hlv.eq_source _ hx h0)
  have hl' : ∀ m, lv (s.natArray "d.q" i) = 0 ∨ lv (s.natArray "d.q" i) ≤ m → l = 0 ∨ l ≤ m :=
    fun m hm => hl.imp_right fun hl => by omega
  refine ⟨hG₂, fun y hy => ?_, hS.rest.trans h.rest, fun y hy hy₁ hy₂ hly hey => ?_,
    fun j hij hj hlj => ?_, fun j hj => .inr (hL.sorted j i hj.le hi), by omega, .inr (by omega)⟩
  · by_cases hyx : y = s.natArray "d.q" i
    · rw [hyx, he₂]
    · rw [hS.closed] at hy
      rw [hS.e_closed y hy hyx]
      exact h.closed y ((Finset.mem_insert.1 hy).resolve_left hyx)
  · have hyx : y ≠ s.natArray "d.q" i := fun hyx => hey.ne' (hyx ▸ he₂)
    rw [hS.e y hyx (by omega)] at hey
    rw [hS.rest]
    exact h.passed y hy hy₁ hy₂ (hl' _ hly) hey
  · rcases hij.eq_or_lt with rfl | hij
    · exact ⟨hf₂, fun _ _ => he₂⟩
    · have hne : s.natArray "d.q" j ≠ s.natArray "d.q" i := fun hq =>
        hij.ne (hL.injOn i hi j hj hq.symm)
      rw [hS.fresh _ hne, hS.e _ hne (by omega)]
      exact h.visited j hij hj (hl' _ hlj)

/-- **The second part of an iteration.** Either no node has an excess, and `b.l` is `0`, or a node
that had not been balanced is balanced. -/
theorem wp_balance (hG : Good R lv σ) (hH : Holds R lv s σ) (hR : R.Valid) (hlv : R.IsLevel lv)
    (hlt : lv R.sink < R.k) (hc : ∀ y ∈ σ.closed, σ.e y = 0)
    (hp : ∀ x < R.k, x ≠ R.source → x ≠ R.sink → 0 < σ.e x → σ.rest x = []) {D : ℕ}
    (hk : σ.saved R + 50 * (R.k + 1) + D ≤ k) :
    wp balance (fun s' k' => ∃ σ', Good R lv σ' ∧ Holds R lv s' σ' ∧ (∀ y ∈ σ'.closed, σ'.e y = 0) ∧
      σ'.rest = σ.rest ∧ (s'.nat "b.l" = 0 ∧ (∀ x < R.k, x ≠ R.source → x ≠ R.sink → σ'.e x = 0) ∨
        0 < s'.nat "b.l" ∧ σ.closed.card < σ'.closed.card) ∧ σ'.saved R + D ≤ k') s k := by
  have hL := hH.input.levels
  have hck := hL.count_le
  simp only [balance, wp_seq_eq, wp_setNat, NatExpr.eval, Memory.nat_setNat, String.reduceEq,
    ite_false]
  refine ⟨by omega, by omega, ?_⟩
  refine wp_loop (fun s' k' => s'.natArray "d.q" = s.natArray "d.q" ∧ ∃ σ' i, i ≤ s.nat "d.c" ∧
    s'.nat "b.i" = i ∧ Balancing R lv s σ i (s'.nat "b.l") σ' ∧ Holds R lv s' σ' ∧
      σ'.saved R + 50 * i + 1 + D ≤ k') ?_ ?_
  · refine ⟨rfl, σ, s.nat "d.c", le_rfl, by simp, ?_, (hH.setNat (mem_named "l" rfl)
      (by simp) _).setNat (mem_named "i" rfl) (by simp) _, by omega⟩
    exact ⟨hG, hc, rfl, fun x hx hx₁ hx₂ _ => hp x hx hx₁ hx₂,
      fun j hij hj => absurd hj (not_lt.2 hij), fun _ _ => .inl (by simp), le_rfl, .inl (by simp)⟩
  · rintro s₁ k₁ ⟨hq, σ₁, i, hic, hi, hB, hH₁, hk₁⟩
    refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 :=
        ⟨i - 1, by have : 0 < s₁.nat "b.i" := hb; omega⟩
      have hic' : i < s.nat "d.c" := hic
      have hx := hL.lt i hic'
      have hH₂ := (hH₁.setNat (x := "b.i") (mem_named "i" rfl) (by simp) i).setNat (x := "b.x")
        (mem_named "x" rfl) (by simp) (s.natArray "d.q" i)
      have hlx := hH₂.input.levels.level _ hx
      simp only [wp_seq_eq, wp_setNat, NatExpr.eval, hi, Nat.add_sub_cancel, Memory.nat_setNat,
        Memory.natArray_setNat, ite_true, hq]
      refine ⟨by omega, by omega, ?_⟩
      -- the next state when nothing has to be done at the node
      have hstay : (s.natArray "d.q" i ≠ R.source → s.natArray "d.q" i ≠ R.sink →
          σ₁.e (s.natArray "d.q" i) = 0) ∨ ¬ (s₁.nat "b.l" = 0 ∨
            s₁.nat "b.l" ≤ lv (s.natArray "d.q" i)) → ∃ σ', Balancing R lv s σ i (s₁.nat "b.l") σ' ∧
              Holds R lv ((s₁.setNat "b.i" i).setNat "b.x" (s.natArray "d.q" i)) σ' ∧
                σ'.saved R ≤ σ₁.saved R := by
        intro he
        by_cases hl : s₁.nat "b.l" = 0 ∨ s₁.nat "b.l" ≤ lv (s.natArray "d.q" i)
        · exact ⟨_, hB.forget hL hlt hic' hl (he.resolve_right (not_not.2 hl)), hH₂.forget _,
            State.saved_forget hx⟩
        · exact ⟨σ₁, hB.skip hl, hH₂, le_rfl⟩
      refine wp_ifInner hH₂ (x := s.natArray "d.q" i) (by simp) (by omega)
        (fun h1 h2 k₂ hk₂ => ?_) fun h1 k₂ hk₂ => ?_
      · rw [wp_cond]
        refine ⟨by omega, fun he => ?_, fun he => ?_⟩
        · have he₁ : 0 < σ₁.e (s.natArray "d.q" i) := by
            simpa [hH₂.e, Test.Holds, RealExpr.eval] using he
          -- the balancing of the node
          have hbal : (s₁.nat "b.l" = 0 ∨ s₁.nat "b.l" = lv (s.natArray "d.q" i)) → ∀ t k₃,
              Holds R lv t σ₁ → t.nat "b.x" = s.natArray "d.q" i → t.nat "b.i" = i →
                t.nat "b.l" = lv (s.natArray "d.q" i) → t.natArray "d.q" = s.natArray "d.q" →
                  k₂ ≤ k₃ + 4 → wp balanceNode (fun s' k' => s'.natArray "d.q" = s.natArray "d.q" ∧
                    ∃ σ' i, i ≤ s.nat "d.c" ∧ s'.nat "b.i" = i ∧
                      Balancing R lv s σ i (s'.nat "b.l") σ' ∧ Holds R lv s' σ' ∧
                        σ'.saved R + 50 * i + 1 + D ≤ k') t k₃ := by
            intro hl t k₃ ht hx' hi' hl' hq' hk₃
            have hl₁ := hl.imp_right le_of_eq
            refine wp_call (wp_balanceNode hB.good ht hR hx h1 h2 hx'
              (hB.passed _ hx h1 h2 hl₁ he₁) (hB.tail_ne hL hlt hic' hl₁)
              (D := 50 * i + 1 + D) (by omega)) ?_
            rintro s' k' ⟨σ₂, hG₂, hH₃, hS, he₂, hf₂, hk'⟩ hF
            have hF₁ := hF.nat "b.i" (by simp [balanceNode, undoLast, undoArc, Program.natWrites])
            have hF₂ := hF.nat "b.l" (by simp [balanceNode, undoLast, undoArc, Program.natWrites])
            have hF₃ := hF.natArray "d.q"
              (by simp [balanceNode, undoLast, undoArc, Program.natArrayWrites])
            refine ⟨hF₃.trans hq', σ₂, i, hic'.le, hF₁.trans hi', ?_, hH₃, by omega⟩
            rw [hF₂, hl']
            exact hB.node hL hlv hic' hl h1 he₁ hG₂ hS he₂ hf₂
          simp only [wp_seq_eq, wp_cond, wp_setNat, wp_skip, Test.Holds, NatExpr.eval,
            Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_true, ite_false]
            at hlx ⊢
          rw [hlx]
          refine ⟨by omega, fun h0 => ⟨by omega, by omega, fun _ => ?_,
            fun hne => absurd trivial hne⟩,
            fun h0 => ⟨by omega, by omega, fun hl => ?_, fun hl => ⟨by omega, ?_⟩⟩⟩
          · exact hbal (.inl h0) _ _ (hH₂.setNat (mem_named "l" rfl) (by simp) _) (by simp)
              (by simp) (by simp) hq (by omega)
          · exact hbal (.inr hl) _ _ hH₂ (by simp) (by simp) (by simpa using hl) hq (by omega)
          · -- the node is of a level before the last one
            have hle := (hB.before i (Nat.lt_succ_self i)).resolve_left h0
            obtain ⟨σ₂, hB₂, hH₃, hk₃⟩ := hstay (.inr (not_or.2 ⟨h0, by omega⟩))
            exact ⟨hq, σ₂, i, hic'.le, by simp, by simpa using hB₂, hH₃, by omega⟩
        · rw [wp_skip]
          have he₁ : ¬ 0 < σ₁.e (s.natArray "d.q" i) := by
            simpa [hH₂.e, Test.Holds, RealExpr.eval] using he
          obtain ⟨σ₂, hB₂, hH₃, hk₃⟩ := hstay (.inl fun _ _ =>
            (not_lt.1 he₁).antisymm (hB.good.excess_nonneg _ hx h1 h2))
          exact ⟨by omega, hq, σ₂, i, hic'.le, by simp, by simpa using hB₂, hH₃, by omega⟩
      · obtain ⟨σ₂, hB₂, hH₃, hk₃⟩ := hstay (.inl fun h2 h3 => absurd h1 (not_or.2 ⟨h2, h3⟩))
        exact ⟨hq, σ₂, i, hic'.le, by simp, by simpa using hB₂, hH₃, by omega⟩
    · have hi0 : i = 0 := by simpa [hi] using hb
      subst hi0
      refine ⟨σ₁, hB.good, hH₁, hB.closed, hB.rest, ?_, by omega⟩
      rcases Nat.eq_zero_or_pos (s₁.nat "b.l") with h0 | h0
      · refine .inl ⟨h0, fun x hx hx₁ hx₂ => ?_⟩
        by_contra he
        have he' := lt_of_le_of_ne (hB.good.excess_nonneg x hx hx₁ hx₂) (Ne.symm he)
        obtain ⟨j, hj, rfl⟩ := (hL.mem_iff x hx).1
          ((hB.good.level_le hx hx₁ hx₂ he').trans_lt hlt)
        exact he ((hB.visited j (Nat.zero_le j) hj (.inl h0)).2 hx₁ hx₂)
      · exact .inr ⟨h0, hB.card_lt.resolve_left h0.ne'⟩

end External.Karzanov1974
