module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Preflows in the layered network

The states that Karzanov's algorithm goes through, and its elementary steps, as mathematics. A state
has a function `f` on the arcs, the excess of each node (what enters it minus what leaves it), the
set of the nodes that have been balanced, whose entering arcs are closed, and for each node two
lists: the arcs that leave it and may still take flow (`ā(x)` in the source), and its additions
(the end of `β_Δ(x)` in the source), of which those made since the last time that the node had no
excess are kept, the last one first.

`Good` collects what holds in every state: the properties P1 and P2 of a preflow, the reason why a
node that is out of arcs is blocked, and the bound that gives the source's Lemma 2. The elementary
steps are to send flow on an arc, to pass over an arc, to close a node, to undo an addition, and to
forget the additions of a node without excess. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970 Function

/-! ### Additions -/

/-- The sum of the amounts of the additions `(a, δ)` of the list whose arc satisfies `P`. -/
noncomputable def amount (P : ℕ → Prop) [DecidablePred P] (l : List (ℕ × ℝ)) : ℝ :=
  (l.map fun p => if P p.1 then p.2 else 0).sum

section Amount

variable {P : ℕ → Prop} [DecidablePred P] {l : List (ℕ × ℝ)}

@[simp] theorem amount_nil : amount P [] = 0 := by simp [amount]

@[simp] theorem amount_cons (p : ℕ × ℝ) :
    amount P (p :: l) = (if P p.1 then p.2 else 0) + amount P l := by simp [amount]

theorem amount_nonneg (h : ∀ p ∈ l, 0 ≤ p.2) : 0 ≤ amount P l := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [h p hp, le_rfl]

theorem amount_eq_zero (h : ∀ p ∈ l, ¬ P p.1) : amount P l = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp [h p hp]

end Amount

/-- The change of a sum when one of its terms changes. -/
theorem sum_apply_update {α : Type*} (g : α → ℝ) (F : ℕ → α) {k w : ℕ} (hw : w < k) (v : α) :
    ∑ i ∈ Finset.range k, g (update F w v i) =
      ∑ i ∈ Finset.range k, g (F i) + (g v - g (F w)) := by
  have hw' := Finset.mem_range.2 hw
  rw [← Finset.add_sum_erase _ _ hw', ← Finset.add_sum_erase _ _ hw', update_self,
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- The change of the flow through a node when the flow in one arc changes. -/
theorem sum_filter_update (g : ℕ → ℕ) (f : ℕ → ℝ) {A a : ℕ} (ha : a < A) (v : ℝ) (x : ℕ) :
    ∑ i ∈ Finset.range A with g i = x, update f a v i =
      ∑ i ∈ Finset.range A with g i = x, f i + if g a = x then v - f a else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 ha),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 ha), update_self,
    Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  split_ifs <;> ring

/-! ### States -/

/-- A state of the algorithm. -/
structure State where
  /-- The function on the arcs, `g_i` or `g_i` after the balancing in the source. -/
  f : ℕ → ℝ
  /-- The excess of the nodes. -/
  e : ℕ → ℝ
  /-- The nodes that have been balanced. The arcs that enter them are the closed arcs. -/
  closed : Finset ℕ
  /-- The arcs that leave the node and have not been passed over, in their order. -/
  rest : ℕ → List ℕ
  /-- The additions to the arcs that enter the node, with their amounts, since the last time that
  the node was seen without excess. The last addition comes first. -/
  fresh : ℕ → List (ℕ × ℝ)

variable {R : Residual} {lv : ℕ → ℕ} {σ : State} {a x : ℕ} {ε δ : ℝ} {l : List ℕ}

/-- The node `x` is blocked by `f`: each path of the layered network from `x` to the sink has a
saturated arc. -/
def Blocked (R : Residual) (lv : ℕ → ℕ) (f : ℕ → ℝ) (x : ℕ) : Prop :=
  ¬ Relation.ReflTransGen
    (fun x y => ∃ a, R.IsLayered lv a ∧ R.tail a = x ∧ R.head a = y ∧ f a < R.r a) x R.sink

/-- What holds in every state of the algorithm. -/
structure Good (R : Residual) (lv : ℕ → ℕ) (σ : State) : Prop where
  /-- P1: the values are at least `0`. -/
  nonneg : ∀ a < R.A, 0 ≤ σ.f a
  /-- P1: the values are at most the capacities. -/
  le : ∀ a < R.A, σ.f a ≤ R.r a
  /-- Only the arcs of the layered network are used. -/
  layered : ∀ a < R.A, σ.f a ≠ 0 → R.IsLayered lv a
  /-- The excess of a node. -/
  excess : ∀ x < R.k, x ≠ R.source → x ≠ R.sink → σ.e x =
    ∑ a ∈ Finset.range R.A with R.head a = x, σ.f a -
      ∑ a ∈ Finset.range R.A with R.tail a = x, σ.f a
  /-- P2: at least as much enters a node as leaves it. -/
  excess_nonneg : ∀ x < R.k, x ≠ R.source → x ≠ R.sink → 0 ≤ σ.e x
  /-- The remaining arcs of a node leave it. -/
  rest_mem : ∀ x < R.k, ∀ a ∈ σ.rest x, a < R.A ∧ R.tail a = x
  /-- An arc that has been passed over is saturated or closed. -/
  passed : ∀ a, R.IsLayered lv a → a ∉ σ.rest (R.tail a) →
    σ.f a = R.r a ∨ R.head a ∈ σ.closed
  /-- A closed node is neither the source nor the sink. -/
  closed_inner : ∀ x ∈ σ.closed, x < R.k ∧ x ≠ R.source ∧ x ≠ R.sink
  /-- A closed node has passed over all its arcs. -/
  closed_rest : ∀ x ∈ σ.closed, σ.rest x = []
  /-- The additions in the list of a node are to arcs that enter it, and do not come from closed
  nodes. -/
  fresh_mem : ∀ w < R.k, ∀ p ∈ σ.fresh w, R.IsLayered lv p.1 ∧ R.head p.1 = w ∧ 0 ≤ p.2 ∧
    R.tail p.1 ∉ σ.closed
  /-- An arc has at least the flow of its additions. -/
  fresh_le : ∀ a < R.A, amount (· = a) (σ.fresh (R.head a)) ≤ σ.f a
  /-- The excess of a node, with the amounts that it sent, is at most what it received. -/
  excess_le : ∀ x < R.k, x ≠ R.source → x ≠ R.sink →
    σ.e x + ∑ w ∈ Finset.range R.k, amount (R.tail · = x) (σ.fresh w) ≤
      amount (fun _ => True) (σ.fresh x)

/-- A node that has passed over all its arcs is blocked. This gives P3 for the nodes with an excess
that they cannot send, P4 for the source, and the statement 2° for the closed arcs. -/
theorem Good.blocked (h : Good R lv σ) (hx : x ≠ R.sink) (hr : σ.rest x = []) :
    Blocked R lv σ.f x := by
  intro hp
  have key : ∀ y, Relation.ReflTransGen
      (fun x y => ∃ a, R.IsLayered lv a ∧ R.tail a = x ∧ R.head a = y ∧ σ.f a < R.r a) x y →
        y ≠ R.sink ∧ σ.rest y = [] := by
    intro y hy
    induction hy with
    | refl => exact ⟨hx, hr⟩
    | tail _ hstep ih =>
      obtain ⟨a, ha, rfl, rfl, hlt⟩ := hstep
      rcases h.passed a ha (by simp [ih.2]) with hs | hc
      · exact absurd hs hlt.ne
      · exact ⟨(h.closed_inner _ hc).2.2, h.closed_rest _ hc⟩
  exact (key _ hp).1 rfl

/-- A preflow without excess, of which the source has passed over all its arcs, is a blocking
flow. -/
theorem Good.isBlockingFlow (h : Good R lv σ) (hR : R.Valid) (hs : σ.rest R.source = [])
    (he : ∀ x < R.k, x ≠ R.source → x ≠ R.sink → σ.e x = 0) : R.IsBlockingFlow lv σ.f where
  nonneg := h.nonneg
  le := h.le
  layered := h.layered
  conservation x hx hx₁ hx₂ := by
    have := h.excess x hx hx₁ hx₂
    rw [he x hx hx₁ hx₂] at this
    exact (sub_eq_zero.1 this.symm)
  blocking := h.blocked hR.source_ne_sink hs

/-- A node with an excess is at most as far as the sink. -/
theorem Good.level_le (h : Good R lv σ) (hx : x < R.k) (hx₁ : x ≠ R.source) (hx₂ : x ≠ R.sink)
    (he : 0 < σ.e x) : lv x ≤ lv R.sink := by
  rw [h.excess x hx hx₁ hx₂] at he
  have h0 : 0 ≤ ∑ a ∈ Finset.range R.A with R.tail a = x, σ.f a :=
    Finset.sum_nonneg fun a ha => h.nonneg a (by simpa using (Finset.mem_filter.1 ha).1)
  have h1 : ∑ a ∈ Finset.range R.A with R.head a = x, σ.f a ≠ 0 := by linarith
  obtain ⟨a, ha, hfa⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨haA, rfl⟩ := Finset.mem_filter.1 ha
  have := h.layered a (Finset.mem_range.1 haA) hfa
  have h2 := this.2.2.1
  have h3 := this.2.2.2
  omega

/-- The state in which nothing has been sent. The functions `f` and `e` are `0` on the arcs and on
the nodes. -/
def initial (f e : ℕ → ℝ) (L : ℕ → List ℕ) : State where
  f := f
  e := e
  closed := ∅
  rest := L
  fresh _ := []

/-- The function `0` is a good state when no arc has been passed over. -/
theorem good_initial (hR : R.Valid) {f e : ℕ → ℝ} {L : ℕ → List ℕ} (hf : ∀ a < R.A, f a = 0)
    (he : ∀ x < R.k, e x = 0) (hL : ∀ x < R.k, ∀ a, a ∈ L x ↔ a < R.A ∧ R.tail a = x) :
    Good R lv (initial f e L) where
  nonneg a ha := (hf a ha).ge
  le a ha := (hf a ha).trans_le (hR.r_nonneg a ha)
  layered a ha h := absurd (hf a ha) h
  excess x hx _ _ := by
    simp only [initial]
    rw [he x hx, Finset.sum_eq_zero fun a ha => hf a (by simpa using (Finset.mem_filter.1 ha).1),
      Finset.sum_eq_zero fun a ha => hf a (by simpa using (Finset.mem_filter.1 ha).1), sub_zero]
  excess_nonneg x hx _ _ := (he x hx).ge
  rest_mem x hx a ha := (hL x hx a).1 ha
  passed a ha h := absurd ((hL _ (hR.tail_lt a ha.1) a).2 ⟨ha.1, rfl⟩) h
  closed_inner x hx := absurd hx (Finset.notMem_empty x)
  closed_rest x hx := absurd hx (Finset.notMem_empty x)
  fresh_mem w hw p hp := absurd hp List.not_mem_nil
  fresh_le a ha := by simp [initial, hf a ha]
  excess_le x hx _ _ := by simp [initial, he x hx]

/-! ### The elementary steps -/

/-- The amount `ε` is added to the arc `a`, and `l` is the list of the arcs that its tail has not
passed over. -/
noncomputable def State.send (R : Residual) (σ : State) (a : ℕ) (ε : ℝ) (l : List ℕ) : State where
  f := update σ.f a (σ.f a + ε)
  e := update (update σ.e (R.tail a) (σ.e (R.tail a) - ε)) (R.head a) (σ.e (R.head a) + ε)
  closed := σ.closed
  rest := update σ.rest (R.tail a) l
  fresh := update σ.fresh (R.head a) ((a, ε) :: σ.fresh (R.head a))

/-- The excess of the nodes after flow is sent. -/
theorem State.send_e (hR : R.Valid) (ha : a < R.A) (y : ℕ) : (σ.send R a ε l).e y =
    σ.e y - (if R.tail a = y then ε else 0) + (if R.head a = y then ε else 0) := by
  have hne := hR.tail_ne_head a ha
  simp only [State.send, update_apply]
  rcases eq_or_ne y (R.head a) with rfl | hy
  · simp [hne]
  · rcases eq_or_ne y (R.tail a) with rfl | hy'
    · simp [hy, hy.symm]
    · simp [hy, hy', hy.symm, hy'.symm]

/-- Flow is sent on the first remaining arc `a` of a node: at most the excess of the node and the
residual capacity of the arc, which is passed over only if it is saturated. -/
theorem Good.send (h : Good R lv σ) (hR : R.Valid) (hr : σ.rest (R.tail a) = a :: l)
    (ha : R.IsLayered lv a) (hc : R.head a ∉ σ.closed) (hε : 0 ≤ ε) (hle : ε ≤ R.r a - σ.f a)
    (hx : R.tail a ≠ R.source → ε ≤ σ.e (R.tail a)) {l' : List ℕ}
    (hl : l' = a :: l ∨ l' = l ∧ ε = R.r a - σ.f a) : Good R lv (σ.send R a ε l') := by
  have haA := ha.1
  have htk := hR.tail_lt a haA
  have hhk := hR.head_lt a haA
  have hne := hR.tail_ne_head a haA
  have htc : R.tail a ∉ σ.closed := fun hm => by simpa [hr] using h.closed_rest _ hm
  have hf : ∀ b, (σ.send R a ε l').f b = σ.f b + if b = a then ε else 0 := by
    intro b
    simp only [State.send, update_apply]
    split_ifs with hb
    · rw [hb]
    · ring
  have hsub : ∀ b ∈ l', b ∈ σ.rest (R.tail a) := by
    intro b hb
    rcases hl with rfl | ⟨rfl, -⟩
    · rwa [hr]
    · rw [hr]
      exact List.mem_cons_of_mem a hb
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb hfb => ?_, fun x hx hx₁ hx₂ => ?_,
    fun x hxk hx₁ hx₂ => ?_, fun x hx b hb => ?_, fun b hb hbr => ?_, h.closed_inner,
    fun x hx => ?_, fun w hw p hp => ?_, fun b hb => ?_, fun x hx hx₁ hx₂ => ?_⟩
  · rw [hf]
    have := h.nonneg b hb
    split_ifs <;> linarith
  · rw [hf]
    have := h.le b hb
    split_ifs with hba
    · subst hba; linarith
    · linarith
  · by_cases hba : b = a
    · exact hba ▸ ha
    · rw [hf, ite_eq_right hba, add_zero] at hfb
      exact h.layered b hb hfb
  · rw [State.send_e hR haA, h.excess x hx hx₁ hx₂]
    simp only [State.send]
    rw [sum_filter_update R.head σ.f haA, sum_filter_update R.tail σ.f haA]
    simp only [add_sub_cancel_left]
    ring
  · rw [State.send_e hR haA]
    have h0 := h.excess_nonneg x hxk hx₁ hx₂
    by_cases h1 : R.tail a = x
    · have := hx (h1 ▸ hx₁)
      rw [h1] at this
      rw [ite_eq_left h1]
      split_ifs <;> linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  · by_cases hxa : x = R.tail a
    · subst hxa
      simp only [State.send, update_self] at hb
      exact h.rest_mem _ hx b (hsub b hb)
    · simp only [State.send, update_of_ne hxa] at hb
      exact h.rest_mem x hx b hb
  · by_cases hba : b = a
    · subst hba
      simp only [State.send, update_self] at hbr ⊢
      rcases hl with rfl | ⟨rfl, hε'⟩
      · simp at hbr
      · left; linarith
    · rw [hf, ite_eq_right hba, add_zero]
      refine h.passed b hb fun hb' => hbr ?_
      by_cases hta : R.tail b = R.tail a
      · simp only [State.send, hta, update_self]
        rw [hta, hr] at hb'
        have hbl : b ∈ l := (List.mem_cons.1 hb').resolve_left hba
        rcases hl with rfl | ⟨rfl, -⟩
        · exact List.mem_cons_of_mem a hbl
        · exact hbl
      · simpa only [State.send, update_of_ne hta] using hb'
  · have : x ≠ R.tail a := fun hxa => htc (hxa ▸ hx)
    simp only [State.send, update_of_ne this]
    exact h.closed_rest x hx
  · by_cases hwa : w = R.head a
    · subst hwa
      simp only [State.send, update_self] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨ha, rfl, hε, htc⟩
      · exact h.fresh_mem _ hw p hp
    · simp only [State.send, update_of_ne hwa] at hp
      exact h.fresh_mem w hw p hp
  · rw [hf]
    have h0 := h.fresh_le b hb
    by_cases hba : b = a
    · subst hba
      simp only [State.send, update_self, amount_cons, ite_true]
      linarith
    · rw [ite_eq_right hba, add_zero]
      by_cases hhb : R.head b = R.head a
      · rw [hhb] at h0
        simp only [State.send, hhb, update_self, amount_cons, ite_eq_right (Ne.symm hba), zero_add]
        exact h0
      · simpa only [State.send, update_of_ne hhb] using h0
  · rw [State.send_e hR haA]
    have h0 := h.excess_le x hx hx₁ hx₂
    simp only [State.send]
    rw [sum_apply_update (amount (R.tail · = x)) σ.fresh hhk]
    simp only [amount_cons]
    by_cases h1 : R.head a = x
    · subst h1
      simp only [ite_eq_right hne, ite_true, update_self, amount_cons]
      linarith
    · rw [update_of_ne (Ne.symm h1), ite_eq_right h1]
      linarith

/-- The first remaining arc of a node is passed over when it is not in the layered network, or is
closed. -/
def State.pass (σ : State) (x : ℕ) (l : List ℕ) : State := { σ with rest := update σ.rest x l }

/-- Passing over such an arc keeps the state good. -/
theorem Good.pass (h : Good R lv σ) (hr : σ.rest x = a :: l)
    (ha : R.IsLayered lv a → R.head a ∈ σ.closed) : Good R lv (σ.pass x l) := by
  have hc : x ∉ σ.closed := fun hm => by simpa [hr] using h.closed_rest _ hm
  refine { h with rest_mem := fun y hy b hb => ?_, passed := fun b hb hbr => ?_,
                  closed_rest := fun y hy => ?_ }
  · by_cases hyx : y = x
    · subst hyx
      simp only [State.pass, update_self] at hb
      exact h.rest_mem y hy b (by rw [hr]; exact List.mem_cons_of_mem a hb)
    · simp only [State.pass, update_of_ne hyx] at hb
      exact h.rest_mem y hy b hb
  · by_cases hba : b = a
    · subst hba
      exact .inr (ha hb)
    · refine h.passed b hb fun hb' => hbr ?_
      by_cases htx : R.tail b = x
      · simp only [State.pass, htx, update_self]
        rw [htx, hr] at hb'
        exact (List.mem_cons.1 hb').resolve_left hba
      · simpa only [State.pass, update_of_ne htx] using hb'
  · have : y ≠ x := fun hyx => hc (hyx ▸ hy)
    simp only [State.pass, update_of_ne this]
    exact h.closed_rest y hy

/-- The arcs that enter the node `x` are closed. -/
def State.close (σ : State) (x : ℕ) : State := { σ with closed := insert x σ.closed }

/-- A node is closed when it has passed over all its arcs, and no list has an addition that comes
from it. -/
theorem Good.close (h : Good R lv σ) (hx : x < R.k) (hx₁ : x ≠ R.source) (hx₂ : x ≠ R.sink)
    (hr : σ.rest x = []) (hx₃ : ∀ w < R.k, ∀ p ∈ σ.fresh w, R.tail p.1 ≠ x) :
    Good R lv (σ.close x) := by
  refine { h with passed := fun b hb hbr => ?_, closed_inner := fun y hy => ?_,
                  closed_rest := fun y hy => ?_, fresh_mem := fun w hw p hp => ?_ }
  · exact (h.passed b hb hbr).imp_right (Finset.mem_insert_of_mem ·)
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [⟨hx, hx₁, hx₂⟩, h.closed_inner y hy]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [hr, h.closed_rest y hy]
  · obtain ⟨h1, h2, h3, h4⟩ := h.fresh_mem w hw p hp
    refine ⟨h1, h2, h3, fun hm => ?_⟩
    rcases Finset.mem_insert.1 hm with hm | hm
    exacts [hx₃ w hw p hp hm, h4 hm]

/-- The amount `ε` of an addition to the arc `a` is undone, and `l` are the additions that the head
of the arc keeps. -/
noncomputable def State.undo (R : Residual) (σ : State) (a : ℕ) (ε : ℝ) (l : List (ℕ × ℝ)) :
    State where
  f := update σ.f a (σ.f a - ε)
  e := update (update σ.e (R.tail a) (σ.e (R.tail a) + ε)) (R.head a) (σ.e (R.head a) - ε)
  closed := σ.closed
  rest := σ.rest
  fresh := update σ.fresh (R.head a) l

/-- The excess of the nodes after an addition is undone. -/
theorem State.undo_e (hR : R.Valid) (ha : a < R.A) {l : List (ℕ × ℝ)} (y : ℕ) :
    (σ.undo R a ε l).e y =
      σ.e y + (if R.tail a = y then ε else 0) - (if R.head a = y then ε else 0) := by
  have hne := hR.tail_ne_head a ha
  simp only [State.undo, update_apply]
  rcases eq_or_ne y (R.head a) with rfl | hy
  · simp [hne]
  · rcases eq_or_ne y (R.tail a) with rfl | hy'
    · simp [hy, hy.symm]
    · simp [hy, hy', hy.symm, hy'.symm]

/-- The last addition to a closed node is undone, in full or up to the excess of the node. -/
theorem Good.undo (h : Good R lv σ) (hR : R.Valid) (hx : x < R.k) (hc : x ∈ σ.closed)
    {l : List (ℕ × ℝ)} (hf : σ.fresh x = (a, δ) :: l) (hε : 0 ≤ ε) (hεδ : ε ≤ δ)
    (hεe : ε ≤ σ.e x) (hε' : ε = δ ∨ ε = σ.e x)
    (hx₃ : ∀ w < R.k, ∀ p ∈ σ.fresh w, R.tail p.1 ≠ x) : Good R lv (σ.undo R a ε l) := by
  obtain ⟨ha, rfl, hδ, htc⟩ := h.fresh_mem x hx (a, δ) (by simp [hf])
  dsimp only at ha hc hf hδ htc hx hεe hε' hx₃
  obtain ⟨-, hs, ht⟩ := h.closed_inner _ hc
  have haA := ha.1
  have htk := hR.tail_lt a haA
  have hne := hR.tail_ne_head a haA
  have hl : ∀ p ∈ l, 0 ≤ p.2 := fun p hp =>
    (h.fresh_mem _ hx p (by rw [hf]; exact List.mem_cons_of_mem _ hp)).2.2.1
  have hfa : ∀ b, (σ.undo R a ε l).f b = σ.f b - if b = a then ε else 0 := by
    intro b
    simp only [State.undo, update_apply]
    split_ifs with hb
    · rw [hb]
    · ring
  have hle : ε ≤ σ.f a := by
    have h1 := h.fresh_le a haA
    rw [hf, amount_cons, ite_eq_left rfl] at h1
    have h2 := amount_nonneg (P := (· = a)) hl
    dsimp only at h1
    linarith
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb hfb => ?_, fun x hx hx₁ hx₂ => ?_,
    fun x hxk hx₁ hx₂ => ?_, h.rest_mem, fun b hb hbr => ?_, h.closed_inner, h.closed_rest,
    fun w hw p hp => ?_, fun b hb => ?_, fun x hx hx₁ hx₂ => ?_⟩
  · rw [hfa]
    have := h.nonneg b hb
    split_ifs with hba
    · subst hba; linarith
    · linarith
  · rw [hfa]
    have := h.le b hb
    split_ifs <;> linarith
  · by_cases hba : b = a
    · exact hba ▸ ha
    · rw [hfa, ite_eq_right hba, sub_zero] at hfb
      exact h.layered b hb hfb
  · rw [State.undo_e hR haA, h.excess x hx hx₁ hx₂]
    simp only [State.undo]
    rw [sum_filter_update R.head σ.f haA, sum_filter_update R.tail σ.f haA,
      show σ.f a - ε - σ.f a = -ε by ring]
    split_ifs <;> ring
  · rw [State.undo_e hR haA]
    have h0 := h.excess_nonneg x hxk hx₁ hx₂
    by_cases h1 : R.head a = x
    · subst h1
      rw [ite_eq_right hne, ite_eq_left rfl]
      linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  · by_cases hba : b = a
    · subst hba
      exact .inr hc
    · rw [hfa, ite_eq_right hba, sub_zero]
      exact h.passed b hb hbr
  · by_cases hwa : w = R.head a
    · subst hwa
      simp only [State.undo, update_self] at hp
      exact h.fresh_mem _ hw p (by rw [hf]; exact List.mem_cons_of_mem _ hp)
    · simp only [State.undo, update_of_ne hwa] at hp
      exact h.fresh_mem w hw p hp
  · rw [hfa]
    have h0 := h.fresh_le b hb
    by_cases hhb : R.head b = R.head a
    · rw [hhb, hf, amount_cons] at h0
      simp only [State.undo, hhb, update_self]
      dsimp only at h0
      by_cases hba : b = a
      · subst hba
        rw [ite_eq_left rfl] at h0 ⊢
        linarith
      · rw [ite_eq_right (Ne.symm hba)] at h0
        rw [ite_eq_right hba]
        linarith
    · have hba : b ≠ a := fun hba => hhb (hba ▸ rfl)
      simp only [State.undo, update_of_ne hhb, ite_eq_right hba, sub_zero]
      exact h0
  · rw [State.undo_e hR haA]
    have h0 := h.excess_le x hx hx₁ hx₂
    simp only [State.undo]
    rw [sum_apply_update (amount (R.tail · = x)) σ.fresh ‹R.head a < R.k›, hf]
    by_cases h1 : R.head a = x
    · subst h1
      have h2 : ∑ w ∈ Finset.range R.k, amount (R.tail · = R.head a) (σ.fresh w) = 0 :=
        Finset.sum_eq_zero fun w hw => amount_eq_zero (hx₃ w (Finset.mem_range.1 hw))
      have h3 := amount_nonneg (P := fun _ => True) hl
      have h4 : amount (R.tail · = R.head a) l = 0 := amount_eq_zero fun p hp =>
        hx₃ _ hx p (by rw [hf]; exact List.mem_cons_of_mem _ hp)
      rw [h2, hf] at h0
      simp only [amount_cons, ite_true, ite_eq_right hne, update_self, h2, h4] at h0 ⊢
      rcases hε' with rfl | rfl <;> linarith
    · rw [update_of_ne (Ne.symm h1), ite_eq_right h1]
      simp only [amount_cons]
      split_ifs <;> linarith

/-- The additions of the node `x` are forgotten. -/
def State.forget (σ : State) (x : ℕ) : State := { σ with fresh := update σ.fresh x [] }

/-- The additions of a node without excess are forgotten, when no list has an addition that comes
from it. -/
theorem Good.forget (h : Good R lv σ) (hx : x < R.k)
    (he : x ≠ R.source → x ≠ R.sink → σ.e x = 0 ∧ ∀ w < R.k, ∀ p ∈ σ.fresh w, R.tail p.1 ≠ x) :
    Good R lv (σ.forget x) := by
  have hnn : ∀ w < R.k, ∀ p ∈ σ.fresh w, 0 ≤ p.2 := fun w hw p hp => (h.fresh_mem w hw p hp).2.2.1
  refine { h with fresh_mem := fun w hw p hp => ?_, fresh_le := fun b hb => ?_,
                  excess_le := fun y hy hy₁ hy₂ => ?_ }
  · by_cases hwx : w = x
    · subst hwx
      simp [State.forget] at hp
    · simp only [State.forget, update_of_ne hwx] at hp
      exact h.fresh_mem w hw p hp
  · by_cases hbx : R.head b = x
    · simp only [State.forget, hbx, update_self, amount_nil]
      exact h.nonneg b hb
    · simpa only [State.forget, update_of_ne hbx] using h.fresh_le b hb
  · have h0 := h.excess_le y hy hy₁ hy₂
    simp only [State.forget]
    rw [sum_apply_update (amount (R.tail · = y)) σ.fresh hx]
    have h1 := amount_nonneg (P := (R.tail · = y)) (hnn x hx)
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨h2, h3⟩ := he hy₁ hy₂
      rw [Finset.sum_eq_zero fun w hw => amount_eq_zero (h3 w (Finset.mem_range.1 hw)), h2]
      simp only [amount_nil, update_self]
      linarith
    · rw [update_of_ne hyx]
      simp only [amount_nil]
      linarith

/-- **Lemma 2** of the source. A node with an excess has an addition among those made since it was
last seen without excess, and only these are undone. In the source they are the additions of the
last iteration that made some in the level of the node. -/
theorem Good.exists_fresh (h : Good R lv σ) (hx : x < R.k) (hx₁ : x ≠ R.source)
    (hx₂ : x ≠ R.sink) (he : 0 < σ.e x) : ∃ a δ l, σ.fresh x = (a, δ) :: l := by
  match hf : σ.fresh x with
  | (a, δ) :: l => exact ⟨a, δ, l, rfl⟩
  | [] =>
    have h0 := h.excess_le x hx hx₁ hx₂
    have h1 : 0 ≤ ∑ w ∈ Finset.range R.k, amount (R.tail · = x) (σ.fresh w) :=
      Finset.sum_nonneg fun w hw => amount_nonneg fun p hp =>
        (h.fresh_mem w (Finset.mem_range.1 hw) p hp).2.2.1
    rw [hf, amount_nil] at h0
    linarith

end External.Karzanov1974
