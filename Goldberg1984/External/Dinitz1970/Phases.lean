module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # The phases of Dinitz's algorithm

The mathematics of the phases, without the machine: the residual network after a flow, the residual
capacities of the cuts, the distance from the source to the sink, which a blocking flow of the
layered network increases, and the minimum cuts in a residual network where the source does not
reach the sink. -/

@[expose] public section

namespace External.Dinitz1970

open Finset

variable {R : Residual} {lv lv' : ℕ → ℕ} {f : ℕ → ℝ} {S : Set ℕ}

namespace Residual

/-! ### The residual capacities of the cuts -/

open scoped Classical in
/-- The residual capacity of a cut: the sum of the residual capacities of the arcs that leave the
set `S`. -/
noncomputable def cap (R : Residual) (S : Set ℕ) : ℝ :=
  ∑ a ∈ range R.A, if R.tail a ∈ S ∧ R.head a ∉ S then R.r a else 0

/-- The residual network after the flow `f`: the flow through an arc is taken from its residual
capacity and given to that of the reverse arc. -/
noncomputable def augment (R : Residual) (f : ℕ → ℝ) : Residual :=
  { R with r := fun a => R.r a - f a + f (R.rev a) }

@[simp] theorem augment_k : (R.augment f).k = R.k := rfl
@[simp] theorem augment_A : (R.augment f).A = R.A := rfl
@[simp] theorem augment_source : (R.augment f).source = R.source := rfl
@[simp] theorem augment_sink : (R.augment f).sink = R.sink := rfl
@[simp] theorem augment_tail : (R.augment f).tail = R.tail := rfl
@[simp] theorem augment_head : (R.augment f).head = R.head := rfl
@[simp] theorem augment_rev : (R.augment f).rev = R.rev := rfl

/-- The residual capacity of a cut is nonnegative. -/
theorem cap_nonneg (h : R.Valid) (S : Set ℕ) : 0 ≤ R.cap S := by
  classical
  refine sum_nonneg fun a ha => ?_
  split_ifs
  exacts [h.r_nonneg a (mem_range.1 ha), le_rfl]

/-- The residual capacity of a cut is `0` if and only if no arc of positive residual capacity leaves
its set. -/
theorem cap_eq_zero_iff (h : R.Valid) :
    R.cap S = 0 ↔ ∀ a < R.A, 0 < R.r a → R.tail a ∈ S → R.head a ∈ S := by
  classical
  rw [cap, sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h' a ha hr ht => ?_, fun h' a ha => ?_⟩
    · by_contra hh
      have := h' a (mem_range.2 ha)
      rw [ite_eq_left ⟨ht, hh⟩] at this
      exact hr.ne' this
    · split_ifs with hS
      · by_contra hr
        exact hS.2 (h' a (mem_range.1 ha)
          (lt_of_le_of_ne (h.r_nonneg a (mem_range.1 ha)) (Ne.symm hr)) hS.1)
      · rfl
  · intro a ha
    split_ifs
    exacts [h.r_nonneg a (mem_range.1 ha), le_rfl]

/-- The value of a flow: what leaves the source minus what enters it. -/
noncomputable def value (R : Residual) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range R.A with R.tail a = R.source, f a - ∑ a ∈ range R.A with R.head a = R.source, f a

open scoped Classical in
/-- The flow out of the set of a cut minus the flow into it is the value of the flow. -/
theorem IsBlockingFlow.out_sub_in (hR : R.Valid) (hf : R.IsBlockingFlow lv f)
    (hs : R.source ∈ S) (ht : R.sink ∉ S) :
    (∑ a ∈ range R.A, if R.tail a ∈ S ∧ R.head a ∉ S then f a else 0) -
      (∑ a ∈ range R.A, if R.head a ∈ S ∧ R.tail a ∉ S then f a else 0) = R.value f := by
  have h₁ (g : ℕ → ℕ) (hg : ∀ a < R.A, g a < R.k) :
      ∑ x ∈ range R.k with x ∈ S, ∑ a ∈ range R.A with g a = x, f a =
        ∑ a ∈ range R.A, if g a ∈ S then f a else 0 := by
    simp_rw [sum_filter (s := range R.A)]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_ite_eq]
    simp [hg a (mem_range.1 ha)]
  have h₂ : ∑ x ∈ range R.k with x ∈ S, (∑ a ∈ range R.A with R.tail a = x, f a -
      ∑ a ∈ range R.A with R.head a = x, f a) = R.value f := by
    rw [sum_eq_single R.source]
    · rfl
    · intro x hx hxs
      rw [mem_filter, mem_range] at hx
      rw [hf.conservation x hx.1 hxs fun h => ht (h ▸ hx.2), sub_self]
    · intro h
      exact absurd (mem_filter.2 ⟨mem_range.2 hR.source_lt, hs⟩) h
  rw [sum_sub_distrib, h₁ _ hR.tail_lt, h₁ _ hR.head_lt] at h₂
  rw [← h₂, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : R.tail a ∈ S <;> by_cases h' : R.head a ∈ S <;> simp [h, h']

open scoped Classical in
/-- The residual capacity of a cut after the flow `f`, as a sum over the arcs. -/
theorem cap_augment_eq (R : Residual) (f : ℕ → ℝ) (S : Set ℕ) :
    (R.augment f).cap S = ∑ a ∈ range R.A,
      if R.tail a ∈ S ∧ R.head a ∉ S then R.r a - f a + f (R.rev a) else 0 := rfl

/-- A flow of value `v` takes `v` from the residual capacity of each cut. -/
theorem cap_augment (hR : R.Valid) (hf : R.IsBlockingFlow lv f) (hs : R.source ∈ S)
    (ht : R.sink ∉ S) : (R.augment f).cap S = R.cap S - R.value f := by
  classical
  have h₁ : (∑ a ∈ range R.A, if R.tail a ∈ S ∧ R.head a ∉ S then f (R.rev a) else 0) =
      ∑ a ∈ range R.A, if R.head a ∈ S ∧ R.tail a ∉ S then f a else 0 := by
    refine sum_nbij' R.rev R.rev ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => mem_range.2 (hR.rev_lt a (mem_range.1 ha))
    · exact fun a ha => mem_range.2 (hR.rev_lt a (mem_range.1 ha))
    · exact fun a ha => hR.rev_rev a (mem_range.1 ha)
    · exact fun a ha => hR.rev_rev a (mem_range.1 ha)
    · intro a ha
      rw [hR.head_rev a (mem_range.1 ha), hR.tail_rev a (mem_range.1 ha)]
  rw [← hf.out_sub_in hR hs ht, ← h₁, cap_augment_eq, cap, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The residual network after a blocking flow is a residual network. -/
theorem Valid.augment (hR : R.Valid) (hf : R.IsBlockingFlow lv f) : (R.augment f).Valid where
  source_lt := hR.source_lt
  sink_lt := hR.sink_lt
  source_ne_sink := hR.source_ne_sink
  tail_lt := hR.tail_lt
  head_lt := hR.head_lt
  tail_ne_head := hR.tail_ne_head
  rev_lt := hR.rev_lt
  rev_rev := hR.rev_rev
  tail_rev := hR.tail_rev
  head_rev := hR.head_rev
  r_nonneg a ha :=
    add_nonneg (sub_nonneg.2 (hf.le a ha)) (hf.nonneg _ (hR.rev_lt a ha))

/-! ### The distance from the source to the sink -/

/-- An arc of positive residual capacity after the flow had a positive residual capacity that the
flow does not saturate, or it is the reverse of an arc of the layered network. -/
theorem IsBlockingFlow.of_augment_pos (hR : R.Valid) (hf : R.IsBlockingFlow lv f) {a : ℕ}
    (ha : a < R.A) (h : 0 < (R.augment f).r a) :
    f a < R.r a ∨ lv (R.tail a) = lv (R.head a) + 1 := by
  have h : 0 < R.r a - f a + f (R.rev a) := h
  by_cases h0 : f (R.rev a) = 0
  · left
    linarith
  · right
    have := (hf.layered _ (hR.rev_lt a ha) h0).2.2.1
    rwa [hR.head_rev a ha, hR.tail_rev a ha] at this

/-- After the flow, an arc of positive residual capacity still leads at most to the next level of
the levels before the flow. -/
theorem IsBlockingFlow.step (hR : R.Valid) (hf : R.IsBlockingFlow lv f) (hlv : R.IsLevel lv)
    {a : ℕ} (ha : a < R.A) (h : 0 < (R.augment f).r a) (hk : lv (R.tail a) < R.k) :
    lv (R.head a) ≤ lv (R.tail a) + 1 := by
  rcases hf.of_augment_pos hR ha h with h | h
  · exact hlv.step a ha ((hf.nonneg a ha).trans_lt h) hk
  · omega

/-- No distance from the source decreases. -/
theorem IsBlockingFlow.level_le (hR : R.Valid) (hf : R.IsBlockingFlow lv f) (hlv : R.IsLevel lv)
    (hlv' : (R.augment f).IsLevel lv') : ∀ x < R.k, lv x ≤ lv' x := by
  suffices ∀ n x, x < R.k → lv' x = n → lv x ≤ n from fun x hx => this _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro x hx h
    rw [hlv'.eq_source x hx h]
    exact hlv.source.le
  | succ n ih =>
    intro x hx h
    rcases (hlv'.le x hx).lt_or_eq with hlt | heq
    · obtain ⟨a, ha, hr, rfl, h'⟩ := hlv'.pred x hx (by omega) hlt
      simp only [augment_k, augment_A, augment_tail, augment_head] at *
      have h₂ := ih _ (hR.tail_lt a ha) (by omega)
      have h₄ := hf.step hR hlv ha hr (by omega)
      omega
    · exact (hlv.le x hx).trans (heq.symm.trans h).le

/-- A blocking flow of the layered network increases the distance from the source to the sink in the
residual network.

Departure from Dinitz 1970: the lemma of the article is about the flow along one shortest path,
whose new arcs can only be in paths with two more arcs at least. For a whole blocking flow, the
argument here follows the levels of the network before the flow, as Dinitz does in the account of
2006 (Section 2.3, Proposition 1), where the statement for a blocking flow is that of Even and Itai
(Section 3). Along an arc of the new residual network, the old level increases by at most one, and
it decreases along an arc that the flow added, which is opposite to one of the layered network. So a
path of the old length would only have old arcs, and be a path of the layered network without a
saturated arc. -/
theorem IsBlockingFlow.level_sink_lt (hR : R.Valid) (hf : R.IsBlockingFlow lv f)
    (hlv : R.IsLevel lv) (hk : lv R.sink < R.k) (hlv' : (R.augment f).IsLevel lv') :
    lv R.sink < lv' R.sink := by
  refine lt_of_le_of_ne (hf.level_le hR hlv hlv' _ hR.sink_lt) fun heq => hf.blocking ?_
  suffices ∀ n x, x < R.k → lv' x = n → lv x = n → n ≤ lv R.sink → Relation.ReflTransGen
      (fun x y => ∃ a, R.IsLayered lv a ∧ R.tail a = x ∧ R.head a = y ∧ f a < R.r a) R.source x from
    this _ _ hR.sink_lt heq.symm rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx h _ _
    rw [hlv'.eq_source x hx h]
    exact .refl
  | succ n ih =>
    intro x hx h h' hn
    obtain ⟨a, ha, hr, rfl, h₀⟩ := hlv'.pred x hx (by omega) (by
      rw [augment_k]
      omega)
    simp only [augment_A, augment_tail, augment_head] at *
    have h₁ : lv' (R.tail a) = n := by omega
    have h₂ := hf.level_le hR hlv hlv' _ (hR.tail_lt a ha)
    have h₃ := hf.step hR hlv ha hr (by omega)
    have h₅ : lv (R.tail a) = n := by omega
    refine (ih _ (hR.tail_lt a ha) h₁ h₅ (by omega)).tail ⟨a, ?_, rfl, rfl, ?_⟩
    · have hr' : f a < R.r a := (hf.of_augment_pos hR ha hr).resolve_right (by omega)
      exact ⟨ha, (hf.nonneg a ha).trans_lt hr', by omega, by omega⟩
    · exact (hf.of_augment_pos hR ha hr).resolve_right (by omega)

/-! ### The search from the sink -/

/-- The residual network with its arcs reversed: the arc `a` has the residual capacity of its
reverse arc, and the source and the sink are exchanged. The nodes that the sink reaches in it are
the nodes that reach the sink. -/
def back (R : Residual) : Residual :=
  { R with source := R.sink, sink := R.source, r := fun a => R.r (R.rev a) }

/-- The residual network with its arcs reversed is a residual network. -/
theorem Valid.back (hR : R.Valid) : R.back.Valid where
  source_lt := hR.sink_lt
  sink_lt := hR.source_lt
  source_ne_sink := hR.source_ne_sink.symm
  tail_lt := hR.tail_lt
  head_lt := hR.head_lt
  tail_ne_head := hR.tail_ne_head
  rev_lt := hR.rev_lt
  rev_rev := hR.rev_rev
  tail_rev := hR.tail_rev
  head_rev := hR.head_rev
  r_nonneg a ha := hR.r_nonneg _ (hR.rev_lt a ha)

/-- The nodes with a level less than `k`, which are those that the source reaches, are closed under
the arcs of positive residual capacity. -/
def IsClosed (R : Residual) (lv : ℕ → ℕ) : Prop :=
  ∀ a < R.A, 0 < R.r a → lv (R.tail a) < R.k → lv (R.head a) < R.k

/-- A set that contains the source, and that no arc of positive residual capacity leaves, contains
the nodes that the source reaches. -/
theorem IsLevel.mem_of_cap_eq_zero (hR : R.Valid) (hlv : R.IsLevel lv) (hs : R.source ∈ S)
    (hS : R.cap S = 0) : ∀ x < R.k, lv x < R.k → x ∈ S := by
  rw [cap_eq_zero_iff hR] at hS
  suffices ∀ n x, x < R.k → lv x = n → n < R.k → x ∈ S from fun x hx h => this _ x hx rfl h
  intro n
  induction n with
  | zero =>
    intro x hx h _
    rwa [hlv.eq_source x hx h]
  | succ n ih =>
    intro x hx h hn
    obtain ⟨a, ha, hr, rfl, h'⟩ := hlv.pred x hx (by omega) (by omega)
    exact hS a ha hr (ih _ (hR.tail_lt a ha) (by omega) (by omega))

/-- When the source does not reach the sink, the set of the nodes that do not reach the sink has the
residual capacity `0`. -/
theorem cap_eq_zero_of_back (hR : R.Valid) {lv : ℕ → ℕ} (hc : R.back.IsClosed lv)
    (h : ∀ x < R.k, x ∈ S ↔ R.k ≤ lv x) : R.cap S = 0 := by
  rw [cap_eq_zero_iff hR]
  intro a ha hr ht
  rw [h _ (hR.head_lt a ha)]
  rw [h _ (hR.tail_lt a ha)] at ht
  by_contra hlt
  have := hc (R.rev a) (hR.rev_lt a ha) (by
    change 0 < R.r (R.rev (R.rev a))
    rwa [hR.rev_rev a ha]) (by
      change lv (R.tail (R.rev a)) < R.k
      rw [hR.tail_rev a ha]
      omega)
  change lv (R.head (R.rev a)) < R.k at this
  rw [hR.head_rev a ha] at this
  omega

/-- The set of a cut of residual capacity `0` has no node that reaches the sink. -/
theorem le_level_of_cap_eq_zero (hR : R.Valid) {lv : ℕ → ℕ} (hlv : R.back.IsLevel lv)
    (ht : R.sink ∉ S) (hS : R.cap S = 0) : ∀ x < R.k, x ∈ S → R.k ≤ lv x := by
  intro x hx hxS
  by_contra hlt
  refine IsLevel.mem_of_cap_eq_zero (S := Sᶜ) hR.back hlv ht ?_ x hx (not_le.1 hlt) hxS
  rw [cap_eq_zero_iff hR.back]
  intro a ha hr hta hha
  refine hta ?_
  have h₁ := (cap_eq_zero_iff hR).1 hS (R.rev a) (hR.rev_lt a ha) hr
  rw [hR.tail_rev a ha, hR.head_rev a ha] at h₁
  exact h₁ hha

end Residual

end External.Dinitz1970
