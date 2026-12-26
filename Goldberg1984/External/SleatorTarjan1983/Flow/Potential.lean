module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-! # The number of operations of the search

Sleator and Tarjan 1983, Section 6: the search makes `O(k + A)` operations on the trees, because
each arc is examined at most once, joined at most once and deleted at most once, and each node dies
at most once. The potential of the search bounds the number of the operations to come. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open External.Dinitz1970

variable {R : Residual} {rem : ℕ → List ℕ} {arc dead : ℕ → ℕ} {l : List ℕ} {x a : ℕ}

/-- The number of arcs that are not examined yet. -/
def unexamined (R : Residual) (rem : ℕ → List ℕ) : ℕ :=
  ((Finset.range R.A).filter fun a => a ∈ rem (R.tail a)).card

/-- The number of edges of the forest. -/
def edges (R : Residual) (arc : ℕ → ℕ) : ℕ := ((Finset.range R.k).filter fun x => arc x ≠ 0).card

/-- The number of nodes that are not dead, and of arcs out of them. -/
def alive (R : Residual) (dead : ℕ → ℕ) : ℕ :=
  ((Finset.range R.k).filter fun x => dead x = 0).card +
    ((Finset.range R.A).filter fun a => dead (R.tail a) = 0).card

/-- The potential of the search. The examination of an arc pays for the deletion of its edge, and an
augmentation, which takes a bounded number of operations besides these deletions, deletes at least
one edge. -/
def potential (R : Residual) (rem : ℕ → List ℕ) (arc dead : ℕ → ℕ) : ℕ :=
  5 * unexamined R rem + 4 * edges R arc + alive R dead

theorem potential_le : potential R rem arc dead ≤ 6 * (R.k + R.A) := by
  have h1 : unexamined R rem ≤ R.A := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h2 : ((Finset.range R.k).filter fun x => dead x = 0).card ≤ R.k :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h3 : ((Finset.range R.A).filter fun a => dead (R.tail a) = 0).card ≤ R.A :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h4 : edges R arc ≤ R.k := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  unfold potential alive
  omega

/-- An arc is examined. -/
theorem unexamined_update (hrem : rem x = a :: l) (ha : a < R.A) (hax : R.tail a = x)
    (hal : a ∉ l) : unexamined R (Function.update rem x l) + 1 ≤ unexamined R rem := by
  unfold unexamined
  rw [Nat.succ_le_iff]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun b hb => ?_).2
    ⟨a, ?_, fun h => ?_⟩)
  · rw [Finset.mem_filter] at hb ⊢
    refine ⟨hb.1, ?_⟩
    by_cases hbx : R.tail b = x
    · rw [hbx, Function.update_self] at hb
      rw [hbx, hrem]
      exact List.mem_cons_of_mem _ hb.2
    · rw [Function.update_of_ne hbx] at hb
      exact hb.2
  · rw [Finset.mem_filter, Finset.mem_range, hax, hrem]
    exact ⟨ha, List.mem_cons_self⟩
  · rw [Finset.mem_filter, hax, Function.update_self] at h
    exact hal h.2

/-- An edge is added. -/
theorem edges_link : edges R (Function.update arc x (a + 1)) ≤ edges R arc + 1 := by
  unfold edges
  refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_insert_le x _)
  rw [Finset.mem_filter] at hy
  rw [Finset.mem_insert, Finset.mem_filter]
  by_cases hyx : y = x
  · exact .inl hyx
  · rw [Function.update_of_ne hyx] at hy
    exact .inr hy

/-- An edge is deleted. -/
theorem edges_cut (hx : x < R.k) (h0 : arc x ≠ 0) :
    edges R (Function.update arc x 0) + 1 ≤ edges R arc := by
  unfold edges
  rw [Nat.succ_le_iff]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy => ?_).2
    ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, h0⟩, fun h => ?_⟩)
  · rw [Finset.mem_filter] at hy ⊢
    by_cases hyx : y = x
    · rw [hyx]
      exact ⟨Finset.mem_range.2 hx, h0⟩
    · rwa [Function.update_of_ne hyx] at hy
  · rw [Finset.mem_filter, Function.update_self] at h
    exact h.2 rfl

/-- A node dies, and the list `l` of the arcs out of it is not used again. -/
theorem alive_die (hx : x < R.k) (h0 : dead x = 0) (hl : l.Nodup)
    (hmem : ∀ a ∈ l, a < R.A ∧ R.tail a = x) :
    alive R (Function.update dead x 1) + 1 + l.length ≤ alive R dead := by
  have h1 : ((Finset.range R.k).filter fun y => Function.update dead x 1 y = 0).card + 1 ≤
      ((Finset.range R.k).filter fun y => dead y = 0).card := by
    rw [Nat.succ_le_iff]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy => ?_).2
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, h0⟩, fun h => ?_⟩)
    · rw [Finset.mem_filter] at hy ⊢
      by_cases hyx : y = x
      · rw [hyx]
        exact ⟨Finset.mem_range.2 hx, h0⟩
      · rwa [Function.update_of_ne hyx] at hy
    · rw [Finset.mem_filter, Function.update_self] at h
      exact absurd h.2 one_ne_zero
  have h2 : ((Finset.range R.A).filter fun a => Function.update dead x 1 (R.tail a) = 0).card +
      l.length ≤ ((Finset.range R.A).filter fun a => dead (R.tail a) = 0).card := by
    rw [← List.toFinset_card_of_nodup hl, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun a ha => ?_
      rw [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at ha
      rw [Finset.mem_filter]
      rcases ha with ⟨h1, h2⟩ | ha
      · refine ⟨h1, ?_⟩
        by_cases hax : R.tail a = x
        · rwa [hax]
        · rwa [Function.update_of_ne hax] at h2
      · obtain ⟨h1, h2⟩ := hmem a ha
        exact ⟨Finset.mem_range.2 h1, by rw [h2, h0]⟩
    · refine Finset.disjoint_left.2 fun a ha ha' => ?_
      rw [Finset.mem_filter, (hmem a (List.mem_toFinset.1 ha')).2, Function.update_self] at ha
      exact absurd ha.2 one_ne_zero
  unfold alive
  omega

end External.SleatorTarjan1983.Flow
