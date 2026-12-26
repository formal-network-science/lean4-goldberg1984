module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-! # Sums over sets

Sums `∑ᶠ a ∈ s, f a` over the subsets `s` of a finite type: as sums over the type, monotonicity in
the set, and the sum over a fiber. -/

@[expose] public section

namespace Goldberg1984

variable {α β : Type*}

/-- A sum over a subset of a finite type, as a sum over the type. -/
theorem finsum_mem_eq_sum_ite [Fintype α] (s : Set α) [∀ a, Decidable (a ∈ s)] (f : α → ℝ) :
    ∑ᶠ a ∈ s, f a = ∑ a, if a ∈ s then f a else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => by simp [Set.indicator_apply]

/-- A sum of nonnegative numbers increases with the set. -/
theorem finsum_mem_le_of_subset [Finite α] {s t : Set α} {f : α → ℝ} (hst : s ⊆ t)
    (hf : ∀ a ∈ t, 0 ≤ f a) : ∑ᶠ a ∈ s, f a ≤ ∑ᶠ a ∈ t, f a := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_mem_eq_sum_ite, finsum_mem_eq_sum_ite]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ s
  · simp [ha, hst ha]
  · by_cases ha' : a ∈ t <;> simp [ha, ha', hf]

/-- The sum of a constant over a set. -/
theorem finsum_mem_const (s : Set α) (c : ℝ) [Finite α] : ∑ᶠ _a ∈ s, c = s.ncard * c := by
  have hs := s.toFinite
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s hs]

/-- The sum of the numbers of elements of the fibers over the elements of `t`. -/
theorem finsum_mem_ncard_fiber [Finite α] [Finite β] (s : Set α) (φ : α → β) (t : Set β)
    (h : ∀ a ∈ s, φ a ∈ t) : ∑ᶠ b ∈ t, ({a ∈ s | φ a = b}.ncard : ℝ) = s.ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have key (r : Set α) : (r.ncard : ℝ) = ∑ a, if a ∈ r then (1 : ℝ) else 0 := by
    rw [← finsum_mem_eq_sum_ite, finsum_mem_const, mul_one]
  have step (b : β) : (if b ∈ t then ({a ∈ s | φ a = b}.ncard : ℝ) else 0) =
      ∑ a, if φ a = b then (if a ∈ s then (1 : ℝ) else 0) else 0 := by
    split_ifs with hb
    · rw [key]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h1 : φ a = b <;> by_cases h2 : a ∈ s <;> simp [h1, h2]
    · refine (Finset.sum_eq_zero fun a _ => ?_).symm
      split_ifs with h1 h2
      exacts [(hb (h1 ▸ h a h2)).elim, rfl, rfl]
  rw [finsum_mem_eq_sum_ite, key s, Finset.sum_congr rfl fun b _ => step b, Finset.sum_comm]
  simp

end Goldberg1984
