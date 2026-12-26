module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Differences of fractions with bounded denominators

Two different fractions with integer numerators and denominators between `1` and `n` differ by
`1 / (n (n - 1))` at least. A sum of natural numbers is at most the product of their successors. The
number of halvings of a binary search is compared with logarithms. -/

@[expose] public section

namespace Goldberg1984

section Fractions

variable {n n₁ n₂ : ℕ} {m₁ m₂ : ℤ}

/-- Two different fractions with the same denominator `n₁ ≤ n` differ by `1 / n` at least. -/
theorem one_div_le_abs_div_sub_div_same (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n)
    (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₁) : 1 / (n : ℝ) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₁| := by
  have hn₁ : (0 : ℝ) < n₁ := by exact_mod_cast h₁
  have hne' : m₁ - m₂ ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  have hnum : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by exact_mod_cast Int.one_le_abs hne'
  rw [← sub_div, abs_div, abs_of_pos hn₁]
  exact div_le_div₀ (abs_nonneg _) hnum hn₁ (by exact_mod_cast h₁')

/-- The product of two different numbers between `1` and `n` is at most `n (n - 1)`. -/
theorem mul_le_mul_pred_of_ne (h₁' : n₁ ≤ n) (h₂' : n₂ ≤ n) (hn : n₁ ≠ n₂) :
    (n₁ : ℝ) * n₂ ≤ n * (n - 1) := by
  rcases lt_or_gt_of_ne hn with h | h
  · have h1 : (n₁ : ℝ) ≤ n - 1 := by
      have : (n₁ : ℝ) + 1 ≤ n := by exact_mod_cast h.trans_le h₂'
      linarith
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast h₂'
    rw [mul_comm (n : ℝ)]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg n₁).trans h1)
  · have h1 : (n₂ : ℝ) ≤ n - 1 := by
      have : (n₂ : ℝ) + 1 ≤ n := by exact_mod_cast h.trans_le h₁'
      linarith
    have h2 : (n₁ : ℝ) ≤ n := by exact_mod_cast h₁'
    exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg n)

/-- Two different fractions with different denominators, both at most `n`, differ by
`1 / (n (n - 1))` at least: the difference is `(m₁ n₂ - m₂ n₁) / (n₁ n₂)`, and `n₁ n₂ ≤ n (n - 1)`.
-/
theorem one_div_le_abs_div_sub_div_of_ne (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n) (h₂ : 1 ≤ n₂)
    (h₂' : n₂ ≤ n) (hn : n₁ ≠ n₂) (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₂) :
    1 / ((n : ℝ) * (n - 1)) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₂| := by
  have hn₁ : (0 : ℝ) < n₁ := by exact_mod_cast h₁
  have hn₂ : (0 : ℝ) < n₂ := by exact_mod_cast h₂
  have hne' : m₁ * n₂ - n₁ * m₂ ≠ 0 := by
    intro h
    refine hne ?_
    rw [div_eq_div_iff hn₁.ne' hn₂.ne', mul_comm (m₂ : ℝ)]
    exact_mod_cast sub_eq_zero.1 h
  have hnum : (1 : ℝ) ≤ |(m₁ : ℝ) * n₂ - n₁ * m₂| := by exact_mod_cast Int.one_le_abs hne'
  rw [div_sub_div _ _ hn₁.ne' hn₂.ne', abs_div, abs_of_pos (mul_pos hn₁ hn₂)]
  exact div_le_div₀ (abs_nonneg _) hnum (mul_pos hn₁ hn₂) (mul_le_mul_pred_of_ne h₁' h₂' hn)

/-- The bound `1 / (n (n - 1))` is at most `1 / n`. -/
theorem one_div_mul_pred_le (n : ℕ) : 1 / ((n : ℝ) * (n - 1)) ≤ 1 / n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · have h' : (2 : ℝ) ≤ n := by exact_mod_cast h
    refine one_div_le_one_div_of_le (by linarith) ?_
    nlinarith

/-- For `n ≥ 2`, the bound `1 / (n (n - 1))` is positive. -/
theorem one_div_mul_pred_pos (h : 2 ≤ n) : 0 < 1 / ((n : ℝ) * (n - 1)) := by
  have h' : (2 : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_pos.2 (mul_pos (by linarith) (by linarith))

/-- A fraction that is greater than another one, with denominators between `1` and `n`, is greater
by `1 / (n (n - 1))` at least. -/
theorem div_add_one_div_le_div (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n) (h₂ : 1 ≤ n₂) (h₂' : n₂ ≤ n)
    (h : (m₁ : ℝ) / n₁ < m₂ / n₂) : (m₁ : ℝ) / n₁ + 1 / ((n : ℝ) * (n - 1)) ≤ m₂ / n₂ := by
  have key : 1 / ((n : ℝ) * (n - 1)) ≤ |(m₂ : ℝ) / n₂ - m₁ / n₁| := by
    by_cases hn : n₂ = n₁
    · subst hn
      exact (one_div_mul_pred_le n).trans (one_div_le_abs_div_sub_div_same h₂ h₂' h.ne')
    · exact one_div_le_abs_div_sub_div_of_ne h₂ h₂' h₁ h₁' hn h.ne'
  rw [abs_of_pos (sub_pos.2 h)] at key
  linarith

end Fractions

section Products

variable {α : Type*}

/-- A sum of nonnegative numbers is less than the product of the numbers `1 + x`. -/
theorem sum_add_one_le_prod_one_add (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, f a + 1 ≤ ∏ a ∈ s, (1 + f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ b ∈ s, f b :=
      Finset.sum_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

end Products

section Logarithms

/-- `⌊log₂ (m k)⌋ + 1 ≤ ⌈log₂ ((m + 1) k)⌉` for `m, k ≥ 1`. -/
theorem log_add_one_le_clog {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Nat.log 2 (m * k) + 1 ≤ Nat.clog 2 ((m + 1) * k) := by
  have h0 : m * k ≠ 0 := (Nat.mul_pos hm hk).ne'
  have h1 : 2 ^ Nat.log 2 (m * k) < 2 ^ Nat.clog 2 ((m + 1) * k) :=
    calc 2 ^ Nat.log 2 (m * k) ≤ m * k := Nat.pow_log_le_self 2 h0
      _ < (m + 1) * k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hk
      _ ≤ 2 ^ Nat.clog 2 ((m + 1) * k) := Nat.le_pow_clog one_lt_two _
  exact (Nat.pow_lt_pow_iff_right one_lt_two).1 h1

/-- `⌈log₂ ((m + 1) n (n - 1))⌉ = O(log n)` for a graph with `n ≥ 2` vertices and
`m ≤ n (n - 1) / 2` edges. -/
theorem clog_le_eight_mul_log {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    Nat.clog 2 ((m + 1) * (n * (n - 1))) ≤ 8 * Nat.log 2 n := by
  have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two hn
  have h1 : m + 1 ≤ n ^ 2 := by
    have h2 : n.choose 2 ≤ n * (n - 1) := (Nat.choose_two_right n).trans_le (Nat.div_le_self _ _)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    nlinarith
  have h2 : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
  refine Nat.clog_le_of_le_pow ?_
  calc (m + 1) * (n * (n - 1)) ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul h1 h2
    _ = n ^ 4 := by ring
    _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ 4 := Nat.pow_le_pow_left h3 4
    _ = 2 ^ (4 * Nat.log 2 n + 4) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (8 * Nat.log 2 n) := Nat.pow_le_pow_right two_pos (by omega)

/-- `⌊log₂ (n (n - 1) 2^l)⌋ + 1 = O(l)` when `l ≥ n`. -/
theorem log_add_one_le_four_mul {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) :
    Nat.log 2 (n * (n - 1) * 2 ^ l) + 1 ≤ 4 * l := by
  have h1 : n ≤ 2 ^ l := hl.trans Nat.lt_two_pow_self.le
  have h2 : n - 1 < 2 ^ l := (Nat.sub_lt (by omega) one_pos).trans_le h1
  have h3 : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have h4 : n * (n - 1) * 2 ^ l < 2 ^ (4 * l) :=
    calc n * (n - 1) * 2 ^ l < 2 ^ l * 2 ^ l * 2 ^ l := by
          refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos l)
          exact Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.two_pow_pos l)
      _ = 2 ^ (3 * l) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (4 * l) := Nat.pow_le_pow_right two_pos (by omega)
  exact Nat.log_lt_of_lt_pow (Nat.mul_pos h3 (Nat.two_pow_pos l)).ne' h4

end Logarithms

end Goldberg1984
