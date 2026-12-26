module

public import Goldberg1984.RunningTimes.Setup.Bounds
public import Goldberg1984.Section6
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Rational weights, multiplied by the product of their denominators

The product `K` of the denominators makes the weights integers, and the sums of the resulting
weights are at most `2 ^ l`, for the length `l` of the input. A subgraph has the maximum density for
the original weights if it does for the multiplied ones. -/

@[expose] public section

namespace Goldberg1984.Setup

/-! ### The size of the multiplied weights -/

section Size

variable {ι : Type*}

/-- With the product of the denominators as a factor, one plus the sum of the fractions `p / q` is
at most `2` to the total length of the numerators and the denominators. -/
theorem prod_mul_one_add_le (S : Finset ι) (p q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i) :
    (∏ i ∈ S, (q i : ℝ)) * (1 + ∑ i ∈ S, (p i / q i : ℝ)) ≤
      2 ^ ∑ i ∈ S, (Nat.size (p i) + Nat.size (q i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have ih := ih fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hi' : (0 : ℝ) < q i := by exact_mod_cast hq i (Finset.mem_insert_self i S)
    have hp : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
    have hS : 0 ≤ ∑ i ∈ S, (p i / q i : ℝ) := Finset.sum_nonneg fun j _ => by positivity
    have h₁ : (q i : ℝ) * (1 + p i / q i) ≤ 2 ^ (Nat.size (p i) + Nat.size (q i)) := by
      have h : q i + p i ≤ 2 ^ Nat.size (p i) * 2 ^ Nat.size (q i) := by
        have h₂ := Nat.lt_size_self (p i)
        have h₃ := Nat.lt_size_self (q i)
        have h₄ := hq i (Finset.mem_insert_self i S)
        calc q i + p i ≤ (p i + 1) * q i := by nlinarith
          _ ≤ _ := Nat.mul_le_mul h₂ h₃.le
      rw [pow_add]
      calc (q i : ℝ) * (1 + p i / q i) = ((q i + p i : ℕ) : ℝ) := by
            push_cast
            field_simp
        _ ≤ ((2 ^ Nat.size (p i) * 2 ^ Nat.size (q i) : ℕ) : ℝ) := by exact_mod_cast h
        _ = _ := by push_cast; ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, pow_add]
    calc (q i : ℝ) * (∏ i ∈ S, (q i : ℝ)) * (1 + (p i / q i + ∑ i ∈ S, (p i / q i : ℝ)))
        ≤ (q i : ℝ) * (∏ i ∈ S, (q i : ℝ)) *
            ((1 + p i / q i) * (1 + ∑ i ∈ S, (p i / q i : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ (p i / q i : ℝ) * ∑ i ∈ S, (p i / q i : ℝ) := by positivity
          linarith
      _ = (q i * (1 + p i / q i)) *
            ((∏ i ∈ S, (q i : ℝ)) * (1 + ∑ i ∈ S, (p i / q i : ℝ))) := by ring
      _ ≤ _ := mul_le_mul h₁ ih (by positivity) (by positivity)

end Size

section Totals

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Sym2 (Fin n) → ℕ} {p' q' : Fin n → ℕ}
  {K : ℝ} {l : ℕ}

/-- The product of all the denominators is positive. -/
theorem denominators_pos (hq : ∀ e ∈ G.edgeSet, 0 < q e) (hq' : ∀ i, 0 < q' i)
    (hK : K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ)) : 0 < K := by
  rw [hK, finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
  refine mul_pos (Finset.prod_pos fun e he => ?_) (Finset.prod_pos fun i _ => ?_)
  · exact_mod_cast hq e (by simpa using he)
  · exact_mod_cast hq' i

/-- The sum of all the weights, multiplied by the product `K` of the denominators, is at most
`2 ^ l`. -/
theorem totals_le_two_pow (hq : ∀ e ∈ G.edgeSet, 0 < q e) (hq' : ∀ i, 0 < q' i)
    (hK : K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ))
    (hl : ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
      ∑ i, (Nat.size (p' i) + Nat.size (q' i)) ≤ l) :
    ∑ᶠ e ∈ G.edgeSet, K * (p e / q e) + ∑ i, K * (p' i / q' i : ℝ) ≤ 2 ^ l := by
  have hE := prod_mul_one_add_le G.edgeSet.toFinite.toFinset p q
    fun e he => hq e (by simpa using he)
  have hV := prod_mul_one_add_le Finset.univ p' q' fun i _ => hq' i
  have hK₀ := denominators_pos hq hq' hK
  rw [finsum_mem_eq_finite_toFinset_sum _ G.edgeSet.toFinite] at hl ⊢
  rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite] at hK
  have hE₀ : 0 ≤ ∑ e ∈ G.edgeSet.toFinite.toFinset, (p e / q e : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hV₀ : 0 ≤ ∑ i, (p' i / q' i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  refine le_trans ?_ (pow_le_pow_right₀ one_le_two hl)
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul hE hV (by positivity) (by positivity))
  rw [mul_mul_mul_comm, ← hK]
  refine mul_le_mul_of_nonneg_left ?_ hK₀.le
  linarith [mul_nonneg hE₀ hV₀]

/-- The product of the denominators of the edges is a natural number. -/
theorem exists_natCast_edges (q : Sym2 (Fin n) → ℕ) :
    ∃ N : ℕ, ∏ᶠ e ∈ G.edgeSet, (q e : ℝ) = N :=
  finprod_mem_induction (fun x : ℝ => ∃ N : ℕ, x = N) ⟨1, by simp⟩
    (by rintro _ _ ⟨N, hN⟩ ⟨N', hN'⟩; exact ⟨N * N', by rw [hN, hN', Nat.cast_mul]⟩)
    fun e _ => ⟨q e, rfl⟩

/-- The multiplied weights of the edges are natural numbers. -/
theorem scaledEdge_integer (hq : ∀ e ∈ G.edgeSet, 0 < q e)
    (hK : K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ)) :
    ∀ e ∈ G.edgeSet, ∃ z : ℕ, K * (p e / q e) = z := by
  intro e he
  obtain ⟨z, hz⟩ := scaled_weight_integer p q hq e he
  refine ⟨(∏ i, q' i) * z, ?_⟩
  push_cast
  rw [← hz, hK]
  ring

/-- The multiplied weights of the nodes are integers. -/
theorem scaledNode_integer (hq' : ∀ i, 0 < q' i)
    (hK : K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ)) (r : ℤ) (i : Fin n) :
    ∃ z : ℤ, K * (r / q' i) = z := by
  obtain ⟨N, hN⟩ := exists_natCast_edges (G := G) q
  have hi : (q' i : ℝ) ≠ 0 := by exact_mod_cast (hq' i).ne'
  refine ⟨N * (∏ j ∈ Finset.univ.erase i, q' j) * r, ?_⟩
  rw [hK, hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  push_cast
  field_simp

end Totals

/-! ### Back to the original weights -/

section Back

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {v : V → ℝ} {c : ℝ}

theorem edgeWeight_mul (c : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) :
    edgeWeight (fun e => c * w e) H = c * edgeWeight w H :=
  (mul_finsum_mem _ _).symm

theorem nodeWeight_mul (c : ℝ) (v : V → ℝ) (H : G.Subgraph) :
    nodeWeight (fun i => c * v i) H = c * nodeWeight v H :=
  (mul_finsum_mem _ _).symm

/-- For the first density of Section 6, the problem with the weights multiplied by a positive
number is equivalent. -/
theorem isMaximum_nodeWeightedDensity_mul (hc : 0 < c) (H : G.Subgraph) :
    IsMaximum (nodeWeightedDensity (fun e => c * w e) fun i => c * v i) H ↔
      IsMaximum (nodeWeightedDensity w v) H := by
  have h (H : G.Subgraph) : nodeWeightedDensity (fun e => c * w e) (fun i => c * v i) H =
      c * nodeWeightedDensity w v H := by
    rw [nodeWeightedDensity, edgeWeight_mul, nodeWeight_mul, ← mul_add, mul_div_assoc]
    rfl
  simp only [IsMaximum, h, mul_le_mul_iff_right₀ hc]

/-- The second density of Section 6 does not change when all the weights are multiplied by the same
number. -/
theorem ratioDensity_mul (hc : 0 < c) :
    (ratioDensity (fun e => c * w e) fun i => c * v i : G.Subgraph → ℝ) = ratioDensity w v := by
  funext H
  rw [ratioDensity, edgeWeight_mul, nodeWeight_mul, mul_div_mul_left _ _ hc.ne']
  rfl

end Back

end Goldberg1984.Setup
