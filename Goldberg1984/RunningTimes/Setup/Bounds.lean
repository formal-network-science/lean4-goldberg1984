module

public import Goldberg1984.Densities

/-! # Bounds on the densities, by the totals of the weights

The first interval of a search contains the maximum density `D`, by the bounds of this file. They
use the sum `W` of the weights of the edges and the sum `A` of the absolute values of the weights
`a` of the nodes. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {a b : V → ℝ} {δ l u : ℝ}
  {i : ℕ} {V₀ V₁ : Set V} {𝒩 : ℝ → Network (Node V)}

omit [Finite V] in
/-- `W` is nonnegative. -/
theorem edges_nonneg (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : 0 ≤ ∑ᶠ e ∈ G.edgeSet, w e :=
  finsum_nonneg fun e => finsum_nonneg fun he => hw e he

/-- The weight of the nodes of a subgraph is at most `A`. -/
theorem nodeWeight_le (H : G.Subgraph) : nodeWeight a H ≤ ∑ᶠ i, |a i| := by
  classical
  have := Fintype.ofFinite V
  rw [nodeWeight, finsum_mem_eq_sum_ite, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  exacts [le_abs_self _, abs_nonneg _]

/-- The weight of a subgraph is at least that of each of its vertices. -/
theorem le_nodeWeight (hb : ∀ i, 0 < b i) {H : G.Subgraph} {j : V} (hj : j ∈ H.verts) :
    b j ≤ nodeWeight b H := by
  have h := finsum_mem_le_of_subset (f := b) (Set.singleton_subset_iff.mpr hj)
    fun x _ => (hb x).le
  rwa [finsum_mem_singleton] at h

/-- The density of a subgraph with the vertex `j` is at most `(W + A) / b_j`. -/
theorem generalDensity_le (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) {H : G.Subgraph}
    {j : V} (hj : j ∈ H.verts) :
    generalDensity w a b H ≤ (∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i|) / b j := by
  have h₀ : 0 ≤ ∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i| :=
    add_nonneg (edges_nonneg hw) (finsum_nonneg fun i => abs_nonneg _)
  exact div_le_div₀ h₀ (add_le_add (edgeWeight_le_total hw H) (nodeWeight_le H)) (hb j)
    (le_nodeWeight hb hj)

/-- With weights `b` of at least `1`, the maximum density is at most `W + A`. -/
theorem maximum_le_totals [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 1 ≤ b i) :
    maximum (generalDensity (G := G) w a b) ≤ ∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i| := by
  refine maximum_le ?_
  rintro H ⟨j, hj⟩
  have h₀ : 0 ≤ ∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i| :=
    add_nonneg (edges_nonneg hw) (finsum_nonneg fun i => abs_nonneg _)
  exact (generalDensity_le hw (fun i => one_pos.trans_le (hb i)) hj).trans
    (div_le_self h₀ (hb j))

/-- The maximum density is less than `(W + A) R + 1`, for the sum `R` of the inverses of the
weights `b`. -/
theorem maximum_lt_totals [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) :
    maximum (generalDensity (G := G) w a b) <
      (∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i|) * ∑ᶠ i, 1 / b i + 1 := by
  refine lt_of_le_of_lt (maximum_le ?_) (lt_add_one _)
  rintro H ⟨j, hj⟩
  have h₀ : 0 ≤ ∑ᶠ e ∈ G.edgeSet, w e + ∑ᶠ i, |a i| :=
    add_nonneg (edges_nonneg hw) (finsum_nonneg fun i => abs_nonneg _)
  refine (generalDensity_le hw hb hj).trans ?_
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  have h := finsum_mem_le_of_subset (f := fun i => 1 / b i) (Set.subset_univ {j})
    fun x _ => (one_div_pos.mpr (hb x)).le
  rwa [finsum_mem_singleton, finsum_mem_univ] at h

/-- The absolute value of each weight of a node is at most `A`. -/
theorem abs_le_total (a : V → ℝ) (i : V) : |a i| ≤ ∑ᶠ i, |a i| := by
  have h := finsum_mem_le_of_subset (f := fun i => |a i|) (Set.subset_univ {i})
    fun x _ => abs_nonneg _
  rwa [finsum_mem_singleton, finsum_mem_univ] at h

/-! ### The number of iterations -/

omit [Finite V] in
/-- The interval halves at each iteration, and is shorter than `δ` at the end. -/
theorem sub_lt_of_search (h : Search 𝒩 δ i l u V₀ V₁) : u - l < 2 ^ i * δ := by
  induction h with
  | stop small => simpa using small
  | lower _ _ _ _ ih | raise _ _ _ _ ih =>
    rw [pow_succ]
    linarith

end Goldberg1984.Setup
