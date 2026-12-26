module

public import Goldberg1984.General

/-! # Section 2: the network of a guess -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}

/-- **Section 2** (`sec2:degree`). `d_i ≤ m`. -/
theorem weightedDegree_one_le [Finite V] (G : SimpleGraph V) (i : V) :
    weightedDegree G (fun _ => 1) i ≤ G.edgeSet.ncard := by
  rw [weightedDegree, finsum_mem_const, mul_one, Nat.cast_le]
  refine Set.ncard_le_ncard_of_injOn (fun j => s(i, j)) (fun j hj => hj) ?_ (Set.toFinite _)
  exact fun j _ k _ h => Sym2.congr_right.1 h

/-- **Section 2** (`sec2:nonnegative`). "Notice that all capacities are nonnegative", for a guess
`g ≥ 0`. -/
theorem network_isProper [Finite V] (G : SimpleGraph V) (hg : 0 ≤ g) : (network G g).IsProper :=
  guessNetwork_isProper (fun _ _ => zero_le_one) (Nat.cast_nonneg _) fun i => by
    linarith [weightedDegree_one_le G i]

/-- **Section 2** (`sec2:empty`). If `|V₁| = 0`, then the capacity of the cut is `m |V|`. -/
theorem cutCapacity_of_innerNodes_eq_empty [Finite V] (hS : (network G g).IsCut S)
    (hV : innerNodes S = ∅) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V :=
  cutCapacity_guessNetwork_of_empty hS hV

/-- The sum of `c_ij` over `i ∈ V₁` and `j ∈ V₂` is the number of edges between `V₁` and `V₂`, since
`c_ij = 1` on the edges of `G`, and `0` elsewhere. -/
theorem sum_capacity_between [Finite V] (G : SimpleGraph V) (g : ℝ) (V₁ : Set V) :
    ∑ᶠ p ∈ {p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁}, (network G g).capacity (.vertex p.1) (.vertex p.2) =
      {p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [← mul_one ({p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}.ncard : ℝ), ← finsum_mem_const,
    finsum_mem_eq_sum_ite, finsum_mem_eq_sum_ite]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 ∈ V₁ <;> by_cases h2 : p.2 ∈ V₁ <;> by_cases h3 : G.Adj p.1 p.2 <;>
    simp [network, guessNetwork, h1, h2, h3]

/-- **Section 2** (`sec2:capacity.sum`). The first lines of the formula for the capacity of the cut:
`c(S, T) = ∑_{j ∈ V₂} c_sj + ∑_{i ∈ V₁} c_it + ∑_{i ∈ V₁, j ∈ V₂} c_ij`, which is
`m |V₂| + (m |V₁| + 2 g |V₁| - ∑_{i ∈ V₁} d_i) + ∑_{i ∈ V₁, j ∈ V₂} c_ij`. -/
theorem cutCapacity_eq_sum [Finite V] (hS : (network G g).IsCut S) :
    (network G g).cutCapacity S =
        ∑ᶠ j ∈ (innerNodes S)ᶜ, (network G g).capacity .source (.vertex j) +
          ∑ᶠ i ∈ innerNodes S, (network G g).capacity (.vertex i) .sink +
            ∑ᶠ p ∈ {p : V × V | p.1 ∈ innerNodes S ∧ p.2 ∉ innerNodes S},
              (network G g).capacity (.vertex p.1) (.vertex p.2) ∧
      (network G g).cutCapacity S =
        G.edgeSet.ncard * (innerNodes S)ᶜ.ncard +
          (G.edgeSet.ncard * (innerNodes S).ncard + 2 * g * (innerNodes S).ncard -
            ∑ᶠ i ∈ innerNodes S, weightedDegree G (fun _ => 1) i) +
            ∑ᶠ p ∈ {p : V × V | p.1 ∈ innerNodes S ∧ p.2 ∉ innerNodes S},
              (network G g).capacity (.vertex p.1) (.vertex p.2) := by
  have h1 : (network G g).cutCapacity S = _ := cutCapacity_guessNetwork_eq_add hS
  have h2 : ∑ᶠ i ∈ innerNodes S,
      ((G.edgeSet.ncard : ℝ) + 2 * g * 1 - weightedDegree G (fun _ => 1) i - 2 * 0) =
        G.edgeSet.ncard * (innerNodes S).ncard + 2 * g * (innerNodes S).ncard -
          ∑ᶠ i ∈ innerNodes S, weightedDegree G (fun _ => 1) i := by
    rw [← add_mul, mul_comm (_ + _), ← finsum_mem_const,
      ← finsum_mem_sub_distrib _ _ (Set.toFinite _)]
    exact finsum_mem_congr rfl fun i _ => by ring
  rw [sum_capacity_between, h1, finsum_mem_const _ (1 : ℝ), mul_one (Set.ncard _ : ℝ)]
  refine ⟨rfl, ?_⟩
  rw [h2, finsum_mem_const, mul_comm (G.edgeSet.ncard : ℝ) (innerNodes S)ᶜ.ncard]

/-- **Section 2** (`sec2:capacity`). The last line of the formula for the capacity of the cut:
`m |V| + |V₁| 2 (g - (∑_{i ∈ V₁} d_i - ∑_{i ∈ V₁, j ∈ V₂} 1) / (2 |V₁|))`, where the second sum is
over the edges between `V₁` and `V₂`. -/
theorem cutCapacity_eq_degrees [Finite V] (hS : (network G g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V + (innerNodes S).ncard *
      (2 * (g - (∑ᶠ i ∈ innerNodes S, weightedDegree G (fun _ => 1) i -
        {p : V × V | p.1 ∈ innerNodes S ∧ p.2 ∉ innerNodes S ∧ G.Adj p.1 p.2}.ncard) /
          (2 * (innerNodes S).ncard))) := by
  have h2 : ((innerNodes S).ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Set.ncard_pos (Set.toFinite _) |>.2 hV).ne'
  have h3 : ((innerNodes S).ncard : ℝ) + (innerNodes S)ᶜ.ncard = Nat.card V := by
    exact_mod_cast Set.ncard_add_ncard_compl (innerNodes S)
  rw [(cutCapacity_eq_sum hS).2, sum_capacity_between, ← h3]
  field_simp
  ring

/-- **Section 2** (`sec2:twice`). `∑_{i ∈ V₁} d_i - ∑_{i ∈ V₁, j ∈ V₂} 1` "is twice the number of
edges in the subgraph of `G` induced by `V₁`". -/
theorem sum_degrees_sub [Finite V] (G : SimpleGraph V) (V₁ : Set V) :
    ∑ᶠ i ∈ V₁, weightedDegree G (fun _ => 1) i -
        ({p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}.ncard : ℝ) =
      2 * (induced G V₁).edgeSet.ncard := by
  have h := two_mul_edgeWeight_induced (G := G) (fun _ => 1) V₁
  rw [edgeWeight_one, finsum_mem_const, mul_one] at h
  exact h.symm

/-- **Section 2** (`sec2:density.induced`). "So
`D₁ = (∑_{i ∈ V₁} d_i - ∑_{i ∈ V₁, j ∈ V₂} 1) / (2 |V₁|)` is the density of the subgraph of `G`
generated by `V₁`." -/
theorem density_induced_eq [Finite V] (G : SimpleGraph V) (V₁ : Set V) :
    density (induced G V₁) = (∑ᶠ i ∈ V₁, weightedDegree G (fun _ => 1) i -
      {p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}.ncard) / (2 * V₁.ncard) := by
  rw [sum_degrees_sub, mul_div_mul_left _ _ two_ne_zero]
  rfl

/-- **Section 2** (`sec2:density`). `c(S, T) = m |V| + 2 |V₁| (g - D₁)`, where `D₁` is the density
of the subgraph of `G` induced by `V₁`. -/
theorem cutCapacity_eq [Finite V] (hS : (network G g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V +
      2 * (innerNodes S).ncard * (g - density (induced G (innerNodes S))) := by
  rw [cutCapacity_eq_degrees hS hV, ← density_induced_eq]
  ring

/-- A subgraph is at most as dense as the subgraph induced by its vertices. -/
theorem density_le_induced [Finite V] (H : G.Subgraph) :
    density H ≤ density (induced G H.verts) := by
  rw [density_eq_generalDensity]
  exact generalDensity_le_induced (fun _ _ => zero_le_one) (fun _ => one_pos) H

/-- **Section 2** (`thm:1.cut`). The cut of a subgraph `(V', E')` has at most the capacity
`m |V| + 2 |V'| (g - D')`.

Departure from the paper: the proof of Theorem 1 says that the capacity is this number, which is
true for an induced subgraph. It is less when the subgraph is not induced, because the subgraph
induced by `V'` is denser. -/
theorem cutCapacity_le_of_subgraph [Finite V] (H : G.Subgraph) (hH : H.verts.Nonempty) (g : ℝ) :
    (network G g).cutCapacity (insert .source (Node.vertex '' H.verts)) ≤
      G.edgeSet.ncard * Nat.card V + 2 * H.verts.ncard * (g - density H) := by
  have h := cutCapacity_eq (G := G) (g := g) (isCut_insert H.verts)
    (by rwa [innerNodes_insert])
  rw [innerNodes_insert] at h
  rw [h]
  gcongr
  exact density_le_induced H

/-- **Section 2** (`thm:1.first`). The proof of Theorem 1 shows more: if `V₁ ≠ ∅`, then `V₁` induces
a subgraph of density at least `g`. -/
theorem le_density_of_isMinimumCut [Finite V] (hS : (network G g).IsMinimumCut S)
    (hV : (innerNodes S).Nonempty) : g ≤ density (induced G (innerNodes S)) := by
  have h : (network G g).cutCapacity S ≤ (network G g).cutCapacity {.source} :=
    hS.2 _ isCut_source
  rw [cutCapacity_of_innerNodes_eq_empty isCut_source innerNodes_source,
    cutCapacity_eq hS.1 hV] at h
  have h1 : (0 : ℝ) < (innerNodes S).ncard :=
    Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 hV)
  by_contra! h2
  linarith [mul_pos (mul_pos two_pos h1) (sub_pos.2 h2)]

/-- **Theorem 1** (`thm:1`). Assume that `S` and `T` give a minimum capacity cut. If `|V₁| ≠ 0`,
then `g ≤ D`; if `|V₁| = 0` (that is, `S = {s}`), then `g ≥ D`.

Departure from the paper: for the second part, the paper has a subgraph of density `D' > g` whose
cut has a capacity of at most `m |V|`, and concludes that `S = {s}` does not give a minimum cut.
The capacity must be less than `m |V|` for this, and it is, because `D' > g`. -/
theorem theorem1 [Finite V] [Nonempty V] (hS : (network G g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (density (G := G))) ∧
      (innerNodes S = ∅ → maximum (density (G := G)) ≤ g) := by
  refine ⟨fun hV => (le_density_of_isMinimumCut hS hV).trans (le_maximum _ hV), fun hV => ?_⟩
  refine maximum_le fun H hH => ?_
  by_contra! h
  have h1 := hS.2 _ (isCut_insert H.verts)
  rw [cutCapacity_of_innerNodes_eq_empty hS.1 hV] at h1
  have h2 := cutCapacity_le_of_subgraph H hH g
  have h3 : (0 : ℝ) < H.verts.ncard := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite _)).2 hH)
  linarith [mul_pos (mul_pos two_pos h3) (sub_pos.2 h)]

/-- **Section 5** (`sec5:remark`). The remark to Theorem 1 that Section 5 uses: for a maximal set
`S`, `V₁` is nonempty if and only if `g ≤ D`.

The paper has no remark to Theorem 1, and so gives no argument. The one here is in the terms of the
proof of Theorem 1: for `g = D`, the cut of a subgraph of maximum density has at most the capacity
of the cut `S = {s}`. If `V₁` is empty for a minimum cut, the cut of this subgraph is therefore
minimum too, and its set `S` is larger. -/
theorem remark_theorem1 [Finite V] [Nonempty V] (hS : Maximal (network G g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (density (G := G)) := by
  rw [density_eq_generalDensity]
  exact innerNodes_nonempty_iff_of_maximal (fun _ _ => zero_le_one) (fun _ => one_pos) hS

end Goldberg1984
