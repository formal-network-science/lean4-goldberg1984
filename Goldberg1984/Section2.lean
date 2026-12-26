module

public import Goldberg1984.General

/-! # Section 2: the network of a guess -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}

/-- **Section 2** (`sec2:degree`). `d_i ≤ m`. -/
theorem weightedDegree_one_le [Finite V] (G : SimpleGraph V) (i : V) :
    weightedDegree G (fun _ => 1) i ≤ G.edgeSet.ncard := by
  sorry

/-- **Section 2** (`sec2:nonnegative`). "Notice that all capacities are nonnegative", for a guess `g
≥ 0`. -/
theorem network_isProper [Finite V] (G : SimpleGraph V) (hg : 0 ≤ g) : (network G g).IsProper := by
  sorry

/-- **Section 2** (`sec2:empty`). If `|V₁| = 0`, then the capacity of the cut is `m |V|`. -/
theorem cutCapacity_of_innerNodes_eq_empty [Finite V] (hS : (network G g).IsCut S)
    (hV : innerNodes S = ∅) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V := by
  sorry

/-- **Section 2** (`sec2:capacity`). The formula for the capacity of the cut in terms of the
degrees: `m |V| + |V₁| (2 g - (∑_{i ∈ V₁} d_i - ∑_{i ∈ V₁, j ∈ V₂} 1) / |V₁|)`, where the second sum
is over the edges between `V₁` and `V₂`. -/
theorem cutCapacity_eq_degrees [Finite V] (hS : (network G g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V + (innerNodes S).ncard *
      (2 * g - (∑ᶠ i ∈ innerNodes S, weightedDegree G (fun _ => 1) i -
        {p : V × V | p.1 ∈ innerNodes S ∧ p.2 ∉ innerNodes S ∧ G.Adj p.1 p.2}.ncard) /
          (innerNodes S).ncard) := by
  sorry

/-- **Section 2** (`sec2:twice`). `∑_{i ∈ V₁} d_i - ∑_{i ∈ V₁, j ∈ V₂} 1` "is twice the number of
edges in the subgraph of `G` induced by `V₁`". -/
theorem sum_degrees_sub [Finite V] (G : SimpleGraph V) (V₁ : Set V) :
    ∑ᶠ i ∈ V₁, weightedDegree G (fun _ => 1) i -
        ({p : V × V | p.1 ∈ V₁ ∧ p.2 ∉ V₁ ∧ G.Adj p.1 p.2}.ncard : ℝ) =
      2 * (induced G V₁).edgeSet.ncard := by
  sorry

/-- **Section 2** (`sec2:density`). `c(S, T) = m |V| + 2 |V₁| (g - D₁)`, where `D₁` is the density
of the subgraph of `G` induced by `V₁`. -/
theorem cutCapacity_eq [Finite V] (hS : (network G g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V +
      2 * (innerNodes S).ncard * (g - density (induced G (innerNodes S))) := by
  sorry

/-- **Section 2** (`thm:1.cut`). The cut of a subgraph `(V', E')` has at most the capacity `m |V| +
2 |V'| (g - D')`: it is less when the subgraph is not induced. -/
theorem cutCapacity_le_of_subgraph [Finite V] (H : G.Subgraph) (hH : H.verts.Nonempty) (g : ℝ) :
    (network G g).cutCapacity (insert .source (Node.vertex '' H.verts)) ≤
      G.edgeSet.ncard * Nat.card V + 2 * H.verts.ncard * (g - density H) := by
  sorry

/-- **Theorem 1** (`thm:1`). Assume that `S` and `T` give a minimum capacity cut. If `|V₁| ≠ 0`,
then `g ≤ D`; if `|V₁| = 0` (that is, `S = {s}`), then `g ≥ D`. -/
theorem theorem1 [Finite V] [Nonempty V] (hS : (network G g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (density (G := G))) ∧
      (innerNodes S = ∅ → maximum (density (G := G)) ≤ g) := by
  sorry

/-- **Section 2** (`thm:1.first`). The proof of Theorem 1 shows more: if `V₁ ≠ ∅`, then `V₁` induces
a subgraph of density at least `g`. -/
theorem le_density_of_isMinimumCut [Finite V] (hS : (network G g).IsMinimumCut S)
    (hV : (innerNodes S).Nonempty) : g ≤ density (induced G (innerNodes S)) := by
  sorry

/-- **Section 5** (`sec5:remark`). The remark to Theorem 1 that Section 5 uses: for a maximal set
`S`, `V₁` is nonempty if and only if `g ≤ D`. -/
theorem remark_theorem1 [Finite V] [Nonempty V] (hS : Maximal (network G g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (density (G := G)) := by
  sorry

end Goldberg1984
