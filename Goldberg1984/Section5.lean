module

public import Goldberg1984.Section3
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Subgraph

/-! # Section 5: weighted graphs

The running times are in `RunningTimes/Section5.lean`. -/

@[expose] public section

namespace Goldberg1984

open Graph

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {W g δ : ℝ} {S : Set (Node V)} {i : ℕ}
  {V₁ : Set V}

/-! ### Multigraphs -/

/-- The pairs of vertices of a multigraph that are joined by an edge. -/
def underlying {β : Type*} (K : Graph V β) : SimpleGraph V := .fromRel fun i j => ∃ e, K.IsLink e i j

/-- The number of parallel edges between two vertices. -/
noncomputable def multiplicity {β : Type*} (K : Graph V β) (e : Sym2 V) : ℝ :=
  {f | ∃ i j, e = s(i, j) ∧ K.IsLink f i j}.ncard

/-- **Section 5** (`sec5:multigraph`). "Multigraphs in the context of the problem are equivalent to
integer weighted graphs": a subgraph `H` of a multigraph without loops is at most as dense as the
subgraph that its vertices induce in the weighted graph, and as dense if it has all the edges
between its vertices. -/
theorem multigraph_density [Finite V] {β : Type*} [Finite β] {K H : Graph V β}
    (hK : ∀ e i, ¬ K.IsLink e i i) (hH : H ≤ K) :
    (E(H).ncard : ℝ) / V(H).ncard ≤ weightedDensity (multiplicity K) (induced (underlying K) V(H)) ∧
      ((∀ e i j, i ∈ V(H) → j ∈ V(H) → K.IsLink e i j → e ∈ E(H)) →
        (E(H).ncard : ℝ) / V(H).ncard =
          weightedDensity (multiplicity K) (induced (underlying K) V(H))) := by
  sorry

/-! ### Rational weights -/

/-- **Section 5** (`sec5:scaling`). The problem with the weights multiplied by a positive number is
equivalent. -/
theorem isMaximum_weightedDensity_mul [Finite V] {c : ℝ} (hc : 0 < c) (H : G.Subgraph) :
    IsMaximum (weightedDensity fun e => c * w e) H ↔ IsMaximum (weightedDensity w) H := by
  sorry

/-- **Section 5** (`sec5:integer`). "By multiplying all weights of the edges by the product of
denominators of weights, we obtain an equivalent problem with integer weights." -/
theorem scaled_weight_integer [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) :
    ∀ e ∈ G.edgeSet, ∃ z : ℕ, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) = z := by
  sorry

/-- **Section 5** (`sec5:nonnegative`). The capacities are nonnegative because the weights are, with
the sum `W` of all weights as the capacity of the arcs from the source. -/
theorem weighted_isProper [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hg : 0 ≤ g) :
    (guessNetwork G w (fun _ => 0) (fun _ => 1) (∑ᶠ e ∈ G.edgeSet, w e) g).IsProper := by
  sorry

/-- **Section 5** (`sec5:negative`). With a negative weight, a capacity is negative. -/
theorem weighted_not_isProper {i j : V} (hij : G.Adj i j) (hw : w s(i, j) < 0) (a b : V → ℝ)
    (M g : ℝ) : ¬ (guessNetwork G w a b M g).IsProper := by
  sorry

/-- **Section 5** (`sec5:capacity-m`). With the capacity `m` of Section 2 for the arcs from the
source, a capacity can be negative: that of the arc to the sink of an end of an edge of weight `5`,
for the guess `0`. -/
theorem weighted_not_isProper_of_edges : ∃ (G : SimpleGraph (Fin 2)) (w : Sym2 (Fin 2) → ℝ),
    (∀ e, 0 ≤ w e) ∧
      ¬ (guessNetwork G w (fun _ => 0) (fun _ => 1) G.edgeSet.ncard 0).IsProper := by
  sorry

/-- **Section 5** (`sec5:capacity`). The capacity of a cut in the network of a weighted graph. -/
theorem weighted_cutCapacity [Finite V]
    (hS : (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsCut S)
    (hV : (innerNodes S).Nonempty) :
    (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).cutCapacity S = W * Nat.card V +
      2 * (innerNodes S).ncard * (g - weightedDensity w (induced G (innerNodes S))) := by
  sorry

/-- **Section 5** (`sec5:theorem1`). Theorem 1 for weighted graphs. -/
theorem weighted_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (weightedDensity (G := G) w)) ∧
      (innerNodes S = ∅ → maximum (weightedDensity (G := G) w) ≤ g) := by
  sorry

/-- **Section 5** (`sec5:remark.weighted`). The remark to Theorem 1, for weighted graphs. -/
theorem weighted_remark_theorem1 [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hS : Maximal (guessNetwork G w (fun _ => 0) (fun _ => 1) W g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (weightedDensity (G := G) w) := by
  sorry

/-- **Section 5** (`sec5:stop`). Theorem 2 for integer weights: "since the weights are integers, we
can stop the binary search when the size of the interval of uncertainty is less than `1 / (n (n -
1))`". -/
theorem weighted_theorem2 [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) {G' : G.Subgraph}
    (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      weightedDensity w G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ weightedDensity w H) :
    IsMaximum (weightedDensity w) G' := by
  sorry

/-- **Section 5** (`sec5:sum`). "The density of any subgraph of `G` does not exceed `W`, the sum of
weights of all edges." -/
theorem weightedDensity_le [Finite V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (H : G.Subgraph) :
    weightedDensity w H ≤ ∑ᶠ e ∈ G.edgeSet, w e := by
  sorry

/-- **Section 5** (`sec5:algorithm`). The algorithm for integer weights, whose search starts with `u
= W`, returns a maximum density subgraph, unless all the weights are `0`. -/
theorem weighted_algorithm_isMaximum [Finite V] (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z)
    (hW : 0 < ∑ᶠ e ∈ G.edgeSet, w e)
    (h : Search (guessNetwork G w (fun _ => 0) (fun _ => 1) (∑ᶠ e ∈ G.edgeSet, w e))
      (1 / (Nat.card V * (Nat.card V - 1))) i 0 (∑ᶠ e ∈ G.edgeSet, w e) ∅ V₁) :
    IsMaximum (weightedDensity w) (induced G V₁) := by
  sorry

/-- **Section 5** (`sec5:product`). The sum `W` of the integer weights is at most the product of the
denominators `q` and of the numbers `1 + p`, for the numerators `p`. -/
theorem scaled_sum_le [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) :
    ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) ≤
      ∏ᶠ e ∈ G.edgeSet, ((q e : ℝ) * (1 + p e)) := by
  sorry

/-- **Section 5** (`sec5:product.printed`). The printed bound, the product of the denominators and
of the numerators other than `0`, is less than `W` for three edges of weight `1`. -/
theorem printed_bound_false : ∃ (G : SimpleGraph (Fin 3)) (p q : Sym2 (Fin 3) → ℕ),
    (∀ e ∈ G.edgeSet, 0 < q e ∧ 0 < p e) ∧ ∏ᶠ e ∈ G.edgeSet, ((q e : ℝ) * p e) <
      ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) := by
  sorry

/-- **Section 5** (`sec5:length`). `W ≤ 2^l`, for a length `l` of the input that is at least the
total length of the numerators and the denominators in base `2`. -/
theorem scaled_sum_le_two_pow [Finite V] (p q : Sym2 V → ℕ) (hq : ∀ e ∈ G.edgeSet, 0 < q e) {l : ℕ}
    (hl : ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l) :
    ∑ᶠ e ∈ G.edgeSet, (∏ᶠ f ∈ G.edgeSet, (q f : ℝ)) * (p e / q e) ≤ 2 ^ l := by
  sorry

/-- **Section 5** (`sec5:iterations`). "The number of iterations of the algorithm is `O(log (n (n -
1) 2^l)) = O(l)`", when `l ≥ n`. -/
theorem weighted_iterations [Finite V] {W : ℝ} {l : ℕ} (hW : W ≤ 2 ^ l) (hl : Nat.card V ≤ l)
    (hn : 2 ≤ Nat.card V) {𝒩 : ℝ → Network (Node V)}
    (h : Search 𝒩 (1 / (Nat.card V * (Nat.card V - 1))) i 0 W ∅ V₁) :
    i ≤ Nat.log 2 (Nat.card V * (Nat.card V - 1) * 2 ^ l) + 1 ∧ i ≤ 4 * l := by
  sorry

/-! ### Real weights -/

/-- **Section 5** (`sec5:plausible`). "We know that there is only one plausible value of `g` in the
interval of uncertainty": if one set `V₁` comes from minimum cuts with a maximal `S` for every `g`
between `x` and `y`, where `x ≤ D < y`, then `D = x`. -/
theorem maximum_eq_of_interval [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    {a b : V → ℝ} (hb : ∀ i, 0 < b i) {M x y : ℝ}
    (hx : x ≤ maximum (generalDensity (G := G) w a b))
    (hy : maximum (generalDensity (G := G) w a b) < y)
    (h : ∀ g ∈ Set.Ioo x y, ∃ S, Maximal (guessNetwork G w a b M g).IsMinimumCut S ∧
      innerNodes S = V₁) : maximum (generalDensity (G := G) w a b) = x := by
  sorry

/-- **Section 5** (`sec5:final`). "The subgraph is produced even if the maximal density is equal to
`x`": a minimum cut with a maximal `S` for `g = D` gives a maximum density subgraph. -/
theorem isMaximum_of_maximal [Finite V] [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    {a b : V → ℝ} (hb : ∀ i, 0 < b i) {M : ℝ}
    (hS : Maximal (guessNetwork G w a b M (maximum (generalDensity (G := G) w a b))).IsMinimumCut
      S) : IsMaximum (generalDensity w a b) (induced G (innerNodes S)) := by
  sorry

end Goldberg1984
