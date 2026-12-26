module

public import Goldberg1984.Networks

/-! # The max-flow min-cut theorem

Ford and Fulkerson, "Maximal flow through a network", Canad. J. Math. 8 (1956), 399-404. Section 1 of
the paper takes it as known. -/

@[expose] public section

namespace External.FordFulkerson1956

open Goldberg1984

/-- **Section 1** (`cited:max-flow-min-cut`). The max-flow min-cut theorem: a cut is a minimum cut
if and only if there is a flow `f` whose value, the net flow out of the source, is the capacity of
the cut. -/
theorem isMinimumCut_iff_flow {N : Type*} [Finite N] {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S : Set N}
    (hS : 𝒩.IsCut S) : 𝒩.IsMinimumCut S ↔ ∃ f : N → N → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 𝒩.capacity i j) ∧
        (∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → ∑ᶠ j, f j i = ∑ᶠ j, f i j) ∧
          ∑ᶠ j, f 𝒩.source j - ∑ᶠ j, f j 𝒩.source = 𝒩.cutCapacity S := by
  sorry

end External.FordFulkerson1956
