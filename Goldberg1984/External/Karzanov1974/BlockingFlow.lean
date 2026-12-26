module

public import Goldberg1984.External.Dinitz1970.BlockingFlow

/-! # Karzanov's blocking flow

Karzanov, "Determining the maximal flow in a network by the method of preflows", Soviet Math. Dokl.
15 (1974), 434-437: a blocking flow of the layered network by a preflow, whose excesses are pushed
forward level by level and then balanced, from the last level to the first. Each node is balanced
at most once, and the time is `O(k²)` besides the reading of the arcs. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984 External.Dinitz1970

/-- Karzanov's program for a blocking flow. -/
theorem exists_blockingFlow_program : ∃ (B : Program) (C : ℕ), B.IsAdditive ∧
    FindsBlockingFlow B fun k A => C * (k ^ 2 + A) := by
  sorry

end External.Karzanov1974
