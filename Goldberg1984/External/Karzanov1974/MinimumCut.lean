module

public import Goldberg1984.External.Dinitz1970.MinimumCut
public import Goldberg1984.External.Karzanov1974.BlockingFlow

/-! # Karzanov's algorithm

A minimum cut in `O(v³)` steps. The program uses only additions and comparisons of capacities, and
finds a maximal `S`. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984

/-- **Section 4** (`cited:karzanov`). Karzanov 1974: a minimum capacity cut in a network with `v`
vertices in `O(v³)` steps. -/
theorem exists_minimumCut_program : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v _ => C * v ^ 3) (fun v _ => C * v ^ 3) := by
  sorry

end External.Karzanov1974
