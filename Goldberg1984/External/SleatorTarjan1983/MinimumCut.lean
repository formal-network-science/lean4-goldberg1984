module

public import Goldberg1984.External.Dinitz1970.MinimumCut
public import Goldberg1984.External.SleatorTarjan1983.BlockingFlow

/-! # The algorithm of Sleator and Tarjan

A minimum cut in `O(v e log v)` steps, where the number of vertices is at most in proportion to that
of the arcs. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984

/-- **Section 4** (`cited:sleator-tarjan`). Sleator and Tarjan 1983: a minimum capacity cut in a
network with `v` vertices and `e` arcs in `O(v (v + e) log v)` steps, which is `O(v e log v)` when
`v = O(e)`. -/
theorem exists_minimumCut_program : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v e => C * (v * (v + e) * Nat.log 2 v))
      (fun v e => C * (v * (v + e) * Nat.log 2 v)) := by
  sorry

end External.SleatorTarjan1983
