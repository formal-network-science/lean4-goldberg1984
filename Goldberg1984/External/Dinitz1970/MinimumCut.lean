module

public import Goldberg1984.External.Dinitz1970.BlockingFlow

/-! # Minimum cuts by blocking flows

Dinitz, "Algorithm for solution of a problem of maximum flow in networks with power estimation",
Soviet Math. Dokl. 11 (1970): a maximum flow is reached after at most `k - 1` phases, since each one
increases the distance from the source to the sink in the residual network. The nodes that do not
reach the sink in the last residual network are the maximal set `S` of a minimum cut. -/

@[expose] public section

namespace External.Dinitz1970

open Goldberg1984

/-- From a program that finds blocking flows in the time `T`, one that finds a minimum cut with a
maximal `S`. It makes at most as many comparisons as steps. -/
theorem exists_minimumCut_program {B : Program} {T : ℕ → ℕ → ℕ} (hB : FindsBlockingFlow B T)
    (hA : B.IsAdditive) : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
      FindsMaximalMinimumCut Q (fun v e => C * (v * (T v (2 * e) + v + e)))
        (fun v e => C * (v * (T v (2 * e) + v + e))) := by
  sorry

end External.Dinitz1970
