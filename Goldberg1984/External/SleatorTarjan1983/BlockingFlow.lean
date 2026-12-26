module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Goldberg1984.External.SleatorTarjan1983.DynamicTrees

/-! # Blocking flows with dynamic trees

Sleator and Tarjan 1983, Section 6: the trees are made of the arcs on which the search for a path to
the sink currently advances, with their residual capacities as costs, so that an augmentation takes
one operation, and all of them take `O((k + A) log k)` steps. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 External.Dinitz1970

/-- A program for a blocking flow from dynamic trees. -/
theorem exists_blockingFlow_program (Y : DynamicTrees) : ∃ (B : Program) (C : ℕ), B.IsAdditive ∧
    FindsBlockingFlow B fun k A => C * ((k + A) * (Nat.log 2 k + 1)) := by
  sorry

end External.SleatorTarjan1983
