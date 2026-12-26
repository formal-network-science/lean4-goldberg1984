module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Goldberg1984.External.SleatorTarjan1983.DynamicTrees
public import Goldberg1984.External.SleatorTarjan1983.Flow.Search

/-! # Blocking flows with dynamic trees

Sleator and Tarjan 1983, Section 6: the trees are made of the arcs on which the search for a path to
the sink currently advances, with their residual capacities as costs. An augmentation takes one
`mincost` and one `update`, whatever the length of the path, and one more `mincost` and one `cut`
for each arc that it saturates. In all there are `O(k + A)` operations, in `O((k + A) log k)`
steps. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 External.Dinitz1970

/-- The time of the program for a blocking flow, where `c` is the constant of the trees. -/
private theorem time_le (c k A : ℕ) (hk : 1 ≤ k) :
    3 * A + 5 * k + c * (k + 1) + 6 + (6 * (c * (Nat.log 2 k + 1)) + 60) * (6 * (k + A) + 1) +
      ((c * (Nat.log 2 k + 1) + 7) * k + 3) ≤
        (45 * c + 450) * ((k + A) * (Nat.log 2 k + 1)) := by
  generalize Nat.log 2 k = d
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  ring_nf
  nlinarith [Nat.zero_le (c * d), Nat.zero_le (c * j), Nat.zero_le (c * A),
    Nat.zero_le (c * d * j), Nat.zero_le (c * d * A), Nat.zero_le (d * j), Nat.zero_le (d * A)]

/-- A program for a blocking flow from dynamic trees. -/
theorem exists_blockingFlow_program (Y : DynamicTrees) : ∃ (B : Program) (C : ℕ), B.IsAdditive ∧
    FindsBlockingFlow B fun k A => C * ((k + A) * (Nat.log 2 k + 1)) := by
  refine ⟨Flow.blockingFlow Y, 45 * Y.C + 450, Flow.blockingFlow_isAdditive Y,
    Flow.blockingFlow_writesIn Y, fun R lv s hR _ _ hs hlv => ?_⟩
  exact (Flow.blockingFlow_spec hR ⟨hs, hlv.level⟩).mono
    (time_le Y.C R.k R.A (Nat.one_le_of_lt hR.source_lt)) fun _ h => h

end External.SleatorTarjan1983
