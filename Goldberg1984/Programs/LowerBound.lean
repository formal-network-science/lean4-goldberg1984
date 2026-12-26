module

public import Goldberg1984.Programs.Load

/-! # The time to read the network

A program that finds minimum cuts must read the capacities, so that its time is at least linear in the
size of the network of Section 2. -/

@[expose] public section

namespace Goldberg1984

/-- **Section 4** (`thm:3.dominating`). The time of a program that finds minimum cuts is at least
linear in the size of the network of Section 2, so that "finding min-cut is the dominating step". -/
theorem exists_le_time {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      n + G.edgeSet.ncard ≤ c * M (n + 2) (2 * (n + G.edgeSet.ncard)) := by
  sorry

end Goldberg1984
