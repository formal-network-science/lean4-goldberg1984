module

public import Goldberg1984.External.Dinitz1970.MinimumCut
public import Goldberg1984.External.Karzanov1974.BlockingFlow

/-! # Karzanov's algorithm

A minimum cut in `O(v³)` steps. The program uses only additions, subtractions and comparisons of
capacities, and finds a maximal `S`. The article of Karzanov finds a maximum flow in `O(v³)` steps.
The minimum cut and its maximal set `S`, which the paper takes from this flow, come from the search
of `External.Dinitz1970.exists_minimumCut_program`. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984

/-- **Section 4** (`cited:karzanov`). By Karzanov 1974, a minimum capacity cut in a network with `v`
vertices in `O(v³)` steps. The article has the maximum flow, and the cut is supplied here. -/
theorem exists_minimumCut_program : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v _ => C * v ^ 3) (fun v _ => C * v ^ 3) := by
  obtain ⟨B, C, hA, hB⟩ := exists_blockingFlow_program
  obtain ⟨Q, C', hQ, hQ'⟩ := External.Dinitz1970.exists_minimumCut_program hB hA
  -- there are at most `v²` arcs, one for each pair of nodes
  have key : ∀ v e : ℕ, e ≤ v * v →
      C' * (v * (C * (v ^ 2 + 2 * e) + v + e)) ≤ C' * (3 * C + 2) * v ^ 3 := by
    intro v e he
    have h1 : v ≤ v * v := Nat.le_mul_self v
    have h2 : C * (v ^ 2 + 2 * e) + v + e ≤ (3 * C + 2) * (v * v) := by
      have := Nat.mul_le_mul_left C (show v ^ 2 + 2 * e ≤ 3 * (v * v) by rw [sq]; omega)
      calc C * (v ^ 2 + 2 * e) + v + e ≤ C * (3 * (v * v)) + v * v + v * v := by omega
        _ = (3 * C + 2) * (v * v) := by ring
    calc C' * (v * (C * (v ^ 2 + 2 * e) + v + e)) ≤ C' * (v * ((3 * C + 2) * (v * v))) := by
          gcongr
      _ = C' * (3 * C + 2) * v ^ 3 := by ring
  refine ⟨Q, C' * (3 * C + 2), hQ, fun v 𝒩 h𝒩 s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, hq, hS⟩ := hQ' v 𝒩 h𝒩 s hs
  have harcs : 𝒩.arcs.ncard ≤ v * v := by
    simpa using Set.ncard_le_card 𝒩.arcs
  exact ⟨t, q, s', hr, ht.trans (key v _ harcs), hq.trans (key v _ harcs), hS⟩

end External.Karzanov1974
