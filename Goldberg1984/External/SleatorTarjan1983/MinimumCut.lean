module

public import Goldberg1984.External.Dinitz1970.MinimumCut
public import Goldberg1984.External.SleatorTarjan1983.BlockingFlow
public import Goldberg1984.External.SleatorTarjan1983.Construction

/-! # The algorithm of Sleator and Tarjan

A minimum cut in `O(v e log v)` steps, where the number of vertices is at most in proportion to that
of the arcs. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984

/-- The time of the phases with a program for a blocking flow that takes the time
`c (v + 2e) (log v + 1)`. -/
private theorem phases_time_le (c C v e : ℕ) (hv : 2 ≤ v) :
    C * (v * (c * ((v + 2 * e) * (Nat.log 2 v + 1)) + v + e)) ≤
      C * (4 * c + 1) * (v * (v + e) * Nat.log 2 v) := by
  have h1 : 1 ≤ Nat.log 2 v := Nat.log_pos one_lt_two hv
  have h2 : (v + 2 * e) * (Nat.log 2 v + 1) ≤ 4 * ((v + e) * Nat.log 2 v) :=
    calc (v + 2 * e) * (Nat.log 2 v + 1) ≤ (2 * (v + e)) * (2 * Nat.log 2 v) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((v + e) * Nat.log 2 v) := by ring
  have h3 : v + e ≤ (v + e) * Nat.log 2 v := Nat.le_mul_of_pos_right _ h1
  calc C * (v * (c * ((v + 2 * e) * (Nat.log 2 v + 1)) + v + e))
      ≤ C * (v * (c * (4 * ((v + e) * Nat.log 2 v)) + (v + e) * Nat.log 2 v)) := by
        refine Nat.mul_le_mul_left C (Nat.mul_le_mul_left v ?_)
        have := Nat.mul_le_mul_left c h2
        omega
    _ = C * (4 * c + 1) * (v * (v + e) * Nat.log 2 v) := by ring

/-- **Section 4** (`cited:sleator-tarjan`). Sleator and Tarjan 1983: a minimum capacity cut in a
network with `v` vertices and `e` arcs in `O(v (v + e) log v)` steps, which is `O(v e log v)` when
`v = O(e)`. -/
theorem exists_minimumCut_program : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v e => C * (v * (v + e) * Nat.log 2 v))
      (fun v e => C * (v * (v + e) * Nat.log 2 v)) := by
  obtain ⟨Y⟩ := nonempty_dynamicTrees
  obtain ⟨B, c, hB, hf⟩ := exists_blockingFlow_program Y
  obtain ⟨Q, C, hQ, hcut⟩ := External.Dinitz1970.exists_minimumCut_program hf hB
  refine ⟨Q, C * (4 * c + 1), hQ, fun k 𝒩 h𝒩 s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, hq, hS⟩ := hcut k 𝒩 h𝒩 s hs
  have hk : 2 ≤ k := by
    have h1 := 𝒩.source.isLt
    have h2 := 𝒩.sink.isLt
    have h3 := Fin.val_injective.ne h𝒩.source_ne_sink
    omega
  have hle := phases_time_le c C k 𝒩.arcs.ncard hk
  exact ⟨t, q, s', hr, ht.trans hle, hq.trans hle, hS⟩

end External.SleatorTarjan1983
