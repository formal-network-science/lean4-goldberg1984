module

public import Goldberg1984.Programs.LowerBound.Bipartition
public import Goldberg1984.Programs.LowerBound.Network

/-! # The time to read the network

A program that finds minimum cuts must read the capacities, so that its time is at least linear in
the size of the network of Section 2.

The paper gives no argument for it. The one here takes a partition of the vertices with half of the
edges across, and the capacities of `sideNetwork`, for which only one cut is minimum and has the
capacity `0`. The program must read the capacity of every arc across this cut, because a greater
capacity on any one of them would give another minimum cut. -/

@[expose] public section

namespace Goldberg1984

open LowerBound in
/-- **Section 4** (`thm:3.dominating`). The time of a program that finds minimum cuts is at least
linear in the size of the network of Section 2, so that "finding min-cut is the dominating step". -/
theorem exists_le_time {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      n + G.edgeSet.ncard ≤ c * M (n + 2) (2 * (n + G.edgeSet.ncard)) := by
  refine ⟨2 * Q.accesses, fun n G _ => ?_⟩
  have : Finite (Node (Fin n)) := Finite.of_equiv _ (nodeEquiv n).symm
  obtain ⟨A, hA⟩ := exists_bipartition G
  have harcs : (sideNetwork G A).arcs.ncard = 2 * (n + G.edgeSet.ncard) := by
    have h := ncard_arcs_guessNetwork G (fun _ => 1) (fun _ => 0) (fun _ => 1) G.edgeSet.ncard 0
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hread := ncard_le_of_findsMinimumCut_map hQ (nodeEquiv n) (sideNetwork_isProper G A)
    (X := {p | p ∈ (sideNetwork G A).arcs ∧ p.1 ∈ side A ∧ p.2 ∉ side A})
    (fun S => eq_side_of_isMinimumCut) (fun p hp => hp.1) (by norm_num : (0 : ℝ) ≤ 3)
    (fun p hp => not_isMinimumCut_setCapacity hp.1 hp.2.1 hp.2.2)
  have hcount := (le_ncard_arcs_across G A).trans hread
  rw [harcs, Nat.card_eq_fintype_card, Fintype.card_fin] at hcount
  rw [mul_assoc]
  omega

end Goldberg1984
