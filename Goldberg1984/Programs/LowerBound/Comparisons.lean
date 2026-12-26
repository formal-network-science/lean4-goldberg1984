module

public import Goldberg1984.Programs.LowerBound.Network

/-! # A program that finds maximal minimum cuts compares real numbers

A run without comparisons of real numbers does not depend on the capacities. A program that makes
none returns the same set for two networks with the same arcs, while `sideNetwork` gives different
minimum cuts for the set of all vertices and for the empty set. -/

@[expose] public section

namespace Goldberg1984

open LowerBound in
/-- A program that finds the minimum cuts with a maximal `S` makes a comparison of real numbers on
some network with the arcs of the network of Section 2, so that its bound on their number is at
least `1`. -/
theorem one_le_comparisons {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) : 1 ≤ p (n + 2) (2 * (n + G.edgeSet.ncard)) := by
  by_contra hp
  have hp0 : p (n + 2) (2 * (n + G.edgeSet.ncard)) = 0 := by omega
  let 𝒩 : Set (Fin n) → Network (Fin (n + 2)) := fun A => (sideNetwork G A).map (nodeEquiv n)
  have hproper (A : Set (Fin n)) : (𝒩 A).IsProper :=
    (Network.isProper_map (nodeEquiv n)).2 (sideNetwork_isProper G A)
  have harcs (A : Set (Fin n)) : (𝒩 A).arcs.ncard = 2 * (n + G.edgeSet.ncard) := by
    rw [Network.ncard_arcs_map, ncard_arcs_sideNetwork, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hside {A : Set (Fin n)} {S : Set (Fin (n + 2))} (hS : Maximal (𝒩 A).IsMinimumCut S) :
      nodeEquiv n ⁻¹' S = side A :=
    eq_side_of_isMinimumCut ((Network.isMinimumCut_map (nodeEquiv n)).1 hS.prop)
  obtain ⟨s, s₂, hs, hs₂, heq⟩ :=
    exists_holdsNetwork_natEq (𝒩 := 𝒩 Set.univ) (𝒩' := 𝒩 ∅) rfl rfl rfl
  obtain ⟨t, q, s', hr, -, hq, hS⟩ := hQ _ _ (hproper Set.univ) s hs
  obtain ⟨t₂, q₂, s₂', hr₂, -, -, hS₂⟩ := hQ _ _ (hproper ∅) s₂ hs₂
  rw [harcs, hp0] at hq
  obtain ⟨s₃, hr₃, heq'⟩ := hr.exists_natEq (Nat.le_zero.1 hq) s₂ heq
  obtain ⟨-, -, rfl⟩ := runs_unique hr₃ hr₂
  have hmarked : s₃.marked (n + 2) = s'.marked (n + 2) := by
    simp only [Memory.marked, heq'.natArray]
  have h : side (∅ : Set (Fin n)) = side Set.univ := by
    rw [← hside hS₂, ← hside hS, hmarked]
  have hmem : Node.vertex ⟨0, hn⟩ ∈ side (∅ : Set (Fin n)) := by
    rw [h, vertex_mem_side]
    exact Set.mem_univ _
  exact vertex_mem_side.1 hmem

end Goldberg1984
