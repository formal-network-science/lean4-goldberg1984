module

public import Goldberg1984.Networks
import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow

/-! # The max-flow min-cut theorem

The theorem of Ford and Fulkerson, "Maximal flow through a network", Canad. J. Math. 8 (1956),
399-404, which has it for undirected networks. Section 1 of the paper takes it as known.

It is proved from two theorems of the library cslib-frontier, for a matrix of capacities on the
ordered pairs of nodes: `Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween`, that the
largest value of a flow is the least capacity of a cut, and
`Cslib.Algorithms.Lean.MaxFlow.IsFeasibleRealFlow.realNetOut_le_cutWeight`, that the value of a flow
is at most the capacity of any cut. There a flow of maximum value comes from the duality of linear
programs, and the nodes that the source reaches in its residual network form a cut whose capacity is
its value. This cut is that of the labelled nodes in the second article of Ford and Fulkerson, "A
simple algorithm for finding maximal network flows and an application to the Hitchcock problem",
Canad. J. Math. 9 (1957), 210-218, which is about directed networks with integral capacities. -/

@[expose] public section

namespace External.MaxFlowMinCut

open Goldberg1984 Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

open scoped Classical in
/-- The capacity of a cut is the weight of the cut for the matrix of the capacities. -/
private theorem cutWeight_eq {N : Type*} [Fintype N] {𝒩 : Network N} (S : Set N) :
    cutWeight 𝒩.capacity S.toFinset = 𝒩.cutCapacity S := by
  rw [Network.cutCapacity_eq_sum, cutWeight, ← Finset.sum_product', ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **Section 1** (`cited:max-flow-min-cut`). The max-flow min-cut theorem: a cut is a minimum cut
if and only if there is a flow `f` whose value, the net flow out of the source, is the capacity of
the cut. The proof takes a flow of maximum value and a cut of least capacity, which are equal by the
theorem of cslib-frontier. -/
theorem isMinimumCut_iff_flow {N : Type*} [Finite N] {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S : Set N}
    (hS : 𝒩.IsCut S) : 𝒩.IsMinimumCut S ↔ ∃ f : N → N → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 𝒩.capacity i j) ∧
        (∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → ∑ᶠ j, f j i = ∑ᶠ j, f i j) ∧
          ∑ᶠ j, f 𝒩.source j - ∑ᶠ j, f j 𝒩.source = 𝒩.cutCapacity S := by
  classical
  have := Fintype.ofFinite N
  simp only [finsum_eq_sum_of_fintype]
  have hle {f : N × N → ℝ} (hf : IsFeasibleRealFlow 𝒩.capacity 𝒩.source 𝒩.sink f) {S' : Set N}
      (hS' : 𝒩.IsCut S') : realNetOut f 𝒩.source ≤ 𝒩.cutCapacity S' :=
    cutWeight_eq S' ▸ hf.realNetOut_le_cutWeight (by simpa using hS'.1) (by simpa using hS'.2)
  constructor
  · intro hmin
    obtain ⟨⟨f, hf, hv⟩, -⟩ :=
      isMaxRealFlow_minRealCutBetween h𝒩.capacity_nonneg h𝒩.source_ne_sink
    obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween 𝒩.capacity h𝒩.source_ne_sink
    refine ⟨fun i j => f (i, j), fun i j => ⟨hf.1 i j, hf.2.1 i j⟩, hf.2.2, (hle hf hS).antisymm ?_⟩
    have h := hmin.2 X ⟨hs, ht⟩
    rw [← cutWeight_eq (X : Set N), Finset.toFinset_coe, hX] at h
    exact h.trans_eq hv.symm
  · rintro ⟨f, hb, hc, hv⟩
    have hf : IsFeasibleRealFlow 𝒩.capacity 𝒩.source 𝒩.sink fun p => f p.1 p.2 :=
      ⟨fun i j => (hb i j).1, fun i j => (hb i j).2, hc⟩
    exact ⟨hS, fun S' hS' => hv ▸ hle hf hS'⟩

end External.MaxFlowMinCut
