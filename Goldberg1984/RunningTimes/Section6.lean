module

public import Goldberg1984.RunningTimes.Section5
public import Goldberg1984.Section6

/-! # The running times of Section 6

The input is a graph with weights on the edges and the nodes: rational numbers, given by their
numerators and denominators, or real numbers. -/

@[expose] public section

namespace Goldberg1984

/-- **Section 6** (`sec6:rational`). The first density with rational weights: `p / q` for the edges
and `p' / q'` for the nodes. -/
theorem nodeWeighted_rational {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' : Fin n → ℤ) (q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i).natAbs + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                  IsMaximum (nodeWeightedDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- **Section 6** (`sec6:real`). The first density with real weights. -/
theorem nodeWeighted_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * ((p (n + 2) (2 * (n + G.edgeSet.ncard)) + 1) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) := by
  sorry

/-- **Section 6** (`sec6:ratio.rational`). The second density with rational weights: `p / q` for the
edges and `p' / q'` for the nodes. -/
theorem ratio_rational {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < p' i ∧ 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i) + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                  IsMaximum (ratioDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- **Section 6** (`sec6:ratio.real`). The second density with real weights. -/
theorem ratio_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * ((p (n + 2) (2 * (n + G.edgeSet.ncard)) + 1) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (ratioDensity w v) (induced G (s'.marked n)) := by
  sorry

end Goldberg1984
