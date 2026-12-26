module

public import Goldberg1984.External.Karzanov1974.MinimumCut
public import Goldberg1984.Programs.BinarySearch
public import Goldberg1984.Programs.Parametric
public import Goldberg1984.Section5

/-! # The running times of Section 5

The input is a graph with weights on the edges: rational numbers, given by their numerators and
denominators, or real numbers. -/

@[expose] public section

namespace Goldberg1984

/-- **Section 5** (`sec5:rational`). The algorithm for rational weights `p / q`, with a program for
the minimum cut. The input has the numerators and the denominators in the arrays `p` and `q`, and
its length is `l`. -/
theorem rational_weights {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- **Section 5** (`sec5:rational.karzanov`). "If we use Karzanov min-cut algorithm, the running
time is `O(l n³) ≤ O(l⁴)`." -/
theorem rational_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- **Section 5** (`sec5:real`). The algorithm for real weights, with Megiddo's technique. The
program for the minimum cut uses only additions and comparisons, and finds a maximal `S`. When it
takes `M` steps, of which `p` are comparisons, the algorithm takes `O((p + 1) M)` steps: `O(p (p +
q))` with `q` additions. -/
theorem real_weights {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧
          t ≤ C * ((p (n + 2) (2 * (n + G.edgeSet.ncard)) + 1) *
            M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
              IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  sorry

/-- **Section 5** (`sec5:real.karzanov`). "If Karzanov min-cut algorithm is used, the running time
is `O(n⁶)`." -/
theorem real_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧ t ≤ C * n ^ 6 ∧
          IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  sorry

end Goldberg1984
