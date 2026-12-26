module

public import Goldberg1984.Programs.Load
public import Goldberg1984.Programs.LowerBound

/-! # The program for the binary search -/

@[expose] public section

namespace Goldberg1984

/-- The binary search. The registers `l`, `h` and `d` have the first interval and the precision
`δ`, and the first `V₁` is the vertex `0`. -/
theorem exists_search_program {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (a b : Fin n → ℝ) (B l u δ : ℝ) (k : ℕ) (s : Memory) (h0 : 0 < n),
        (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < b i) → 0 ≤ B →
        (∀ i, weightedDegree G w i + 2 * a i ≤ B + 2 * l * b i) →
        s.HoldsProblem G w a b B → s.real "l" = l → s.real "h" = u → s.real "d" = δ → 0 < δ →
        u - l < 2 ^ k * δ →
          Within P s (C * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
            ∃ i, Search (guessNetwork G w a b B) δ i l u {⟨0, h0⟩} (s'.marked n) := by
  sorry

end Goldberg1984
