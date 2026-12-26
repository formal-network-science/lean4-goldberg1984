module

public import Goldberg1984.External.Megiddo1979.Parametric
public import Goldberg1984.Programs.Load
public import Goldberg1984.Programs.LowerBound

/-! # The program for the search with a parameter

Megiddo's technique, applied to a program for the minimum cut on the network whose guess `g` is a
parameter. -/

@[expose] public section

namespace Goldberg1984

/-- Megiddo's search. The register `l` has the density of the vertex `0`, and the register `h` a
number greater than `D`. -/
theorem exists_parametric_program {Q : Program} {M p : ℕ → ℕ → ℕ}
    (hQ : FindsMaximalMinimumCut Q M p) (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (a b : Fin n → ℝ) (B l u : ℝ) (s : Memory) (h0 : 0 < n),
        (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < b i) → 0 ≤ B →
        (∀ i, weightedDegree G w i + 2 * a i ≤ B + 2 * l * b i) →
        s.HoldsProblem G w a b B → s.real "l" = l → s.real "h" = u →
        l = a ⟨0, h0⟩ / b ⟨0, h0⟩ → maximum (generalDensity (G := G) w a b) < u →
          Within P s (C * ((p (n + 2) (2 * (n + G.edgeSet.ncard)) + 1) *
              M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
            IsMaximum (generalDensity w a b) (induced G (s'.marked n)) := by
  sorry

end Goldberg1984
