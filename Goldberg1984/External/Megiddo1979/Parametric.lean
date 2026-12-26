module

public import Goldberg1984.Machine.Rename
public import Mathlib.Order.Interval.Set.Basic

/-! # Megiddo's parametric technique

Megiddo, "Combinatorial optimization with rational objective functions", Math. Oper. Res. 4 (1979),
414-424. A program `A` that uses only additions and comparisons of real numbers runs on numbers that
are linear functions of a parameter `g`: each number is kept as a constant term and a slope. A
comparison of two linear functions has at most one critical value `g'`. When `g'` is inside the
current interval `[x, y)` of an unknown number `D`, a program `O` decides whether `g' ≤ D`, and the
interval is cut at `g'`. -/

@[expose] public section

namespace External.Megiddo1979

open Goldberg1984

/-- The memory whose real numbers are the values at `g` of the linear functions with the constant
terms of `s₀` and the slopes of `s₁`. Its natural numbers are those of `s₀`. -/
noncomputable def line (s₀ s₁ : Memory) (g : ℝ) : Memory where
  nat := s₀.nat
  natArray := s₀.natArray
  real x := s₀.real x + g * s₁.real x
  realArray a i := s₀.realArray a i + g * s₁.realArray a i

/-- The memory of the simulation, at `g`: the constant terms have the prefix `c.` and the slopes
the prefix `d.`. -/
noncomputable def lineOf (s : Memory) (g : ℝ) : Memory :=
  line (s.comap ("c." ++ ·)) (s.comap ("d." ++ ·)) g

/-- The names of the simulation: the linear functions, the interval, and its own registers. -/
def simulationNames : Set String := named "c." ∪ named "d." ∪ named "z."

/-- **Section 5** (`cited:megiddo`). Megiddo's simulation of `A`, with the interval in the registers
`z.x` and `z.y`. The program `O` decides whether the number in the register `z.g` is at most `D`, in
`tO` steps. When `A` takes at most `t` steps, `p` of them comparisons, the simulation takes `O(t + p
tO)` steps, and ends with an interval in which `A` runs in the same way for every `g`. -/
theorem exists_simulation (A O : Program) (hA : A.IsAdditive) : ∃ (P : Program) (C : ℕ),
    ∀ (s : Memory) (D : ℝ) (t p tO : ℕ) (I : Memory → Prop), I s →
      (∀ s₁ s₂, I s₁ → AgreeOff simulationNames s₁ s₂ → I s₂) →
      (∀ s₁, I s₁ → Within O s₁ tO fun s₂ => I s₂ ∧
        AgreeOff simulationNamesᶜ s₁ s₂ ∧ (s₂.nat "o" = 1 ↔ s₁.real "z.g" ≤ D)) →
      s.real "z.x" ≤ D → D < s.real "z.y" →
      (∀ g ∈ Set.Ico (s.real "z.x") (s.real "z.y"),
        ∃ t' q s', Runs A (lineOf s g) t' q s' ∧ t' ≤ t ∧ q ≤ p) →
        Within P s (C * (t + p * (tO + 1))) fun s' => I s' ∧ s'.real "z.x" ≤ D ∧
          D < s'.real "z.y" ∧ s.real "z.x" ≤ s'.real "z.x" ∧ s'.real "z.y" ≤ s.real "z.y" ∧
            ∃ t' q, ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
              Runs A (lineOf s g) t' q (lineOf s' g) := by
  sorry

end External.Megiddo1979
