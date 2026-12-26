module

public import Goldberg1984.External.Megiddo1979.Simulation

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

/-- **Section 5** (`cited:megiddo`). The algorithm in the proof of Megiddo's main theorem, in a
general form. The theorem says: if a problem `A`, to minimize a linear function under constraints,
is solvable within `O(p)` comparisons and `O(q)` additions, then the problem `B`, to minimize a
ratio of linear functions under the same constraints, is solvable in time `O(p (q + p))`. The
statement here has no optimization problem. `A` is any program that uses only additions and
comparisons, and the unknown number `D`, the optimal value of `B` in the source, is given by a
program `O` that decides whether the number in the register `z.g`, inside the first interval, is at
most `D`, in `tO` steps.

The simulation of `A` has the interval in the registers `z.x` and `z.y`. When `A` takes at most `t`
steps, `p` of them comparisons, the simulation takes `O(t + p tO)` steps, and ends with an interval
in which `A` runs in the same way for every `g`. With `t = q + p`, and a run of `A` for `O`, this is
the time of the theorem. -/
theorem exists_simulation (A O : Program) (hA : A.IsAdditive) : ∃ (P : Program) (C : ℕ),
    ∀ (s : Memory) (D : ℝ) (t p tO : ℕ) (I : Memory → Prop), I s →
      (∀ s₁ s₂, I s₁ → AgreeOff simulationNames s₁ s₂ → I s₂) →
      (∀ s₁, I s₁ → s₁.real "z.g" ∈ Set.Ioo (s.real "z.x") (s.real "z.y") →
        Within O s₁ tO fun s₂ => I s₂ ∧
          AgreeOff simulationNamesᶜ s₁ s₂ ∧ (s₂.nat "o" = 1 ↔ s₁.real "z.g" ≤ D)) →
      s.real "z.x" ≤ D → D < s.real "z.y" →
      (∀ g ∈ Set.Ico (s.real "z.x") (s.real "z.y"),
        ∃ t' q s', Runs A (lineOf s g) t' q s' ∧ t' ≤ t ∧ q ≤ p) →
        Within P s (C * (t + p * (tO + 1))) fun s' => I s' ∧ s'.real "z.x" ≤ D ∧
          D < s'.real "z.y" ∧ s.real "z.x" ≤ s'.real "z.x" ∧ s'.real "z.y" ≤ s.real "z.y" ∧
            ∃ t' q, ∀ g ∈ Set.Ioo (s'.real "z.x") (s'.real "z.y"),
              Runs A (lineOf s g) t' q (lineOf s' g) := by
  refine ⟨simulate O A, 20, fun s D t p tO I hs inv run hx hy h => ?_⟩
  have hO : Decides O I D (s.real "z.x") (s.real "z.y") tO := ⟨inv, run⟩
  have hready : Ready I D (s.real "z.x") (s.real "z.y") s := ⟨hs, hx, hy, le_rfl, le_rfl⟩
  obtain ⟨t', q, u, r, s', hr, hu, hn, hA'⟩ := simulate_spec (T := t) hO hA hready fun g hg => by
    obtain ⟨t', q, s', hr, ht, -⟩ := h g (Set.Ioo_subset_Ico_self hg)
    exact ⟨t', ht, q, s', hr⟩
  -- the bounds on the common run come from any `g` in the interval that is left
  obtain ⟨g, hg⟩ := hn.ready.nonempty
  obtain ⟨t₁, q₁, s₁, hr₁, ht₁, hq₁⟩ := h g (Set.Ioo_subset_Ico_self (hn.mem hg))
  obtain ⟨rfl, rfl, -⟩ := runs_unique hr₁ (hA' g hg)
  refine ⟨u, r, s', hr, hu.trans ?_, hn.ready.inv, hn.ready.le, hn.ready.lt, hn.left, hn.right,
    t₁, q₁, hA'⟩
  exact Nat.mul_le_mul_left _ (Nat.add_le_add ht₁ (Nat.mul_le_mul_right _ hq₁))

end External.Megiddo1979
