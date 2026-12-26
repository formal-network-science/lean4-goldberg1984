module

public import Goldberg1984.External.Megiddo1979.Parametric
public import Goldberg1984.Programs.Load
public import Goldberg1984.Programs.LowerBound
public import Goldberg1984.Programs.Parametric.Stages

/-! # The program for the search with a parameter

Megiddo's technique, applied to a program for the minimum cut on the network whose guess `g` is a
parameter. -/

@[expose] public section

namespace Goldberg1984

namespace ParametricSearch

open External.Megiddo1979

/-- A program that finds maximal minimum cuts finds minimum cuts. -/
theorem findsMinimumCut {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p) :
    FindsMinimumCut Q M := fun k 𝒩 h𝒩 s hs => by
  obtain ⟨t, q, s', hr, ht, -, hS⟩ := hQ k 𝒩 h𝒩 s hs
  exact ⟨t, q, s', hr, ht, hS.prop⟩

/-- The names of the simulation are apart from the input. -/
theorem holdsProblem_of_simulationNames {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    {a b : Fin n → ℝ} {B : ℝ} {s s' : Memory} (hs : s.HoldsProblem G w a b B)
    (h : AgreeOff simulationNames s s') : s'.HoldsProblem G w a b B :=
  holdsProblem_of_prepareNames (h.mono fun _ hx => .inl (.inl hx)) hs

/-- The sum of the times of the stages: `N` is `n + m`, the size of the graph, `M` the time and `p`
the number of comparisons of the program for the minimum cut. -/
theorem time_le {C₀ C₁ c n N M p : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) (hM : N ≤ c * M) :
    C₀ * N + 14 * N + 9 + (C₁ * (M + p * (C₀ * N + M + 4 * n + 4 + 1)) +
      (C₀ * N + M + 3 * n + 3)) ≤
        ((2 * C₀ + 29) * c + 1 + C₁ * (1 + (C₀ + 9) * c + 1)) * ((p + 1) * M) := by
  have h₁ : C₀ * N + M + 4 * n + 4 + 1 ≤ ((C₀ + 9) * c + 1) * M := by
    calc C₀ * N + M + 4 * n + 4 + 1 ≤ (C₀ + 9) * N + M := by rw [Nat.add_mul]; omega
      _ ≤ (C₀ + 9) * (c * M) + M := by gcongr
      _ = ((C₀ + 9) * c + 1) * M := by ring
  have h₂ : C₀ * N + 14 * N + 9 + (C₀ * N + M + 3 * n + 3) ≤ ((2 * C₀ + 29) * c + 1) * M := by
    calc C₀ * N + 14 * N + 9 + (C₀ * N + M + 3 * n + 3) ≤ (2 * C₀ + 29) * N + M := by
          rw [Nat.add_mul, Nat.mul_assoc]; omega
      _ ≤ (2 * C₀ + 29) * (c * M) + M := by gcongr
      _ = ((2 * C₀ + 29) * c + 1) * M := by ring
  calc _ = C₀ * N + 14 * N + 9 + (C₀ * N + M + 3 * n + 3) +
        C₁ * (M + p * (C₀ * N + M + 4 * n + 4 + 1)) := by ring
    _ ≤ ((2 * C₀ + 29) * c + 1) * M + C₁ * (M + p * (((C₀ + 9) * c + 1) * M)) := by gcongr
    _ ≤ ((2 * C₀ + 29) * c + 1) * ((p + 1) * M) +
        C₁ * ((p + 1) * M + (p + 1) * (((C₀ + 9) * c + 1) * M)) := by
      have : M ≤ (p + 1) * M := Nat.le_mul_of_pos_left M p.succ_pos
      gcongr
      exact p.le_succ
    _ = _ := by ring

end ParametricSearch

open External.Megiddo1979 ParametricSearch in
/-- Megiddo's search. The register `l` has the density of the vertex `0`, and the register `h` a
number greater than `D`.

Departure from the paper: the interval of uncertainty is "initially `[-∞, ∞]`" there. The guesses
here must give nonnegative capacities, so that the first interval is finite. -/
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
  obtain ⟨L, C₀, hL⟩ : ∃ L C, Loads L C := exists_load
  obtain ⟨P, C₁, hP⟩ := exists_simulation Q (oracle L Q) hA
  obtain ⟨c, hc⟩ := exists_le_time (findsMinimumCut hQ)
  refine ⟨.seq (prepare L) (.seq P (finish L Q)),
    (2 * C₀ + 29) * c + 1 + C₁ * (1 + (C₀ + 9) * c + 1), ?_⟩
  intro n G w a b B l u s h0 hw hb hB hdeg hs hl hu hl0 hD
  have hlD : l ≤ maximum (generalDensity (G := G) w a b) := hl0 ▸ div_le_maximum G w a b _
  have hproper (g : ℝ) (hg : l ≤ g) := isProper_of_le (a := a) (g := g) hw hb hB hdeg hg
  have := Finite.of_equiv _ (nodeEquiv n).symm
  refine Within.mono ?_ (time_le (C₀ := C₀) (C₁ := C₁) (n := n) (Nat.le_add_right n _)
    (h0.trans_le (Nat.le_add_right n _)) (hc n G h0)) fun _ h => h
  -- the network with a symbolic guess, and the first interval
  refine (prepare_within hL h0 hs).seq ?_
  rintro s₁ ⟨hs₁, hx₁, hy₁, hnet⟩ -
  rw [hl] at hx₁
  rw [hu] at hy₁
  -- the simulation
  refine (hP s₁ (maximum (generalDensity (G := G) w a b)) _ _ _
    (fun s => s.HoldsProblem G w a b B) hs₁ (fun _ _ => holdsProblem_of_simulationNames)
    (fun s₂ hs₂ hg => oracle_within hL hQ h0 hw hb hs₂ (hproper _ (hx₁ ▸ hg.1.le)))
    (hx₁ ▸ hlD) (hy₁ ▸ hD) fun g hg => ?_).seq ?_
  · obtain ⟨t, q, s', hr, ht, hq, -⟩ :=
      hQ _ _ ((Network.isProper_map (nodeEquiv n)).2 (hproper g (hx₁ ▸ hg.1.le))) _ (hnet g)
    have e := ncard_arcs_numberedNetwork G w a b B g
    rw [numberedNetwork] at e
    rw [e] at ht hq
    exact ⟨t, q, s', hr, ht, hq⟩
  -- the last minimum cut
  · rintro s₂ ⟨hs₂, hx, hy, hx', -, t, q, hrun⟩ -
    have hx₂ : l ≤ s₂.real "z.x" := hx₁ ▸ hx'
    exact finish_within hL hQ h0 hw hb hs₂ (hproper _ hx₂)
      (maximum_eq_of_runs hQ h0 hw hb hx hy (fun g hg => hproper g (hx₂.trans hg)) hnet hrun)

end Goldberg1984
