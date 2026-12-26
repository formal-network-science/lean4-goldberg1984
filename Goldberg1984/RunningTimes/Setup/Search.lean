module

public import Goldberg1984.Programs.BinarySearch
public import Goldberg1984.Programs.LowerBound.Comparisons
public import Goldberg1984.Programs.Parametric
public import Goldberg1984.RunningTimes.Setup.Bounds
public import Goldberg1984.RunningTimes.Setup.Totals

/-! # The searches from the weights in the memory

The programs of this file read a graph with the weights `w` of the edges, and `a` and `b` of the
nodes, compute the first interval, the precision and the capacity `M` from the totals of the
weights, and run the binary search or Megiddo's search. -/

@[expose] public section

namespace Goldberg1984.Setup

open Goldberg1984

variable {P₁ P₂ Q : Program} {M p : ℕ → ℕ → ℕ} {s : Memory} {R R' : Memory → Prop}
  {c c₁ C x y z : ℕ}

/-- A program that takes linear time does not add to the order of the time `z` of the search after
it, which is at least the time `y` of one minimum cut. -/
theorem within_seq_linear (hx : x ≤ c * y) (hy : y ≤ z) (h₁ : Within P₁ s (c₁ * x) R)
    (h₂ : ∀ s', R s' → Within P₂ s' (C * z) R') :
    Within (P₁ ;; P₂) s ((c₁ * c + C) * z) R' := by
  refine (h₁.seq fun s' hs' _ => h₂ s' hs').mono ?_ fun _ h => h
  rw [add_mul, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_left _ hy))) _

theorem le_succ_mul (k y : ℕ) : y ≤ (k + 1) * y := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)

/-- The time of one minimum cut is at most the product with the number of comparisons. -/
theorem le_comparisons_mul (h : FindsMaximalMinimumCut Q M p) {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 0 < n) : M (n + 2) (2 * (n + G.edgeSet.ncard)) ≤
      p (n + 2) (2 * (n + G.edgeSet.ncard)) * M (n + 2) (2 * (n + G.edgeSet.ncard)) :=
  Nat.le_mul_of_pos_left _ (one_le_comparisons h G hn)

/-- The assignments of the capacity `M`, of the interval and of the precision, for the values of
four expressions. -/
def assign (M l h d : RealExpr) : Program :=
  "M" ≔ᵣ M ;; "l" ≔ᵣ l ;; "h" ≔ᵣ h ;; "d" ≔ᵣ d

/-- The assignments, for the values `B`, `l`, `u` and `δ` of the expressions. -/
theorem within_assign {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    {a b : Fin n → ℝ} {eM el eh ed : RealExpr} {B l u δ : ℝ} (h : HoldsWeights s G w a b)
    (hM : eM.eval s = B) (hl : el.eval (s.setReal "M" B) = l)
    (hu : eh.eval ((s.setReal "M" B).setReal "l" l) = u)
    (hδ : ed.eval (((s.setReal "M" B).setReal "l" l).setReal "h" u) = δ) :
    Within (assign eM el eh ed) s 4 fun s' =>
      s'.HoldsProblem G w a b B ∧ s'.real "l" = l ∧ s'.real "h" = u ∧ s'.real "d" = δ := by
  apply Within.of_wp
  simp only [assign, wp_seq, wp_setReal, hM, hl, hu, hδ]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have h' := h.congr
      (s' := (((s.setReal "M" B).setReal "l" l).setReal "h" u).setReal "d" δ) rfl rfl rfl rfl
    exact ⟨h'.graph, h'.weights, h'.nodeWeights, h'.sizes, by simp⟩
  · simp
  · simp
  · simp

/-- The totals and the assignments take linear time. -/
theorem within_totals_assign {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {eM el eh ed : RealExpr} {B l u δ : ℝ}
    (h : HoldsWeights s G w a b)
    (hE : ∀ s', HoldsWeights s' G w a b → HoldsTotals s' G w a b → eM.eval s' = B ∧
      el.eval (s'.setReal "M" B) = l ∧ eh.eval ((s'.setReal "M" B).setReal "l" l) = u ∧
        ed.eval (((s'.setReal "M" B).setReal "l" l).setReal "h" u) = δ) :
    Within (totals ;; assign eM el eh ed) s (28 * (n + G.edgeSet.ncard)) fun s' =>
      s'.HoldsProblem G w a b B ∧ s'.real "l" = l ∧ s'.real "h" = u ∧ s'.real "d" = δ := by
  refine ((within_totals h hn).seq (T' := 4) ?_).mono (by omega) fun _ h => h
  rintro s' ⟨hs', ht⟩ -
  obtain ⟨hM, hl, hu, hδ⟩ := hE s' hs' ht
  exact within_assign hs' hM hl hu hδ

/-! ### The binary searches -/

/-- The precision `1 / (B (B - 1))`, for the sum `B` of the weights `b`. -/
def precision : RealExpr := .one /ᵣ ("B" *ᵣ ("B" -ᵣ .one))

/-- The search without weights `a`, which starts with `l = 0`, `u = W` and `M = W`. -/
theorem exists_search_from_zero (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (b : Fin n → ℝ) (W δ : ℝ) (k : ℕ) (s : Memory) (h0 : 0 < n),
        (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < b i) → W = ∑ᶠ e ∈ G.edgeSet, w e →
        δ = 1 / ((∑ i, b i) * ((∑ i, b i) - 1)) → 0 < δ → W < 2 ^ k * δ →
        HoldsWeights s G w (fun _ => 0) b →
          Within P s (C * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
            ∃ i, Search (guessNetwork G w (fun _ => 0) b W) δ i 0 W {⟨0, h0⟩} (s'.marked n) := by
  obtain ⟨P, C, hP⟩ := exists_search_program hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨(totals ;; assign "W" .zero "W" precision) ;; P, 28 * c + C, ?_⟩
  intro n G w b W δ k s h0 hw hb hW hδ hδ₀ hk hs
  refine within_seq_linear (hc n G h0) (le_succ_mul _ _) (within_totals_assign h0 hs
    (B := W) (l := 0) (u := W) (δ := δ) ?_) ?_
  · intro s' _ ht
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp [ht.edges, hW]
    · simp [ht.edges, hW]
    · simp [precision, ht.sizes, hδ]
  · rintro s' ⟨hs', hl, hu, hd⟩
    refine hP n G w _ b W 0 W δ k s' h0 hw hb (hW ▸ edges_nonneg hw) (fun i => ?_) hs' hl hu hd
      hδ₀ (by simpa using hk)
    have := weightedDegree_le_total hw i
    rw [← hW] at this
    simpa using this

/-- The search with weights `a` of the nodes and `b = 1`, which starts with `V₁ = {0}`, `l = a_0`,
`u = W + A` and `M = W + 4 A`, for the sum `W` of the weights of the edges and the sum `A` of the
absolute values of the weights `a`.

Departure from the paper: with weights on the nodes, `D` need not be in the first interval `[0, W]`
of Section 5. It is between the density `a_0` of the vertex `0` and `W + A`. The paper asks only for
an `m'` with which the capacities are nonnegative. -/
theorem exists_search_from_vertex (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (a : Fin n → ℝ) (W A δ : ℝ) (k : ℕ) (s : Memory) (h0 : 0 < n),
        (∀ e ∈ G.edgeSet, 0 ≤ w e) → W = ∑ᶠ e ∈ G.edgeSet, w e → A = ∑ i, |a i| →
        δ = 1 / (n * (n - 1)) → 0 < δ → W + 2 * A < 2 ^ k * δ →
        HoldsWeights s G w a (fun _ => 1) →
          Within P s (C * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
            ∃ i, Search (guessNetwork G w a (fun _ => 1) (W + 4 * A)) δ i (a ⟨0, h0⟩) (W + A)
              {⟨0, h0⟩} (s'.marked n) := by
  obtain ⟨P, C, hP⟩ := exists_search_program hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨(totals ;; assign ("W" +ᵣ ("A" +ᵣ "A" +ᵣ "A" +ᵣ "A")) ("a"⟪𝟎⟫ᵣ) ("W" +ᵣ "A")
    precision) ;; P, 28 * c + C, ?_⟩
  intro n G w a W A δ k s h0 hw hW hA hδ hδ₀ hk hs
  have hA' (i : Fin n) : |a i| ≤ A := by
    rw [hA, ← finsum_eq_sum_of_fintype]
    exact abs_le_total a i
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' ⟨0, h0⟩)
  have hW₀ : 0 ≤ W := hW ▸ edges_nonneg hw
  refine within_seq_linear (hc n G h0) (le_succ_mul _ _) (within_totals_assign h0 hs
    (B := W + 4 * A) (l := a ⟨0, h0⟩) (u := W + A) (δ := δ) ?_) ?_
  · intro s' hs' ht
    have ha : s'.realArray "a" 0 = a ⟨0, h0⟩ := hs'.nodeWeights ⟨0, h0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [RealExpr.eval, ht.edges, ht.nodes, ← hW, ← hA]
      ring
    · simpa using ha
    · simp [ht.edges, ht.nodes, hW, hA]
    · simp [precision, ht.sizes, hδ]
  · rintro s' ⟨hs', hl, hu, hd⟩
    have h₀ := abs_le.mp (hA' ⟨0, h0⟩)
    refine hP n G w a _ _ _ _ δ k s' h0 hw (fun _ => one_pos) (by positivity) (fun i => ?_) hs' hl
      hu hd hδ₀ (by linarith [h₀.1])
    have h₁ := weightedDegree_le_total hw i
    rw [← hW] at h₁
    linarith [h₀.1, (abs_le.mp (hA' i)).2]

/-! ### Megiddo's search -/

/-- Megiddo's search, which starts with the density `a_0 / b_0` of the vertex `0` and with the
number `(W + A) R + 1`, for the sum `R` of the inverses of the weights `b`.

Departure from the paper: the first interval is `[-∞, ∞]` there, and contains guesses with negative
capacities. This one contains `D`, and its guesses give nonnegative capacities. -/
theorem exists_real_search (hQ : FindsMaximalMinimumCut Q M p) (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (a b : Fin n → ℝ) (s : Memory), 0 < n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < b i) →
        HoldsWeights s G w a b →
          Within P s (C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
              M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
            IsMaximum (generalDensity w a b) (induced G (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_parametric_program hQ hA
  obtain ⟨c, hc⟩ := exists_le_time (ParametricSearch.findsMinimumCut hQ)
  refine ⟨(totals ;; assign ("W" +ᵣ ("A" +ᵣ "A") +ᵣ ("A" +ᵣ "A") *ᵣ "R" *ᵣ "B")
    ("a"⟪𝟎⟫ᵣ /ᵣ "b"⟪𝟎⟫ᵣ) (("W" +ᵣ "A") *ᵣ "R" +ᵣ .one) .zero) ;; P, 28 * c + 2 * C, ?_⟩
  intro n G w a b s h0 hw hb hs
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ᶠ e ∈ G.edgeSet, w e := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ᶠ i, |a i| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ᶠ i, b i := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ᶠ i, 1 / b i := ⟨_, rfl⟩
  have hW₀ : 0 ≤ W := hW ▸ edges_nonneg hw
  have hA' (i : Fin n) : |a i| ≤ A := hA ▸ abs_le_total a i
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' ⟨0, h0⟩)
  have hB' (i : Fin n) : b i ≤ B := by
    have := abs_le_total b i
    simp only [abs_of_pos (hb _)] at this
    exact hB ▸ this
  have hR' (i : Fin n) : 1 / b i ≤ R := by
    have := abs_le_total (fun i => 1 / b i) i
    simp only [abs_of_pos (one_div_pos.mpr (hb _))] at this
    exact hR ▸ this
  have hR₀ : 0 ≤ R := (one_div_pos.mpr (hb ⟨0, h0⟩)).le.trans (hR' ⟨0, h0⟩)
  have hB₀ : 0 ≤ B := (hb ⟨0, h0⟩).le.trans (hB' ⟨0, h0⟩)
  rw [finsum_eq_sum_of_fintype] at hA hB hR
  refine within_seq_linear (hc n G h0) (le_comparisons_mul hQ G h0) (within_totals_assign h0 hs
    (B := W + 2 * A + 2 * A * R * B) (l := a ⟨0, h0⟩ / b ⟨0, h0⟩) (u := (W + A) * R + 1)
    (δ := 0) ?_) ?_
  · intro s' hs' ht
    have ha : s'.realArray "a" 0 = a ⟨0, h0⟩ := hs'.nodeWeights ⟨0, h0⟩
    have hb : s'.realArray "b" 0 = b ⟨0, h0⟩ := hs'.sizes ⟨0, h0⟩
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp only [RealExpr.eval, ht.edges, ht.nodes, ht.sizes, ht.inverses, ← hW, ← hA, ← hB, ← hR]
      ring
    · simp [ha, hb]
    · simp only [RealExpr.eval, Memory.real_setReal, String.reduceEq, ite_false, ht.edges,
        ht.nodes, ht.inverses, ← hW, ← hA, ← hR]
  · rintro s' ⟨hs', hl, hu, -⟩
    refine (hP n G w a b _ _ _ s' h0 hw hb (by positivity) (fun i => ?_) hs' hl hu rfl ?_).mono
      ?_ fun _ h => h
    · have h₁ := weightedDegree_le_total hw i
      rw [← hW] at h₁
      have h₂ : |a ⟨0, h0⟩ / b ⟨0, h0⟩ * b i| ≤ A * R * B := by
        rw [abs_mul, abs_of_pos (hb i), abs_div, abs_of_pos (hb ⟨0, h0⟩), div_eq_mul_one_div]
        exact mul_le_mul (mul_le_mul (hA' _) (hR' _) (one_div_pos.mpr (hb _)).le hA₀) (hB' i)
          (hb i).le (mul_nonneg hA₀ hR₀)
      linarith [(abs_le.mp h₂).1, (abs_le.mp (hA' i)).2]
    · have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
      have h := maximum_lt_totals (a := a) hw hb
      rwa [finsum_eq_sum_of_fintype fun i => |a i|, finsum_eq_sum_of_fintype fun i => 1 / b i,
        ← hW, ← hA, ← hR] at h
    · rw [mul_comm 2 C, mul_assoc C 2]
      refine Nat.mul_le_mul_left _ ?_
      have h₁ := Nat.mul_le_mul_right (M (n + 2) (2 * (n + G.edgeSet.ncard)))
        (one_le_comparisons hQ G h0)
      linarith

end Goldberg1984.Setup
