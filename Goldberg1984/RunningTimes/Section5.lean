module

public import Goldberg1984.External.Karzanov1974.MinimumCut
public import Goldberg1984.Programs.BinarySearch
public import Goldberg1984.Programs.Parametric
public import Goldberg1984.RunningTimes.Setup.Products
public import Goldberg1984.RunningTimes.Setup.Search
public import Goldberg1984.Section5
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The running times of Section 5

The input is a graph with weights on the edges: rational numbers, given by their numerators and
denominators, or real numbers. -/

@[expose] public section

namespace Goldberg1984

open Setup

/-- For an interval of a length `W ≤ 2 ^ l` and the precision `δ = 1 / (n (n - 1))`, there is a
number `k ≤ 4 l` with `W < 2 ^ k δ`: the number of iterations of a search. -/
theorem Setup.exists_iterations_weighted {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) {W : ℝ}
    (hW : W ≤ 2 ^ l) : ∃ k : ℕ, k ≤ 4 * l ∧ W < 2 ^ k * (1 / (n * (n - 1))) := by
  have hn' : 2 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  have hl' : Nat.card (Fin n) ≤ l := by rwa [Nat.card_fin]
  have hδ : (0 : ℝ) < 1 / (Nat.card (Fin n) * (Nat.card (Fin n) - 1)) :=
    one_div_mul_pred_pos hn'
  obtain ⟨k, V₁, h⟩ := exists_search
    (𝒩 := guessNetwork (⊥ : SimpleGraph (Fin n)) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0)
    (fun _ => by simp [guessNetwork]) hδ 0 W ∅
  have hk := sub_lt_of_search h
  rw [sub_zero, Nat.card_fin] at hk
  exact ⟨k, (weighted_iterations hW hl' hn' h).2, hk⟩

/-- The search for integer weights, started with a nonempty set `V₀` instead of the empty set, gives
a subgraph of maximum density. -/
theorem Setup.isMaximum_of_weighted_search {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {i : ℕ} {V₀ V₁ : Set V} (hn : 2 ≤ Nat.card V)
    (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hV₀ : V₀.Nonempty)
    (h : Search (guessNetwork G w (fun _ => 0) (fun _ => 1) (∑ᶠ e ∈ G.edgeSet, w e))
      (1 / (Nat.card V * (Nat.card V - 1))) i 0 (∑ᶠ e ∈ G.edgeSet, w e) V₀ V₁) :
    IsMaximum (weightedDensity w) (induced G V₁) := by
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    exact hz ▸ Nat.cast_nonneg z
  rcases (edges_nonneg hw₀).eq_or_lt with hW | hW
  · have hV : V₁ = V₀ := (h.eq_of_lt (by
      rw [← hW, sub_zero]
      exact one_div_mul_pred_pos hn)).2
    refine ⟨hV ▸ hV₀, fun H _ => ?_⟩
    have h₀ (H : G.Subgraph) : weightedDensity w H = 0 := by
      have h₁ : edgeWeight w H = 0 := le_antisymm ((edgeWeight_le_total hw₀ H).trans hW.ge)
        (finsum_nonneg fun e => finsum_nonneg fun he => hw₀ e (H.edgeSet_subset he))
      rw [weightedDensity, h₁, zero_div]
    rw [h₀, h₀]
  · rcases h.of_start ∅ with h | ⟨-, h⟩
    · exact weighted_algorithm_isMaximum hw hW h
    · exact absurd (weighted_algorithm_isMaximum hw hW h).1 Set.not_nonempty_empty

/-- The time of the binary search with Karzanov's algorithm. -/
theorem Setup.le_of_karzanov_rational {C K l n t : ℕ} (hn : 2 ≤ n) (hl : n ≤ l)
    (h : t ≤ C * (l * (K * (n + 2) ^ 3))) :
    t ≤ C * K * 8 * (l * n ^ 3) ∧ t ≤ C * K * 8 * l ^ 4 := by
  have h₁ : t ≤ C * K * 8 * (l * n ^ 3) :=
    calc t ≤ C * (l * (K * (n + 2) ^ 3)) := h
      _ ≤ C * (l * (K * (2 * n) ^ 3)) := by gcongr; omega
      _ = _ := by ring
  refine ⟨h₁, h₁.trans ?_⟩
  calc C * K * 8 * (l * n ^ 3) ≤ C * K * 8 * (l * l ^ 3) := by gcongr
    _ = _ := by ring

/-- The time of Megiddo's search with Karzanov's algorithm. -/
theorem Setup.le_of_karzanov_real {C K n t : ℕ} (hn : 1 ≤ n)
    (h : t ≤ C * (K * (n + 2) ^ 3 * (K * (n + 2) ^ 3))) : t ≤ C * (K * 27) ^ 2 * n ^ 6 :=
  calc t ≤ C * (K * (n + 2) ^ 3 * (K * (n + 2) ^ 3)) := h
    _ ≤ C * (K * (3 * n) ^ 3 * (K * (3 * n) ^ 3)) := by gcongr <;> omega
    _ = _ := by ring

/-- **Section 5** (`sec5:rational`). The algorithm for rational weights `p / q`, with a program for
the minimum cut. The input has the numerators and the denominators in the arrays `p` and `q`. The
length `l` of the input is any number that is at least `n` and at least the total length of the
numerators and the denominators in base `2`.

Departure from the paper: the arcs from the source have the capacity `W` instead of `m`, as in
`weighted_isProper`, and the search starts with `V₁ = {0}`, as in `theorem3`. -/
theorem rational_weights {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_search_from_zero hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨(edgeProduct ;; inputs scaledEdge .zero .one) ;; P, (18 * c + C) * 5, ?_⟩
  intro n G p q l hn hq hnl hl s hs hp hq'
  have h0 : 0 < n := by omega
  have : NeZero n := ⟨h0.ne'⟩
  have hn' : 2 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  have hw := scaled_weight_integer p q hq
  have hsum : ∑ _i : Fin n, (1 : ℝ) = n := by simp
  obtain ⟨k, hk, hk'⟩ := exists_iterations_weighted hn hnl (scaled_sum_le_two_pow p q hq hl)
  obtain ⟨t, r, s', hr, ht, i, hi⟩ := within_seq_linear (hc n G h0) (le_succ_mul _ _)
    (within_edgeProduct_inputs hs hp hq') fun s' hs' => hP n G _ (fun _ => 1) _ _ k s' h0
      (fun e he => by
        obtain ⟨z, hz⟩ := hw e he
        exact hz ▸ Nat.cast_nonneg z)
      (fun _ => one_pos) rfl (by rw [hsum]) (one_div_mul_pred_pos hn) hk' hs'
  refine ⟨t, r, s', hr, ht.trans ?_, ?_⟩
  · calc (18 * c + C) * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))
        ≤ (18 * c + C) * (5 * l * M (n + 2) (2 * (n + G.edgeSet.ncard))) := by
          gcongr
          omega
      _ = _ := by ring
  · have hK : (0 : ℝ) < ∏ᶠ e ∈ G.edgeSet, (q e : ℝ) := by
      rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
      exact Finset.prod_pos fun e he => by exact_mod_cast hq e (by simpa using he)
    rw [← isMaximum_weightedDensity_mul hK]
    refine isMaximum_of_weighted_search hn' hw (V₀ := {⟨0, h0⟩}) (Set.singleton_nonempty _)
      (i := i) ?_
    rw [Nat.card_fin]
    exact hi

/-- **Section 5** (`sec5:rational.karzanov`). "If we use Karzanov min-cut algorithm, the running
time is `O(l n³) ≤ O(l⁴)`." The length `l` is as in `rational_weights`. -/
theorem rational_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, -, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := rational_weights (ParametricSearch.findsMinimumCut hQ)
  refine ⟨P, C * K * 8, ?_⟩
  intro n G p q l hn hq hnl hl s hs hp hq'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G p q l hn hq hnl hl s hs hp hq'
  have ht := le_of_karzanov_rational hn hnl ht
  exact ⟨t, r, s', hr, ht.1, ht.2, h⟩

/-- **Section 5** (`sec5:real`). The algorithm for real weights, with Megiddo's technique. The
program for the minimum cut uses only additions and comparisons, and finds a maximal `S`. When it
takes `M` steps, of which `p` are comparisons, the algorithm takes `O(p M)` steps. The paper has
`O(p (p + q))` for `p` comparisons and `q` additions, and supposes that the program runs in time
`O(p + q)`. Here `M` counts every step, also those that are neither.

Departure from the paper: the arcs from the source have the capacity `W` instead of `m`, as in
`weighted_isProper`, and the first interval is finite, as in `exists_real_search`. -/
theorem real_weights {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧
          t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
            M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
              IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_real_search hQ hA
  obtain ⟨c, hc⟩ := exists_le_time (ParametricSearch.findsMinimumCut hQ)
  refine ⟨(fill "a" "n" .zero ;; fill "b" "n" .one) ;; P, 10 * c + C, ?_⟩
  intro n G w hn hw s hs hw'
  rw [weightedDensity_eq_generalDensity]
  exact within_seq_linear (hc n G hn) (le_comparisons_mul hQ G hn)
    ((within_fill_nodes hs hw' (fun _ _ _ _ => rfl)
      fun _ _ _ _ => rfl).mono (by omega) fun _ h => h)
    fun s' hs' => hP n G w _ _ s' hn hw (fun _ => one_pos) hs'

/-- **Section 5** (`sec5:real.karzanov`). "If Karzanov min-cut algorithm is used, the running time
is `O(n⁶)`." -/
theorem real_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧ t ≤ C * n ^ 6 ∧
          IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, hA, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := real_weights hQ hA
  refine ⟨P, C * (K * 27) ^ 2, ?_⟩
  intro n G w hn hw s hs hw'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G w hn hw s hs hw'
  exact ⟨t, r, s', hr, le_of_karzanov_real hn ht, h⟩

end Goldberg1984
