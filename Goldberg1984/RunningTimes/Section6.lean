module

public import Goldberg1984.RunningTimes.Section5
public import Goldberg1984.RunningTimes.Setup.Scaling
public import Goldberg1984.Section6

/-! # The running times of Section 6

The input is a graph with weights on the edges and the nodes: rational numbers, given by their
numerators and denominators, or real numbers. -/

@[expose] public section

namespace Goldberg1984

open Setup

/-- The search for the first density with integer weights, started with the vertex `0` and its
weight, gives a subgraph of maximum density. -/
theorem Setup.isMaximum_of_nodeWeighted_search {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Sym2 (Fin n) → ℝ} {v : Fin n → ℝ} {M : ℝ} {i : ℕ} {V₁ : Set (Fin n)}
    (h0 : 0 < n) (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hv : ∀ i, ∃ z : ℤ, v i = z)
    (h : Search (guessNetwork G w v (fun _ => 1) M) (1 / (n * (n - 1))) i (v ⟨0, h0⟩)
      (∑ᶠ e ∈ G.edgeSet, w e + ∑ i, |v i|) {⟨0, h0⟩} V₁) :
    IsMaximum (nodeWeightedDensity w v) (induced G V₁) := by
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    exact hz ▸ Nat.cast_nonneg z
  refine nodeWeighted_algorithm_isMaximum (V₀ := {⟨0, h0⟩}) (l := v ⟨0, h0⟩)
    (u := ∑ᶠ e ∈ G.edgeSet, w e + ∑ i, |v i|) (M := M) (i := i) hw hv
    (Set.singleton_nonempty _) ?_ ?_ (by rwa [Nat.card_fin])
  · have h₁ : 0 ≤ edgeWeight w (induced G {⟨0, h0⟩}) :=
      finsum_nonneg fun e => finsum_nonneg fun he =>
        hw₀ e ((induced G {⟨0, h0⟩}).edgeSet_subset he)
    have h₂ : nodeWeight v (induced G {⟨0, h0⟩}) = v ⟨0, h0⟩ := finsum_mem_singleton
    have h₃ : (induced G {⟨0, h0⟩}).verts.ncard = 1 := Set.ncard_singleton _
    rw [nodeWeightedDensity, h₂, h₃, Nat.cast_one, div_one]
    linarith
  · rw [nodeWeightedDensity_eq_generalDensity, ← finsum_eq_sum_of_fintype]
    exact maximum_le_totals hw₀ fun _ => le_rfl

/-- The search for the second density with integer weights, started with the vertex `0`, gives a
subgraph of maximum density. -/
theorem Setup.isMaximum_of_ratio_search {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Sym2 (Fin n) → ℝ} {v : Fin n → ℝ} {M : ℝ} {i : ℕ} {V₁ : Set (Fin n)}
    (h0 : 0 < n) (hw : ∀ e ∈ G.edgeSet, ∃ z : ℕ, w e = z) (hv : ∀ i, ∃ z : ℕ, 0 < z ∧ v i = z)
    (h : Search (guessNetwork G w (fun _ => 0) v M) (1 / ((∑ i, v i) * ((∑ i, v i) - 1))) i 0
      (∑ᶠ e ∈ G.edgeSet, w e) {⟨0, h0⟩} V₁) :
    IsMaximum (ratioDensity w v) (induced G V₁) := by
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he => by
    obtain ⟨z, hz⟩ := hw e he
    exact hz ▸ Nat.cast_nonneg z
  have hv₁ (i : Fin n) : 1 ≤ v i := by
    obtain ⟨z, hz, hz'⟩ := hv i
    exact hz' ▸ Nat.one_le_cast.mpr hz
  refine ratio_algorithm_isMaximum (V₀ := {⟨0, h0⟩}) (l := 0) (u := ∑ᶠ e ∈ G.edgeSet, w e)
    (M := M) (i := i) hw hv (Set.singleton_nonempty _) ?_ ?_
    (by rwa [finsum_eq_sum_of_fintype])
  · exact div_nonneg
      (finsum_nonneg fun e => finsum_nonneg fun he =>
        hw₀ e ((induced G {⟨0, h0⟩}).edgeSet_subset he))
      (finsum_nonneg fun i => finsum_nonneg fun _ => zero_le_one.trans (hv₁ i))
  · rw [ratioDensity_eq_generalDensity]
    simpa using maximum_le_totals (a := fun _ => 0) hw₀ hv₁

/-- **Section 6** (`sec6:rational`). The first density with rational weights: `p / q` for the edges
and `p' / q'` for the nodes. The length `l` of the input is any number that is at least `n` and at
least the total length of the numerators and the denominators in base `2`.

Departure from the paper: the first interval contains `D`, which can be outside `[0, W]`, and the
search starts with `V₁ = {0}`, as in `exists_search_from_vertex`. -/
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
  obtain ⟨P, C, hP⟩ := exists_search_from_vertex hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨((edgeProduct ;; nodeProduct) ;; inputs scaledEdge scaledNode .one) ;; P,
    (24 * c + C) * 7, ?_⟩
  intro n G p q p' q' l hn hq hq' hnl hl s hs hp hq₁ hp' hq₁'
  have h0 : 0 < n := by omega
  have : NeZero n := ⟨h0.ne'⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ) := ⟨_, rfl⟩
  have hK₀ := denominators_pos hq hq' hK
  have hw := scaledEdge_integer (p := p) hq hK
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ K * (p e / q e : ℝ) := fun e _ => by positivity
  have hv := fun i => scaledNode_integer hq' hK (p' i) i
  have habs (i : Fin n) : |K * (p' i / q' i : ℝ)| = K * ((p' i).natAbs / q' i) := by
    rw [abs_mul, abs_div, abs_of_pos hK₀, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  have hsize := totals_le_two_pow (p' := fun i => (p' i).natAbs) hq hq' hK hl
  simp only [← habs] at hsize
  have hW₀ := edges_nonneg hw₀
  obtain ⟨k, hk, hk'⟩ := exists_iterations_weighted hn (hnl.trans (Nat.le_succ l))
    (W := ∑ᶠ e ∈ G.edgeSet, K * (p e / q e : ℝ) + 2 * ∑ i, |K * (p' i / q' i : ℝ)|)
    (by rw [pow_succ]; linarith)
  obtain ⟨t, r, s', hr, ht, i, hi⟩ := within_seq_linear (hc n G h0) (le_succ_mul _ _)
    (within_products_inputs hs hp hq₁ hp' hq₁' hK (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩))
    fun s' hs' => hP n G _ _ _ _ _ k s' h0 hw₀ rfl rfl rfl
      (one_div_mul_pred_pos hn) hk' hs'
  refine ⟨t, r, s', hr, ht.trans ?_, ?_⟩
  · calc (24 * c + C) * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))
        ≤ (24 * c + C) * (7 * l * M (n + 2) (2 * (n + G.edgeSet.ncard))) := by
          gcongr
          omega
      _ = _ := by ring
  · rw [← isMaximum_nodeWeightedDensity_mul hK₀]
    exact isMaximum_of_nodeWeighted_search h0 hw hv hi

/-- **Section 6** (`sec6:rational.karzanov`). The first density with rational weights, with
Karzanov's algorithm: the time is `O(l n³) ≤ O(l⁴)`, as in Section 5. -/
theorem nodeWeighted_rational_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' : Fin n → ℤ) (q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i).natAbs + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                  IsMaximum (nodeWeightedDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, -, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := nodeWeighted_rational (ParametricSearch.findsMinimumCut hQ)
  refine ⟨P, C * K * 8, ?_⟩
  intro n G p q p' q' l hn hq hq' hnl hl s hs hp hq₁ hp' hq₁'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G p q p' q' l hn hq hq' hnl hl s hs hp hq₁ hp' hq₁'
  have ht := le_of_karzanov_rational hn hnl ht
  exact ⟨t, r, s', hr, ht.1, ht.2, h⟩

/-- **Section 6** (`sec6:real`). The first density with real weights, with a program for the
minimum cut as in `real_weights`, in `O(p M)` steps.

Departure from the paper: the first interval is finite, as in `exists_real_search`. -/
theorem nodeWeighted_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_real_search hQ hA
  obtain ⟨c, hc⟩ := exists_le_time (ParametricSearch.findsMinimumCut hQ)
  refine ⟨(fill "a" "n" ("v'"⟪"i"⟫ᵣ) ;; fill "b" "n" .one) ;; P, 10 * c + C, ?_⟩
  intro n G w v hn hw s hs hw' hv'
  rw [nodeWeightedDensity_eq_generalDensity]
  refine within_seq_linear (hc n G hn) (le_comparisons_mul hQ G hn)
    ((within_fill_nodes hs hw' (fun s' h i hi => ?_)
    fun _ _ _ _ => rfl).mono (by omega) fun _ h => h)
    fun s' hs' => hP n G w v _ s' hn hw (fun _ => one_pos) hs'
  rw [← hv' i]
  simp [hi, h.realArray "v'" (by simp) (by simp) (by simp)]

/-- **Section 6** (`sec6:real.karzanov`). The first density with real weights, with Karzanov's
algorithm: the time is `O(n⁶)`, as in Section 5. -/
theorem nodeWeighted_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, hA, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := nodeWeighted_real hQ hA
  refine ⟨P, C * (K * 27) ^ 2, ?_⟩
  intro n G w v hn hw s hs hw' hv'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G w v hn hw s hs hw' hv'
  exact ⟨t, r, s', hr, le_of_karzanov_real hn ht, h⟩

/-- **Section 6** (`sec6:ratio.rational`). The second density with rational weights: `p / q` for the
edges and `p' / q'` for the nodes, with the length `l` as in `nodeWeighted_rational`. The weights of
the nodes are positive, a condition that the paper leaves out.

Departure from the paper: the search stops at the precision `1 / (B (B - 1))`, for the sum `B` of
the weights of the nodes after the multiplication by the denominators, as in `ratio_theorem2`, and
it starts with `V₁ = {0}`, as in `theorem3`. The number of guesses is `O(l)` because
`W B (B - 1) ≤ 2 ^ (3 l)`. -/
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
  obtain ⟨P, C, hP⟩ := exists_search_from_zero hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨((edgeProduct ;; nodeProduct) ;; inputs scaledEdge .zero scaledNode) ;; P,
    (24 * c + C) * 4, ?_⟩
  intro n G p q p' q' l hn hq hpq' hnl hl s hs hp hq₁ hp' hq₁'
  have h0 : 0 < n := by omega
  have : NeZero n := ⟨h0.ne'⟩
  have hq' := fun i => (hpq' i).2
  obtain ⟨K, hK⟩ : ∃ K, K = (∏ᶠ e ∈ G.edgeSet, (q e : ℝ)) * ∏ i, (q' i : ℝ) := ⟨_, rfl⟩
  have hK₀ := denominators_pos hq hq' hK
  have hw := scaledEdge_integer (p := p) hq hK
  have hw₀ : ∀ e ∈ G.edgeSet, 0 ≤ K * (p e / q e : ℝ) := fun e _ => by positivity
  have hv₀ (i : Fin n) : 0 < K * (p' i / q' i : ℝ) :=
    mul_pos hK₀ (div_pos (by exact_mod_cast (hpq' i).1) (by exact_mod_cast (hpq' i).2))
  have hv (i : Fin n) : ∃ z : ℕ, 0 < z ∧ K * (p' i / q' i : ℝ) = z := by
    obtain ⟨z, hz⟩ := scaledNode_integer hq' hK (p' i) i
    rw [Int.cast_natCast] at hz
    have hz₀ : 0 < z := by exact_mod_cast hz ▸ hv₀ i
    lift z to ℕ using hz₀.le
    exact ⟨z, by exact_mod_cast hz₀, by rw [hz, Int.cast_natCast]⟩
  have hv₁ (i : Fin n) : 1 ≤ K * (p' i / q' i : ℝ) := by
    obtain ⟨z, hz, hz'⟩ := hv i
    exact hz' ▸ Nat.one_le_cast.mpr hz
  have hsize := totals_le_two_pow hq hq' hK hl
  have hW₀ := edges_nonneg hw₀
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ᶠ e ∈ G.edgeSet, K * (p e / q e : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i, K * (p' i / q' i : ℝ) := ⟨_, rfl⟩
  have hB₂ : 2 ≤ B := by
    have h : ∑ _i : Fin n, (1 : ℝ) ≤ B := hB ▸ Finset.sum_le_sum fun i _ => hv₁ i
    have h' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at h
    linarith
  rw [← hW, ← hB] at hsize
  rw [← hW] at hW₀
  have hδ : 0 < B * (B - 1) := mul_pos (by linarith) (by linarith)
  have hk : W < 2 ^ (3 * l + 1) * (1 / (B * (B - 1))) := by
    rw [mul_one_div, lt_div_iff₀ hδ]
    have h₁ : W ≤ 2 ^ l := by linarith
    have h₂ : B ≤ 2 ^ l := by linarith
    calc W * (B * (B - 1)) ≤ 2 ^ l * (2 ^ l * 2 ^ l) := by
          refine mul_le_mul h₁ (mul_le_mul h₂ (by linarith) (by linarith) (by positivity)) hδ.le
            (by positivity)
      _ = 2 ^ (3 * l) := by ring
      _ < 2 ^ (3 * l + 1) := pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _)
  obtain ⟨t, r, s', hr, ht, i, hi⟩ := within_seq_linear (hc n G h0) (le_succ_mul _ _)
    (within_products_inputs hs hp hq₁ hp' hq₁' hK (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩))
    fun s' hs' => hP n G _ _ W _ (3 * l + 1) s' h0 hw₀ hv₀ hW rfl
      (by rw [← hB]; exact one_div_pos.mpr hδ) (by rw [← hB]; exact hk) hs'
  refine ⟨t, r, s', hr, ht.trans ?_, ?_⟩
  · calc (24 * c + C) * ((3 * l + 1 + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))
        ≤ (24 * c + C) * (4 * l * M (n + 2) (2 * (n + G.edgeSet.ncard))) := by
          gcongr
          omega
      _ = _ := by ring
  · rw [← ratioDensity_mul hK₀]
    exact isMaximum_of_ratio_search h0 hw hv (hW ▸ hi)

/-- **Section 6** (`sec6:ratio.rational.karzanov`). The second density with rational weights, with
Karzanov's algorithm: the time is `O(l n³) ≤ O(l⁴)`, as in Section 5. The weights of the nodes are
positive, a condition that the paper leaves out. -/
theorem ratio_rational_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < p' i ∧ 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i) + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                  IsMaximum (ratioDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, -, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := ratio_rational (ParametricSearch.findsMinimumCut hQ)
  refine ⟨P, C * K * 8, ?_⟩
  intro n G p q p' q' l hn hq hpq' hnl hl s hs hp hq₁ hp' hq₁'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G p q p' q' l hn hq hpq' hnl hl s hs hp hq₁ hp' hq₁'
  have ht := le_of_karzanov_rational hn hnl ht
  exact ⟨t, r, s', hr, ht.1, ht.2, h⟩

/-- **Section 6** (`sec6:ratio.real`). The second density with real weights, with a program for
the minimum cut as in `real_weights`, in `O(p M)` steps. The weights of the nodes are positive, a
condition that the paper leaves out.

Departure from the paper: the first interval is finite, as in `exists_real_search`. -/
theorem ratio_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (ratioDensity w v) (induced G (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_real_search hQ hA
  obtain ⟨c, hc⟩ := exists_le_time (ParametricSearch.findsMinimumCut hQ)
  refine ⟨(fill "a" "n" .zero ;; fill "b" "n" ("v'"⟪"i"⟫ᵣ)) ;; P, 10 * c + C, ?_⟩
  intro n G w v hn hw hv s hs hw' hv'
  rw [ratioDensity_eq_generalDensity]
  refine within_seq_linear (hc n G hn) (le_comparisons_mul hQ G hn)
    ((within_fill_nodes hs hw' (fun _ _ _ _ => rfl)
    fun s' h i hi => ?_).mono (by omega) fun _ h => h)
    fun s' hs' => hP n G w _ v s' hn hw hv hs'
  rw [← hv' i]
  simp [hi, h.realArray "v'" (by simp) (by simp) (by simp)]

/-- **Section 6** (`sec6:ratio.real.karzanov`). The second density with real weights, with
Karzanov's algorithm: the time is `O(n⁶)`, as in Section 5. The weights of the nodes are positive, a
condition that the paper leaves out. -/
theorem ratio_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (ratioDensity w v) (induced G (s'.marked n)) := by
  obtain ⟨Q, K, hA, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  obtain ⟨P, C, hP⟩ := ratio_real hQ hA
  refine ⟨P, C * (K * 27) ^ 2, ?_⟩
  intro n G w v hn hw hv s hs hw' hv'
  obtain ⟨t, r, s', hr, ht, h⟩ := hP n G w v hn hw hv s hs hw' hv'
  exact ⟨t, r, s', hr, le_of_karzanov_real hn ht, h⟩

end Goldberg1984
