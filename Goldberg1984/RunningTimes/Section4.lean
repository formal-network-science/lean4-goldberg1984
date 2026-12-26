module

public import Goldberg1984.Section3
public import Goldberg1984.Programs.BinarySearch
public import Goldberg1984.External.Karzanov1974.MinimumCut
public import Goldberg1984.External.SleatorTarjan1983.MinimumCut
public import Goldberg1984.RunningTimes.Setup.Inputs
public import Goldberg1984.RunningTimes.Setup.Search
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs

/-! # The running times of Section 4

The programs read the graph as `Memory.HoldsGraph` says, and mark the vertices of `V₁` in the array
`S`. -/

@[expose] public section

namespace Goldberg1984

/-- **Section 4** (`thm:3.vertices`). The network of Section 2 has `n + 2` vertices. -/
theorem card_node {V : Type*} [Finite V] : Nat.card (Node V) = Nat.card V + 2 := by
  let e : Node V ≃ Option (Option V) :=
    { toFun := fun
        | .source => none
        | .sink => some none
        | .vertex i => some (some i)
      invFun := fun
        | none => .source
        | some none => .sink
        | some (some i) => .vertex i
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [Nat.card_congr e, Finite.card_option, Finite.card_option]

/-- **Section 4** (`thm:3.edges`). The network of Section 2 has `2 m + 2 n` edges. -/
theorem ncard_arcs_network {V : Type*} [Finite V] (G : SimpleGraph V) (g : ℝ) :
    (network G g).arcs.ncard = 2 * G.edgeSet.ncard + 2 * Nat.card V := by
  rw [network, ncard_arcs_guessNetwork, mul_add, add_comm]

open Setup

/-- With `m` edges, the algorithm of Section 3 makes a number `k` of iterations of the order of
`log n`, and `2 ^ k` is greater than `m n (n - 1)`. -/
theorem Setup.exists_iterations {V : Type*} [Finite V] (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ∃ k : ℕ, k ≤ 8 * Nat.log 2 (Nat.card V) ∧
      (G.edgeSet.ncard : ℝ) < 2 ^ k * (1 / (Nat.card V * (Nat.card V - 1))) := by
  obtain ⟨k, V₁, h⟩ := algorithm_terminates G hn
  exact ⟨k, algorithm_iterations_le_log hn h, by simpa using sub_lt_of_search h⟩

/-- The search of the algorithm, started with a nonempty set `V₀` instead of the empty set, gives a
subgraph of maximum density. When `G` has an edge, its result is one of the algorithm. -/
theorem Setup.isMaximum_density_of_search {V : Type*} [Finite V] {G : SimpleGraph V}
    {i : ℕ} {V₀ V₁ : Set V} (hn : 2 ≤ Nat.card V) (hV₀ : V₀.Nonempty)
    (h : Search (network G) (1 / (Nat.card V * (Nat.card V - 1))) i 0 G.edgeSet.ncard V₀ V₁) :
    IsMaximum density (induced G V₁) ∧ (G.edgeSet.Nonempty → ∃ i, Algorithm G i V₁) := by
  rcases G.edgeSet.eq_empty_or_nonempty with hG | hG
  · refine ⟨?_, fun hG' => absurd hG hG'.ne_empty⟩
    have hV : V₁ = V₀ := (h.eq_of_lt (by
      rw [hG, Set.ncard_empty, Nat.cast_zero, sub_zero]
      exact one_div_mul_pred_pos hn)).2
    refine ⟨hV ▸ hV₀, fun H _ => ?_⟩
    have h₀ (H : G.Subgraph) : density H = 0 := by
      have : H.edgeSet = ∅ := Set.subset_empty_iff.mp (hG ▸ H.edgeSet_subset)
      simp [density, this]
    rw [h₀, h₀]
  · have h' : Algorithm G i V₁ := by
      rcases h.of_start ∅ with h | ⟨-, h⟩
      · exact h
      · exact absurd (algorithm_isMaximum hG h).1 Set.not_nonempty_empty
    exact ⟨algorithm_isMaximum hG h', fun _ => ⟨i, h'⟩⟩

/-- **Theorem 3** (`thm:3`). Let `M(v, e)` be the time required to find a minimum capacity cut in a
network with `v` vertices and `e` edges. Then the algorithm runs in time
`O(M(n + 2, 2 n + 2 m) log n)`, which is the bound of its proof. The program returns the result of a
run of the algorithm, and also a maximum density subgraph when `G` has no edges, where the algorithm
returns the empty graph. The graph has at least two vertices, because the precision
`1 / (n (n - 1))` has no meaning for one vertex.

Departure from the paper: the program starts with `V₁ = {0}` instead of the empty set. When `G` has
an edge, a guess is raised, and the first value of `V₁` does not matter. The paper calls the minimum
cut the dominating step without an argument: it is `exists_le_time`. -/
theorem theorem3 {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M (n + 2) (2 * (n + G.edgeSet.ncard)) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := exists_search_from_zero hQ
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨inputs .one .zero .one ;; P, (12 * c + C) * 9, ?_⟩
  intro n G hn s hs
  have h0 : 0 < n := by omega
  have : NeZero n := ⟨h0.ne'⟩
  have hn' : 2 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  obtain ⟨k, hk, hk'⟩ := exists_iterations G hn'
  have hδ := one_div_mul_pred_pos hn
  rw [Nat.card_fin] at hk hk'
  have hsum : ∑ _i : Fin n, (1 : ℝ) = n := by simp
  have hW : (G.edgeSet.ncard : ℝ) = ∑ᶠ _e ∈ G.edgeSet, 1 := by rw [finsum_mem_const, mul_one]
  obtain ⟨t, q, s', hr, ht, i, hi⟩ := within_seq_linear (hc n G h0) (le_succ_mul _ _)
    (within_inputs_unweighted hs)
    fun s' hs' => hP n G (fun _ => 1) (fun _ => 1) G.edgeSet.ncard _ k s' h0
      (fun _ _ => zero_le_one) (fun _ => one_pos) hW (by rw [hsum]) hδ hk' hs'
  refine ⟨t, q, s', hr, ht.trans ?_, ?_⟩
  · calc (12 * c + C) * ((k + 1) * M (n + 2) (2 * (n + G.edgeSet.ncard)))
        ≤ (12 * c + C) * (9 * Nat.log 2 n * M (n + 2) (2 * (n + G.edgeSet.ncard))) := by
          have := Nat.log_pos one_lt_two hn
          gcongr
          omega
      _ = _ := by ring
  · refine isMaximum_density_of_search hn' (V₀ := {⟨0, h0⟩}) (Set.singleton_nonempty _) (i := i) ?_
    rw [Nat.card_fin]
    exact hi

/-- **Theorem 3** (`thm:3.printed`). As printed: the time is `O(M(n, n + m) log n)`, when `M` grows
by a constant factor at most from `(v, e)` to `(v + 2, 2 e)`. The paper uses this condition without
stating it. -/
theorem theorem3_printed {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) {c : ℕ}
    (hM : ∀ v e, 2 ≤ v → v ≤ e → M (v + 2) (2 * e) ≤ c * M v e) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M n (n + G.edgeSet.ncard) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  obtain ⟨P, C, hP⟩ := theorem3 hQ
  refine ⟨P, C * c, fun n G hn s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, h⟩ := hP n G hn s hs
  refine ⟨t, q, s', hr, ht.trans ?_, h⟩
  calc C * (M (n + 2) (2 * (n + G.edgeSet.ncard)) * Nat.log 2 n)
      ≤ C * (c * M n (n + G.edgeSet.ncard) * Nat.log 2 n) := by
        gcongr
        exact hM n _ hn (Nat.le_add_right _ _)
    _ = _ := by ring

/-- **Section 4** (`sec4:karzanov`). With Karzanov's algorithm, "we can find a maximum density
subgraph in time `O(n³ log n)`". -/
theorem running_time_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n ^ 3 * Nat.log 2 n) ∧ IsMaximum density (induced G (s'.marked n)) := by
  obtain ⟨Q, K, -, hQ⟩ := External.Karzanov1974.exists_minimumCut_program
  have hM (v e : ℕ) (hv : 2 ≤ v) (_ : v ≤ e) : K * (v + 2) ^ 3 ≤ 8 * (K * v ^ 3) :=
    calc K * (v + 2) ^ 3 ≤ K * (2 * v) ^ 3 := by gcongr; omega
      _ = _ := by ring
  obtain ⟨P, C, hP⟩ := theorem3_printed (ParametricSearch.findsMinimumCut hQ) hM
  refine ⟨P, C * K, fun n G hn s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, h, -⟩ := hP n G hn s hs
  exact ⟨t, q, s', hr, ht.trans (le_of_eq (by ring)), h⟩

/-- **Section 4** (`sec4:sleator-tarjan`). With the algorithm of Sleator and Tarjan, the time is
`O(n (n + m) log n log (n + m))`. -/
theorem running_time_sleatorTarjan :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n * (n + G.edgeSet.ncard) * Nat.log 2 n * Nat.log 2 (n + G.edgeSet.ncard)) ∧
          IsMaximum density (induced G (s'.marked n)) := by
  obtain ⟨Q, K, -, hQ⟩ := External.SleatorTarjan1983.exists_minimumCut_program
  have hM (v e : ℕ) (hv : 2 ≤ v) (_ : v ≤ e) :
      K * ((v + 2) * (v + 2 + 2 * e) * Nat.log 2 (v + 2)) ≤
        8 * (K * (v * (v + e) * Nat.log 2 v)) := by
    have hlog : Nat.log 2 (v + 2) ≤ 2 * Nat.log 2 v :=
      calc Nat.log 2 (v + 2) ≤ Nat.log 2 (v * 2) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 v + 1 := Nat.log_mul_base one_lt_two (by omega)
        _ ≤ 2 * Nat.log 2 v := by have := Nat.log_pos one_lt_two hv; omega
    calc K * ((v + 2) * (v + 2 + 2 * e) * Nat.log 2 (v + 2))
        ≤ K * ((2 * v) * (2 * (v + e)) * (2 * Nat.log 2 v)) := by
          gcongr <;> omega
      _ = _ := by ring
  obtain ⟨P, C, hP⟩ := theorem3_printed (ParametricSearch.findsMinimumCut hQ) hM
  refine ⟨P, C * K * 2, fun n G hn s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, h, -⟩ := hP n G hn s hs
  refine ⟨t, q, s', hr, ht.trans ?_, h⟩
  have hlog : Nat.log 2 n ≤ Nat.log 2 (n + G.edgeSet.ncard) :=
    Nat.log_mono_right (Nat.le_add_right _ _)
  calc C * (K * (n * (n + (n + G.edgeSet.ncard)) * Nat.log 2 n) * Nat.log 2 n)
      ≤ C * (K * (n * (2 * (n + G.edgeSet.ncard)) * Nat.log 2 n) *
          Nat.log 2 (n + G.edgeSet.ncard)) := by
        gcongr
        omega
    _ = _ := by ring

/-- **Section 4** (`sec4:sparse`). The second bound is "a better bound for sparse graphs": it is of
a smaller order than `n³ log n` when `(n + m) log (n + m)` is of a smaller order than `n²`. -/
theorem sleatorTarjan_isLittleO {m : ℕ → ℕ}
    (hm : (fun n : ℕ => ((n + m n : ℕ) : ℝ) * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 2) :
    (fun n : ℕ => (n : ℝ) * (n + m n) * Real.logb 2 n * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 3 * Real.logb 2 n := by
  have h := (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ) * Real.logb 2 n)
    Filter.atTop).mul_isLittleO hm
  refine h.congr (fun n => ?_) fun n => ?_
  · push_cast
    ring
  · ring

/-- **Section 4** (`sec4:sparse.linear`). In particular the second bound is better when the number
of edges is at most in proportion to that of the vertices. -/
theorem sleatorTarjan_isLittleO_of_linear {m : ℕ → ℕ} {c : ℕ} (hm : ∀ n, m n ≤ c * n) :
    (fun n : ℕ => (n : ℝ) * (n + m n) * Real.logb 2 n * Real.logb 2 (n + m n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ 3 * Real.logb 2 n := by
  refine sleatorTarjan_isLittleO ?_
  have hc : (0 : ℝ) < c + 1 := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => ((c : ℝ) + 1) * n) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlog : (fun n : ℕ => Real.log (((c : ℝ) + 1) * n)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlim).trans_isBigO
      (Asymptotics.isBigO_const_mul_self _ _ _)
  have h₁ : (fun n : ℕ => ((n + m n : ℕ) : ℝ)) =O[Filter.atTop] fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (c + 1) (Filter.Eventually.of_forall fun n => ?_)
    have : (m n : ℝ) ≤ c * n := by exact_mod_cast hm n
    rw [Real.norm_natCast, Real.norm_natCast]
    push_cast
    linarith
  have h₂ : (fun n : ℕ => Real.logb 2 (n + m n)) =O[Filter.atTop]
      fun n : ℕ => Real.log (((c : ℝ) + 1) * n) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 2)⁻¹
      ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
    have : (m n : ℝ) ≤ c * n := by exact_mod_cast hm n
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle : Real.log (n + m n) ≤ Real.log (((c : ℝ) + 1) * n) :=
      Real.log_le_log (by positivity) (by linarith)
    have h0 : 0 ≤ Real.log ((n : ℝ) + m n) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ m n := by positivity
                          linarith)
    rw [Real.logb, Real.norm_of_nonneg (div_nonneg h0 h2.le), Real.norm_of_nonneg (h0.trans hle),
      div_eq_inv_mul]
    gcongr
  exact (h₁.mul_isLittleO (h₂.trans_isLittleO hlog)).congr (fun _ => rfl) fun n => by ring

end Goldberg1984
