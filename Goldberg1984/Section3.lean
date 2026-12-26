module

public import Goldberg1984.Densities
public import Goldberg1984.Section2

/-! # Section 3: the algorithm -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}

/-- **Section 3** (`sec3:values.density`). The density of a subgraph is one of the numbers `m' / n'`
with `0 ≤ m' ≤ m` and `1 ≤ n' ≤ n`. -/
theorem density_mem [Finite V] {H : G.Subgraph} (hH : H.verts.Nonempty) :
    ∃ m' n' : ℕ, m' ≤ G.edgeSet.ncard ∧ 1 ≤ n' ∧ n' ≤ Nat.card V ∧ density H = m' / n' := by
  exact ⟨H.edgeSet.ncard, H.verts.ncard,
    Set.ncard_le_ncard H.edgeSet_subset G.edgeSet.toFinite, one_le_ncard_verts hH,
    ncard_verts_le_card H, rfl⟩

/-- **Section 3** (`sec3:values`). `D ∈ {m' / n' | 0 ≤ m' ≤ m, 1 ≤ n' ≤ n}`. -/
theorem maximum_density_mem [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ m' n' : ℕ, m' ≤ G.edgeSet.ncard ∧ 1 ≤ n' ∧ n' ≤ Nat.card V ∧
      maximum (density (G := G)) = m' / n' := by
  obtain ⟨H, hH⟩ := exists_isMaximum (density (G := G))
  rw [← (isMaximum_iff_eq_maximum density hH.1).1 hH]
  exact density_mem hH.1

/-- **Section 3** (`sec3:interval`). "`D` lies between `0` and `m`." -/
theorem maximum_density_mem_Icc [Finite V] [Nonempty V] (G : SimpleGraph V) :
    maximum (density (G := G)) ∈ Set.Icc (0 : ℝ) G.edgeSet.ncard := by
  obtain ⟨m', n', hm, hn, -, h⟩ := maximum_density_mem G
  have hn' : (1 : ℝ) ≤ n' := by exact_mod_cast hn
  have hm' : (m' : ℝ) ≤ G.edgeSet.ncard := by exact_mod_cast hm
  rw [h]
  exact ⟨by positivity, (div_le_self (Nat.cast_nonneg _) hn').trans hm'⟩

/-- **Section 3** (`sec3:difference.eq`). The difference of two possible values with the same
denominator. -/
theorem difference_of_eq {n m₁ m₂ n₁ : ℕ} (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n)
    (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₁) : 1 / (n : ℝ) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₁| := by
  simpa only [Int.cast_natCast] using one_div_le_abs_div_sub_div_same (m₁ := m₁) (m₂ := m₂) h₁ h₁'
    (by simpa only [Int.cast_natCast] using hne)

/-- **Section 3** (`sec3:difference.ne`). The difference of two possible values with different
denominators. -/
theorem difference_of_ne {n m₁ m₂ n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₁' : n₁ ≤ n) (h₂ : 1 ≤ n₂)
    (h₂' : n₂ ≤ n) (hn : n₁ ≠ n₂) (hne : (m₁ : ℝ) / n₁ ≠ m₂ / n₂) :
    1 / ((n : ℝ) * (n - 1)) ≤ |(m₁ : ℝ) / n₁ - m₂ / n₂| := by
  simpa only [Int.cast_natCast] using one_div_le_abs_div_sub_div_of_ne (m₁ := m₁) (m₂ := m₂)
    h₁ h₁' h₂ h₂' hn (by simpa only [Int.cast_natCast] using hne)

/-- **Section 3** (`sec3:difference`). "The smallest distance between two different possible values
of `D` is `1 / (n (n - 1))`", for a graph with an edge. -/
theorem smallest_difference {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsLeast {x : ℝ | ∃ m₁ n₁ m₂ n₂ : ℕ, m₁ ≤ m ∧ 1 ≤ n₁ ∧ n₁ ≤ n ∧ m₂ ≤ m ∧ 1 ≤ n₂ ∧ n₂ ≤ n ∧
      (m₁ : ℝ) / n₁ ≠ m₂ / n₂ ∧ x = |(m₁ : ℝ) / n₁ - m₂ / n₂|} (1 / ((n : ℝ) * (n - 1))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) * (n - 1)) := one_div_mul_pred_pos hn
    have hdiff : ((1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / n =
        1 / ((n : ℝ) * (n - 1)) := by
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) ≠ 0 := by linarith
      rw [hcast, Nat.cast_one]
      field_simp
      ring
    refine ⟨1, n - 1, 1, n, hm, by omega, Nat.sub_le _ _, hm, by omega, le_rfl, ?_, ?_⟩
    · intro h
      rw [h, sub_self] at hdiff
      exact hpos.ne hdiff
    · rw [hdiff, abs_of_pos hpos]
  · rintro x ⟨m₁, n₁, m₂, n₂, -, h₁, h₁', -, h₂, h₂', hne, rfl⟩
    by_cases h : n₁ = n₂
    · subst h
      exact (one_div_mul_pred_le n).trans (difference_of_eq h₁ h₁' hne)
    · exact difference_of_ne h₁ h₁' h₂ h₂' h hne

/-- **Theorem 2** (`thm:2`). If `G'` is a subgraph of `G` with density `D'`, and no subgraph of `G`
has a density greater than or equal to `D' + 1 / (n (n - 1))`, then `G'` is a maximum density
subgraph. -/
theorem theorem2 [Finite V] {G' : G.Subgraph} (h : G'.verts.Nonempty)
    (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      density G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ density H) :
    IsMaximum density G' := by
  refine ⟨h, fun H hH => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  refine h' ⟨H, hH, ?_⟩
  obtain ⟨m₁, n₁, hm₁, h₁, h₁', e₁⟩ := density_mem h
  obtain ⟨m₂, n₂, hm₂, h₂, h₂', e₂⟩ := density_mem hH
  have hG : G.edgeSet.Nonempty := by
    refine (Set.ncard_pos G.edgeSet.toFinite).1 (Nat.pos_of_ne_zero fun h0 => ?_)
    have h₁0 : m₁ = 0 := by omega
    have h₂0 : m₂ = 0 := by omega
    rw [e₁, e₂, h₁0, h₂0] at hlt
    simp at hlt
  have key := (smallest_difference (two_le_card_of_edge hG)
    ((Set.ncard_pos G.edgeSet.toFinite).2 hG)).2
    ⟨m₂, n₂, m₁, n₁, hm₂, h₂, h₂', hm₁, h₁, h₁', by rw [← e₁, ← e₂]; exact hlt.ne', rfl⟩
  rw [← e₁, ← e₂, abs_of_pos (sub_pos.2 hlt)] at key
  linarith

/-- **Section 3** (`sec3:invariant`). "During the execution of the algorithm, `V₁` contains vertices
of a subgraph of `G` with density greater than or equal to `l`", as soon as it is not empty; it is
empty only while `l = 0`. And `D` stays between `l` and `u`. -/
theorem algorithm_invariant [Finite V] [Nonempty V] {l u : ℝ}
    (h : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
      (0, G.edgeSet.ncard, ∅) (l, u, V₁)) :
    ((l = 0 ∧ V₁ = ∅) ∨ (V₁.Nonempty ∧ l ≤ density (induced G V₁))) ∧
      l ≤ maximum (density (G := G)) ∧ maximum (density (G := G)) ≤ u := by
  have hD := maximum_density_mem_Icc G
  rw [density_eq_generalDensity] at hD ⊢
  have key := invariant (fun _ _ => zero_le_one) (fun _ => one_pos) hD.1 hD.2 h
  exact key

/-- **Section 2** (`sec2:guess`). "Our guess `g` will always be nonnegative": the algorithm keeps
`0 ≤ l`, its next guess `(u + l) / 2` is nonnegative, and the network of that guess has nonnegative
capacities. -/
theorem algorithm_guess_nonneg [Finite V] {l u : ℝ}
    (h : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
      (0, G.edgeSet.ncard, ∅) (l, u, V₁)) :
    0 ≤ l ∧ 0 ≤ (u + l) / 2 ∧ (network G ((u + l) / 2)).IsProper := by
  have key (x : ℝ × ℝ × Set V)
      (hx : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
        (0, G.edgeSet.ncard, ∅) x) : 0 ≤ x.1 ∧ 0 ≤ x.2.1 := by
    induction hx with
    | refl => exact ⟨le_rfl, Nat.cast_nonneg _⟩
    | tail _ hstep ih =>
      cases hstep with
      | lower _ _ _ => exact ⟨ih.1, div_nonneg (add_nonneg ih.2 ih.1) two_pos.le⟩
      | raise _ _ _ => exact ⟨div_nonneg (add_nonneg ih.2 ih.1) two_pos.le, ih.2⟩
  obtain ⟨hl, hu⟩ := key _ h
  have hg : 0 ≤ (u + l) / 2 := div_nonneg (add_nonneg hu hl) two_pos.le
  exact ⟨hl, hg, network_isProper G hg⟩

/-- **Section 3** (`sec3:end`). "When the algorithm terminates, we know that there is no subgraph
with density `l + 1 / (n (n - 1))` or greater." -/
theorem algorithm_end [Finite V] [Nonempty V] {l u : ℝ}
    (h : Relation.ReflTransGen (Step (network G) (1 / (Nat.card V * (Nat.card V - 1))))
      (0, G.edgeSet.ncard, ∅) (l, u, V₁))
    (hlu : u - l < 1 / (Nat.card V * (Nat.card V - 1))) {H : G.Subgraph}
    (hH : H.verts.Nonempty) : density H < l + 1 / (Nat.card V * (Nat.card V - 1)) := by
  have h1 := (algorithm_invariant h).2.2
  have h2 := le_maximum (density (G := G)) hH
  linarith

/-- **Section 3** (`sec3:terminates`). The algorithm terminates, whatever minimum cuts it finds. -/
theorem algorithm_terminates [Finite V] (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ∃ i V₁, Algorithm G i V₁ := by
  exact exists_search (fun _ => by simp [network, guessNetwork]) (one_div_mul_pred_pos hn) _ _ _

/-- **Section 3** (`sec3:algorithm`). "The subgraph returned is a maximum density subgraph", for a
graph with an edge.

Departure from the paper: the paper does not consider that `V₁` could still be empty at the end,
when no guess was raised. Then `l = 0`, so that every subgraph has a density less than `1 / (n (n -
1))`, but the density of `G` is `m / n`, which is at least `1 / n` because `G` has an edge. -/
theorem algorithm_isMaximum [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    IsMaximum density (induced G V₁) := by
  have hn := two_le_card_of_edge hG
  have hne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨l, u, hlu, hsteps⟩ := Search.exists_reflTransGen h
  have hend : ∀ H : G.Subgraph, H.verts.Nonempty →
      density H < l + 1 / (Nat.card V * (Nat.card V - 1)) :=
    fun H hH => algorithm_end hsteps hlu hH
  have hV₁ : V₁.Nonempty ∧ l ≤ density (induced G V₁) := by
    rcases (algorithm_invariant hsteps).1 with ⟨hl, -⟩ | hV₁
    · have h1 := hend ⊤ Set.univ_nonempty
      have h2 : 1 / (Nat.card V : ℝ) ≤ density (⊤ : G.Subgraph) := by
        rw [density, SimpleGraph.Subgraph.edgeSet_top, SimpleGraph.Subgraph.verts_top,
          Set.ncard_univ]
        have h3 : (1 : ℝ) ≤ G.edgeSet.ncard := by
          exact_mod_cast (Set.ncard_pos G.edgeSet.toFinite).2 hG
        exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)
      have h4 := one_div_mul_pred_le (Nat.card V)
      rw [hl] at h1
      linarith
    · exact hV₁
  refine theorem2 hV₁.1 ?_
  rintro ⟨H, hH, hle⟩
  have h1 := hend H hH
  linarith [hV₁.2]

/-- **Section 3** (`sec3:no-edges`). Without edges, the algorithm returns the empty set. -/
theorem algorithm_eq_empty (hG : G.edgeSet = ∅) (hn : 2 ≤ Nat.card V) (h : Algorithm G i V₁) :
    i = 0 ∧ V₁ = ∅ := by
  refine Search.eq_of_lt h ?_
  rw [hG, Set.ncard_empty, Nat.cast_zero, sub_zero]
  exact one_div_mul_pred_pos hn

/-- **Section 4** (`thm:3.iterations.exact`). The number of executions of the loop is `⌊log₂ (m n (n
- 1))⌋ + 1`. -/
theorem algorithm_iterations [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i = Nat.log 2 (G.edgeSet.ncard * (Nat.card V * (Nat.card V - 1))) + 1 := by
  have hn := two_le_card_of_edge hG
  have hδ := one_div_mul_pred_pos hn
  have hm : (1 : ℝ) ≤ G.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos G.edgeSet.toFinite).2 hG
  have hn' : (2 : ℝ) ≤ Nat.card V := by exact_mod_cast hn
  have hle : 1 / ((Nat.card V : ℝ) * (Nat.card V - 1)) ≤ G.edgeSet.ncard - 0 := by
    refine le_trans ?_ (hm.trans_eq (sub_zero _).symm)
    rw [div_le_one (by nlinarith)]
    nlinarith
  have hval : ((G.edgeSet.ncard : ℝ) - 0) / (1 / ((Nat.card V : ℝ) * (Nat.card V - 1))) =
      ((G.edgeSet.ncard * (Nat.card V * (Nat.card V - 1)) : ℕ) : ℝ) := by
    rw [sub_zero, div_div_eq_mul_div, div_one, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  have key := Search.iterations h hδ hle
  rwa [hval, Nat.floor_natCast] at key

/-- **Section 4** (`thm:3.iterations`). The number of executions of the loop is at most the printed
`⌈log₂ ((m + 1) n (n - 1))⌉`. -/
theorem algorithm_iterations_le [Finite V] (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i ≤ Nat.clog 2 ((G.edgeSet.ncard + 1) * (Nat.card V * (Nat.card V - 1))) := by
  have hn := two_le_card_of_edge hG
  rw [algorithm_iterations hG h]
  exact log_add_one_le_clog ((Set.ncard_pos G.edgeSet.toFinite).2 hG)
    (Nat.mul_pos (by omega) (by omega))

/-- **Section 4** (`thm:3.log`). The loop is executed `O(log n)` times. -/
theorem algorithm_iterations_le_log [Finite V] (hn : 2 ≤ Nat.card V) (h : Algorithm G i V₁) :
    i ≤ 8 * Nat.log 2 (Nat.card V) := by
  rcases G.edgeSet.eq_empty_or_nonempty with hG | hG
  · have hi : i = 0 := by
      refine (Search.eq_of_lt h ?_).1
      rw [hG, Set.ncard_empty, Nat.cast_zero, sub_zero]
      exact one_div_mul_pred_pos hn
    rw [hi]
    exact Nat.zero_le _
  · refine (algorithm_iterations_le hG h).trans (clog_le_eight_mul_log hn ?_)
    classical
    have := Fintype.ofFinite V
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    exact G.card_edgeFinset_le_card_choose_two

end Goldberg1984
