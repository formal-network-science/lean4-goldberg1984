module

public import Goldberg1984.Programs.Load
public import Goldberg1984.Programs.LowerBound
public import Goldberg1984.Programs.BinarySearch.Code

/-! # The program for the binary search -/

@[expose] public section

namespace Goldberg1984

namespace BinarySearch

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ}
  {B l u δ : ℝ} {V₀ : Set (Fin n)} {r : ℕ} {s s' : Memory} {L Q : Program} {M : ℕ → ℕ → ℕ}
  {C : ℕ}

/-- The registers and arrays that the search writes are not those of the problem. -/
theorem _root_.Goldberg1984.AgreeOff.holdsProblem_names (h : AgreeOff names s s')
    (hs : s.HoldsProblem G w a b B) : s'.HoldsProblem G w a b B := by
  refine h.holdsProblem hs fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [names, notMem_named]

theorem d_notMem_names : "d" ∉ names := by simp [names, notMem_named]

theorem named_subset_names : named "q." ⊆ names := fun _ hx => .inr hx

/-- The set `V₁` of the cut that the array `q.S` marks in the network with numbered nodes consists
of the marked numbers less than `n`. -/
theorem mem_innerNodes_marked (s : Memory) (i : Fin n) :
    i ∈ innerNodes (nodeEquiv n ⁻¹' (s.comap ("q." ++ ·)).marked (n + 2)) ↔
      s.natArray "q.S" i = 1 := by
  rw [innerNodes, Memory.marked, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq,
    Memory.natArray_comap]
  simp only [String.reduceAppend]
  rfl

/-- The invariant of the loop: the memory holds the problem and an interval of a length less than
`2 ^ r δ`, and a run of the algorithm from its values of `l`, `u` and `V₁` is the end of a run from
the first ones. -/
structure Invariant (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ)
    (B δ l u : ℝ) (V₀ : Set (Fin n)) (r : ℕ) (s : Memory) : Prop where
  problem : s.HoldsProblem G w a b B
  precision : s.real "d" = δ
  le_lower : l ≤ s.real "l"
  length : s.real "h" - s.real "l" < 2 ^ r * δ
  resume : ∀ i V₂, Search (guessNetwork G w a b B) δ i (s.real "l") (s.real "h") (s.marked n) V₂ →
    ∃ i', Search (guessNetwork G w a b B) δ i' l u V₀ V₂

/-- The invariant depends on the memory through the problem, the interval, the precision and the
marks. -/
theorem Invariant.congr (h : Invariant G w a b B δ l u V₀ r s) (ha : AgreeOff names s s')
    (hl : s'.real "l" = s.real "l") (hh : s'.real "h" = s.real "h")
    (hS : s'.natArray "S" = s.natArray "S") : Invariant G w a b B δ l u V₀ r s' where
  problem := ha.holdsProblem_names h.problem
  precision := (ha.real _ d_notMem_names).trans h.precision
  le_lower := hl ▸ h.le_lower
  length := by rw [hl, hh]; exact h.length
  resume := by rw [hl, hh, Memory.marked, hS]; exact h.resume

/-- The program finds a minimum cut for the guess in the middle of the interval. -/
theorem guess_within (hQ : FindsMinimumCut Q M) (hLw : L.WritesIn (named "q."))
    (hL : ∀ s : Memory, s.HoldsProblem G w a b B → Within L s C fun s' =>
      (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b B (s.real "g")))
    (h : s.HoldsProblem G w a b B)
    (hp : (guessNetwork G w a b B ((s.real "h" + s.real "l") / 2)).IsProper) :
    Within (guess L Q) s (1 + (C + M (n + 2) (2 * (n + G.edgeSet.ncard)))) fun s' =>
      AgreeOff names s s' ∧ s'.real "g" = (s.real "h" + s.real "l") / 2 ∧
        s'.real "l" = s.real "l" ∧ s'.real "h" = s.real "h" ∧ s'.natArray "S" = s.natArray "S" ∧
          (guessNetwork G w a b B ((s.real "h" + s.real "l") / 2)).IsMinimumCut
            (nodeEquiv n ⁻¹' (s'.comap ("q." ++ ·)).marked (n + 2)) := by
  have hfin := Finite.of_equiv _ (nodeEquiv n).symm
  have h1 : Within ("g" ≔ᵣ (.reg "h" +ᵣ .reg "l") /ᵣ (.one +ᵣ .one)) s 1 fun s' =>
      s' = s.setReal "g" ((s.real "h" + s.real "l") / 2) :=
    Within.of_wp (by simp [one_add_one_eq_two])
  refine h1.seq fun s₁ hs₁ _ => ?_
  have hg : s₁.real "g" = (s.real "h" + s.real "l") / 2 := by simp [hs₁]
  have ha₁ : AgreeOff names s s₁ := by
    subst hs₁
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_, fun _ _ => rfl⟩
    have : x ≠ "g" := by
      rintro rfl
      exact hx (by simp [names])
    simp [this]
  refine (hL s₁ (ha₁.holdsProblem_names h)).seq fun s₂ hs₂ hf₂ => ?_
  have ha₂ := hf₂.agreeOff hLw
  rw [hg] at hs₂
  have hp' := (Network.isProper_map (nodeEquiv n)).2 hp
  refine (hQ.withPrefix "q." hp' hs₂).mono ?_ ?_
  · rw [Network.ncard_arcs_map, ncard_arcs_guessNetwork, Nat.card_fin]
  rintro s₃ ⟨hcut, ha₃⟩
  have ha := ha₂.trans ha₃
  refine ⟨ha₁.trans (ha.mono named_subset_names), ?_, ?_, ?_, ?_,
    (Network.isMinimumCut_map (nodeEquiv n)).1 hcut⟩
  · rw [ha.real _ (notMem_named (by simp)), hg]
  · rw [ha.real _ (notMem_named (by simp))]; simp [hs₁]
  · rw [ha.real _ (notMem_named (by simp))]; simp [hs₁]
  · rw [ha.natArray _ (notMem_named (by simp))]; simp [hs₁]

/-- The body of the loop, once. -/
theorem body_within (hQ : FindsMinimumCut Q M) (hLw : L.WritesIn (named "q."))
    (hL : ∀ s : Memory, s.HoldsProblem G w a b B → Within L s C fun s' =>
      (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b B (s.real "g")))
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) (hB : 0 ≤ B)
    (hl : ∀ i, weightedDegree G w i + 2 * a i ≤ B + 2 * l * b i) (hδ : 0 < δ)
    (h : Invariant G w a b B δ l u V₀ (r + 1) s) (hlarge : δ ≤ s.real "h" - s.real "l") :
    Within (guess L Q ;; update ;; test) s
      (C + M (n + 2) (2 * (n + G.edgeSet.ncard)) + 7 * n + 10) fun s' =>
        Invariant G w a b B δ l u V₀ r s' ∧
          (s'.nat "r.c" = 1 ↔ δ ≤ s'.real "h" - s'.real "l") := by
  have hguess : l ≤ (s.real "h" + s.real "l") / 2 := by linarith [h.le_lower]
  have hp : (guessNetwork G w a b B ((s.real "h" + s.real "l") / 2)).IsProper :=
    guessNetwork_isProper hw hB fun i => (hl i).trans (by nlinarith [hb i])
  have hlen := h.length
  rw [pow_succ] at hlen
  refine ((guess_within hQ hLw hL h.problem hp).seq (T' := 7 * n + 7 + 2)
    fun s₁ ⟨ha₁, hg₁, hl₁, hh₁, hS₁, hcut⟩ _ => ?_).mono (by omega) fun _ h => h
  have hP₁ := ha₁.holdsProblem_names h.problem
  have hn₁ : s₁.nat "n" = n := hP₁.graph.nodes
  have hu := update_within s₁
  rw [hn₁] at hu
  refine hu.seq fun s₂ ⟨hempty, hne⟩ hf₂ => ?_
  have ha₂ := ha₁.trans (hf₂.agreeOff update_writesIn)
  have hd₂ : s₂.real "d" = δ := (ha₂.real _ d_notMem_names).trans h.precision
  have hI : Invariant G w a b B δ l u V₀ r s₂ := by
    by_cases hS : ∀ i < n, s₁.natArray "q.S" i ≠ 1
    · obtain ⟨hh₂, hl₂, hS₂⟩ := hempty hS
      rw [hg₁] at hh₂
      rw [hl₁] at hl₂
      rw [hS₁] at hS₂
      refine ⟨ha₂.holdsProblem_names h.problem, hd₂, hl₂ ▸ h.le_lower, ?_, fun i V₂ hrun => ?_⟩
      · rw [hh₂, hl₂]
        linarith
      · rw [hh₂, hl₂, Memory.marked, hS₂] at hrun
        refine h.resume _ _ (.lower hlarge hcut ((innerNodes_eq_empty_iff hcut.1).1 ?_) hrun)
        exact Set.eq_empty_of_forall_notMem fun i hi =>
          hS i i.2 ((mem_innerNodes_marked s₁ i).1 hi)
    · push Not at hS
      obtain ⟨hl₂, hh₂, hS₂⟩ := hne hS
      rw [hg₁] at hl₂
      rw [hh₁] at hh₂
      refine ⟨ha₂.holdsProblem_names h.problem, hd₂, hl₂ ▸ hguess, ?_, fun i V₂ hrun => ?_⟩
      · rw [hh₂, hl₂]
        linarith
      · have hm : s₂.marked n = innerNodes
            (nodeEquiv n ⁻¹' (s₁.comap ("q." ++ ·)).marked (n + 2)) := by
          ext i
          rw [mem_innerNodes_marked, Memory.marked, Set.mem_ofPred_eq, hS₂ i i.2]
        rw [hh₂, hl₂, hm] at hrun
        refine h.resume _ _ (.raise hlarge hcut (fun he => ?_) hrun)
        have h0 := (innerNodes_eq_empty_iff hcut.1).2 he
        obtain ⟨i, hi, hi'⟩ := hS
        exact Set.eq_empty_iff_forall_notMem.1 h0 ⟨i, hi⟩ ((mem_innerNodes_marked s₁ _).2 hi')
  refine (test_within s₂).frame.mono le_rfl ?_
  rintro s₃ ⟨ht, hf₃⟩
  have hl₃ : s₃.real "l" = s₂.real "l" := hf₃.real _ (by simp [test, Program.realWrites])
  have hh₃ : s₃.real "h" = s₂.real "h" := hf₃.real _ (by simp [test, Program.realWrites])
  have hS₃ : s₃.natArray "S" = s₂.natArray "S" :=
    hf₃.natArray _ (by simp [test, Program.natArrayWrites])
  exact ⟨hI.congr (hf₃.agreeOff test_writesIn) hl₃ hh₃ hS₃, by rw [ht, hd₂, hl₃, hh₃]⟩

/-- The loop halts after `r` iterations at most, with the result of a run of the algorithm. -/
theorem loop_within {P : Program} {A : ℕ}
    (hbody : ∀ r s, Invariant G w a b B δ l u V₀ (r + 1) s → δ ≤ s.real "h" - s.real "l" →
      Within P s A fun s' => Invariant G w a b B δ l u V₀ r s' ∧
        (s'.nat "r.c" = 1 ↔ δ ≤ s'.real "h" - s'.real "l"))
    (h : Invariant G w a b B δ l u V₀ r s)
    (ht : s.nat "r.c" = 1 ↔ δ ≤ s.real "h" - s.real "l") :
    Within (.loop ("r.c" =ₙ 𝟏) P) s (r * (A + 1) + 1) fun s' =>
      ∃ i, Search (guessNetwork G w a b B) δ i l u V₀ (s'.marked n) := by
  apply Within.of_wp
  refine wp_loop (fun s k => ∃ r, Invariant G w a b B δ l u V₀ r s ∧
    (s.nat "r.c" = 1 ↔ δ ≤ s.real "h" - s.real "l") ∧ r * (A + 1) + 1 ≤ k) ⟨r, h, ht, le_rfl⟩ ?_
  rintro s k ⟨r, h, ht, hk⟩
  refine ⟨by omega, fun hc => ?_, fun hc => ?_⟩
  · have hlarge := ht.1 hc
    cases r with
    | zero =>
      have := h.length
      rw [pow_zero, one_mul] at this
      exact absurd hlarge this.not_ge
    | succ r =>
      rw [Nat.succ_mul] at hk
      exact (hbody r s h hlarge).wp (by omega) fun s' k' hs' _ hk' =>
        ⟨r, hs'.1, hs'.2, by omega⟩
  · obtain ⟨i, hi⟩ := h.resume 0 _ (.stop (not_le.1 fun h => hc (ht.2 h)))
    exact ⟨i, hi⟩

end BinarySearch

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
  obtain ⟨L, C, hLw, hL⟩ := exists_load
  obtain ⟨c, hc⟩ := exists_le_time hQ
  refine ⟨BinarySearch.program L Q, (C + 18) * c + 1, fun n G w a b B l u δ k s h0 hw hb hB hl hs
    hsl hsu hsd hδ hk => ?_⟩
  have hn : s.nat "n" = n := hs.graph.nodes
  have hinit := (BinarySearch.initMarks_within s).frame
  rw [hn] at hinit
  have key : Within (BinarySearch.program L Q) s (3 * n + 3 + (2 + (k * (C * (n + G.edgeSet.ncard) +
      M (n + 2) (2 * (n + G.edgeSet.ncard)) + 7 * n + 10 + 1) + 1))) fun s' =>
        ∃ i, Search (guessNetwork G w a b B) δ i l u {⟨0, h0⟩} (s'.marked n) := by
    refine hinit.seq fun s₁ ⟨hS, hf₁⟩ _ => ?_
    have hr₁ : ∀ x, s₁.real x = s.real x := fun x => hf₁.real _
      (by simp [BinarySearch.initMarks, Program.forLt, Program.realWrites])
    have hI : BinarySearch.Invariant G w a b B δ l u {⟨0, h0⟩} k s₁ := by
      refine ⟨(hf₁.agreeOff BinarySearch.initMarks_writesIn).holdsProblem_names hs,
        (hr₁ _).trans hsd, ((hr₁ _).trans hsl).ge, ?_, fun i V₂ h => ⟨i, ?_⟩⟩
      · rwa [hr₁, hr₁, hsl, hsu]
      · have hm : s₁.marked n = {⟨0, h0⟩} := by
          ext i
          rw [Memory.marked, Set.mem_ofPred_eq, hS i i.2, Set.mem_singleton_iff, Fin.ext_iff]
        rwa [hr₁, hr₁, hsl, hsu, hm] at h
    refine (BinarySearch.test_within s₁).frame.seq fun s₂ ⟨ht, hf₂⟩ _ => ?_
    have hl₂ : s₂.real "l" = s₁.real "l" :=
      hf₂.real _ (by simp [BinarySearch.test, Program.realWrites])
    have hh₂ : s₂.real "h" = s₁.real "h" :=
      hf₂.real _ (by simp [BinarySearch.test, Program.realWrites])
    have hS₂ : s₂.natArray "S" = s₁.natArray "S" :=
      hf₂.natArray _ (by simp [BinarySearch.test, Program.natArrayWrites])
    refine BinarySearch.loop_within (fun r s h hlarge => BinarySearch.body_within hQ hLw
      (fun s hs => hL n G w a b B s h0 hs) hw hb hB hl hδ h hlarge)
      (hI.congr (hf₂.agreeOff BinarySearch.test_writesIn) hl₂ hh₂ hS₂) ?_
    rw [ht, hl₂, hh₂, hI.precision]
  refine key.mono ?_ fun _ h => h
  have hT := hc n G h0
  generalize M (n + 2) (2 * (n + G.edgeSet.ncard)) = T at hT ⊢
  have h1 : C * (n + G.edgeSet.ncard) + T + 7 * n + 10 + 1 ≤ ((C + 18) * c + 1) * T := by
    have h2 := Nat.mul_le_mul_left (C + 18) hT
    have h3 : (C + 18) * (n + G.edgeSet.ncard) =
      C * (n + G.edgeSet.ncard) + 18 * (n + G.edgeSet.ncard) := by ring
    have h4 : ((C + 18) * c + 1) * T = (C + 18) * (c * T) + T := by ring
    omega
  have h2 := Nat.mul_le_mul_left k h1
  have h3 : ((C + 18) * c + 1) * ((k + 1) * T) =
    k * (((C + 18) * c + 1) * T) + ((C + 18) * c + 1) * T := by ring
  omega

end Goldberg1984
