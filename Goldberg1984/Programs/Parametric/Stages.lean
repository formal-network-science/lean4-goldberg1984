module

public import Goldberg1984.External.Megiddo1979.Parametric
public import Goldberg1984.Programs.Parametric.Oracle
public import Goldberg1984.Programs.Parametric.Symbolic
public import Goldberg1984.Section5

/-! # The stages of the search with a parameter

Before the simulation, the network with a symbolic guess and the first interval are put in the
memory. After it, there is only one plausible value of `g` in the interval, its lower end `x`, and a
last minimum cut for the guess `x` gives a maximum density subgraph (Section 5). -/

@[expose] public section

namespace Goldberg1984.ParametricSearch

open External.Megiddo1979

variable {L Q : Program} {M p : ℕ → ℕ → ℕ} {C n : ℕ} {G : SimpleGraph (Fin n)}
  {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {B l g : ℝ} {s s' : Memory}

/-! ### The first interval -/

/-- The density of the subgraph of one vertex. -/
theorem generalDensity_singleton (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ)
    (i : Fin n) : generalDensity w a b (induced G {i}) = a i / b i := by
  have he : (induced G {i}).edgeSet = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rintro ⟨hx, hy, hxy⟩
      exact hxy.ne ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
  have hv (v : Fin n → ℝ) : nodeWeight v (induced G {i}) = v i :=
    finsum_mem_singleton
  rw [generalDensity, hv, hv, edgeWeight, he, finsum_mem_empty, zero_add]

/-- The density of a vertex is at most `D`. -/
theorem div_le_maximum (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ)
    (i : Fin n) : a i / b i ≤ maximum (generalDensity (G := G) w a b) := by
  rw [← generalDensity_singleton G w a b i]
  exact le_maximum _ ⟨i, rfl⟩

/-- The capacities are nonnegative for every guess that is not less than the first lower end. -/
theorem isProper_of_le (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) (hB : 0 ≤ B)
    (h : ∀ i, weightedDegree G w i + 2 * a i ≤ B + 2 * l * b i) (hg : l ≤ g) :
    (guessNetwork G w a b B g).IsProper := by
  refine guessNetwork_isProper hw hB fun i => (h i).trans ?_
  have := mul_le_mul_of_nonneg_right hg (hb i).le
  linarith

/-! ### Before the simulation -/

/-- The network of the guess `0` is built, and turned into the network with a symbolic guess. The
first interval is that of the registers `l` and `h`. -/
def prepare (L : Program) : Program :=
  "g" ≔ᵣ .zero ;; L ;; symbolic ;; "z.x" ≔ᵣ "l" ;; "z.y" ≔ᵣ "h"

/-- The names that the preparation writes. -/
def prepareNames : Set String := simulationNames ∪ named "q." ∪ {"g", "r.e"}

/-- The input is apart from the names of the preparation. -/
theorem notMem_prepareNames {x : String}
    (hx : x ∈ (["n", "m", "u", "v", "w", "a", "b", "M", "l", "h"] : List String)) :
    x ∉ prepareNames := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rintro ((((h | h) | h) | h) | h)
  iterate 4
    · refine notMem_named ?_ h
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h

/-- The input is apart from the names of the preparation. -/
theorem holdsProblem_of_prepareNames (h : AgreeOff prepareNames s s')
    (hs : s.HoldsProblem G w a b B) : s'.HoldsProblem G w a b B :=
  h.holdsProblem hs fun x hx => notMem_prepareNames (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto)

/-- The memory with a symbolic guess holds the network of every guess, and the first interval. -/
theorem prepare_within (hL : Loads L C) (hn : 0 < n) (hs : s.HoldsProblem G w a b B) :
    Within (prepare L) s (C * (n + G.edgeSet.ncard) + 14 * (n + G.edgeSet.ncard) + 9) fun s' =>
      s'.HoldsProblem G w a b B ∧ s'.real "z.x" = s.real "l" ∧ s'.real "z.y" = s.real "h" ∧
        ∀ g, (lineOf s' g).HoldsNetwork (numberedNetwork G w a b B g) := by
  apply Within.of_wp
  rw [prepare, wp_seq, wp_setReal]
  refine ⟨by omega, ?_⟩
  have h₁ : AgreeOff prepareNames s (s.setReal "g" (RealExpr.zero.eval s)) :=
    agreeOff_setReal (S := prepareNames) (.inr (by simp)) _
  have hs₁ := holdsProblem_of_prepareNames h₁ hs
  rw [wp_seq]
  refine (within_agreeOff (hL.2 n G w a b B _ hn hs₁) hL.1).wp (by omega) ?_
  rintro s₂ k₂ ⟨hnet, ha₂⟩ - hk₂
  have h₂ : AgreeOff prepareNames s s₂ := h₁.trans (ha₂.mono fun x hx => .inl (.inr hx))
  have hs₂ := holdsProblem_of_prepareNames h₂ hs
  have hg : (s.setReal "g" (RealExpr.zero.eval s)).real "g" = 0 := by simp
  rw [hg] at hnet
  have hm : s₂.nat "q.m" = 2 * (n + G.edgeSet.ncard) := by
    rw [← ncard_arcs_numberedNetwork G w a b B 0]
    simpa using hnet.arcs
  have hsym := symbolic_within hs₂.sizes hnet
  rw [hm] at hsym
  rw [wp_seq]
  refine hsym.wp (by omega) ?_
  rintro s₃ k₃ ⟨hline, ha₃⟩ - hk₃
  have h₃ : AgreeOff prepareNames s s₃ := h₂.trans (ha₃.mono (by
    rintro x ((hx | hx) | hx)
    · exact .inl (.inl (.inl (.inl hx)))
    · exact .inl (.inl (.inl (.inr hx)))
    · exact .inr (.inr hx)))
  rw [wp_seq, wp_setReal, wp_setReal]
  refine ⟨by omega, by omega, ?_, ?_, ?_, fun g => ?_⟩
  · have hz (y : String) : "z." ++ y ∈ prepareNames := .inl (.inl (z_mem y))
    exact holdsProblem_of_prepareNames ((h₃.trans (agreeOff_setReal (hz "x") _)).trans
      (agreeOff_setReal (hz "y") _)) hs
  · simp [h₃.real "l" (notMem_prepareNames (by simp))]
  · simp [h₃.real "h" (notMem_prepareNames (by simp))]
  · have hx (s : Memory) (v : ℝ) : lineOf (s.setReal "z.x" v) g = lineOf s g :=
      lineOf_setReal_z (x := "x")
    have hy (s : Memory) (v : ℝ) : lineOf (s.setReal "z.y" v) g = lineOf s g :=
      lineOf_setReal_z (x := "y")
    rw [hy, hx]
    exact hline g

/-! ### After the simulation -/

/-- If the program for the minimum cut runs in the same way for every guess between `x` and `y`,
then `D = x`. -/
theorem maximum_eq_of_runs (hQ : FindsMaximalMinimumCut Q M p) (hn : 0 < n)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) {x y : ℝ}
    (hx : x ≤ maximum (generalDensity (G := G) w a b))
    (hy : maximum (generalDensity (G := G) w a b) < y)
    (hp : ∀ g, x ≤ g → (guessNetwork G w a b B g).IsProper)
    (hs : ∀ g, (lineOf s g).HoldsNetwork (numberedNetwork G w a b B g)) {t q : ℕ}
    (h : ∀ g ∈ Set.Ioo x y, Runs Q (lineOf s g) t q (lineOf s' g)) :
    maximum (generalDensity (G := G) w a b) = x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := Finite.of_equiv _ (nodeEquiv n).symm
  refine maximum_eq_of_interval (V₁ := {i : Fin n | s'.natArray "c.S" i = 1}) (M := B) hw hb hx hy
    fun g hg => ?_
  obtain ⟨t', q', s₁, hr, -, -, hS⟩ :=
    hQ _ _ ((Network.isProper_map (nodeEquiv n)).2 (hp g hg.1.le)) _ (hs g)
  obtain ⟨-, -, rfl⟩ := runs_unique hr (h g hg)
  exact exists_maximal hS

/-- The last computation: a minimum cut with a maximal `S` for the lower end of the interval. -/
def finish (L Q : Program) : Program := "g" ≔ᵣ "z.x" ;; guess L Q ;; copyMarks

/-- "The subgraph is produced even if the maximal density is equal to `x`." -/
theorem finish_within (hL : Loads L C) (hQ : FindsMaximalMinimumCut Q M p) (hn : 0 < n)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) (hs : s.HoldsProblem G w a b B)
    (hp : (guessNetwork G w a b B (s.real "z.x")).IsProper)
    (hx : maximum (generalDensity (G := G) w a b) = s.real "z.x") :
    Within (finish L Q) s
      (C * (n + G.edgeSet.ncard) + M (n + 2) (2 * (n + G.edgeSet.ncard)) + 3 * n + 3) fun s' =>
        IsMaximum (generalDensity w a b) (induced G (s'.marked n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Within.of_wp
  rw [finish, wp_seq, wp_setReal]
  refine ⟨by omega, ?_⟩
  have hs₁ : (s.setReal "g" (s.real "z.x")).HoldsProblem G w a b B :=
    holdsProblem_of_oracleNames (agreeOff_setReal (S := oracleNames) (.inr (by simp)) _) hs
  rw [wp_seq]
  refine (guess_within hL hQ hn hs₁ (by simp) hp).wp (by omega) ?_
  rintro s₂ k ⟨⟨S, hS, hi⟩, ha⟩ - hk
  have hn₂ : s₂.nat "n" = n := (ha.holdsProblem_named hs₁).graph.nodes
  refine (copyMarks_within s₂).wp (by omega) fun s' _ h _ _ => ?_
  have h' : s'.marked n = markedVertices s₂ n := by
    ext i
    simp only [Memory.marked, markedVertices, Set.mem_ofPred_eq, h i (hn₂ ▸ i.2)]
  rw [h', ← hi]
  rw [← hx] at hS
  exact isMaximum_of_maximal hw hb hS

end Goldberg1984.ParametricSearch
