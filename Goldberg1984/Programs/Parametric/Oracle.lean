module

public import Goldberg1984.External.Megiddo1979.Comparison
public import Goldberg1984.Programs.Marks
public import Goldberg1984.Programs.Parametric.Guess

/-! # The decision on a guess

"We determine if the guess `g'` is too big or too small in the same way as in the original
algorithm" (Section 5): a minimum cut `(S, T)` with a maximal `S` for the guess `g'` has a vertex of
the graph in `S` if and only if `g' ≤ D`. -/

@[expose] public section

namespace Goldberg1984.ParametricSearch

open External.Megiddo1979

variable {L Q : Program} {M p : ℕ → ℕ → ℕ} {C n : ℕ} {G : SimpleGraph (Fin n)}
  {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {B : ℝ} {s : Memory}

/-- The program that decides whether the number in the register `z.g` is at most `D`: it leaves the
answer in the register `o`. -/
def oracle (L Q : Program) : Program := "g" ≔ᵣ "z.g" ;; guess L Q ;; findMark "o"

/-- The names that the decision writes. -/
def oracleNames : Set String := named "q." ∪ {"g", "o", "r.i"}

theorem oracle_writesIn (hL : Loads L C) (Q : Program) : (oracle L Q).WritesIn oracleNames := by
  have h := guess_writesIn hL Q
  constructor <;> intro x hx <;>
    simp only [oracle, findMark, Program.forLt, Program.natWrites, Program.natArrayWrites,
      Program.realWrites, Program.realArrayWrites, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or] at hx
  · rcases hx with hx | rfl | rfl | rfl | rfl
    exacts [.inl (h.nat x hx), .inr (by simp), .inr (by simp), .inr (by simp), .inr (by simp)]
  · exact .inl (h.natArray x hx)
  · rcases hx with rfl | hx
    exacts [.inr (by simp), .inl (h.real x hx)]
  · exact .inl (h.realArray x hx)

/-- The names of the decision are not names of the simulation. -/
theorem simulationNames_disjoint_oracleNames {x : String} (h : x ∈ simulationNames) :
    x ∉ oracleNames := by
  have key {q : String} (hq : q.toList.length = 2) (hne : q ≠ "q.") (h₁ : ¬ q.toList <+: "g".toList)
      (h₂ : ¬ q.toList <+: "o".toList) (h₃ : ¬ q.toList <+: "r.i".toList) (hx : x ∈ named q) :
      x ∉ oracleNames := by
    rintro (⟨y, hy⟩ | rfl | rfl | rfl)
    · obtain ⟨z, rfl⟩ := hx
      exact append_ne_append (by simpa using hq) hne z y hy
    · exact notMem_named h₁ hx
    · exact notMem_named h₂ hx
    · exact notMem_named h₃ hx
  rcases h with (h | h) | h
  · exact key (by simp) (by simp) (by simp) (by simp) (by simp) h
  · exact key (by simp) (by simp) (by simp) (by simp) (by simp) h
  · exact key (by simp) (by simp) (by simp) (by simp) (by simp) h

/-- The input is apart from the names of the decision. -/
theorem holdsProblem_of_oracleNames {s' : Memory} (h : AgreeOff oracleNames s s')
    (hs : s.HoldsProblem G w a b B) : s'.HoldsProblem G w a b B := by
  refine h.holdsProblem hs fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rintro (hq | hq)
  · refine notMem_named ?_ hq
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hq

/-- The decision, for a number `g'` in the register `z.g` whose network has nonnegative
capacities. -/
theorem oracle_within (hL : Loads L C) (hQ : FindsMaximalMinimumCut Q M p) (hn : 0 < n)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hb : ∀ i, 0 < b i) (hs : s.HoldsProblem G w a b B)
    (hp : (guessNetwork G w a b B (s.real "z.g")).IsProper) :
    Within (oracle L Q) s
      (C * (n + G.edgeSet.ncard) + M (n + 2) (2 * (n + G.edgeSet.ncard)) + 4 * n + 4) fun s' =>
        s'.HoldsProblem G w a b B ∧ AgreeOff simulationNamesᶜ s s' ∧
          (s'.nat "o" = 1 ↔ s.real "z.g" ≤ maximum (generalDensity (G := G) w a b)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : Within (oracle L Q) s
      (C * (n + G.edgeSet.ncard) + M (n + 2) (2 * (n + G.edgeSet.ncard)) + 4 * n + 4) fun s' =>
        s'.nat "o" = 1 ↔ s.real "z.g" ≤ maximum (generalDensity (G := G) w a b) := by
    apply Within.of_wp
    rw [oracle, wp_seq, wp_setReal]
    refine ⟨by omega, ?_⟩
    have hs₁ : (s.setReal "g" (s.real "z.g")).HoldsProblem G w a b B :=
      holdsProblem_of_oracleNames (agreeOff_setReal (S := oracleNames) (.inr (by simp)) _) hs
    rw [wp_seq]
    refine (guess_within hL hQ hn hs₁ (by simp) hp).wp (by omega) ?_
    rintro s₂ k ⟨⟨S, hS, hi⟩, ha⟩ - hk
    have hs₂ := ha.holdsProblem_named hs₁
    have hn₂ : s₂.nat "n" = n := hs₂.graph.nodes
    refine (findMark_within (f := "o") (by simp) (by simp) s₂).wp (by omega) fun s' _ ho _ _ => ?_
    rw [← innerNodes_nonempty_iff_of_maximal hw hb hS, hi]
    rw [hn₂] at ho
    rcases ho with ⟨h0, h⟩ | ⟨h1, i, hi, h⟩
    · exact iff_of_false (by omega) fun ⟨i, hi⟩ => h i i.2 hi
    · exact iff_of_true h1 ⟨⟨i, hi⟩, h⟩
  refine (within_agreeOff key (oracle_writesIn hL Q)).mono le_rfl fun s' h => ⟨?_, ?_, h.1⟩
  · exact holdsProblem_of_oracleNames h.2 hs
  · exact h.2.mono fun x hx hx' => simulationNames_disjoint_oracleNames hx' hx

end Goldberg1984.ParametricSearch
