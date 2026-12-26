module

public import Goldberg1984.Programs.Load

/-! # A maximal minimum cut for one guess

The network of a guess `g` is built in the names with the prefix `q.`, and the program for the
minimum cut runs there. It marks the set `V₁` of a minimum cut `(S, T)` whose `S` is maximal. -/

@[expose] public section

namespace Goldberg1984.ParametricSearch

variable {L Q P : Program} {M p : ℕ → ℕ → ℕ} {C n T : ℕ} {G : SimpleGraph (Fin n)}
  {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {B g : ℝ} {s s' : Memory} {R : Memory → Prop}
  {U : Set String}

/-- A program that writes only names of `U` keeps the others. -/
theorem within_agreeOff (h : Within P s T R) (hP : P.WritesIn U) :
    Within P s T fun s' => R s' ∧ AgreeOff U s s' :=
  h.frame.mono le_rfl fun _ h => ⟨h.1, h.2.agreeOff hP⟩

/-- `L` builds the network of the guess in the register `g`, in the names with the prefix `q.`, in
at most `C (n + m)` steps. -/
def Loads (L : Program) (C : ℕ) : Prop := L.WritesIn (named "q.") ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ) (M : ℝ)
    (s : Memory), 0 < n → s.HoldsProblem G w a b M →
      Within L s (C * (n + G.edgeSet.ncard)) fun s' =>
        (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b M (s.real "g"))

/-- The nodes `0, …, n - 1` that the array `q.S` marks. -/
def markedVertices (s : Memory) (n : ℕ) : Set (Fin n) := {i | s.natArray "q.S" i = 1}

/-- The network is built for the guess in the register `g`, and `Q` runs on it. -/
def guess (L Q : Program) : Program := .seq L (Q.withPrefix "q.")

theorem guess_writesIn (hL : Loads L C) (Q : Program) : (guess L Q).WritesIn (named "q.") := by
  have h := hL.1
  have h' := Q.withPrefix_writesIn "q."
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (List.mem_append.1 hx).elim (h.nat x) (h'.nat x)
  · exact (List.mem_append.1 hx).elim (h.natArray x) (h'.natArray x)
  · exact (List.mem_append.1 hx).elim (h.real x) (h'.real x)
  · exact (List.mem_append.1 hx).elim (h.realArray x) (h'.realArray x)

/-- The number of arcs of the numbered network. -/
theorem ncard_arcs_numberedNetwork (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) (B g : ℝ) :
    (numberedNetwork G w a b B g).arcs.ncard = 2 * (n + G.edgeSet.ncard) := by
  have := Finite.of_equiv _ (nodeEquiv n).symm
  rw [numberedNetwork, Network.ncard_arcs_map, ncard_arcs_guessNetwork, Nat.card_fin]

/-- The vertices of a maximal minimum cut of the numbered network are those of a maximal minimum
cut of the network of the guess. -/
theorem exists_maximal {S : Set (Fin (n + 2))}
    (h : Maximal (numberedNetwork G w a b B g).IsMinimumCut S) :
    ∃ S', Maximal (guessNetwork G w a b B g).IsMinimumCut S' ∧
      innerNodes S' = {i | nodeEquiv n (.vertex i) ∈ S} := by
  have := Finite.of_equiv _ (nodeEquiv n).symm
  exact ⟨_, (Network.maximal_isMinimumCut_map (nodeEquiv n)).1 h, rfl⟩

/-- For a guess `g` whose network has nonnegative capacities, `q.S` marks the vertices of a minimum
cut `(S, T)` whose `S` is maximal. -/
theorem guess_within (hL : Loads L C) (hQ : FindsMaximalMinimumCut Q M p) (hn : 0 < n)
    (hs : s.HoldsProblem G w a b B) (hg : s.real "g" = g)
    (hp : (guessNetwork G w a b B g).IsProper) :
    Within (guess L Q) s
      (C * (n + G.edgeSet.ncard) + M (n + 2) (2 * (n + G.edgeSet.ncard))) fun s' =>
        (∃ S, Maximal (guessNetwork G w a b B g).IsMinimumCut S ∧
          innerNodes S = markedVertices s' n) ∧ AgreeOff (named "q.") s s' := by
  refine within_agreeOff ?_ (guess_writesIn hL Q)
  refine (hL.2 n G w a b B s hn hs).seq fun s₁ h₁ _ => ?_
  rw [hg] at h₁
  have := Finite.of_equiv _ (nodeEquiv n).symm
  obtain ⟨t, q, s', hr, ht, -, hS, -⟩ :=
    hQ.withPrefix "q." ((Network.isProper_map (nodeEquiv n)).2 hp) h₁
  refine ⟨t, q, s', hr, ht.trans_eq ?_, ?_⟩
  · rw [← ncard_arcs_numberedNetwork G w a b B g, numberedNetwork]
  · obtain ⟨S, hS, hi⟩ := exists_maximal hS
    refine ⟨S, hS, hi.trans ?_⟩
    ext i
    simp only [Memory.marked, Memory.natArray_comap, String.reduceAppend, Set.mem_ofPred_eq,
      markedVertices]
    rfl

end Goldberg1984.ParametricSearch
