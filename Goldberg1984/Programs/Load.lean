module

public import Goldberg1984.General
public import Goldberg1984.Machine.Rename

/-! # The network of a guess, in the memory

A program for the general problem of `General.lean` reads the graph and the weights in the memory,
builds the network of a guess in the names with the prefix `q.`, and runs there a program for the
minimum cut. The network is numbered as `nodeEquiv` says. -/

@[expose] public section

namespace Goldberg1984

variable {n : ℕ}

/-- The memory holds the graph `G` with the weights `w` of the edges, `a` and `b` of the nodes, and
`M` for the capacities of the arcs from the source. -/
structure Memory.HoldsProblem (s : Memory) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) (M : ℝ) : Prop where
  graph : s.HoldsGraph G
  weights : s.HoldsEdgeArray G "w" w
  nodeWeights : s.HoldsNodeArray "a" a
  sizes : s.HoldsNodeArray "b" b
  capacity : s.real "M" = M

/-- The network of the guess `g` on the nodes `0, …, n + 1`. -/
noncomputable def numberedNetwork (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) (M g : ℝ) : Network (Fin (n + 2)) :=
  (guessNetwork G w a b M g).map (nodeEquiv n)

/-- A program that builds the network of the guess in the register `g`, in linear time, for any
real numbers. The tails, the heads and the order of the arcs do not depend on `g` nor on the
weights. -/
theorem exists_load : ∃ (P : Program) (C : ℕ), P.WritesIn (named "q.") ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ) (M : ℝ)
      (s : Memory), 0 < n → s.HoldsProblem G w a b M →
        Within P s (C * (n + G.edgeSet.ncard)) fun s' =>
          (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b M (s.real "g")) := by
  sorry

end Goldberg1984
