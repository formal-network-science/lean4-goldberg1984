module

public import Goldberg1984.Basic.Finsum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Tactic.Ring

/-! # Sums over the edges of a subgraph

Each edge has two orientations, so that a sum over the ordered pairs of adjacent vertices is twice
the sum over the edges. -/

@[expose] public section

namespace Goldberg1984

variable {V : Type*} {G : SimpleGraph V}

/-- Twice the sum of the weights of the edges of a subgraph is the sum over the pairs of adjacent
vertices. -/
theorem two_mul_finsum_edgeSet [Finite V] (H : G.Subgraph) (w : Sym2 V → ℝ) :
    2 * ∑ᶠ e ∈ H.edgeSet, w e = ∑ᶠ p ∈ {p : V × V | H.Adj p.1 p.2}, w s(p.1, p.2) := by
  classical
  have := Fintype.ofFinite V
  rw [finsum_mem_eq_sum_ite, finsum_mem_eq_sum_ite, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ fun p : V × V => s(p.1, p.2)]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : H.Adj x y
    · have hne : (x, y) ≠ (y, x) := fun h' => h.ne (congrArg Prod.fst h')
      have hf : Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(x, y)) =
          {(x, y), (y, x)} := by
        ext p
        simp [Prod.ext_iff]
      rw [hf, Finset.sum_pair hne]
      simp [h, h.symm, Sym2.eq_swap (a := y) (b := x), two_mul]
    · rw [Finset.sum_eq_zero fun p hp => ?_]
      · simp [h]
      · have hp' : s(p.1, p.2) = s(x, y) := (Finset.mem_filter.1 hp).2
        have : ¬ H.Adj p.1 p.2 := fun h' => h (by
          rw [← SimpleGraph.Subgraph.mem_edgeSet, ← hp']
          exact h')
        simp [this]

/-- Twice the number of edges of a subgraph is the number of pairs of adjacent vertices. -/
theorem two_mul_ncard_edgeSet [Finite V] (H : G.Subgraph) :
    2 * H.edgeSet.ncard = {p : V × V | H.Adj p.1 p.2}.ncard := by
  have h := two_mul_finsum_edgeSet H fun _ => 1
  rw [finsum_mem_const, finsum_mem_const, mul_one, mul_one] at h
  exact_mod_cast h

end Goldberg1984
