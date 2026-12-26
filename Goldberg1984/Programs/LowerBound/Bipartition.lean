module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-! # A partition with half of the edges across

The vertices of a finite graph have a partition into two sets such that at least half of the edges
go from one to the other: this is so on average over all partitions. -/

@[expose] public section

namespace Goldberg1984.LowerBound

open Finset

variable {V : Type*}

/-- The sets of vertices that contain `i` but not `j` are a quarter of all sets of vertices. -/
theorem four_mul_card_separating [Fintype V] [DecidableEq V] {i j : V} (h : i ≠ j) :
    4 * #{A : Finset V | i ∈ A ∧ j ∉ A} = 2 ^ Fintype.card V := by
  have hsets : ({A : Finset V | i ∈ A ∧ j ∉ A} : Finset (Finset V)) =
      Finset.Icc {i} (univ.erase j) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_Icc, singleton_subset_iff, subset_erase,
      subset_univ]
  have hsub : ({i} : Finset V) ⊆ univ.erase j := by
    rw [singleton_subset_iff]
    exact mem_erase.2 ⟨h, mem_univ i⟩
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨i, j, h⟩
  rw [hsets, card_Icc_finset hsub, card_erase_of_mem (mem_univ j), card_singleton, card_univ]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcard
  rw [hk, pow_add, mul_comm]
  rfl

/-- There is a partition of the vertices into `A` and its complement with at least half of the edges
across. -/
theorem exists_bipartition [Finite V] (G : SimpleGraph V) :
    ∃ A : Set V, G.edgeSet.ncard ≤ 2 * {p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}.ncard := by
  classical
  have := Fintype.ofFinite V
  have hpairs : 2 * #G.edgeFinset = #{p : V × V | G.Adj p.1 p.2} := G.two_mul_card_edgeFinset
  have hsum : ∑ A : Finset V, #{p ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)) | p.1 ∈ A ∧ p.2 ∉ A} =
      ∑ p ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)), #{A : Finset V | p.1 ∈ A ∧ p.2 ∉ A} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (A : Finset V) (p : V × V) => p.1 ∈ A ∧ p.2 ∉ A)
  have hfour : 4 * ∑ p ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)),
      #{A : Finset V | p.1 ∈ A ∧ p.2 ∉ A} = 2 * #G.edgeFinset * 2 ^ Fintype.card V := by
    rw [hpairs, mul_sum]
    exact sum_const_nat fun p hp => four_mul_card_separating (mem_filter.1 hp).2.ne
  obtain ⟨A, -, hA⟩ := exists_le_of_sum_le (s := (univ : Finset (Finset V)))
    (f := fun _ => #G.edgeFinset)
    (g := fun A => 2 * #{p ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)) | p.1 ∈ A ∧ p.2 ∉ A})
    univ_nonempty (by
      rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_finset, smul_eq_mul]
      linarith)
  refine ⟨A, ?_⟩
  have hset : {p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ (A : Set V) ∧ p.2 ∉ (A : Set V)} =
      ({p ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)) | p.1 ∈ A ∧ p.2 ∉ A} : Finset (V × V)) := by
    ext p
    simp
  rw [hset, Set.ncard_coe_finset, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hA

end Goldberg1984.LowerBound
