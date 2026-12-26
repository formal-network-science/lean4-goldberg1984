module

public import Goldberg1984.Defs

/-! # Minimum cuts

General facts on the cuts of a finite network: minimum cuts exist, they are closed under unions, so
that there is one with the largest set `S`, and they do not depend on the names of the nodes. -/

@[expose] public section

namespace Goldberg1984

namespace Network

variable {N N' : Type*} [Finite N] {𝒩 : Network N} {S S' : Set N}

/-- A network has a minimum capacity cut. -/
theorem exists_isMinimumCut (h : 𝒩.source ≠ 𝒩.sink) : ∃ S, 𝒩.IsMinimumCut S := by
  sorry

/-- The capacity of cuts is submodular. -/
theorem cutCapacity_union_add_inter_le (h : 𝒩.IsProper) :
    𝒩.cutCapacity (S ∪ S') + 𝒩.cutCapacity (S ∩ S') ≤ 𝒩.cutCapacity S + 𝒩.cutCapacity S' := by
  sorry

/-- The union of two minimum cuts is a minimum cut. -/
theorem IsMinimumCut.union (h : 𝒩.IsProper) (hS : 𝒩.IsMinimumCut S) (hS' : 𝒩.IsMinimumCut S') :
    𝒩.IsMinimumCut (S ∪ S') := by
  sorry

/-- A maximal minimum cut contains every other one. -/
theorem subset_of_maximal (h : 𝒩.IsProper) (hS : Maximal 𝒩.IsMinimumCut S)
    (hS' : 𝒩.IsMinimumCut S') : S' ⊆ S := by
  sorry

/-- A network has a minimum cut whose set `S` is maximal. -/
theorem exists_maximal_isMinimumCut (h : 𝒩.source ≠ 𝒩.sink) :
    ∃ S, Maximal 𝒩.IsMinimumCut S := by
  sorry

/-- The network with the nodes renamed by `e`. -/
def map (e : N ≃ N') (𝒩 : Network N) : Network N' where
  source := e 𝒩.source
  sink := e 𝒩.sink
  arcs := {p | (e.symm p.1, e.symm p.2) ∈ 𝒩.arcs}
  capacity i j := 𝒩.capacity (e.symm i) (e.symm j)

theorem isProper_map (e : N ≃ N') : (𝒩.map e).IsProper ↔ 𝒩.IsProper := by
  sorry

theorem ncard_arcs_map (e : N ≃ N') : (𝒩.map e).arcs.ncard = 𝒩.arcs.ncard := by
  sorry

theorem isMinimumCut_map (e : N ≃ N') {S : Set N'} :
    (𝒩.map e).IsMinimumCut S ↔ 𝒩.IsMinimumCut (e ⁻¹' S) := by
  sorry

theorem maximal_isMinimumCut_map (e : N ≃ N') {S : Set N'} :
    Maximal (𝒩.map e).IsMinimumCut S ↔ Maximal 𝒩.IsMinimumCut (e ⁻¹' S) := by
  sorry

end Network

/-- The number of a node of the network of a graph on `0, …, n - 1`: the vertices keep their
numbers, the source is `n` and the sink is `n + 1`. -/
def nodeEquiv (n : ℕ) : Node (Fin n) ≃ Fin (n + 2) where
  toFun
    | .vertex i => ⟨i, by omega⟩
    | .source => ⟨n, by omega⟩
    | .sink => ⟨n + 1, by omega⟩
  invFun k := if h : (k : ℕ) < n then .vertex ⟨k, h⟩ else if (k : ℕ) = n then .source else .sink
  left_inv x := by
    cases x with
    | vertex i => simp
    | source => simp
    | sink => simp
  right_inv k := by
    rcases lt_trichotomy (k : ℕ) n with h | h | h
    · simp [h]
    · simp [h, Fin.ext_iff]
    · have : (k : ℕ) = n + 1 := by omega
      simp [this, Fin.ext_iff]

end Goldberg1984
