module

public import Goldberg1984.Basic.Finsum
public import Goldberg1984.Defs
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Minimum cuts

General facts on the cuts of a finite network: minimum cuts exist, they are closed under unions, so
that there is one with the largest set `S`, and they do not depend on the names of the nodes. -/

@[expose] public section

namespace Goldberg1984

namespace Network

variable {N N' : Type*} [Finite N] {𝒩 : Network N} {S S' : Set N}

open scoped Classical in
omit [Finite N] in
/-- The capacity of a cut, as a sum over all pairs of nodes. -/
theorem cutCapacity_eq_sum [Fintype N] (𝒩 : Network N) (S : Set N) :
    𝒩.cutCapacity S = ∑ p : N × N, if p.1 ∈ S ∧ p.2 ∉ S then 𝒩.capacity p.1 p.2 else 0 :=
  finsum_mem_eq_sum_ite {p : N × N | p.1 ∈ S ∧ p.2 ∉ S} _

/-- A network has a minimum capacity cut. -/
theorem exists_isMinimumCut (h : 𝒩.source ≠ 𝒩.sink) : ∃ S, 𝒩.IsMinimumCut S := by
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image {S | 𝒩.IsCut S} 𝒩.cutCapacity (Set.toFinite _)
    ⟨{𝒩.source}, rfl, fun h' => h h'.symm⟩
  exact ⟨S, hS, hmin⟩

/-- The capacity of cuts is submodular. -/
theorem cutCapacity_union_add_inter_le (h : 𝒩.IsProper) :
    𝒩.cutCapacity (S ∪ S') + 𝒩.cutCapacity (S ∩ S') ≤ 𝒩.cutCapacity S + 𝒩.cutCapacity S' := by
  classical
  have := Fintype.ofFinite N
  simp only [cutCapacity_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 := h.capacity_nonneg p.1 p.2
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.1 ∈ S' <;> by_cases h3 : p.2 ∈ S <;>
    by_cases h4 : p.2 ∈ S' <;> simp [h1, h2, h3, h4, h0]

/-- The union of two minimum cuts is a minimum cut. -/
theorem IsMinimumCut.union (h : 𝒩.IsProper) (hS : 𝒩.IsMinimumCut S) (hS' : 𝒩.IsMinimumCut S') :
    𝒩.IsMinimumCut (S ∪ S') := by
  have hU : 𝒩.IsCut (S ∪ S') := ⟨.inl hS.1.1, fun h' => h'.elim hS.1.2 hS'.1.2⟩
  have hI : 𝒩.IsCut (S ∩ S') := ⟨⟨hS.1.1, hS'.1.1⟩, fun h' => hS.1.2 h'.1⟩
  refine ⟨hU, fun S'' hS'' => ?_⟩
  have h1 := cutCapacity_union_add_inter_le (S := S) (S' := S') h
  have h2 := hS'.2 _ hI
  have h3 := hS.2 _ hS''
  linarith

/-- The set `S` of a maximal minimum cut contains that of every other one, so that "a maximal S-set"
has one meaning, for the inclusion and for the number of nodes. -/
theorem subset_of_maximal (h : 𝒩.IsProper) (hS : Maximal 𝒩.IsMinimumCut S)
    (hS' : 𝒩.IsMinimumCut S') : S' ⊆ S :=
  Set.subset_union_right.trans (hS.2 (hS.1.union h hS') Set.subset_union_left)

/-- A network has a minimum cut whose set `S` is maximal. -/
theorem exists_maximal_isMinimumCut (h : 𝒩.source ≠ 𝒩.sink) :
    ∃ S, Maximal 𝒩.IsMinimumCut S := by
  obtain ⟨S, hS⟩ := exists_isMinimumCut h
  obtain ⟨S', -, hS'⟩ := (Set.toFinite {S | 𝒩.IsMinimumCut S}).exists_le_maximal hS
  exact ⟨S', hS'⟩

/-- The network with the nodes renamed by `e`. -/
def map (e : N ≃ N') (𝒩 : Network N) : Network N' where
  source := e 𝒩.source
  sink := e 𝒩.sink
  arcs := {p | (e.symm p.1, e.symm p.2) ∈ 𝒩.arcs}
  capacity i j := 𝒩.capacity (e.symm i) (e.symm j)

omit [Finite N] in
theorem isProper_map (e : N ≃ N') : (𝒩.map e).IsProper ↔ 𝒩.IsProper := by
  constructor
  · intro h
    refine ⟨fun h' => h.source_ne_sink (congrArg e h'), fun i hi => h.loopless (e i) ?_,
      fun i j => ?_, fun i j hij => ?_⟩
    · simpa [map] using hi
    · simpa [map] using h.capacity_nonneg (e i) (e j)
    · simpa [map] using h.capacity_eq_zero (e i) (e j) (by simpa [map] using hij)
  · intro h
    exact ⟨fun h' => h.source_ne_sink (e.injective h'), fun i hi => h.loopless _ hi,
      fun i j => h.capacity_nonneg _ _, fun i j hij => h.capacity_eq_zero _ _ hij⟩

omit [Finite N] in
theorem ncard_arcs_map (e : N ≃ N') : (𝒩.map e).arcs.ncard = 𝒩.arcs.ncard :=
  Set.ncard_preimage_of_injective_subset_range (e.symm.prodCongr e.symm).injective
    ((e.symm.prodCongr e.symm).surjective.range_eq ▸ Set.subset_univ _)

omit [Finite N] in
/-- The cuts of a network with renamed nodes. -/
theorem isCut_map (e : N ≃ N') {S : Set N'} : (𝒩.map e).IsCut S ↔ 𝒩.IsCut (e ⁻¹' S) :=
  Iff.rfl

omit [Finite N] in
/-- Renaming the nodes does not change the capacities of the cuts. -/
theorem cutCapacity_map (e : N ≃ N') (S : Set N') :
    (𝒩.map e).cutCapacity S = 𝒩.cutCapacity (e ⁻¹' S) := by
  unfold cutCapacity
  rw [finsum_mem_def, finsum_mem_def, ← finsum_comp_equiv (e.prodCongr e)]
  refine finsum_congr fun p => ?_
  by_cases h : e p.1 ∈ S ∧ e p.2 ∉ S
  · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h)]
    simp [map]
  · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem (by exact h)]

omit [Finite N] in
theorem isMinimumCut_map (e : N ≃ N') {S : Set N'} :
    (𝒩.map e).IsMinimumCut S ↔ 𝒩.IsMinimumCut (e ⁻¹' S) := by
  refine and_congr (isCut_map e) ⟨fun h S' hS' => ?_, fun h S' hS' => ?_⟩
  · have := h (e.symm ⁻¹' S') (by rwa [isCut_map, e.preimage_symm_preimage])
    rwa [cutCapacity_map, cutCapacity_map, e.preimage_symm_preimage] at this
  · rw [cutCapacity_map, cutCapacity_map]
    exact h _ hS'

omit [Finite N] in
theorem maximal_isMinimumCut_map (e : N ≃ N') {S : Set N'} :
    Maximal (𝒩.map e).IsMinimumCut S ↔ Maximal 𝒩.IsMinimumCut (e ⁻¹' S) := by
  refine and_congr (isMinimumCut_map e) ⟨fun h S' hS' hle => ?_, fun h S' hS' hle => ?_⟩
  · have h1 : e.symm ⁻¹' S' ≤ S := h (by rwa [isMinimumCut_map, e.preimage_symm_preimage])
      fun x hx => hle (by simpa using hx)
    exact fun x hx => h1 (by simpa using hx)
  · have h1 : e ⁻¹' S' ≤ e ⁻¹' S := h ((isMinimumCut_map e).1 hS') fun x hx => hle hx
    exact fun x hx => by simpa using h1 (a := e.symm x) (by simpa using hx)

end Network

/-- The network of a finite graph is finite. -/
instance Node.finite {V : Type*} [Finite V] : Finite (Node V) :=
  .of_surjective (fun x : Option (Option V) => (x.elim .source fun y => y.elim .sink .vertex :
    Node V)) fun
    | .source => ⟨none, rfl⟩
    | .sink => ⟨some none, rfl⟩
    | .vertex i => ⟨some (some i), rfl⟩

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
