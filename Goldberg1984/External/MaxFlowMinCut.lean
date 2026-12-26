module

public import Goldberg1984.Networks
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # The max-flow min-cut theorem

The theorem of Ford and Fulkerson, "Maximal flow through a network", Canad. J. Math. 8 (1956),
399-404, which has it for undirected networks. Section 1 of the paper takes it as known.

A flow has at most the capacity of any cut for its value. For the converse:

- there is a flow of maximum value, since the flows form a compact set, as in the article of 1956
  (p. 400);
- the nodes that the source reaches in the residual network of this flow form a cut, whose capacity
  is the value of the flow. This cut is that of the labelled nodes in the second article of Ford and
  Fulkerson, "A simple algorithm for finding maximal network flows and an application to the
  Hitchcock problem", Canad. J. Math. 9 (1957), 210-218, which is about directed networks with
  integral capacities.

The capacities here are real numbers, so that the labelling of 1957 need not end. That the sink is
not reached is proved instead by the flow of maximum value: otherwise a small multiple of a
direction from the source to the sink could be added to it. -/

@[expose] public section

namespace External.MaxFlowMinCut

open Goldberg1984 Relation Filter Topology

variable {N : Type*} [Fintype N]

/-- The net flow out of the node `i`. -/
noncomputable def netOut (f : N → N → ℝ) (i : N) : ℝ := ∑ j, (f i j - f j i)

/-- A flow in the network: it is at most the capacity on every arc, and it is conserved at every
node other than the source and the sink. -/
structure IsFlow (𝒩 : Network N) (f : N → N → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  le_capacity : ∀ i j, f i j ≤ 𝒩.capacity i j
  conserved : ∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → netOut f i = 0

/-- The arcs of the residual network of `f`: from `i` to `j` when more can be sent from `i` to `j`,
or when a part of the flow from `j` to `i` can be sent back. -/
def Residual (𝒩 : Network N) (f : N → N → ℝ) (i j : N) : Prop :=
  f i j < 𝒩.capacity i j ∨ 0 < f j i

/-- `f` can be changed by a small positive multiple of `d` within the capacities. -/
def IsDirection (𝒩 : Network N) (f d : N → N → ℝ) : Prop :=
  ∀ i j, (f i j = 0 → 0 ≤ d i j) ∧ (f i j = 𝒩.capacity i j → d i j ≤ 0)

variable {𝒩 : Network N} {f d : N → N → ℝ} {S : Set N}

theorem netOut_add_smul (f d : N → N → ℝ) (ε : ℝ) (i : N) :
    netOut (fun i j => f i j + ε * d i j) i = netOut f i + ε * netOut d i := by
  simp only [netOut, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Flows and cuts -/

open scoped Classical in
/-- The capacity of a cut, as a sum over the pairs of nodes. -/
theorem cutCapacity_eq_sum (𝒩 : Network N) (S : Set N) :
    𝒩.cutCapacity S = ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then 𝒩.capacity i j else 0 := by
  rw [Network.cutCapacity, finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

open scoped Classical in
/-- The net flow out of the source is the net flow through any cut. -/
theorem netOut_source_eq (hf : IsFlow 𝒩 f) (hS : 𝒩.IsCut S) :
    netOut f 𝒩.source = ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then f i j - f j i else 0 := by
  have h₁ : netOut f 𝒩.source = ∑ i, if i ∈ S then netOut f i else 0 := by
    rw [Finset.sum_eq_single 𝒩.source, ite_eq_left hS.1]
    · intro i _ hi
      split_ifs with h
      · exact hf.conserved i hi fun h' => hS.2 (h' ▸ h)
      · rfl
    · simp
  have h₂ : ∑ i, ∑ j, (if i ∈ S ∧ j ∈ S then f i j - f j i else 0) = 0 := by
    have h : ∑ i, ∑ j, (if i ∈ S ∧ j ∈ S then f i j - f j i else 0) =
        -∑ i, ∑ j, (if i ∈ S ∧ j ∈ S then f i j - f j i else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    linarith
  rw [h₁, ← add_zero (∑ i, ∑ j, if i ∈ S ∧ j ∉ S then f i j - f j i else 0)]
  refine Eq.trans ?_ (congrArg _ h₂)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, netOut]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hi, hj]
  · simp [hi]

/-- The value of a flow is at most the capacity of any cut. -/
theorem netOut_source_le (hf : IsFlow 𝒩 f) (hS : 𝒩.IsCut S) :
    netOut f 𝒩.source ≤ 𝒩.cutCapacity S := by
  classical
  rw [netOut_source_eq hf hS, cutCapacity_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · linarith [hf.le_capacity i j, hf.nonneg j i]
  · exact le_rfl

/-! ### A flow of maximum value -/

/-- There is a flow of maximum value: the flows form a compact set. -/
theorem exists_maximum_flow (h𝒩 : 𝒩.IsProper) :
    ∃ f, IsFlow 𝒩 f ∧ ∀ f', IsFlow 𝒩 f' → netOut f' 𝒩.source ≤ netOut f 𝒩.source := by
  have hcont (i : N) : Continuous fun f : N → N → ℝ => netOut f i := by
    unfold netOut
    fun_prop
  have hbox : IsCompact (Set.univ.pi fun i => Set.univ.pi fun j =>
      Set.Icc 0 (𝒩.capacity i j) : Set (N → N → ℝ)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  have hclosed : IsClosed {f : N → N → ℝ |
      ∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → netOut f i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (hcont i) continuous_const
  have hiff (f : N → N → ℝ) : f ∈ (Set.univ.pi fun i => Set.univ.pi fun j =>
      Set.Icc 0 (𝒩.capacity i j) : Set (N → N → ℝ)) ∩ {f : N → N → ℝ |
        ∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → netOut f i = 0} ↔ IsFlow 𝒩 f := by
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2, h.2⟩,
      fun h => ⟨fun i j => ⟨h.nonneg i j, h.le_capacity i j⟩, h.conserved⟩⟩
  obtain ⟨f, hf, hmax⟩ := (hbox.inter_right hclosed).exists_isMaxOn
    ⟨0, (hiff 0).2 ⟨fun _ _ => le_rfl, h𝒩.capacity_nonneg, fun _ _ _ => by simp [netOut]⟩⟩
    (hcont 𝒩.source).continuousOn
  exact ⟨f, (hiff f).1 hf, fun f' hf' => hmax ((hiff f').2 hf')⟩

/-! ### Augmenting paths -/

open scoped Classical in
/-- A path from the source to `j` in the residual network gives a direction that sends one unit more
from the source to `j`: one unit more on the arcs that the path follows, and one less on those that
it takes backwards. -/
theorem exists_direction {j : N}
    (h : ReflTransGen (Residual 𝒩 f) 𝒩.source j) :
    ∃ d, IsDirection 𝒩 f d ∧
      ∀ i, netOut d i = (if i = 𝒩.source then 1 else 0) - (if i = j then 1 else 0) := by
  induction h with
  | refl => exact ⟨0, fun _ _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun i => by simp [netOut]⟩
  | @tail j k _ hjk ih =>
    obtain ⟨d, hd, hnet⟩ := ih
    rcases hjk with hjk | hjk
    · refine ⟨fun a b => d a b + if a = j ∧ b = k then 1 else 0, fun a b => ⟨fun h => ?_,
        fun h => ?_⟩, fun i => ?_⟩
      · have := (hd a b).1 h
        beta_reduce
        split_ifs <;> linarith
      · have := (hd a b).2 h
        beta_reduce
        rw [ite_eq_right, add_zero]
        · exact this
        · rintro ⟨rfl, rfl⟩
          exact hjk.ne h
      · have : netOut (fun a b => d a b + if a = j ∧ b = k then 1 else 0) i =
            netOut d i + ((if i = j then 1 else 0) - (if i = k then 1 else 0)) := by
          simp only [netOut, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp [ite_and]
          ring
        rw [this, hnet]
        ring
    · refine ⟨fun a b => d a b - if a = k ∧ b = j then 1 else 0, fun a b => ⟨fun h => ?_,
        fun h => ?_⟩, fun i => ?_⟩
      · have := (hd a b).1 h
        beta_reduce
        rw [ite_eq_right, sub_zero]
        · exact this
        · rintro ⟨rfl, rfl⟩
          exact hjk.ne' h
      · have := (hd a b).2 h
        beta_reduce
        split_ifs <;> linarith
      · have : netOut (fun a b => d a b - if a = k ∧ b = j then 1 else 0) i =
            netOut d i + ((if i = j then 1 else 0) - (if i = k then 1 else 0)) := by
          simp only [netOut, Finset.sum_sub_distrib]
          simp [ite_and]
          ring
        rw [this, hnet]
        ring

/-- A small multiple of a direction can be added within the capacities. -/
theorem IsDirection.exists_step (hf : IsFlow 𝒩 f) (hd : IsDirection 𝒩 f d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, 0 ≤ f i j + ε * d i j ∧ f i j + ε * d i j ≤ 𝒩.capacity i j := by
  have hlim (i j : N) : Tendsto (fun ε : ℝ => f i j + ε * d i j) (𝓝[>] 0) (𝓝 (f i j)) := by
    have : Continuous fun ε : ℝ => f i j + ε * d i j := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j,
      0 ≤ f i j + ε * d i j ∧ f i j + ε * d i j ≤ 𝒩.capacity i j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => Eventually.and ?_ ?_
    · rcases (hf.nonneg i j).eq_or_lt with h | h
      · filter_upwards [hpos] with ε hε
        have := mul_nonneg hε.le ((hd i j).1 h.symm)
        linarith
      · exact ((hlim i j).eventually_const_lt h).mono fun _ => le_of_lt
    · rcases (hf.le_capacity i j).eq_or_lt with h | h
      · filter_upwards [hpos] with ε hε
        have := mul_nonpos_of_nonneg_of_nonpos hε.le ((hd i j).2 h)
        linarith
      · exact ((hlim i j).eventually_lt_const h).mono fun _ => le_of_lt
  obtain ⟨ε, hε, hε'⟩ := (hpos.and h).exists
  exact ⟨ε, hε, hε'⟩

/-- The argument of the augmenting paths: for a flow of maximum value, no path of the residual
network goes from the source to the sink. -/
theorem not_reachable_sink (h𝒩 : 𝒩.source ≠ 𝒩.sink) (hf : IsFlow 𝒩 f)
    (hmax : ∀ f', IsFlow 𝒩 f' → netOut f' 𝒩.source ≤ netOut f 𝒩.source) :
    ¬ ReflTransGen (Residual 𝒩 f) 𝒩.source 𝒩.sink := by
  intro h
  obtain ⟨d, hd, hnet⟩ := exists_direction h
  obtain ⟨ε, hε, hstep⟩ := hd.exists_step hf
  have hflow : IsFlow 𝒩 fun i j => f i j + ε * d i j := by
    refine ⟨fun i j => (hstep i j).1, fun i j => (hstep i j).2, fun i hi hi' => ?_⟩
    rw [netOut_add_smul, hnet, hf.conserved i hi hi', ite_eq_right hi, ite_eq_right hi']
    ring
  have := hmax _ hflow
  rw [netOut_add_smul, hnet, ite_eq_left rfl, ite_eq_right h𝒩] at this
  linarith

/-- The nodes that can be reached from the source in the residual network of a flow of maximum value
form a cut, and its capacity is the value of the flow. -/
theorem exists_cutCapacity_eq (h𝒩 : 𝒩.source ≠ 𝒩.sink) (hf : IsFlow 𝒩 f)
    (hmax : ∀ f', IsFlow 𝒩 f' → netOut f' 𝒩.source ≤ netOut f 𝒩.source) :
    ∃ S, 𝒩.IsCut S ∧ 𝒩.cutCapacity S = netOut f 𝒩.source := by
  classical
  have hcut : 𝒩.IsCut {i | ReflTransGen (Residual 𝒩 f) 𝒩.source i} :=
    ⟨.refl, not_reachable_sink h𝒩 hf hmax⟩
  refine ⟨_, hcut, ?_⟩
  rw [netOut_source_eq hf hcut, cutCapacity_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hij : ¬ Residual 𝒩 f i j := fun h' => h.2 (h.1.tail h')
    rw [Residual, not_or, not_lt, not_lt] at hij
    linarith [hf.le_capacity i j, hf.nonneg j i]
  · rfl

/-- **Section 1** (`cited:max-flow-min-cut`). The max-flow min-cut theorem: a cut is a minimum cut
if and only if there is a flow `f` whose value, the net flow out of the source, is the capacity of
the cut. The proof takes a flow of maximum value and the cut of the nodes that the source reaches in
its residual network. -/
theorem isMinimumCut_iff_flow {N : Type*} [Finite N] {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S : Set N}
    (hS : 𝒩.IsCut S) : 𝒩.IsMinimumCut S ↔ ∃ f : N → N → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 𝒩.capacity i j) ∧
        (∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → ∑ᶠ j, f j i = ∑ᶠ j, f i j) ∧
          ∑ᶠ j, f 𝒩.source j - ∑ᶠ j, f j 𝒩.source = 𝒩.cutCapacity S := by
  have := Fintype.ofFinite N
  have hnet (f : N → N → ℝ) (i : N) : netOut f i = ∑ᶠ j, f i j - ∑ᶠ j, f j i := by
    rw [netOut, Finset.sum_sub_distrib, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  constructor
  · intro hmin
    obtain ⟨f, hf, hmax⟩ := exists_maximum_flow h𝒩
    obtain ⟨S', hS', hval⟩ := exists_cutCapacity_eq h𝒩.source_ne_sink hf hmax
    refine ⟨f, fun i j => ⟨hf.nonneg i j, hf.le_capacity i j⟩, fun i hi hi' => ?_, ?_⟩
    · have := hf.conserved i hi hi'
      rw [hnet] at this
      linarith
    · rw [← hnet]
      exact le_antisymm (netOut_source_le hf hS) (hval ▸ hmin.2 S' hS')
  · rintro ⟨f, hbound, hcons, hval⟩
    have hf : IsFlow 𝒩 f := by
      refine ⟨fun i j => (hbound i j).1, fun i j => (hbound i j).2, fun i hi hi' => ?_⟩
      rw [hnet, hcons i hi hi', sub_self]
    refine ⟨hS, fun S' hS' => ?_⟩
    rw [← hval, ← hnet]
    exact netOut_source_le hf hS'

end External.MaxFlowMinCut
