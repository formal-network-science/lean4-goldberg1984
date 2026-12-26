module

public import Goldberg1984.General
public import Goldberg1984.Programs.LowerBound.Adversary
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A network with one minimum cut

For a set `A` of vertices of a graph, the network `sideNetwork G A` has the arcs of the network of
Section 2, with the capacity `2` on the arcs from the source to `A` and from the other vertices to
the sink, and `0` on the others. Its only minimum cut has `S = {s} ∪ A` and the capacity `0`. When
an arc from `S` to its complement has the capacity `3` instead of `0`, there is a cut of the
capacity `2`, on the other side of an end of the arc, so that `S` gives no minimum cut. -/

@[expose] public section

namespace Goldberg1984

/-! ### Cuts with at most one arc that counts -/

namespace Network

variable {N : Type*} {𝒩 : Network N} {S : Set N}

/-- The capacity of a cut is at least that of any arc across. -/
theorem capacity_le_cutCapacity [Finite N] (h : 𝒩.IsProper) {i j : N} (hi : i ∈ S) (hj : j ∉ S) :
    𝒩.capacity i j ≤ 𝒩.cutCapacity S := by
  classical
  have := Fintype.ofFinite N
  have hmem : ((i, j) : N × N) ∈ (Finset.univ.filter fun p : N × N => p.1 ∈ S ∧ p.2 ∉ S) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hj⟩
  have hsum : 𝒩.cutCapacity S =
      ∑ p ∈ Finset.univ.filter fun p : N × N => p.1 ∈ S ∧ p.2 ∉ S, 𝒩.capacity p.1 p.2 := by
    rw [cutCapacity, ← finsum_mem_finset_eq_sum]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hsum]
  exact Finset.single_le_sum (f := fun p : N × N => 𝒩.capacity p.1 p.2)
    (fun p _ => h.capacity_nonneg p.1 p.2) hmem

/-- The capacity of a cut is that of one arc when the others across have the capacity `0`. -/
theorem cutCapacity_eq_capacity {i j : N} (hi : i ∈ S) (hj : j ∉ S)
    (h : ∀ a ∈ S, ∀ b ∉ S, (a, b) ≠ (i, j) → 𝒩.capacity a b = 0) :
    𝒩.cutCapacity S = 𝒩.capacity i j := by
  rw [cutCapacity, finsum_mem_def, finsum_eq_single _ (i, j) fun p hp => ?_]
  · exact Set.indicator_of_mem (s := {p : N × N | p.1 ∈ S ∧ p.2 ∉ S}) ⟨hi, hj⟩ _
  · by_cases hpS : p ∈ {p : N × N | p.1 ∈ S ∧ p.2 ∉ S}
    · rw [Set.indicator_of_mem hpS, h p.1 hpS.1 p.2 hpS.2 hp]
    · exact Set.indicator_of_notMem hpS _

end Network

/-! ### The network of a set of vertices -/

namespace LowerBound

variable {V : Type*} {G : SimpleGraph V} {A : Set V}

open scoped Classical in
/-- The arcs of the network of Section 2, with the capacity `2` from the source to the vertices of
`A` and from the other vertices to the sink, and the capacity `0` on the other arcs. -/
noncomputable def sideNetwork (G : SimpleGraph V) (A : Set V) : Network (Node V) where
  source := .source
  sink := .sink
  arcs := (network G 0).arcs
  capacity
    | .source, .vertex i => if i ∈ A then 2 else 0
    | .vertex i, .sink => if i ∈ A then 0 else 2
    | _, _ => 0

/-- The set `{s} ∪ A`. -/
def side (A : Set V) : Set (Node V) := insert .source (Node.vertex '' A)

@[simp] theorem source_mem_side : (.source : Node V) ∈ side A := Or.inl rfl

@[simp] theorem sink_notMem_side : (.sink : Node V) ∉ side A := by simp [side]

@[simp] theorem vertex_mem_side {i : V} : .vertex i ∈ side A ↔ i ∈ A := by simp [side]

theorem adj_mem_arcs {i j : V} (h : G.Adj i j) :
    ((.vertex i, .vertex j) : Node V × Node V) ∈ (sideNetwork G A).arcs := Or.inl ⟨i, j, h, rfl⟩

theorem source_mem_arcs (i : V) :
    ((.source, .vertex i) : Node V × Node V) ∈ (sideNetwork G A).arcs := Or.inr (Or.inl ⟨i, rfl⟩)

theorem sink_mem_arcs (i : V) :
    ((.vertex i, .sink) : Node V × Node V) ∈ (sideNetwork G A).arcs := Or.inr (Or.inr ⟨i, rfl⟩)

theorem ncard_arcs_sideNetwork [Finite V] (G : SimpleGraph V) (A : Set V) :
    (sideNetwork G A).arcs.ncard = 2 * (Nat.card V + G.edgeSet.ncard) :=
  ncard_arcs_guessNetwork G (fun _ => 1) (fun _ => 0) (fun _ => 1) G.edgeSet.ncard 0

theorem sideNetwork_isProper (G : SimpleGraph V) (A : Set V) : (sideNetwork G A).IsProper where
  source_ne_sink := by simp [sideNetwork]
  loopless i := by
    rintro (⟨a, b, hab, h⟩ | ⟨a, h⟩ | ⟨a, h⟩)
    · have h' : Node.vertex a = Node.vertex b :=
        (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
      exact hab.ne (Node.vertex.inj h')
    · have h' : Node.source = Node.vertex a :=
        (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
      simp at h'
    · have h' : Node.vertex a = Node.sink :=
        (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
      simp at h'
  capacity_nonneg i j := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [sideNetwork] <;>
      first | exact le_rfl | (split_ifs <;> norm_num)
  capacity_eq_zero i j h := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [sideNetwork]
    · exact absurd (source_mem_arcs j) h
    · exact absurd (sink_mem_arcs i) h

/-- An arc from `{s} ∪ A` to its complement has the capacity `0`. -/
theorem capacity_sideNetwork_eq_zero {i j : Node V} (hi : i ∈ side A) (hj : j ∉ side A) :
    (sideNetwork G A).capacity i j = 0 := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [sideNetwork]

/-- The capacity of the cut of `{s} ∪ A` is `0`. -/
theorem cutCapacity_side (G : SimpleGraph V) (A : Set V) :
    (sideNetwork G A).cutCapacity (side A) = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ hp => capacity_sideNetwork_eq_zero hp.1 hp.2

theorem isCut_side (G : SimpleGraph V) (A B : Set V) : (sideNetwork G A).IsCut (side B) :=
  ⟨source_mem_side, sink_notMem_side⟩

/-- `{s} ∪ A` is the only minimum cut of the network: a vertex on the wrong side has an arc of
capacity `2` across. -/
theorem eq_side_of_isMinimumCut [Finite (Node V)] {S : Set (Node V)}
    (hS : (sideNetwork G A).IsMinimumCut S) : S = side A := by
  have hzero : (sideNetwork G A).cutCapacity S ≤ 0 :=
    (hS.2 _ (isCut_side G A A)).trans_eq (cutCapacity_side G A)
  have hle {i j : Node V} (hi : i ∈ S) (hj : j ∉ S) : (sideNetwork G A).capacity i j ≤ 0 :=
    (Network.capacity_le_cutCapacity (sideNetwork_isProper G A) hi hj).trans hzero
  ext x
  rcases x with _ | _ | i
  · exact iff_of_true hS.1.1 source_mem_side
  · exact iff_of_false hS.1.2 sink_notMem_side
  · rw [vertex_mem_side]
    by_cases hi : i ∈ A
    · refine iff_of_true (by_contra fun h => ?_) hi
      have := hle hS.1.1 h
      simp only [sideNetwork, hi, ite_true] at this
      norm_num at this
    · refine iff_of_false (fun h => ?_) hi
      have := hle h hS.1.2
      simp only [sideNetwork, hi, ite_false] at this
      norm_num at this

/-- When an arc `p` from `{s} ∪ A` to its complement has the capacity `3`, the cut of `{s} ∪ A` is
no minimum cut if there is a cut that `p` does not cross and where only the arc `q`, of capacity
`2`, counts. -/
theorem not_isMinimumCut_of_side [Finite (Node V)] {p q : Node V × Node V} {B : Set V}
    (hp : p ∈ (sideNetwork G A).arcs) (hp₁ : p.1 ∈ side A) (hp₂ : p.2 ∉ side A)
    (hpB : ¬ (p.1 ∈ side B ∧ p.2 ∉ side B)) (hq₁ : q.1 ∈ side B) (hq₂ : q.2 ∉ side B)
    (hq : (sideNetwork G A).capacity q.1 q.2 = 2)
    (h : ∀ a ∈ side B, ∀ b ∉ side B, (a, b) ≠ q → (sideNetwork G A).capacity a b = 0) :
    ¬ ((sideNetwork G A).setCapacity p 3).IsMinimumCut (side A) := by
  intro hmin
  have hset {a b : Node V} (ha : a ∈ side B) (hb : b ∉ side B) :
      ((sideNetwork G A).setCapacity p 3).capacity a b = (sideNetwork G A).capacity a b := by
    have : (a, b) ≠ p := fun h' => hpB (by rw [← h']; exact ⟨ha, hb⟩)
    simp only [Network.setCapacity]
    rw [ite_eq_right this]
  have hthree : ((sideNetwork G A).setCapacity p 3).capacity p.1 p.2 = 3 := by
    simp only [Network.setCapacity, ite_true]
  have hA := Network.capacity_le_cutCapacity
    ((sideNetwork_isProper G A).setCapacity hp (by norm_num : (0 : ℝ) ≤ 3)) hp₁ hp₂
  have hB : ((sideNetwork G A).setCapacity p 3).cutCapacity (side B) = 2 := by
    rw [Network.cutCapacity_eq_capacity hq₁ hq₂ fun a ha b hb hab => ?_, hset hq₁ hq₂, hq]
    rw [hset ha hb, h a ha b hb hab]
  have := hmin.2 (side B) ⟨source_mem_side, sink_notMem_side⟩
  rw [hB] at this
  rw [hthree] at hA
  linarith

/-- When an arc from `{s} ∪ A` to its complement has the capacity `3`, the cut of `{s} ∪ A` is no
minimum cut: the vertex of `A` at the tail of the arc, or the head of an arc from the source, can
move to the other side, which leaves one arc of capacity `2` across. -/
theorem not_isMinimumCut_setCapacity [Finite (Node V)] {p : Node V × Node V}
    (hp : p ∈ (sideNetwork G A).arcs) (hp₁ : p.1 ∈ side A) (hp₂ : p.2 ∉ side A) :
    ¬ ((sideNetwork G A).setCapacity p 3).IsMinimumCut (side A) := by
  obtain ⟨x, y⟩ := p
  rcases x with _ | _ | i
  · rcases y with _ | _ | j
    · exact absurd source_mem_side hp₂
    · exact absurd hp (by simp [sideNetwork, network, guessNetwork])
    · -- The arc goes from the source to `j`, which moves to the side of the source.
      have hj : j ∉ A := by simpa using hp₂
      refine not_isMinimumCut_of_side (B := insert j A) (q := (.vertex j, .sink)) hp hp₁ hp₂
        (by simp) (by simp) (by simp) (by simp [sideNetwork, hj]) fun a ha b hb hab => ?_
      rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
        simp_all [sideNetwork]
  · exact absurd hp₁ sink_notMem_side
  · -- The arc leaves the vertex `i` of `A`, which moves to the side of the sink.
    have hi : i ∈ A := by simpa using hp₁
    refine not_isMinimumCut_of_side (B := A \ {i}) (q := (.source, .vertex i)) hp hp₁ hp₂
      (by simp) (by simp) (by simp) (by simp [sideNetwork, hi]) fun a ha b hb hab => ?_
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      simp_all [sideNetwork]

/-- The arcs from `{s} ∪ A` to its complement: one for each vertex, from the source or to the sink,
and one for each edge between `A` and the other vertices. -/
theorem le_ncard_arcs_across [Finite V] [Finite (Node V)] (G : SimpleGraph V) (A : Set V) :
    Nat.card V + {p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}.ncard ≤
      {p | p ∈ (sideNetwork G A).arcs ∧ p.1 ∈ side A ∧ p.2 ∉ side A}.ncard := by
  classical
  let f : V → Node V × Node V := fun i =>
    if i ∈ A then (.vertex i, .sink) else (.source, .vertex i)
  let g : V × V → Node V × Node V := Prod.map .vertex .vertex
  have hf : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp_all [f]
  have hg : Function.Injective g :=
    Function.Injective.prodMap (fun _ _ => Node.vertex.inj) (fun _ _ => Node.vertex.inj)
  have hdisj : Disjoint (Set.range f) (g '' {p : V × V | G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨p, -, hp⟩
    by_cases hi : i ∈ A <;> simp_all [f, g, Prod.ext_iff]
  rw [← Set.ncard_range_of_injective hf, ← Set.ncard_image_of_injective _ hg,
    ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ (⟨i, rfl⟩ | ⟨p, ⟨hp, hp₁, hp₂⟩, rfl⟩)
  · by_cases hi : i ∈ A
    · simp only [f, hi, ite_true]
      exact ⟨sink_mem_arcs i, vertex_mem_side.2 hi, sink_notMem_side⟩
    · simp only [f, hi, ite_false]
      exact ⟨source_mem_arcs i, source_mem_side, mt vertex_mem_side.1 hi⟩
  · exact ⟨adj_mem_arcs hp, vertex_mem_side.2 hp₁, mt vertex_mem_side.1 hp₂⟩

end LowerBound

end Goldberg1984
