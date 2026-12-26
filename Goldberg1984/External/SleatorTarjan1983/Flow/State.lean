module

public import Goldberg1984.External.SleatorTarjan1983.Flow.Code
public import Goldberg1984.External.SleatorTarjan1983.Flow.Invariant

/-! # The state of the search in the memory

The memory of the program for a blocking flow holds the network, the forest of the dynamic trees and
the data of the search. This file says so, and how the parts of the program that work on one edge
change this state: the record of a flow with the deletion of the edge. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984 External.Dinitz1970

variable {Y : DynamicTrees} {R : Residual} {lv : ℕ → ℕ} {F F' : Forest} {rem rem' : ℕ → List ℕ}
  {pend pend' l : List ℕ} {s s' : Memory} {φ φ' x a k : ℕ} {P : Program} {S : Set String}
  {Q : Memory → ℕ → Prop}

/-! ### Memories that agree on some names -/

section Agree

variable {v i : ℕ} {w : ℝ} {n : String}

theorem agree_setNat (h : AgreeOff S s s') (hn : n ∈ S) : AgreeOff S s (s'.setNat n v) where
  nat y hy := by
    rw [Memory.nat_setNat, ite_eq_right (by rintro rfl; exact hy hn), h.nat y hy]
  natArray y hy := h.natArray y hy
  real y hy := h.real y hy
  realArray y hy := h.realArray y hy

theorem agree_setNatArray (h : AgreeOff S s s') (hn : n ∈ S) :
    AgreeOff S s (s'.setNatArray n i v) where
  nat y hy := h.nat y hy
  natArray y hy := by
    rw [Memory.natArray_setNatArray, ite_eq_right (by rintro rfl; exact hy hn), h.natArray y hy]
  real y hy := h.real y hy
  realArray y hy := h.realArray y hy

theorem agree_setReal (h : AgreeOff S s s') (hn : n ∈ S) : AgreeOff S s (s'.setReal n w) where
  nat y hy := h.nat y hy
  natArray y hy := h.natArray y hy
  real y hy := by
    rw [Memory.real_setReal, ite_eq_right (by rintro rfl; exact hy hn), h.real y hy]
  realArray y hy := h.realArray y hy

theorem agree_setRealArray (h : AgreeOff S s s') (hn : n ∈ S) :
    AgreeOff S s (s'.setRealArray n i w) where
  nat y hy := h.nat y hy
  natArray y hy := h.natArray y hy
  real y hy := h.real y hy
  realArray y hy := by
    rw [Memory.realArray_setRealArray, ite_eq_right (by rintro rfl; exact hy hn), h.realArray y hy]

theorem mem_flowNames (h : ["b.i", "b.v", "b.w", "b.a", "b.p", "b.go", "b.run", "b.x.k", "b.x.v",
    "b.x.w", "b.x.c", "b.cur", "b.arc", "b.dead", "b.f"].contains n = true) : n ∈ flowNames :=
  List.contains_iff_mem.1 h

/-- The representation of the forest does not depend on the names of the search. -/
theorem rep_congr (h : Y.Rep k s F φ) (ha : AgreeOff flowNames s s') : Y.Rep k s' F φ := by
  refine Y.congr h (ha.mono fun x hx hy => ?_)
  simp only [flowNames, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> exact notMem_named (by decide) hy

end Agree

/-- A memory obtained by assignments to the registers and arrays of the search agrees with the one
before outside their names. -/
scoped macro "agree" : tactic => `(tactic| repeat' first
  | exact AgreeOff.refl _ _
  | assumption
  | refine agree_setNat ?_ (mem_flowNames rfl)
  | refine agree_setNatArray ?_ (mem_flowNames rfl)
  | refine agree_setReal ?_ (mem_flowNames rfl)
  | refine agree_setRealArray ?_ (mem_flowNames rfl))

/-- The names outside those of the trees. -/
theorem notMem_treeNames {n : String} (h1 : ¬ "b.x.".toList <+: n.toList)
    (h2 : ¬ "b.y.".toList <+: n.toList) : n ∉ treeNames :=
  fun h => h.elim (notMem_named h1) (notMem_named h2)

/-! ### The network in the memory -/

/-- The memory holds the residual network and its levels. -/
structure Input (R : Residual) (lv : ℕ → ℕ) (s : Memory) : Prop where
  holds : HoldsResidual s R
  level : ∀ x < R.k, s.natArray "d.lv" x = lv x

theorem Input.congr (h : Input R lv s) (ha : AgreeOff (named "b.") s s') : Input R lv s' := by
  have h1 := h.holds
  constructor
  · constructor
    · rw [ha.nat _ (notMem_named (by decide)), h1.nodes]
    · rw [ha.nat _ (notMem_named (by decide)), h1.arcs]
    · rw [ha.nat _ (notMem_named (by decide)), h1.source]
    · rw [ha.nat _ (notMem_named (by decide)), h1.sink]
    · rw [ha.natArray _ (notMem_named (by decide))]; exact h1.tail
    · rw [ha.natArray _ (notMem_named (by decide))]; exact h1.head
    · rw [ha.natArray _ (notMem_named (by decide))]; exact h1.rev
    · rw [ha.realArray _ (notMem_named (by decide))]; exact h1.r
    · rw [ha.natArray _ (notMem_named (by decide)), ha.natArray _ (notMem_named (by decide))]
      exact h1.lists
  · rw [ha.natArray _ (notMem_named (by decide))]
    exact h.level

/-! ### The state -/

/-- The memory holds the network, the forest `F` with the potential `φ`, and the data of the
search. -/
structure State (Y : DynamicTrees) (R : Residual) (lv : ℕ → ℕ) (s : Memory) (F : Forest) (φ : ℕ)
    (rem : ℕ → List ℕ) (pend : List ℕ) : Prop where
  input : Input R lv s
  rep : Y.Rep R.k s F φ
  cur : ∀ x < R.k, IsLinkedList (s.natArray "d.next") (s.natArray "b.cur" x) (rem x)
  inv : SearchInv R lv F rem (s.natArray "b.arc") (s.natArray "b.dead") (s.realArray "b.f") pend

namespace State

variable (h : State Y R lv s F φ rem pend)
include h

theorem isForest : F.IsForest R.k := Y.isForest h.rep

/-- Assignments to other names than `b.cur`, `b.arc`, `b.dead` and `b.f` do not change the state. -/
theorem congr (ha : AgreeOff flowNames s s') (h1 : s'.natArray "b.cur" = s.natArray "b.cur")
    (h2 : s'.natArray "b.arc" = s.natArray "b.arc")
    (h3 : s'.natArray "b.dead" = s.natArray "b.dead")
    (h4 : s'.realArray "b.f" = s.realArray "b.f") : State Y R lv s' F φ rem pend where
  input := h.input.congr (ha.mono flowNames_subset)
  rep := rep_congr h.rep ha
  cur := by
    rw [h1, ha.natArray "d.next" fun h' => notMem_named (by decide) (flowNames_subset h')]
    exact h.cur
  inv := by rw [h2, h3, h4]; exact h.inv

/-- The state after a step of the search. -/
theorem change (ha : AgreeOff flowNames s s')
    (hc : ∀ x < R.k, IsLinkedList (s.natArray "d.next") (s'.natArray "b.cur" x) (rem' x))
    (hi : SearchInv R lv F rem' (s'.natArray "b.arc") (s'.natArray "b.dead") (s'.realArray "b.f")
      pend') : State Y R lv s' F φ rem' pend' where
  input := h.input.congr (ha.mono flowNames_subset)
  rep := rep_congr h.rep ha
  cur := by
    rw [ha.natArray "d.next" fun h' => notMem_named (by decide) (flowNames_subset h')]
    exact hc
  inv := hi

/-- The state after assignments, which lead to the memory `s₁`, and an operation on the trees. -/
theorem op {s₁ : Memory} (ha : AgreeOff flowNames s s₁) (ha' : AgreeOff treeNames s₁ s')
    (hr : Y.Rep R.k s' F' φ')
    (hc : ∀ x < R.k, IsLinkedList (s.natArray "d.next") (s₁.natArray "b.cur" x) (rem' x))
    (hi : SearchInv R lv F' rem' (s₁.natArray "b.arc") (s₁.natArray "b.dead")
      (s₁.realArray "b.f") pend') : State Y R lv s' F' φ' rem' pend' where
  input := (h.input.congr (ha.mono flowNames_subset)).congr (ha'.mono treeNames_subset)
  rep := hr
  cur := by
    rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)),
      ha'.natArray _ (notMem_treeNames (by decide) (by decide)),
      ha.natArray _ fun h' => notMem_named (by decide) (flowNames_subset h')]
    exact hc
  inv := by
    rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)),
      ha'.natArray _ (notMem_treeNames (by decide) (by decide)),
      ha'.realArray _ (notMem_treeNames (by decide) (by decide))]
    exact hi

end State

/-! ### The operations on the trees -/

/-- The amortized time of an operation on the trees. -/
def opTime (Y : DynamicTrees) (R : Residual) : ℕ := Y.C * (Nat.log 2 R.k + 1)

/-- The use of an operation on the trees, with a budget that contains their potential. -/
theorem wp_op {T : ℕ} {R' : Memory → ℕ → Prop} (h : Amortized P s φ T R')
    (hP : P ∈ [Y.init, Y.root, Y.cost, Y.min, Y.add, Y.link, Y.cut]) (hT : φ + T ≤ k)
    (hQ : ∀ s' φ' k', R' s' φ' → AgreeOff treeNames s s' → k + φ' ≤ k' + φ + T → Q s' k') :
    wp P Q s k := by
  obtain ⟨t, q, s', φ', hr, ht, hs⟩ := h
  exact ⟨t, q, s', hr, by omega, hQ s' φ' _ hs ((Y.writesIn P hP).agreeOff hr) (by omega)⟩

/-- The specification of `record`. -/
theorem wp_record (h : State Y R lv s F φ rem pend) (hw : s.nat "b.w" = x) (hx : x < R.k)
    (ha : s.nat "b.a" = a) (harc : s.natArray "b.arc" x = a + 1)
    (hc : s.real "b.x.c" = F.cost x) (hd : F.cost x = 0 ∨ s.natArray "b.dead" (R.head a) ≠ 0)
    (hk : φ + opTime Y R + 3 ≤ k)
    (hQ : ∀ s' φ' k', State Y R lv s' (F.cut x) φ' rem pend → AgreeOff (named "b.") s s' →
      (∀ n ∉ treeNames, s'.nat n = s.nat n) →
      s'.natArray "b.arc" = Function.update (s.natArray "b.arc") x 0 →
      s'.natArray "b.dead" = s.natArray "b.dead" →
      k + φ' ≤ k' + φ + opTime Y R + 3 → Q s' k') : wp (record Y) Q s k := by
  have haA := (h.inv.child x hx a harc).1.1
  have hr := h.input.holds.r a haA
  simp only [record, wp_seq, wp_setRealArray, wp_setNatArray, wp_setNat, NatExpr.eval,
    RealExpr.eval, Memory.nat_setRealArray, Memory.nat_setNatArray, hw, ha, hr, hc]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₁ := ((s.setRealArray "b.f" a (R.r a - F.cost x)).setNatArray "b.arc" x 0).setNat "b.x.v" x
    with hs₁
  have hag : AgreeOff flowNames s s₁ := by agree
  have hv : s₁.nat "b.x.v" = x := by simp [hs₁]
  have harc₁ : s₁.natArray "b.arc" = Function.update (s.natArray "b.arc") x 0 := by simp [hs₁]
  have hdead₁ : s₁.natArray "b.dead" = s.natArray "b.dead" := by simp [hs₁]
  have hf₁ : s₁.realArray "b.f" = Function.update (s.realArray "b.f") a (R.r a - F.cost x) := by
    simp [hs₁]
  have hcur₁ : s₁.natArray "b.cur" = s.natArray "b.cur" := by simp [hs₁]
  have hinv := h.inv.cut hx harc hd
  have hpar : F.parent (s₁.nat "b.x.v") ≠ none := by
    rw [hv, (h.inv.child x hx a harc).2.2]
    simp
  refine wp_op (Y.cut_spec (rep_congr h.rep hag) (hv ▸ hx) hpar) (Y := Y) (by simp)
    (by unfold opTime at hk; omega) fun s' φ' k' hs' ha' hk' => ?_
  rw [hv] at hs'
  refine hQ s' φ' k' ?_ ((hag.mono flowNames_subset).trans (ha'.mono treeNames_subset))
    (fun n hn => ?_) ?_ ?_ (by unfold opTime; omega)
  · exact h.op hag ha' hs' (hcur₁ ▸ h.cur) (by rw [harc₁, hdead₁, hf₁]; exact hinv)
  · rw [ha'.nat n hn, hs₁, Memory.nat_setNat, ite_eq_right]
    · rfl
    · rintro rfl
      exact hn (.inl (mem_named (by decide)))
  · rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)), harc₁]
  · rw [ha'.natArray _ (notMem_treeNames (by decide) (by decide)), hdead₁]

end External.SleatorTarjan1983.Flow
