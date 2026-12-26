module

public import Goldberg1984.Machine.Reads
public import Goldberg1984.Networks
public import Mathlib.SetTheory.Cardinal.NatCard

/-! # The capacities that a program must read

A program that finds minimum cuts, on a network with only one minimum cut, reads the capacity of
every arc whose change alone would take away the minimum cut. This bounds its time from below
(`ncard_le_of_findsMinimumCut`). -/

@[expose] public section

namespace Goldberg1984

variable {N : Type*} {k : ℕ}

open scoped Classical in
/-- The network with the capacity `x` for the arc `p`. -/
noncomputable def Network.setCapacity (𝒩 : Network N) (p : N × N) (x : ℝ) : Network N where
  source := 𝒩.source
  sink := 𝒩.sink
  arcs := 𝒩.arcs
  capacity i j := if (i, j) = p then x else 𝒩.capacity i j

theorem Network.IsProper.setCapacity {𝒩 : Network N} (h : 𝒩.IsProper) {p : N × N}
    (hp : p ∈ 𝒩.arcs) {x : ℝ} (hx : 0 ≤ x) : (𝒩.setCapacity p x).IsProper where
  source_ne_sink := h.source_ne_sink
  loopless := h.loopless
  capacity_nonneg i j := by
    simp only [Network.setCapacity]
    split_ifs
    · exact hx
    · exact h.capacity_nonneg i j
  capacity_eq_zero i j hij := by
    have hne : (i, j) ≠ p := fun h' => hij (by rw [h']; exact hp)
    simp only [Network.setCapacity]
    rw [ite_eq_right hne]
    exact h.capacity_eq_zero i j hij

/-! ### A memory that holds a network -/

open scoped Classical in
/-- The memory that holds the network `𝒩`, with its arcs numbered by `e`. -/
noncomputable def networkMemory (𝒩 : Network (Fin k)) (e : Fin 𝒩.arcs.ncard ≃ 𝒩.arcs) : Memory where
  nat x := if x = "n" then k else if x = "m" then 𝒩.arcs.ncard else if x = "s" then 𝒩.source else
    𝒩.sink
  natArray a i := if h : i < 𝒩.arcs.ncard then
    if a = "u" then (e ⟨i, h⟩).1.1 else (e ⟨i, h⟩).1.2 else 0
  real _ := 0
  realArray _ i := if h : i < 𝒩.arcs.ncard then 𝒩.capacity (e ⟨i, h⟩).1.1 (e ⟨i, h⟩).1.2 else 0

section

variable (𝒩 : Network (Fin k)) (e : Fin 𝒩.arcs.ncard ≃ 𝒩.arcs)

theorem nat_m_networkMemory : (networkMemory 𝒩 e).nat "m" = 𝒩.arcs.ncard := by
  simp [networkMemory]

theorem tail_networkMemory (i : Fin 𝒩.arcs.ncard) :
    (networkMemory 𝒩 e).natArray "u" i = (e i).1.1 := by
  simp [networkMemory]

theorem head_networkMemory (i : Fin 𝒩.arcs.ncard) :
    (networkMemory 𝒩 e).natArray "v" i = (e i).1.2 := by
  simp [networkMemory]

theorem capacity_networkMemory (i : Fin 𝒩.arcs.ncard) :
    (networkMemory 𝒩 e).realArray "c" i = 𝒩.capacity (e i).1.1 (e i).1.2 := by
  simp [networkMemory]

/-- The arc number `i` goes from `a` to `b` when the arrays say so. -/
theorem eq_of_networkMemory {i : Fin 𝒩.arcs.ncard} {a b : Fin k}
    (ha : (networkMemory 𝒩 e).natArray "u" i = a) (hb : (networkMemory 𝒩 e).natArray "v" i = b) :
    (e i).1 = (a, b) := by
  rw [tail_networkMemory] at ha
  rw [head_networkMemory] at hb
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

theorem holdsNetwork_networkMemory : (networkMemory 𝒩 e).HoldsNetwork 𝒩 where
  nodes := by simp [networkMemory]
  arcs := nat_m_networkMemory 𝒩 e
  source := by simp [networkMemory]
  sink := by simp [networkMemory]
  mem_arcs_iff a b := by
    rw [nat_m_networkMemory]
    constructor
    · intro h
      refine ⟨e.symm ⟨_, h⟩, (e.symm ⟨_, h⟩).2, ?_, ?_⟩
      · rw [tail_networkMemory, Equiv.apply_symm_apply]
      · rw [head_networkMemory, Equiv.apply_symm_apply]
    · rintro ⟨i, hi, ha, hb⟩
      rw [← eq_of_networkMemory 𝒩 e (i := ⟨i, hi⟩) ha hb]
      exact (e ⟨i, hi⟩).2
  capacity i hi a b ha hb := by
    rw [nat_m_networkMemory] at hi
    have h := eq_of_networkMemory 𝒩 e (i := ⟨i, hi⟩) ha hb
    rw [capacity_networkMemory 𝒩 e ⟨i, hi⟩, h]

/-- To change the capacity of an arc in the network, change its entry in the array `c`. -/
theorem holdsNetwork_setCapacity (i : Fin 𝒩.arcs.ncard) (x : ℝ) :
    ((networkMemory 𝒩 e).setRealArray "c" i x).HoldsNetwork (𝒩.setCapacity (e i) x) where
  nodes := (holdsNetwork_networkMemory 𝒩 e).nodes
  arcs := (holdsNetwork_networkMemory 𝒩 e).arcs
  source := (holdsNetwork_networkMemory 𝒩 e).source
  sink := (holdsNetwork_networkMemory 𝒩 e).sink
  mem_arcs_iff := (holdsNetwork_networkMemory 𝒩 e).mem_arcs_iff
  capacity j hj a b ha hb := by
    rw [Memory.nat_setRealArray] at hj
    rw [Memory.natArray_setRealArray] at ha hb
    have hc := (holdsNetwork_networkMemory 𝒩 e).capacity j hj a b ha hb
    rw [nat_m_networkMemory] at hj
    have h := eq_of_networkMemory 𝒩 e (i := ⟨j, hj⟩) ha hb
    rw [Memory.realArray_setRealArray, ite_eq_left rfl, Function.update_apply]
    simp only [Network.setCapacity, ← h]
    by_cases hij : j = i
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hij, ite_eq_right, hc]
      intro h'
      exact hij (congrArg Fin.val (e.injective (Subtype.ext h')))

end

/-- Two networks that differ only in the capacities have memories that hold them with the same
natural numbers. -/
theorem exists_holdsNetwork_natEq {𝒩 𝒩' : Network (Fin k)} (hs : 𝒩'.source = 𝒩.source)
    (ht : 𝒩'.sink = 𝒩.sink) (ha : 𝒩'.arcs = 𝒩.arcs) :
    ∃ s s' : Memory, s.HoldsNetwork 𝒩 ∧ s'.HoldsNetwork 𝒩' ∧ s.NatEq s' := by
  obtain ⟨a, b, E, c⟩ := 𝒩
  obtain ⟨a', b', E', c'⟩ := 𝒩'
  obtain rfl : a' = a := hs
  obtain rfl : b' = b := ht
  obtain rfl : E' = E := ha
  have e : Fin E'.ncard ≃ E' := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq E')).symm
  exact ⟨_, _, holdsNetwork_networkMemory _ e, holdsNetwork_networkMemory _ e, ⟨rfl, rfl⟩⟩

/-! ### The bound -/

/-- Let `S₀` be the only minimum cut of a network, and `X` a set of arcs such that `S₀` is no
minimum cut when any one of them has the capacity `x` instead of its own. A program that finds
minimum cuts reads the capacities of all the arcs of `X`, since otherwise it would also return `S₀`
after the change of one that it does not read. -/
theorem ncard_le_of_findsMinimumCut {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M)
    {𝒩 : Network (Fin k)} (h𝒩 : 𝒩.IsProper) {S₀ : Set (Fin k)}
    (hS₀ : ∀ S, 𝒩.IsMinimumCut S → S = S₀) {X : Set (Fin k × Fin k)} (hX : X ⊆ 𝒩.arcs) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ p ∈ X, ¬ (𝒩.setCapacity p x).IsMinimumCut S₀) :
    X.ncard ≤ Q.accesses * M k 𝒩.arcs.ncard := by
  classical
  let e : Fin 𝒩.arcs.ncard ≃ 𝒩.arcs :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq 𝒩.arcs)).symm
  obtain ⟨t, q, s', hr, ht, hcut⟩ := hQ k 𝒩 h𝒩 _ (holdsNetwork_networkMemory 𝒩 e)
  obtain ⟨R, hR, hreads⟩ := hr.exists_reads "c"
  -- The program reads the capacity of every arc of `X`.
  have hread : ∀ i : Fin 𝒩.arcs.ncard, (e i : Fin k × Fin k) ∈ X → (i : ℕ) ∈ R := by
    intro i hi
    by_contra hiR
    have heq : (networkMemory 𝒩 e).EqOff "c" {(i : ℕ)}
        ((networkMemory 𝒩 e).setRealArray "c" i x) := by
      refine ⟨rfl, rfl, rfl, fun b hb => ?_, fun j hj => ?_⟩
      · rw [Memory.realArray_setRealArray, ite_eq_right hb]
      · rw [Memory.realArray_setRealArray, ite_eq_left rfl, Function.update_of_ne hj]
    obtain ⟨s₂, hr₂, heq₂⟩ := hreads {(i : ℕ)} (fun j hj hji => hiR (hji ▸ hj)) _ heq
    obtain ⟨t', q', s₂', hr', -, hcut'⟩ :=
      hQ k _ (h𝒩.setCapacity (e i).2 hx) _ (holdsNetwork_setCapacity 𝒩 e i x)
    obtain ⟨-, -, rfl⟩ := runs_unique hr₂ hr'
    refine h _ hi ?_
    rw [← hS₀ _ hcut]
    simpa only [Memory.marked, heq₂.natArray] using hcut'
  have hcard : X.ncard ≤ (R : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun p => if hp : p ∈ 𝒩.arcs then (e.symm ⟨p, hp⟩ : ℕ) else 0) (fun p hp => ?_)
      (fun p hp p' hp' hpp' => ?_) R.finite_toSet
    · rw [dite_eq_left (hX hp)]
      exact hread _ (by rw [Equiv.apply_symm_apply]; exact hp)
    · beta_reduce at hpp'
      rw [dite_eq_left (hX hp), dite_eq_left (hX hp')] at hpp'
      exact congrArg Subtype.val (e.symm.injective (Fin.ext hpp'))
  rw [Set.ncard_coe_finset] at hcard
  exact hcard.trans (hR.trans (Nat.mul_le_mul_left _ ht))

/-- The same bound for a network whose nodes are numbered by `e`. -/
theorem ncard_le_of_findsMinimumCut_map {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M)
    [Finite N] (e : N ≃ Fin k) {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S₀ : Set N}
    (hS₀ : ∀ S, 𝒩.IsMinimumCut S → S = S₀) {X : Set (N × N)} (hX : X ⊆ 𝒩.arcs) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ p ∈ X, ¬ (𝒩.setCapacity p x).IsMinimumCut S₀) :
    X.ncard ≤ Q.accesses * M k 𝒩.arcs.ncard := by
  have hpair : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
  rw [← Network.ncard_arcs_map e, ← Set.ncard_image_of_injective X hpair]
  refine ncard_le_of_findsMinimumCut hQ ((Network.isProper_map e).2 h𝒩) (S₀ := e '' S₀)
    (fun S hS => ?_) ?_ hx ?_
  · rw [← hS₀ _ ((Network.isMinimumCut_map e).1 hS), Set.image_preimage_eq _ e.surjective]
  · rintro _ ⟨p, hp, rfl⟩
    simpa [Network.map] using hX hp
  · rintro _ ⟨p, hp, rfl⟩ hcut
    have hmap : (𝒩.map e).setCapacity (Prod.map e e p) x = (𝒩.setCapacity p x).map e := by
      simp only [Network.setCapacity, Network.map, Network.mk.injEq, true_and]
      funext i j
      have hiff : (i, j) = Prod.map e e p ↔ (e.symm i, e.symm j) = p := by
        rw [Prod.ext_iff, Prod.ext_iff, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
        rfl
      by_cases hp' : (e.symm i, e.symm j) = p
      · rw [ite_eq_left (hiff.2 hp'), ite_eq_left hp']
      · rw [ite_eq_right (mt hiff.1 hp'), ite_eq_right hp']
    rw [hmap, Network.isMinimumCut_map, Set.preimage_image_eq _ e.injective] at hcut
    exact h p hp hcut

end Goldberg1984
