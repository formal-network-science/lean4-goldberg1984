module

public import Goldberg1984.External.Dinitz1970.Phases
public import Goldberg1984.Machine.Loops

/-! # The first residual network

Each arc `e` of a network gives two arcs of the residual network: `2 e`, with the capacity of `e`,
and its reverse `2 e + 1`, with the capacity `0`. `build` makes this residual network in the memory,
in a time proportional to the numbers of nodes and of arcs, and its cuts have the capacities of the
cuts of the network. -/

@[expose] public section

namespace External.Dinitz1970

open Goldberg1984

/-! ### The residual network of the flow zero -/

/-- The residual network of the flow zero, for a network with `k` nodes and `m` arcs from `u e` to
`v e`, with the capacities `c e`. -/
noncomputable def initial (k m source sink : ℕ) (u v : ℕ → ℕ) (c : ℕ → ℝ) : Residual where
  k := k
  A := 2 * m
  source := source
  sink := sink
  tail a := if a % 2 = 0 then u (a / 2) else v (a / 2)
  head a := if a % 2 = 0 then v (a / 2) else u (a / 2)
  rev a := if a % 2 = 0 then a + 1 else a - 1
  r a := if a % 2 = 0 then c (a / 2) else 0

section

variable {k m source sink : ℕ} {u v : ℕ → ℕ} {c : ℕ → ℝ} {e : ℕ}

@[simp] theorem initial_k : (initial k m source sink u v c).k = k := rfl
@[simp] theorem initial_A : (initial k m source sink u v c).A = 2 * m := rfl
@[simp] theorem initial_source : (initial k m source sink u v c).source = source := rfl
@[simp] theorem initial_sink : (initial k m source sink u v c).sink = sink := rfl

private theorem two_mul_add_one_div (e : ℕ) : (2 * e + 1) / 2 = e := by omega
private theorem two_mul_add_one_mod (e : ℕ) : (2 * e + 1) % 2 ≠ 0 := by omega

@[simp] theorem initial_tail_even : (initial k m source sink u v c).tail (2 * e) = u e := by
  simp [initial]
@[simp] theorem initial_head_even : (initial k m source sink u v c).head (2 * e) = v e := by
  simp [initial]
@[simp] theorem initial_rev_even : (initial k m source sink u v c).rev (2 * e) = 2 * e + 1 := by
  simp [initial]
@[simp] theorem initial_r_even : (initial k m source sink u v c).r (2 * e) = c e := by
  simp [initial]
@[simp] theorem initial_tail_odd : (initial k m source sink u v c).tail (2 * e + 1) = v e := by
  simp only [initial, ite_eq_right (two_mul_add_one_mod e), two_mul_add_one_div]
@[simp] theorem initial_head_odd : (initial k m source sink u v c).head (2 * e + 1) = u e := by
  simp only [initial, ite_eq_right (two_mul_add_one_mod e), two_mul_add_one_div]
@[simp] theorem initial_rev_odd : (initial k m source sink u v c).rev (2 * e + 1) = 2 * e := by
  simp only [initial, ite_eq_right (two_mul_add_one_mod e), Nat.add_sub_cancel]
@[simp] theorem initial_r_odd : (initial k m source sink u v c).r (2 * e + 1) = 0 := by
  simp only [initial, ite_eq_right (two_mul_add_one_mod e)]

end

/-- An arc of the residual network is the one of an arc of the network, or its reverse. -/
private theorem even_or_odd {a m : ℕ} (ha : a < 2 * m) :
    ∃ e < m, a = 2 * e ∨ a = 2 * e + 1 :=
  ⟨a / 2, by omega, by omega⟩

/-! ### The network in the memory -/

/-- The residual network of the flow zero, for the network in the memory. -/
noncomputable def initialOf (s : Memory) : Residual :=
  initial (s.nat "n") (s.nat "m") (s.nat "s") (s.nat "t") (s.natArray "u") (s.natArray "v")
    (s.realArray "c")

section

variable {k : ℕ} {𝒩 : Network (Fin k)} {s : Memory}

/-- The numbers of the arcs give the arcs of the network one by one. -/
theorem exists_arcs (h : s.HoldsNetwork 𝒩) : ∃ p : ℕ → Fin k × Fin k,
    (∀ e < s.nat "m", p e ∈ 𝒩.arcs ∧ s.natArray "u" e = (p e).1 ∧ s.natArray "v" e = (p e).2) ∧
      Set.InjOn p (Finset.range (s.nat "m")) ∧
        ∀ q ∈ 𝒩.arcs, q ∈ p '' (Finset.range (s.nat "m")) := by
  classical
  have hfin := 𝒩.arcs.toFinite
  let F : ℕ → ℕ × ℕ := fun e => (s.natArray "u" e, s.natArray "v" e)
  let ι : Fin k × Fin k → ℕ × ℕ := Prod.map Fin.val Fin.val
  have hι : Function.Injective ι := Fin.val_injective.prodMap Fin.val_injective
  have hsub : hfin.toFinset.image ι ⊆ (Finset.range (s.nat "m")).image F := by
    intro x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, he, hu, hv⟩ := (h.mem_arcs_iff i j).1 (hfin.mem_toFinset.1 hij)
    exact Finset.mem_image.2 ⟨e, Finset.mem_range.2 he, Prod.ext hu hv⟩
  have hcard : (hfin.toFinset.image ι).card = s.nat "m" := by
    rw [Finset.card_image_of_injective _ hι, h.arcs, Set.ncard_eq_toFinset_card _ hfin]
  have hle : ((Finset.range (s.nat "m")).image F).card ≤ s.nat "m" :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have heq := Finset.eq_of_subset_of_card_le hsub (hle.trans_eq hcard.symm)
  have hinj : Set.InjOn F (Finset.range (s.nat "m")) := by
    rw [← Finset.card_image_iff, ← heq, hcard, Finset.card_range]
  have hex : ∀ e, ∃ q : Fin k × Fin k, e < s.nat "m" → q ∈ 𝒩.arcs ∧ ι q = F e := by
    intro e
    by_cases he : e < s.nat "m"
    · have : F e ∈ hfin.toFinset.image ι := by
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.2 he)
      obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 this
      exact ⟨q, fun _ => ⟨hfin.mem_toFinset.1 hq, hq'⟩⟩
    · exact ⟨(𝒩.source, 𝒩.source), fun h' => absurd h' he⟩
  choose p hp using hex
  refine ⟨p, fun e he => ?_, fun e he e' he' hee => ?_, fun q hq => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hp e he
    exact ⟨h₁, (congrArg Prod.fst h₂).symm, (congrArg Prod.snd h₂).symm⟩
  · refine hinj he he' ?_
    rw [← (hp e (Finset.mem_range.1 he)).2, ← (hp e' (Finset.mem_range.1 he')).2, hee]
  · obtain ⟨e, he, hu, hv⟩ := (h.mem_arcs_iff q.1 q.2).1 hq
    refine ⟨e, Finset.mem_coe.2 (Finset.mem_range.2 he), hι ?_⟩
    rw [(hp e he).2]
    exact Prod.ext hu hv

/-- The residual network of the flow zero is a residual network. -/
theorem initialOf_valid (h𝒩 : 𝒩.IsProper) (h : s.HoldsNetwork 𝒩) : (initialOf s).Valid := by
  obtain ⟨p, hp, -, -⟩ := exists_arcs h
  have hne : ∀ e < s.nat "m", s.natArray "u" e ≠ s.natArray "v" e := by
    intro e he h'
    obtain ⟨h₁, h₂, h₃⟩ := hp e he
    refine h𝒩.loopless (p e).1 ?_
    have h₄ : (p e).1 = (p e).2 := Fin.ext (h₂.symm.trans (h'.trans h₃))
    have h₅ : ((p e).1, (p e).1) = p e := Prod.ext rfl h₄
    rwa [h₅]
  have hu : ∀ e < s.nat "m", s.natArray "u" e < s.nat "n" := fun e he => by
    rw [(hp e he).2.1, h.nodes]
    exact (p e).1.isLt
  have hv : ∀ e < s.nat "m", s.natArray "v" e < s.nat "n" := fun e he => by
    rw [(hp e he).2.2, h.nodes]
    exact (p e).2.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [initialOf, initial_k, initial_A, initial_source, initial_sink]
  · rw [h.source, h.nodes]
    exact 𝒩.source.isLt
  · rw [h.sink, h.nodes]
    exact 𝒩.sink.isLt
  · rw [h.source, h.sink]
    exact fun h' => h𝒩.source_ne_sink (Fin.ext h')
  all_goals
    intro a ha
    obtain ⟨e, he, rfl | rfl⟩ := even_or_odd ha
  · simpa using hu e he
  · simpa using hv e he
  · simpa using hv e he
  · simpa using hu e he
  · simpa using hne e he
  · simpa using (hne e he).symm
  · simp only [initial_rev_even]
    omega
  · simp only [initial_rev_odd]
    omega
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · have h₁ := hp e he
    simp only [initial_r_even]
    rw [h.capacity e he _ _ h₁.2.1 h₁.2.2]
    exact h𝒩.capacity_nonneg _ _
  · simp

private theorem sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ a ∈ Finset.range (2 * m), g a = ∑ e ∈ Finset.range m, (g (2 * e) + g (2 * e + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]

/-- The capacity of a cut of the network is its residual capacity for the flow zero. -/
theorem cap_initialOf (h𝒩 : 𝒩.IsProper) (h : s.HoldsNetwork 𝒩) (S : Set (Fin k)) :
    (initialOf s).cap (Fin.val '' S) = 𝒩.cutCapacity S := by
  classical
  obtain ⟨p, hp, hinj, hsurj⟩ := exists_arcs h
  have hmem (i : Fin k) : (i : ℕ) ∈ Fin.val '' S ↔ i ∈ S := Fin.val_injective.mem_set_image
  rw [Residual.cap, Network.cutCapacity, finsum_mem_def, finsum_eq_sum_of_fintype]
  simp only [initialOf, initial_A]
  rw [sum_range_two_mul]
  refine Finset.sum_of_injOn p hinj (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun q _ hq => ?_) fun e he => ?_
  · have : 𝒩.capacity q.1 q.2 = 0 := h𝒩.capacity_eq_zero _ _ fun h' => hq (hsurj q h')
    simp [Set.indicator_apply, this]
  · have he := Finset.mem_range.1 he
    obtain ⟨h₁, h₂, h₃⟩ := hp e he
    simp only [initial_tail_even, initial_head_even, initial_r_even, initial_r_odd, ite_self,
      add_zero, h₂, h₃, hmem, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h.capacity e he _ _ h₂ h₃]

end

/-! ### The program -/

/-- An arc from the node `p[i]` to the node `p'[i]`, with the residual capacity `c` and the reverse
arc `r`, takes the number `d.m` and becomes the first arc in the list of its tail. -/
def addArc (p p' : String) (c : RealExpr) (r : NatExpr) : Program :=
  "d.r"⟦"d.m"⟧ ≔ᵣ c ;; "d.rev"⟦"d.m"⟧ ≔ r ;; "d.u"⟦"d.m"⟧ ≔ p⟪"d.i"⟫ ;;
    "d.v"⟦"d.m"⟧ ≔ p'⟪"d.i"⟫ ;; "d.next"⟦"d.m"⟧ ≔ "d.first"⟪p⟪"d.i"⟫⟫ ;;
      "d.first"⟦p⟪"d.i"⟫⟧ ≔ .succ "d.m" ;; "d.m" ≔ .succ "d.m"

/-- The residual network of the flow zero. -/
def build : Program :=
  "d.n" ≔ "n" ;; "d.s" ≔ "s" ;; "d.t" ≔ "t" ;; "d.m" ≔ 𝟎 ;;
  .forLt "d.i" "d.n" ("d.first"⟦"d.i"⟧ ≔ 𝟎) ;;
  .forLt "d.i" "m" (addArc "u" "v" ("c"⟪"d.i"⟫ᵣ) (.succ "d.m") ;;
    addArc "v" "u" .zero (.pred "d.m"))

/-- A list goes on when the entry of an element outside it changes. -/
theorem IsLinkedList.update {next : ℕ → ℕ} {a v : ℕ} : ∀ {l : List ℕ} {p : ℕ},
    IsLinkedList next p l → a ∉ l → IsLinkedList (Function.update next a v) p l
  | [], _, h, _ => h
  | b :: l, _, ⟨h, h'⟩, ha => by
    rw [List.mem_cons, not_or] at ha
    refine ⟨h, ?_⟩
    rw [Function.update_of_ne (Ne.symm ha.1)]
    exact h'.update ha.2

variable {R : Residual} {s : Memory} {M : ℕ}

/-- The memory holds the first `M` arcs of the residual network `R`. -/
structure Built (s : Memory) (R : Residual) (M : ℕ) : Prop where
  arcs : s.nat "d.m" = M
  tail : ∀ a < M, s.natArray "d.u" a = R.tail a
  head : ∀ a < M, s.natArray "d.v" a = R.head a
  rev : ∀ a < M, s.natArray "d.rev" a = R.rev a
  r : ∀ a < M, s.realArray "d.r" a = R.r a
  lists : ∀ x < R.k, ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < M ∧ R.tail a = x) ∧
    IsLinkedList (s.natArray "d.next") (s.natArray "d.first" x) l

/-- The entries of an array below `M + 1`, when the entry `M` is written. -/
private theorem update_lt_succ {α : Type*} {f g : ℕ → α} {x : α} (h : ∀ a < M, f a = g a)
    (hx : x = g M) : ∀ a < M + 1, Function.update f M x a = g a := by
  intro a ha
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
  · rw [Function.update_of_ne ha.ne]
    exact h a ha
  · rwa [Function.update_self]

/-- The lists of the arcs when the arc `M` is put at the beginning of the list of its tail. -/
private theorem lists_succ {tail next first : ℕ → ℕ} {k : ℕ}
    (h : ∀ x < k, ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < M ∧ tail a = x) ∧
      IsLinkedList next (first x) l) :
    ∀ x < k, ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < M + 1 ∧ tail a = x) ∧
      IsLinkedList (Function.update next M (first (tail M)))
        (Function.update first (tail M) (M + 1) x) l := by
  intro x hx
  obtain ⟨l, hnd, hmem, hl⟩ := h x hx
  have hM : M ∉ l := fun h' => lt_irrefl _ ((hmem M).1 h').1
  by_cases hxt : x = tail M
  · subst hxt
    refine ⟨M :: l, List.nodup_cons.2 ⟨hM, hnd⟩, fun a => ?_, ?_, ?_⟩
    · rw [List.mem_cons, hmem, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (rfl | h')
        exacts [⟨.inr rfl, rfl⟩, ⟨.inl h'.1, h'.2⟩]
      · rintro ⟨h' | rfl, h''⟩
        exacts [.inr ⟨h', h''⟩, .inl rfl]
    · rw [Function.update_self]
    · rw [Function.update_self]
      exact hl.update hM
  · refine ⟨l, hnd, fun a => ?_, ?_⟩
    · rw [hmem, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · exact fun h' => ⟨.inl h'.1, h'.2⟩
      · rintro ⟨h' | rfl, h''⟩
        exacts [⟨h', h''⟩, absurd h''.symm hxt]
    · rw [Function.update_of_ne hxt]
      exact hl.update hM

/-- `addArc` puts the arc `M` of `R` in the memory, in constant time. -/
theorem addArc_within {p p' : String} {c : RealExpr} {r : NatExpr} (h : Built s R M)
    (hp : p ∉ ["d.rev", "d.u", "d.v", "d.next"])
    (hp' : p' ∉ ["d.rev", "d.u"])
    (ht : s.natArray p (s.nat "d.i") = R.tail M) (hh : s.natArray p' (s.nat "d.i") = R.head M)
    (hc : c.eval s = R.r M) (hr : ∀ s' : Memory, s'.nat = s.nat → r.eval s' = R.rev M) :
    Within (addArc p p' c r) s 7 fun s' => Built s' R (M + 1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hp'
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hp'
  have hM := h.arcs
  have hr' := hr (s.setRealArray "d.r" M (R.r M)) (by simp)
  apply Within.of_wp
  simp only [addArc, wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray, NatExpr.eval, hc, hM, hr',
    Memory.nat_setNatArray, Memory.nat_setRealArray, Memory.natArray_setNatArray,
    Memory.natArray_setRealArray, hp₁, hp₂, hp₃, hp₄, hq₁, hq₂, reduceIte,
    String.reduceEq, ht, hh]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  constructor
  · simp
  · simpa using update_lt_succ h.tail rfl
  · simpa using update_lt_succ h.head rfl
  · simpa using update_lt_succ h.rev rfl
  · simpa using update_lt_succ h.r rfl
  · simpa using lists_succ h.lists

/-- `build` makes the residual network of the flow zero in time `O(k + m)`. -/
theorem build_within (s : Memory) :
    Within build s (16 * s.nat "m" + 3 * s.nat "n" + 8) fun s' =>
      HoldsResidual s' (initialOf s) := by
  apply Within.of_wp
  simp only [build, wp_seq, wp_setNat, NatExpr.eval]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine (Within.forLt (i := "d.i") (N := s.nat "n") (c := 1)
    (fun j t => ∀ x < j, t.natArray "d.first" x = 0) (by simp) (by simp) (by simp) ?_).wp
    (by omega) ?_
  · intro j t hj hij hn ht
    refine Within.of_wp ?_
    simp only [wp_setNatArray, NatExpr.eval, hij]
    refine ⟨by omega, by simp [hij], by simp [hn], fun x hx => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, reduceIte,
      Function.update_apply]
    split_ifs with h
    · rfl
    · exact ht x (by omega)
  rintro s₁ k₁ ⟨h₁, hn₁, -⟩ hf hk₁
  have hm₁ : s₁.nat "m" = s.nat "m" :=
    (hf.nat "m" (by simp [Program.forLt, Program.natWrites])).trans (by simp)
  have hdm₁ : s₁.nat "d.m" = 0 :=
    (hf.nat "d.m" (by simp [Program.forLt, Program.natWrites])).trans (by simp)
  have hs₁ : s₁.nat "d.s" = s.nat "s" :=
    (hf.nat "d.s" (by simp [Program.forLt, Program.natWrites])).trans (by simp)
  have ht₁ : s₁.nat "d.t" = s.nat "t" :=
    (hf.nat "d.t" (by simp [Program.forLt, Program.natWrites])).trans (by simp)
  have hu₁ : s₁.natArray "u" = s.natArray "u" :=
    (hf.natArray "u" (by simp [Program.forLt, Program.natArrayWrites])).trans (by simp)
  have hv₁ : s₁.natArray "v" = s.natArray "v" :=
    (hf.natArray "v" (by simp [Program.forLt, Program.natArrayWrites])).trans (by simp)
  have hc₁ : s₁.realArray "c" = s.realArray "c" :=
    (hf.realArray "c" (by simp [Program.forLt, Program.realArrayWrites])).trans (by simp)
  clear hf
  refine (Within.forLt (i := "d.i") (n := "m") (N := s.nat "m") (c := 14)
    (fun j t => Built t (initialOf s) (2 * j) ∧ t.nat "d.n" = s.nat "n" ∧ t.nat "d.s" = s.nat "s" ∧
      t.nat "d.t" = s.nat "t" ∧ t.natArray "u" = s.natArray "u" ∧
        t.natArray "v" = s.natArray "v" ∧ t.realArray "c" = s.realArray "c")
    (by simp) hm₁ ?_ ?_).wp (by omega) ?_
  · refine ⟨⟨by simp [hdm₁], by simp, by simp, by simp, by simp, fun x hx => ⟨[], List.nodup_nil,
      by simp, ?_⟩⟩, by simp [hn₁], by simp [hs₁], by simp [ht₁], by simp [hu₁], by simp [hv₁],
      by simp [hc₁]⟩
    simpa [IsLinkedList] using h₁ x hx
  · rintro j t hj hij hm ⟨hB, hn, hs, ht, hu, hv, hc⟩
    apply Within.of_wp
    rw [wp_seq]
    refine (addArc_within (p := "u") (p' := "v") hB (by simp) (by simp) ?_ ?_ ?_ ?_).wp
      (by omega) ?_
    · simp [hij, hu, initialOf]
    · simp [hij, hv, initialOf]
    · simp [hij, hc, initialOf]
    · intro s' hs'
      simp [hs', hB.arcs, initialOf]
    intro t₁ k₂ hB₁ hf₁ hk₂
    have w₁ : ∀ x ∉ ["d.m"], t₁.nat x = t.nat x := fun x hx => hf₁.nat x hx
    have w₂ : ∀ x ∉ ["d.rev", "d.u", "d.v", "d.next", "d.first"],
        t₁.natArray x = t.natArray x := fun x hx => hf₁.natArray x hx
    have w₃ : ∀ x ∉ ["d.r"], t₁.realArray x = t.realArray x := fun x hx => hf₁.realArray x hx
    clear hf₁
    have hij₁ : t₁.nat "d.i" = j := (w₁ _ (by simp)).trans hij
    refine (addArc_within (p := "v") (p' := "u") hB₁ (by simp) (by simp) ?_ ?_ ?_ ?_).wp
      (by omega) ?_
    · simp [hij₁, w₂ "v" (by simp), hv, initialOf]
    · simp [hij₁, w₂ "u" (by simp), hu, initialOf]
    · simp [initialOf]
    · intro s' hs'
      simp [hs', hB₁.arcs, initialOf]
    intro t₂ k₃ hB₂ hf₂ hk₃
    have v₁ : ∀ x ∉ ["d.m"], t₂.nat x = t₁.nat x := fun x hx => hf₂.nat x hx
    have v₂ : ∀ x ∉ ["d.rev", "d.u", "d.v", "d.next", "d.first"],
        t₂.natArray x = t₁.natArray x := fun x hx => hf₂.natArray x hx
    have v₃ : ∀ x ∉ ["d.r"], t₂.realArray x = t₁.realArray x := fun x hx => hf₂.realArray x hx
    clear hf₂
    refine ⟨(v₁ _ (by simp)).trans hij₁, ?_, ⟨by simp [hB₂.arcs, Nat.mul_succ], hB₂.tail, hB₂.head,
      hB₂.rev, hB₂.r, hB₂.lists⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [v₁ _ (by simp), w₁ _ (by simp), hm]
    · simp [v₁, w₁, hn]
    · simp [v₁, w₁, hs]
    · simp [v₁, w₁, ht]
    · simp [v₂, w₂, hu]
    · simp [v₂, w₂, hv]
    · simp [v₃, w₃, hc]
  · rintro s₂ k₂ ⟨⟨hB, hn, hs, ht, -, -, -⟩, -, -⟩ - -
    exact ⟨hn, hB.arcs, hs, ht, hB.tail, hB.head, hB.rev, hB.r, hB.lists⟩

end External.Dinitz1970
