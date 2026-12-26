module

public import Goldberg1984.External.Dinitz1970.Build
public import Goldberg1984.External.Dinitz1970.Search
public import Goldberg1984.Machine.Compose

/-! # Minimum cuts by blocking flows

Dinitz, "Algorithm for solution of a problem of maximum flow in networks with power estimation",
Soviet Math. Dokl. 11 (1970): each phase increases the distance from the source to the sink in the
residual network, so that the number of phases is at most the number of nodes.

The article finds a maximum flow. The minimum cut is supplied here for Section 5 of the paper, which
asks for a maximal set `S`: it has the nodes that do not reach the sink in the last residual
network, which a search from the sink finds. -/

@[expose] public section

namespace External.Dinitz1970

open Goldberg1984

variable {R R₀ : Residual} {s s' : Memory} {B : Program} {T : ℕ → ℕ → ℕ}

/-! ### The program -/

/-- The residual capacity of the arc `d.e`. -/
def forwardCapacity : RealExpr := "d.r"⟪"d.e"⟫ᵣ

/-- The residual capacity of the reverse of the arc `d.e`. -/
def backwardCapacity : RealExpr := "d.r"⟪"d.rev"⟪"d.e"⟫⟫ᵣ

/-- The flow `b.f` is taken from the residual capacities of its arcs and given to those of the
reverse arcs. -/
def updateArcs : Program :=
  .forLt "d.i" "d.m" ("d.r"⟦"d.i"⟧ ≔ᵣ "d.r"⟪"d.i"⟫ᵣ -ᵣ "b.f"⟪"d.i"⟫ᵣ ;;
    "d.r"⟦"d.rev"⟪"d.i"⟫⟧ ≔ᵣ "d.r"⟪"d.rev"⟪"d.i"⟫⟫ᵣ +ᵣ "b.f"⟪"d.i"⟫ᵣ)

/-- A phase: a blocking flow of the layered network, the next residual network, and its levels. -/
def phase (B : Program) : Program :=
  B ;; updateArcs ;; search "d.s" forwardCapacity

/-- The nodes with the level `d.n` get the mark `1`, and the other ones `0`. -/
def markNodes : Program :=
  .forLt "d.i" "d.n" (.cond ("d.lv"⟪"d.i"⟫ =ₙ "d.n") ("S"⟦"d.i"⟧ ≔ 𝟏) ("S"⟦"d.i"⟧ ≔ 𝟎))

/-- The program for a minimum cut: phases with the program `B` as long as the source reaches the
sink, and then the search from the sink, which finds the nodes that do not reach it. -/
def minimumCut (B : Program) : Program :=
  build ;; search "d.s" forwardCapacity ;; .loop ("d.lv"⟪"d.t"⟫ <ₙ "d.n") (phase B) ;;
    search "d.t" backwardCapacity ;; markNodes

/-- The program uses only additions, subtractions and comparisons of real numbers, if `B` does. -/
theorem minimumCut_isAdditive (h : B.IsAdditive) : (minimumCut B).IsAdditive := by
  simp [minimumCut, build, addArc, search, scanNode, visit, forwardCapacity, backwardCapacity,
    phase, updateArcs, markNodes, Program.forLt, Program.IsAdditive, RealExpr.IsAdditive, h]

/-! ### The names -/

/-- The names of the phases are not those of the program for a blocking flow. -/
theorem notMem_named (x : String) : "d." ++ x ∉ named "b." := by
  rintro ⟨y, hy⟩
  have := congrArg String.toList hy
  simp at this

/-- A specification, with what a program that assigns only the names of a set does not change. -/
theorem Within.agreeOff {P : Program} {t : ℕ} {Q : Memory → Prop} {S : Set String}
    (h : Within P s t Q) (hP : P.WritesIn S) : Within P s t fun s' => Q s' ∧ AgreeOff S s s' := by
  obtain ⟨t', q, s', hr, ht, hs⟩ := h
  exact ⟨t', q, s', hr, ht, hs, hP.agreeOff hr⟩

/-- A program for a blocking flow changes nothing of the residual network. -/
theorem HoldsResidual.agreeOff (h : HoldsResidual s R) (hs : AgreeOff (named "b.") s s') :
    HoldsResidual s' R where
  nodes := (hs.nat _ (notMem_named "n")).trans h.nodes
  arcs := (hs.nat _ (notMem_named "m")).trans h.arcs
  source := (hs.nat _ (notMem_named "s")).trans h.source
  sink := (hs.nat _ (notMem_named "t")).trans h.sink
  tail := hs.natArray _ (notMem_named "u") ▸ h.tail
  head := hs.natArray _ (notMem_named "v") ▸ h.head
  rev := hs.natArray _ (notMem_named "rev") ▸ h.rev
  r := hs.realArray _ (notMem_named "r") ▸ h.r
  lists := by
    rw [hs.natArray "d.next" (notMem_named "next"), hs.natArray "d.first" (notMem_named "first")]
    exact h.lists

/-! ### The parts of the program -/

/-- The entry `a` of the residual capacities in the turn `j` of `updateArcs`. -/
private noncomputable def updated (R : Residual) (f : ℕ → ℝ) (j a : ℕ) : ℝ :=
  R.r a - (if a < j then f a else 0) + if R.rev a < j then f (R.rev a) else 0

/-- The turn `j` of `updateArcs` changes the entries of the arc `j` and of its reverse arc. -/
private theorem updated_succ (hR : R.Valid) (f : ℕ → ℝ) {j a : ℕ} (hj : j < R.A) (ha : a < R.A) :
    updated R f (j + 1) a = if a = j then updated R f j a - f j else
      if a = R.rev j then updated R f j a + f j else updated R f j a := by
  have hne : ∀ b < R.A, R.rev b ≠ b := fun b hb h =>
    hR.tail_ne_head b hb ((congrArg R.tail h).symm.trans (hR.tail_rev b hb))
  have hiff : R.rev a = j ↔ a = R.rev j :=
    ⟨fun h => by rw [← h, hR.rev_rev a ha], fun h => by rw [h, hR.rev_rev j hj]⟩
  unfold updated
  by_cases h₁ : a = j
  · subst h₁
    have h₂ : R.rev a < a + 1 ↔ R.rev a < a := by
      have := hne a ha
      omega
    simp only [h₂, Nat.lt_succ_self, lt_irrefl, reduceIte]
    ring
  · have h₂ : a < j + 1 ↔ a < j := by omega
    by_cases h₃ : a = R.rev j
    · subst h₃
      simp only [h₁, h₂, hR.rev_rev j hj, Nat.lt_succ_self, lt_irrefl, reduceIte]
      ring
    · have h₄ : R.rev a < j + 1 ↔ R.rev a < j := by
        have := mt hiff.1 h₃
        omega
      simp only [h₁, h₂, h₃, h₄, reduceIte]

/-- `updateArcs` makes the residual network after the flow in `b.f`, in time `O(A)`. -/
theorem updateArcs_within (hR : R.Valid) (hs : HoldsResidual s R) :
    Within updateArcs s (4 * R.A + 2) fun s' =>
      HoldsResidual s' (R.augment (s.realArray "b.f")) := by
  apply Within.of_wp
  refine (Within.forLt (i := "d.i") (n := "d.m") (N := R.A) (c := 2) (fun j t =>
    t.natArray "d.rev" = s.natArray "d.rev" ∧ t.realArray "b.f" = s.realArray "b.f" ∧
      ∀ a < R.A, t.realArray "d.r" a = updated R (s.realArray "b.f") j a)
    (by simp) hs.arcs ⟨by simp, by simp, fun a ha => ?_⟩ ?_).wp (by omega) ?_
  · simp [updated, hs.r a ha]
  · rintro j t hj hij hn ⟨h₁, h₂, h₃⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setRealArray, NatExpr.eval, RealExpr.eval, hij, h₁, h₂, hs.rev j hj,
      Memory.nat_setRealArray, Memory.natArray_setRealArray, Memory.realArray_setRealArray,
      reduceIte, String.reduceEq]
    refine ⟨by omega, by omega, by simp, by simp [hn], by simp [h₁], by simp [h₂],
      fun a ha => ?_⟩
    have hne : R.rev j ≠ j := fun h =>
      hR.tail_ne_head j hj ((congrArg R.tail h).symm.trans (hR.tail_rev j hj))
    rw [updated_succ hR _ hj ha]
    simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, reduceIte,
      Function.update_apply]
    by_cases h₄ : a = R.rev j
    · simp only [h₄, hne, h₃ _ (hR.rev_lt j hj), reduceIte]
    · by_cases h₅ : a = j
      · subst h₅
        simp only [h₄, h₃ _ ha, reduceIte]
      · simp only [h₄, h₅, h₃ _ ha, reduceIte]
  · rintro s' k' ⟨⟨h₁, h₂, h₃⟩, -, -⟩ hf -
    have w₁ : ∀ x ∉ ["d.i"], s'.nat x = s.nat x := fun x hx =>
      hf.nat x (by simpa [Program.forLt, Program.natWrites] using hx)
    have w₂ : ∀ x, s'.natArray x = s.natArray x := fun x => hf.natArray x List.not_mem_nil
    refine ⟨(w₁ _ (by simp)).trans hs.nodes, (w₁ _ (by simp)).trans hs.arcs,
      (w₁ _ (by simp)).trans hs.source, (w₁ _ (by simp)).trans hs.sink, ?_, ?_, ?_, ?_, ?_⟩
    · rw [w₂]
      exact hs.tail
    · rw [w₂]
      exact hs.head
    · rw [w₂]
      exact hs.rev
    · intro a ha
      have ha' : a < R.A := ha
      rw [h₃ a ha]
      simp only [updated, ha', hR.rev_lt a ha, reduceIte, Residual.augment]
    · rw [w₂, w₂]
      exact hs.lists

/-- The residual network is an input of the search from the source. -/
theorem HoldsResidual.searchInput (h : HoldsResidual s R) : SearchInput forwardCapacity s R where
  nodes := h.nodes
  head := h.head
  weight s' hr _ he := by
    simp only [forwardCapacity, RealExpr.eval, NatExpr.eval, hr]
    exact h.r _ he
  lists := h.lists

/-- The residual network with its arcs reversed is an input of the search from the sink. -/
theorem HoldsResidual.searchInput_back (hR : R.Valid) (h : HoldsResidual s R) :
    SearchInput backwardCapacity s R.back where
  nodes := h.nodes
  head := h.head
  weight s' hr hrev he := by
    simp only [backwardCapacity, RealExpr.eval, NatExpr.eval, hr, hrev]
    rw [h.rev _ he]
    exact h.r _ (hR.rev_lt _ he)
  lists := h.lists

/-- The search changes nothing of the residual network. -/
theorem HoldsResidual.of_search {start : String} {w : RealExpr} (h : HoldsResidual s R)
    (hf : Frame (search start w) s s') : HoldsResidual s' R := by
  have w₁ : ∀ x ∉ ["d.i", "d.c", "d.j", "d.x", "d.a", "d.e", "d.y"], s'.nat x = s.nat x := by
    intro x hx
    refine hf.nat x ?_
    simp only [search, Program.forLt, Program.natWrites, scanNode_natWrites, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, false_or, not_or] at hx ⊢
    tauto
  have w₂ : ∀ x ∉ ["d.lv", "d.q"], s'.natArray x = s.natArray x := by
    intro x hx
    refine hf.natArray x ?_
    simp only [search, Program.forLt, Program.natArrayWrites, scanNode_natArrayWrites,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, not_or] at hx ⊢
    tauto
  have w₃ : ∀ x, s'.realArray x = s.realArray x := fun x => hf.realArray x List.not_mem_nil
  refine ⟨(w₁ _ (by simp)).trans h.nodes, (w₁ _ (by simp)).trans h.arcs,
    (w₁ _ (by simp)).trans h.source, (w₁ _ (by simp)).trans h.sink, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w₂ _ (by simp)]
    exact h.tail
  · rw [w₂ _ (by simp)]
    exact h.head
  · rw [w₂ _ (by simp)]
    exact h.rev
  · rw [w₃]
    exact h.r
  · rw [w₂ _ (by simp), w₂ _ (by simp)]
    exact h.lists

/-- `markNodes` marks the nodes with the level `d.n`. -/
theorem markNodes_within {k : ℕ} (hk : s.nat "d.n" = k) :
    Within markNodes s (4 * k + 2) fun s' =>
      s'.marked k = {i : Fin k | s.natArray "d.lv" i = k} := by
  refine (Within.forLt (i := "d.i") (N := k) (c := 2) (fun j t =>
    t.natArray "d.lv" = s.natArray "d.lv" ∧ ∀ x < j, t.natArray "S" x = 1 ↔
      s.natArray "d.lv" x = k) (by simp) hk (by simp) ?_).mono (by omega) ?_
  · rintro j t hj hij hn ⟨h₁, h₂⟩
    apply Within.of_wp
    simp only [wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, hij, hn, h₁]
    refine ⟨by omega, fun hb => ⟨by omega, by simp [hij], by simp [hn], by simp [h₁],
      fun x hx => ?_⟩, fun hb => ⟨by omega, by simp [hij], by simp [hn], by simp [h₁],
        fun x hx => ?_⟩⟩ <;>
      simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, reduceIte,
        Function.update_apply] <;>
      split_ifs with h
    · simp [h, hb]
    · exact h₂ x (by omega)
    · simp [h, hb]
    · exact h₂ x (by omega)
  · rintro s' ⟨⟨-, h⟩, -, -⟩
    ext i
    exact h i i.isLt

/-! ### The phases -/

/-- What the memory holds between the phases that start from the residual network `R₀`: a residual
network `R` on the same arcs, its levels, and residual capacities that come from a flow, since they
are those of `R₀` minus the value `v` of the flow, for each cut. -/
structure PhaseState (R₀ : Residual) (s : Memory) (R : Residual) : Prop where
  k : R.k = R₀.k
  A : R.A = R₀.A
  source : R.source = R₀.source
  sink : R.sink = R₀.sink
  valid : R.Valid
  holds : HoldsResidual s R
  isLevel : R.IsLevel (s.natArray "d.lv")
  isClosed : R.IsClosed (s.natArray "d.lv")
  levels : HoldsLevels s R (s.natArray "d.lv")
  cap : ∃ v, ∀ S, R₀.source ∈ S → R₀.sink ∉ S → R.cap S = R₀.cap S - v

/-- A phase takes the state between the phases to another one, where the sink is farther from the
source. -/
theorem phase_within (hB : FindsBlockingFlow B T) (h : PhaseState R₀ s R)
    (hlt : s.natArray "d.lv" R.sink < R.k) :
    Within (phase B) s (T R.k R.A + (4 * R.A + 2 + (9 * R.A + 8 * R.k + 7))) fun s' =>
      ∃ R', PhaseState R₀ s' R' ∧
        s.natArray "d.lv" R.sink < s'.natArray "d.lv" R'.sink := by
  refine (Within.agreeOff (hB.spec R _ s h.valid h.isLevel hlt h.holds h.levels) hB.writes).seq
    fun s₁ hs₁ _ => ?_
  obtain ⟨hf, hoff⟩ := hs₁
  have h₁ := h.holds.agreeOff hoff
  refine (updateArcs_within h.valid h₁).seq fun s₂ h₂ _ => ?_
  have hR' := h.valid.augment hf
  refine (search_within hR' h₂.searchInput h₂.source (by simp)).frame.mono le_rfl ?_
  rintro s₃ ⟨⟨h₃, h₄, h₅⟩, hfr⟩
  refine ⟨R.augment (s₁.realArray "b.f"),
    ⟨h.k, h.A, h.source, h.sink, hR', h₂.of_search hfr, h₃, h₄, h₅, ?_⟩,
    hf.level_sink_lt h.valid h.isLevel hlt h₃⟩
  obtain ⟨v, hv⟩ := h.cap
  refine ⟨v + R.value (s₁.realArray "b.f"), fun S hs ht => ?_⟩
  rw [Residual.cap_augment h.valid hf (h.source ▸ hs) (h.sink ▸ ht), hv S hs ht]
  ring

/-- The phases reach a residual network where the source does not reach the sink. There are fewer
than `k` of them, since the distance from the source to the sink increases and is less than `k`. -/
theorem phases_within (hB : FindsBlockingFlow B T) (h : PhaseState R₀ s R) :
    Within (.loop ("d.lv"⟪"d.t"⟫ <ₙ "d.n") (phase B)) s
      ((T R₀.k R₀.A + 13 * R₀.A + 8 * R₀.k + 10) * R₀.k + 1) fun s' =>
        ∃ R', PhaseState R₀ s' R' ∧ R'.k ≤ s'.natArray "d.lv" R'.sink := by
  apply Within.of_wp
  obtain ⟨P, hP⟩ : ∃ P, P = T R₀.k R₀.A + 13 * R₀.A + 8 * R₀.k + 10 := ⟨_, rfl⟩
  rw [← hP]
  refine wp_loop (fun t c => ∃ R', PhaseState R₀ t R' ∧
    P * (R₀.k - t.natArray "d.lv" R'.sink) + 1 ≤ c) ⟨R, h, ?_⟩ ?_
  · exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · rintro t c ⟨R', h', hc⟩
    refine ⟨by omega, fun hb => ?_, fun hb => ⟨R', h', ?_⟩⟩
    · have hb : t.natArray "d.lv" R'.sink < R'.k := by
        simpa [h'.holds.sink, h'.holds.nodes] using hb
      have hk := h'.k
      have hA := h'.A
      obtain ⟨d, hd⟩ : ∃ d, R₀.k - t.natArray "d.lv" R'.sink = d + 1 :=
        ⟨R₀.k - t.natArray "d.lv" R'.sink - 1, by omega⟩
      rw [hd, Nat.mul_succ] at hc
      refine (phase_within hB h' hb).wp ?_ ?_
      · rw [hk, hA]
        omega
      · rintro t' c' ⟨R'', h'', hlt⟩ - hc'
        refine ⟨R'', h'', ?_⟩
        have := Nat.mul_le_mul_left P (show R₀.k - t'.natArray "d.lv" R''.sink ≤ d by omega)
        rw [hk, hA] at hc'
        omega
    · simpa [h'.holds.sink, h'.holds.nodes] using hb

/-! ### The minimum cut -/

/-- In a residual network of the network `𝒩` where the source does not reach the sink, the nodes
that do not reach the sink are the maximal set `S` of a minimum cut. -/
theorem maximal_isMinimumCut {k : ℕ} {𝒩 : Network (Fin k)} (hk : R.k = k)
    (hR : R.Valid) (hsource : R.source = 𝒩.source) (hsink : R.sink = 𝒩.sink) {v : ℝ}
    (hv : ∀ S, 𝒩.IsCut S → R.cap (Fin.val '' S) = 𝒩.cutCapacity S - v) {lv lv' : ℕ → ℕ}
    (hs : lv R.source = 0) (hc : R.IsClosed lv) (ht : R.k ≤ lv R.sink)
    (hlv' : R.back.IsLevel lv') (hc' : R.back.IsClosed lv') :
    Maximal 𝒩.IsMinimumCut {i : Fin k | lv' i = k} := by
  subst hk
  have hmem (S : Set (Fin R.k)) (i : Fin R.k) : (i : ℕ) ∈ Fin.val '' S ↔ i ∈ S :=
    Fin.val_injective.mem_set_image
  have hle : ∀ x < R.k, lv' x ≤ R.k := hlv'.le
  have hS : ∀ x < R.k, x ∈ Fin.val '' {i : Fin R.k | lv' i = R.k} ↔ R.k ≤ lv' x := by
    intro x hx
    have := hmem {i : Fin R.k | lv' i = R.k} ⟨x, hx⟩
    rw [Set.mem_ofPred_eq] at this
    refine this.trans ⟨fun h => h.symm.le, fun h => (hle x hx).antisymm h⟩
  have hcap := Residual.cap_eq_zero_of_back hR hc' hS
  -- the nodes that the source reaches do not reach the sink
  have hs' : R.k ≤ lv' R.source := by
    refine Residual.le_level_of_cap_eq_zero (S := {x | lv x < R.k}) hR hlv' (not_lt.2 ht) ?_ _
      hR.source_lt ?_
    · exact (Residual.cap_eq_zero_iff hR).2 hc
    · rw [Set.mem_ofPred_eq, hs]
      exact (Nat.zero_le _).trans_lt hR.source_lt
  have hcut : 𝒩.IsCut {i : Fin R.k | lv' i = R.k} := by
    constructor
    · rw [← hmem, ← hsource, hS _ hR.source_lt]
      exact hs'
    · rw [← hmem, ← hsink, hS _ hR.sink_lt]
      have : lv' R.sink = 0 := hlv'.source
      rw [this]
      exact not_le.2 ((Nat.zero_le _).trans_lt hR.source_lt)
  have hval := hv _ hcut
  rw [hcap] at hval
  have hmin : 𝒩.IsMinimumCut {i : Fin R.k | lv' i = R.k} := by
    refine ⟨hcut, fun S' hS' => ?_⟩
    have := hv S' hS'
    have := Residual.cap_nonneg hR (Fin.val '' S')
    linarith
  refine ⟨hmin, fun S' hS' _ i hi => ?_⟩
  have h₁ := hv S' hS'.1
  have h₂ := Residual.cap_nonneg hR (Fin.val '' S')
  have h₃ := hS'.2 _ hcut
  refine (hle i i.isLt).antisymm (Residual.le_level_of_cap_eq_zero hR hlv' ?_ (by linarith) i
    i.isLt ((hmem S' i).2 hi))
  rw [hsink, hmem]
  exact hS'.1.2

/-- The program finds a minimum cut with a maximal `S`. -/
theorem minimumCut_within (hB : FindsBlockingFlow B T) {k : ℕ} {𝒩 : Network (Fin k)}
    (h𝒩 : 𝒩.IsProper) (h : s.HoldsNetwork 𝒩) :
    Within (minimumCut B) s
      (60 * (k * (T k (2 * 𝒩.arcs.ncard) + k + 𝒩.arcs.ncard))) fun s' =>
        Maximal 𝒩.IsMinimumCut (s'.marked k) := by
  obtain ⟨m, hm⟩ : ∃ m, 𝒩.arcs.ncard = m := ⟨_, rfl⟩
  have hn := h.nodes
  have hm' := h.arcs.trans hm
  have hsource := h.source
  have hsink := h.sink
  have hR₀ := initialOf_valid h𝒩 h
  have hcap₀ := cap_initialOf h𝒩 h
  have hk₀ : (initialOf s).k = k := hn
  have hA₀ : (initialOf s).A = 2 * m := by
    rw [← hm']
    rfl
  have hs₀ : (initialOf s).source = 𝒩.source := hsource
  have ht₀ : (initialOf s).sink = 𝒩.sink := hsink
  have hbuild := build_within s
  rw [hn, hm'] at hbuild
  rw [hm]
  clear hn hm' hsource hsink h
  generalize initialOf s = R₀ at *
  refine Within.mono (T := 16 * m + 3 * k + 8 + (9 * (2 * m) + 8 * k + 7 +
    (((T k (2 * m) + 13 * (2 * m) + 8 * k + 10) * k + 1) + (9 * (2 * m) + 8 * k + 7 +
      (4 * k + 2))))) ?_ ?_ fun _ h => h
  · refine hbuild.seq fun s₁ h₁ _ => ?_
    refine (((search_within hR₀ h₁.searchInput h₁.source (by simp)).frame).mono
      (by rw [hk₀, hA₀]) fun _ h => h).seq fun s₂ h₂ _ => ?_
    obtain ⟨⟨h₂, h₃, h₄⟩, hf⟩ := h₂
    have hphase : PhaseState R₀ s₂ R₀ :=
      ⟨rfl, rfl, rfl, rfl, hR₀, h₁.of_search hf, h₂, h₃, h₄, 0, fun _ _ _ => (sub_zero _).symm⟩
    refine ((phases_within hB hphase).mono (by rw [hk₀, hA₀]) fun _ h => h).seq fun s₃ h₅ _ => ?_
    obtain ⟨R, h₅, h₆⟩ := h₅
    have hk : R.k = k := h₅.k.trans hk₀
    have hA : R.A = 2 * m := h₅.A.trans hA₀
    refine (((search_within h₅.valid.back (h₅.holds.searchInput_back h₅.valid) h₅.holds.sink
      (by simp)).frame).mono (le_of_eq ?_) fun _ h => h).seq fun s₄ h₇ _ => ?_
    · change 9 * R.A + 8 * R.k + 7 = _
      rw [hk, hA]
    obtain ⟨⟨h₇, h₈, -⟩, hf'⟩ := h₇
    refine (markNodes_within ((h₅.holds.of_search hf').nodes.trans hk)).mono le_rfl
      fun s₅ h₉ => ?_
    rw [h₉]
    obtain ⟨v, hv⟩ := h₅.cap
    refine maximal_isMinimumCut hk h₅.valid (h₅.source.trans hs₀) (h₅.sink.trans ht₀) (v := v)
      (fun S hS => ?_) h₅.isLevel.source h₅.isClosed h₆ h₇ h₈
    rw [hv _ ?_ ?_, hcap₀]
    · rw [hs₀]
      exact Set.mem_image_of_mem _ hS.1
    · rw [ht₀, Fin.val_injective.mem_set_image]
      exact hS.2
  · have hk : 2 ≤ k := by
      have h₁ := hR₀.source_lt
      have h₂ := hR₀.sink_lt
      have h₃ := hR₀.source_ne_sink
      omega
    have h₁ := Nat.mul_le_mul_right m hk
    have h₂ := Nat.mul_le_mul_right k hk
    have h₃ : k * (T k (2 * m) + k + m) = k * T k (2 * m) + k * k + k * m := by ring
    have h₄ : (T k (2 * m) + 13 * (2 * m) + 8 * k + 10) * k =
        k * T k (2 * m) + 26 * (k * m) + 8 * (k * k) + 10 * k := by ring
    rw [h₃, h₄]
    omega

/-- From a program that finds blocking flows in the time `T`, one that finds a minimum cut with a
maximal `S`. It makes at most as many comparisons as steps. -/
theorem exists_minimumCut_program {B : Program} {T : ℕ → ℕ → ℕ} (hB : FindsBlockingFlow B T)
    (hA : B.IsAdditive) : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
      FindsMaximalMinimumCut Q (fun v e => C * (v * (T v (2 * e) + v + e)))
        (fun v e => C * (v * (T v (2 * e) + v + e))) := by
  refine ⟨minimumCut B, 60, minimumCut_isAdditive hA, fun k 𝒩 h𝒩 s hs => ?_⟩
  obtain ⟨t, q, s', hr, ht, h⟩ := minimumCut_within hB h𝒩 hs
  exact ⟨t, q, s', hr, ht, hr.comparisons_le.trans ht, h⟩

end External.Dinitz1970
