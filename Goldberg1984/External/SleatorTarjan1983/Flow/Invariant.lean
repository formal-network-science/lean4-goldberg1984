module

public import Goldberg1984.External.Dinitz1970.BlockingFlow
public import Goldberg1984.External.SleatorTarjan1983.Flow.Paths

/-! # The search for a blocking flow

The algorithm of Sleator and Tarjan 1983, Section 6, keeps a forest whose edges are arcs of the
layered network: `arc x = a + 1` when the arc `a`, from `x`, is the edge from `x` to its parent, and
`arc x = 0` when `x` is a root. The cost of an edge is the unused capacity of its arc. For the other
arcs, `f` has their flow. The list `rem x` has the arcs out of `x` that are not examined yet, and
`dead x ≠ 0` says that the arcs into `x` are deleted, because no path leads from `x` to the sink any
more. This file has the invariant of these data, and that each step of the algorithm preserves
it. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open External.Dinitz1970

variable {R : Residual} {lv : ℕ → ℕ} {F : Forest} {rem : ℕ → List ℕ} {arc dead : ℕ → ℕ}
  {f g : ℕ → ℝ} {pend l : List ℕ} {x a : ℕ} {c : ℝ}

/-- `f` is a flow of the layered network. -/
structure IsFlow (R : Residual) (lv : ℕ → ℕ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ a < R.A, 0 ≤ f a
  le : ∀ a < R.A, f a ≤ R.r a
  layered : ∀ a < R.A, f a ≠ 0 → R.IsLayered lv a
  conservation : ∀ x < R.k, x ≠ R.source → x ≠ R.sink →
    ∑ a ∈ Finset.range R.A with R.head a = x, f a =
      ∑ a ∈ Finset.range R.A with R.tail a = x, f a

theorem IsFlow.congr (h : IsFlow R lv f) (hfg : ∀ a < R.A, g a = f a) : IsFlow R lv g where
  nonneg a ha := hfg a ha ▸ h.nonneg a ha
  le a ha := hfg a ha ▸ h.le a ha
  layered a ha h0 := h.layered a ha (hfg a ha ▸ h0)
  conservation x hx hs ht := by
    refine Eq.trans ?_ ((h.conservation x hx hs ht).trans ?_)
    · exact Finset.sum_congr rfl fun a ha => hfg a (by simpa using (Finset.mem_filter.1 ha).1)
    · exact Finset.sum_congr rfl fun a ha =>
        (hfg a (by simpa using (Finset.mem_filter.1 ha).1)).symm

/-- The flow of the arc `a`: its capacity without the cost of its edge when it is in the forest, and
the recorded value otherwise. -/
noncomputable def flowOf (R : Residual) (F : Forest) (arc : ℕ → ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  if arc (R.tail a) = a + 1 then R.r a - F.cost (R.tail a) else f a

/-- The invariant of the search. The arcs of the forest into a dead node are the reverses of arcs
in the list `pend`, which is empty but for the time when these arcs are being deleted. -/
structure SearchInv (R : Residual) (lv : ℕ → ℕ) (F : Forest) (rem : ℕ → List ℕ) (arc dead : ℕ → ℕ)
    (f : ℕ → ℝ) (pend : List ℕ) : Prop where
  root : ∀ x < R.k, arc x = 0 → F.parent x = none
  child : ∀ x < R.k, ∀ a, arc x = a + 1 →
    R.IsLayered lv a ∧ R.tail a = x ∧ F.parent x = some (R.head a)
  nodup : ∀ x < R.k, (rem x).Nodup
  mem : ∀ x < R.k, ∀ a ∈ rem x, a < R.A ∧ R.tail a = x ∧ f a = 0 ∧ arc x ≠ a + 1
  of_dead : ∀ x < R.k, dead x ≠ 0 → x ≠ R.sink ∧ rem x = [] ∧ arc x = 0
  live : ∀ a < R.A, arc (R.tail a) = a + 1 → dead (R.head a) = 0 ∨ R.rev a ∈ pend
  examined : ∀ a, R.IsLayered lv a → a ∈ rem (R.tail a) ∨ arc (R.tail a) = a + 1 ∨ f a = R.r a ∨
    dead (R.head a) ≠ 0
  flow : IsFlow R lv (flowOf R F arc f)

namespace SearchInv

variable (hR : R.Valid) (h : SearchInv R lv F rem arc dead f pend)

/-- The search begins without edges and with the flow `0`. -/
theorem start (hR : R.Valid) (hF : ∀ x, F.parent x = none) (harc : ∀ x < R.k, arc x = 0)
    (hdead : ∀ x < R.k, dead x = 0) (hf : ∀ a < R.A, f a = 0) (hrem : ∀ x < R.k, (rem x).Nodup ∧
      ∀ a, a ∈ rem x ↔ a < R.A ∧ R.tail a = x) : SearchInv R lv F rem arc dead f [] where
  root x _ _ := hF x
  child x hx a ha := by simp [harc x hx] at ha
  nodup x hx := (hrem x hx).1
  mem x hx a ha := by
    obtain ⟨h1, h2⟩ := ((hrem x hx).2 a).1 ha
    exact ⟨h1, h2, hf a h1, by simp [harc x hx]⟩
  of_dead x hx h0 := absurd (hdead x hx) h0
  live a ha _ := .inl (hdead _ (hR.head_lt a ha))
  examined a ha := .inl (((hrem _ (hR.tail_lt a ha.1)).2 a).2 ⟨ha.1, rfl⟩)
  flow := by
    have h0 : ∀ a < R.A, flowOf R F arc f a = 0 := fun a ha => by
      rw [flowOf, harc _ (hR.tail_lt a ha), ite_eq_right (Nat.succ_ne_zero a).symm, hf a ha]
    refine IsFlow.congr (f := fun _ => 0) ⟨fun _ _ => le_rfl, fun a ha => hR.r_nonneg a ha,
      fun _ _ h => absurd rfl h, fun _ _ _ _ => ?_⟩ h0
    simp only [Finset.sum_const_zero]

include h in
/-- The edges of the forest lead from a level to the next one. -/
theorem level (hF : F.IsForest R.k) (x w : ℕ) (hw : F.parent x = some w) : lv w = lv x + 1 := by
  have hx := (hF.lt _ _ hw).1
  rcases h0 : arc x with - | a
  · rw [h.root x hx h0] at hw
    cases hw
  · obtain ⟨h1, h2, h3⟩ := h.child x hx a h0
    rw [h3, Option.some.injEq] at hw
    rw [← hw, ← h2]
    exact h1.2.2.1

include h in
/-- The parent of a node in the forest is not dead. -/
theorem dead_parent (hF : F.IsForest R.k) (hp : pend = []) {x w : ℕ}
    (hw : F.parent x = some w) : dead w = 0 := by
  have hx := (hF.lt _ _ hw).1
  rcases h0 : arc x with - | a
  · rw [h.root x hx h0] at hw
    cases hw
  · obtain ⟨h1, h2, h3⟩ := h.child x hx a h0
    rw [h3, Option.some.injEq] at hw
    rw [← hw]
    simpa [hp] using h.live a h1.1 (by rw [h2, h0])

include h in
theorem parent_ne_none_iff (hx : x < R.k) : F.parent x ≠ none ↔ arc x ≠ 0 := by
  rcases h0 : arc x with - | a
  · simp [h.root x hx h0]
  · simp [(h.child x hx a h0).2.2]

include h in
/-- The costs of the edges are not negative. -/
theorem cost_nonneg (hx : x < R.k) (hp : F.parent x ≠ none) : 0 ≤ F.cost x := by
  rcases h0 : arc x with - | a
  · exact absurd (h.root x hx h0) hp
  · obtain ⟨h1, h2, -⟩ := h.child x hx a h0
    have := h.flow.le a h1.1
    rw [flowOf, h2, ite_eq_left h0] at this
    linarith

include h in
/-- An arc that is not in the layered network, or whose end is dead, is left. -/
theorem skip (hx : x < R.k) (hrem : rem x = a :: l)
    (ha : ¬ R.IsLayered lv a ∨ dead (R.head a) ≠ 0) :
    SearchInv R lv F (Function.update rem x l) arc dead f pend where
  root := h.root
  child := h.child
  nodup y hy := by
    have := h.nodup y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hrem] at this
      rw [Function.update_self]
      exact this.of_cons
    · rwa [Function.update_of_ne hyx]
  mem y hy b hb := by
    by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self] at hb
      exact h.mem y hy b (hrem ▸ List.mem_cons_of_mem _ hb)
    · rw [Function.update_of_ne hyx] at hb
      exact h.mem y hy b hb
  of_dead y hy h0 := by
    obtain ⟨h1, h2, h3⟩ := h.of_dead y hy h0
    by_cases hyx : y = x
    · subst hyx
      rw [hrem] at h2
      cases h2
    · exact ⟨h1, by rwa [Function.update_of_ne hyx], h3⟩
  live := h.live
  examined b hb := by
    rcases h.examined b hb with h1 | h1
    · by_cases hbx : R.tail b = x
      · rw [hbx, hrem, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact .inr (.inr (.inr (ha.resolve_left fun h' => h' hb)))
        · exact .inl (by rwa [hbx, Function.update_self])
      · exact .inl (by rwa [Function.update_of_ne hbx])
    · exact .inr h1
  flow := h.flow

include h in
/-- The step that extends the path from the source by the arc `a` from its end `x`. -/
theorem link (hx : x < R.k) (hrem : rem x = a :: l) (hroot : arc x = 0) (ha : R.IsLayered lv a)
    (hd : dead (R.head a) = 0) :
    SearchInv R lv (F.link x (R.head a) (R.r a)) (Function.update rem x l)
      (Function.update arc x (a + 1)) dead f pend := by
  obtain ⟨haA, hax, hfa, -⟩ := h.mem x hx a (hrem ▸ List.mem_cons_self)
  have hnd := h.nodup x hx
  rw [hrem, List.nodup_cons] at hnd
  refine ⟨fun y hy h0 => ?_, fun y hy b hb => ?_, fun y hy => ?_, fun y hy b hb => ?_,
    fun y hy h0 => ?_, fun b hb hb' => ?_, fun b hb => ?_, h.flow.congr fun b hb => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp at h0
    · rw [Function.update_of_ne hyx] at h0
      simpa [Forest.link, Function.update_of_ne hyx] using h.root y hy h0
  · by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self, Nat.succ_inj] at hb
      subst hb
      exact ⟨ha, hax, by simp [Forest.link]⟩
    · rw [Function.update_of_ne hyx] at hb
      simpa [Forest.link, Function.update_of_ne hyx] using h.child y hy b hb
  · by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self]
      exact hnd.2
    · rw [Function.update_of_ne hyx]
      exact h.nodup y hy
  · by_cases hyx : y = x
    · subst hyx
      rw [Function.update_self] at hb
      obtain ⟨h1, h2, h3, -⟩ := h.mem y hy b (hrem ▸ List.mem_cons_of_mem _ hb)
      refine ⟨h1, h2, h3, ?_⟩
      rw [Function.update_self]
      intro hab
      rw [Nat.succ_inj] at hab
      exact hnd.1 (hab ▸ hb)
    · rw [Function.update_of_ne hyx] at hb ⊢
      exact h.mem y hy b hb
  · obtain ⟨h1, h2, h3⟩ := h.of_dead y hy h0
    by_cases hyx : y = x
    · subst hyx
      rw [hrem] at h2
      cases h2
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      exact ⟨h1, h2, h3⟩
  · by_cases hbx : R.tail b = x
    · rw [hbx, Function.update_self, Nat.succ_inj] at hb'
      subst hb'
      exact .inl hd
    · rw [Function.update_of_ne hbx] at hb'
      exact h.live b hb hb'
  · by_cases hbx : R.tail b = x
    · rw [hbx, Function.update_self, Function.update_self, Nat.succ_inj]
      have := h.examined b hb
      rw [hbx, hrem, hroot, List.mem_cons] at this
      rcases this with (rfl | h1) | h1 | h1
      · exact .inr (.inl rfl)
      · exact .inl h1
      · simp at h1
      · exact .inr (.inr h1)
    · rw [Function.update_of_ne hbx, Function.update_of_ne hbx]
      exact h.examined b hb
  · by_cases hbx : R.tail b = x
    · rw [flowOf, flowOf, hbx, Function.update_self, hroot, ite_eq_right (Nat.succ_ne_zero b).symm]
      split_ifs with hab
      · obtain rfl := Nat.succ_injective hab
        simp [Forest.link, hfa]
      · rfl
    · simp [flowOf, Forest.link, Function.update_of_ne hbx]

include h in
/-- The edge of the node `x` is deleted, and the flow of its arc `a` recorded: the arc has no unused
capacity, or its end is dead. -/
theorem cut (hx : x < R.k) (ha : arc x = a + 1)
    (hc : F.cost x = 0 ∨ dead (R.head a) ≠ 0) :
    SearchInv R lv (F.cut x) rem (Function.update arc x 0) dead
      (Function.update f a (R.r a - F.cost x)) pend := by
  obtain ⟨haL, hax, hpar⟩ := h.child x hx a ha
  refine ⟨fun y hy h0 => ?_, fun y hy b hb => ?_, h.nodup, fun y hy b hb => ?_, fun y hy h0 => ?_,
    fun b hb hb' => ?_, fun b hb => ?_, h.flow.congr fun b hb => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp [Forest.cut]
    · rw [Function.update_of_ne hyx] at h0
      simpa [Forest.cut, Function.update_of_ne hyx] using h.root y hy h0
  · by_cases hyx : y = x
    · subst hyx
      simp at hb
    · rw [Function.update_of_ne hyx] at hb
      simpa [Forest.cut, Function.update_of_ne hyx] using h.child y hy b hb
  · obtain ⟨h1, h2, h3, h4⟩ := h.mem y hy b hb
    have hba : b ≠ a := by
      rintro rfl
      rw [← h2, hax] at h4
      exact h4 ha
    refine ⟨h1, h2, by rwa [Function.update_of_ne hba], ?_⟩
    by_cases hyx : y = x
    · subst hyx
      simp
    · rwa [Function.update_of_ne hyx]
  · obtain ⟨h1, h2, h3⟩ := h.of_dead y hy h0
    refine ⟨h1, h2, ?_⟩
    by_cases hyx : y = x
    · subst hyx
      simp
    · rwa [Function.update_of_ne hyx]
  · by_cases hbx : R.tail b = x
    · rw [hbx, Function.update_self] at hb'
      simp at hb'
    · rw [Function.update_of_ne hbx] at hb'
      exact h.live b hb hb'
  · by_cases hba : b = a
    · subst hba
      rcases hc with hc | hc
      · exact .inr (.inr (.inl (by simp [hc])))
      · exact .inr (.inr (.inr hc))
    · rw [Function.update_of_ne hba]
      by_cases hbx : R.tail b = x
      · rw [hbx, Function.update_self]
        have := h.examined b hb
        rw [hbx, ha, Nat.succ_inj] at this
        rcases this with h1 | h1 | h1
        · exact .inl h1
        · exact absurd h1.symm hba
        · exact .inr (.inr h1)
      · rw [Function.update_of_ne hbx]
        exact h.examined b hb
  · by_cases hba : b = a
    · subst hba
      simp [flowOf, hax, ha]
    · rw [flowOf, flowOf, Function.update_of_ne hba]
      by_cases hbx : R.tail b = x
      · rw [hbx, Function.update_self, ha, ite_eq_right (Nat.succ_ne_zero b).symm,
          ite_eq_right (fun h' => hba (Nat.succ_injective h').symm)]
      · rw [Function.update_of_ne hbx, Forest.cut]

include h in
/-- A node `x` without arcs left to examine, and which is not the sink, dies. The list `l` has the
arcs out of it. -/
theorem die (hR : R.Valid) (hx : x < R.k) (hxt : x ≠ R.sink) (hrem : rem x = [])
    (hroot : arc x = 0) (hp : pend = []) (hl : ∀ a < R.A, R.tail a = x → a ∈ l) :
    SearchInv R lv F rem arc (Function.update dead x 1) f l where
  root := h.root
  child := h.child
  nodup := h.nodup
  mem := h.mem
  of_dead y hy h0 := by
    by_cases hyx : y = x
    · subst hyx
      exact ⟨hxt, hrem, hroot⟩
    · rw [Function.update_of_ne hyx] at h0
      exact h.of_dead y hy h0
  live b hb hb' := by
    by_cases hbx : R.head b = x
    · exact .inr (hl _ (hR.rev_lt b hb) (by rw [hR.tail_rev b hb, hbx]))
    · rw [Function.update_of_ne hbx]
      exact .inl (by simpa [hp] using h.live b hb hb')
  examined b hb := by
    by_cases hbx : R.head b = x
    · exact .inr (.inr (.inr (by simp [hbx])))
    · rw [Function.update_of_ne hbx]
      exact h.examined b hb
  flow := h.flow

include hR h in
/-- The first of the arcs to delete is not an edge of the forest. -/
theorem pend_tail (ha : a < R.A) (hp : pend = a :: l) (h0 : arc (R.head a) ≠ R.rev a + 1) :
    SearchInv R lv F rem arc dead f l :=
  { h with
    live := fun b hb hb' => by
      rcases h.live b hb hb' with h1 | h1
      · exact .inl h1
      · rw [hp, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · refine absurd ?_ h0
          rwa [hR.head_rev b hb, hR.rev_rev b hb]
        · exact .inr h1 }

/-- The flow after the step that sends `c` through the path `l`. -/
private theorem flowOf_add :
    flowOf R (F.add l (-c)) arc f a =
      flowOf R F arc f a + if arc (R.tail a) = a + 1 ∧ R.tail a ∈ l.dropLast then c else 0 := by
  by_cases h1 : arc (R.tail a) = a + 1
  · by_cases h2 : R.tail a ∈ l.dropLast
    · simp only [flowOf, h1, ite_true, Forest.add, h2, and_self]
      ring
    · simp [flowOf, h1, Forest.add, h2]
  · simp [flowOf, h1]

include hR h in
/-- The step that sends `c` through the path from the source to the sink, where `c` is at most the
unused capacity of its arcs. -/
theorem augment (hF : F.IsForest R.k) (hl : F.IsPath R.source l) (ht : l.getLast? = some R.sink)
    (hc : 0 ≤ c) (hle : ∀ x ∈ l.dropLast, c ≤ F.cost x) :
    SearchInv R lv (F.add l (-c)) rem arc dead f pend := by
  have hlt : ∀ x ∈ l.dropLast, x < R.k := fun x hx =>
    path_lt hl hF hR.source_lt (List.mem_of_mem_dropLast hx)
  have hchild : ∀ x ∈ l.dropLast, arc x ≠ 0 := fun x hx =>
    (h.parent_ne_none_iff (hlt x hx)).1 (path_parent_ne_none hl hx)
  refine ⟨h.root, h.child, h.nodup, h.mem, h.of_dead, h.live, h.examined, ?_⟩
  refine IsFlow.congr (f := fun a => flowOf R F arc f a +
    if arc (R.tail a) = a + 1 ∧ R.tail a ∈ l.dropLast then c else 0) ?_
    fun a _ => flowOf_add
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha h0 => ?_, fun x hx hxs hxt => ?_⟩
  · have := h.flow.nonneg a ha
    split_ifs <;> linarith
  · have := h.flow.le a ha
    split_ifs with h1
    · have h2 := hle _ h1.2
      rw [flowOf, ite_eq_left h1.1]
      linarith
    · linarith
  · by_cases h1 : arc (R.tail a) = a + 1
    · exact (h.child _ (hR.tail_lt a ha) a h1).1
    · simp only [h1, false_and, ite_false, add_zero] at h0
      exact h.flow.layered a ha h0
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h.flow.conservation x hx hxs hxt,
      add_right_inj]
    have hiff := path_mem_tail_iff_mem_dropLast hl ht hxs hxt
    have hout : ∑ a ∈ Finset.range R.A with R.tail a = x,
        (if arc (R.tail a) = a + 1 ∧ R.tail a ∈ l.dropLast then c else 0) =
          if x ∈ l.dropLast then c else 0 := by
      by_cases hxl : x ∈ l.dropLast
      · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hchild x hxl)
        obtain ⟨h1, h2, -⟩ := h.child x hx a ha
        rw [Finset.sum_eq_single a, h2, ite_eq_left ⟨ha, hxl⟩, ite_eq_left hxl]
        · intro b hb hba
          rw [ite_eq_right]
          rintro ⟨h3, -⟩
          rw [(Finset.mem_filter.1 hb).2, ha] at h3
          exact hba (Nat.succ_injective h3).symm
        · intro h3
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1.1, h2⟩) h3
      · rw [ite_eq_right hxl]
        refine Finset.sum_eq_zero fun a ha => ite_eq_right ?_
        rw [(Finset.mem_filter.1 ha).2]
        exact fun h' => hxl h'.2
    have hin : ∑ a ∈ Finset.range R.A with R.head a = x,
        (if arc (R.tail a) = a + 1 ∧ R.tail a ∈ l.dropLast then c else 0) =
          if x ∈ l.tail then c else 0 := by
      by_cases hxl : x ∈ l.tail
      · obtain ⟨y, hy, hyx⟩ := (path_mem_tail_iff hl).1 hxl
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hchild y hy)
        obtain ⟨h1, h2, h3⟩ := h.child y (hlt y hy) a ha
        rw [hyx, Option.some.injEq] at h3
        rw [Finset.sum_eq_single a, h2, ite_eq_left ⟨ha, hy⟩, ite_eq_left hxl]
        · intro b hb hba
          rw [ite_eq_right]
          rintro ⟨h4, h5⟩
          obtain ⟨h6, -, h7⟩ := h.child _ (hlt _ h5) b h4
          rw [(Finset.mem_filter.1 hb).2] at h7
          have h8 := h.level hF _ _ h7
          have h9 := h.level hF _ _ hyx
          have h10 := path_eq_of_level_eq (h.level hF) hl (List.mem_of_mem_dropLast h5)
            (List.mem_of_mem_dropLast hy) (by omega)
          rw [h10, ha] at h4
          exact hba (Nat.succ_injective h4).symm
        · intro h4
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1.1, h3.symm⟩) h4
      · rw [ite_eq_right hxl]
        refine Finset.sum_eq_zero fun a ha => ite_eq_right ?_
        rintro ⟨h4, h5⟩
        obtain ⟨-, -, h7⟩ := h.child _ (hlt _ h5) a h4
        rw [(Finset.mem_filter.1 ha).2] at h7
        exact hxl ((path_mem_tail_iff hl).2 ⟨_, h5, h7⟩)
    rw [hin, hout, if_congr hiff rfl rfl]

include hR h in
/-- When the source has no edge and no arc left to examine, the flow is blocking. -/
theorem isBlockingFlow (hrem : rem R.source = []) (hroot : arc R.source = 0) :
    R.IsBlockingFlow lv (flowOf R F arc f) where
  nonneg := h.flow.nonneg
  le := h.flow.le
  layered := h.flow.layered
  conservation := h.flow.conservation
  blocking := by
    intro hpath
    have key : ∀ y, Relation.ReflTransGen (fun x y => ∃ a, R.IsLayered lv a ∧ R.tail a = x ∧
        R.head a = y ∧ flowOf R F arc f a < R.r a) R.source y →
          y < R.k ∧ rem y = [] ∧ arc y = 0 ∧ y ≠ R.sink := by
      intro y hy
      induction hy with
      | refl => exact ⟨hR.source_lt, hrem, hroot, hR.source_ne_sink⟩
      | tail _ hstep ih =>
        obtain ⟨a, ha, rfl, rfl, hlt⟩ := hstep
        obtain ⟨h1, h2, h3, -⟩ := ih
        have h0 : arc (R.tail a) ≠ a + 1 := by simp [h3]
        rw [flowOf, ite_eq_right h0] at hlt
        have hlt' := hR.head_lt a ha.1
        rcases h.examined a ha with h4 | h4 | h4 | h4
        · rw [h2] at h4
          simp at h4
        · exact absurd h4 h0
        · exact absurd h4 hlt.ne
        · obtain ⟨h5, h6, h7⟩ := h.of_dead _ hlt' h4
          exact ⟨hlt', h6, h7, h5⟩
    exact (key _ hpath).2.2.2 rfl

end SearchInv

end External.SleatorTarjan1983.Flow
