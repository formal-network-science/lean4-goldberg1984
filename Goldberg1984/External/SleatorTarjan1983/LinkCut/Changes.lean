module

public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Operations
public import Goldberg1984.Machine.Loops

/-! # The operations that change the trees

The programs for the initial forest, in which each node is a root, for the addition of an edge, and
for the removal of an edge (Sleator and Tarjan, "Self-adjusting binary search trees", J. ACM 32
(1985), Section 6). -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 Function VTree

variable {k u v w φ : ℕ} {s : Memory} {F : Forest} {T : VTree} {c : ℕ → ℝ} {l : List ℕ}

/-! ### Adding an edge -/

/-- `link(v, w, c)`: both nodes are exposed, and `v`, which is alone in its binary tree, becomes a
middle child of `w`. -/
def linkProg : Program :=
  ("b.y.v" ≔ .succ "b.x.w" ;; exposeProg) ;; exposeArg ;; "b.y.c"⟦"b.y.v"⟧ ≔ᵣ "b.x.c" ;;
    "b.y.p"⟦"b.y.v"⟧ ≔ .succ "b.x.w"

/-- The exposed root of a tree is alone in its binary tree. -/
theorem Exposed.eq_singleton {T₀ : VTree} {P : ℕ → Prop} (h : Exposed k F.up P T₀ T (v + 1))
    (hv : v < k) (hr : F.parent v = none) : T.sq (v + 1) = [v + 1] ∧ T.lf (v + 1) = 0 := by
  obtain ⟨h1, h2⟩ := h.isPath hv
  have h3 := h2.unique (.root hr)
  have h4 : T.sq (T.lf (v + 1)) = [] := by
    have := congrArg List.length h3
    rw [h1] at this
    simpa using this
  refine ⟨by rw [h1, h4]; rfl, ?_⟩
  by_contra h0
  have := h.valid.mem_sq_self h0 (h.valid.lf_le (v + 1) (by omega) (by omega))
  simp [h4] at this

/-- The representation after the root `v + 1` is attached to the root `w + 1`. -/
theorem Models.attach {s' : Memory} {a : ℝ} (h : Models k s F T c) (hv : v < k) (hw : w < k)
    (hvw : v ≠ w) (hs : T.sd (v + 1) = 0) (hpv : T.pr (v + 1) = 0) (hpw : T.pr (w + 1) = 0)
    (hq : T.sq (v + 1) = [v + 1]) (hlf : T.lf (v + 1) = 0) (hrt : T.rt (v + 1) = 0)
    (h1 : ∀ a ∈ ["b.y.l", "b.y.r", "b.y.s", "b.y.m", "b.y.t"], s'.natArray a = s.natArray a)
    (h2 : s'.natArray "b.y.p" = update (s.natArray "b.y.p") (v + 1) (w + 1))
    (h3 : s'.realArray "b.y.c" = update (s.realArray "b.y.c") (v + 1) a)
    (h4 : s'.realArray "b.y.d" = s.realArray "b.y.d") :
    Models k s' (F.link v w a) (T.attach (v + 1) (w + 1)) (update c (v + 1) a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  obtain ⟨e1, e2, e3, e4, e5⟩ := h1
  have hnot : ∀ u, u ≠ 0 → u ≤ k → u ≠ v + 1 → v + 1 ∉ T.sq u := fun u hu huk hne =>
    h.valid.notMem_sq_of_root hu huk hs (Ne.symm hne)
  refine ⟨h.valid.attach (by omega) hv (by omega) hw (by omega) hpv hpw, ?_,
    ⟨⟨e1.trans h.holds.tree.lf, e2.trans h.holds.tree.rt, by rw [h2, h.holds.tree.pr]; rfl,
      e3.trans h.holds.tree.sd⟩, ?_, ?_⟩, ?_⟩
  · intro u hu huk hsu
    by_cases e : u = v + 1
    · subst e
      simp [VTree.attach, hq, Links, Forest.up_link]
    · have h5 := h.represents u hu huk hsu
      simp only [VTree.attach, update_of_ne e]
      refine h5.congr fun b hb => ?_
      rw [Forest.up_link (h.valid.of_mem_sq hu huk hb).1,
        ite_eq_right (ne_of_mem_of_not_mem hb (hnot u hu huk e))]
  · intro u hu huk
    have h5 := h.holds.cost u hu huk
    have h6 := h.valid.side u hu huk
    unfold HoldsCost at h5 ⊢
    rw [h3]
    simp only [VTree.attach, update_apply]
    grind
  · intro u hu huk
    obtain ⟨m1, m2, m3⟩ := h.holds.summary u hu huk
    by_cases e : u = v + 1
    · subst e
      rw [hq] at m1
      have h5 := List.mem_singleton.1 m1.mem
      refine ⟨?_, ?_, ?_⟩
      · rw [e4, h5]
        change IsFirstMin _ (T.sq (v + 1)) _
        rw [hq]
        exact .singleton _ _
      · rw [h4, e4, m2, h5]
        simp
      · rw [e5]
        exact m3
    · have h5 := hnot u hu huk e
      have h6 : s.natArray "b.y.m" u ≠ v + 1 := ne_of_mem_of_not_mem m1.mem h5
      refine ⟨?_, ?_, ?_⟩
      · rw [e4]
        refine m1.congr (a := 0) fun x hx => ?_
        rw [update_of_ne (ne_of_mem_of_not_mem hx h5), add_zero]
      · rw [h4, e4, m2, update_of_ne h6, update_of_ne e]
      · rw [e5]
        exact m3
  · intro x y hxy
    simp only [Forest.link] at hxy ⊢
    by_cases e : x = v
    · subst e
      simp
    · rw [update_of_ne e] at hxy
      rw [update_of_ne (by omega), update_of_ne e]
      exact h.cost x y hxy

theorem linkProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k) (hw : s.nat "b.x.w" < k)
    (hr : F.parent (s.nat "b.x.v") = none) (hl : F.IsPath (s.nat "b.x.w") l)
    (hvl : s.nat "b.x.v" ∉ l) :
    Amortized linkProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' (F.link (s.nat "b.x.v") (s.nat "b.x.w") (s.real "b.x.c")) φ' := by
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  apply Takes.amortized
  refine (expose_takes (P := fun _ => False) hm (by simp) hw (fun _ _ _ _ => .rfl)
    (by simp)).seq ?_
  rintro s₁ t₁ ⟨T₁, hT₁, hm₁, -, hv₁, hw₁, hc₁, ht₁⟩
  -- the nodes outside the tree of `v`
  have hP : T₁.Saturated k fun u => ¬ ∃ l, F.IsPath (u - 1) l ∧ s.nat "b.x.v" ∈ l := by
    refine hT₁.represents.saturated hT₁.valid fun a _ ha => not_congr ?_
    obtain ⟨b, hb, hb'⟩ := Forest.up_of_ne ha
    rw [hb']
    exact Forest.exists_isPath_iff hr hb
  refine (expose_takes (u := s.nat "b.x.v") hm₁ (by simp [hv₁]) hv hP
    (by simpa using ⟨_, .root hr, by simp⟩)).seq ?_
  rintro s₂ t₂ ⟨T₂, hT₂, hm₂, hy₂, -, hw₂, hc₂, ht₂⟩
  obtain ⟨-, -, g1, -, -, -⟩ := hT₂.same (s.nat "b.x.w" + 1) (by omega) hw (by
    rintro ⟨l', h1, h2⟩
    exact hvl (hl.unique h1 ▸ h2))
  have hvw : s.nat "b.x.v" ≠ s.nat "b.x.w" := fun e => hvl (e ▸ hl.self_mem)
  obtain ⟨hq, hlf⟩ := hT₂.eq_singleton hv hr
  have hm₃ := hm₂.attach (a := s.real "b.x.c") hv hw hvw hT₂.root hT₂.parent
    (g1.trans hT₁.parent) hq hlf hT₂.right
    (s' := (s₂.setRealArray "b.y.c" (s.nat "b.x.v" + 1) (s.real "b.x.c")).setNatArray "b.y.p"
      (s.nat "b.x.v" + 1) (s.nat "b.x.w" + 1)) (by simp) (by simp) (by simp) (by simp)
  have hφ := hm₃.valid.potential_attach_le (T := T₂) (by omega) hw
  refine ⟨_, _, _, .seq (.setRealArray ..) (.setNatArray ..),
    494 * (T₂.attach (s.nat "b.x.v" + 1) (s.nat "b.x.w" + 1)).potential k, by omega,
    hF.link hv hw hl hvl, _, update c (s.nat "b.x.v" + 1) (s.real "b.x.c"), ?_, rfl⟩
  convert hm₃ using 1
  simp [Memory.setRealArray, Memory.setNatArray, hy₂, hw₂, hw₁, hc₂, hc₁]

/-! ### Removing an edge -/

/-- The left child of the exposed node `b.y.v` becomes the root of a virtual tree. -/
def cutPointers : Program :=
  "b.y.b" ≔ "b.y.l"⟪"b.y.v"⟫ ;; "b.y.l"⟦"b.y.v"⟧ ≔ 𝟎 ;; "b.y.p"⟦"b.y.b"⟧ ≔ 𝟎 ;;
    "b.y.s"⟦"b.y.b"⟧ ≔ 𝟎 ;;
    "b.y.c"⟦"b.y.b"⟧ ≔ᵣ "b.y.c"⟪"b.y.b"⟫ᵣ +ᵣ "b.y.c"⟪"b.y.v"⟫ᵣ ;; "b.y.u" ≔ "b.y.v"

/-- `cut(v)`: the exposed node `v` is separated from the part of its solid path above it. -/
def cutProg : Program := exposeArg ;; cutPointers ;; pull

/-- The representation after the left child of the exposed node `v + 1` is detached, without the
summary of this node. -/
theorem Exposed.detach {T₀ : VTree} {P : ℕ → Prop} (h : Exposed k F.up P T₀ T (v + 1))
    (hv : v < k) (hp : F.parent v ≠ none) : T.lf (v + 1) ≠ 0 ∧ (T.detach (v + 1)).Valid k ∧
      (T.detach (v + 1)).Represents k (F.cut v).up := by
  have hy0 : v + 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := h.isPath hv
  have h3 := h.represents (v + 1) hy0 hv h.root
  rw [h1, h.parent] at h3
  have hl0 : T.lf (v + 1) ≠ 0 := by
    intro h0
    rw [h0, h.valid.sq_zero] at h3
    exact hp (Forest.up_eq_zero.1 h3.1)
  have hlk := h.valid.lf_le (v + 1) hy0 hv
  have hnot : ∀ u, u ≠ 0 → u ≤ k → u ≠ v + 1 → v + 1 ∉ T.sq u := fun u hu huk hne =>
    h.valid.notMem_sq_of_root hu huk h.root (Ne.symm hne)
  have hlv : T.lf (v + 1) ≠ v + 1 := by
    intro e
    have := h.valid.sz_lf_lt hy0 hv
    rw [e] at this
    exact lt_irrefl _ this
  have hcongr : ∀ u, u ≠ 0 → u ≤ k → u ≠ v + 1 → ∀ p, Links F.up p (T.sq u) →
      Links (F.cut v).up p (T.sq u) := fun u hu huk hne p hL => hL.congr fun b hb => by
    rw [Forest.up_cut (h.valid.of_mem_sq hu huk hb).1,
      ite_eq_right (ne_of_mem_of_not_mem hb (hnot u hu huk hne))]
  refine ⟨hl0, h.valid.detach hy0 hv h.parent hl0, fun u hu huk hsu => ?_⟩
  by_cases e : u = v + 1
  · subst e
    simp [VTree.detach, h.right, h.valid.sq_zero, Links, Forest.up_cut, h.parent, hlv.symm]
  by_cases e' : u = T.lf (v + 1)
  · subst e'
    simp only [VTree.detach, update_self, update_of_ne e]
    refine hcongr _ hu huk e 0 ?_
    cases hq : T.sq (T.lf (v + 1)) using List.reverseRecOn with
    | nil => trivial
    | append_singleton q a =>
      rw [hq, List.append_assoc, List.singleton_append, links_append] at h3
      exact h3.1
  · simp only [VTree.detach, update_of_ne e, update_of_ne e'] at hsu ⊢
    exact hcongr u hu huk e _ (h.represents u hu huk hsu)

theorem cutProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k)
    (hp : F.parent (s.nat "b.x.v") ≠ none) :
    Amortized cutProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' (F.cut (s.nat "b.x.v")) φ' := by
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  apply Takes.amortized
  refine (exposeArg_takes hm hv).seq ?_
  rintro s₁ t₁ ⟨T₁, P, hT₁, hm₁, hv₁, -, -, -, ht₁⟩
  obtain ⟨hl0, hv', hr'⟩ := hT₁.detach hv hp
  have hφ := potential_detach_le (k := k) (T := T₁) (v := s.nat "b.x.v" + 1)
  generalize hy : s.nat "b.x.v" + 1 = y at *
  have hy0 : y ≠ 0 := by omega
  have hyk : y ≤ k := by omega
  have p1 : s₁.natArray "b.y.l" y = T₁.lf y := by rw [hm₁.holds.tree.lf]
  have hc' : ∀ w, w ≠ 0 → w ≤ k → ∀ s' : Memory,
      s'.realArray "b.y.c" = update (s₁.realArray "b.y.c") (T₁.lf y)
        (s₁.realArray "b.y.c" (T₁.lf y) + s₁.realArray "b.y.c" y) →
      HoldsCost s' (T₁.detach y) c w := by
    intro w hw hwk s' he
    have h3 := hm₁.holds.cost w hw hwk
    have h4 := hm₁.holds.cost y hy0 hyk
    have h5 := hm₁.valid.lf y hy0 hyk hl0
    have h6 := hT₁.root
    unfold HoldsCost at h3 h4 ⊢
    rw [he]
    simp only [VTree.detach, update_apply]
    grind
  have hW : Within (cutPointers ;; pull) s₁ 20 fun s' => Holds k s' (T₁.detach y) c := by
    apply Within.of_wp
    rw [wp_seq]
    simp only [cutPointers, wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine (pull_within (T := T₁.detach y) (c := c) (u := y) hv' (by simp [hv₁]) hy0 hyk
      ⟨by simp [VTree.detach, hm₁.holds.tree.lf, hv₁],
        by simp [VTree.detach, hm₁.holds.tree.rt],
        by simp [VTree.detach, hm₁.holds.tree.pr, hv₁, p1],
        by simp [VTree.detach, hm₁.holds.tree.sd, hv₁, p1]⟩
      (fun w hw hwk => hc' w hw hwk _ (by simp [hv₁, p1])) ?_).wp (by omega) ?_
    · intro w hw hwk hpw hsw
      have e1 : w ≠ y := by
        rintro rfl
        have := hv'.sz_lt hw hwk (by rw [hpw]; exact hw)
        rw [hpw] at this
        exact lt_irrefl _ this
      exact (hm₁.holds.summary w hw hwk).congr (by simp [VTree.detach, e1]) (by simp) (by simp)
        (by simp)
    rintro s₂ k₂ ⟨a1, a2⟩ hf -
    have d1 := hf.natArray "b.y.l" (by decide)
    have d2 := hf.natArray "b.y.r" (by decide)
    have d3 := hf.natArray "b.y.p" (by decide)
    have d4 := hf.natArray "b.y.s" (by decide)
    have d5 := hf.realArray "b.y.c" (by decide)
    refine ⟨⟨by rw [d1]; simp [VTree.detach, hm₁.holds.tree.lf, hv₁],
        by rw [d2]; simp [VTree.detach, hm₁.holds.tree.rt],
        by rw [d3]; simp [VTree.detach, hm₁.holds.tree.pr, hv₁, p1],
        by rw [d4]; simp [VTree.detach, hm₁.holds.tree.sd, hv₁, p1]⟩,
      fun w hw hwk => hc' w hw hwk _ (by rw [d5]; simp [hv₁, p1]), fun w hw hwk => ?_⟩
    by_cases e1 : w = y
    · subst e1
      exact a1
    obtain ⟨g1, g2, g3⟩ := a2 w e1
    exact (hm₁.holds.summary w hw hwk).congr (by simp [VTree.detach, e1]) (by rw [g1]; simp)
      (by rw [g2]; simp) (by rw [g3]; simp)
  refine hW.takes.mono ?_
  rintro s₂ t₂ ⟨ht₂, hh₂, -⟩
  refine ⟨_, ?_, hF.cut, T₁.detach y, c, ⟨hv', hr', hh₂, fun x w hx => ?_⟩, rfl⟩
  · omega
  · simp only [Forest.cut, update_apply] at hx
    split_ifs at hx
    exact hm.cost x w hx

/-! ### The initial forest -/

/-- The initial entries for the node `b.y.i + 1`. -/
def initNode : Program :=
  "b.y.l"⟦.succ "b.y.i"⟧ ≔ 𝟎 ;; "b.y.r"⟦.succ "b.y.i"⟧ ≔ 𝟎 ;; "b.y.p"⟦.succ "b.y.i"⟧ ≔ 𝟎 ;;
    "b.y.s"⟦.succ "b.y.i"⟧ ≔ 𝟎 ;; "b.y.c"⟦.succ "b.y.i"⟧ ≔ᵣ .zero ;;
    "b.y.m"⟦.succ "b.y.i"⟧ ≔ .succ "b.y.i" ;; "b.y.d"⟦.succ "b.y.i"⟧ ≔ᵣ .zero ;;
    "b.y.t"⟦.succ "b.y.i"⟧ ≔ .succ "b.y.i"

/-- Each node becomes a root, alone in its binary tree. -/
def initProg : Program :=
  "b.y.l"⟦𝟎⟧ ≔ 𝟎 ;; "b.y.r"⟦𝟎⟧ ≔ 𝟎 ;; Program.forLt "b.y.i" "b.x.k" initNode

/-- The entries of the nodes `1, …, j` are those of single nodes. -/
structure InitInv (j : ℕ) (s : Memory) : Prop where
  lf_zero : s.natArray "b.y.l" 0 = 0
  rt_zero : s.natArray "b.y.r" 0 = 0
  lf : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.l" x = 0
  rt : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.r" x = 0
  pr : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.p" x = 0
  sd : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.s" x = 0
  cost : ∀ x, x ≠ 0 → x ≤ j → s.realArray "b.y.c" x = 0
  min : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.m" x = x
  diff : ∀ x, x ≠ 0 → x ≤ j → s.realArray "b.y.d" x = 0
  top : ∀ x, x ≠ 0 → x ≤ j → s.natArray "b.y.t" x = x

theorem initNode_within {j : ℕ} (h : InitInv j s) (hi : s.nat "b.y.i" = j) :
    Within initNode s 8 fun s' => InitInv (j + 1) s' := by
  apply Within.of_wp
  simp only [initNode, wp_seq, wp_setNatArray, wp_setRealArray]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have key : ∀ x, x ≠ 0 → x ≤ j + 1 → x ≠ j + 1 → x ≤ j := by omega
  constructor
  · simpa [hi] using h.lf_zero
  · simpa [hi] using h.rt_zero
  all_goals
    intro x hx hxj
    by_cases e : x = j + 1
    · subst e
      simp [hi]
  · simpa [hi, e] using h.lf x hx (key x hx hxj e)
  · simpa [hi, e] using h.rt x hx (key x hx hxj e)
  · simpa [hi, e] using h.pr x hx (key x hx hxj e)
  · simpa [hi, e] using h.sd x hx (key x hx hxj e)
  · simpa [hi, e] using h.cost x hx (key x hx hxj e)
  · simpa [hi, e] using h.min x hx (key x hx hxj e)
  · simpa [hi, e] using h.diff x hx (key x hx hxj e)
  · simpa [hi, e] using h.top x hx (key x hx hxj e)

theorem initProg_within : Within initProg s (10 * s.nat "b.x.k" + 4) fun s' =>
    InitInv (s.nat "b.x.k") s' := by
  apply Within.of_wp
  simp only [initProg, wp_seq, wp_setNatArray]
  refine ⟨by omega, by omega, ?_⟩
  refine (Within.forLt (c := 8) (N := s.nat "b.x.k") (fun j s' => InitInv j s') (by decide)
    (by simp) ?_ ?_).wp (by omega) fun s' k' h _ _ => h.1
  · constructor
    · simp
    · simp
    all_goals
      intro x hx hxj
      omega
  · intro j s₁ _ hi hn h
    refine (initNode_within h hi).frame.mono le_rfl ?_
    rintro s₂ ⟨h₂, hf⟩
    refine ⟨(hf.nat "b.y.i" (by decide)).trans hi, (hf.nat "b.x.k" (by decide)).trans hn, ?_⟩
    exact ⟨h₂.lf_zero, h₂.rt_zero, h₂.lf, h₂.rt, h₂.pr, h₂.sd, h₂.cost, h₂.min, h₂.diff, h₂.top⟩

/-- The virtual tree of the initial forest, on the arrays of the memory. -/
def initTree (s : Memory) : VTree where
  lf := s.natArray "b.y.l"
  rt := s.natArray "b.y.r"
  pr := s.natArray "b.y.p"
  sd := s.natArray "b.y.s"
  sz x := if x = 0 then 0 else 1
  sq x := if x = 0 then [] else [x]

theorem InitInv.valid (h : InitInv k s) : (initTree s).Valid k := by
  refine ⟨h.lf_zero, h.rt_zero, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩ <;> intro x hx hk
  · exact (h.lf x hx hk).le.trans (Nat.zero_le _)
  · exact (h.rt x hx hk).le.trans (Nat.zero_le _)
  · exact (h.pr x hx hk).le.trans (Nat.zero_le _)
  · exact fun h0 => absurd (h.lf x hx hk) h0
  · exact fun h0 => absurd (h.rt x hx hk) h0
  · exact .inl (h.sd x hx hk)
  · have : (Finset.Icc 1 k).filter (fun y => (initTree s).pr y = x) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hy he => ?_
      simp only [Finset.mem_Icc] at hy
      have h1 : (initTree s).pr y = 0 := h.pr y (by omega) hy.2
      exact hx (he.symm.trans h1)
    rw [this, Finset.sum_empty]
    simp [initTree, hx]
  · have h1 : (initTree s).lf x = 0 := h.lf x hx hk
    have h2 : (initTree s).rt x = 0 := h.rt x hx hk
    rw [h1, h2]
    simp [initTree, hx]

theorem initTree_potential : (initTree s).potential k = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_Icc] at hx
  have : x ≠ 0 := by omega
  simp [initTree, this]

theorem initProg_spec (s : Memory) :
    Amortized initProg s 0 (10000 * (s.nat "b.x.k" + 1)) fun s' φ' =>
      ∀ F : Forest, (∀ v, F.parent v = none) → Rep (s.nat "b.x.k") s' F φ' := by
  apply Takes.amortized
  refine (initProg_within (s := s)).takes.mono ?_
  rintro s₁ t₁ ⟨ht₁, h, -⟩
  refine ⟨0, by omega, fun F hF => ⟨⟨fun v w hvw => ?_, fun v _ => ⟨_, .root (hF v)⟩⟩,
    initTree s₁, 0, ⟨h.valid, ?_, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩, fun v w hvw => ?_⟩, ?_⟩⟩
  · simp [hF] at hvw
  · intro w hw hwk _
    have h1 : (initTree s₁).pr w = 0 := h.pr w hw hwk
    have h2 : F.up w = 0 := Forest.up_eq_zero.2 (hF _)
    rw [h1]
    simp [initTree, hw, Links, h2]
  · intro w hw hwk
    simp [HoldsCost, h.cost w hw hwk]
  · intro w hw hwk
    refine ⟨?_, by simp [h.diff w hw hwk], by simp [initTree, hw, h.top w hw hwk]⟩
    rw [h.min w hw hwk]
    simpa [initTree, hw] using IsFirstMin.singleton 0 w
  · simp [hF] at hvw
  · rw [initTree_potential]

end External.SleatorTarjan1983
