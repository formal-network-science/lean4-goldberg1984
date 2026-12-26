module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Access
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The solid paths of a virtual tree

The forest is given by the function `f` that takes a node to its parent, and a root to `0`. A
virtual tree represents the forest when the list of the nodes of each binary tree is a path of the
forest, from the top to the bottom, that starts below the parent of the binary tree. This file has
three changes of a virtual tree: `splice` makes the edge above a solid path solid (Sleator and
Tarjan, J. Comput. System Sci. 26 (1983), Section 3, and J. ACM 32 (1985), Section 6), and `attach`
and `detach` add an edge to the forest and remove one. -/

@[expose] public section

namespace External.SleatorTarjan1983.VTree

open Function

/-- The list `l` is a path of the forest `f` from the top to the bottom, below the node `p`. -/
def Links (f : ℕ → ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | p, a :: l => f a = p ∧ Links f a l

/-- The virtual tree represents the forest `f`. -/
def Represents (k : ℕ) (f : ℕ → ℕ) (T : VTree) : Prop :=
  ∀ w, w ≠ 0 → w ≤ k → T.sd w = 0 → Links f (T.pr w) (T.sq w)

variable {f g : ℕ → ℕ} {p a k x v w u n S r : ℕ} {l l' q : List ℕ} {T T' : VTree}

theorem links_append : Links f p (l ++ a :: l') ↔ Links f p (l ++ [a]) ∧ Links f a l' := by
  induction l generalizing p with
  | nil => simp [Links]
  | cons b l ih => simp [Links, ih, and_assoc]

theorem Links.congr (h : Links f p l) (hg : ∀ a ∈ l, g a = f a) : Links g p l := by
  induction l generalizing p with
  | nil => trivial
  | cons a l ih =>
    exact ⟨(hg a List.mem_cons_self).trans h.1, ih h.2 fun b hb => hg b (List.mem_cons_of_mem _ hb)⟩

/-- A set of nodes that is closed under `f` in both directions has all of a path or none of it. -/
theorem Links.iff_of_mem {P : ℕ → Prop} (hP : ∀ a, a ≠ 0 → f a ≠ 0 → (P a ↔ P (f a)))
    (h : Links f p l) (hl : ∀ a ∈ l, a ≠ 0) (hp : p ≠ 0) (hu : u ∈ l) : P u ↔ P p := by
  induction l generalizing p with
  | nil => simp at hu
  | cons a l ih =>
    have ha : P a ↔ P p := by
      have := hP a (hl a List.mem_cons_self) (by rwa [h.1])
      rwa [h.1] at this
    obtain rfl | hu := List.mem_cons.1 hu
    · exact ha
    · exact (ih h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (hl a List.mem_cons_self)
        hu).trans ha

theorem Links.iff_of_mem_of_mem {P : ℕ → Prop} (hP : ∀ a, a ≠ 0 → f a ≠ 0 → (P a ↔ P (f a)))
    (h : Links f p l) (hl : ∀ a ∈ l, a ≠ 0) (hu : u ∈ l) (hw : w ∈ l) : P u ↔ P w := by
  cases l with
  | nil => simp at hu
  | cons a l =>
    have key : ∀ b ∈ a :: l, (P b ↔ P a) := fun b hb => by
      obtain rfl | hb := List.mem_cons.1 hb
      · rfl
      · exact h.2.iff_of_mem hP (fun c hc => hl c (List.mem_cons_of_mem _ hc))
          (hl a List.mem_cons_self) hb
    exact (key u hu).trans (key w hw).symm

theorem Represents.rearranged (h : T.Represents k f) (hr : Rearranged k x T T') :
    T'.Represents k f :=
  hr.roots (Links f) h

/-! ### Unions of virtual trees -/

/-- The set `P` of nodes is a union of virtual trees. -/
def Saturated (k : ℕ) (T : VTree) (P : ℕ → Prop) : Prop :=
  ∀ w, w ≠ 0 → w ≤ k → T.pr w ≠ 0 → (P w ↔ P (T.pr w))

theorem Saturated.closed {P : ℕ → Prop} (h : T.Saturated k P) (hv : T.Valid k) : T.Closed k P :=
  fun w hw hwk hs => h w hw hwk (hv.pr_ne_zero hw hwk hs)

theorem Saturated.rearranged {P : ℕ → Prop} (h : T.Saturated k P) (hv : T.Valid k)
    (hr : Rearranged k x T T') (hx : ¬ P x) : T'.Saturated k P := by
  have h1 := (hr.same P (h.closed hv) hx).1
  have h2 := hr.roots (fun p q => ∀ u ∈ q, p ≠ 0 → (P u ↔ P p)) fun w hw hwk _ u hu hp =>
    (hv.mem_iff_of_mem_sq (h.closed hv) hw hwk hu).trans (h w hw hwk hp)
  intro w hw hwk hp
  by_cases hs : T'.sd w = 0
  · exact h2 w hw hwk hs w (hr.valid.mem_sq_self hw hwk) hp
  · exact h1 w hw hwk hs

/-- Each node is in the binary tree of a root. -/
theorem Valid.exists_mem_sq (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) :
    ∃ r, r ≠ 0 ∧ r ≤ k ∧ T.sd r = 0 ∧ x ∈ T.sq r := by
  refine h.induction_down (P := fun x => ∃ r, r ≠ 0 ∧ r ≤ k ∧ T.sd r = 0 ∧ x ∈ T.sq r)
    (fun x hx hk ih => ?_) hx hk
  by_cases hs : T.sd x = 0
  · exact ⟨x, hx, hk, hs, h.mem_sq_self hx hk⟩
  · obtain ⟨r, hr, hrk, h0, hm⟩ := ih (h.pr_ne_zero hx hk hs)
    exact ⟨r, hr, hrk, h0, (h.mem_sq_iff_pr hr hrk h0 x hx hk hs).2 hm⟩

/-- A union of trees of the forest is a union of virtual trees. -/
theorem Represents.saturated (h : T.Represents k f) (hv : T.Valid k) {P : ℕ → Prop}
    (hP : ∀ a, a ≠ 0 → f a ≠ 0 → (P a ↔ P (f a))) : T.Saturated k P := by
  intro w hw hwk hp
  obtain ⟨r, hr, hrk, h0, hm⟩ := hv.exists_mem_sq hw hwk
  have hn : ∀ a ∈ T.sq r, a ≠ 0 := fun a ha => (hv.of_mem_sq hr hrk ha).1
  by_cases hs : T.sd w = 0
  · exact (h w hw hwk hs).iff_of_mem hP (fun a ha => (hv.of_mem_sq hw hwk ha).1) hp
      (hv.mem_sq_self hw hwk)
  · exact (h r hr hrk h0).iff_of_mem_of_mem hP hn hm ((hv.mem_sq_iff_pr hr hrk h0 w hw hwk hs).1 hm)

theorem SameOn.trans {P : ℕ → Prop} {T'' : VTree} (h : SameOn k P T T') (h' : SameOn k P T' T'') :
    SameOn k P T T'' := by
  intro w hw hwk hPw
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h w hw hwk hPw
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h' w hw hwk hPw
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-! ### Splicing -/

/-- The root `x` of a binary tree gets the right child `a`, a middle child of `x` or `0`, in the
place of its right child, which becomes a middle child. -/
def splice (T : VTree) (x a : ℕ) : VTree where
  lf := T.lf
  rt := update T.rt x a
  pr := T.pr
  sd := update (update T.sd (T.rt x) 0) a 2
  sz := T.sz
  sq := update T.sq x (T.sq (T.lf x) ++ x :: T.sq a)

/-- `a` is a middle child of the root `x` of a binary tree, or `0`. -/
structure CanSplice (k : ℕ) (T : VTree) (x a : ℕ) : Prop where
  ne_zero : x ≠ 0
  le : x ≤ k
  root : T.sd x = 0
  le' : a ≤ k
  root' : a ≠ 0 → T.sd a = 0
  parent : a ≠ 0 → T.pr a = x

theorem CanSplice.ne (h : CanSplice k T x a) (hv : T.Valid k) : a ≠ x := by
  rintro rfl
  have h1 := hv.sz_lt h.ne_zero h.le
  rw [h.parent h.ne_zero] at h1
  exact absurd (h1 h.ne_zero) (lt_irrefl _)

theorem Valid.splice (hv : T.Valid k) (h : CanSplice k T x a) : (T.splice x a).Valid k := by
  have hax := h.ne hv
  obtain ⟨hx, hk, hs, hak, ha0, hap⟩ := h
  have hrx := hv.rt x hx hk
  refine ⟨hv.lf_zero, ?_, hv.lf_le, ?_, hv.pr_le, ?_, ?_, ?_, hv.sz_zero, hv.sz, ?_, ?_⟩
  · simpa [VTree.splice, hx.symm] using hv.rt_zero
  · intro w hw hwk
    have := hv.rt_le w hw hwk
    simp only [VTree.splice, update_apply]
    split_ifs <;> omega
  · intro w hw hwk h0
    have := hv.lf w hw hwk h0
    simp only [VTree.splice, update_apply] at h0 ⊢
    grind
  · intro w hw hwk h0
    have := hv.rt w hw hwk
    simp only [VTree.splice, update_apply] at h0 ⊢
    grind
  · intro w hw hwk
    have := hv.side w hw hwk
    simp only [VTree.splice, update_apply]
    grind
  · simpa [VTree.splice, hx.symm] using hv.sq_zero
  · intro w hw hwk
    have h1 := hv.sq w hw hwk
    have h2 := hv.lf w hw hwk
    have h3 := hv.rt w hw hwk
    simp only [VTree.splice, update_apply]
    grind

theorem Represents.splice (hr : T.Represents k f) (hv : T.Valid k) (h : CanSplice k T x a) :
    (T.splice x a).Represents k f := by
  have hax := h.ne hv
  obtain ⟨hx, hk, hs, hak, ha0, hap⟩ := h
  have h1 := hr x hx hk hs
  rw [hv.sq x hx hk, links_append] at h1
  have h2 : Links f x (T.sq a) := by
    by_cases e : a = 0
    · rw [e, hv.sq_zero]
      trivial
    · have := hr a e hak (ha0 e)
      rwa [hap e] at this
  intro w hw hwk hsw
  simp only [VTree.splice, update_apply] at hsw ⊢
  by_cases e : w = x
  · rw [ite_eq_left e, links_append, e]
    exact ⟨h1.1, h2⟩
  · rw [ite_eq_right e]
    by_cases e' : w = T.rt x
    · rw [e', (hv.rt x hx hk (e' ▸ hw)).1]
      exact h1.2
    · by_cases e'' : w = a
      · simp [e''] at hsw
      · rw [ite_eq_right e'', ite_eq_right e'] at hsw
        exact hr w hw hwk hsw

/-- A union of virtual trees without `x` does not change in a splice at `x`. -/
theorem sameOn_splice {P : ℕ → Prop} (hv : T.Valid k) (hP : T.Saturated k P)
    (h : CanSplice k T x a) (hx : ¬ P x) :
    (T.splice x a).Saturated k P ∧ SameOn k P T (T.splice x a) := by
  refine ⟨hP, fun w hw hwk hPw => ?_⟩
  have e1 : w ≠ x := by rintro rfl; exact hx hPw
  have e2 : w ≠ a := by
    rintro rfl
    have := hP w hw hwk (by rw [h.parent hw]; exact h.ne_zero)
    rw [h.parent hw] at this
    exact hx (this.1 hPw)
  have e3 : w ≠ T.rt x := by
    rintro rfl
    have h3 := (hv.rt x h.ne_zero h.le hw).1
    have := hP _ hw hwk (by rw [h3]; exact h.ne_zero)
    rw [h3] at this
    exact hx (this.1 hPw)
  simp [VTree.splice, e1, e2, e3]

/-- In a splice, the nodes of the path of `a` get deeper by one. -/
theorem Depth.splice (hv : T.Valid k) (h : CanSplice k T x a) (ha : a ≠ 0)
    (hd : T.Depth n u p S q) (hu : u ∈ T.sq a) :
    (T.splice x a).Depth (n + 1) u (T.pr x) (T.sz x) (T.sq (T.lf x) ++ x :: T.sq a) := by
  have hax := h.ne hv
  have hmem := hv.mem_sq_iff_pr ha h.le' (h.root' ha)
  have hxa : x ∉ T.sq a := by
    intro hm
    have h1 := hv.sz_lt ha h.le' (by rw [h.parent ha]; exact h.ne_zero)
    rw [h.parent ha] at h1
    obtain ⟨-, -, rfl | h2⟩ := hv.of_mem_sq ha h.le' hm
    · exact hax rfl
    · omega
  have hxr : x ≠ T.rt x := by
    intro e
    have := (hv.rt x h.ne_zero h.le (by rw [← e]; exact h.ne_zero)).2
    rw [← e, h.root] at this
    omega
  induction n generalizing u with
  | zero =>
    have e : u = a := by
      by_contra e
      exact (hv.pr_mem_sq ha h.le' hu e).1 hd.1
    subst e
    refine ⟨by simp [VTree.splice], ?_⟩
    have := h.root
    simp [VTree.splice, Depth, h.parent ha, hax.symm, hxr, h.root]
  | succ n ih =>
    obtain ⟨hs, hd⟩ := hd
    obtain ⟨hu0, huk, -⟩ := hv.of_mem_sq ha h.le' hu
    have hm := (hmem u hu0 huk hs).1 hu
    have e1 : u ≠ a := by rintro rfl; exact hs (h.root' ha)
    have e2 : u ≠ T.rt x := by
      intro e
      have := (hv.rt x h.ne_zero h.le (e ▸ hu0)).1
      rw [← e] at this
      exact hxa (this ▸ hm)
    exact ⟨by simpa [VTree.splice, e1, e2] using hs, ih hd hm⟩

/-- The depth of a node is determined by its binary tree. -/
theorem Depth.sameOn {P : ℕ → Prop} (hv : T.Valid k) (hP : T.Closed k P) (h : SameOn k P T T')
    (hd : T.Depth n u p S q) (hu : u ≠ 0) (huk : u ≤ k) (hPu : P u) : T'.Depth n u p S q := by
  induction n generalizing u with
  | zero =>
    obtain ⟨-, -, h3, h4, h5, h6⟩ := h u hu huk hPu
    obtain ⟨d1, d2, d3, d4⟩ := hd
    exact ⟨h4.trans d1, h3.trans d2, h5.trans d3, h6.trans d4⟩
  | succ n ih =>
    obtain ⟨-, -, h3, h4, -, -⟩ := h u hu huk hPu
    refine ⟨by rw [h4]; exact hd.1, ?_⟩
    rw [h3]
    exact ih hd.2 (hv.pr_ne_zero hu huk hd.1) (hv.pr_le u hu huk) ((hP u hu huk hd.1).1 hPu)

theorem potential_splice : (T.splice x a).potential k = T.potential k := rfl

/-! ### Adding and removing an edge -/

/-- The root `v` of a virtual tree becomes a middle child of `w`. -/
def attach (T : VTree) (v w : ℕ) : VTree :=
  { T with pr := update T.pr v w, sz := update T.sz w (T.sz w + T.sz v) }

/-- The left child of `v` becomes the root of a virtual tree. -/
def detach (T : VTree) (v : ℕ) : VTree where
  lf := update T.lf v 0
  rt := T.rt
  pr := update T.pr (T.lf v) 0
  sd := update T.sd (T.lf v) 0
  sz := update T.sz v (T.sz v - T.sz (T.lf v))
  sq := update T.sq v (v :: T.sq (T.rt v))

theorem Valid.attach (h : T.Valid k) (hv : v ≠ 0) (hvk : v ≤ k) (hw : w ≠ 0) (hwk : w ≤ k)
    (hvw : v ≠ w) (hpv : T.pr v = 0) (hpw : T.pr w = 0) : (T.attach v w).Valid k := by
  have hsv : T.sd v = 0 := by
    have := h.side v hv hvk
    tauto
  refine ⟨h.lf_zero, h.rt_zero, h.lf_le, h.rt_le, ?_, ?_, ?_, ?_, ?_, ?_, h.sq_zero, h.sq⟩
  · intro x hx hk
    have := h.pr_le x hx hk
    simp only [VTree.attach, update_apply]
    split_ifs <;> omega
  · intro x hx hk h0
    have := h.lf x hx hk h0
    simp only [VTree.attach, update_apply] at h0 ⊢
    grind
  · intro x hx hk h0
    have := h.rt x hx hk h0
    simp only [VTree.attach, update_apply] at h0 ⊢
    grind
  · intro x hx hk
    have := h.side x hx hk
    simp only [VTree.attach, update_apply]
    grind
  · simpa [VTree.attach, hw.symm] using h.sz_zero
  · intro x hx hk
    have key : ∀ c ∈ Finset.Icc 1 k, (if (T.attach v w).pr c = x then
        (T.attach v w).sz c else 0) =
        (if T.pr c = x then T.sz c else 0) +
          (if c = v then if w = x then T.sz v else 0 else 0) := by
      intro c hc
      simp only [VTree.attach, update_apply]
      grind
    have h1 := h.sz x hx hk
    rw [Finset.sum_filter] at h1 ⊢
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (by simp; omega)]
    simp only [VTree.attach, update_apply]
    split_ifs <;> grind

theorem Valid.detach (h : T.Valid k) (hv : v ≠ 0) (hvk : v ≤ k) (hpv : T.pr v = 0)
    (hl : T.lf v ≠ 0) : (T.detach v).Valid k := by
  have hlk := h.lf_le v hv hvk
  obtain ⟨hl1, hl2⟩ := h.lf v hv hvk hl
  have hlv : T.lf v ≠ v := by
    intro e
    rw [e] at hl1
    omega
  have hlt := h.sz_lf_lt hv hvk
  have hsv : T.sd v = 0 := by
    have := h.side v hv hvk
    tauto
  refine ⟨?_, h.rt_zero, ?_, h.rt_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [VTree.detach, hv.symm] using h.lf_zero
  · intro x hx hk
    have := h.lf_le x hx hk
    simp only [VTree.detach, update_apply]
    split_ifs <;> omega
  · intro x hx hk
    have := h.pr_le x hx hk
    simp only [VTree.detach, update_apply]
    split_ifs <;> omega
  · intro x hx hk h0
    have := h.lf x hx hk
    simp only [VTree.detach, update_apply] at h0 ⊢
    grind
  · intro x hx hk h0
    have := h.rt x hx hk h0
    simp only [VTree.detach, update_apply] at h0 ⊢
    grind
  · intro x hx hk
    have := h.side x hx hk
    simp only [VTree.detach, update_apply]
    grind
  · simpa [VTree.detach, hv.symm] using h.sz_zero
  · intro x hx hk
    have key : ∀ c ∈ Finset.Icc 1 k, (if update T.pr (T.lf v) 0 c = x then
        update T.sz v (T.sz v - T.sz (T.lf v)) c else 0) +
        (if c = T.lf v then if v = x then T.sz (T.lf v) else 0 else 0) =
        (if T.pr c = x then T.sz c else 0) := by
      intro c hc
      simp only [update_apply]
      grind
    have h1 := h.sz x hx hk
    rw [Finset.sum_filter] at h1 ⊢
    simp only [VTree.detach]
    rw [← Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (by simp; omega)] at h1
    rw [update_apply]
    split_ifs <;> grind
  · simpa [VTree.detach, hv.symm] using h.sq_zero
  · intro x hx hk
    have h1 := h.sq x hx hk
    have h2 := h.lf x hx hk
    have h3 := h.rt x hx hk
    have h4 := h.sq_zero
    simp only [VTree.detach, update_apply]
    grind

/-- The potential increases by at most the rank of the node `w` that gets a middle child. -/
theorem Valid.potential_attach_le (h : (T.attach v w).Valid k) (hw : w ≠ 0) (hwk : w ≤ k) :
    (T.attach v w).potential k ≤ T.potential k + Nat.log 2 k := by
  have h1 : Nat.log 2 ((T.attach v w).sz w) ≤ Nat.log 2 k := Nat.log_mono_right (h.sz_le hw hwk)
  have h2 : ∀ c ∈ Finset.Icc 1 k, Nat.log 2 ((T.attach v w).sz c) ≤
      Nat.log 2 (T.sz c) + if c = w then Nat.log 2 k else 0 := by
    intro c hc
    by_cases e : c = w
    · subst e
      rw [ite_eq_left rfl]
      omega
    · simp [VTree.attach, e]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (by simp; omega)]
  rfl

theorem potential_detach_le : (T.detach v).potential k ≤ T.potential k := by
  refine Finset.sum_le_sum fun c _ => Nat.log_mono_right ?_
  simp only [VTree.detach, update_apply]
  split_ifs with e
  · rw [e]
    omega
  · rfl

end External.SleatorTarjan1983.VTree
