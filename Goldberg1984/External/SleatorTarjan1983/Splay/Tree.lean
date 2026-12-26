module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-! # Virtual trees

A forest on the nodes `1, …, k` is partitioned into solid paths (Sleator and Tarjan, J. Comput.
System Sci. 26 (1983), Section 3). Each solid path is kept as a binary tree whose symmetric order is
the order of the path from its top to its bottom, and the root of the binary tree points to the
parent, in the forest, of the top of the path. All the pointers together form a *virtual tree*
(Sleator and Tarjan, "Self-adjusting binary search trees", J. ACM 32 (1985), Section 6, which has
the opposite symmetric order): a node has a left child, a right child, and middle children, the
roots of the binary trees of the solid paths whose tops are children of the node in the forest. The
number `0` stands for the absence of a node. -/

@[expose] public section

namespace External.SleatorTarjan1983

/-- The pointers of a virtual tree, with two quantities that they determine. `lf x` and `rt x` are
the left and the right child of `x`, and `pr x` is its parent. The side `sd x` of `x` is `1` for a
left child, `2` for a right child, and `0` for the root of a binary tree. The size `sz x` is the
number of descendants of `x`, by children of the three kinds, and `sq x` lists, in the symmetric
order, the descendants of `x` in its binary tree. -/
structure VTree where
  lf : ℕ → ℕ
  rt : ℕ → ℕ
  pr : ℕ → ℕ
  sd : ℕ → ℕ
  sz : ℕ → ℕ
  sq : ℕ → List ℕ

namespace VTree

/-- The pointers are consistent on the nodes `1, …, k`, and the sizes and the lists satisfy their
recursive equations. -/
structure Valid (k : ℕ) (T : VTree) : Prop where
  lf_zero : T.lf 0 = 0
  rt_zero : T.rt 0 = 0
  lf_le : ∀ x, x ≠ 0 → x ≤ k → T.lf x ≤ k
  rt_le : ∀ x, x ≠ 0 → x ≤ k → T.rt x ≤ k
  pr_le : ∀ x, x ≠ 0 → x ≤ k → T.pr x ≤ k
  lf : ∀ x, x ≠ 0 → x ≤ k → T.lf x ≠ 0 → T.pr (T.lf x) = x ∧ T.sd (T.lf x) = 1
  rt : ∀ x, x ≠ 0 → x ≤ k → T.rt x ≠ 0 → T.pr (T.rt x) = x ∧ T.sd (T.rt x) = 2
  side : ∀ x, x ≠ 0 → x ≤ k → T.sd x = 0 ∨ (T.sd x = 1 ∧ T.pr x ≠ 0 ∧ T.lf (T.pr x) = x) ∨
    (T.sd x = 2 ∧ T.pr x ≠ 0 ∧ T.rt (T.pr x) = x)
  sz_zero : T.sz 0 = 0
  sz : ∀ x, x ≠ 0 → x ≤ k → T.sz x = 1 + ∑ y ∈ Finset.Icc 1 k with T.pr y = x, T.sz y
  sq_zero : T.sq 0 = []
  sq : ∀ x, x ≠ 0 → x ≤ k → T.sq x = T.sq (T.lf x) ++ x :: T.sq (T.rt x)

variable {k : ℕ} {T : VTree} {x y u v : ℕ}

namespace Valid

theorem sz_pos (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) : 0 < T.sz x := by
  rw [h.sz x hx hk]
  omega

/-- A set of children of `x` has fewer descendants than `x`. -/
theorem sum_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (S : Finset ℕ)
    (hS : ∀ y ∈ S, y ≠ 0 ∧ y ≤ k ∧ T.pr y = x) : ∑ y ∈ S, T.sz y < T.sz x := by
  rw [h.sz x hx hk, Nat.lt_one_add_iff]
  refine Finset.sum_le_sum_of_subset fun y hy => ?_
  obtain ⟨h0, h1, h2⟩ := hS y hy
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- A node has fewer descendants than its parent. -/
theorem sz_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hp : T.pr x ≠ 0) :
    T.sz x < T.sz (T.pr x) := by
  simpa using h.sum_lt hp (h.pr_le x hx hk) {x} (by simp [hx, hk])

/-- The sizes of two different children. -/
theorem sz_add_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hy : y ≠ 0) (hyk : y ≤ k)
    (hxy : x ≠ y) (hp : T.pr x ≠ 0) (he : T.pr y = T.pr x) :
    T.sz x + T.sz y < T.sz (T.pr x) := by
  have := h.sum_lt hp (h.pr_le x hx hk) {x, y} (by simp [hx, hk, hy, hyk, he])
  rwa [Finset.sum_pair hxy] at this

theorem lf_ne_rt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (h0 : T.lf x ≠ 0) :
    T.lf x ≠ T.rt x := by
  intro he
  have h1 := (h.lf x hx hk h0).2
  have h2 := (h.rt x hx hk (he ▸ h0)).2
  rw [← he, h1] at h2
  omega

theorem sz_lf_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) : T.sz (T.lf x) < T.sz x := by
  by_cases h0 : T.lf x = 0
  · rw [h0, h.sz_zero]
    exact h.sz_pos hx hk
  · have := (h.lf x hx hk h0).1
    simpa [this] using h.sz_lt h0 (h.lf_le x hx hk) (by rwa [this])

theorem sz_rt_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) : T.sz (T.rt x) < T.sz x := by
  by_cases h0 : T.rt x = 0
  · rw [h0, h.sz_zero]
    exact h.sz_pos hx hk
  · have := (h.rt x hx hk h0).1
    simpa [this] using h.sz_lt h0 (h.rt_le x hx hk) (by rwa [this])

/-- The sizes of the left and the right child. -/
theorem sz_children_lt (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) :
    T.sz (T.lf x) + T.sz (T.rt x) < T.sz x := by
  by_cases h0 : T.lf x = 0
  · simpa [h0, h.sz_zero] using h.sz_rt_lt hx hk
  by_cases h1 : T.rt x = 0
  · simpa [h1, h.sz_zero] using h.sz_lf_lt hx hk
  have hl := (h.lf x hx hk h0).1
  have hr := (h.rt x hx hk h1).1
  have := h.sz_add_lt h0 (h.lf_le x hx hk) h1 (h.rt_le x hx hk) (h.lf_ne_rt hx hk h0)
    (by rwa [hl]) (hr.trans hl.symm)
  rwa [hl] at this

/-- The roots of the virtual trees have `k` descendants in all. -/
theorem sum_roots (h : T.Valid k) :
    ∑ y ∈ Finset.Icc 1 k with T.pr y = 0, T.sz y = k := by
  have h1 : ∑ x ∈ Finset.Icc 1 k, T.sz x =
      k + ∑ x ∈ Finset.Icc 1 k, ∑ y ∈ Finset.Icc 1 k with T.pr y = x, T.sz y := by
    rw [Finset.sum_congr rfl fun x hx => h.sz x (by simp at hx; omega) (by simp at hx; omega),
      Finset.sum_add_distrib]
    simp
  have h2 : ∑ y ∈ Finset.Icc 1 k, T.sz y =
      ∑ x ∈ insert 0 (Finset.Icc 1 k), ∑ y ∈ Finset.Icc 1 k with T.pr y = x, T.sz y := by
    refine (Finset.sum_fiberwise_of_maps_to (fun y hy => ?_) _).symm
    have := h.pr_le y (by simp at hy; omega) (by simp at hy; omega)
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.sum_insert (by simp)] at h2
  omega

/-- No node has more than `k` descendants. -/
theorem sz_le (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) : T.sz x ≤ k := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 k) T.sz ⟨x, by simp; omega⟩
  refine (hmax x (by simp; omega)).trans ?_
  simp only [Finset.mem_Icc] at hm hmax
  have h0 : T.pr m = 0 := by
    by_contra hp
    have h1 := h.sz_lt (by omega) hm.2 hp
    have h2 := hmax _ ⟨by omega, h.pr_le m (by omega) hm.2⟩
    omega
  rw [← h.sum_roots]
  refine Finset.single_le_sum (f := T.sz) (fun _ _ => Nat.zero_le _) ?_
  simp [h0]
  omega

/-- Induction on the nodes, from the parents to the children. -/
theorem induction_down (h : T.Valid k) {P : ℕ → Prop}
    (step : ∀ x, x ≠ 0 → x ≤ k → (T.pr x ≠ 0 → P (T.pr x)) → P x) (hx : x ≠ 0) (hk : x ≤ k) :
    P x := by
  induction hn : k - T.sz x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    refine step x hx hk fun hp => ih _ ?_ hp (h.pr_le x hx hk) rfl
    have h1 := h.sz_lt hx hk hp
    have h2 := h.sz_le hp (h.pr_le x hx hk)
    omega

/-- Induction on the nodes, from the left and the right children to their parents. -/
theorem induction_up (h : T.Valid k) {P : ℕ → Prop}
    (step : ∀ x, x ≠ 0 → x ≤ k → (T.lf x ≠ 0 → P (T.lf x)) → (T.rt x ≠ 0 → P (T.rt x)) → P x)
    (hx : x ≠ 0) (hk : x ≤ k) : P x := by
  induction hn : T.sz x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    exact step x hx hk
      (fun hp => ih _ (hn ▸ h.sz_lf_lt hx hk) hp (h.lf_le x hx hk) rfl)
      (fun hp => ih _ (hn ▸ h.sz_rt_lt hx hk) hp (h.rt_le x hx hk) rfl)

/-! ### The nodes of a binary tree -/

theorem mem_sq_self (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) : x ∈ T.sq x := by
  rw [h.sq x hx hk]
  simp

theorem mem_sq (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) :
    u ∈ T.sq x ↔ u = x ∨ (T.lf x ≠ 0 ∧ u ∈ T.sq (T.lf x)) ∨ (T.rt x ≠ 0 ∧ u ∈ T.sq (T.rt x)) := by
  rw [h.sq x hx hk]
  have h1 : u ∈ T.sq (T.lf x) → T.lf x ≠ 0 := fun hu h0 => by simp [h0, h.sq_zero] at hu
  have h2 : u ∈ T.sq (T.rt x) → T.rt x ≠ 0 := fun hu h0 => by simp [h0, h.sq_zero] at hu
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- The nodes of the binary tree below `x` are nodes, with at most as many descendants as `x`. -/
theorem of_mem_sq (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hu : u ∈ T.sq x) :
    u ≠ 0 ∧ u ≤ k ∧ (u = x ∨ T.sz u < T.sz x) := by
  revert hu
  refine h.induction_up (P := fun x => u ∈ T.sq x → u ≠ 0 ∧ u ≤ k ∧ (u = x ∨ T.sz u < T.sz x))
    (fun x hx hk hl hr hu => ?_) hx hk
  obtain rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩ := (h.mem_sq hx hk).1 hu
  · exact ⟨hx, hk, .inl rfl⟩
  · obtain ⟨h2, h3, h4⟩ := hl h0 h1
    have := h.sz_lf_lt hx hk
    exact ⟨h2, h3, .inr (by obtain rfl | h4 := h4 <;> omega)⟩
  · obtain ⟨h2, h3, h4⟩ := hr h0 h1
    have := h.sz_rt_lt hx hk
    exact ⟨h2, h3, .inr (by obtain rfl | h4 := h4 <;> omega)⟩

/-- A node of the binary tree below `x`, other than `x`, is a left or a right child of a node of
this binary tree. -/
theorem pr_mem_sq (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hu : u ∈ T.sq x) (hne : u ≠ x) :
    T.sd u ≠ 0 ∧ T.pr u ∈ T.sq x := by
  revert hu hne
  refine h.induction_up (P := fun x => u ∈ T.sq x → u ≠ x → T.sd u ≠ 0 ∧ T.pr u ∈ T.sq x)
    (fun x hx hk hl hr hu hne => ?_) hx hk
  obtain rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩ := (h.mem_sq hx hk).1 hu
  · exact absurd rfl hne
  · by_cases e : u = T.lf x
    · obtain ⟨h2, h3⟩ := h.lf x hx hk h0
      exact ⟨by rw [e]; omega, by rw [e, h2]; exact h.mem_sq_self hx hk⟩
    · obtain ⟨h2, h3⟩ := hl h0 h1 e
      exact ⟨h2, (h.mem_sq hx hk).2 (.inr (.inl ⟨h0, h3⟩))⟩
  · by_cases e : u = T.rt x
    · obtain ⟨h2, h3⟩ := h.rt x hx hk h0
      exact ⟨by rw [e]; omega, by rw [e, h2]; exact h.mem_sq_self hx hk⟩
    · obtain ⟨h2, h3⟩ := hr h0 h1 e
      exact ⟨h2, (h.mem_sq hx hk).2 (.inr (.inr ⟨h0, h3⟩))⟩

/-- A set of nodes that is a union of binary trees has all of the binary tree below `x` or nothing
of it. -/
theorem mem_iff_of_mem_sq (h : T.Valid k) {P : ℕ → Prop}
    (hP : ∀ w, w ≠ 0 → w ≤ k → T.sd w ≠ 0 → (P w ↔ P (T.pr w))) (hx : x ≠ 0) (hk : x ≤ k)
    (hu : u ∈ T.sq x) : P u ↔ P x := by
  revert hu
  refine h.induction_up (P := fun x => u ∈ T.sq x → (P u ↔ P x))
    (fun x hx hk hl hr hu => ?_) hx hk
  obtain rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩ := (h.mem_sq hx hk).1 hu
  · rfl
  · obtain ⟨h2, h3⟩ := h.lf x hx hk h0
    rw [hl h0 h1, hP _ h0 (h.lf_le x hx hk) (by omega), h2]
  · obtain ⟨h2, h3⟩ := h.rt x hx hk h0
    rw [hr h0 h1, hP _ h0 (h.rt_le x hx hk) (by omega), h2]

/-- The binary tree of the root `x` is closed under the left and the right children, and their
parents. -/
theorem mem_sq_iff_pr (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (h0 : T.sd x = 0) (w : ℕ)
    (hw : w ≠ 0) (hwk : w ≤ k) (hs : T.sd w ≠ 0) : w ∈ T.sq x ↔ T.pr w ∈ T.sq x := by
  refine ⟨fun hm => (h.pr_mem_sq hx hk hm fun e => hs (e ▸ h0)).2, fun hm => ?_⟩
  have key : ∀ y, y ≠ 0 → y ≤ k → T.pr w ∈ T.sq y → w ∈ T.sq y := by
    intro y hy hyk
    refine h.induction_up (P := fun y => T.pr w ∈ T.sq y → w ∈ T.sq y)
      (fun y hy hyk hl hr hm => ?_) hy hyk
    obtain h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ := (h.mem_sq hy hyk).1 hm
    · obtain h2 | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ := h.side w hw hwk
      · exact absurd h2 hs
      · rw [h1] at h4
        exact (h.mem_sq hy hyk).2 (.inr (.inl ⟨by omega, by
          rw [h4]; exact h.mem_sq_self hw hwk⟩))
      · rw [h1] at h4
        exact (h.mem_sq hy hyk).2 (.inr (.inr ⟨by omega, by
          rw [h4]; exact h.mem_sq_self hw hwk⟩))
    · exact (h.mem_sq hy hyk).2 (.inr (.inl ⟨h1, hl h1 h2⟩))
    · exact (h.mem_sq hy hyk).2 (.inr (.inr ⟨h1, hr h1 h2⟩))
  exact key x hx hk hm

/-- The binary trees of different roots are disjoint. -/
theorem notMem_sq_of_root (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hu : T.sd u = 0)
    (hne : u ≠ x) : u ∉ T.sq x :=
  fun hm => (h.pr_mem_sq hx hk hm hne).1 hu

end Valid

/-! ### The depth in the binary tree -/

/-- The node `x` has depth `n` in its binary tree, whose root has the parent `p`, the size `S` and
the list `q`. -/
def Depth (T : VTree) : ℕ → ℕ → ℕ → ℕ → List ℕ → Prop
  | 0, x, p, S, q => T.sd x = 0 ∧ T.pr x = p ∧ T.sz x = S ∧ T.sq x = q
  | n + 1, x, p, S, q => T.sd x ≠ 0 ∧ T.Depth n (T.pr x) p S q

variable {n p S : ℕ} {q : List ℕ}

/-- A node has at most as many descendants as the root of its binary tree. -/
theorem Depth.sz_le (h : T.Valid k) (hd : T.Depth n x p S q) (hx : x ≠ 0) (hk : x ≤ k) :
    T.sz x ≤ S := by
  induction n generalizing x with
  | zero => exact hd.2.2.1.le
  | succ n ih =>
    have hp : T.pr x ≠ 0 := by
      have := h.side x hx hk
      have := hd.1
      tauto
    exact (h.sz_lt hx hk hp).le.trans (ih hd.2 hp (h.pr_le x hx hk))

/-- Each node of the binary tree of the root `x` has a depth. -/
theorem Valid.exists_depth (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (h0 : T.sd x = 0)
    (hu : u ∈ T.sq x) : ∃ n, T.Depth n u (T.pr x) (T.sz x) (T.sq x) := by
  obtain ⟨hu0, huk, -⟩ := h.of_mem_sq hx hk hu
  revert hu
  refine h.induction_down
    (P := fun u => u ∈ T.sq x → ∃ n, T.Depth n u (T.pr x) (T.sz x) (T.sq x))
    (fun u hu0 huk ih hu => ?_) hu0 huk
  by_cases e : u = x
  · subst e
    exact ⟨0, h0, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := h.pr_mem_sq hx hk hu e
    obtain ⟨n, hn⟩ := ih (h.of_mem_sq hx hk h2).1 h2
    exact ⟨n + 1, h1, hn⟩

/-- Each node has a depth in its binary tree. -/
theorem Valid.exists_root (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) :
    ∃ n p S q, T.Depth n x p S q := by
  refine h.induction_down (P := fun x => ∃ n p S q, T.Depth n x p S q)
    (fun x hx hk ih => ?_) hx hk
  by_cases e : T.sd x = 0
  · exact ⟨0, _, _, _, e, rfl, rfl, rfl⟩
  · have hp : T.pr x ≠ 0 := by
      have := h.side x hx hk
      tauto
    obtain ⟨n, p, S, q, hd⟩ := ih hp
    exact ⟨n + 1, p, S, q, e, hd⟩

end VTree

end External.SleatorTarjan1983
