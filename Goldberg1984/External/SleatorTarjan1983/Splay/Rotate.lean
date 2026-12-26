module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Tree

/-! # Rotations

The rotation of a left or right child `x` in its binary tree moves `x` to the place of its parent
`y`, which becomes a child of `x`. It keeps the symmetric order and changes only the sizes of `x`
and `y` (Sleator and Tarjan, "Self-adjusting binary search trees", J. ACM 32 (1985), Section 2). -/

@[expose] public section

namespace External.SleatorTarjan1983.VTree

open Function

/-- The child of `x` that a rotation of `x` gives to the parent of `x`: the right child of a left
child, and the left child of a right child. -/
def inner (T : VTree) (x : ℕ) : ℕ := if T.sd x = 1 then T.rt x else T.lf x

/-- The virtual tree after the rotation of `x`. -/
def rot (T : VTree) (x : ℕ) : VTree where
  lf := if T.sd x = 1 then
      update (if T.sd (T.pr x) = 1 then update T.lf (T.pr (T.pr x)) x else T.lf) (T.pr x) (T.rt x)
    else update (if T.sd (T.pr x) = 1 then update T.lf (T.pr (T.pr x)) x else T.lf) x (T.pr x)
  rt := if T.sd x = 1 then
      update (if T.sd (T.pr x) = 2 then update T.rt (T.pr (T.pr x)) x else T.rt) x (T.pr x)
    else
      update (if T.sd (T.pr x) = 2 then update T.rt (T.pr (T.pr x)) x else T.rt) (T.pr x) (T.lf x)
  pr := update (update (update T.pr (T.inner x) (T.pr x)) (T.pr x) x) x (T.pr (T.pr x))
  sd := update (update (update T.sd (T.inner x) (T.sd x)) (T.pr x) (if T.sd x = 1 then 2 else 1)) x
    (T.sd (T.pr x))
  sz := update (update T.sz (T.pr x) (T.sz (T.pr x) - T.sz x + T.sz (T.inner x))) x (T.sz (T.pr x))
  sq := update (update T.sq (T.pr x) (if T.sd x = 1 then
      T.sq (T.rt x) ++ T.pr x :: T.sq (T.rt (T.pr x))
    else T.sq (T.lf (T.pr x)) ++ T.pr x :: T.sq (T.lf x))) x (T.sq (T.pr x))

variable {k : ℕ} {T : VTree} {x w : ℕ}

theorem rot_lf : (T.rot x).lf w = if T.sd x = 1 then
      if w = T.pr x then T.rt x else if T.sd (T.pr x) = 1 ∧ w = T.pr (T.pr x) then x else T.lf w
    else if w = x then T.pr x else if T.sd (T.pr x) = 1 ∧ w = T.pr (T.pr x) then x else T.lf w := by
  simp only [rot]
  split_ifs <;> simp_all

theorem rot_rt : (T.rot x).rt w = if T.sd x = 1 then
      if w = x then T.pr x else if T.sd (T.pr x) = 2 ∧ w = T.pr (T.pr x) then x else T.rt w
    else if w = T.pr x then T.lf x else
      if T.sd (T.pr x) = 2 ∧ w = T.pr (T.pr x) then x else T.rt w := by
  simp only [rot]
  split_ifs <;> simp_all

theorem rot_pr : (T.rot x).pr w = if w = x then T.pr (T.pr x) else if w = T.pr x then x else
    if w = T.inner x then T.pr x else T.pr w := by
  simp only [rot, update_apply]

theorem rot_sd : (T.rot x).sd w = if w = x then T.sd (T.pr x) else
    if w = T.pr x then if T.sd x = 1 then 2 else 1 else
    if w = T.inner x then T.sd x else T.sd w := by
  simp only [rot, update_apply]

theorem rot_sz : (T.rot x).sz w = if w = x then T.sz (T.pr x) else
    if w = T.pr x then T.sz (T.pr x) - T.sz x + T.sz (T.inner x) else T.sz w := by
  simp only [rot, update_apply]

theorem rot_sq : (T.rot x).sq w = if w = x then T.sq (T.pr x) else
    if w = T.pr x then if T.sd x = 1 then T.sq (T.rt x) ++ T.pr x :: T.sq (T.rt (T.pr x))
      else T.sq (T.lf (T.pr x)) ++ T.pr x :: T.sq (T.lf x) else T.sq w := by
  simp only [rot, update_apply]

namespace Valid

theorem pr_ne_zero (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) : T.pr x ≠ 0 := by
  have := h.side x hx hk
  tauto

/-- The place of `x`, its parent `y`, the parent of `y`, and the inner child of `x`. -/
theorem rot_facts (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) :
    T.pr x ≠ 0 ∧ T.pr x ≤ k ∧ x ≠ T.pr x ∧ x ≠ T.pr (T.pr x) ∧ T.pr x ≠ T.pr (T.pr x) ∧
      T.pr (T.pr x) ≤ k ∧ T.inner x ≤ k ∧ T.inner x ≠ x ∧ T.inner x ≠ T.pr x ∧
      (T.inner x ≠ 0 → T.pr (T.inner x) = x ∧ T.inner x ≠ T.pr (T.pr x)) ∧
      T.sz x < T.sz (T.pr x) ∧ T.sz (T.inner x) < T.sz x := by
  have hy := h.pr_ne_zero hx hk hs
  have hyk := h.pr_le x hx hk
  have hzk := h.pr_le _ hy hyk
  have h1 := h.sz_lt hx hk hy
  have hb : T.inner x ≤ k := by
    unfold inner; split_ifs; exacts [h.rt_le x hx hk, h.lf_le x hx hk]
  have h2 : T.sz (T.inner x) < T.sz x := by
    unfold inner; split_ifs; exacts [h.sz_rt_lt hx hk, h.sz_lf_lt hx hk]
  have h3 : T.inner x ≠ 0 → T.pr (T.inner x) = x := by
    unfold inner; split_ifs; exacts [fun h0 => (h.rt x hx hk h0).1, fun h0 => (h.lf x hx hk h0).1]
  have h4 : T.pr (T.pr x) ≠ 0 → T.sz (T.pr x) < T.sz (T.pr (T.pr x)) := h.sz_lt hy hyk
  refine ⟨hy, hyk, ?_, ?_, ?_, hzk, hb, ?_, ?_, fun h0 => ⟨h3 h0, ?_⟩, h1, h2⟩
  · intro e; rw [← e] at h1; omega
  · intro e; rw [← e] at h4; have := h4 hx; omega
  · intro e; rw [← e] at h4; have := h4 hy; omega
  · intro e; rw [e] at h2; omega
  · intro e; rw [e] at h2; omega
  · intro e
    rw [← e] at h4
    have := h4 h0
    omega

theorem rot_sum (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) (hw : w ≠ 0)
    (hwk : w ≤ k) : (T.rot x).sz w =
      1 + ∑ y ∈ Finset.Icc 1 k with (T.rot x).pr y = w, (T.rot x).sz y := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  have hb0' := h.sz_zero
  -- the sum changes only at `x`, its parent and its inner child
  have key : ∑ c ∈ Finset.Icc 1 k, (if (T.rot x).pr c = w then (T.rot x).sz c else 0) +
      ((if T.pr x = w then T.sz x else 0) + (if T.pr (T.pr x) = w then T.sz (T.pr x) else 0) +
        (if x = w then T.sz (T.inner x) else 0)) =
      ∑ c ∈ Finset.Icc 1 k, (if T.pr c = w then T.sz c else 0) +
        ((if T.pr (T.pr x) = w then T.sz (T.pr x) else 0) +
          (if x = w then T.sz (T.pr x) - T.sz x + T.sz (T.inner x) else 0) +
          (if T.pr x = w then T.sz (T.inner x) else 0)) := by
    have hsub : ({x, T.pr x} ∪ if T.inner x = 0 then ∅ else {T.inner x} : Finset ℕ) ⊆
        Finset.Icc 1 k := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [Finset.mem_Icc]
      split_ifs at hc with e <;> simp at hc <;> omega
    rw [← Finset.sum_sdiff hsub,
      ← Finset.sum_sdiff (f := fun c => if T.pr c = w then _ else _) hsub]
    have hcongr : ∑ c ∈ Finset.Icc 1 k \ ({x, T.pr x} ∪ if T.inner x = 0 then ∅ else {T.inner x}),
        (if (T.rot x).pr c = w then (T.rot x).sz c else 0) =
        ∑ c ∈ Finset.Icc 1 k \ ({x, T.pr x} ∪ if T.inner x = 0 then ∅ else {T.inner x}),
          (if T.pr c = w then T.sz c else 0) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcx : c ≠ x := by rintro rfl; simp at hc
      have hcy : c ≠ T.pr x := by rintro rfl; simp at hc
      have hcb : c ≠ T.inner x := by
        rintro rfl
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union] at hc
        rw [ite_eq_right (by omega)] at hc
        simp at hc
      rw [rot_pr, rot_sz, ite_eq_right hcx, ite_eq_right hcy, ite_eq_right hcb,
        ite_eq_right hcx, ite_eq_right hcy]
    rw [hcongr]
    by_cases e : T.inner x = 0
    · simp only [e, ite_eq_left, Finset.union_empty, Finset.sum_pair hxy]
      simp [rot_pr, rot_sz, e, hb0', hxy.symm]
      omega
    · have hdis : Disjoint ({x, T.pr x} : Finset ℕ) {T.inner x} := by
        simp [hbx, hby]
      rw [ite_eq_right e, Finset.sum_union hdis, Finset.sum_union hdis, Finset.sum_pair hxy,
        Finset.sum_pair hxy]
      simp [rot_pr, rot_sz, hxy.symm, hbx, hby, (hb0 e).1]
      omega
  rw [Finset.sum_filter]
  have hw' := h.sz w hw hwk
  rw [Finset.sum_filter] at hw'
  rw [rot_sz]
  grind

theorem rot (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) : (T.rot x).Valid k := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  have hsx := h.side x hx hk
  have hsy := h.side _ hy hyk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w => h.rot_sum hx hk hs, ?_, ?_⟩
  · have := h.lf_zero
    grind [rot_lf]
  · have := h.rt_zero
    grind [rot_rt]
  · intro w hw hwk
    have := h.lf_le w hw hwk
    have := h.rt_le x hx hk
    grind [rot_lf]
  · intro w hw hwk
    have := h.rt_le w hw hwk
    have := h.lf_le x hx hk
    grind [rot_rt]
  · intro w hw hwk
    have := h.pr_le w hw hwk
    grind [rot_pr]
  · intro w hw hwk h0
    have := h.lf w hw hwk
    have := h.lf x hx hk
    have := h.rt x hx hk
    have := h.lf _ hy hyk
    have := h.rt _ hy hyk
    by_cases e : T.sd x = 1 <;> by_cases e' : w = T.pr x <;>
      grind [rot_lf, rot_pr, rot_sd, inner]
  · intro w hw hwk h0
    have := h.rt w hw hwk
    have := h.lf x hx hk
    have := h.rt x hx hk
    have := h.lf _ hy hyk
    have := h.rt _ hy hyk
    grind [rot_rt, rot_pr, rot_sd, inner]
  · intro w hw hwk
    have := h.side w hw hwk
    have := h.lf x hx hk
    have := h.rt x hx hk
    by_cases e : T.sd x = 1 <;> by_cases e' : w = T.pr x <;> by_cases e'' : w = x <;>
      grind [rot_lf, rot_rt, rot_pr, rot_sd, inner]
  · have := h.sz_zero
    grind [rot_sz]
  · have := h.sq_zero
    grind [rot_sq]
  · intro w hw hwk
    have := h.sq w hw hwk
    have := h.sq x hx hk
    have := h.sq _ hy hyk
    have := h.lf w hw hwk
    have := h.rt w hw hwk
    have := h.sq_zero
    have := h.lf_le w hw hwk
    have := h.rt_le w hw hwk
    have := h.lf x hx hk
    have := h.rt x hx hk
    have := h.lf _ hy hyk
    have := h.rt _ hy hyk
    by_cases e : T.sd x = 1 <;> by_cases e' : w = T.pr x <;> by_cases e'' : w = x <;>
      grind [rot_sq, rot_lf, rot_rt]

end Valid

end External.SleatorTarjan1983.VTree
