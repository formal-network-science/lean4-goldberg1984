module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Rotate

/-! # The access lemma

Splaying a node `x` moves it to the root of its binary tree by steps of one or two rotations. The
rank of a node is the binary logarithm of its size, rounded down, and the potential of a virtual
tree is the sum of the ranks. By the argument of the access lemma of Sleator and Tarjan
("Self-adjusting binary search trees", J. ACM 32 (1985), Lemma 1), a step of two rotations
increases the potential by at most three times the increase of the rank of `x`, less one, and a step
of one rotation by at most three times this increase. The lemma for a whole splaying is
`splayProg_within`, for the program.

Departure from this article: its ranks are the logarithms, not rounded. By its remark (p. 659), the
first analysis of the authors had the discrete logarithm ("Self-adjusting binary trees", STOC 1983,
235-245). The potentials here are natural numbers, like the numbers of steps. -/

@[expose] public section

namespace External.SleatorTarjan1983.VTree

open Function

/-- The potential of a virtual tree on the nodes `1, …, k`: the sum of the ranks. -/
def potential (k : ℕ) (T : VTree) : ℕ := ∑ x ∈ Finset.Icc 1 k, Nat.log 2 (T.sz x)

/-- The set `P` of nodes is a union of binary trees. -/
def Closed (k : ℕ) (T : VTree) (P : ℕ → Prop) : Prop :=
  ∀ w, w ≠ 0 → w ≤ k → T.sd w ≠ 0 → (P w ↔ P (T.pr w))

/-- The virtual trees `T` and `T'` are the same at the nodes of `P`. -/
def SameOn (k : ℕ) (P : ℕ → Prop) (T T' : VTree) : Prop :=
  ∀ w, w ≠ 0 → w ≤ k → P w → T'.lf w = T.lf w ∧ T'.rt w = T.rt w ∧ T'.pr w = T.pr w ∧
    T'.sd w = T.sd w ∧ T'.sz w = T.sz w ∧ T'.sq w = T.sq w

/-- `T'` differs from `T` by a rearrangement of the binary tree of `x`: the solid paths and their
parents are the same, and so are the other binary trees. -/
structure Rearranged (k : ℕ) (x : ℕ) (T T' : VTree) : Prop where
  valid : T'.Valid k
  roots : ∀ R : ℕ → List ℕ → Prop,
    (∀ w, w ≠ 0 → w ≤ k → T.sd w = 0 → R (T.pr w) (T.sq w)) →
      ∀ w, w ≠ 0 → w ≤ k → T'.sd w = 0 → R (T'.pr w) (T'.sq w)
  same : ∀ P : ℕ → Prop, T.Closed k P → ¬ P x → T'.Closed k P ∧ SameOn k P T T'

variable {k : ℕ} {T T' T'' : VTree} {x w n p S : ℕ} {q : List ℕ}

theorem Rearranged.refl (h : T.Valid k) : Rearranged k x T T :=
  ⟨h, fun _ hR => hR, fun _ hP _ => ⟨hP, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem Rearranged.trans (h : Rearranged k x T T') (h' : Rearranged k x T' T'') :
    Rearranged k x T T'' := by
  refine ⟨h'.valid, fun R hR => h'.roots R (h.roots R hR), fun P hP hx => ?_⟩
  obtain ⟨h1, h2⟩ := h.same P hP hx
  obtain ⟨h3, h4⟩ := h'.same P h1 hx
  refine ⟨h3, fun w hw hwk hPw => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 w hw hwk hPw
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h4 w hw hwk hPw
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-! ### One rotation -/

/-- A rotation rearranges a binary tree. -/
theorem Valid.rearranged_rot (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) :
    Rearranged k x T (T.rot x) := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  refine ⟨h.rot hx hk hs, fun R hR w hw hwk h0 => ?_, fun P hP hPx => ?_⟩
  · have := hR w hw hwk
    have := hR _ hy hyk
    grind [rot_sd, rot_pr, rot_sq]
  · have hPy : ¬ P (T.pr x) := by rwa [← hP x hx hk hs]
    have hPb : T.inner x ≠ 0 → ¬ P (T.inner x) := by
      intro h0
      have h3 : T.sd (T.inner x) ≠ 0 := by
        revert h0
        unfold inner
        split_ifs
        · exact fun h0 => by rw [(h.rt x hx hk h0).2]; omega
        · exact fun h0 => by rw [(h.lf x hx hk h0).2]; omega
      rwa [hP _ h0 hb h3, (hb0 h0).1]
    have hPz := hP _ hy hyk
    refine ⟨fun w hw hwk hsw => ?_, fun w hw hwk hPw => ?_⟩
    · have := hP w hw hwk
      grind [rot_sd, rot_pr]
    · grind [rot_lf, rot_rt, rot_sd, rot_pr, rot_sz, rot_sq]

/-- The rotation of `x` does not change the depths of the nodes with more descendants than the
parent of `x`. -/
theorem Depth.rot_above (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0)
    (hd : T.Depth n w p S q) (hw : w ≠ 0) (hwk : w ≤ k) (hlt : T.sz (T.pr x) < T.sz w) :
    (T.rot x).Depth n w p S q := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  induction n generalizing w with
  | zero =>
    have e1 : w ≠ x := by rintro rfl; omega
    have e2 : w ≠ T.pr x := by rintro rfl; omega
    have e3 : w ≠ T.inner x := by rintro rfl; omega
    simpa [Depth, rot_sd, rot_pr, rot_sz, rot_sq, e1, e2, e3] using hd
  | succ n ih =>
    have e1 : w ≠ x := by rintro rfl; omega
    have e2 : w ≠ T.pr x := by rintro rfl; omega
    have e3 : w ≠ T.inner x := by rintro rfl; omega
    have hp := h.pr_ne_zero hw hwk hd.1
    refine ⟨by simpa [rot_sd, e1, e2, e3] using hd.1, ?_⟩
    simpa [rot_pr, e1, e2, e3] using ih hd.2 hp (h.pr_le w hw hwk)
      (hlt.trans (h.sz_lt hw hwk hp))

/-- The rotation of `x` decreases the depth of `x` by one. -/
theorem Depth.rot_self (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k)
    (hd : T.Depth (n + 1) x p S q) : (T.rot x).Depth n x p S q := by
  obtain ⟨hs, hd⟩ := hd
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  cases n with
  | zero => simpa [Depth, rot_sd, rot_pr, rot_sz, rot_sq] using hd
  | succ n =>
    have hz := h.pr_ne_zero hy hyk hd.1
    refine ⟨by simpa [rot_sd] using hd.1, ?_⟩
    simpa [rot_pr] using hd.2.rot_above h hx hk hs hz hzk (h.sz_lt hy hyk hz)

/-- The rotation of the parent of `x` decreases the depth of `x` by one, when `x` and its parent are
on the same side. -/
theorem Depth.rot_parent (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k)
    (hd : T.Depth (n + 2) x p S q) (he : T.sd x = T.sd (T.pr x)) :
    (T.rot (T.pr x)).Depth (n + 1) x p S q := by
  obtain ⟨hs, hd⟩ := hd
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, -, -, -, -, h1, h2⟩ := h.rot_facts hx hk hs
  obtain ⟨-, -, -, -, -, -, hb, hby, hbz, hb0, -, -⟩ := h.rot_facts hy hyk hd.1
  have e : x ≠ T.inner (T.pr x) := by
    intro e
    have h3 := h.lf _ hy hyk
    have h4 := h.rt _ hy hyk
    unfold inner at e
    split_ifs at e <;> grind
  refine ⟨by simpa [rot_sd, e, hxy, hxz] using hs, ?_⟩
  simpa [rot_pr, e, hxy, hxz] using Depth.rot_self h hy hyk hd

/-- The change of the potential in a rotation. -/
theorem Valid.potential_rot (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) :
    (T.rot x).potential k + Nat.log 2 (T.sz x) = T.potential k +
      Nat.log 2 (T.sz (T.pr x) - T.sz x + T.sz (T.inner x)) := by
  obtain ⟨hy, hyk, hxy, -⟩ := h.rot_facts hx hk hs
  have hsub : {x, T.pr x} ⊆ Finset.Icc 1 k := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hc ⊢
    omega
  unfold potential
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff (f := fun c => Nat.log 2 (T.sz c)) hsub,
    Finset.sum_pair hxy, Finset.sum_pair hxy]
  have : ∑ c ∈ Finset.Icc 1 k \ {x, T.pr x}, Nat.log 2 ((T.rot x).sz c) =
      ∑ c ∈ Finset.Icc 1 k \ {x, T.pr x}, Nat.log 2 (T.sz c) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [rot_sz, ite_eq_right hc.2.1, ite_eq_right hc.2.2]
  rw [this]
  simp [rot_sz, hxy.symm]
  omega

/-! ### One step -/

/-- Two disjoint parts of a set have together less than twice the rank of the set. -/
theorem log_add_log_lt {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a + b ≤ c) :
    Nat.log 2 a + Nat.log 2 b + 1 ≤ 2 * Nat.log 2 c := by
  have key : ∀ {a b : ℕ}, a ≠ 0 → a ≤ b → a + b ≤ c → Nat.log 2 a + 1 ≤ Nat.log 2 c :=
    fun {a b} ha hab h => by
      rw [← Nat.log_mul_base (by omega) ha]
      exact Nat.log_mono_right (by omega)
  have h1 : Nat.log 2 a ≤ Nat.log 2 c := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 b ≤ Nat.log 2 c := Nat.log_mono_right (by omega)
  obtain hab | hab := le_total a b
  · have := key ha hab h
    omega
  · have := key hb hab (by omega)
    omega

/-- One step of splaying at `x`: a rotation of `x` if its parent is a root, and otherwise the
rotations of the parent and of `x` if they are on the same side, and two rotations of `x` if they
are not. -/
def step (T : VTree) (x : ℕ) : VTree :=
  if T.sd (T.pr x) = 0 then T.rot x
  else if T.sd x = T.sd (T.pr x) then (T.rot (T.pr x)).rot x
  else (T.rot x).rot x

/-- The step of one rotation, for a child of the root (zig). -/
theorem Valid.zig (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0) :
    (T.rot x).potential k + 3 * Nat.log 2 (T.sz x) ≤
      T.potential k + 3 * Nat.log 2 ((T.rot x).sz x) := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  have h3 := h.potential_rot hx hk hs
  have h4 : Nat.log 2 (T.sz (T.pr x) - T.sz x + T.sz (T.inner x)) ≤ Nat.log 2 (T.sz (T.pr x)) :=
    Nat.log_mono_right (by omega)
  have h5 : Nat.log 2 (T.sz x) ≤ Nat.log 2 (T.sz (T.pr x)) := Nat.log_mono_right h1.le
  rw [rot_sz, ite_eq_left rfl]
  omega

/-- The step of two rotations for nodes on the same side (zig-zig). -/
theorem Valid.zigzig (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0)
    (hsy : T.sd (T.pr x) ≠ 0) (he : T.sd x = T.sd (T.pr x)) :
    ((T.rot (T.pr x)).rot x).potential k + 3 * Nat.log 2 (T.sz x) + 1 ≤
      T.potential k + 3 * Nat.log 2 (((T.rot (T.pr x)).rot x).sz x) := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, -, -, -, -, h1, -⟩ := h.rot_facts hx hk hs
  obtain ⟨hz, -, -, -, -, -, hb, hby, hbz, hb0, h1', h2'⟩ := h.rot_facts hy hyk hsy
  have hv := h.rot hy hyk hsy
  have hxi : x ≠ T.inner (T.pr x) ∧ T.sz x + T.sz (T.inner (T.pr x)) < T.sz (T.pr x) := by
    have h3 := h.lf _ hy hyk
    have h4 := h.rt _ hy hyk
    have h5 := h.side x hx hk
    have h6 := h.sz_children_lt hy hyk
    unfold inner
    split_ifs <;> grind
  have hs' : (T.rot (T.pr x)).sd x ≠ 0 := by simpa [rot_sd, hxi.1, hxy, hxz] using hs
  have hp' : (T.rot (T.pr x)).pr x = T.pr x := by simp [rot_pr, hxi.1, hxy, hxz]
  have hz1 : (T.rot (T.pr x)).sz x = T.sz x := by simp [rot_sz, hxy, hxz]
  have hz2 : (T.rot (T.pr x)).sz (T.pr x) = T.sz (T.pr (T.pr x)) := by simp [rot_sz]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, g1, g2⟩ := hv.rot_facts hx hk hs'
  have p1 := h.potential_rot hy hyk hsy
  have p2 := hv.potential_rot hx hk hs'
  rw [rot_sz, ite_eq_left rfl]
  rw [hp', hz1, hz2] at *
  have h0 := h.sz_pos hx hk
  have q1 := log_add_log_lt (a := T.sz x)
    (b := T.sz (T.pr (T.pr x)) - T.sz (T.pr x) + T.sz (T.inner (T.pr x)))
    (c := T.sz (T.pr (T.pr x))) (by omega) (by omega) (by omega)
  have q2 : Nat.log 2 (T.sz (T.pr (T.pr x)) - T.sz x +
      (T.rot (T.pr x)).sz ((T.rot (T.pr x)).inner x)) ≤ Nat.log 2 (T.sz (T.pr (T.pr x))) :=
    Nat.log_mono_right (by omega)
  have q3 : Nat.log 2 (T.sz x) ≤ Nat.log 2 (T.sz (T.pr x)) := Nat.log_mono_right h1.le
  omega

/-- The step of two rotations for nodes on different sides (zig-zag). -/
theorem Valid.zigzag (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hs : T.sd x ≠ 0)
    (hsy : T.sd (T.pr x) ≠ 0) (he : T.sd x ≠ T.sd (T.pr x)) :
    ((T.rot x).rot x).potential k + 3 * Nat.log 2 (T.sz x) + 1 ≤
      T.potential k + 3 * Nat.log 2 (((T.rot x).rot x).sz x) := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  have hz := h.pr_ne_zero hy hyk hsy
  have hzy := h.sz_lt hy hyk hz
  have hv := h.rot hx hk hs
  have hs' : (T.rot x).sd x ≠ 0 := by simpa [rot_sd] using hsy
  have hp' : (T.rot x).pr x = T.pr (T.pr x) := by simp [rot_pr]
  have hz1 : (T.rot x).sz x = T.sz (T.pr x) := by simp [rot_sz]
  have hz2 : (T.rot x).sz (T.pr (T.pr x)) = T.sz (T.pr (T.pr x)) := by
    simp [rot_sz, hxz.symm, hyz.symm]
  have hxi : (T.rot x).sz ((T.rot x).inner x) + T.sz (T.inner x) < T.sz x := by
    have h3 := h.lf x hx hk
    have h4 := h.rt x hx hk
    have h5 := h.side x hx hk
    have h5' := h.side _ hy hyk
    have h6 := h.sz_children_lt hx hk
    have h7 := h.sz_lf_lt hx hk
    have h8 := h.sz_rt_lt hx hk
    unfold inner
    grind [rot_sd, rot_lf, rot_rt, rot_sz]
  have p1 := h.potential_rot hx hk hs
  have p2 := hv.potential_rot hx hk hs'
  rw [rot_sz, ite_eq_left rfl]
  rw [hp', hz1, hz2] at *
  have h0 := h.sz_pos hx hk
  have q1 := log_add_log_lt (a := T.sz (T.pr x) - T.sz x + T.sz (T.inner x))
    (b := T.sz (T.pr (T.pr x)) - T.sz (T.pr x) + (T.rot x).sz ((T.rot x).inner x))
    (c := T.sz (T.pr (T.pr x))) (by omega) (by omega) (by omega)
  have q3 : Nat.log 2 (T.sz x) ≤ Nat.log 2 (T.sz (T.pr x)) := Nat.log_mono_right h1.le
  have q4 : Nat.log 2 (T.sz (T.pr x)) ≤ Nat.log 2 (T.sz (T.pr (T.pr x))) :=
    Nat.log_mono_right hzy.le
  omega

/-- One step of splaying at a node `x` of positive depth. -/
theorem Valid.step (h : T.Valid k) (hx : x ≠ 0) (hk : x ≤ k) (hd : T.Depth (n + 1) x p S q) :
    Rearranged k x T (T.step x) ∧ (T.step x).Depth (n - 1) x p S q ∧
      (T.step x).potential k + 3 * Nat.log 2 (T.sz x) + (n + 1) / 2 ≤
        T.potential k + 3 * Nat.log 2 ((T.step x).sz x) + (n - 1) / 2 := by
  have hs := hd.1
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := h.rot_facts hx hk hs
  unfold VTree.step
  split_ifs with h3 h4
  · obtain rfl : n = 0 := by
      cases n with
      | zero => rfl
      | succ n => exact absurd h3 hd.2.1
    exact ⟨h.rearranged_rot hx hk hs, hd.rot_self h hx hk, h.zig hx hk hs⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => exact absurd hd.2.1 h3
      | succ n => exact ⟨n, rfl⟩
    have hv := h.rearranged_rot hy hyk h3
    have hd' := hd.rot_parent h hx hk h4
    have hv' : Rearranged k x T (T.rot (T.pr x)) :=
      ⟨hv.valid, hv.roots, fun P hP hPx => hv.same P hP (by rwa [← hP x hx hk hs])⟩
    refine ⟨hv'.trans (hv.valid.rearranged_rot hx hk hd'.1), hd'.rot_self hv.valid hx hk, ?_⟩
    have := h.zigzig hx hk hs h3 h4
    omega
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => exact absurd hd.2.1 h3
      | succ n => exact ⟨n, rfl⟩
    have hv := h.rearranged_rot hx hk hs
    have hd' := hd.rot_self h hx hk
    refine ⟨hv.trans (hv.valid.rearranged_rot hx hk hd'.1), hd'.rot_self hv.valid hx hk, ?_⟩
    have := h.zigzag hx hk hs h3 h4
    omega

end External.SleatorTarjan1983.VTree
