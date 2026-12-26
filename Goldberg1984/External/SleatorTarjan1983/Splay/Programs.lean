module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Memory

/-! # The programs for rotations and splaying

The program `rotProg` rotates the node `b.y.x` and corrects the differences of the costs and the
summaries, in constant time. The program `splayProg` moves this node to the root of its binary tree
by the steps of the access lemma, in a time proportional to its depth. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 Function

/-- The grandparent `b.y.z` of `b.y.x` gets this node as a child in the place of its parent, whose
side is `b.y.q`. -/
def hang : Program :=
  .cond ("b.y.q" =ₙ 𝟏) ("b.y.l"⟦"b.y.z"⟧ ≔ "b.y.x")
    (.cond ("b.y.q" =ₙ .succ 𝟏) ("b.y.r"⟦"b.y.z"⟧ ≔ "b.y.x") .skip)

/-- The changes of the children in a rotation. -/
def rotChildren : Program :=
  .cond ("b.y.s"⟪"b.y.x"⟫ =ₙ 𝟏)
    ("b.y.b" ≔ "b.y.r"⟪"b.y.x"⟫ ;; hang ;; "b.y.l"⟦"b.y.y"⟧ ≔ "b.y.b" ;;
      "b.y.r"⟦"b.y.x"⟧ ≔ "b.y.y" ;; "b.y.h" ≔ .succ 𝟏)
    ("b.y.b" ≔ "b.y.l"⟪"b.y.x"⟫ ;; hang ;; "b.y.r"⟦"b.y.y"⟧ ≔ "b.y.b" ;;
      "b.y.l"⟦"b.y.x"⟧ ≔ "b.y.y" ;; "b.y.h" ≔ 𝟏)

/-- The changes of the parents, of the sides and of the differences of the costs in a rotation. -/
def rotParents : Program :=
  "b.y.s"⟦"b.y.b"⟧ ≔ "b.y.s"⟪"b.y.x"⟫ ;; "b.y.s"⟦"b.y.y"⟧ ≔ "b.y.h" ;;
    "b.y.s"⟦"b.y.x"⟧ ≔ "b.y.q" ;; "b.y.p"⟦"b.y.b"⟧ ≔ "b.y.y" ;; "b.y.p"⟦"b.y.y"⟧ ≔ "b.y.x" ;;
    "b.y.p"⟦"b.y.x"⟧ ≔ "b.y.z" ;; "b.y.e" ≔ᵣ "b.y.c"⟪"b.y.x"⟫ᵣ ;;
    "b.y.f" ≔ᵣ "b.y.c"⟪"b.y.y"⟫ᵣ ;; "b.y.c"⟦"b.y.b"⟧ ≔ᵣ "b.y.c"⟪"b.y.b"⟫ᵣ +ᵣ "b.y.e" ;;
    "b.y.c"⟦"b.y.y"⟧ ≔ᵣ .zero -ᵣ "b.y.e" ;; "b.y.c"⟦"b.y.x"⟧ ≔ᵣ "b.y.e" +ᵣ "b.y.f"

/-- The rotation of `b.y.x` without the summaries. -/
def rotPointers : Program :=
  "b.y.y" ≔ "b.y.p"⟪"b.y.x"⟫ ;; "b.y.z" ≔ "b.y.p"⟪"b.y.y"⟫ ;; "b.y.q" ≔ "b.y.s"⟪"b.y.y"⟫ ;;
    rotChildren ;; rotParents

/-- The rotation of the node `b.y.x`. -/
def rotProg : Program :=
  rotPointers ;; "b.y.u" ≔ "b.y.y" ;; pull ;; "b.y.u" ≔ "b.y.x" ;; pull

variable {s : Memory} {T : VTree} {c : ℕ → ℝ} {k x : ℕ}

theorem rotChildren_within (hT : HoldsTree s T) (hx : s.nat "b.y.x" = x)
    (hy : s.nat "b.y.y" = T.pr x) (hz : s.nat "b.y.z" = T.pr (T.pr x))
    (hq : s.nat "b.y.q" = T.sd (T.pr x)) :
    Within rotChildren s 8 fun s' => s'.natArray "b.y.l" = (T.rot x).lf ∧
      s'.natArray "b.y.r" = (T.rot x).rt ∧ s'.nat "b.y.b" = T.inner x ∧
      s'.nat "b.y.h" = if T.sd x = 1 then 2 else 1 := by
  apply Within.of_wp
  have h1 : s.natArray "b.y.s" x = T.sd x := by rw [hT.sd]
  rw [rotChildren, wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩ <;> simp [hx, h1] at hb <;>
    simp only [hang, wp_seq, wp_setNatArray, wp_setNat, wp_cond, wp_skip] <;>
    simp [hx, hy, hz, hq, hT.lf, hT.rt, VTree.rot, VTree.inner, hb] <;> grind

theorem rotParents_within (hp : s.natArray "b.y.p" = T.pr) (hs : s.natArray "b.y.s" = T.sd)
    (hx : s.nat "b.y.x" = x) (hy : s.nat "b.y.y" = T.pr x) (hz : s.nat "b.y.z" = T.pr (T.pr x))
    (hq : s.nat "b.y.q" = T.sd (T.pr x)) (hb : s.nat "b.y.b" = T.inner x)
    (hh : s.nat "b.y.h" = if T.sd x = 1 then 2 else 1) :
    Within rotParents s 11 fun s' => s'.natArray "b.y.p" = (T.rot x).pr ∧
      s'.natArray "b.y.s" = (T.rot x).sd ∧ s'.realArray "b.y.c" =
        update (update (update (s.realArray "b.y.c") (T.inner x)
          (s.realArray "b.y.c" (T.inner x) + s.realArray "b.y.c" x)) (T.pr x)
          (0 - s.realArray "b.y.c" x)) x
            (s.realArray "b.y.c" x + s.realArray "b.y.c" (T.pr x)) := by
  apply Within.of_wp
  simp only [rotParents, wp_seq, wp_setNatArray, wp_setReal, wp_setRealArray]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, ?_⟩
  simp [hp, hs, hx, hy, hz, hq, hb, hh, VTree.rot]

/-- The differences of the costs after a rotation. -/
theorem holdsCost_rot {s' : Memory} (hv : T.Valid k) (hx0 : x ≠ 0) (hxk : x ≤ k)
    (hs : T.sd x ≠ 0) (hc : ∀ w, w ≠ 0 → w ≤ k → HoldsCost s T c w)
    (he : s'.realArray "b.y.c" =
        update (update (update (s.realArray "b.y.c") (T.inner x)
          (s.realArray "b.y.c" (T.inner x) + s.realArray "b.y.c" x)) (T.pr x)
          (0 - s.realArray "b.y.c" x)) x (s.realArray "b.y.c" x + s.realArray "b.y.c" (T.pr x))) :
    ∀ w, w ≠ 0 → w ≤ k → HoldsCost s' (T.rot x) c w := by
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, h1, h2⟩ := hv.rot_facts hx0 hxk hs
  have cx : s.realArray "b.y.c" x = c x - c (T.pr x) := by
    simpa [HoldsCost, hs] using hc x hx0 hxk
  have cy := hc _ hy hyk
  unfold HoldsCost at cy
  intro w hw hwk
  unfold HoldsCost
  rw [he, VTree.rot_sd, VTree.rot_pr]
  by_cases e1 : w = x
  · subst e1
    simp only [update_self, ite_eq_left, cx, cy]
    ring
  rw [update_of_ne e1, ite_eq_right e1, ite_eq_right e1]
  by_cases e2 : w = T.pr x
  · rw [e2, update_self, ite_eq_left rfl, ite_eq_left rfl, cx]
    split_ifs <;> simp_all
  rw [update_of_ne e2, ite_eq_right e2, ite_eq_right e2]
  by_cases e3 : w = T.inner x
  · have h3 : T.sd (T.inner x) ≠ 0 := by
      have h4 := hv.lf x hx0 hxk
      have h5 := hv.rt x hx0 hxk
      unfold VTree.inner at e3 ⊢
      split_ifs at e3 ⊢ <;> grind
    have cb := hc w hw hwk
    unfold HoldsCost at cb
    rw [e3, ite_eq_right h3, (hb0 (e3 ▸ hw)).1] at cb
    rw [e3, update_self, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hs, cb, cx]
    ring
  · rw [update_of_ne e3, ite_eq_right e3, ite_eq_right e3]
    exact hc w hw hwk

theorem rotPointers_within (hv : T.Valid k) (hx0 : x ≠ 0) (hxk : x ≤ k) (hs : T.sd x ≠ 0)
    (hT : HoldsTree s T) (hc : ∀ w, w ≠ 0 → w ≤ k → HoldsCost s T c w)
    (hx : s.nat "b.y.x" = x) :
    Within rotPointers s 22 fun s' => HoldsTree s' (T.rot x) ∧
      (∀ w, w ≠ 0 → w ≤ k → HoldsCost s' (T.rot x) c w) ∧ s'.nat "b.y.y" = T.pr x := by
  apply Within.of_wp
  simp only [rotPointers, wp_seq, wp_setNat]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine (rotChildren_within (T := T) (x := x)
    ⟨by simpa using hT.lf, by simpa using hT.rt, by simpa using hT.pr, by simpa using hT.sd⟩
    (by simpa using hx) (by simp [hx, hT.pr]) (by simp [hx, hT.pr]) (by simp [hx, hT.pr, hT.sd])).wp
    (by omega) ?_
  rintro s₁ k₁ ⟨a1, a2, a3, a4⟩ hf hk₁
  have b1 := hf.natArray "b.y.p" (by decide)
  have b2 := hf.natArray "b.y.s" (by decide)
  have b3 := hf.nat "b.y.x" (by decide)
  have b4 := hf.nat "b.y.y" (by decide)
  have b5 := hf.nat "b.y.z" (by decide)
  have b6 := hf.nat "b.y.q" (by decide)
  have b7 := hf.realArray "b.y.c" (by decide)
  refine (rotParents_within (T := T) (x := x) (by simpa [hT.pr] using b1)
    (by simpa [hT.sd] using b2) (by simpa [hx] using b3) (by simpa [hx, hT.pr] using b4)
    (by simpa [hx, hT.pr] using b5) (by simpa [hx, hT.pr, hT.sd] using b6) a3 a4).wp (by omega) ?_
  rintro s₂ k₂ ⟨c1, c2, c3⟩ hf₂ -
  have d1 := hf₂.natArray "b.y.l" (by decide)
  have d2 := hf₂.natArray "b.y.r" (by decide)
  have d3 := hf₂.nat "b.y.y" (by decide)
  rw [b7] at c3
  exact ⟨⟨d1.trans a1, d2.trans a2, c1, c2⟩, holdsCost_rot hv hx0 hxk hs hc (by simpa using c3),
    by simpa [hx, hT.pr] using d3.trans b4⟩

/-- The rotation of `b.y.x` in the memory. -/
theorem rotProg_within (hv : T.Valid k) (hx0 : x ≠ 0) (hxk : x ≤ k) (hs : T.sd x ≠ 0)
    (h : Holds k s T c) (hx : s.nat "b.y.x" = x) :
    Within rotProg s 52 fun s' => Holds k s' (T.rot x) c := by
  have hv' := hv.rot hx0 hxk hs
  obtain ⟨hy, hyk, hxy, hxz, hyz, hzk, hb, hbx, hby, hb0, -, -⟩ := hv.rot_facts hx0 hxk hs
  apply Within.of_wp
  rw [rotProg, wp_seq]
  refine (rotPointers_within hv hx0 hxk hs h.tree h.cost hx).wp (by omega) ?_
  rintro s₁ k₁ ⟨a1, a2, a3⟩ hf₁ hk₁
  have b1 := hf₁.natArray "b.y.m" (by decide)
  have b2 := hf₁.realArray "b.y.d" (by decide)
  have b3 := hf₁.natArray "b.y.t" (by decide)
  have b4 := hf₁.nat "b.y.x" (by decide)
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  refine (pull_within (T := T.rot x) (c := c) (u := T.pr x) hv' (by simpa using a3) hy hyk
    ⟨by simpa using a1.lf, by simpa using a1.rt, by simpa using a1.pr, by simpa using a1.sd⟩
    (by simpa [HoldsCost] using a2) ?_).wp (by omega) ?_
  · intro w hw hwk hpw hsw
    have e1 : w ≠ x := by
      rintro rfl
      rw [VTree.rot_pr, ite_eq_left rfl] at hpw
      exact hyz hpw.symm
    have e2 : w ≠ T.pr x := by
      rintro rfl
      have := hv'.sz_lt hw hwk (by rw [hpw]; exact hw)
      rw [hpw] at this
      exact lt_irrefl _ this
    exact (h.summary w hw hwk).congr (by simp [VTree.rot_sq, e1, e2]) (by simp [b1])
      (by simp [b2]) (by simp [b3])
  rintro s₂ k₂ ⟨c1, c2⟩ hf₂ hk₂
  have d1 := hf₂.natArray "b.y.l" (by decide)
  have d2 := hf₂.natArray "b.y.r" (by decide)
  have d3 := hf₂.natArray "b.y.p" (by decide)
  have d4 := hf₂.natArray "b.y.s" (by decide)
  have d5 := hf₂.realArray "b.y.c" (by decide)
  have d6 := hf₂.nat "b.y.x" (by decide)
  simp only [Memory.natArray_setNat, Memory.realArray_setNat] at d1 d2 d3 d4 d5
  have hx₂ : s₂.nat "b.y.x" = x := by simpa [b4, hx] using d6
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  refine (pull_within (T := T.rot x) (c := c) (u := x) hv' (by simpa using hx₂) hx0 hxk
    ⟨by simpa [d1] using a1.lf, by simpa [d2] using a1.rt, by simpa [d3] using a1.pr,
      by simpa [d4] using a1.sd⟩
    (by simpa [HoldsCost, d5] using a2) ?_).wp (by omega) ?_
  · intro w hw hwk hpw hsw
    by_cases e2 : w = T.pr x
    · subst e2
      exact c1.congr rfl (by simp) (by simp) (by simp)
    have e1 : w ≠ x := by
      rintro rfl
      have := hv'.sz_lt hw hwk (by rw [hpw]; exact hw)
      rw [hpw] at this
      exact lt_irrefl _ this
    obtain ⟨c3, c4, c5⟩ := c2 w e2
    exact (h.summary w hw hwk).congr (by simp [VTree.rot_sq, e1, e2]) (by simp [b1, c3])
      (by simp [b2, c4]) (by simp [b3, c5])
  rintro s₃ k₃ ⟨g1, g2⟩ hf₃ -
  have i1 := hf₃.natArray "b.y.l" (by decide)
  have i2 := hf₃.natArray "b.y.r" (by decide)
  have i3 := hf₃.natArray "b.y.p" (by decide)
  have i4 := hf₃.natArray "b.y.s" (by decide)
  have i5 := hf₃.realArray "b.y.c" (by decide)
  simp only [Memory.natArray_setNat, Memory.realArray_setNat] at i1 i2 i3 i4 i5
  refine ⟨⟨by rw [i1, d1, a1.lf], by rw [i2, d2, a1.rt], by rw [i3, d3, a1.pr],
    by rw [i4, d4, a1.sd]⟩, ?_, fun w hw hwk => ?_⟩
  · simpa [HoldsCost, i5, d5] using a2
  · by_cases e1 : w = x
    · subst e1
      exact g1
    obtain ⟨g3, g4, g5⟩ := g2 w e1
    simp only [Memory.natArray_setNat, Memory.realArray_setNat] at g3 g4 g5
    by_cases e2 : w = T.pr x
    · subst e2
      exact c1.congr rfl g3 g4 g5
    obtain ⟨c3, c4, c5⟩ := c2 w e2
    exact (h.summary w hw hwk).congr (by simp [VTree.rot_sq, e1, e2]) (by simp [b1, c3, g3])
      (by simp [b2, c4, g4]) (by simp [b3, c5, g5])

/-! ### Splaying -/

/-- One step of splaying at `b.y.x`. -/
def stepProg : Program :=
  "b.y.y" ≔ "b.y.p"⟪"b.y.x"⟫ ;;
    .cond ("b.y.s"⟪"b.y.y"⟫ =ₙ 𝟎) .skip
      (.cond ("b.y.s"⟪"b.y.x"⟫ =ₙ "b.y.s"⟪"b.y.y"⟫)
        ("b.y.w" ≔ "b.y.x" ;; "b.y.x" ≔ "b.y.y" ;; rotProg ;; "b.y.x" ≔ "b.y.w")
        rotProg) ;;
    rotProg

/-- The node `b.y.x` moves to the root of its binary tree. -/
def splayProg : Program := .loop (𝟎 <ₙ "b.y.s"⟪"b.y.x"⟫) stepProg

theorem Holds.congr {s' : Memory} (h : Holds k s T c)
    (h1 : ∀ a ∈ ["b.y.l", "b.y.r", "b.y.p", "b.y.s", "b.y.m", "b.y.t"],
      s'.natArray a = s.natArray a)
    (h2 : ∀ a ∈ ["b.y.c", "b.y.d"], s'.realArray a = s.realArray a) : Holds k s' T c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1 h2
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1
  obtain ⟨e7, e8⟩ := h2
  refine ⟨⟨e1.trans h.tree.lf, e2.trans h.tree.rt, e3.trans h.tree.pr, e4.trans h.tree.sd⟩, ?_,
    fun w hw hwk => (h.summary w hw hwk).congr rfl (by rw [e5]) (by rw [e8]) (by rw [e6])⟩
  have := h.cost
  simpa [HoldsCost, e7] using this

theorem stepProg_within {n p S : ℕ} {q : List ℕ} (hv : T.Valid k) (hx0 : x ≠ 0) (hxk : x ≤ k)
    (hd : T.Depth (n + 1) x p S q) (h : Holds k s T c) (hx : s.nat "b.y.x" = x) :
    Within stepProg s 110 fun s' => Holds k s' (T.step x) c ∧ s'.nat "b.y.x" = x := by
  have hs := hd.1
  have hy := hv.pr_ne_zero hx0 hxk hs
  have hyk := hv.pr_le x hx0 hxk
  have p1 : s.natArray "b.y.p" x = T.pr x := by rw [h.tree.pr]
  have p2 : ∀ w, s.natArray "b.y.s" w = T.sd w := fun w => by rw [h.tree.sd]
  apply Within.of_wp
  simp only [stepProg, wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hb : T.sd (T.pr x) = 0 := by simpa [hx, p1, p2] using hb
    rw [wp_skip]
    refine ⟨by omega, (rotProg_within hv hx0 hxk hs (h.congr (by simp) (by simp))
      (by simpa using hx)).wp (by omega) fun s₁ k₁ h₁ hf₁ _ => ?_⟩
    rw [VTree.step, ite_eq_left hb]
    exact ⟨h₁, by simpa [hx] using hf₁.nat "b.y.x" (by decide)⟩
  have hb : T.sd (T.pr x) ≠ 0 := by simpa [hx, p1, p2] using hb
  rw [wp_cond]
  refine ⟨by omega, fun hb' => ?_, fun hb' => ?_⟩
  · have hb' : T.sd x = T.sd (T.pr x) := by simpa [hx, p1, p2] using hb'
    simp only [wp_seq, wp_setNat]
    refine ⟨by omega, by omega, (rotProg_within hv hy hyk hb (h.congr (by simp) (by simp))
      (by simp [hx, p1])).wp (by omega) fun s₁ k₁ h₁ hf₁ hk₁ => ?_⟩
    have hw : s₁.nat "b.y.w" = x := by simpa [hx] using hf₁.nat "b.y.w" (by decide)
    have hs' : (T.rot (T.pr x)).sd x ≠ 0 := by
      cases n with
      | zero => exact absurd hd.2.1 hb
      | succ n => exact (hd.rot_parent hv hx0 hxk hb').1
    rw [wp_setNat]
    refine ⟨by omega, (rotProg_within (hv.rot hy hyk hb) hx0 hxk hs'
      (h₁.congr (by simp) (by simp)) (by simpa using hw)).wp (by omega) fun s₂ k₂ h₂ hf₂ _ => ?_⟩
    rw [VTree.step, ite_eq_right hb, ite_eq_left hb']
    exact ⟨h₂, by simpa [hw] using hf₂.nat "b.y.x" (by decide)⟩
  · have hb' : T.sd x ≠ T.sd (T.pr x) := by simpa [hx, p1, p2] using hb'
    refine (rotProg_within hv hx0 hxk hs (h.congr (by simp) (by simp))
      (by simpa using hx)).wp (by omega) fun s₁ k₁ h₁ hf₁ hk₁ => ?_
    have hx₁ : s₁.nat "b.y.x" = x := by simpa [hx] using hf₁.nat "b.y.x" (by decide)
    refine (rotProg_within (hv.rot hx0 hxk hs) hx0 hxk (by simpa [VTree.rot_sd] using hb) h₁
      hx₁).wp (by omega) fun s₂ k₂ h₂ hf₂ _ => ?_
    rw [VTree.step, ite_eq_right hb, ite_eq_right hb']
    exact ⟨h₂, (hf₂.nat "b.y.x" (by decide)).trans hx₁⟩

/-- `T'` is the virtual tree after splaying `x` in `T`, when the binary tree of `x` has a root with
the parent `p`, the size `S` and the list `q`. -/
structure Splayed (k x p S : ℕ) (q : List ℕ) (T T' : VTree) : Prop extends
    T.Rearranged k x T' where
  sd : T'.sd x = 0
  pr : T'.pr x = p
  sz : T'.sz x = S
  sq : T'.sq x = q

/-- Splaying takes a time proportional to the depth, and half the depth is paid by the potential and
three times the increase of the rank of the node. -/
theorem splayProg_within {n p S : ℕ} {q : List ℕ} (hv : T.Valid k) (hx0 : x ≠ 0) (hxk : x ≤ k)
    (hd : T.Depth n x p S q) (h : Holds k s T c) (hx : s.nat "b.y.x" = x) :
    Within splayProg s (111 * n + 1) fun s' => ∃ T', Splayed k x p S q T T' ∧ Holds k s' T' c ∧
      s'.nat "b.y.x" = x ∧
        T'.potential k + 3 * Nat.log 2 (T.sz x) + n / 2 ≤ T.potential k + 3 * Nat.log 2 S := by
  apply Within.of_wp
  rw [splayProg]
  refine wp_loop (fun s' k' => ∃ m T', T'.Depth m x p S q ∧ VTree.Rearranged k x T T' ∧
    Holds k s' T' c ∧ s'.nat "b.y.x" = x ∧ 111 * m + 1 ≤ k' ∧
    T'.potential k + 3 * Nat.log 2 (T.sz x) + n / 2 ≤
      T.potential k + 3 * Nat.log 2 (T'.sz x) + m / 2)
    ⟨n, T, hd, .refl hv, h, hx, le_rfl, le_rfl⟩ ?_
  rintro s₁ k₁ ⟨m, T₁, hd₁, hr₁, h₁, hx₁, hk₁, hφ₁⟩
  have p2 : s₁.natArray "b.y.s" x = T₁.sd x := by rw [h₁.tree.sd]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hb : T₁.sd x ≠ 0 := by simpa [hx₁, p2, Nat.pos_iff_ne_zero] using hb
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
      cases m with
      | zero => exact absurd hd₁.1 hb
      | succ m => exact ⟨m, rfl⟩
    refine (stepProg_within hr₁.valid hx0 hxk hd₁ h₁ hx₁).wp (by omega) ?_
    rintro s₂ k₂ ⟨h₂, hx₂⟩ - hk₂
    obtain ⟨hr₂, hd₂, hφ₂⟩ := hr₁.valid.step hx0 hxk hd₁
    exact ⟨m - 1, _, hd₂, hr₁.trans hr₂, h₂, hx₂, by omega, by omega⟩
  · have hb : T₁.sd x = 0 := by simpa [hx₁, p2] using hb
    cases m with
    | succ m => exact absurd hb hd₁.1
    | zero =>
      obtain ⟨d1, d2, d3, d4⟩ := hd₁
      rw [d3] at hφ₁
      exact ⟨T₁, ⟨hr₁, d1, d2, d3, d4⟩, h₁, hx₁, by omega⟩

end External.SleatorTarjan1983
