module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Access
public import Goldberg1984.Machine.Compose
public import Goldberg1984.Machine.Notation
public import Mathlib.Tactic.Linarith

/-! # The binary trees in the memory

The arrays of a virtual tree in the memory of the machine: the pointers, the costs of the nodes as
differences to the costs of their parents in the binary trees, and three entries that summarize the
binary tree below a node. These are the node of least cost, the difference between this cost and
that of the node, and the top of the binary tree. The two differences are, up to the sign of the
second one, `Δcost` and `Δmin` of Sleator and Tarjan, "Self-adjusting binary search trees", J. ACM
32 (1985), Section 6. The program `pull` computes the summary of a node from those of its children.
-/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 Function

/-! ### The first node of least cost -/

/-- `m` is the first node of the least cost in the list `l`. -/
def IsFirstMin (c : ℕ → ℝ) (l : List ℕ) (m : ℕ) : Prop :=
  ∃ l₁ l₂, l = l₁ ++ m :: l₂ ∧ (∀ x ∈ l₁, c m < c x) ∧ ∀ x ∈ l₂, c m ≤ c x

namespace IsFirstMin

variable {c c' : ℕ → ℝ} {l l' : List ℕ} {m m' : ℕ} {a : ℝ}

theorem singleton (c : ℕ → ℝ) (m : ℕ) : IsFirstMin c [m] m := ⟨[], [], by simp⟩

theorem mem (h : IsFirstMin c l m) : m ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := h
  simp

theorem le (h : IsFirstMin c l m) : ∀ x ∈ l, c m ≤ c x := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  obtain hx | rfl | hx := hx
  exacts [(h1 x hx).le, le_rfl, h2 x hx]

theorem append_left (h : IsFirstMin c l m) (h' : ∀ x ∈ l', c m ≤ c x) :
    IsFirstMin c (l ++ l') m := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
  refine ⟨l₁, l₂ ++ l', by simp, h1, fun x hx => ?_⟩
  obtain hx | hx := List.mem_append.1 hx
  exacts [h2 x hx, h' x hx]

theorem append_right (h : IsFirstMin c l' m) (h' : ∀ x ∈ l, c m < c x) :
    IsFirstMin c (l ++ l') m := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
  refine ⟨l ++ l₁, l₂, by simp, fun x hx => ?_, h2⟩
  obtain hx | hx := List.mem_append.1 hx
  exacts [h' x hx, h1 x hx]

/-- The first node of least cost does not change when a number is added to all the costs. -/
theorem congr (h : IsFirstMin c l m) (hc : ∀ x ∈ l, c' x = c x + a) : IsFirstMin c' l m := by
  have hm := hc m h.mem
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := h
  refine ⟨l₁, l₂, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hm, hc x (by simp [hx])]
    linarith [h1 x hx]
  · rw [hm, hc x (by simp [hx])]
    linarith [h2 x hx]

end IsFirstMin

/-! ### The arrays -/

/-- The arrays `b.y.l`, `b.y.r`, `b.y.p` and `b.y.s` are the left and the right children, the
parents and the sides of the nodes. -/
structure HoldsTree (s : Memory) (T : VTree) : Prop where
  lf : s.natArray "b.y.l" = T.lf
  rt : s.natArray "b.y.r" = T.rt
  pr : s.natArray "b.y.p" = T.pr
  sd : s.natArray "b.y.s" = T.sd

/-- The array `b.y.c` has the cost of the node `w`: that of a root itself, and for another node its
difference to the cost of the parent. -/
def HoldsCost (s : Memory) (T : VTree) (c : ℕ → ℝ) (w : ℕ) : Prop :=
  s.realArray "b.y.c" w = c w - if T.sd w = 0 then 0 else c (T.pr w)

/-- The arrays `b.y.m`, `b.y.d` and `b.y.t` have the summary of the binary tree below `w`: its first
node of least cost, the difference between this cost and that of `w`, and its first node. -/
structure HoldsSummary (s : Memory) (T : VTree) (c : ℕ → ℝ) (w : ℕ) : Prop where
  min : IsFirstMin c (T.sq w) (s.natArray "b.y.m" w)
  diff : s.realArray "b.y.d" w = c (s.natArray "b.y.m" w) - c w
  top : (T.sq w).head? = some (s.natArray "b.y.t" w)

/-- The memory holds the virtual tree `T` on the nodes `1, …, k`, with the costs `c`. -/
structure Holds (k : ℕ) (s : Memory) (T : VTree) (c : ℕ → ℝ) : Prop where
  tree : HoldsTree s T
  cost : ∀ w, w ≠ 0 → w ≤ k → HoldsCost s T c w
  summary : ∀ w, w ≠ 0 → w ≤ k → HoldsSummary s T c w

/-! ### The summary of a node -/

/-- The part of `pull` for the left child. -/
def pullLeft : Program :=
  .cond (𝟎 <ₙ "b.y.l"⟪"b.y.u"⟫)
    ("b.y.t"⟦"b.y.u"⟧ ≔ "b.y.t"⟪"b.y.l"⟪"b.y.u"⟫⟫ ;;
      "b.y.e" ≔ᵣ "b.y.d"⟪"b.y.l"⟪"b.y.u"⟫⟫ᵣ +ᵣ "b.y.c"⟪"b.y.l"⟪"b.y.u"⟫⟫ᵣ ;;
      .cond (.zero <ᵣ "b.y.e") .skip
        ("b.y.m"⟦"b.y.u"⟧ ≔ "b.y.m"⟪"b.y.l"⟪"b.y.u"⟫⟫ ;; "b.y.d"⟦"b.y.u"⟧ ≔ᵣ "b.y.e"))
    .skip

/-- The part of `pull` for the right child. -/
def pullRight : Program :=
  .cond (𝟎 <ₙ "b.y.r"⟪"b.y.u"⟫)
    ("b.y.e" ≔ᵣ "b.y.d"⟪"b.y.r"⟪"b.y.u"⟫⟫ᵣ +ᵣ "b.y.c"⟪"b.y.r"⟪"b.y.u"⟫⟫ᵣ ;;
      .cond ("b.y.e" <ᵣ "b.y.d"⟪"b.y.u"⟫ᵣ)
        ("b.y.m"⟦"b.y.u"⟧ ≔ "b.y.m"⟪"b.y.r"⟪"b.y.u"⟫⟫ ;; "b.y.d"⟦"b.y.u"⟧ ≔ᵣ "b.y.e") .skip)
    .skip

/-- The summary of the node `b.y.u` from those of its children. -/
def pull : Program :=
  "b.y.m"⟦"b.y.u"⟧ ≔ "b.y.u" ;; "b.y.d"⟦"b.y.u"⟧ ≔ᵣ .zero ;; "b.y.t"⟦"b.y.u"⟧ ≔ "b.y.u" ;;
    pullLeft ;; pullRight

/-- The summaries of the nodes other than `u` are the same in the two memories. -/
def SameSummaries (s s' : Memory) (u : ℕ) : Prop :=
  ∀ w, w ≠ u → s'.natArray "b.y.m" w = s.natArray "b.y.m" w ∧
    s'.realArray "b.y.d" w = s.realArray "b.y.d" w ∧ s'.natArray "b.y.t" w = s.natArray "b.y.t" w

theorem HoldsSummary.congr {s s' : Memory} {T T' : VTree} {c : ℕ → ℝ} {w : ℕ}
    (h : HoldsSummary s T c w) (hq : T'.sq w = T.sq w)
    (h1 : s'.natArray "b.y.m" w = s.natArray "b.y.m" w)
    (h2 : s'.realArray "b.y.d" w = s.realArray "b.y.d" w)
    (h3 : s'.natArray "b.y.t" w = s.natArray "b.y.t" w) : HoldsSummary s' T' c w :=
  ⟨by rw [hq, h1]; exact h.min, by rw [h1, h2]; exact h.diff, by rw [hq, h3]; exact h.top⟩

variable {s : Memory} {T : VTree} {c : ℕ → ℝ} {k u : ℕ}

theorem pullLeft_within {q : List ℕ} (hu : s.nat "b.y.u" = u) (hT : HoldsTree s T)
    (h0 : T.lf u = 0 → q = [])
    (hl : T.lf u ≠ 0 → T.sq (T.lf u) = q ∧ HoldsSummary s T c (T.lf u) ∧
      s.realArray "b.y.c" (T.lf u) = c (T.lf u) - c u)
    (hm : s.natArray "b.y.m" u = u) (hd : s.realArray "b.y.d" u = 0)
    (ht : s.natArray "b.y.t" u = u) :
    Within pullLeft s 6 fun s' => IsFirstMin c (q ++ [u]) (s'.natArray "b.y.m" u) ∧
      s'.realArray "b.y.d" u = c (s'.natArray "b.y.m" u) - c u ∧
      (q ++ [u]).head? = some (s'.natArray "b.y.t" u) ∧ SameSummaries s s' u := by
  apply Within.of_wp
  have hlu : s.natArray "b.y.l" u = T.lf u := by rw [hT.lf]
  rw [pullLeft, wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hb : T.lf u ≠ 0 := by simpa [hu, hlu, Nat.pos_iff_ne_zero] using hb
    obtain ⟨hq, ⟨h1, h2, h3⟩, h4⟩ := hl hb
    rw [hq] at h1 h3
    simp only [wp_seq, wp_setNatArray, wp_setReal, wp_cond, wp_skip, wp_setRealArray]
    refine ⟨by omega, by omega, by omega, fun hb' => ?_, fun hb' => ?_⟩
    · simp [hu, hlu, h2, h4] at hb'
      simp [hu, hlu, hm, hd, SameSummaries]
      refine ⟨(IsFirstMin.singleton c u).append_right fun x hx => ?_, by simp [h3], ?_⟩
      · linarith [h1.le x hx]
      · intro w hw
        simp [hw]
    · simp [hu, hlu, h2, h4] at hb'
      simp [hu, hlu, SameSummaries, h2, h4]
      refine ⟨h1.append_left fun x hx => ?_, by simp [h3], ?_⟩
      · obtain rfl := List.mem_singleton.1 hx
        linarith
      · intro w hw
        simp [hw]
  · have hb : T.lf u = 0 := by simpa [hu, hlu] using hb
    rw [h0 hb, wp_skip]
    refine ⟨by omega, ?_⟩
    simp only [hm, hd, ht]
    exact ⟨IsFirstMin.singleton c u, by simp, rfl, fun w _ => ⟨rfl, rfl, rfl⟩⟩

theorem pullRight_within {q q' : List ℕ} (hu : s.nat "b.y.u" = u) (hT : HoldsTree s T)
    (h0 : T.rt u = 0 → q' = [])
    (hl : T.rt u ≠ 0 → T.sq (T.rt u) = q' ∧ HoldsSummary s T c (T.rt u) ∧
      s.realArray "b.y.c" (T.rt u) = c (T.rt u) - c u)
    (hm : IsFirstMin c q (s.natArray "b.y.m" u))
    (hd : s.realArray "b.y.d" u = c (s.natArray "b.y.m" u) - c u) :
    Within pullRight s 5 fun s' => IsFirstMin c (q ++ q') (s'.natArray "b.y.m" u) ∧
      s'.realArray "b.y.d" u = c (s'.natArray "b.y.m" u) - c u ∧
      SameSummaries s s' u := by
  apply Within.of_wp
  have hlu : s.natArray "b.y.r" u = T.rt u := by rw [hT.rt]
  rw [pullRight, wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hb : T.rt u ≠ 0 := by simpa [hu, hlu, Nat.pos_iff_ne_zero] using hb
    obtain ⟨hq, ⟨h1, h2, h3⟩, h4⟩ := hl hb
    rw [hq] at h1 h3
    simp only [wp_seq, wp_setNatArray, wp_setReal, wp_cond, wp_skip, wp_setRealArray]
    refine ⟨by omega, by omega, fun hb' => ?_, fun hb' => ?_⟩
    · simp [hu, hlu, h2, h4, hd] at hb'
      simp [hu, hlu, SameSummaries, h2, h4]
      refine ⟨h1.append_right fun x hx => ?_, ?_⟩
      · linarith [hm.le x hx]
      · intro w hw
        simp [hw]
    · simp [hu, hlu, h2, h4, hd] at hb'
      simp [hu, hlu, SameSummaries, h2, h4]
      refine ⟨hm.append_left fun x hx => ?_, hd⟩
      linarith [h1.le x hx]
  · have hb : T.rt u = 0 := by simpa [hu, hlu] using hb
    rw [h0 hb, wp_skip]
    refine ⟨by omega, by simpa using hm, hd, fun w _ => ⟨rfl, rfl, rfl⟩⟩

/-- The program `pull` computes the summary of a node when those of its children are correct. -/
theorem pull_within (hv : T.Valid k) (hu : s.nat "b.y.u" = u) (hu0 : u ≠ 0) (huk : u ≤ k)
    (hT : HoldsTree s T) (hc : ∀ w, w ≠ 0 → w ≤ k → HoldsCost s T c w)
    (hs : ∀ w, w ≠ 0 → w ≤ k → T.pr w = u → T.sd w ≠ 0 → HoldsSummary s T c w) :
    Within pull s 14 fun s' => HoldsSummary s' T c u ∧ SameSummaries s s' u := by
  have hlk := hv.lf_le u hu0 huk
  have hrk := hv.rt_le u hu0 huk
  have hl1 : T.lf u ≠ u := by
    intro e
    have := hv.sz_lf_lt hu0 huk
    rw [e] at this
    omega
  have hr1 : T.rt u ≠ u := by
    intro e
    have := hv.sz_rt_lt hu0 huk
    rw [e] at this
    omega
  have hcl : T.lf u ≠ 0 → s.realArray "b.y.c" (T.lf u) = c (T.lf u) - c u := fun h0 => by
    obtain ⟨h1, h2⟩ := hv.lf u hu0 huk h0
    simpa [HoldsCost, h1, h2] using hc _ h0 hlk
  have hcr : T.rt u ≠ 0 → s.realArray "b.y.c" (T.rt u) = c (T.rt u) - c u := fun h0 => by
    obtain ⟨h1, h2⟩ := hv.rt u hu0 huk h0
    simpa [HoldsCost, h1, h2] using hc _ h0 hrk
  have hsl : T.lf u ≠ 0 → HoldsSummary s T c (T.lf u) := fun h0 => by
    obtain ⟨h1, h2⟩ := hv.lf u hu0 huk h0
    exact hs _ h0 hlk h1 (by omega)
  have hsr : T.rt u ≠ 0 → HoldsSummary s T c (T.rt u) := fun h0 => by
    obtain ⟨h1, h2⟩ := hv.rt u hu0 huk h0
    exact hs _ h0 hrk h1 (by omega)
  apply Within.of_wp
  simp only [pull, wp_seq, wp_setNatArray, wp_setRealArray]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine (pullLeft_within (T := T) (c := c) (u := u) (q := T.sq (T.lf u)) (by simpa using hu)
    ⟨by simpa using hT.lf, by simpa using hT.rt, by simpa using hT.pr, by simpa using hT.sd⟩
    (fun h => by rw [h, hv.sq_zero])
    (fun h => ⟨rfl, (hsl h).congr rfl (by simp [hu, hl1]) (by simp [hu, hl1])
      (by simp [hu, hl1]), by simpa using hcl h⟩)
    (by simp [hu]) (by simp [hu]) (by simp [hu])).wp (by omega) ?_
  rintro s₁ k₁ ⟨a1, a2, a3, a4⟩ hf hk₁
  have hT₁ : HoldsTree s₁ T :=
    ⟨by simpa using (hf.natArray "b.y.l" (by decide)).trans (by simpa using hT.lf),
      by simpa using (hf.natArray "b.y.r" (by decide)).trans (by simpa using hT.rt),
      by simpa using (hf.natArray "b.y.p" (by decide)).trans (by simpa using hT.pr),
      by simpa using (hf.natArray "b.y.s" (by decide)).trans (by simpa using hT.sd)⟩
  have hc₁ := hf.realArray "b.y.c" (by decide)
  have hu₁ := hf.nat "b.y.u" (by decide)
  refine (pullRight_within (T := T) (c := c) (u := u) (q := T.sq (T.lf u) ++ [u])
    (q' := T.sq (T.rt u)) (by rw [hu₁]; simpa using hu) hT₁
    (fun h => by rw [h, hv.sq_zero])
    (fun h => ⟨rfl, (hsr h).congr rfl (by simp [(a4 _ hr1).1, hu, hr1])
      (by simp [(a4 _ hr1).2.1, hu, hr1]) (by simp [(a4 _ hr1).2.2, hu, hr1]),
      by rw [hc₁]; simpa using hcr h⟩) a1 a2).wp (by omega) ?_
  rintro s₂ k₂ ⟨b1, b2, b3⟩ hf₂ -
  have ht₂ := hf₂.natArray "b.y.t" (by decide)
  refine ⟨⟨by rw [hv.sq u hu0 huk]; simpa using b1, b2, ?_⟩, fun w hw => ?_⟩
  · rw [hv.sq u hu0 huk, ht₂, ← a3]
    cases T.sq (T.lf u) <;> simp
  · obtain ⟨c1, c2, c3⟩ := a4 w hw
    obtain ⟨d1, d2, d3⟩ := b3 w hw
    refine ⟨d1.trans (c1.trans ?_), d2.trans (c2.trans ?_), d3.trans (c3.trans ?_)⟩ <;>
      simp [hu, hw]

end External.SleatorTarjan1983
