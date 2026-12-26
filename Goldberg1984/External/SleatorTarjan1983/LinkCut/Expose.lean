module

public import Goldberg1984.External.SleatorTarjan1983.Splay.Programs
public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Paths

/-! # The program expose

The program `exposeProg` makes a single solid path of the path from the node `b.y.v` to the root of
its tree, and moves this node to the root of the virtual tree. It splays the node, makes the edge
above its solid path solid, and goes on at the parent of this path; at the end it splays the node
again. This is the splaying in a virtual tree of "Self-adjusting binary search trees" (Sleator and
Tarjan, J. ACM 32 (1985), Section 6).

Departure from this article: the first round also cuts off the part of the solid path below the
node, as the operation `expose` of "A data structure for dynamic trees" does (Sleator and Tarjan, J.
Comput. System Sci. 26 (1983), Section 3). The binary tree of the node has then only the nodes of
the path to the root, so that the least cost and the addition of a cost concern the whole tree.

The time is analyzed as in the article of 1985. The increases of the ranks in the first phase add up
to at most the rank of the root. Each round takes a constant time more, which this sum does not pay.
The number of the rounds is the depth of the node at the end of the first phase, plus one, and the
last splaying pays for them. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 Function

/-! ### Exact running times -/

/-- The program `P`, started on `s`, halts, with a memory and a number of steps that satisfy `R`. -/
def Takes (P : Program) (s : Memory) (R : Memory → ℕ → Prop) : Prop :=
  ∃ t q s', Runs P s t q s' ∧ R s' t

section Takes

variable {P P' : Program} {s : Memory} {R R' : Memory → ℕ → Prop} {b : Test}

theorem Takes.mono (h : Takes P s R) (hR : ∀ s' t, R s' t → R' s' t) : Takes P s R' := by
  obtain ⟨t, q, s', hr, hs⟩ := h
  exact ⟨t, q, s', hr, hR _ _ hs⟩

theorem _root_.Goldberg1984.Within.takes {T : ℕ} {R : Memory → Prop} (h : Within P s T R) :
    Takes P s fun s' t => t ≤ T ∧ R s' ∧ Frame P s s' := by
  obtain ⟨t, q, s', hr, ht, hs⟩ := h
  exact ⟨t, q, s', hr, ht, hs, hr.frame⟩

theorem Takes.seq (h : Takes P s R)
    (h' : ∀ s' t, R s' t → Takes P' s' fun s'' t' => R' s'' (t + t')) : Takes (P ;; P') s R' := by
  obtain ⟨t, q, s', hr, hs⟩ := h
  obtain ⟨t', q', s'', hr', hs'⟩ := h' s' t hs
  exact ⟨_, _, _, .seq hr hr', hs'⟩

/-- The rule of loops: the invariant `I s n t` speaks of the memory, of a number `n` that decreases
in each iteration, and of the number `t` of steps so far. -/
theorem Takes.loop (I : Memory → ℕ → ℕ → Prop) {n t₀ : ℕ} (hI : I s n t₀)
    (step : ∀ s n t, I s n t → b.Holds s →
      Takes P s fun s' t' => ∃ n' < n, I s' n' (t + t' + 1))
    (stop : ∀ s n t, I s n t → ¬ b.Holds s → R s (t + 1)) :
    Takes (.loop b P) s fun s' t => R s' (t₀ + t) := by
  induction n using Nat.strong_induction_on generalizing s t₀ with
  | _ n ih =>
    by_cases hb : b.Holds s
    · obtain ⟨t', q, s', hr, n', hn, hI'⟩ := step s n t₀ hI hb
      obtain ⟨t'', q', s'', hr', hR⟩ := ih n' hn hI'
      refine ⟨_, _, _, .loopTrue hb hr hr', ?_⟩
      convert hR using 1
      omega
    · exact ⟨_, _, _, .loopFalse hb, stop s n t₀ hI hb⟩

theorem Takes.setNat {x : String} {e : NatExpr}
    (h : Takes P (s.setNat x (e.eval s)) fun s' t => R s' (1 + t)) : Takes (x ≔ e ;; P) s R := by
  obtain ⟨t, q, s', hr, hs⟩ := h
  exact ⟨_, _, _, .seq (.setNat ..) hr, hs⟩

end Takes

/-! ### A splice in the memory -/

/-- The node `b.y.a` becomes the right child of the root `b.y.x` of a binary tree. -/
def splicePointers : Program :=
  "b.y.b" ≔ "b.y.r"⟪"b.y.x"⟫ ;; "b.y.s"⟦"b.y.b"⟧ ≔ 𝟎 ;;
    "b.y.c"⟦"b.y.b"⟧ ≔ᵣ "b.y.c"⟪"b.y.b"⟫ᵣ +ᵣ "b.y.c"⟪"b.y.x"⟫ᵣ ;;
    "b.y.r"⟦"b.y.x"⟧ ≔ "b.y.a" ;; "b.y.s"⟦"b.y.a"⟧ ≔ .succ 𝟏 ;;
    "b.y.c"⟦"b.y.a"⟧ ≔ᵣ "b.y.c"⟪"b.y.a"⟫ᵣ -ᵣ "b.y.c"⟪"b.y.x"⟫ᵣ ;; "b.y.u" ≔ "b.y.x"

/-- The splice at `b.y.x`, with the summary of this node. -/
def spliceProg : Program := splicePointers ;; pull

variable {s : Memory} {T : VTree} {c : ℕ → ℝ} {f : ℕ → ℕ} {k x a v : ℕ}

/-- The differences of the costs after a splice. -/
theorem holdsCost_splice {s' : Memory} (hv : T.Valid k) (hsp : VTree.CanSplice k T x a)
    (hc : ∀ w, w ≠ 0 → w ≤ k → HoldsCost s T c w) {C : ℕ → ℝ} (hC : s.realArray "b.y.c" = C)
    {C' : ℕ → ℝ} (hC' : C' = update C (T.rt x) (C (T.rt x) + C x))
    (he : s'.realArray "b.y.c" = update C' a (C' a - C' x)) :
    ∀ w, w ≠ 0 → w ≤ k → HoldsCost s' (T.splice x a) c w := by
  have hax := hsp.ne hv
  obtain ⟨hx0, hxk, hs, hak, ha0, hap⟩ := hsp
  have hrx := hv.rt x hx0 hxk
  intro w hw hwk
  have cw := hc w hw hwk
  have cx := hc x hx0 hxk
  unfold HoldsCost at cw cx ⊢
  rw [ite_eq_left hs] at cx
  rw [hC] at cw cx
  rw [he, hC']
  simp only [VTree.splice, update_apply]
  grind

theorem spliceProg_within (hv : T.Valid k) (hsp : VTree.CanSplice k T x a) (h : Holds k s T c)
    (hx : s.nat "b.y.x" = x) (ha : s.nat "b.y.a" = a) :
    Within spliceProg s 21 fun s' => Holds k s' (T.splice x a) c := by
  have hv' := hv.splice hsp
  have hx0 := hsp.ne_zero
  have hxk := hsp.le
  have p1 : s.natArray "b.y.r" x = T.rt x := by rw [h.tree.rt]
  apply Within.of_wp
  rw [spliceProg, wp_seq]
  simp only [splicePointers, wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine (pull_within (T := T.splice x a) (c := c) (u := x) hv' (by simp [hx]) hx0 hxk
    ⟨by simp [VTree.splice, h.tree.lf], by simp [VTree.splice, h.tree.rt, hx, ha],
      by simp [VTree.splice, h.tree.pr], by simp [VTree.splice, h.tree.sd, hx, ha, p1]⟩
    ?_ ?_).wp (by omega) ?_
  · exact holdsCost_splice hv hsp h.cost rfl rfl (by simp [hx, ha, p1])
  · intro w hw hwk hpw hsw
    have e1 : w ≠ x := by
      rintro rfl
      have := hv'.sz_lt hw hwk (by rw [hpw]; exact hw)
      rw [hpw] at this
      exact lt_irrefl _ this
    exact (h.summary w hw hwk).congr (by simp [VTree.splice, e1]) (by simp) (by simp) (by simp)
  rintro s₁ k₁ ⟨a1, a2⟩ hf -
  have d1 := hf.natArray "b.y.l" (by decide)
  have d2 := hf.natArray "b.y.r" (by decide)
  have d3 := hf.natArray "b.y.p" (by decide)
  have d4 := hf.natArray "b.y.s" (by decide)
  have d5 := hf.realArray "b.y.c" (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun w hw hwk => ?_, fun w hw hwk => ?_⟩
  · rw [d1]
    simp [VTree.splice, h.tree.lf]
  · rw [d2]
    simp [VTree.splice, h.tree.rt, hx, ha]
  · rw [d3]
    simp [VTree.splice, h.tree.pr]
  · rw [d4]
    simp [VTree.splice, h.tree.sd, hx, ha, p1]
  · exact holdsCost_splice hv hsp h.cost rfl rfl (by rw [d5]; simp [hx, ha, p1]) w hw hwk
  · by_cases e1 : w = x
    · subst e1
      exact a1
    obtain ⟨g1, g2, g3⟩ := a2 w e1
    exact (h.summary w hw hwk).congr (by simp [VTree.splice, e1]) (by rw [g1]; simp)
      (by rw [g2]; simp) (by rw [g3]; simp)

/-! ### Expose -/

/-- One round of the first phase of expose: the node `b.y.x` is splayed, the path of `b.y.a` is
joined to its solid path, and the round ends at the parent of this path. -/
def exposeStep : Program :=
  splayProg ;; spliceProg ;; "b.y.a" ≔ "b.y.x" ;; "b.y.x" ≔ "b.y.p"⟪"b.y.x"⟫

/-- The node `b.y.v` becomes the root of the virtual tree, and the path to the root of its tree a
solid path. -/
def exposeProg : Program :=
  "b.y.a" ≔ 𝟎 ;; "b.y.x" ≔ "b.y.v" ;; .loop (𝟎 <ₙ "b.y.x") exposeStep ;; "b.y.x" ≔ "b.y.v" ;;
    splayProg

/-- What does not change in expose: the forest `f`, and the union `P` of virtual trees without the
exposed node. -/
structure Kept (k : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (T T' : VTree) : Prop where
  valid : T'.Valid k
  represents : T'.Represents k f
  saturated : T'.Saturated k P
  same : VTree.SameOn k P T T'

/-- The path from `v` down from the last splice: `a` is the root of the binary tree of `v`, which is
the last node of its solid path, and `n` is the number of the splices so far. -/
structure Joined (k : ℕ) (T : VTree) (v x a n : ℕ) : Prop where
  ne_zero : a ≠ 0
  le : a ≤ k
  root : T.sd a = 0
  parent : T.pr a = x
  mem : v ∈ T.sq a
  last : (T.sq a).getLast? = some v
  depth : ∃ m, T.Depth m v x (T.sz a) (T.sq a) ∧ n = m + 1

/-- The invariant of the first phase of expose. The nodes `x` and `a` are the next one and the last
one that are splayed, `n` is the number of the splices, `r` bounds the ranks so far, and `t` is the
number of steps so far. -/
structure ExposeInv (k : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (c : ℕ → ℝ) (T₀ : VTree) (v : ℕ)
    (s : Memory) (T : VTree) (x a n r t : ℕ) : Prop where
  kept : Kept k f P T₀ T
  holds : Holds k s T c
  reg_x : s.nat "b.y.x" = x
  reg_a : s.nat "b.y.a" = a
  reg_v : s.nat "b.y.v" = v
  le : x ≤ k
  notMem : x ≠ 0 → ¬ P x
  joined : (a = 0 ∧ x = v ∧ n = 0) ∨ Joined k T v x a n
  rank : x ≠ 0 → r ≤ Nat.log 2 (T.sz x)
  rank_le : r ≤ Nat.log 2 k
  time : t + 494 * T.potential k ≤ 494 * T₀.potential k + 1482 * r + 136 * n + 2

theorem Kept.rearranged {P : ℕ → Prop} {T₀ T' : VTree} (h : Kept k f P T₀ T)
    (hr : VTree.Rearranged k x T T') (hx : ¬ P x) : Kept k f P T₀ T' :=
  ⟨hr.valid, h.represents.rearranged hr, h.saturated.rearranged h.valid hr hx,
    h.same.trans (hr.same P (h.saturated.closed h.valid) hx).2⟩

theorem Kept.splice {P : ℕ → Prop} {T₀ : VTree} (h : Kept k f P T₀ T)
    (hsp : VTree.CanSplice k T x a) (hx : ¬ P x) : Kept k f P T₀ (T.splice x a) := by
  obtain ⟨h1, h2⟩ := VTree.sameOn_splice h.valid h.saturated hsp hx
  exact ⟨h.valid.splice hsp, h.represents.splice h.valid hsp, h1, h.same.trans h2⟩

/-- Splaying the parent `x` of the solid path of `v` keeps this path. -/
theorem Joined.rearranged {n : ℕ} {T' : VTree} (hv : T.Valid k) (hx0 : x ≠ 0)
    (h : Joined k T v x a n) (hr : VTree.Rearranged k x T T') : Joined k T' v x a n := by
  obtain ⟨ha, hak, hs, hp, hm, hl, m, hd, hn⟩ := h
  have hclosed : T.Closed k (· ∈ T.sq a) := hv.mem_sq_iff_pr ha hak hs
  have hxa : x ∉ T.sq a := by
    intro hx
    have h1 := hv.sz_lt ha hak (by rwa [hp])
    rw [hp] at h1
    obtain ⟨-, -, rfl | h2⟩ := hv.of_mem_sq ha hak hx
    · exact lt_irrefl _ h1
    · omega
  have hsame := (hr.same _ hclosed hxa).2
  obtain ⟨-, -, e3, e4, e5, e6⟩ := hsame a ha hak (hv.mem_sq_self ha hak)
  obtain ⟨hv0, hvk, -⟩ := hv.of_mem_sq ha hak hm
  exact ⟨ha, hak, e4.trans hs, e3.trans hp, by rwa [e6], by rwa [e6], m,
    by rw [e5, e6]; exact hd.sameOn hv hclosed hsame hv0 hvk hm, hn⟩

/-- A splice joins the solid path of `v` to that of `x`. -/
theorem Joined.splice {n : ℕ} (hv : T.Valid k) (hsp : VTree.CanSplice k T x a)
    (h : (a = 0 ∧ x = v ∧ n = 0) ∨ Joined k T v x a n) :
    Joined k (T.splice x a) v (T.pr x) x (n + 1) := by
  have hax := hsp.ne hv
  have hxr : x ≠ T.rt x := by
    intro e
    have := (hv.rt x hsp.ne_zero hsp.le (by rw [← e]; exact hsp.ne_zero)).2
    rw [← e, hsp.root] at this
    omega
  have hs : (T.splice x a).sd x = 0 := by simp [VTree.splice, hax.symm, hxr, hsp.root]
  have hq : (T.splice x a).sq x = T.sq (T.lf x) ++ x :: T.sq a := by simp [VTree.splice]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨ha, hak, -, hp, hm, hl, m, hd, rfl⟩ := h
  · rw [hv.sq_zero] at hq
    exact ⟨hsp.ne_zero, hsp.le, hs, rfl, by simp [hq], by simp [hq], 0,
      ⟨hs, rfl, rfl, rfl⟩, rfl⟩
  · refine ⟨hsp.ne_zero, hsp.le, hs, rfl, by simp [hq, hm], ?_, m + 1,
      by rw [hq]; exact hd.splice hv hsp ha hm, rfl⟩
    rw [hq]
    cases hqa : T.sq a with
    | nil => simp [hqa] at hm
    | cons b l => rw [← hl, hqa]; simp [List.getLast?_cons]

theorem exposeStep_takes {P : ℕ → Prop} {T₀ : VTree} {n r t : ℕ} (hx0 : x ≠ 0)
    (h : ExposeInv k f P c T₀ v s T x a n r t) :
    Takes exposeStep s fun s' t' => ∃ T' x' r', ExposeInv k f P c T₀ v s' T' x' x (n + 1) r'
      (t + t' + 1) ∧ T.sz x ≤ T'.sz x ∧ T'.pr x = x' := by
  obtain ⟨hk, hh, hx, ha, hv, hxk, hPx, hj, hr, hrk, ht⟩ := h
  obtain ⟨m, p, S, q, hd⟩ := hk.valid.exists_root hx0 hxk
  have hPx := hPx hx0
  have hr := hr hx0
  refine (splayProg_within hk.valid hx0 hxk hd hh hx).takes.seq ?_
  rintro s₁ t₁ ⟨ht₁, ⟨T₁, hT₁, hh₁, hx₁, hφ₁⟩, hf₁⟩
  have ha₁ := (hf₁.nat "b.y.a" (by decide)).trans ha
  have hv₁ := (hf₁.nat "b.y.v" (by decide)).trans hv
  have hk₁ := hk.rearranged hT₁.toRearranged hPx
  have hj₁ : (a = 0 ∧ x = v ∧ n = 0) ∨ Joined k T₁ v x a n :=
    hj.imp_right fun hj => hj.rearranged hk.valid hx0 hT₁.toRearranged
  have hsp : VTree.CanSplice k T₁ x a := by
    obtain ⟨rfl, -⟩ | hj₁ := hj₁
    · exact ⟨hx0, hxk, hT₁.sd, by omega, by simp, by simp⟩
    · exact ⟨hx0, hxk, hT₁.sd, hj₁.le, fun _ => hj₁.root, fun _ => hj₁.parent⟩
  have hk₂ := hk₁.splice hsp hPx
  have hj₂ := Joined.splice hk₁.valid hsp hj₁
  have hsz : (T₁.splice x a).sz x = S := hT₁.sz
  have hφ₂ : (T₁.splice x a).potential k = T₁.potential k := VTree.potential_splice
  refine (spliceProg_within hk₁.valid hsp hh₁ hx₁ ha₁).takes.seq ?_
  rintro s₂ t₂ ⟨ht₂, hh₂, hf₂⟩
  have hx₂ := (hf₂.nat "b.y.x" (by decide)).trans hx₁
  have hv₂ := (hf₂.nat "b.y.v" (by decide)).trans hv₁
  have hp₂ : s₂.natArray "b.y.p" x = (T₁.splice x a).pr x := by rw [hh₂.tree.pr]
  refine ⟨_, _, _, .seq (.setNat ..) (.setNat ..), T₁.splice x a, (T₁.splice x a).pr x,
    Nat.log 2 S, ⟨hk₂, ?_, ?_, ?_, ?_, hk₂.valid.pr_le x hx0 hxk, fun h0 => ?_, .inr hj₂,
      fun h0 => ?_, ?_, ?_⟩, ?_, rfl⟩
  · exact hh₂.congr (fun a _ => rfl) (fun a _ => rfl)
  · simp [hx₂, hp₂]
  · simp [hx₂]
  · simp [hv₂]
  · exact fun hP => hPx ((hk₂.saturated x hx0 hxk h0).2 hP)
  · rw [← hsz]
    exact Nat.log_mono_right (hk₂.valid.sz_lt hx0 hxk h0).le
  · rw [← hsz]
    exact Nat.log_mono_right (hk₂.valid.sz_le hx0 hxk)
  · rw [hφ₂]
    omega
  · rw [hsz]
    exact hd.sz_le hk.valid hx0 hxk

/-- The result of expose: `v` is the root of a virtual tree and the last node of its solid path. -/
structure Exposed (k : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (T T' : VTree) (v : ℕ) : Prop extends
    Kept k f P T T' where
  root : T'.sd v = 0
  parent : T'.pr v = 0
  right : T'.rt v = 0

/-- Expose takes `O(log k)` amortized time, with a multiple of the sum of the ranks as the
potential. -/
theorem exposeProg_takes {P : ℕ → Prop} (hv : T.Valid k) (hf : T.Represents k f)
    (hP : T.Saturated k P) (hv0 : v ≠ 0) (hvk : v ≤ k) (hPv : ¬ P v) (h : Holds k s T c)
    (hsv : s.nat "b.y.v" = v) :
    Takes exposeProg s fun s' t => ∃ T', Exposed k f P T T' v ∧ Holds k s' T' c ∧
      s'.nat "b.y.v" = v ∧ t + 494 * T'.potential k ≤
        494 * T.potential k + 2964 * Nat.log 2 k + 400 := by
  refine Takes.setNat (Takes.setNat ?_)
  refine (Takes.loop (t₀ := 2) (n := k + 1 - T.sz v)
    (R := fun s' t => ∃ T' a n r, ExposeInv k f P c T v s' T' 0 a n r (t - 1) ∧ 1 ≤ t)
    (fun s' n t => ∃ T' x a m r, ExposeInv k f P c T v s' T' x a m r t ∧
      n = if x = 0 then 0 else k + 1 - T'.sz x)
    ⟨T, v, 0, 0, Nat.log 2 (T.sz v), ⟨⟨hv, hf, hP, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      h.congr (by simp) (by simp), by simp [hsv], by simp, by simp [hsv], hvk, fun _ => hPv,
      .inl ⟨rfl, rfl, rfl⟩, fun _ => le_rfl, Nat.log_mono_right (hv.sz_le hv0 hvk), by omega⟩,
      by rw [ite_eq_right hv0]⟩ ?_ ?_).seq ?_
  · rintro s₁ n t ⟨T₁, x, a, m, r, hI, rfl⟩ hb
    have hx0 : x ≠ 0 := by simpa [hI.reg_x, Nat.pos_iff_ne_zero] using hb
    refine (exposeStep_takes hx0 hI).mono ?_
    rintro s₂ t₂ ⟨T₂, x', r', hI₂, h1, h2⟩
    refine ⟨_, ?_, T₂, x', x, m + 1, r', hI₂, rfl⟩
    have h3 := hI₂.kept.valid.sz_le hx0 hI.le
    rw [ite_eq_right hx0]
    split_ifs with h4
    · omega
    · have := hI₂.kept.valid.sz_lt hx0 hI.le (by rwa [h2])
      rw [h2] at this
      omega
  · rintro s₁ n t ⟨T₁, x, a, m, r, hI, rfl⟩ hb
    obtain rfl : x = 0 := by simpa [hI.reg_x] using hb
    exact ⟨T₁, a, m, r, by simpa using hI, by omega⟩
  rintro s₁ t₁ ⟨T₁, a, n, r, hI, ht₁⟩
  obtain ⟨hk, hh, hx, ha, hsv₁, -, -, hj, -, hrk, ht⟩ := hI
  obtain ⟨ha0, hak, hs, -, hm, hl, m, hd, rfl⟩ := hj.resolve_left fun h => hv0 h.2.1.symm
  refine Takes.setNat ?_
  refine (splayProg_within hk.valid hv0 hvk hd (hh.congr (by simp) (by simp))
    (by simp [hsv₁])).takes.mono ?_
  rintro s₂ t₂ ⟨ht₂, ⟨T₂, hT₂, hh₂, hx₂, hφ₂⟩, hf₂⟩
  have hv₂ : s₂.nat "b.y.v" = v := by simpa [hsv₁] using hf₂.nat "b.y.v" (by decide)
  have hk₂ := hk.rearranged hT₂.toRearranged hPv
  have hr : T₂.rt v = 0 := by
    by_contra h0
    have h1 := hk₂.valid.sq v hv0 hvk
    have h2 := hk₂.valid.rt_le v hv0 hvk
    rw [hT₂.sq] at h1
    have h3 : v ∈ T₂.sq (T₂.rt v) := by
      cases hq : T₂.sq (T₂.rt v) with
      | nil =>
        have := hk₂.valid.mem_sq_self h0 h2
        simp [hq] at this
      | cons b l =>
        rw [h1, hq] at hl
        rw [List.getLast?_append, List.getLast?_cons_cons, ← hq] at hl
        rw [← hq]
        exact List.mem_of_getLast? (by simpa [hq] using hl)
    have h4 := hk₂.valid.sz_rt_lt hv0 hvk
    obtain ⟨-, -, h5 | h5⟩ := hk₂.valid.of_mem_sq h0 h2 h3
    · rw [← h5] at h4
      exact lt_irrefl _ h4
    · omega
  have h6 : Nat.log 2 (T₁.sz a) ≤ Nat.log 2 k := Nat.log_mono_right (hk.valid.sz_le ha0 hak)
  exact ⟨T₂, ⟨hk₂, hT₂.sd, hT₂.pr, hr⟩, hh₂, hv₂, by omega⟩

end External.SleatorTarjan1983
