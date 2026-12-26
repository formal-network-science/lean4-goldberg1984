module

public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Expose
public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Forest

/-! # The operations that do not change the trees

The representation of a forest with costs by a virtual tree in the memory, and the programs for the
root of a tree, the cost of a node, the least cost on a path and the addition to the costs on a path
(Sleator and Tarjan, "Self-adjusting binary search trees", J. ACM 32 (1985), Section 6). Each one
begins with expose, which puts the path from the node to the root in one binary tree.

In the article of 1985 the costs belong to the nodes. Here they belong to the edges, as in "A data
structure for dynamic trees" (1983), and the cost of an edge is stored at its lower node, so that
the root of a tree has no cost. For this reason `minProg` differs from the `find min` of 1985. -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984 Function VTree

/-- The virtual tree `T` with the costs `c`, in the memory `s`, represents the forest `F`. -/
structure Models (k : ℕ) (s : Memory) (F : Forest) (T : VTree) (c : ℕ → ℝ) : Prop where
  valid : T.Valid k
  represents : T.Represents k F.up
  holds : Holds k s T c
  cost : ∀ v w, F.parent v = some w → c (v + 1) = F.cost v

/-- The memory `s` holds the forest `F`, with the potential `φ`. -/
def Rep (k : ℕ) (s : Memory) (F : Forest) (φ : ℕ) : Prop :=
  F.IsForest k ∧ ∃ T c, Models k s F T c ∧ φ = 494 * T.potential k

theorem Takes.amortized {P : Program} {s : Memory} {φ T : ℕ} {R : Memory → ℕ → Prop}
    (h : Takes P s fun s' t => ∃ φ', t + φ' ≤ φ + T ∧ R s' φ') : Amortized P s φ T R := by
  obtain ⟨t, q, s', hr, φ', ht, hR⟩ := h
  exact ⟨t, q, s', φ', hr, ht, hR⟩

theorem Takes.frame {P : Program} {s : Memory} {R : Memory → ℕ → Prop} (h : Takes P s R) :
    Takes P s fun s' t => R s' t ∧ Frame P s s' := by
  obtain ⟨t, q, s', hr, hR⟩ := h
  exact ⟨t, q, s', hr, hR, hr.frame⟩

variable {k u v φ : ℕ} {s : Memory} {F : Forest} {T : VTree} {c : ℕ → ℝ} {l : List ℕ}

/-- The binary tree of an exposed node is the path from this node to the root of its tree. -/
theorem Exposed.isPath {T₀ : VTree} {P : ℕ → Prop} (h : Exposed k F.up P T₀ T (v + 1))
    (hv : v < k) : T.sq (v + 1) = T.sq (T.lf (v + 1)) ++ [v + 1] ∧
      F.IsPath v ((T.sq (v + 1)).reverse.map (· - 1)) := by
  have h1 := h.valid.sq (v + 1) (by omega) (by omega)
  rw [h.right, h.valid.sq_zero] at h1
  have h2 := h.represents (v + 1) (by omega) (by omega) h.root
  rw [h.parent] at h2
  refine ⟨h1, ?_⟩
  rw [h1] at h2 ⊢
  exact Forest.isPath_of_links (fun a ha =>
    (h.valid.of_mem_sq (x := v + 1) (by omega) (by omega) (by rw [h1]; simp [ha])).1) h2

/-- Expose for the node `u` of the forest, whose number `u + 1` goes to the register `b.y.v`. -/
theorem expose_takes {e : NatExpr} {P : ℕ → Prop} (h : Models k s F T c) (he : e.eval s = u + 1)
    (hu : u < k) (hP : T.Saturated k P) (hPu : ¬ P (u + 1)) :
    Takes ("b.y.v" ≔ e ;; exposeProg) s fun s' t => ∃ T',
      Exposed k F.up P T T' (u + 1) ∧ Models k s' F T' c ∧ s'.nat "b.y.v" = u + 1 ∧
        s'.nat "b.x.v" = s.nat "b.x.v" ∧ s'.nat "b.x.w" = s.nat "b.x.w" ∧
          s'.real "b.x.c" = s.real "b.x.c" ∧
            t + 494 * T'.potential k ≤ 494 * T.potential k + 2964 * Nat.log 2 k + 401 := by
  refine Takes.setNat ((exposeProg_takes h.valid h.represents hP (by omega) hu hPu
    (h.holds.congr (by simp) (by simp)) (by simp [he])).frame.mono ?_)
  rintro s₁ t₁ ⟨⟨T₁, hT₁, hh₁, hv₁, ht₁⟩, hf₁⟩
  exact ⟨T₁, hT₁, ⟨hT₁.valid, hT₁.represents, hh₁, h.cost⟩, hv₁,
    by simpa using hf₁.nat "b.x.v" (by decide), by simpa using hf₁.nat "b.x.w" (by decide),
    by simpa using hf₁.real "b.x.c" (by decide), by omega⟩

/-- Expose for the argument `b.x.v` of an operation. -/
def exposeArg : Program := "b.y.v" ≔ .succ "b.x.v" ;; exposeProg

theorem exposeArg_takes (h : Models k s F T c) (hv : s.nat "b.x.v" < k) :
    Takes exposeArg s fun s' t => ∃ T' P,
      Exposed k F.up P T T' (s.nat "b.x.v" + 1) ∧ Models k s' F T' c ∧
        s'.nat "b.y.v" = s.nat "b.x.v" + 1 ∧
          s'.nat "b.x.v" = s.nat "b.x.v" ∧ s'.nat "b.x.w" = s.nat "b.x.w" ∧
            s'.real "b.x.c" = s.real "b.x.c" ∧
              t + 494 * T'.potential k ≤ 494 * T.potential k + 2964 * Nat.log 2 k + 401 :=
  (expose_takes (P := fun _ => False) h (by simp) hv (fun _ _ _ _ => .rfl) (by simp)).mono
    fun _ _ ⟨T', h'⟩ => ⟨T', _, h'⟩

theorem Models.congr {s' : Memory} (h : Models k s F T c)
    (h1 : ∀ a ∈ ["b.y.l", "b.y.r", "b.y.p", "b.y.s", "b.y.m", "b.y.t"],
      s'.natArray a = s.natArray a)
    (h2 : ∀ a ∈ ["b.y.c", "b.y.d"], s'.realArray a = s.realArray a) : Models k s' F T c :=
  ⟨h.valid, h.represents, h.holds.congr h1 h2, h.cost⟩

/-! ### The root -/

/-- `root(v)`: the first node of the binary tree of the exposed node. -/
def rootProg : Program := exposeArg ;; "b.x.w" ≔ .pred ("b.y.t"⟪"b.y.v"⟫)

theorem rootProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k)
    (hl : F.IsPath (s.nat "b.x.v") l) :
    Amortized rootProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' F φ' ∧ l.getLast? = some (s'.nat "b.x.w") := by
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  apply Takes.amortized
  refine (exposeArg_takes hm hv).seq ?_
  rintro s₁ t₁ ⟨T₁, P, hT₁, hm₁, hv₁, -, -, -, ht₁⟩
  refine ⟨_, _, _, .setNat .., 494 * T₁.potential k, by omega,
    ⟨hF, T₁, c, hm₁.congr (fun _ _ => rfl) (fun _ _ => rfl), rfl⟩, ?_⟩
  obtain ⟨-, h2⟩ := hT₁.isPath hv
  have h3 := (hm₁.holds.summary _ (by omega) hv).top
  rw [hl.unique h2, List.getLast?_map, List.getLast?_reverse, h3]
  simp [hv₁]

/-! ### The cost of a node -/

/-- `cost(v)`: the exposed node is the root of its binary tree, whose cost is not a difference. -/
def costProg : Program := exposeArg ;; "b.x.c" ≔ᵣ "b.y.c"⟪"b.y.v"⟫ᵣ

theorem costProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k)
    (hp : F.parent (s.nat "b.x.v") ≠ none) :
    Amortized costProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' F φ' ∧ s'.real "b.x.c" = F.cost (s.nat "b.x.v") := by
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hp
  apply Takes.amortized
  refine (exposeArg_takes hm hv).seq ?_
  rintro s₁ t₁ ⟨T₁, P, hT₁, hm₁, hv₁, -, -, -, ht₁⟩
  refine ⟨_, _, _, .setReal .., 494 * T₁.potential k, by omega,
    ⟨hF, T₁, c, hm₁.congr (fun _ _ => rfl) (fun _ _ => rfl), rfl⟩, ?_⟩
  have h3 := hm₁.holds.cost _ (by omega) hv
  rw [HoldsCost, hT₁.root, ite_eq_left rfl, sub_zero, hm.cost _ w hw] at h3
  simp [hv₁, h3]

/-! ### The least cost on a path -/

/-- `mincost(v)`: the root `r` of the tree of `v` is moved to the root of the binary tree of the
exposed path. The right child of `r` has the other nodes of the path below it, which are those with
a cost, and stores the node of least cost among them.

Departure from Sleator and Tarjan 1985: there each node has a cost, also the root, and `find min`
walks down to the node of least cost and splays it. Here the walk is not needed, because each node
stores the node of least cost below it. -/
def minProg : Program :=
  exposeArg ;; "b.y.x" ≔ "b.y.t"⟪"b.y.v"⟫ ;; splayProg ;; "b.y.b" ≔ "b.y.r"⟪"b.y.x"⟫ ;;
    "b.x.w" ≔ .pred ("b.y.m"⟪"b.y.b"⟫) ;;
    "b.x.c" ≔ᵣ "b.y.d"⟪"b.y.b"⟫ᵣ +ᵣ ("b.y.c"⟪"b.y.b"⟫ᵣ +ᵣ "b.y.c"⟪"b.y.x"⟫ᵣ)

theorem minProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k)
    (hl : F.IsPath (s.nat "b.x.v") l) (hp : F.parent (s.nat "b.x.v") ≠ none) :
    Amortized minProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' F φ' ∧ s'.real "b.x.c" = F.cost (s'.nat "b.x.w") ∧
        ∃ l₁ l₂, l.dropLast = l₁ ++ s'.nat "b.x.w" :: l₂ ∧
          (∀ x ∈ l₁, F.cost (s'.nat "b.x.w") ≤ F.cost x) ∧
            ∀ x ∈ l₂, F.cost (s'.nat "b.x.w") < F.cost x := by
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  apply Takes.amortized
  refine (exposeArg_takes hm hv).seq ?_
  rintro s₁ t₁ ⟨T₁, P, hT₁, hm₁, hv₁, -, -, -, ht₁⟩
  obtain ⟨h1, h2⟩ := hT₁.isPath hv
  have h3 := (hm₁.holds.summary _ (by omega) hv).top
  generalize hr : s₁.natArray "b.y.t" (s.nat "b.x.v" + 1) = r at h3
  have hrm : r ∈ T₁.sq (s.nat "b.x.v" + 1) := List.mem_of_head? h3
  obtain ⟨hr0, hrk, -⟩ := hm₁.valid.of_mem_sq (by omega) hv hrm
  obtain ⟨n, hd⟩ := hm₁.valid.exists_depth (x := s.nat "b.x.v" + 1) (by omega) hv hT₁.root hrm
  refine Takes.setNat ?_
  refine (splayProg_within hm₁.valid hr0 hrk hd (hm₁.holds.congr (by simp) (by simp))
    (by simp [hv₁, hr])).takes.seq ?_
  rintro s₂ t₂ ⟨ht₂, ⟨T₂, hT₂, hh₂, hx₂, hφ₂⟩, -⟩
  -- the path without the root of the tree
  obtain ⟨q, hq⟩ : ∃ q, T₁.sq (s.nat "b.x.v" + 1) = r :: q := by
    cases hq : T₁.sq (s.nat "b.x.v" + 1) with
    | nil => simp [hq] at hrm
    | cons a q =>
      rw [hq, List.head?_cons] at h3
      exact ⟨q, by rw [Option.some_inj.1 h3]⟩
  have hsq := hT₂.valid.sq r hr0 hrk
  have hlf : T₂.sq (T₂.lf r) = [] := by
    cases hq' : T₂.sq (T₂.lf r) with
    | nil => rfl
    | cons a q' =>
      rw [hT₂.sq, hq, hq', List.cons_append, List.cons.injEq] at hsq
      have h0 : T₂.lf r ≠ 0 := by
        intro h0
        rw [h0, hT₂.valid.sq_zero] at hq'
        simp at hq'
      have h4 := hT₂.valid.sz_lf_lt hr0 hrk
      obtain ⟨-, -, h5 | h5⟩ := hT₂.valid.of_mem_sq (u := r) h0 (hT₂.valid.lf_le r hr0 hrk)
        (by rw [hq', hsq.1]; simp)
      · rw [← h5] at h4
        exact absurd h4 (lt_irrefl _)
      · omega
  rw [hT₂.sq, hq, hlf, List.nil_append, List.cons.injEq] at hsq
  have hsq := hsq.2
  have hl' := hl.unique h2
  rw [hq] at hl'
  have hdrop : l.dropLast = q.reverse.map (· - 1) := by simp [hl']
  have hb0 : T₂.rt r ≠ 0 := by
    intro h0
    rw [h0, hT₂.valid.sq_zero] at hsq
    have := hl.mem_dropLast.2 ⟨hl.self_mem, hp⟩
    simp [hdrop, hsq] at this
  have hbk := hT₂.valid.rt_le r hr0 hrk
  obtain ⟨hbp, hbs⟩ := hT₂.valid.rt r hr0 hrk hb0
  have hsum := hh₂.summary _ hb0 hbk
  obtain ⟨m1, m2, -⟩ := hsum
  rw [← hsq] at m1
  have cb := hh₂.cost _ hb0 hbk
  have cr := hh₂.cost _ hr0 hrk
  rw [HoldsCost, hbp, hbs, ite_eq_right (by omega)] at cb
  rw [HoldsCost, hT₂.sd, ite_eq_left rfl, sub_zero] at cr
  have p1 : s₂.natArray "b.y.r" r = T₂.rt r := by rw [hh₂.tree.rt]
  have p1 : s₂.natArray "b.y.r" r = T₂.rt r := by rw [hh₂.tree.rt]
  generalize hmm : s₂.natArray "b.y.m" (T₂.rt r) = m at m1 m2
  -- the costs of the nodes of this path are costs of the forest
  have hcost : ∀ x ∈ q, F.cost (x - 1) = c x := by
    intro x hx
    have hx0 := (hm₁.valid.of_mem_sq (x := s.nat "b.x.v" + 1) (u := x) (by omega) hv
      (by rw [hq]; simp [hx])).1
    have h5 := (hl.mem_dropLast (x := x - 1)).1 (by
      rw [hdrop, List.mem_map]
      exact ⟨x, by simpa using hx, rfl⟩)
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h5.2
    rw [← hm.cost _ w hw, Nat.sub_add_cancel (by omega)]
  have hmc := hcost m m1.mem
  refine ⟨_, _, _, .seq (.setNat ..) (.seq (.setNat ..) (.setReal ..)), 494 * T₂.potential k,
    ?_, ⟨hF, T₂, c, ⟨hT₂.valid, hm₁.represents.rearranged hT₂.toRearranged,
      hh₂.congr (fun _ _ => rfl) (fun _ _ => rfl), hm.cost⟩, rfl⟩, ?_, ?_⟩
  · have h6 : Nat.log 2 (T₁.sz (s.nat "b.x.v" + 1)) ≤ Nat.log 2 k :=
      Nat.log_mono_right (hm₁.valid.sz_le (by omega) hv)
    omega
  · simp [hx₂, p1, hmm, m2, cb, cr, hmc]
  · obtain ⟨q₁, q₂, hq12, h7, h8⟩ := m1
    refine ⟨q₂.reverse.map (· - 1), q₁.reverse.map (· - 1), ?_, ?_, ?_⟩
    · rw [hdrop, hq12]
      simp [hx₂, p1, hmm]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy : y ∈ q₂ := by simpa using hy
      have := hcost y (by rw [hq12]; simp [hy])
      simpa [hx₂, p1, hmm, hmc, this] using h8 y hy
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy : y ∈ q₁ := by simpa using hy
      have := hcost y (by rw [hq12]; simp [hy])
      simpa [hx₂, p1, hmm, hmc, this] using h7 y hy

/-! ### Adding to the costs of a path -/

/-- `addcost(v, c)`: the cost of the exposed node increases, and with it, by the differences, those
of the other nodes of its binary tree. -/
def addProg : Program := exposeArg ;; "b.y.c"⟦"b.y.v"⟧ ≔ᵣ "b.y.c"⟪"b.y.v"⟫ᵣ +ᵣ "b.x.c"

theorem addProg_spec (h : Rep k s F φ) (hv : s.nat "b.x.v" < k)
    (hl : F.IsPath (s.nat "b.x.v") l) :
    Amortized addProg s φ (10000 * (Nat.log 2 k + 1)) fun s' φ' =>
      Rep k s' (F.add l (s.real "b.x.c")) φ' := by
  classical
  obtain ⟨hF, T, c, hm, rfl⟩ := h
  apply Takes.amortized
  refine (exposeArg_takes hm hv).seq ?_
  rintro s₁ t₁ ⟨T₁, P, hT₁, hm₁, hv₁, -, -, hc₁, ht₁⟩
  obtain ⟨-, h2⟩ := hT₁.isPath hv
  have hl' := hl.unique h2
  generalize hy : s.nat "b.x.v" + 1 = y at *
  have hy0 : y ≠ 0 := by omega
  have hyk : y ≤ k := by omega
  have hin := hm₁.valid.mem_sq_iff_pr hy0 hyk hT₁.root
  refine ⟨_, _, _, .setRealArray .., 494 * T₁.potential k, by omega, hF.add, T₁,
    fun x => if x ∈ T₁.sq y then c x + s.real "b.x.c" else c x,
    ⟨hm₁.valid, hm₁.represents, ⟨⟨hm₁.holds.tree.lf, hm₁.holds.tree.rt, hm₁.holds.tree.pr,
      hm₁.holds.tree.sd⟩, fun w hw hwk => ?_, fun w hw hwk => ?_⟩, fun x w hx => ?_⟩, rfl⟩
  · have h3 := hm₁.holds.cost w hw hwk
    have h4 := hm₁.valid.mem_sq_self hy0 hyk
    have h5 := hin w hw hwk
    have h6 := hm₁.valid.notMem_sq_of_root (u := w) hy0 hyk
    have h7 := hT₁.root
    unfold HoldsCost at h3 ⊢
    simp only [update_apply, NatExpr.eval, RealExpr.eval, hv₁, hc₁]
    grind
  · obtain ⟨m1, m2, m3⟩ := hm₁.holds.summary w hw hwk
    have h5 := hm₁.valid.mem_iff_of_mem_sq (P := (· ∈ T₁.sq y)) hin hw hwk (u := _) m1.mem
    refine ⟨m1.congr (a := if w ∈ T₁.sq y then s.real "b.x.c" else 0) fun x hx => ?_, ?_, m3⟩
    · have h6 := hm₁.valid.mem_iff_of_mem_sq (P := (· ∈ T₁.sq y)) hin hw hwk hx
      split_ifs <;> simp_all
    · refine m2.trans ?_
      split_ifs <;> simp_all
  · have h8 := hm.cost x w hx
    have h9 : x ∈ l.dropLast ↔ x + 1 ∈ T₁.sq y := by
      rw [hl.mem_dropLast, hl', List.mem_map]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, -⟩
        have hz : z ∈ T₁.sq y := by simpa using hz
        have := (hm₁.valid.of_mem_sq hy0 hyk hz).1
        rwa [Nat.sub_add_cancel (by omega)]
      · intro hz
        exact ⟨⟨x + 1, by simpa using hz, rfl⟩, by
          have : F.parent x = some w := hx
          simp [this]⟩
    simp only [Forest.add, h9]
    split_ifs <;> simp [h8]

end External.SleatorTarjan1983
