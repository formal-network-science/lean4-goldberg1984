module

public import Goldberg1984.Machine.Notation
public import Goldberg1984.Machine.Rename
public import Goldberg1984.Programs.Load.Loops

/-! # The program that builds the network of a guess

The input is a graph as `Memory.HoldsGraph` says, with the weights of the edges in the array `w`,
those of the nodes in `a` and `b`, the number `M`, and the guess in the register `g`. The arcs of
the network are numbered as follows, for the edges `e < m` and the nodes `i < n`:

* `2 e` and `2 e + 1` are the two arcs of the edge `e`, of capacity `w[e]`;
* `2 m + 2 i` is the arc from the source `n` to `i`, of capacity `M`;
* `2 m + 2 i + 1` is the arc from `i` to the sink `n + 1`, of capacity
  `M + 2 g b[i] - d_i - 2 a[i]`, where `d_i` is the sum of the weights of the edges at `i`.

The sums `d_i` are first accumulated in the array `q.d`, and the register `q.m` counts the arcs made
so far. -/

@[expose] public section

namespace Goldberg1984.Load

variable {s s' : Memory}

/-! ### The code -/

/-- The nodes of the network, and no arcs. -/
def start : Program :=
  "q.n" ≔ .succ (.succ "n") ;; "q.s" ≔ "n" ;; "q.t" ≔ .succ "n" ;; "q.m" ≔ 𝟎

/-- `d_i := 0` for each node `i`. -/
def zero : Program :=
  .forLt "q.i" "n" ("q.d"⟦"q.i"⟧ ≔ᵣ .zero)

/-- An arc with the number `k` from `x` to `y`. -/
def setEnds (k x y : NatExpr) : Program := "q.u"⟦k⟧ ≔ x ;; "q.v"⟦k⟧ ≔ y

/-- The two arcs of the edge `q.i`, of capacity `w[q.i]`. -/
def edgeArcs : Program :=
  setEnds "q.m" ("u"⟪"q.i"⟫) ("v"⟪"q.i"⟫) ;; setEnds (.succ "q.m") ("v"⟪"q.i"⟫) ("u"⟪"q.i"⟫) ;;
    "q.c"⟦"q.m"⟧ ≔ᵣ "w"⟪"q.i"⟫ᵣ ;; "q.c"⟦.succ "q.m"⟧ ≔ᵣ "w"⟪"q.i"⟫ᵣ

/-- The weight of the edge `q.i` is added to the `d` of its end `x`. -/
def addDegree (x : NatExpr) : Program :=
  "q.d"⟦x⟧ ≔ᵣ "q.d"⟪x⟫ᵣ +ᵣ "w"⟪"q.i"⟫ᵣ

/-- The arcs of the edges, and the sums `d_i`. -/
def edges : Program :=
  .forLt "q.i" "m" (edgeArcs ;; addDegree ("u"⟪"q.i"⟫) ;; addDegree ("v"⟪"q.i"⟫) ;;
    "q.m" ≔ .succ (.succ "q.m"))

/-- The capacity of the arc from the node `q.i` to the sink. -/
def sinkCapacity : RealExpr :=
  .reg "M" +ᵣ (.reg "g" +ᵣ .reg "g") *ᵣ "b"⟪"q.i"⟫ᵣ -ᵣ "q.d"⟪"q.i"⟫ᵣ -ᵣ
    ("a"⟪"q.i"⟫ᵣ +ᵣ "a"⟪"q.i"⟫ᵣ)

/-- The arcs from the source to the nodes, and from the nodes to the sink. -/
def nodes : Program :=
  .forLt "q.i" "n" (setEnds "q.m" "n" "q.i" ;; setEnds (.succ "q.m") "q.i" (.succ "n") ;;
    "q.c"⟦"q.m"⟧ ≔ᵣ .reg "M" ;; "q.c"⟦.succ "q.m"⟧ ≔ᵣ sinkCapacity ;;
      "q.m" ≔ .succ (.succ "q.m"))

/-- The program that builds the network of the guess `g`. -/
def program : Program := start ;; zero ;; edges ;; nodes

theorem program_writesIn : program.WritesIn (named "q.") := by
  constructor <;> intro x hx <;>
    simp only [program, start, zero, edges, nodes, edgeArcs, setEnds, addDegree, Program.forLt,
      Program.natWrites, Program.natArrayWrites, Program.realWrites, Program.realArrayWrites,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_named (by simp)

/-! ### The specification -/

/-- The sum of the weights of the first `j` edges at the node `i`, for the edges in the memory `s`.
An edge with both ends equal to `i` would count twice. -/
noncomputable def degreeSum (s : Memory) (j i : ℕ) : ℝ :=
  ∑ e ∈ Finset.range j, ((if s.natArray "u" e = i then s.realArray "w" e else 0) +
    if s.natArray "v" e = i then s.realArray "w" e else 0)

/-- In the memory `s'`, the arcs `2 e` and `2 e + 1` are those of the edge `e` of the input `s`,
for the first `j` edges. -/
def HasEdgeArcs (s s' : Memory) (j : ℕ) : Prop :=
  ∀ e < j, s'.natArray "q.u" (2 * e) = s.natArray "u" e ∧
    s'.natArray "q.v" (2 * e) = s.natArray "v" e ∧
    s'.realArray "q.c" (2 * e) = s.realArray "w" e ∧
    s'.natArray "q.u" (2 * e + 1) = s.natArray "v" e ∧
    s'.natArray "q.v" (2 * e + 1) = s.natArray "u" e ∧
    s'.realArray "q.c" (2 * e + 1) = s.realArray "w" e

/-- In the memory `s'`, the arcs `2 m + 2 i` and `2 m + 2 i + 1` are those of the node `i`, for the
first `j` nodes, the input `s`, and the sums `d` of the weights at the nodes. -/
def HasNodeArcs (s s' : Memory) (d : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ i < j, s'.natArray "q.u" (2 * s.nat "m" + 2 * i) = s.nat "n" ∧
    s'.natArray "q.v" (2 * s.nat "m" + 2 * i) = i ∧
    s'.realArray "q.c" (2 * s.nat "m" + 2 * i) = s.real "M" ∧
    s'.natArray "q.u" (2 * s.nat "m" + 2 * i + 1) = i ∧
    s'.natArray "q.v" (2 * s.nat "m" + 2 * i + 1) = s.nat "n" + 1 ∧
    s'.realArray "q.c" (2 * s.nat "m" + 2 * i + 1) = s.real "M" +
      (s.real "g" + s.real "g") * s.realArray "b" i - d i -
        (s.realArray "a" i + s.realArray "a" i)

/-- The names of the input. -/
structure SameInput (s s' : Memory) : Prop where
  n : s'.nat "n" = s.nat "n"
  m : s'.nat "m" = s.nat "m"
  u : s'.natArray "u" = s.natArray "u"
  v : s'.natArray "v" = s.natArray "v"
  w : s'.realArray "w" = s.realArray "w"
  a : s'.realArray "a" = s.realArray "a"
  b : s'.realArray "b" = s.realArray "b"
  M : s'.real "M" = s.real "M"
  g : s'.real "g" = s.real "g"

theorem _root_.Goldberg1984.AgreeOff.sameInput (h : AgreeOff (named "q.") s s') :
    SameInput s s' where
  n := h.nat _ (notMem_named (by simp))
  m := h.nat _ (notMem_named (by simp))
  u := h.natArray _ (notMem_named (by simp))
  v := h.natArray _ (notMem_named (by simp))
  w := h.realArray _ (notMem_named (by simp))
  a := h.realArray _ (notMem_named (by simp))
  b := h.realArray _ (notMem_named (by simp))
  M := h.real _ (notMem_named (by simp))
  g := h.real _ (notMem_named (by simp))

theorem SameInput.trans {s'' : Memory} (h : SameInput s s') (h' : SameInput s' s'') :
    SameInput s s'' where
  n := h'.n.trans h.n
  m := h'.m.trans h.m
  u := h'.u.trans h.u
  v := h'.v.trans h.v
  w := h'.w.trans h.w
  a := h'.a.trans h.a
  b := h'.b.trans h.b
  M := h'.M.trans h.M
  g := h'.g.trans h.g

theorem start_within (s : Memory) : Within start s 4 fun s' =>
    s'.nat "q.n" = s.nat "n" + 2 ∧ s'.nat "q.s" = s.nat "n" ∧ s'.nat "q.t" = s.nat "n" + 1 ∧
      s'.nat "q.m" = 0 := by
  apply Within.of_wp
  simp [start]

theorem zero_within (s : Memory) : Within zero s (3 * s.nat "n" + 2) fun s' =>
    ∀ i < s.nat "n", s'.realArray "q.d" i = 0 := by
  refine (Within.forLt_frame (c := 1) (fun j s' => ∀ i < j, s'.realArray "q.d" i = 0) (by simp) rfl
    (by simp [Program.natWrites]) (by simp [Program.natWrites]) (by simp) ?_).mono le_rfl
    fun s' h => h.1
  intro j s' hj hi hf hI
  apply Within.of_wp
  rw [wp_setRealArray]
  refine ⟨le_rfl, fun i hij => ?_⟩
  simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true, RealExpr.eval,
    NatExpr.eval, hi, Function.update_apply]
  split_ifs with h
  · rfl
  · exact hI i (by omega)

theorem degreeSum_succ (s : Memory) (j i : ℕ) : degreeSum s (j + 1) i = degreeSum s j i +
    ((if s.natArray "u" j = i then s.realArray "w" j else 0) +
      if s.natArray "v" j = i then s.realArray "w" j else 0) :=
  Finset.sum_range_succ _ _

theorem edges_within (s : Memory) (hm : s.nat "q.m" = 0)
    (hd : ∀ i < s.nat "n", s.realArray "q.d" i = 0) :
    Within edges s (11 * s.nat "m" + 2) fun s' => s'.nat "q.m" = 2 * s.nat "m" ∧
      HasEdgeArcs s s' (s.nat "m") ∧
        ∀ i < s.nat "n", s'.realArray "q.d" i = degreeSum s (s.nat "m") i := by
  refine (Within.forLt_frame (c := 9) (fun j s' => s'.nat "q.m" = 2 * j ∧ HasEdgeArcs s s' j ∧
    ∀ i < s.nat "n", s'.realArray "q.d" i = degreeSum s j i) (by simp) rfl
    (by simp [edgeArcs, setEnds, addDegree, Program.natWrites])
    (by simp [edgeArcs, setEnds, addDegree, Program.natWrites]) ?_ ?_).mono le_rfl fun s' h => h.1
  · exact ⟨by simp [hm], fun e he => absurd he (Nat.not_lt_zero e), fun i hi => by
      simp [hd i hi, degreeSum]⟩
  intro j s' hj hi hf ⟨hm', hI, hd'⟩
  have hu : s'.natArray "u" = s.natArray "u" := hf.natArray _
    (by simp [edgeArcs, setEnds, addDegree, Program.natArrayWrites, Program.forLt])
  have hv : s'.natArray "v" = s.natArray "v" := hf.natArray _
    (by simp [edgeArcs, setEnds, addDegree, Program.natArrayWrites, Program.forLt])
  have hw : s'.realArray "w" = s.realArray "w" := hf.realArray _
    (by simp [edgeArcs, setEnds, addDegree, Program.realArrayWrites, Program.forLt])
  apply Within.of_wp
  simp only [edgeArcs, setEnds, addDegree, wp_seq, wp_setNatArray, wp_setRealArray, wp_setNat]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_⟩
  · simp [hm']; ring
  · intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · have := hI e he
      have h1 : 2 * e ≠ 2 * j := by omega
      have h2 : 2 * e + 1 ≠ 2 * j := by omega
      have h3 : 2 * e ≠ 2 * j + 1 := by omega
      have h4 : 2 * e + 1 ≠ 2 * j + 1 := by omega
      simpa [hm', hi, Function.update_of_ne, h1, h2, h3, h4] using this
    · simp [hm', hi, hu, hv, hw, Function.update_apply]
  · intro i hin
    have := hd' i hin
    rw [degreeSum_succ, ← this]
    simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, Memory.realArray_setNatArray,
      Memory.natArray_setRealArray, Memory.natArray_setNatArray, Memory.nat_setNatArray,
      Memory.nat_setRealArray, RealExpr.eval, NatExpr.eval, hi, hu, hv, hw, ite_true,
      String.reduceEq, ite_false, Function.update_apply]
    split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all [add_assoc]

theorem nodes_within (s : Memory) (hm : s.nat "q.m" = 2 * s.nat "m") :
    Within nodes s (9 * s.nat "n" + 2) fun s' => s'.nat "q.m" = 2 * s.nat "m" + 2 * s.nat "n" ∧
      HasNodeArcs s s' (s.realArray "q.d") (s.nat "n") ∧
        ∀ k < 2 * s.nat "m", s'.natArray "q.u" k = s.natArray "q.u" k ∧
          s'.natArray "q.v" k = s.natArray "q.v" k ∧
            s'.realArray "q.c" k = s.realArray "q.c" k := by
  refine (Within.forLt_frame (c := 7) (fun j s' => s'.nat "q.m" = 2 * s.nat "m" + 2 * j ∧
    HasNodeArcs s s' (s.realArray "q.d") j ∧
        ∀ k < 2 * s.nat "m", s'.natArray "q.u" k = s.natArray "q.u" k ∧
          s'.natArray "q.v" k = s.natArray "q.v" k ∧ s'.realArray "q.c" k = s.realArray "q.c" k)
    (by simp) rfl (by simp [setEnds, Program.natWrites])
    (by simp [setEnds, Program.natWrites]) ?_ ?_).mono le_rfl fun s' h => h.1
  · exact ⟨by simp [hm], fun e he => absurd he (Nat.not_lt_zero e), fun i hi => by simp⟩
  intro j s' hj hi hf ⟨hm', hI, hk⟩
  have hn : s'.nat "n" = s.nat "n" := hf.nat _
    (by simp [setEnds, Program.natWrites, Program.forLt])
  have hd : s'.realArray "q.d" = s.realArray "q.d" := hf.realArray _
    (by simp [setEnds, Program.realArrayWrites, Program.forLt])
  have ha : s'.realArray "a" = s.realArray "a" := hf.realArray _
    (by simp [setEnds, Program.realArrayWrites, Program.forLt])
  have hb : s'.realArray "b" = s.realArray "b" := hf.realArray _
    (by simp [setEnds, Program.realArrayWrites, Program.forLt])
  have hM : s'.real "M" = s.real "M" := hf.real _
    (by simp [setEnds, Program.realWrites, Program.forLt])
  have hg : s'.real "g" = s.real "g" := hf.real _
    (by simp [setEnds, Program.realWrites, Program.forLt])
  apply Within.of_wp
  simp only [setEnds, sinkCapacity, wp_seq, wp_setNatArray, wp_setRealArray, wp_setNat]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simp [hm']; ring
  · intro i hij
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · have := hI i hij
      have h1 : 2 * s.nat "m" + 2 * i + 1 ≠ 2 * s.nat "m" + 2 * j := by omega
      have h2 : 2 * s.nat "m" + 2 * i ≠ 2 * s.nat "m" + 2 * j + 1 := by omega
      simpa [hm', hi, Function.update_of_ne, hij.ne, h1, h2] using this
    · simp [hm', hi, hn, hd, ha, hb, hM, hg]
  · intro k hkm
    have := hk k hkm
    have h1 : k ≠ 2 * s.nat "m" + 2 * j := by omega
    have h2 : k ≠ 2 * s.nat "m" + 2 * j + 1 := by omega
    simpa [hm', hi, Function.update_of_ne, h1, h2] using this

/-- The memory `s'` has the network of the guess `g` of the input `s`, with the arcs numbered as
above. -/
structure IsLoaded (s s' : Memory) : Prop where
  nodes : s'.nat "q.n" = s.nat "n" + 2
  arcs : s'.nat "q.m" = 2 * s.nat "m" + 2 * s.nat "n"
  source : s'.nat "q.s" = s.nat "n"
  sink : s'.nat "q.t" = s.nat "n" + 1
  edgeArcs : HasEdgeArcs s s' (s.nat "m")
  nodeArcs : HasNodeArcs s s' (degreeSum s (s.nat "m")) (s.nat "n")

theorem degreeSum_congr {s s' : Memory} (hu : s'.natArray "u" = s.natArray "u")
    (hv : s'.natArray "v" = s.natArray "v") (hw : s'.realArray "w" = s.realArray "w") :
    degreeSum s' = degreeSum s := by
  funext j i
  rw [degreeSum, degreeSum, hu, hv, hw]

/-- The program builds the network, in linear time. -/
theorem program_within (s : Memory) :
    Within program s (12 * s.nat "n" + 11 * s.nat "m" + 10) (IsLoaded s) := by
  obtain ⟨hw₁, hw₂⟩ := Program.writesIn_seq.1 program_writesIn
  obtain ⟨hw₂, hw₃⟩ := Program.writesIn_seq.1 hw₂
  obtain ⟨hw₃, -⟩ := Program.writesIn_seq.1 hw₃
  have key : Within program s (4 + (3 * s.nat "n" + 2 + (11 * s.nat "m" + 2 +
      (9 * s.nat "n" + 2)))) (IsLoaded s) := by
    refine (start_within s).seq fun s₁ ⟨hn, hs, ht, hm⟩ hf₁ => ?_
    have h₁ := (hf₁.agreeOff hw₁).sameInput
    rw [← h₁.n]
    refine (zero_within s₁).seq fun s₂ hd hf₂ => ?_
    have h₂ := h₁.trans (hf₂.agreeOff hw₂).sameInput
    have hm₂ : s₂.nat "q.m" = 0 :=
      (hf₂.nat _ (by simp [zero, Program.forLt, Program.natWrites])).trans hm
    rw [← h₂.m]
    refine (edges_within s₂ hm₂ (by rwa [h₂.n, ← h₁.n])).seq fun s₃ ⟨hm₃, he₃, hd₃⟩ hf₃ => ?_
    have h₃ := h₂.trans (hf₃.agreeOff hw₃).sameInput
    rw [h₁.n, ← h₃.n]
    refine (nodes_within s₃ (by rw [hm₃, h₂.m, h₃.m])).frame.mono le_rfl ?_
    rintro s₄ ⟨⟨hm₄, hI, hk⟩, hf₄⟩
    have hnat : ∀ x, x ≠ "q.i" → x ≠ "q.m" → s₄.nat x = s₁.nat x := by
      intro x h h'
      refine (hf₄.nat _ ?_).trans ((hf₃.nat _ ?_).trans (hf₂.nat _ ?_)) <;>
        simp [nodes, edges, zero, edgeArcs, setEnds, addDegree, Program.natWrites, Program.forLt, h,
          h']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnat _ (by simp) (by simp), hn]
    · rw [hm₄, h₃.m, h₃.n]
    · rw [hnat _ (by simp) (by simp), hs]
    · rw [hnat _ (by simp) (by simp), ht]
    · intro e he
      have h := he₃ e (by rwa [h₂.m])
      have h1 := hk (2 * e) (by rw [h₃.m]; omega)
      have h2 := hk (2 * e + 1) (by rw [h₃.m]; omega)
      rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      rwa [h₂.u, h₂.v, h₂.w] at h
    · intro i hi
      have h := hI i (by rwa [h₃.n])
      rw [hd₃ i (by rwa [h₂.n]), h₃.m, h₃.n, h₃.a, h₃.b, h₃.M, h₃.g, h₂.m,
        degreeSum_congr h₂.u h₂.v h₂.w] at h
      exact h
  exact key.mono (by omega) fun _ h => h

end Goldberg1984.Load
