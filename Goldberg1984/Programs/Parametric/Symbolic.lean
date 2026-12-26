module

public import Goldberg1984.External.Megiddo1979.Lines
public import Goldberg1984.Programs.Load.Loops
public import Goldberg1984.Programs.Parametric.Guess

/-! # The network with a symbolic guess

"The network is constructed as before except `g` is kept as a symbolic parameter" (Section 5). The
capacity `M + 2 g b_i - d_i - 2 a_i` of the arc from the node `i` to the sink is a linear function
of `g`, with the slope `2 b_i`, and the other capacities are constants. The constant terms are the
capacities of the network of the guess `0`. -/

@[expose] public section

namespace Goldberg1984.ParametricSearch

open External.Megiddo1979

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {B : ℝ}
  {s s' : Memory}

/-- The arc `r.e` of the network of the guess `0` is copied to the names with the prefix `c.`, with
the slope of its capacity in the array `d.c`. -/
def symbolicArc : Program :=
  "c.u"⟦"r.e"⟧ ≔ "q.u"⟪"r.e"⟫ ;; "c.v"⟦"r.e"⟧ ≔ "q.v"⟪"r.e"⟫ ;;
    "c.c"⟦"r.e"⟧ ≔ᵣ "q.c"⟪"r.e"⟫ᵣ ;;
      .cond ("q.v"⟪"r.e"⟫ =ₙ "q.t")
        ("d.c"⟦"r.e"⟧ ≔ᵣ "b"⟪"q.u"⟪"r.e"⟫⟫ᵣ +ᵣ "b"⟪"q.u"⟪"r.e"⟫⟫ᵣ) ("d.c"⟦"r.e"⟧ ≔ᵣ .zero)

/-- The network of the guess `0`, in the names with the prefix `q.`, becomes the network with a
symbolic guess, in the names with the prefixes `c.` and `d.`. -/
def symbolic : Program :=
  "c.n" ≔ "q.n" ;; "c.m" ≔ "q.m" ;; "c.s" ≔ "q.s" ;; "c.t" ≔ "q.t" ;;
    .forLt "r.e" "q.m" symbolicArc

/-- The slope of the capacity of the arc from the node `i` to the node `j`. -/
noncomputable def capacitySlope (b : Fin n → ℝ) : Node (Fin n) → Node (Fin n) → ℝ
  | .vertex i, .sink => 2 * b i
  | _, _ => 0

/-- The capacities are linear functions of the guess. -/
theorem capacity_eq (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ) (B g : ℝ)
    (x y : Node (Fin n)) : (guessNetwork G w a b B g).capacity x y =
      (guessNetwork G w a b B 0).capacity x y + g * capacitySlope b x y := by
  cases x <;> cases y <;> simp only [guessNetwork, capacitySlope] <;> ring

/-- The first `j` arcs of the network of the guess `0` in `s` are copied in `s'`, with the slopes of
their capacities. -/
def Copied (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ) (B : ℝ)
    (s s' : Memory) (j : ℕ) : Prop := ∀ e < j,
  s'.natArray "c.u" e = s.natArray "q.u" e ∧ s'.natArray "c.v" e = s.natArray "q.v" e ∧
    s'.realArray "c.c" e = s.realArray "q.c" e ∧ ∀ x y : Node (Fin n),
      (x, y) ∈ (guessNetwork G w a b B 0).arcs → s.natArray "q.u" e = nodeEquiv n x →
        s.natArray "q.v" e = nodeEquiv n y → s'.realArray "d.c" e = capacitySlope b x y

/-- The copy of one arc. -/
theorem symbolicArc_within (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a : Fin n → ℝ) (B : ℝ)
    (hb : s.HoldsNodeArray "b" b) (ht : s.nat "q.t" = n + 1) {j : ℕ} (hi : s.nat "r.e" = j) :
    Within symbolicArc s 5 fun s' =>
      s'.natArray "c.u" = Function.update (s.natArray "c.u") j (s.natArray "q.u" j) ∧
      s'.natArray "c.v" = Function.update (s.natArray "c.v") j (s.natArray "q.v" j) ∧
      s'.realArray "c.c" = Function.update (s.realArray "c.c") j (s.realArray "q.c" j) ∧
      ∃ v, s'.realArray "d.c" = Function.update (s.realArray "d.c") j v ∧
        ∀ x y : Node (Fin n), (x, y) ∈ (guessNetwork G w a b B 0).arcs →
          s.natArray "q.u" j = nodeEquiv n x → s.natArray "q.v" j = nodeEquiv n y →
            v = capacitySlope b x y := by
  apply Within.of_wp
  rw [symbolicArc, wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setRealArray]
  refine ⟨by omega, ?_⟩
  rw [wp_cond]
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩ <;>
    simp only [Test.Holds, NatExpr.eval, Memory.nat_setRealArray, Memory.nat_setNatArray,
      Memory.natArray_setRealArray, Memory.natArray_setNatArray, String.reduceEq, reduceIte, hi,
      ht] at h <;>
    rw [wp_setRealArray] <;>
    refine ⟨by omega, ?_⟩ <;>
    simp only [NatExpr.eval, RealExpr.eval, Memory.nat_setRealArray, Memory.nat_setNatArray,
      Memory.natArray_setRealArray, Memory.natArray_setNatArray, Memory.realArray_setRealArray,
      Memory.realArray_setNatArray, String.reduceEq, reduceIte, hi] <;>
    refine ⟨trivial, trivial, trivial, _, rfl, fun x y hxy hu hv => ?_⟩ <;>
    rw [hv] at h <;>
    rcases hxy with ⟨i, i', -, hxy⟩ | ⟨i, hxy⟩ | ⟨i, hxy⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy <;>
    simp only [nodeEquiv, Equiv.coe_fn_mk] at h
  -- the arcs to the vertices are not those of the first case, and the arcs to the sink are
  · omega
  · omega
  · have hbi := hb i
    simp only [hu, nodeEquiv, Equiv.coe_fn_mk, capacitySlope, hbi]
    ring
  · rfl
  · rfl
  · exact absurd trivial h

/-- The names that the copy writes. -/
def symbolicNames : Set String := named "c." ∪ named "d." ∪ {"r.e"}

theorem symbolic_writesIn : symbolic.WritesIn symbolicNames := by
  have hc {x : String} (h : "c.".toList <+: x.toList) : x ∈ symbolicNames :=
    .inl (.inl (mem_named h))
  have hd {x : String} (h : "d.".toList <+: x.toList) : x ∈ symbolicNames :=
    .inl (.inr (mem_named h))
  have he : "r.e" ∈ symbolicNames := .inr rfl
  constructor <;> intro x hx <;>
    simp only [symbolic, symbolicArc, Program.forLt, Program.natWrites, Program.natArrayWrites,
      Program.realWrites, Program.realArrayWrites, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or] at hx
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hc (by simp), hc (by simp), hc (by simp), hc (by simp), he, he]
  · rcases hx with rfl | rfl <;> exact hc (by simp)
  · rcases hx with rfl | rfl | rfl
    exacts [hc (by simp), hd (by simp), hd (by simp)]

/-- The copy of the arcs. -/
theorem symbolicArcs_within (hb : s.HoldsNodeArray "b" b) (ht : s.nat "q.t" = n + 1) :
    Within (.forLt "r.e" "q.m" symbolicArc) s (7 * s.nat "q.m" + 2) fun s' =>
      Copied G w a b B s s' (s.nat "q.m") := by
  refine (Within.forLt_frame (c := 5) (fun j s' => Copied G w a b B s s' j) (by simp) rfl
    (by simp [symbolicArc, Program.natWrites]) (by simp [symbolicArc, Program.natWrites])
    (fun e he => absurd he (Nat.not_lt_zero e)) ?_).mono le_rfl fun s' h => h.1
  intro j s' _ hi hf hI
  have hb' : s'.HoldsNodeArray "b" b := fun i => by
    rw [hf.realArray "b" (by simp [symbolicArc, Program.forLt, Program.realArrayWrites])]
    exact hb i
  have ht' : s'.nat "q.t" = n + 1 := by
    rw [hf.nat "q.t" (by simp [symbolicArc, Program.forLt, Program.natWrites]), ht]
  have hu : s'.natArray "q.u" = s.natArray "q.u" :=
    hf.natArray _ (by simp [symbolicArc, Program.forLt, Program.natArrayWrites])
  have hv : s'.natArray "q.v" = s.natArray "q.v" :=
    hf.natArray _ (by simp [symbolicArc, Program.forLt, Program.natArrayWrites])
  have hc : s'.realArray "q.c" = s.realArray "q.c" :=
    hf.realArray _ (by simp [symbolicArc, Program.forLt, Program.realArrayWrites])
  refine (symbolicArc_within G w a B hb' ht' hi).mono le_rfl ?_
  rintro s'' ⟨h₁, h₂, h₃, v, h₄, h₅⟩ e he
  simp only [Memory.natArray_setNat, Memory.realArray_setNat, h₁, h₂, h₃, h₄,
    Function.update_apply]
  rw [hu, hv] at h₅
  by_cases hej : e = j
  · subst hej
    simp only [reduceIte, hu, hv, hc, true_and]
    exact h₅
  · simp only [hej, reduceIte]
    exact hI e (by omega)

/-- The memory with a symbolic guess holds the network of every guess. -/
theorem symbolic_within (hb : s.HoldsNodeArray "b" b)
    (h : (s.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b B 0)) :
    Within symbolic s (7 * s.nat "q.m" + 6) fun s' =>
      (∀ g, (lineOf s' g).HoldsNetwork (numberedNetwork G w a b B g)) ∧
        AgreeOff symbolicNames s s' := by
  refine within_agreeOff ?_ symbolic_writesIn
  have hn : s.nat "q.n" = n + 2 := by simpa using h.nodes
  have hm : s.nat "q.m" = (numberedNetwork G w a b B 0).arcs.ncard := by simpa using h.arcs
  have hs : s.nat "q.s" = n := by
    simpa [numberedNetwork, Network.map, guessNetwork, nodeEquiv] using h.source
  have ht : s.nat "q.t" = n + 1 := by
    simpa [numberedNetwork, Network.map, guessNetwork, nodeEquiv] using h.sink
  have ha (i j) : (i, j) ∈ (numberedNetwork G w a b B 0).arcs ↔
      ∃ e < s.nat "q.m", s.natArray "q.u" e = i ∧ s.natArray "q.v" e = j := by
    simpa using h.mem_arcs_iff i j
  have hc (e) (he : e < s.nat "q.m") (i j : Fin (n + 2)) (hi : s.natArray "q.u" e = i)
      (hj : s.natArray "q.v" e = j) :
      s.realArray "q.c" e = (numberedNetwork G w a b B 0).capacity i j := by
    have := h.capacity e (by simpa using he) i j (by simpa using hi) (by simpa using hj)
    simpa using this
  apply Within.of_wp
  rw [symbolic, wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  simp only [NatExpr.eval, Memory.nat_setNat, String.reduceEq, reduceIte]
  generalize hs₁ : (((s.setNat "c.n" (s.nat "q.n")).setNat "c.m" (s.nat "q.m")).setNat "c.s"
    (s.nat "q.s")).setNat "c.t" (s.nat "q.t") = s₁
  have hna : s₁.natArray = s.natArray := by rw [← hs₁]; rfl
  have hra : s₁.realArray = s.realArray := by rw [← hs₁]; rfl
  have hm₁ : s₁.nat "q.m" = s.nat "q.m" := by simp [← hs₁]
  have hloop := symbolicArcs_within (G := G) (w := w) (a := a) (B := B) (s := s₁) (b := b)
    (fun i => by rw [hra]; exact hb i) (by simp [← hs₁, ht])
  rw [hm₁] at hloop
  refine hloop.wp (by omega) ?_
  intro s' _ hI hf _ g
  have hnat (x : String) (hx : x ≠ "r.e") : s'.nat x = s₁.nat x :=
    hf.nat x (by simp [symbolicArc, Program.forLt, Program.natWrites, hx])
  have hcm : s'.nat "c.m" = s.nat "q.m" := by simp [hnat, ← hs₁]
  constructor
  · simp [nat_lineOf, hnat, ← hs₁, hn]
  · rw [ncard_arcs_numberedNetwork] at hm ⊢
    simpa [nat_lineOf, hcm] using hm
  · simp [nat_lineOf, hnat, ← hs₁, hs, numberedNetwork, Network.map, guessNetwork, nodeEquiv]
  · simp [nat_lineOf, hnat, ← hs₁, ht, numberedNetwork, Network.map, guessNetwork, nodeEquiv]
  · intro i j
    refine (ha i j).trans ?_
    simp only [nat_lineOf, natArray_lineOf, String.reduceAppend, hcm]
    refine exists_congr fun e => and_congr_right fun he => ?_
    rw [(hI e he).1, (hI e he).2.1, hna]
  · intro e he i j hi hj
    simp only [nat_lineOf, natArray_lineOf, realArray_lineOf, String.reduceAppend, hcm]
      at he hi hj ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hI e he
    rw [hna] at h₁ h₂ h₄
    rw [hra] at h₃
    have hi' := h₁.symm.trans hi
    have hj' := h₂.symm.trans hj
    have hij := (ha i j).2 ⟨e, he, hi', hj'⟩
    rw [h₃, hc e he i j hi' hj', h₄ ((nodeEquiv n).symm i) ((nodeEquiv n).symm j) hij
      (by rw [Equiv.apply_symm_apply]; exact hi') (by rw [Equiv.apply_symm_apply]; exact hj')]
    exact (capacity_eq G w a b B g _ _).symm

end Goldberg1984.ParametricSearch
