module

public import Goldberg1984.General
public import Goldberg1984.Machine.Rename
public import Goldberg1984.Programs.Load.Degree

/-! # The network of a guess, in the memory

A program for the general problem of `General.lean` reads the graph and the weights in the memory,
builds the network of a guess in the names with the prefix `q.`, and runs there a program for the
minimum cut. The network is numbered as `nodeEquiv` says. -/

@[expose] public section

namespace Goldberg1984

variable {n : ℕ}

/-- The memory holds the graph `G` with the weights `w` of the edges, `a` and `b` of the nodes, and
`M` for the capacities of the arcs from the source. -/
structure Memory.HoldsProblem (s : Memory) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) (M : ℝ) : Prop where
  graph : s.HoldsGraph G
  weights : s.HoldsEdgeArray G "w" w
  nodeWeights : s.HoldsNodeArray "a" a
  sizes : s.HoldsNodeArray "b" b
  capacity : s.real "M" = M

/-- The network of the guess `g` on the nodes `0, …, n + 1`. -/
noncomputable def numberedNetwork (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) (M g : ℝ) : Network (Fin (n + 2)) :=
  (guessNetwork G w a b M g).map (nodeEquiv n)

/-! ### The input is kept outside the names of the network -/

theorem AgreeOff.holdsProblem {S : Set String} {s s' : Memory} {G : SimpleGraph (Fin n)}
    {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {M : ℝ} (h : AgreeOff S s s')
    (hs : s.HoldsProblem G w a b M)
    (hS : ∀ x ∈ (["n", "m", "u", "v", "w", "a", "b", "M"] : List String), x ∉ S) :
    s'.HoldsProblem G w a b M where
  graph := h.holdsGraph hs.graph (hS _ (by simp)) (hS _ (by simp)) (hS _ (by simp))
    (hS _ (by simp))
  weights := h.holdsEdgeArray hs.weights (hS _ (by simp)) (hS _ (by simp)) (hS _ (by simp))
    (hS _ (by simp))
  nodeWeights := h.holdsNodeArray hs.nodeWeights (hS _ (by simp))
  sizes := h.holdsNodeArray hs.sizes (hS _ (by simp))
  capacity := (h.real _ (hS _ (by simp))).trans hs.capacity

/-- A program that writes only names with the prefix `q.` keeps the problem. -/
theorem AgreeOff.holdsProblem_named {s s' : Memory} {G : SimpleGraph (Fin n)}
    {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ} {M : ℝ} (h : AgreeOff (named "q.") s s')
    (hs : s.HoldsProblem G w a b M) : s'.HoldsProblem G w a b M := by
  refine h.holdsProblem hs fun x hx => notMem_named ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### The arcs in the memory are those of the network -/

namespace Load

variable {s s' : Memory} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ}
  {M : ℝ}

/-- Each number less than `2 m + 2 n` is that of an arc, with its capacity. -/
theorem IsLoaded.exists_arc (h : s.HoldsProblem G w a b M) (h' : IsLoaded s s') {k : ℕ}
    (hk : k < s'.nat "q.m") : ∃ x y : Node (Fin n),
      (x, y) ∈ (guessNetwork G w a b M (s.real "g")).arcs ∧
        s'.natArray "q.u" k = nodeEquiv n x ∧ s'.natArray "q.v" k = nodeEquiv n y ∧
          s'.realArray "q.c" k = (guessNetwork G w a b M (s.real "g")).capacity x y := by
  have hn := h.graph.nodes
  rw [h'.arcs] at hk
  rcases lt_or_ge k (2 * s.nat "m") with hkm | hkm
  · obtain ⟨e, he⟩ : ∃ e, k = 2 * e ∨ k = 2 * e + 1 := ⟨k / 2, by omega⟩
    have hem : e < s.nat "m" := by omega
    obtain ⟨i, j, hij, hi, hj⟩ := h.graph.exists_adj hem
    have hw := h.weights e hem i j hij hi hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'.edgeArcs e hem
    rcases he with rfl | rfl
    · exact ⟨.vertex i, .vertex j, .inl ⟨i, j, hij, rfl⟩, h1.trans hi, h2.trans hj,
        by rw [h3, hw]; simp [guessNetwork, hij]⟩
    · exact ⟨.vertex j, .vertex i, .inl ⟨j, i, hij.symm, rfl⟩, h4.trans hj, h5.trans hi,
        by rw [h6, hw, Sym2.eq_swap]; simp [guessNetwork, hij.symm]⟩
  · obtain ⟨i, hi⟩ : ∃ i, k = 2 * s.nat "m" + 2 * i ∨ k = 2 * s.nat "m" + 2 * i + 1 :=
      ⟨(k - 2 * s.nat "m") / 2, by omega⟩
    have hin : i < s.nat "n" := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'.nodeArcs i hin
    have hin' : i < n := hn ▸ hin
    rcases hi with rfl | rfl
    · exact ⟨.source, .vertex ⟨i, hin'⟩, .inr (.inl ⟨_, rfl⟩), h1.trans hn, h2,
        h3.trans h.capacity⟩
    · refine ⟨.vertex ⟨i, hin'⟩, .sink, .inr (.inr ⟨_, rfl⟩), h4, h5.trans (by rw [hn]; rfl), ?_⟩
      have hd := degreeSum_eq_weightedDegree h.graph h.weights ⟨i, hin'⟩
      have ha := h.nodeWeights ⟨i, hin'⟩
      have hb := h.sizes ⟨i, hin'⟩
      simp only at hd ha hb
      rw [h6, hd, ha, hb, h.capacity]
      simp only [guessNetwork]
      ring

/-- Each arc has a number. -/
theorem IsLoaded.exists_number (h : s.HoldsProblem G w a b M) (h' : IsLoaded s s')
    {x y : Node (Fin n)} (hxy : (x, y) ∈ (guessNetwork G w a b M (s.real "g")).arcs) :
    ∃ k < s'.nat "q.m", s'.natArray "q.u" k = nodeEquiv n x ∧
      s'.natArray "q.v" k = nodeEquiv n y := by
  have hn := h.graph.nodes
  rw [h'.arcs]
  rcases hxy with ⟨i, j, hij, hxy⟩ | ⟨i, hxy⟩ | ⟨i, hxy⟩ <;> cases hxy
  · obtain ⟨e, he, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := (h.graph.adj_iff i j).1 hij
    · obtain ⟨h1, h2, -⟩ := h'.edgeArcs e he
      exact ⟨2 * e, by omega, h1.trans hi, h2.trans hj⟩
    · obtain ⟨-, -, -, h1, h2, -⟩ := h'.edgeArcs e he
      exact ⟨2 * e + 1, by omega, h1.trans hi, h2.trans hj⟩
  · have hi : (i : ℕ) < s.nat "n" := hn ▸ i.2
    obtain ⟨h1, h2, -⟩ := h'.nodeArcs i hi
    exact ⟨2 * s.nat "m" + 2 * i, by omega, h1.trans hn, h2⟩
  · have hi : (i : ℕ) < s.nat "n" := hn ▸ i.2
    obtain ⟨-, -, -, h1, h2, -⟩ := h'.nodeArcs i hi
    exact ⟨2 * s.nat "m" + 2 * i + 1, by omega, h1, h2.trans (by rw [hn]; rfl)⟩

/-- The program builds the network of the guess. -/
theorem IsLoaded.holdsNetwork (h : s.HoldsProblem G w a b M) (h' : IsLoaded s s') :
    (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b M (s.real "g")) where
  nodes := by simp [h'.nodes, h.graph.nodes]
  arcs := by
    have := Finite.of_equiv _ (nodeEquiv n).symm
    rw [numberedNetwork, Network.ncard_arcs_map, ncard_arcs_guessNetwork, Nat.card_fin,
      ← h.graph.edges]
    simp [h'.arcs, h.graph.nodes]
    ring
  source := by
    simp [h'.source, h.graph.nodes, numberedNetwork, Network.map, guessNetwork, nodeEquiv]
  sink := by simp [h'.sink, h.graph.nodes, numberedNetwork, Network.map, guessNetwork, nodeEquiv]
  mem_arcs_iff i j := by
    simp only [Memory.nat_comap, Memory.natArray_comap, String.reduceAppend]
    constructor
    · intro hij
      obtain ⟨k, hk, hi, hj⟩ := h'.exists_number h hij
      exact ⟨k, hk, by simpa using hi, by simpa using hj⟩
    · rintro ⟨k, hk, hi, hj⟩
      obtain ⟨x, y, hxy, hx, hy, -⟩ := h'.exists_arc h hk
      have hi' : i = nodeEquiv n x := Fin.ext (hi.symm.trans hx)
      have hj' : j = nodeEquiv n y := Fin.ext (hj.symm.trans hy)
      subst hi' hj'
      simpa [numberedNetwork, Network.map] using hxy
  capacity k hk i j hi hj := by
    simp only [Memory.nat_comap, Memory.natArray_comap, Memory.realArray_comap,
      String.reduceAppend] at hk hi hj ⊢
    obtain ⟨x, y, -, hx, hy, hc⟩ := h'.exists_arc h hk
    have hi' : i = nodeEquiv n x := Fin.ext (hi.symm.trans hx)
    have hj' : j = nodeEquiv n y := Fin.ext (hj.symm.trans hy)
    subst hi' hj'
    simpa [numberedNetwork, Network.map] using hc

end Load

/-- A program that builds the network of the guess in the register `g`, in linear time, for any
real numbers. -/
theorem exists_load : ∃ (P : Program) (C : ℕ), P.WritesIn (named "q.") ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : Fin n → ℝ) (M : ℝ)
      (s : Memory), 0 < n → s.HoldsProblem G w a b M →
        Within P s (C * (n + G.edgeSet.ncard)) fun s' =>
          (s'.comap ("q." ++ ·)).HoldsNetwork (numberedNetwork G w a b M (s.real "g")) := by
  refine ⟨Load.program, 22, Load.program_writesIn, fun n G w a b M s hn h => ?_⟩
  refine (Load.program_within s).mono ?_ fun s' h' => h'.holdsNetwork h
  rw [h.graph.nodes, h.graph.edges]
  omega

end Goldberg1984
