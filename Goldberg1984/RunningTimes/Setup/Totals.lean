module

public import Goldberg1984.RunningTimes.Setup.Edges
public import Goldberg1984.RunningTimes.Setup.Loops
public import Mathlib.Algebra.BigOperators.Fin

/-! # The totals of the weights

The interval, the precision and the capacity `M` of a search are computed from the sum `W` of the
weights of the edges, the sum `A` of the absolute values of the weights `a` of the nodes, the sum
`B` of their weights `b`, and the sum `R` of the inverses of the weights `b`. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ}
  {s s' : Memory}

/-- The memory holds the graph `G` with the weights `w` of the edges, and `a` and `b` of the
nodes. -/
structure HoldsWeights (s : Memory) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) : Prop where
  graph : s.HoldsGraph G
  weights : s.HoldsEdgeArray G "w" w
  nodeWeights : s.HoldsNodeArray "a" a
  sizes : s.HoldsNodeArray "b" b

theorem HoldsWeights.congr (h : HoldsWeights s G w a b) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (hN : s'.natArray = s.natArray)
    (hR : s'.realArray = s.realArray) : HoldsWeights s' G w a b where
  graph := holdsGraph_congr h.graph hn hm (by rw [hN]) (by rw [hN])
  weights := holdsEdgeArray_congr h.weights hm (by rw [hN]) (by rw [hN]) (by rw [hR])
  nodeWeights := holdsNodeArray_congr h.nodeWeights (by rw [hR])
  sizes := holdsNodeArray_congr h.sizes (by rw [hR])

/-- The registers `W`, `A`, `B` and `R` have the totals of the weights. -/
structure HoldsTotals (s : Memory) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (a b : Fin n → ℝ) : Prop where
  edges : s.real "W" = ∑ᶠ e ∈ G.edgeSet, w e
  nodes : s.real "A" = ∑ i, |a i|
  sizes : s.real "B" = ∑ i, b i
  inverses : s.real "R" = ∑ i, 1 / b i

/-- The computation of the totals. -/
def totals : Program :=
  accumulate "W" "m" .zero ("W" ≔ᵣ "W" +ᵣ "w"⟪"i"⟫ᵣ) ;;
  sumAbs "A" "a" "n" ;;
  accumulate "B" "n" .zero ("B" ≔ᵣ "B" +ᵣ "b"⟪"i"⟫ᵣ) ;;
  accumulate "R" "n" .zero ("R" ≔ᵣ "R" +ᵣ .one /ᵣ "b"⟪"i"⟫ᵣ)

/-- The program computes the totals in linear time, and keeps the weights. -/
theorem within_totals (h : HoldsWeights s G w a b) (hn : 0 < n) :
    Within totals s (12 * (n + G.edgeSet.ncard) + 12) fun s' =>
      HoldsWeights s' G w a b ∧ HoldsTotals s' G w a b := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnode := h.graph.nodes
  have h₁ := within_accumulate_expr (s := s) (x := "W") (n := "m") (e₀ := .zero)
    (e := "W" +ᵣ "w"⟪"i"⟫ᵣ) (F := fun k => ∑ j ∈ Finset.range k, s.realArray "w" j)
    (by simp) rfl (by simp) (fun j hj => by simp [Finset.sum_range_succ])
  refine (h₁.seq (T' := (4 * n + 3) + ((3 * n + 3) + (3 * n + 3))) ?_).mono
    (by rw [h.graph.edges]; omega) fun _ h => h
  rintro s₁ rfl -
  have h₂ := within_sumAbs (x := "A") (a := "a") (n := "n") (N := n)
    (s := (s.setNat "i" (s.nat "m")).setReal "W"
      (∑ j ∈ Finset.range (s.nat "m"), s.realArray "w" j)) (by simp) (by simpa using hnode)
  refine h₂.seq ?_
  rintro s₂ hs₂ -
  have e₂ : s₂.nat "n" = n ∧ s₂.nat "m" = s.nat "m" ∧ s₂.natArray = s.natArray ∧
      s₂.realArray = s.realArray ∧ s₂.real "W" = ∑ᶠ e ∈ G.edgeSet, w e ∧
        s₂.real "A" = ∑ i, |a i| := by
    subst hs₂
    refine ⟨by simpa using hnode, by simp, by simp, by simp, ?_, ?_⟩
    · simpa using sum_edges h.graph h.weights
    · simp [Finset.sum_range, h.nodeWeights _]
  clear hs₂ h₁ h₂
  obtain ⟨n₂, m₂, N₂, R₂, W₂, A₂⟩ := e₂
  have h₃ := within_accumulate_expr (s := s₂) (x := "B") (n := "n") (N := n) (e₀ := .zero)
    (e := "B" +ᵣ "b"⟪"i"⟫ᵣ) (F := fun k => ∑ j ∈ Finset.range k, s.realArray "b" j)
    (by simp) n₂ (by simp) (fun j hj => by simp [Finset.sum_range_succ, R₂])
  refine h₃.seq ?_
  rintro s₃ hs₃ -
  have h₄ := within_accumulate_expr (s := s₃) (x := "R") (n := "n") (N := n) (e₀ := .zero)
    (e := "R" +ᵣ .one /ᵣ "b"⟪"i"⟫ᵣ)
    (F := fun k => ∑ j ∈ Finset.range k, 1 / s.realArray "b" j)
    (by simp) (by simp [hs₃, n₂]) (by simp) (fun j hj => by simp [Finset.sum_range_succ, hs₃, R₂])
  refine h₄.mono le_rfl ?_
  rintro s₄ hs₄
  subst hs₄ hs₃
  refine ⟨h.congr (by simp [n₂, hnode]) (by simp [m₂]) (by simp [N₂]) (by simp [R₂]), ?_⟩
  refine ⟨by simp [W₂], by simp [A₂], ?_, ?_⟩
  · simp [Finset.sum_range, h.sizes _]
  · simp [Finset.sum_range, h.sizes _]

end Goldberg1984.Setup
