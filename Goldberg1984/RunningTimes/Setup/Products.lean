module

public import Goldberg1984.RunningTimes.Setup.Inputs

/-! # The product of the denominators

Rational weights are multiplied by the product `K` of all their denominators, those of the edges
and, when the nodes have weights, those of the nodes. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s s' s'' : Memory}

/-- The memories have the same registers of natural numbers, except `i`, and the same arrays. -/
structure SameArrays (s s' : Memory) : Prop where
  nat : ∀ y, y ≠ "i" → s'.nat y = s.nat y
  natArray : s'.natArray = s.natArray
  realArray : s'.realArray = s.realArray

theorem SameArrays.trans (h : SameArrays s s') (h' : SameArrays s' s'') : SameArrays s s'' :=
  ⟨fun y hy => (h'.nat y hy).trans (h.nat y hy), h'.natArray.trans h.natArray,
    h'.realArray.trans h.realArray⟩

theorem SameArrays.holdsGraph (h : SameArrays s s') (hs : s.HoldsGraph G) : s'.HoldsGraph G :=
  holdsGraph_congr hs (h.nat _ (by simp)) (h.nat _ (by simp)) (by rw [h.natArray])
    (by rw [h.natArray])

theorem SameArrays.holdsEdgeArray (h : SameArrays s s') {x : String} {f : Sym2 (Fin n) → ℝ}
    (hs : s.HoldsEdgeArray G x f) : s'.HoldsEdgeArray G x f :=
  holdsEdgeArray_congr hs (h.nat _ (by simp)) (by rw [h.natArray]) (by rw [h.natArray])
    (by rw [h.realArray])

theorem SameArrays.holdsNodeArray (h : SameArrays s s') {x : String} {f : Fin n → ℝ}
    (hs : s.HoldsNodeArray x f) : s'.HoldsNodeArray x f :=
  holdsNodeArray_congr hs (by rw [h.realArray])

theorem sameArrays_accumulate (s : Memory) (x : String) (N : ℕ) (v : ℝ) :
    SameArrays s ((s.setNat "i" N).setReal x v) :=
  ⟨fun y hy => by simp [hy], by simp, by simp⟩

/-- `K` receives the product of the denominators of the weights of the edges. -/
def edgeProduct : Program := accumulate "K" "m" .one ("K" ≔ᵣ "K" *ᵣ "q"⟪"i"⟫ᵣ)

/-- The program computes the product over the edges, and keeps the input. -/
theorem within_edgeProduct [NeZero n] (hs : s.HoldsGraph G) {f : Sym2 (Fin n) → ℝ}
    (hf : s.HoldsEdgeArray G "q" f) :
    Within edgeProduct s (6 * (n + G.edgeSet.ncard)) fun s' =>
      SameArrays s s' ∧ s'.real "K" = ∏ᶠ e ∈ G.edgeSet, f e := by
  have hn := NeZero.pos n
  refine (within_accumulate_expr (x := "K") (n := "m") (e₀ := .one) (e := "K" *ᵣ "q"⟪"i"⟫ᵣ)
    (F := fun k => ∏ j ∈ Finset.range k, s.realArray "q" j) (by simp) rfl (by simp)
    fun j _ => by simp [Finset.prod_range_succ]).mono (by rw [hs.edges]; omega) ?_
  rintro _ rfl
  exact ⟨sameArrays_accumulate .., by simpa using prod_edges hs hf⟩

/-- `K` is multiplied by the product of the denominators of the weights of the nodes. -/
def nodeProduct : Program := accumulate "K" "n" "K" ("K" ≔ᵣ "K" *ᵣ "q'"⟪"i"⟫ᵣ)

/-- The program multiplies `K` by the product over the nodes, and keeps the input. -/
theorem within_nodeProduct [NeZero n] (hs : s.HoldsGraph G) {f : Fin n → ℝ}
    (hf : s.HoldsNodeArray "q'" f) :
    Within nodeProduct s (6 * (n + G.edgeSet.ncard)) fun s' =>
      SameArrays s s' ∧ s'.real "K" = s.real "K" * ∏ i, f i := by
  have hn := NeZero.pos n
  refine (within_accumulate_expr (x := "K") (n := "n") (e₀ := "K") (e := "K" *ᵣ "q'"⟪"i"⟫ᵣ)
    (F := fun k => s.real "K" * ∏ j ∈ Finset.range k, s.realArray "q'" j) (by simp) hs.nodes
    (by simp) fun j _ => by simp [Finset.prod_range_succ, mul_assoc]).mono (by omega) ?_
  rintro _ rfl
  refine ⟨sameArrays_accumulate .., ?_⟩
  simp [Finset.prod_range, hf _]

/-- The expression of an edge weight `K p / q`. -/
def scaledEdge : RealExpr := "K" *ᵣ ("p"⟪"i"⟫ᵣ /ᵣ "q"⟪"i"⟫ᵣ)

/-- The expression of a node weight `K p' / q'`. -/
def scaledNode : RealExpr := "K" *ᵣ ("p'"⟪"i"⟫ᵣ /ᵣ "q'"⟪"i"⟫ᵣ)

/-- The value of the expression of an edge weight. -/
theorem eval_scaledEdge [NeZero n] (hs : s.HoldsGraph G) {f g : Sym2 (Fin n) → ℝ}
    (hf : s.HoldsEdgeArray G "p" f) (hg : s.HoldsEdgeArray G "q" g) (h : SameSource s s') {k : ℕ}
    (hk : k < s.nat "m") (hi : s'.nat "i" = k) :
    scaledEdge.eval s' = s.real "K" * (f (edgeAt s k) / g (edgeAt s k)) := by
  rw [← realArray_eq hs hf hk, ← realArray_eq hs hg hk]
  simp [scaledEdge, hi, h.real, h.realArray "p" (by simp) (by simp) (by simp),
    h.realArray "q" (by simp) (by simp) (by simp)]

/-- The value of the expression of a node weight. -/
theorem eval_scaledNode {f g : Fin n → ℝ} (hf : s.HoldsNodeArray "p'" f)
    (hg : s.HoldsNodeArray "q'" g) (h : SameSource s s') {i : Fin n} (hi : s'.nat "i" = i) :
    scaledNode.eval s' = s.real "K" * (f i / g i) := by
  rw [← hf i, ← hg i]
  simp [scaledNode, hi, h.real, h.realArray "p'" (by simp) (by simp) (by simp),
    h.realArray "q'" (by simp) (by simp) (by simp)]

/-- The product of the denominators, and then the weights of the edges and the nodes. -/
theorem within_edgeProduct_inputs [NeZero n] (hs : s.HoldsGraph G) {f g : Sym2 (Fin n) → ℝ}
    (hf : s.HoldsEdgeArray G "p" f) (hg : s.HoldsEdgeArray G "q" g) :
    Within (edgeProduct ;; inputs scaledEdge .zero .one) s (18 * (n + G.edgeSet.ncard)) fun s' =>
      HoldsWeights s' G (fun e => (∏ᶠ e ∈ G.edgeSet, g e) * (f e / g e)) (fun _ => 0)
        (fun _ => 1) := by
  refine ((within_edgeProduct hs hg).seq (T' := 12 * (n + G.edgeSet.ncard)) ?_).mono (by omega)
    fun _ h => h
  rintro s₁ ⟨h₁, hK⟩ -
  exact within_inputs (h₁.holdsGraph hs)
    (fun s' h k hk hi => hK ▸ eval_scaledEdge (h₁.holdsGraph hs) (h₁.holdsEdgeArray hf)
      (h₁.holdsEdgeArray hg) h hk hi)
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- The product of the denominators of the edges and the nodes, and then their weights, for the
expressions `ea` and `eb` of the weights `a` and `b` of the nodes. -/
theorem within_products_inputs [NeZero n] (hs : s.HoldsGraph G) {f g : Sym2 (Fin n) → ℝ}
    {f' g' a b : Fin n → ℝ} {K : ℝ} (hf : s.HoldsEdgeArray G "p" f)
    (hg : s.HoldsEdgeArray G "q" g) (hf' : s.HoldsNodeArray "p'" f')
    (hg' : s.HoldsNodeArray "q'" g') (hK : K = (∏ᶠ e ∈ G.edgeSet, g e) * ∏ i, g' i)
    {ea eb : RealExpr}
    (ha : (ea = scaledNode ∧ a = fun i => K * (f' i / g' i)) ∨ ea = .zero ∧ a = fun _ => 0)
    (hb : (eb = scaledNode ∧ b = fun i => K * (f' i / g' i)) ∨ eb = .one ∧ b = fun _ => 1) :
    Within ((edgeProduct ;; nodeProduct) ;; inputs scaledEdge ea eb) s
      (24 * (n + G.edgeSet.ncard)) fun s' =>
        HoldsWeights s' G (fun e => K * (f e / g e)) a b := by
  have h₀ : Within (edgeProduct ;; nodeProduct) s (12 * (n + G.edgeSet.ncard)) fun s' =>
      SameArrays s s' ∧ s'.real "K" = K := by
    refine ((within_edgeProduct hs hg).seq (T' := 6 * (n + G.edgeSet.ncard)) ?_).mono (by omega)
      fun _ h => h
    rintro s₁ ⟨h₁, hK₁⟩ -
    refine (within_nodeProduct (h₁.holdsGraph hs) (h₁.holdsNodeArray hg')).mono le_rfl ?_
    rintro s₂ ⟨h₂, hK₂⟩
    exact ⟨h₁.trans h₂, by rw [hK₂, hK₁, hK]⟩
  refine (h₀.seq (T' := 12 * (n + G.edgeSet.ncard)) ?_).mono (by omega) fun _ h => h
  rintro s₁ ⟨h₁, hK₁⟩ -
  refine within_inputs (h₁.holdsGraph hs)
    (fun s' h k hk hi => hK₁ ▸ eval_scaledEdge (h₁.holdsGraph hs) (h₁.holdsEdgeArray hf)
      (h₁.holdsEdgeArray hg) h hk hi) ?_ ?_
  · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun s' h i hi =>
        hK₁ ▸ eval_scaledNode (h₁.holdsNodeArray hf') (h₁.holdsNodeArray hg') h hi
    · exact fun _ _ _ _ => rfl
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun s' h i hi =>
        hK₁ ▸ eval_scaledNode (h₁.holdsNodeArray hf') (h₁.holdsNodeArray hg') h hi
    · exact fun _ _ _ _ => rfl

end Goldberg1984.Setup
