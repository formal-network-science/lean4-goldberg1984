module

public import Goldberg1984.RunningTimes.Setup.Totals

/-! # The weights, from the input

The arrays `w`, `a` and `b` of the searches are filled with the values of expressions, which read
the input: the graph, the arrays of its numerators and denominators, or of its real weights, and
the product `K` of the denominators. -/

@[expose] public section

namespace Goldberg1984.Setup

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} {a b : Fin n → ℝ}
  {s s' s'' : Memory} {ew ea eb : RealExpr}

/-- The memories agree outside the register `i` and the arrays `w`, `a` and `b`. -/
structure SameSource (s s' : Memory) : Prop where
  nat : ∀ y, y ≠ "i" → s'.nat y = s.nat y
  natArray : s'.natArray = s.natArray
  real : s'.real = s.real
  realArray : ∀ y, y ≠ "w" → y ≠ "a" → y ≠ "b" → s'.realArray y = s.realArray y

theorem SameSource.refl (s : Memory) : SameSource s s :=
  ⟨fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

theorem SameSource.trans (h : SameSource s s') (h' : SameSource s' s'') : SameSource s s'' :=
  ⟨fun y hy => (h'.nat y hy).trans (h.nat y hy), h'.natArray.trans h.natArray,
    h'.real.trans h.real,
    fun y h₁ h₂ h₃ => (h'.realArray y h₁ h₂ h₃).trans (h.realArray y h₁ h₂ h₃)⟩

theorem SameSource.holdsGraph (h : SameSource s s') (hs : s.HoldsGraph G) : s'.HoldsGraph G :=
  holdsGraph_congr hs (h.nat _ (by simp)) (h.nat _ (by simp)) (by rw [h.natArray])
    (by rw [h.natArray])

theorem sameSource_setRange {x : String} (hx : x = "w" ∨ x = "a" ∨ x = "b") (v N : ℕ)
    (f : ℕ → ℝ) : SameSource s (setRange (s.setNat "i" v) x N f) where
  nat y hy := by simp [hy]
  natArray := by simp
  real := by simp
  realArray y h₁ h₂ h₃ := by
    rw [realArray_setRange_of_ne _ _ _ _ _ (by rcases hx with rfl | rfl | rfl <;> assumption)]
    simp

/-- The array `w` receives the weights of the edges. -/
theorem within_fill_edges [NeZero n] (hs : s.HoldsGraph G)
    (hw : ∀ s', SameSource s s' → ∀ k < s.nat "m", s'.nat "i" = k → ew.eval s' = w (edgeAt s k)) :
    Within (fill "w" "m" ew) s (3 * G.edgeSet.ncard + 2) fun s' =>
      SameSource s s' ∧ s'.HoldsEdgeArray G "w" w := by
  refine (within_fill (a := "w") (n := "m") (e := ew) (f := fun k => w (edgeAt s k)) (by simp)
    rfl fun j hj g => hw _ (sameSource_setRange (.inl rfl) _ _ _) j hj (by simp)).mono
    (by rw [hs.edges]) ?_
  rintro _ rfl
  refine ⟨sameSource_setRange (.inl rfl) _ _ _, fun k hk i j _ hu hv => ?_⟩
  have hk : k < s.nat "m" := by simpa using hk
  have hu : s.natArray "u" k = i := by simpa using hu
  have hv : s.natArray "v" k = j := by simpa using hv
  rw [realArray_setRange_self, ite_eq_left hk, edgeAt_eq hu hv]

/-- The arrays `a` and `b` receive the weights of the nodes. -/
theorem within_fill_nodes (hs : s.HoldsGraph G) (hw : s.HoldsEdgeArray G "w" w)
    (ha : ∀ s', SameSource s s' → ∀ i : Fin n, s'.nat "i" = i → ea.eval s' = a i)
    (hb : ∀ s', SameSource s s' → ∀ i : Fin n, s'.nat "i" = i → eb.eval s' = b i) :
    Within (fill "a" "n" ea ;; fill "b" "n" eb) s (6 * n + 4) fun s' =>
      HoldsWeights s' G w a b := by
  have h₁ := within_fill (s := s) (a := "a") (n := "n") (e := ea)
    (f := fun k => if h : k < n then a ⟨k, h⟩ else 0) (by simp) hs.nodes fun j hj g => by
      rw [dite_eq_left hj]
      exact ha _ (sameSource_setRange (.inr (.inl rfl)) _ _ _) ⟨j, hj⟩ (by simp)
  refine (h₁.seq (T' := 3 * n + 2) ?_).mono (by omega) fun _ h => h
  rintro s₁ hs₁ -
  have e₁ : SameSource s s₁ := hs₁ ▸ sameSource_setRange (.inr (.inl rfl)) _ _ _
  have a₁ : s₁.HoldsNodeArray "a" a := fun i => by
    rw [hs₁, realArray_setRange_self, ite_eq_left i.isLt, dite_eq_left i.isLt]
  have w₁ : s₁.HoldsEdgeArray G "w" w := by
    refine holdsEdgeArray_congr hw (e₁.nat _ (by simp)) (by rw [e₁.natArray])
      (by rw [e₁.natArray]) ?_
    rw [hs₁, realArray_setRange_of_ne _ _ _ _ _ (by simp)]
    simp
  have g₁ := e₁.holdsGraph hs
  clear hs₁ h₁
  refine (within_fill (s := s₁) (a := "b") (n := "n") (e := eb)
    (f := fun k => if h : k < n then b ⟨k, h⟩ else 0) (by simp) g₁.nodes fun j hj g => ?_).mono
    le_rfl ?_
  · rw [dite_eq_left hj]
    exact hb _ (e₁.trans (sameSource_setRange (.inr (.inr rfl)) _ _ _)) ⟨j, hj⟩ (by simp)
  · rintro s₂ hs₂
    have e₂ : SameSource s₁ s₂ := hs₂ ▸ sameSource_setRange (.inr (.inr rfl)) _ _ _
    have r₂ (y : String) (hy : y ≠ "b") : s₂.realArray y = s₁.realArray y := by
      rw [hs₂, realArray_setRange_of_ne _ _ _ _ _ hy]
      simp
    refine ⟨e₂.holdsGraph g₁, ?_, holdsNodeArray_congr a₁ (r₂ _ (by simp)), fun i => ?_⟩
    · exact holdsEdgeArray_congr w₁ (e₂.nat _ (by simp)) (by rw [e₂.natArray])
        (by rw [e₂.natArray]) (r₂ _ (by simp))
    · rw [hs₂, realArray_setRange_self, ite_eq_left i.isLt, dite_eq_left i.isLt]

/-- The program that fills the arrays `w`, `a` and `b`. -/
def inputs (ew ea eb : RealExpr) : Program :=
  fill "w" "m" ew ;; fill "a" "n" ea ;; fill "b" "n" eb

/-- The arrays receive the weights that the expressions give, in linear time. -/
theorem within_inputs [NeZero n] (hs : s.HoldsGraph G)
    (hw : ∀ s', SameSource s s' → ∀ k < s.nat "m", s'.nat "i" = k → ew.eval s' = w (edgeAt s k))
    (ha : ∀ s', SameSource s s' → ∀ i : Fin n, s'.nat "i" = i → ea.eval s' = a i)
    (hb : ∀ s', SameSource s s' → ∀ i : Fin n, s'.nat "i" = i → eb.eval s' = b i) :
    Within (inputs ew ea eb) s (12 * (n + G.edgeSet.ncard)) fun s' => HoldsWeights s' G w a b := by
  have hn := NeZero.pos n
  refine ((within_fill_edges hs hw).seq (T' := 6 * n + 4) ?_).mono (by omega) fun _ h => h
  rintro s₁ ⟨e₁, w₁⟩ -
  exact within_fill_nodes (e₁.holdsGraph hs) w₁ (fun s' h => ha s' (e₁.trans h))
    fun s' h => hb s' (e₁.trans h)

/-- Without weights in the input, all the edges have the weight `1`. -/
theorem within_inputs_unweighted [NeZero n] (hs : s.HoldsGraph G) :
    Within (inputs .one .zero .one) s (12 * (n + G.edgeSet.ncard)) fun s' =>
      HoldsWeights s' G (fun _ => 1) (fun _ => 0) (fun _ => 1) :=
  within_inputs hs (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

end Goldberg1984.Setup
