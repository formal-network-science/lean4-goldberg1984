module

public import Goldberg1984.Machine.Rename
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Memories whose real numbers are linear functions of a parameter

A real number that is a linear function `α + β g` of the parameter `g` is kept as its constant term
`α`, in the names with the prefix `c.`, and its slope `β`, in the names with the prefix `d.`. The
natural numbers do not depend on the parameter, and have the prefix `c.`. Sums and differences of
linear functions are linear, term by term. Two different linear functions have the same value for at
most one parameter, their critical value, and compare in the same way for all the parameters of an
interval without it. -/

@[expose] public section

namespace External.Megiddo1979

open Goldberg1984

/-- The memory whose real numbers are the values at `g` of the linear functions with the constant
terms of `s₀` and the slopes of `s₁`. Its natural numbers are those of `s₀`. -/
noncomputable def line (s₀ s₁ : Memory) (g : ℝ) : Memory where
  nat := s₀.nat
  natArray := s₀.natArray
  real x := s₀.real x + g * s₁.real x
  realArray a i := s₀.realArray a i + g * s₁.realArray a i

/-- The memory of the simulation, at `g`: the constant terms have the prefix `c.` and the slopes
the prefix `d.`. -/
noncomputable def lineOf (s : Memory) (g : ℝ) : Memory :=
  line (s.comap ("c." ++ ·)) (s.comap ("d." ++ ·)) g

/-- The names of the simulation: the linear functions, the interval, and its own registers. -/
def simulationNames : Set String := named "c." ∪ named "d." ∪ named "z."

/-! ### Names -/

/-- Names with different prefixes of one length are different. -/
theorem append_ne_append {p q : String} (hl : p.toList.length = q.toList.length) (h : p ≠ q)
    (x y : String) : p ++ x ≠ q ++ y := by
  intro he
  have he' := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at he'
  exact h (String.toList_inj.1 (List.append_inj he' hl).1)

@[simp] theorem c_eq_c {x y : String} : "c." ++ x = "c." ++ y ↔ x = y := String.append_right_inj _
@[simp] theorem d_eq_d {x y : String} : "d." ++ x = "d." ++ y ↔ x = y := String.append_right_inj _

@[simp] theorem c_ne_d (x y : String) : "c." ++ x ≠ "d." ++ y :=
  append_ne_append (by simp) (by simp) x y

@[simp] theorem d_ne_c (x y : String) : "d." ++ x ≠ "c." ++ y :=
  append_ne_append (by simp) (by simp) x y

/-- A register of the simulation is not a constant term. -/
theorem c_ne_z (x y : String) : "c." ++ x ≠ "z." ++ y := append_ne_append (by simp) (by simp) x y

/-- A register of the simulation is not a slope. -/
theorem d_ne_z (x y : String) : "d." ++ x ≠ "z." ++ y := append_ne_append (by simp) (by simp) x y

theorem c_mem (x : String) : "c." ++ x ∈ simulationNames := .inl (.inl ⟨x, rfl⟩)
theorem d_mem (x : String) : "d." ++ x ∈ simulationNames := .inl (.inr ⟨x, rfl⟩)
theorem z_mem (x : String) : "z." ++ x ∈ simulationNames := .inr ⟨x, rfl⟩

/-! ### Assignments -/

section

variable {s s' : Memory} {x a : String} {i v : ℕ} {α β g : ℝ}

theorem nat_lineOf : (lineOf s g).nat x = s.nat ("c." ++ x) := rfl

theorem natArray_lineOf : (lineOf s g).natArray a = s.natArray ("c." ++ a) := rfl

theorem realArray_lineOf : (lineOf s g).realArray a i =
    s.realArray ("c." ++ a) i + g * s.realArray ("d." ++ a) i := rfl

/-- The linear functions depend only on the names with the prefixes `c.` and `d.`. -/
theorem lineOf_congr (hn : ∀ x, s'.nat ("c." ++ x) = s.nat ("c." ++ x))
    (hna : ∀ x, s'.natArray ("c." ++ x) = s.natArray ("c." ++ x))
    (hc : ∀ x, s'.real ("c." ++ x) = s.real ("c." ++ x))
    (hd : ∀ x, s'.real ("d." ++ x) = s.real ("d." ++ x))
    (hca : ∀ x, s'.realArray ("c." ++ x) = s.realArray ("c." ++ x))
    (hda : ∀ x, s'.realArray ("d." ++ x) = s.realArray ("d." ++ x)) :
    lineOf s' g = lineOf s g := by
  apply Memory.ext <;> funext x
  · exact hn x
  · exact hna x
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, hc, hd]
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, hca, hda]

/-- A program that keeps the names of the simulation keeps the linear functions. -/
theorem lineOf_of_agreeOff (h : AgreeOff simulationNamesᶜ s s') : lineOf s' g = lineOf s g :=
  lineOf_congr (fun x => h.nat _ (not_not.2 (c_mem x)))
    (fun x => h.natArray _ (not_not.2 (c_mem x)))
    (fun x => h.real _ (not_not.2 (c_mem x))) (fun x => h.real _ (not_not.2 (d_mem x)))
    (fun x => h.realArray _ (not_not.2 (c_mem x))) fun x => h.realArray _ (not_not.2 (d_mem x))

/-- The registers of natural numbers of the simulation are not part of the linear functions. -/
theorem lineOf_setNat_z : lineOf (s.setNat ("z." ++ x) v) g = lineOf s g :=
  lineOf_congr (fun y => by rw [Memory.nat_setNat, ite_eq_right (c_ne_z y x)]) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- The registers of real numbers of the simulation are not part of the linear functions. -/
theorem lineOf_setReal_z : lineOf (s.setReal ("z." ++ x) α) g = lineOf s g :=
  lineOf_congr (fun _ => rfl) (fun _ => rfl)
    (fun y => by rw [Memory.real_setReal, ite_eq_right (c_ne_z y x)])
    (fun y => by rw [Memory.real_setReal, ite_eq_right (d_ne_z y x)]) (fun _ => rfl) fun _ => rfl

/-- The assignment of a natural number, in the linear functions. -/
theorem lineOf_setNat : lineOf (s.setNat ("c." ++ x) v) g = (lineOf s g).setNat x v := by
  apply Memory.ext <;> funext y
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, Memory.nat_setNat, c_eq_c]
  all_goals rfl

/-- The assignment of a natural number to an entry of an array, in the linear functions. -/
theorem lineOf_setNatArray :
    lineOf (s.setNatArray ("c." ++ a) i v) g = (lineOf s g).setNatArray a i v := by
  apply Memory.ext <;> funext y
  · rfl
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, Memory.natArray_setNatArray, c_eq_c]
  all_goals rfl

/-- The assignment of a linear function takes one for its constant term and one for its slope. -/
theorem lineOf_setReal : lineOf ((s.setReal ("c." ++ x) α).setReal ("d." ++ x) β) g =
    (lineOf s g).setReal x (α + g * β) := by
  apply Memory.ext <;> funext y
  · rfl
  · rfl
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, Memory.real_setReal, c_eq_c, d_eq_d,
      c_ne_d, d_ne_c, reduceIte]
    split_ifs <;> rfl
  · rfl

/-- The assignment of a linear function to an entry of an array. -/
theorem lineOf_setRealArray :
    lineOf ((s.setRealArray ("c." ++ a) i α).setRealArray ("d." ++ a) i β) g =
      (lineOf s g).setRealArray a i (α + g * β) := by
  apply Memory.ext <;> funext y
  · rfl
  · rfl
  · rfl
  · simp only [lineOf, line, Memory.comap, Function.comp_apply, Memory.realArray_setRealArray,
      c_eq_c, d_eq_d, c_ne_d, d_ne_c, reduceIte]
    by_cases h : y = a
    · subst h
      funext j
      simp only [reduceIte, Function.update_apply]
      by_cases hj : j = i <;> simp only [hj, reduceIte]
    · simp only [h, reduceIte]

end

/-! ### Expressions -/

/-- The constant term of an additive expression. -/
def constantTerm : RealExpr → RealExpr
  | .reg x => .reg ("c." ++ x)
  | .get a i => .get ("c." ++ a) (i.rename ("c." ++ ·))
  | .add e e' => .add (constantTerm e) (constantTerm e')
  | .sub e e' => .sub (constantTerm e) (constantTerm e')
  | _ => .zero

/-- The slope of an additive expression. -/
def slope : RealExpr → RealExpr
  | .reg x => .reg ("d." ++ x)
  | .get a i => .get ("d." ++ a) (i.rename ("c." ++ ·))
  | .add e e' => .add (slope e) (slope e')
  | .sub e e' => .sub (slope e) (slope e')
  | _ => .zero

/-- A natural expression has the same value for every parameter. -/
theorem eval_natExpr (e : NatExpr) (s : Memory) (g : ℝ) :
    (e.rename ("c." ++ ·)).eval s = e.eval (lineOf s g) := by
  induction e with
  | zero => rfl
  | reg x => rfl
  | get a i ih => simp only [NatExpr.rename, NatExpr.eval, ih]; rfl
  | succ e ih => simp only [NatExpr.rename, NatExpr.eval, ih]
  | pred e ih => simp only [NatExpr.rename, NatExpr.eval, ih]

/-- A natural expression reads only natural numbers. -/
theorem eval_natExpr_congr {s s' : Memory} (h : s'.nat = s.nat) (h' : s'.natArray = s.natArray)
    (e : NatExpr) : e.eval s' = e.eval s := by
  induction e with
  | zero => rfl
  | reg x => simp only [NatExpr.eval, h]
  | get a i ih => simp only [NatExpr.eval, ih, h']
  | succ e ih | pred e ih => simp only [NatExpr.eval, ih]

/-- **Section 5** (`sec5:linear`). "The expressions that occur during the computation of the network
flow algorithm are linear in `g` (possibly constants)": the value of an additive expression, on a
memory of linear functions, is the linear function with its constant term and its slope. -/
theorem eval_realExpr {e : RealExpr} (he : e.IsAdditive) (s : Memory) (g : ℝ) :
    e.eval (lineOf s g) = (constantTerm e).eval s + g * (slope e).eval s := by
  induction e with
  | zero => simp only [constantTerm, slope, RealExpr.eval, mul_zero, add_zero]
  | reg x => rfl
  | get a i => simp only [constantTerm, slope, RealExpr.eval, eval_natExpr i s g]; rfl
  | add e e' ih ih' =>
    simp only [constantTerm, slope, RealExpr.eval, ih he.1, ih' he.2]
    ring
  | sub e e' ih ih' =>
    simp only [constantTerm, slope, RealExpr.eval, ih he.1, ih' he.2]
    ring
  | one | mul | div => exact he.elim

/-! ### Critical values -/

/-- `g'` is a critical value of the comparison of `e` with `e'`: the two linear functions have the
same value at `g'`, and are not the same function. -/
def IsCritical (e e' : RealExpr) (s : Memory) (g' : ℝ) : Prop :=
  e.eval (lineOf s g') = e'.eval (lineOf s g') ∧
    ∃ g, e.eval (lineOf s g) ≠ e'.eval (lineOf s g)

/-- **Section 5** (`sec5:critical`). "Since the functions compared are linear in `g`, there is at
most one critical value `g'`." -/
theorem isCritical_subsingleton {e e' : RealExpr} (he : e.IsAdditive) (he' : e'.IsAdditive)
    (s : Memory) : {g' | IsCritical e e' s g'}.Subsingleton := by
  rintro g₁ ⟨h₁, g, hg⟩ g₂ ⟨h₂, -⟩
  simp only [eval_realExpr he, eval_realExpr he'] at h₁ h₂ hg
  by_contra hne
  have hβ : (slope e).eval s = (slope e').eval s :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination h₁ - h₂)
  rw [hβ] at h₁ hg
  exact hg (by linear_combination h₁)

/-- **Section 5** (`sec5:branch`). "If `g' ∉ [x, y]`, we know which branch to choose": the outcome
of a comparison is the same for every `g` in an interval, closed or not, that has no critical
value. -/
theorem holds_iff_of_not_isCritical {e e' : RealExpr} (he : e.IsAdditive) (he' : e'.IsAdditive)
    (s : Memory) {J : Set ℝ} (hJ : J.OrdConnected) (h : ∀ g' ∈ J, ¬ IsCritical e e' s g')
    {g₁ g₂ : ℝ} (h₁ : g₁ ∈ J) (h₂ : g₂ ∈ J) :
    (Test.realLt e e').Holds (lineOf s g₁) ↔ (Test.realLt e e').Holds (lineOf s g₂) := by
  -- if the outcomes differ, the functions have the same value at a point between
  have key : ∀ {g₁ g₂ : ℝ}, g₁ ∈ J → g₂ ∈ J → (Test.realLt e e').Holds (lineOf s g₁) →
      (Test.realLt e e').Holds (lineOf s g₂) := by
    intro g₁ g₂ h₁ h₂ hlt
    by_contra hge
    let f (g : ℝ) : ℝ := e.eval (lineOf s g) - e'.eval (lineOf s g)
    have hf : Continuous f := by
      simp only [f, eval_realExpr he, eval_realExpr he']
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.uIcc (f g₁) (f g₂) :=
      Set.mem_uIcc_of_le (sub_neg.2 hlt).le (sub_nonneg.2 (not_lt.1 hge))
    obtain ⟨g', hg', h0⟩ := intermediate_value_uIcc hf.continuousOn h0
    exact h g' (hJ.uIcc_subset h₁ h₂ hg') ⟨sub_eq_zero.1 h0, g₁, (show _ < _ from hlt).ne⟩
  exact ⟨key h₁ h₂, key h₂ h₁⟩

/-- The slope reads no register of real numbers with another prefix. -/
theorem eval_slope_setReal (e : RealExpr) (s : Memory) (x : String) (v : ℝ)
    (hx : ∀ y, "d." ++ y ≠ x) : (slope e).eval (s.setReal x v) = (slope e).eval s := by
  have hn (i : NatExpr) : i.eval (s.setReal x v) = i.eval s :=
    eval_natExpr_congr (by rfl) (by rfl) i
  induction e with
  | reg y => simp only [slope, RealExpr.eval, Memory.real_setReal, ite_eq_right (hx y)]
  | get a i => simp only [slope, RealExpr.eval, hn, Memory.realArray_setReal]
  | add e e' ih ih' | sub e e' ih ih' => simp only [slope, RealExpr.eval, ih, ih']
  | zero | one | mul | div => rfl

/-- The slope does not read the arrays of constant terms. -/
theorem eval_slope_setRealArray (e : RealExpr) (s : Memory) (a : String) (j : ℕ) (v : ℝ) :
    (slope e).eval (s.setRealArray ("c." ++ a) j v) = (slope e).eval s := by
  have hn (i : NatExpr) : i.eval (s.setRealArray ("c." ++ a) j v) = i.eval s :=
    eval_natExpr_congr (by rfl) (by rfl) i
  induction e with
  | reg y => rfl
  | get b i =>
    simp only [slope, RealExpr.eval, hn, Memory.realArray_setRealArray, ite_eq_right (d_ne_c b a)]
  | add e e' ih ih' | sub e e' ih ih' => simp only [slope, RealExpr.eval, ih, ih']
  | zero | one | mul | div => rfl

end External.Megiddo1979
