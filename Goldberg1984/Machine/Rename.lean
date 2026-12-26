module

public import Goldberg1984.Machine.Basic

/-! # Renaming the registers and the arrays of a program

A program that uses another one as a subroutine keeps its own registers and arrays apart from those
of the subroutine by a prefix: `P.withPrefix p` is `P` with the prefix `p` added to every name. It
runs on a memory `s` as `P` runs on the part of `s` whose names have the prefix, in the same time. -/

@[expose] public section

namespace Goldberg1984

variable {P : Program} {s s₁ s' : Memory} {t q : ℕ} {f : String → String}

/-- The names of a natural expression, renamed. -/
def NatExpr.rename (f : String → String) : NatExpr → NatExpr
  | zero => zero
  | reg x => reg (f x)
  | get a i => get (f a) (i.rename f)
  | succ e => succ (e.rename f)
  | pred e => pred (e.rename f)

/-- The names of a real expression, renamed. -/
def RealExpr.rename (f : String → String) : RealExpr → RealExpr
  | zero => zero
  | one => one
  | reg x => reg (f x)
  | get a i => get (f a) (i.rename f)
  | add e e' => add (e.rename f) (e'.rename f)
  | sub e e' => sub (e.rename f) (e'.rename f)
  | mul e e' => mul (e.rename f) (e'.rename f)
  | div e e' => div (e.rename f) (e'.rename f)

/-- The names of a test, renamed. -/
def Test.rename (f : String → String) : Test → Test
  | natLt e e' => natLt (e.rename f) (e'.rename f)
  | natEq e e' => natEq (e.rename f) (e'.rename f)
  | realLt e e' => realLt (e.rename f) (e'.rename f)

/-- The names of a program, renamed. -/
def Program.rename (f : String → String) : Program → Program
  | skip => skip
  | setNat x e => setNat (f x) (e.rename f)
  | setNatArray a i e => setNatArray (f a) (i.rename f) (e.rename f)
  | setReal x e => setReal (f x) (e.rename f)
  | setRealArray a i e => setRealArray (f a) (i.rename f) (e.rename f)
  | seq P Q => seq (P.rename f) (Q.rename f)
  | cond b P Q => cond (b.rename f) (P.rename f) (Q.rename f)
  | loop b P => loop (b.rename f) (P.rename f)

/-- The program with the prefix `p` added to its names. -/
def Program.withPrefix (p : String) (P : Program) : Program := P.rename (p ++ ·)

/-- The part of the memory that a renamed program sees. -/
def Memory.comap (f : String → String) (s : Memory) : Memory where
  nat := s.nat ∘ f
  natArray := s.natArray ∘ f
  real := s.real ∘ f
  realArray := s.realArray ∘ f

/-- The names with the prefix `p`. -/
def named (p : String) : Set String := {x | ∃ y, x = p ++ y}

/-- `s` and `s'` agree outside the names of `S`. -/
structure AgreeOff (S : Set String) (s s' : Memory) : Prop where
  nat : ∀ x ∉ S, s'.nat x = s.nat x
  natArray : ∀ x ∉ S, s'.natArray x = s.natArray x
  real : ∀ x ∉ S, s'.real x = s.real x
  realArray : ∀ x ∉ S, s'.realArray x = s.realArray x

/-- The program assigns only registers and arrays whose names are in `S`. -/
structure Program.WritesIn (P : Program) (S : Set String) : Prop where
  nat : ∀ x ∈ P.natWrites, x ∈ S
  natArray : ∀ x ∈ P.natArrayWrites, x ∈ S
  real : ∀ x ∈ P.realWrites, x ∈ S
  realArray : ∀ x ∈ P.realArrayWrites, x ∈ S

theorem Program.WritesIn.agreeOff {S : Set String} (h : P.WritesIn S) (hr : Runs P s t q s') :
    AgreeOff S s s' := by
  have hf := hr.frame
  exact ⟨fun x hx => hf.nat x fun hm => hx (h.nat x hm),
    fun x hx => hf.natArray x fun hm => hx (h.natArray x hm),
    fun x hx => hf.real x fun hm => hx (h.real x hm),
    fun x hx => hf.realArray x fun hm => hx (h.realArray x hm)⟩

theorem Program.withPrefix_writesIn (p : String) (P : Program) :
    (P.withPrefix p).WritesIn (named p) := by
  sorry

/-- A program with a prefix runs as the program does on the part of the memory that it sees. -/
theorem Runs.withPrefix (p : String) (h : Runs P (s.comap (p ++ ·)) t q s₁) :
    ∃ s', Runs (P.withPrefix p) s t q s' ∧ s'.comap (p ++ ·) = s₁ ∧ AgreeOff (named p) s s' := by
  sorry

theorem Program.IsAdditive.withPrefix (p : String) (h : P.IsAdditive) :
    (P.withPrefix p).IsAdditive := by
  sorry

end Goldberg1984
