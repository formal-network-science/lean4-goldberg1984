module

public import Goldberg1984.Machine.Basic

/-! # Renaming the registers and the arrays of a program

A program that uses another one as a subroutine keeps its own registers and arrays apart from those
of the subroutine by a prefix: `P.withPrefix p` is `P` with the prefix `p` added to every name. It
runs on a memory `s` as `P` runs on the part of `s` whose names have the prefix, in the same time.
-/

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

theorem Frame.agreeOff {S : Set String} (hf : Frame P s s') (h : P.WritesIn S) :
    AgreeOff S s s' :=
  ⟨fun x hx => hf.nat x fun hm => hx (h.nat x hm),
    fun x hx => hf.natArray x fun hm => hx (h.natArray x hm),
    fun x hx => hf.real x fun hm => hx (h.real x hm),
    fun x hx => hf.realArray x fun hm => hx (h.realArray x hm)⟩

/-- The program writes in `S` if its two parts do. -/
theorem Program.writesIn_seq {S : Set String} {P Q : Program} :
    (P.seq Q).WritesIn S ↔ P.WritesIn S ∧ Q.WritesIn S := by
  constructor
  · intro h
    exact ⟨⟨fun x hx => h.nat x (List.mem_append_left _ hx),
      fun x hx => h.natArray x (List.mem_append_left _ hx),
      fun x hx => h.real x (List.mem_append_left _ hx),
      fun x hx => h.realArray x (List.mem_append_left _ hx)⟩,
      ⟨fun x hx => h.nat x (List.mem_append_right _ hx),
      fun x hx => h.natArray x (List.mem_append_right _ hx),
      fun x hx => h.real x (List.mem_append_right _ hx),
      fun x hx => h.realArray x (List.mem_append_right _ hx)⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨fun x hx => (List.mem_append.1 hx).elim (h.nat x) (h'.nat x),
      fun x hx => (List.mem_append.1 hx).elim (h.natArray x) (h'.natArray x),
      fun x hx => (List.mem_append.1 hx).elim (h.real x) (h'.real x),
      fun x hx => (List.mem_append.1 hx).elim (h.realArray x) (h'.realArray x)⟩

theorem Program.WritesIn.agreeOff {S : Set String} (h : P.WritesIn S) (hr : Runs P s t q s') :
    AgreeOff S s s' := by
  have hf := hr.frame
  exact ⟨fun x hx => hf.nat x fun hm => hx (h.nat x hm),
    fun x hx => hf.natArray x fun hm => hx (h.natArray x hm),
    fun x hx => hf.real x fun hm => hx (h.real x hm),
    fun x hx => hf.realArray x fun hm => hx (h.realArray x hm)⟩

/-! ### The names with a prefix -/

theorem named_append (p y : String) : p ++ y ∈ named p := ⟨y, rfl⟩

theorem append_injective (p : String) : Function.Injective (p ++ · : String → String) :=
  fun _ _ h => String.append_right_inj p |>.1 h

/-- A name that does not start with `p` is not one of the names with the prefix `p`. -/
theorem notMem_named {p x : String} (h : ¬ p.toList <+: x.toList) : x ∉ named p := by
  rintro ⟨y, rfl⟩
  exact h ⟨y.toList, String.toList_append.symm⟩

/-- A name that starts with `p` is one of the names with the prefix `p`. -/
theorem mem_named {p x : String} (h : p.toList <+: x.toList) : x ∈ named p := by
  obtain ⟨l, hl⟩ := h
  refine ⟨String.ofList l, String.toList_inj.1 ?_⟩
  rw [String.toList_append, String.toList_ofList, hl]

/-! ### What a renamed program writes -/

namespace Program

theorem natWrites_rename (f : String → String) (P : Program) :
    (P.rename f).natWrites = P.natWrites.map f := by
  induction P <;> simp_all [rename, natWrites]

theorem natArrayWrites_rename (f : String → String) (P : Program) :
    (P.rename f).natArrayWrites = P.natArrayWrites.map f := by
  induction P <;> simp_all [rename, natArrayWrites]

theorem realWrites_rename (f : String → String) (P : Program) :
    (P.rename f).realWrites = P.realWrites.map f := by
  induction P <;> simp_all [rename, realWrites]

theorem realArrayWrites_rename (f : String → String) (P : Program) :
    (P.rename f).realArrayWrites = P.realArrayWrites.map f := by
  induction P <;> simp_all [rename, realArrayWrites]

end Program

theorem Program.withPrefix_writesIn (p : String) (P : Program) :
    (P.withPrefix p).WritesIn (named p) := by
  constructor <;> intro x hx
  · rw [withPrefix, natWrites_rename] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact named_append p y
  · rw [withPrefix, natArrayWrites_rename] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact named_append p y
  · rw [withPrefix, realWrites_rename] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact named_append p y
  · rw [withPrefix, realArrayWrites_rename] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact named_append p y

/-! ### The part of the memory that a renamed program sees -/

namespace Memory

variable (s) (f) (x a : String)

@[simp] theorem nat_comap : (s.comap f).nat x = s.nat (f x) := rfl
@[simp] theorem natArray_comap : (s.comap f).natArray a = s.natArray (f a) := rfl
@[simp] theorem real_comap : (s.comap f).real x = s.real (f x) := rfl
@[simp] theorem realArray_comap : (s.comap f).realArray a = s.realArray (f a) := rfl

variable {f} (hf : Function.Injective f) (i v : ℕ) (w : ℝ)
include hf

theorem comap_setNat : (s.setNat (f x) v).comap f = (s.comap f).setNat x v := by
  simp only [comap, setNat, Function.update_comp_eq_of_injective _ hf]

theorem comap_setNatArray :
    (s.setNatArray (f a) i v).comap f = (s.comap f).setNatArray a i v := by
  simp only [comap, setNatArray, Function.update_comp_eq_of_injective _ hf, Function.comp_apply]

theorem comap_setReal : (s.setReal (f x) w).comap f = (s.comap f).setReal x w := by
  simp only [comap, setReal, Function.update_comp_eq_of_injective _ hf]

theorem comap_setRealArray :
    (s.setRealArray (f a) i w).comap f = (s.comap f).setRealArray a i w := by
  simp only [comap, setRealArray, Function.update_comp_eq_of_injective _ hf, Function.comp_apply]

end Memory

theorem NatExpr.eval_rename (f : String → String) (s : Memory) (e : NatExpr) :
    (e.rename f).eval s = e.eval (s.comap f) := by
  induction e <;> simp_all [rename]

theorem RealExpr.eval_rename (f : String → String) (s : Memory) (e : RealExpr) :
    (e.rename f).eval s = e.eval (s.comap f) := by
  induction e <;> simp_all [rename, NatExpr.eval_rename]

theorem Test.holds_rename (f : String → String) (s : Memory) (b : Test) :
    (b.rename f).Holds s ↔ b.Holds (s.comap f) := by
  cases b <;> simp [rename, NatExpr.eval_rename, RealExpr.eval_rename]

theorem Test.comparisons_rename (f : String → String) (b : Test) :
    (b.rename f).comparisons = b.comparisons := by
  cases b <;> rfl

/-- A program whose names are changed by an injective map runs as the program does on the part of
the memory that it sees. -/
theorem Runs.rename (hf : Function.Injective f) (h : Runs P (s.comap f) t q s₁) :
    ∃ s', Runs (P.rename f) s t q s' ∧ s'.comap f = s₁ := by
  generalize hs : s.comap f = s₀ at h
  induction h generalizing s with
  | skip => exact ⟨s, .skip s, hs⟩
  | setNat _ x e =>
    subst hs
    refine ⟨_, .setNat s (f x) (e.rename f), ?_⟩
    rw [NatExpr.eval_rename]
    exact s.comap_setNat x hf _
  | setNatArray _ a i e =>
    subst hs
    refine ⟨_, .setNatArray s (f a) (i.rename f) (e.rename f), ?_⟩
    rw [NatExpr.eval_rename, NatExpr.eval_rename]
    exact s.comap_setNatArray a hf _ _
  | setReal _ x e =>
    subst hs
    refine ⟨_, .setReal s (f x) (e.rename f), ?_⟩
    rw [RealExpr.eval_rename]
    exact s.comap_setReal x hf _
  | setRealArray _ a i e =>
    subst hs
    refine ⟨_, .setRealArray s (f a) (i.rename f) (e.rename f), ?_⟩
    rw [NatExpr.eval_rename, RealExpr.eval_rename]
    exact s.comap_setRealArray a hf _ _
  | seq _ _ ih ih' =>
    obtain ⟨s', hr, hs'⟩ := ih hs
    obtain ⟨s'', hr', hs''⟩ := ih' hs'
    exact ⟨s'', .seq hr hr', hs''⟩
  | @condTrue b _ _ _ _ _ _ test _ ih =>
    obtain ⟨s', hr, hs'⟩ := ih hs
    subst hs
    exact ⟨s', b.comparisons_rename f ▸ .condTrue ((b.holds_rename f s).2 test) hr, hs'⟩
  | @condFalse b _ _ _ _ _ _ test _ ih =>
    obtain ⟨s', hr, hs'⟩ := ih hs
    subst hs
    exact ⟨s', b.comparisons_rename f ▸ .condFalse (mt (b.holds_rename f s).1 test) hr, hs'⟩
  | @loopTrue b _ _ _ _ _ _ _ _ test _ _ ih ih' =>
    obtain ⟨s', hr, hs'⟩ := ih hs
    obtain ⟨s'', hr', hs''⟩ := ih' hs'
    subst hs
    exact ⟨s'', b.comparisons_rename f ▸ .loopTrue ((b.holds_rename f s).2 test) hr hr', hs''⟩
  | @loopFalse b _ _ test =>
    subst hs
    exact ⟨s, b.comparisons_rename f ▸ .loopFalse (mt (b.holds_rename f s).1 test), rfl⟩

/-- A program with a prefix runs as the program does on the part of the memory that it sees. -/
theorem Runs.withPrefix (p : String) (h : Runs P (s.comap (p ++ ·)) t q s₁) :
    ∃ s', Runs (P.withPrefix p) s t q s' ∧ s'.comap (p ++ ·) = s₁ ∧ AgreeOff (named p) s s' := by
  obtain ⟨s', hr, hs'⟩ := h.rename (append_injective p)
  exact ⟨s', hr, hs', (P.withPrefix_writesIn p).agreeOff hr⟩

/-- The specification of a program with a prefix. -/
theorem Within.withPrefix (p : String) {T : ℕ} {R : Memory → Prop}
    (h : Within P (s.comap (p ++ ·)) T R) :
    Within (P.withPrefix p) s T fun s' => R (s'.comap (p ++ ·)) ∧ AgreeOff (named p) s s' := by
  obtain ⟨t, q, s₁, hr, ht, hR⟩ := h
  obtain ⟨s', hr', rfl, ha⟩ := hr.withPrefix p
  exact ⟨t, q, s', hr', ht, hR, ha⟩

/-! ### Additive programs -/

theorem RealExpr.IsAdditive.rename (f : String → String) {e : RealExpr} (h : e.IsAdditive) :
    (e.rename f).IsAdditive := by
  induction e with
  | zero | reg _ | get _ _ => trivial
  | add _ _ ih ih' | sub _ _ ih ih' => exact ⟨ih h.1, ih' h.2⟩
  | one | mul _ _ _ _ | div _ _ _ _ => exact h.elim

theorem Test.isAdditive_rename (f : String → String) {b : Test}
    (h : ∀ e e', b = .realLt e e' → e.IsAdditive ∧ e'.IsAdditive) :
    ∀ e e', b.rename f = .realLt e e' → e.IsAdditive ∧ e'.IsAdditive := by
  cases b with
  | natLt _ _ | natEq _ _ => intro _ _ h; cases h
  | realLt e₁ e₂ =>
    rintro _ _ ⟨⟩
    exact ⟨(h _ _ rfl).1.rename f, (h _ _ rfl).2.rename f⟩

theorem Program.IsAdditive.rename (f : String → String) (h : P.IsAdditive) :
    (P.rename f).IsAdditive := by
  induction P with
  | skip | setNat _ _ | setNatArray _ _ _ => trivial
  | setReal _ e | setRealArray _ _ e => exact RealExpr.IsAdditive.rename f h
  | seq _ _ ih ih' => exact ⟨ih h.1, ih' h.2⟩
  | cond _ _ _ ih ih' => exact ⟨Test.isAdditive_rename f h.1, ih h.2.1, ih' h.2.2⟩
  | loop _ _ ih => exact ⟨Test.isAdditive_rename f h.1, ih h.2⟩

theorem Program.IsAdditive.withPrefix (p : String) (h : P.IsAdditive) :
    (P.withPrefix p).IsAdditive :=
  h.rename _

/-! ### Agreement of memories outside a set of names -/

namespace AgreeOff

variable {S S' : Set String} {s'' : Memory}

theorem refl (S : Set String) (s : Memory) : AgreeOff S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm (h : AgreeOff S s s') : AgreeOff S s' s :=
  ⟨fun x hx => (h.nat x hx).symm, fun x hx => (h.natArray x hx).symm,
    fun x hx => (h.real x hx).symm, fun x hx => (h.realArray x hx).symm⟩

theorem trans (h : AgreeOff S s s') (h' : AgreeOff S s' s'') : AgreeOff S s s'' :=
  ⟨fun x hx => (h'.nat x hx).trans (h.nat x hx),
    fun x hx => (h'.natArray x hx).trans (h.natArray x hx),
    fun x hx => (h'.real x hx).trans (h.real x hx),
    fun x hx => (h'.realArray x hx).trans (h.realArray x hx)⟩

theorem mono (h : AgreeOff S s s') (hS : S ⊆ S') : AgreeOff S' s s' :=
  ⟨fun x hx => h.nat x (mt (@hS x) hx), fun x hx => h.natArray x (mt (@hS x) hx),
    fun x hx => h.real x (mt (@hS x) hx), fun x hx => h.realArray x (mt (@hS x) hx)⟩

/-- Memories that agree outside `S` give the same values to the names that a renaming sends outside
`S`. -/
theorem comap_eq (h : AgreeOff S s s') (hf : ∀ x, f x ∉ S) : s'.comap f = s.comap f := by
  ext x
  · exact h.nat _ (hf x)
  · exact congrFun (h.natArray _ (hf x)) _
  · exact h.real _ (hf x)
  · exact congrFun (h.realArray _ (hf x)) _

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem holdsGraph (h : AgreeOff S s s') (hs : s.HoldsGraph G) (hn : "n" ∉ S) (hm : "m" ∉ S)
    (hu : "u" ∉ S) (hv : "v" ∉ S) : s'.HoldsGraph G where
  nodes := (h.nat _ hn).trans hs.nodes
  edges := (h.nat _ hm).trans hs.edges
  adj_iff i j := by rw [h.nat _ hm, h.natArray _ hu, h.natArray _ hv]; exact hs.adj_iff i j

theorem holdsEdgeArray (h : AgreeOff S s s') {x : String} {g : Sym2 (Fin n) → ℝ}
    (hs : s.HoldsEdgeArray G x g) (hm : "m" ∉ S) (hu : "u" ∉ S) (hv : "v" ∉ S) (hx : x ∉ S) :
    s'.HoldsEdgeArray G x g := by
  unfold Memory.HoldsEdgeArray
  rw [h.nat _ hm, h.natArray _ hu, h.natArray _ hv, h.realArray _ hx]
  exact hs

theorem holdsNodeArray (h : AgreeOff S s s') {x : String} {g : Fin n → ℝ}
    (hs : s.HoldsNodeArray x g) (hx : x ∉ S) : s'.HoldsNodeArray x g := by
  unfold Memory.HoldsNodeArray
  rw [h.realArray _ hx]
  exact hs

end AgreeOff

/-! ### Programs for the minimum cut as subroutines -/

section

variable {Q : Program} {M r : ℕ → ℕ → ℕ} {k : ℕ} {𝒩 : Network (Fin k)}

/-- A program for the minimum cut can run with a prefix, on a memory whose part with this prefix
holds the network. -/
theorem FindsMinimumCut.withPrefix (hQ : FindsMinimumCut Q M) (p : String) (h𝒩 : 𝒩.IsProper)
    (hs : (s.comap (p ++ ·)).HoldsNetwork 𝒩) :
    Within (Q.withPrefix p) s (M k 𝒩.arcs.ncard) fun s' =>
      𝒩.IsMinimumCut ((s'.comap (p ++ ·)).marked k) ∧ AgreeOff (named p) s s' :=
  Within.withPrefix p (hQ k 𝒩 h𝒩 _ hs)

/-- The same for the minimum cuts whose set `S` is maximal, with the number of comparisons. -/
theorem FindsMaximalMinimumCut.withPrefix (hQ : FindsMaximalMinimumCut Q M r) (p : String)
    (h𝒩 : 𝒩.IsProper) (hs : (s.comap (p ++ ·)).HoldsNetwork 𝒩) :
    ∃ t q s', Runs (Q.withPrefix p) s t q s' ∧ t ≤ M k 𝒩.arcs.ncard ∧ q ≤ r k 𝒩.arcs.ncard ∧
      Maximal 𝒩.IsMinimumCut ((s'.comap (p ++ ·)).marked k) ∧ AgreeOff (named p) s s' := by
  obtain ⟨t, q, s₁, hr, ht, hq, hR⟩ := hQ k 𝒩 h𝒩 _ hs
  obtain ⟨s', hr', rfl, ha⟩ := hr.withPrefix p
  exact ⟨t, q, s', hr', ht, hq, hR, ha⟩

end

end Goldberg1984
