module

public import Goldberg1984.Machine.Notation
public import Goldberg1984.Machine.Rename
public import Goldberg1984.Programs.Marks

/-! # The parts of the binary search

The registers `l` and `h` are the ends of the interval, and the array `S` marks the set `V₁` of the
algorithm of Section 3. The parts below are the first `V₁`, the choice of the next interval and of
the next `V₁` from the marks `q.S` of a minimum cut, and the test that ends the loop. The registers
of the program for its own use have the prefix `r.`. -/

@[expose] public section

namespace Goldberg1984.BinarySearch

variable {s s' : Memory} {n : ℕ}

/-! ### The code -/

/-- `V₁ := {0}`. The paper starts with the empty set. The vertex `0` alone is a subgraph of the
density `l` at the start, so that the result is right also when no guess is raised. -/
def initMarks : Program := .forLt "r.i" "n" ("S"⟦"r.i"⟧ ≔ 𝟎) ;; "S"⟦𝟎⟧ ≔ 𝟏

/-- `h := g` if `V₁ = ∅` in the cut that `q.S` marks, and otherwise `l := g` and `V₁` is that of the
cut. -/
def update : Program :=
  findMark "r.f" ;; .cond ("r.f" =ₙ 𝟎) ("h" ≔ᵣ .reg "g") ("l" ≔ᵣ .reg "g" ;; copyMarks)

/-- `r.c := 1` if the loop continues, and `r.c := 0` if `h - l < d`. -/
def test : Program :=
  .cond (.reg "h" -ᵣ .reg "l" <ᵣ .reg "d") ("r.c" ≔ 𝟎) ("r.c" ≔ 𝟏)

/-- `g := (h + l) / 2`, then the program `L` that builds the network of the guess `g`, and the
program `Q` for the minimum cut. -/
def guess (L Q : Program) : Program :=
  "g" ≔ᵣ (.reg "h" +ᵣ .reg "l") /ᵣ (.one +ᵣ .one) ;; L ;; Q.withPrefix "q."

/-- The binary search. -/
def program (L Q : Program) : Program :=
  initMarks ;; test ;; .loop ("r.c" =ₙ 𝟏) (guess L Q ;; update ;; test)

/-- The names that the binary search writes. -/
def names : Set String := {x | x ∈ (["l", "h", "g", "S"] : List String)} ∪ named "r." ∪ named "q."

/-! ### The specifications -/

theorem initMarks_within (s : Memory) :
    Within initMarks s (3 * s.nat "n" + 3) fun s' =>
      ∀ i < s.nat "n", s'.natArray "S" i = 1 ↔ i = 0 := by
  refine (Within.forLt_frame (c := 1) (fun j s' => ∀ i < j, s'.natArray "S" i = 0) (by simp) rfl
    (by simp [Program.natWrites]) (by simp [Program.natWrites]) (by simp) ?_).seq
    (T' := 1) fun s' ⟨hI, _⟩ _ => ?_
  · intro j s' hj hi hf hI
    apply Within.of_wp
    rw [wp_setNatArray]
    refine ⟨le_rfl, fun i hij => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, NatExpr.eval, hi,
      Function.update_apply]
    split_ifs with h
    · rfl
    · exact hI i (by omega)
  · apply Within.of_wp
    rw [wp_setNatArray]
    refine ⟨le_rfl, fun i hi => ?_⟩
    simp only [Memory.natArray_setNatArray, ite_true, NatExpr.eval, Function.update_apply]
    split_ifs with h
    · simp [h]
    · simp [h, hI i hi]

theorem test_within (s : Memory) : Within test s 2 fun s' =>
    s'.nat "r.c" = 1 ↔ s.real "d" ≤ s.real "h" - s.real "l" := by
  refine Within.cond (T := 1) (fun hb => Within.setNat ?_) fun hb => Within.setNat ?_
  · have hb : s.real "h" - s.real "l" < s.real "d" := hb
    simp [hb]
  · have hb : ¬ s.real "h" - s.real "l" < s.real "d" := hb
    simpa using hb

/-- The interval and the set `V₁` after the cut that `q.S` marks. -/
theorem update_within (s : Memory) : Within update s (7 * s.nat "n" + 7) fun s' =>
    ((∀ i < s.nat "n", s.natArray "q.S" i ≠ 1) → s'.real "h" = s.real "g" ∧
      s'.real "l" = s.real "l" ∧ s'.natArray "S" = s.natArray "S") ∧
    ((∃ i < s.nat "n", s.natArray "q.S" i = 1) → s'.real "l" = s.real "g" ∧
      s'.real "h" = s.real "h" ∧ ∀ i < s.nat "n", s'.natArray "S" i = s.natArray "q.S" i) := by
  refine ((findMark_within (f := "r.f") (by simp) (by simp) s).seq
    (T' := (1 + (3 * s.nat "n" + 2)) + 1) fun s₁ hs₁ hf₁ => ?_).mono (by omega) fun _ h => h
  have hn : s₁.nat "n" = s.nat "n" :=
    hf₁.nat _ (by simp [findMark, Program.forLt, Program.natWrites])
  have hS : s₁.natArray "S" = s.natArray "S" :=
    hf₁.natArray _ (by simp [findMark, Program.forLt, Program.natArrayWrites])
  have hqS : s₁.natArray "q.S" = s.natArray "q.S" :=
    hf₁.natArray _ (by simp [findMark, Program.forLt, Program.natArrayWrites])
  have hr : ∀ x, s₁.real x = s.real x := fun x =>
    hf₁.real _ (by simp [findMark, Program.forLt, Program.realWrites])
  refine Within.cond (fun hb => ?_) fun hb => ?_
  · have hb : s₁.nat "r.f" = 0 := hb
    have hb := (hs₁.resolve_right fun h => by omega).2
    apply Within.of_wp
    rw [wp_setReal]
    refine ⟨by omega, fun _ => by simp [hr, hS], fun ⟨i, hi, h⟩ => absurd h (hb i hi)⟩
  · have hb : ¬ s₁.nat "r.f" = 0 := hb
    have hb := (hs₁.resolve_left fun h => hb h.1).2
    have h1 : Within ("l" ≔ᵣ .reg "g") s₁ 1 fun s' => s' = s₁.setReal "l" (s₁.real "g") :=
      Within.of_wp (by simp)
    refine h1.seq fun s₂ hs₂ _ => ?_
    subst hs₂
    have h2 := (copyMarks_within (s₁.setReal "l" (s₁.real "g"))).frame
    simp only [Memory.nat_setReal, hn, Memory.natArray_setReal, hqS] at h2
    refine h2.mono le_rfl ?_
    rintro s₃ ⟨hm, hf⟩
    refine ⟨fun h => hb.elim fun i hi => absurd hi.2 (h i hi.1), fun _ => ⟨?_, ?_, hm⟩⟩ <;>
    · rw [hf.real _ (by simp [copyMarks, Program.forLt, Program.realWrites])]
      simp [hr]

theorem writesIn_names {P : Program} (hn : ∀ x ∈ P.natWrites, x ∈ (["r.i", "r.f", "r.c"] : List _))
    (ha : ∀ x ∈ P.natArrayWrites, x = "S") (hr : ∀ x ∈ P.realWrites, x ∈ (["l", "h", "g"] : List _))
    (hra : P.realArrayWrites = []) : P.WritesIn names := by
  refine ⟨fun x hx => .inl (.inr ?_), fun x hx => .inl (.inl ?_), fun x hx => .inl (.inl ?_),
    fun x hx => by simp [hra] at hx⟩
  · have := hn x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> exact mem_named (by simp)
  · simp [ha x hx]
  · have := hr x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp

theorem initMarks_writesIn : initMarks.WritesIn names := by
  apply writesIn_names <;> simp [initMarks, Program.forLt, Program.natWrites,
    Program.natArrayWrites, Program.realWrites, Program.realArrayWrites]

theorem update_writesIn : update.WritesIn names := by
  apply writesIn_names <;> simp [update, findMark, copyMarks, Program.forLt, Program.natWrites,
    Program.natArrayWrites, Program.realWrites, Program.realArrayWrites]

theorem test_writesIn : test.WritesIn names := by
  apply writesIn_names <;> simp [test, Program.natWrites,
    Program.natArrayWrites, Program.realWrites, Program.realArrayWrites]

end Goldberg1984.BinarySearch
