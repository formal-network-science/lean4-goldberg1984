module

public import Goldberg1984.Machine.Notation
public import Goldberg1984.Machine.Rename
public import Goldberg1984.Programs.Load.Loops

/-! # The parts of the binary search

The registers `l` and `h` are the ends of the interval, and the array `S` marks the set `V₁` of the
algorithm of Section 3. The parts below are the first `V₁`, the choice of the next interval and of
the next `V₁` from the marks `q.S` of a minimum cut, and the test that ends the loop. The registers
of the program for its own use have the prefix `r.`. -/

@[expose] public section

namespace Goldberg1984.BinarySearch

variable {s s' : Memory} {n : ℕ}

/-! ### The code -/

/-- `V₁ := {0}`. -/
def initMarks : Program := .forLt "r.i" "n" ("S"⟦"r.i"⟧ ≔ 𝟎) ;; "S"⟦𝟎⟧ ≔ 𝟏

/-- `r.f := 1` if a node of the graph is marked in `q.S`, and `r.f := 0` otherwise. -/
def findMark : Program :=
  "r.f" ≔ 𝟎 ;; .forLt "r.i" "n" (.cond ("q.S"⟪"r.i"⟫ =ₙ 𝟏) ("r.f" ≔ 𝟏) .skip)

/-- `V₁ := S - {s}`, for the cut `(S, T)` that `q.S` marks. -/
def copyMarks : Program := .forLt "r.i" "n" ("S"⟦"r.i"⟧ ≔ "q.S"⟪"r.i"⟫)

/-- `h := g` if `V₁ = ∅` in the cut that `q.S` marks, and otherwise `l := g` and `V₁` is that of the
cut. -/
def update : Program :=
  findMark ;; .cond ("r.f" =ₙ 𝟎) ("h" ≔ᵣ .reg "g") ("l" ≔ᵣ .reg "g" ;; copyMarks)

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

theorem findMark_within (s : Memory) : Within findMark s (4 * s.nat "n" + 3) fun s' =>
    (s'.nat "r.f" = 0 ↔ ∀ i < s.nat "n", s.natArray "q.S" i ≠ 1) := by
  have h1 : Within ("r.f" ≔ 𝟎) s 1 fun s' => s' = s.setNat "r.f" 0 := Within.setNat rfl
  refine (h1.seq (T' := (2 + 2) * s.nat "n" + 2) fun s₁ hs₁ _ => ?_).mono (by omega) fun _ h => h
  subst hs₁
  refine (Within.forLt_frame (c := 2) (fun j s' =>
    (s'.nat "r.f" = 0 ↔ ∀ i < j, s.natArray "q.S" i ≠ 1)) (by simp) (by simp)
    (by simp [Program.natWrites]) (by simp [Program.natWrites]) (by simp) ?_).mono le_rfl
    fun s' h => h.1
  intro j s' hj hi hf hI
  have hS : s'.natArray "q.S" = s.natArray "q.S" := by
    rw [hf.natArray _ (by simp [Program.forLt, Program.natArrayWrites])]
    simp
  refine Within.cond (T := 1) (fun hb => Within.setNat ?_) fun hb => ?_
  · simp only [Test.Holds, NatExpr.eval, hi, hS] at hb
    simp only [Memory.nat_setNat, String.reduceEq, ite_false, ite_true, NatExpr.eval]
    refine iff_of_false (by omega) fun h => h j (Nat.lt_succ_self j) (by omega)
  · simp only [Test.Holds, NatExpr.eval, hi, hS] at hb
    apply Within.of_wp
    rw [wp_skip]
    refine ⟨le_rfl, ?_⟩
    simp only [Memory.nat_setNat, String.reduceEq, ite_false]
    rw [hI, Nat.forall_lt_succ_right]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

theorem copyMarks_within (s : Memory) : Within copyMarks s (3 * s.nat "n" + 2) fun s' =>
    ∀ i < s.nat "n", s'.natArray "S" i = s.natArray "q.S" i := by
  refine (Within.forLt_frame (c := 1) (fun j s' => ∀ i < j, s'.natArray "S" i =
    s.natArray "q.S" i) (by simp) rfl
    (by simp [Program.natWrites]) (by simp [Program.natWrites]) (by simp) ?_).mono le_rfl
    fun s' h => h.1
  intro j s' hj hi hf hI
  have hS : s'.natArray "q.S" = s.natArray "q.S" :=
    hf.natArray _ (by simp [Program.forLt, Program.natArrayWrites])
  apply Within.of_wp
  rw [wp_setNatArray]
  refine ⟨le_rfl, fun i hij => ?_⟩
  simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, NatExpr.eval, hi, hS,
    Function.update_apply]
  split_ifs with h
  · rw [h]
  · exact hI i (by omega)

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
  refine ((findMark_within s).seq (T' := (1 + (3 * s.nat "n" + 2)) + 1) fun s₁ hs₁ hf₁ => ?_).mono
    (by omega) fun _ h => h
  have hn : s₁.nat "n" = s.nat "n" :=
    hf₁.nat _ (by simp [findMark, Program.forLt, Program.natWrites])
  have hS : s₁.natArray "S" = s.natArray "S" :=
    hf₁.natArray _ (by simp [findMark, Program.forLt, Program.natArrayWrites])
  have hqS : s₁.natArray "q.S" = s.natArray "q.S" :=
    hf₁.natArray _ (by simp [findMark, Program.forLt, Program.natArrayWrites])
  have hr : ∀ x, s₁.real x = s.real x := fun x =>
    hf₁.real _ (by simp [findMark, Program.forLt, Program.realWrites])
  refine Within.cond (fun hb => ?_) fun hb => ?_
  · have hb := hs₁.1 (by simpa using hb)
    apply Within.of_wp
    rw [wp_setReal]
    refine ⟨by omega, fun _ => by simp [hr, hS], fun ⟨i, hi, h⟩ => absurd h (hb i hi)⟩
  · have hb : ¬ ∀ i < s.nat "n", s.natArray "q.S" i ≠ 1 := fun h => hb (by simpa using hs₁.2 h)
    have h1 : Within ("l" ≔ᵣ .reg "g") s₁ 1 fun s' => s' = s₁.setReal "l" (s₁.real "g") :=
      Within.of_wp (by simp)
    refine h1.seq fun s₂ hs₂ _ => ?_
    subst hs₂
    have h2 := (copyMarks_within (s₁.setReal "l" (s₁.real "g"))).frame
    simp only [Memory.nat_setReal, hn, Memory.natArray_setReal, hqS] at h2
    refine h2.mono le_rfl ?_
    rintro s₃ ⟨hm, hf⟩
    refine ⟨fun h => absurd h hb, fun _ => ⟨?_, ?_, hm⟩⟩ <;>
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
