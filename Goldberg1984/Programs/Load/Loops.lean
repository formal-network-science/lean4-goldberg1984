module

public import Goldberg1984.Machine.Compose
public import Goldberg1984.Machine.Loops

/-! # Loops that keep what they do not write

The rule of the loop `forLt` in a form where the invariant need not say which registers and arrays
keep their values: each iteration can use that the loop has changed only what its text assigns. -/

@[expose] public section

namespace Goldberg1984

variable {P P' : Program} {s s' s'' : Memory} {b : Test} {i n : String}

namespace Frame

theorem refl (P : Program) (s : Memory) : Frame P s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem trans (h : Frame P s s') (h' : Frame P s' s'') : Frame P s s'' :=
  ⟨fun x hx => (h'.nat x hx).trans (h.nat x hx),
    fun x hx => (h'.natArray x hx).trans (h.natArray x hx),
    fun x hx => (h'.real x hx).trans (h.real x hx),
    fun x hx => (h'.realArray x hx).trans (h.realArray x hx)⟩

/-- A larger program writes more. -/
theorem mono (h : Frame P s s') (hn : P.natWrites ⊆ P'.natWrites)
    (ha : P.natArrayWrites ⊆ P'.natArrayWrites) (hr : P.realWrites ⊆ P'.realWrites)
    (hra : P.realArrayWrites ⊆ P'.realArrayWrites) : Frame P' s s' :=
  ⟨fun x hx => h.nat x (mt (@hn x) hx), fun x hx => h.natArray x (mt (@ha x) hx),
    fun x hx => h.real x (mt (@hr x) hx), fun x hx => h.realArray x (mt (@hra x) hx)⟩

/-- The body of a loop writes what the loop writes. -/
theorem forLt (h : Frame P s s') : Frame (.forLt i n P) s s' := by
  apply h.mono <;> intro x hx <;>
    simp [Program.forLt, Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, hx]

theorem forLt_setNat (s : Memory) (v : ℕ) : Frame (.forLt i n P) s (s.setNat i v) := by
  refine ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have : x ≠ i := by
    rintro rfl
    simp [Program.forLt, Program.natWrites] at hx
  simp [this]

end Frame

/-- The loop `for i < n` whose iterations take at most `c` steps each, tests included. Its body can
use that the loop has changed only what its text assigns. -/
theorem Within.forLt_frame {N c : ℕ} (I : ℕ → Memory → Prop) (hin : n ≠ i) (hn : s.nat n = N)
    (hi : i ∉ P.natWrites) (hn' : n ∉ P.natWrites) (start : I 0 (s.setNat i 0))
    (step : ∀ j s', j < N → s'.nat i = j → Frame (.forLt i n P) s s' → I j s' →
      Within P s' c fun s'' => I (j + 1) (s''.setNat i (j + 1))) :
    Within (.forLt i n P) s ((c + 2) * N + 2) fun s' =>
      I N s' ∧ Frame (.forLt i n P) s s' := by
  refine (Within.forLt (c := c) (fun j s' => I j s' ∧ Frame (.forLt i n P) s s') hin hn
    ⟨start, Frame.forLt_setNat s 0⟩ ?_).mono le_rfl fun s' h => h.1
  rintro j s' hj hj' hN ⟨hI, hf⟩
  refine (step j s' hj hj' hf hI).frame.mono le_rfl ?_
  rintro s'' ⟨hI', hf'⟩
  exact ⟨(hf'.nat i hi).trans hj', (hf'.nat n hn').trans hN, hI',
    hf.trans (hf'.forLt.trans (Frame.forLt_setNat s'' _))⟩

end Goldberg1984
