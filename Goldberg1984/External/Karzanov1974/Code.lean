module

public import Goldberg1984.Machine.Loops
public import Goldberg1984.Machine.Rename

/-! # The program of Karzanov's algorithm

The program reads the residual network and the levels in the names with the prefix `d.`, and has its
own memory in the names with the prefix `b.`:

- `b.f` and `b.e` are the function on the arcs and the excess of the nodes;
- `b.cur[x]` is the place in the list of the arcs that leave `x` of the first arc that has not been
  passed over;
- `b.cl[x]` is `1` when the arcs that enter `x` are closed, and `0` otherwise;
- the additions are numbered below `b.m`. The addition `j` is that of the amount `b.rd[j]` to the
  arc `b.ra[j]`, and `b.rn[j]` gives the one before it in the list of its node. The list of `x`
  starts at `b.top[x]`. As in the lists of arcs, `j + 1` stands for the addition `j`, and `0` for
  the end;
- `b.x` is the current node, `b.a` the current arc, `b.h` its other end, `b.w` the amount sent. -/

@[expose] public section

namespace External.Karzanov1974

open Goldberg1984

/-- Runs `P` when the arc `b.a` from `b.x` to `b.h` is an arc of the layered network that is not
closed, and `P'` otherwise. -/
def ifOpen (P P' : Program) : Program :=
  .cond (.zero <ᵣ "d.r"⟪"b.a"⟫ᵣ)
    (.cond ("d.lv"⟪"b.h"⟫ =ₙ .succ "d.lv"⟪"b.x"⟫)
      (.cond ("d.lv"⟪"b.x"⟫ <ₙ "d.lv"⟪"d.t"⟫)
        (.cond ("b.cl"⟪"b.h"⟫ =ₙ 𝟎) P P') P') P') P'

/-- Puts the addition of `b.w` to the arc `b.a` at the head of the list of the node `b.h`. -/
def record : Program :=
  "b.ra"⟦"b.m"⟧ ≔ "b.a" ;;
  "b.rd"⟦"b.m"⟧ ≔ᵣ "b.w" ;;
  "b.rn"⟦"b.m"⟧ ≔ "b.top"⟪"b.h"⟫ ;;
  "b.m" ≔ .succ "b.m" ;;
  "b.top"⟦"b.h"⟧ ≔ "b.m"

/-- Sends the amount `b.w` from `b.x` to `b.h` in the arc `b.a`. -/
def sendArc : Program :=
  "b.f"⟦"b.a"⟧ ≔ᵣ "b.f"⟪"b.a"⟫ᵣ +ᵣ "b.w" ;;
  "b.e"⟦"b.x"⟧ ≔ᵣ "b.e"⟪"b.x"⟫ᵣ -ᵣ "b.w" ;;
  "b.e"⟦"b.h"⟧ ≔ᵣ "b.e"⟪"b.h"⟫ᵣ +ᵣ "b.w" ;;
  record

/-- The first remaining arc of `b.x`, whose list is not empty, takes as much of the excess as it
can. It is passed over when it is saturated or cannot take any flow. -/
def tryArc : Program :=
  "b.a" ≔ .pred "b.cur"⟪"b.x"⟫ ;;
  "b.h" ≔ "d.v"⟪"b.a"⟫ ;;
  ifOpen
    ("b.w" ≔ᵣ "d.r"⟪"b.a"⟫ᵣ -ᵣ "b.f"⟪"b.a"⟫ᵣ ;;
      .cond ("b.e"⟪"b.x"⟫ᵣ <ᵣ "b.w") ("b.w" ≔ᵣ "b.e"⟪"b.x"⟫ᵣ)
        ("b.cur"⟦"b.x"⟧ ≔ "d.next"⟪"b.a"⟫) ;;
      sendArc)
    ("b.cur"⟦"b.x"⟧ ≔ "d.next"⟪"b.a"⟫)

/-- `b.p` becomes the place of the first remaining arc of `b.x`, or `0` when `b.x` has no such arc
or no excess. -/
def nextArc : Program :=
  .cond (.zero <ᵣ "b.e"⟪"b.x"⟫ᵣ) ("b.p" ≔ "b.cur"⟪"b.x"⟫) ("b.p" ≔ 𝟎)

/-- The node `b.x` sends its excess in its remaining arcs, one after the other. -/
def sendExcess : Program :=
  nextArc ;; .loop (𝟎 <ₙ "b.p") (tryArc ;; nextArc)

/-- Runs `P` when `b.x` is neither the source nor the sink. -/
def ifInner (P : Program) : Program :=
  .cond ("b.x" =ₙ "d.s") .skip (.cond ("b.x" =ₙ "d.t") .skip P)

/-- The first part of an iteration: the nodes send their excess, in the order of the levels. -/
def advance : Program :=
  .forLt "b.i" "d.c" ("b.x" ≔ "d.q"⟪"b.i"⟫ ;; ifInner sendExcess)

/-- The amount `b.w` returns from `b.x` to `b.h` in the arc `b.a`, and the addition `b.j` leaves the
list of `b.x`. -/
def undoArc : Program :=
  "b.f"⟦"b.a"⟧ ≔ᵣ "b.f"⟪"b.a"⟫ᵣ -ᵣ "b.w" ;;
  "b.e"⟦"b.h"⟧ ≔ᵣ "b.e"⟪"b.h"⟫ᵣ +ᵣ "b.w" ;;
  "b.e"⟦"b.x"⟧ ≔ᵣ "b.e"⟪"b.x"⟫ᵣ -ᵣ "b.w" ;;
  "b.top"⟦"b.x"⟧ ≔ "b.rn"⟪"b.j"⟫

/-- The last addition to `b.x` is undone, in full or up to the excess of `b.x`. -/
def undoLast : Program :=
  "b.j" ≔ .pred "b.top"⟪"b.x"⟫ ;;
  "b.a" ≔ "b.ra"⟪"b.j"⟫ ;;
  "b.h" ≔ "d.u"⟪"b.a"⟫ ;;
  "b.w" ≔ᵣ "b.rd"⟪"b.j"⟫ᵣ ;;
  .cond ("b.e"⟪"b.x"⟫ᵣ <ᵣ "b.w") ("b.w" ≔ᵣ "b.e"⟪"b.x"⟫ᵣ) .skip ;;
  undoArc

/-- The node `b.x` is balanced: the arcs that enter it are closed, and it returns its excess. -/
def balanceNode : Program :=
  "b.cl"⟦"b.x"⟧ ≔ 𝟏 ;; .loop (.zero <ᵣ "b.e"⟪"b.x"⟫ᵣ) undoLast

/-- The second part of an iteration: the nodes with an excess in the last level that has some are
balanced. The nodes are visited in the reverse order of the levels, and `b.l` is this level, or `0`
as long as no node with an excess has been met. -/
def balance : Program :=
  "b.l" ≔ 𝟎 ;; "b.i" ≔ "d.c" ;;
  .loop (𝟎 <ₙ "b.i")
    ("b.i" ≔ .pred "b.i" ;; "b.x" ≔ "d.q"⟪"b.i"⟫ ;;
      ifInner (.cond (.zero <ᵣ "b.e"⟪"b.x"⟫ᵣ)
        (.cond ("b.l" =ₙ 𝟎) ("b.l" ≔ "d.lv"⟪"b.x"⟫) .skip ;;
          .cond ("b.l" =ₙ "d.lv"⟪"b.x"⟫) balanceNode .skip) .skip))

/-- The function is `0` on every arc. -/
def initArcs : Program := .forLt "b.i" "d.m" ("b.f"⟦"b.i"⟧ ≔ᵣ .zero)

/-- No node has an excess, no arc is closed or passed over, and there are no additions. -/
def initNodes : Program :=
  .forLt "b.i" "d.n" ("b.e"⟦"b.i"⟧ ≔ᵣ .zero ;; "b.cl"⟦"b.i"⟧ ≔ 𝟎 ;;
    "b.cur"⟦"b.i"⟧ ≔ "d.first"⟪"b.i"⟫ ;; "b.top"⟦"b.i"⟧ ≔ 𝟎)

/-- The arcs that leave the source are saturated. -/
def startSource : Program :=
  "b.x" ≔ "d.s" ;; "b.p" ≔ "b.cur"⟪"b.x"⟫ ;;
  .loop (𝟎 <ₙ "b.p")
    ("b.a" ≔ .pred "b.p" ;; "b.h" ≔ "d.v"⟪"b.a"⟫ ;;
      "b.cur"⟦"b.x"⟧ ≔ "d.next"⟪"b.a"⟫ ;;
      ifOpen ("b.w" ≔ᵣ "d.r"⟪"b.a"⟫ᵣ -ᵣ "b.f"⟪"b.a"⟫ᵣ ;; sendArc) .skip ;;
      "b.p" ≔ "b.cur"⟪"b.x"⟫)

/-- Karzanov's program for a blocking flow: iterations of the two parts, until no node has an
excess. -/
def blockingFlow : Program :=
  initArcs ;; initNodes ;; "b.m" ≔ 𝟎 ;; startSource ;; "b.l" ≔ 𝟏 ;;
  .loop (𝟎 <ₙ "b.l") (advance ;; balance)

theorem blockingFlow_isAdditive : blockingFlow.IsAdditive := by
  simp [blockingFlow, initArcs, initNodes, startSource, advance, balance, balanceNode, undoLast,
    undoArc, ifInner, sendExcess, nextArc, tryArc, sendArc, record, ifOpen, Program.forLt,
    Program.IsAdditive, RealExpr.IsAdditive]

/-- The names that start with `b.`. -/
theorem mem_named {x : String} (y : String) (h : x = "b." ++ y) : x ∈ named "b." := ⟨y, h⟩

/-- Proves that a program assigns only names that start with `b.`, by the list of its names. -/
local macro "writes_in_b" : tactic => `(tactic|
  (constructor <;> intro x hx <;>
    simp only [blockingFlow, initArcs, initNodes, startSource, advance, balance, balanceNode,
      undoLast, undoArc, ifInner, sendExcess, nextArc, tryArc, sendArc, record, ifOpen,
      Program.forLt, Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      false_or, or_self] at hx <;>
    (try casesm* _ ∨ _) <;> subst hx
   all_goals first
    | exact mem_named "i" rfl | exact mem_named "m" rfl | exact mem_named "x" rfl
    | exact mem_named "p" rfl | exact mem_named "a" rfl | exact mem_named "h" rfl
    | exact mem_named "l" rfl | exact mem_named "j" rfl | exact mem_named "w" rfl
    | exact mem_named "f" rfl | exact mem_named "e" rfl | exact mem_named "rd" rfl
    | exact mem_named "cl" rfl | exact mem_named "cur" rfl | exact mem_named "top" rfl
    | exact mem_named "ra" rfl | exact mem_named "rn" rfl))

theorem blockingFlow_writesIn : blockingFlow.WritesIn (named "b.") := by writes_in_b

theorem initNodes_writesIn : initNodes.WritesIn (named "b.") := by writes_in_b

theorem sendArc_writesIn : sendArc.WritesIn (named "b.") := by writes_in_b

theorem undoArc_writesIn : undoArc.WritesIn (named "b.") := by writes_in_b

/-- A program that assigns only names of `S` keeps the other names. -/
theorem agreeOff_of_frame {P : Program} {S : Set String} {s s' : Memory}
    (hF : Frame P s s') (h : P.WritesIn S) : AgreeOff S s s' :=
  ⟨fun x hx => hF.nat x fun hm => hx (h.nat x hm),
    fun x hx => hF.natArray x fun hm => hx (h.natArray x hm),
    fun x hx => hF.real x fun hm => hx (h.real x hm),
    fun x hx => hF.realArray x fun hm => hx (h.realArray x hm)⟩

/-- The names that start with `d.` do not start with `b.`. -/
theorem notMem_named (y : String) : "d." ++ y ∉ named "b." := by
  rintro ⟨z, hz⟩
  simpa using congrArg String.toList hz

end External.Karzanov1974
