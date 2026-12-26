module

public import Goldberg1984.External.SleatorTarjan1983.DynamicTrees
public import Goldberg1984.Machine.Loops

/-! # The program for a blocking flow

The algorithm of Sleator and Tarjan 1983, Section 6, on the dynamic trees `Y`, for a residual
network in the memory (`External.Dinitz1970.HoldsResidual`) with its levels in the array `d.lv`. The
arrays of the program are

* `b.cur`: the first arc out of a node that is not examined yet, in the lists of the network;
* `b.arc`: `a + 1` when the arc `a` is the edge from the node to its parent, and `0` for a root;
* `b.dead`: `1` when the arcs into the node are deleted;
* `b.f`: the recorded flow of an arc.

The lists of the network have all the arcs of the residual network. Whether an arc is in the layered
network, and whether it is deleted, is tested when it is examined. -/

@[expose] public section

namespace External.SleatorTarjan1983.Flow

open Goldberg1984

variable (Y : DynamicTrees)

/-- Every arc has the flow `0`. -/
def clearFlow : Program := .forLt "b.i" "d.m" ("b.f"⟦"b.i"⟧ ≔ᵣ .zero)

/-- Every node is a root, is not dead, and has all its arcs left to examine. -/
def clearNodes : Program :=
  .forLt "b.i" "d.n" ("b.cur"⟦"b.i"⟧ ≔ "d.first"⟪"b.i"⟫ ;; "b.arc"⟦"b.i"⟧ ≔ 𝟎 ;;
    "b.dead"⟦"b.i"⟧ ≔ 𝟎)

/-- The preparation of the search. -/
def prepare : Program := clearFlow ;; clearNodes ;; "b.x.k" ≔ "d.n" ;; Y.init

/-- The flow of the arc `b.a`, the edge from the node `b.w` to its parent, is recorded when its
unused capacity is `b.x.c`, and the edge is deleted. -/
def record : Program :=
  "b.f"⟦"b.a"⟧ ≔ᵣ "d.r"⟪"b.a"⟫ᵣ -ᵣ "b.x.c" ;; "b.arc"⟦"b.w"⟧ ≔ 𝟎 ;; "b.x.v" ≔ "b.w" ;; Y.cut

/-- Step 2: the next arc out of the node `b.v` is examined. When it is in the layered network and is
not deleted, it becomes an edge of the forest. -/
def extend : Program :=
  "b.a" ≔ .pred "b.cur"⟪"b.v"⟫ ;; "b.cur"⟦"b.v"⟧ ≔ "d.next"⟪"b.a"⟫ ;; "b.w" ≔ "d.v"⟪"b.a"⟫ ;;
  .cond (.zero <ᵣ "d.r"⟪"b.a"⟫ᵣ)
    (.cond ("d.lv"⟪"b.w"⟫ =ₙ .succ "d.lv"⟪"b.v"⟫)
      (.cond ("d.lv"⟪"b.v"⟫ <ₙ "d.lv"⟪"d.t"⟫)
        (.cond ("b.dead"⟪"b.w"⟫ =ₙ 𝟎)
          ("b.arc"⟦"b.v"⟧ ≔ .succ "b.a" ;; "b.x.v" ≔ "b.v" ;; "b.x.w" ≔ "b.w" ;;
            "b.x.c" ≔ᵣ "d.r"⟪"b.a"⟫ᵣ ;; Y.link)
          .skip) .skip) .skip) .skip

/-- The arc into the node `b.v` that is the reverse of the arc `b.p - 1` is deleted. -/
def deleteArc : Program :=
  "b.p" ≔ .pred "b.p" ;; "b.a" ≔ "d.rev"⟪"b.p"⟫ ;; "b.w" ≔ "d.v"⟪"b.p"⟫ ;;
  .cond ("b.arc"⟪"b.w"⟫ =ₙ .succ "b.a") ("b.x.v" ≔ "b.w" ;; Y.cost ;; record Y) .skip ;;
  "b.p" ≔ "d.next"⟪"b.p"⟫

/-- Step 3: the node `b.v` dies, and every arc into it is deleted. -/
def retreat : Program :=
  "b.dead"⟦"b.v"⟧ ≔ 𝟏 ;; "b.p" ≔ "d.first"⟪"b.v"⟫ ;; .loop (𝟎 <ₙ "b.p") (deleteArc Y)

/-- Step 5: an arc without unused capacity on the path from the source is deleted. When there is
none, `b.go` becomes `0`. -/
def saturate : Program :=
  .cond ("b.arc"⟪"d.s"⟫ =ₙ 𝟎) ("b.go" ≔ 𝟎)
    ("b.x.v" ≔ "d.s" ;; Y.min ;;
      .cond (.zero <ᵣ "b.x.c") ("b.go" ≔ 𝟎)
        ("b.w" ≔ "b.x.w" ;; "b.a" ≔ .pred "b.arc"⟪"b.w"⟫ ;; record Y))

/-- Steps 4 and 5: the least unused capacity on the path from the source to the sink is sent through
it, and the arcs that have no unused capacity any more are deleted. -/
def augment : Program :=
  "b.x.v" ≔ "d.s" ;; Y.min ;; "b.x.c" ≔ᵣ .zero -ᵣ "b.x.c" ;; "b.x.v" ≔ "d.s" ;; Y.add ;;
    "b.go" ≔ 𝟏 ;; .loop ("b.go" =ₙ 𝟏) (saturate Y)

/-- Step 1, and the choice of the next step. When the source has no arc left, `b.run` becomes
`0`. -/
def step : Program :=
  "b.x.v" ≔ "d.s" ;; Y.root ;; "b.v" ≔ "b.x.w" ;;
  .cond ("b.v" =ₙ "d.t") (augment Y)
    (.cond ("b.cur"⟪"b.v"⟫ =ₙ 𝟎) (.cond ("b.v" =ₙ "d.s") ("b.run" ≔ 𝟎) (retreat Y)) (extend Y))

/-- The flow of the arcs that are still edges of the forest is recorded. -/
def finish : Program :=
  .forLt "b.i" "d.n" (.cond ("b.arc"⟪"b.i"⟫ =ₙ 𝟎) .skip
    ("b.a" ≔ .pred "b.arc"⟪"b.i"⟫ ;; "b.x.v" ≔ "b.i" ;; Y.cost ;;
      "b.f"⟦"b.a"⟧ ≔ᵣ "d.r"⟪"b.a"⟫ᵣ -ᵣ "b.x.c"))

/-- The program that finds a blocking flow. -/
def blockingFlow : Program :=
  prepare Y ;; "b.run" ≔ 𝟏 ;; .loop ("b.run" =ₙ 𝟏) (step Y) ;; finish Y

/-! ### The names that the program assigns, and its operations -/

/-- The registers and arrays that the program assigns besides those of the trees. -/
def flowNames : Set String :=
  {x | x ∈ ["b.i", "b.v", "b.w", "b.a", "b.p", "b.go", "b.run", "b.x.k", "b.x.v", "b.x.w", "b.x.c",
    "b.cur", "b.arc", "b.dead", "b.f"]}

theorem treeNames_subset : treeNames ⊆ named "b." := by
  rintro x (⟨y, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨"x." ++ y, by rw [← String.append_assoc]; rfl⟩
  · exact ⟨"y." ++ y, by rw [← String.append_assoc]; rfl⟩

theorem flowNames_subset : flowNames ⊆ named "b." := by
  intro x hx
  simp only [flowNames, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> exact mem_named (by decide)

section Writes

variable {P Q : Program} {S S' : Set String}

theorem writesIn_cond {b : Test} : (Program.cond b P Q).WritesIn S ↔
    P.WritesIn S ∧ Q.WritesIn S :=
  ⟨fun h => Program.writesIn_seq.1 ⟨h.nat, h.natArray, h.real, h.realArray⟩,
    fun h => have h := Program.writesIn_seq.2 h; ⟨h.nat, h.natArray, h.real, h.realArray⟩⟩

theorem writesIn_loop {b : Test} : (Program.loop b P).WritesIn S ↔ P.WritesIn S :=
  ⟨fun h => ⟨h.nat, h.natArray, h.real, h.realArray⟩,
    fun h => ⟨h.nat, h.natArray, h.real, h.realArray⟩⟩

theorem writesIn_skip : Program.skip.WritesIn S := by
  constructor <;> intro x hx <;> cases hx

theorem writesIn_setNat {x : String} {e : NatExpr} : (x ≔ e).WritesIn S ↔ x ∈ S := by
  refine ⟨fun h => h.nat x List.mem_cons_self, fun h => ?_⟩
  constructor <;> intro y hy
  · exact List.mem_singleton.1 hy ▸ h
  all_goals cases hy

theorem writesIn_setNatArray {x : String} {i e : NatExpr} : (x⟦i⟧ ≔ e).WritesIn S ↔ x ∈ S := by
  refine ⟨fun h => h.natArray x List.mem_cons_self, fun h => ?_⟩
  constructor <;> intro y hy
  · cases hy
  · exact List.mem_singleton.1 hy ▸ h
  all_goals cases hy

theorem writesIn_setReal {x : String} {e : RealExpr} : (x ≔ᵣ e).WritesIn S ↔ x ∈ S := by
  refine ⟨fun h => h.real x List.mem_cons_self, fun h => ?_⟩
  constructor <;> intro y hy
  · cases hy
  · cases hy
  · exact List.mem_singleton.1 hy ▸ h
  · cases hy

theorem writesIn_setRealArray {x : String} {i : NatExpr} {e : RealExpr} :
    (x⟦i⟧ ≔ᵣ e).WritesIn S ↔ x ∈ S := by
  refine ⟨fun h => h.realArray x List.mem_cons_self, fun h => ?_⟩
  constructor <;> intro y hy
  · cases hy
  · cases hy
  · cases hy
  · exact List.mem_singleton.1 hy ▸ h

theorem writesIn_mono (h : P.WritesIn S) (hS : S ⊆ S') : P.WritesIn S' :=
  ⟨fun x hx => hS (h.nat x hx), fun x hx => hS (h.natArray x hx), fun x hx => hS (h.real x hx),
    fun x hx => hS (h.realArray x hx)⟩

end Writes

/-- The program assigns only names with the prefix `b.`. -/
theorem blockingFlow_writesIn : (blockingFlow Y).WritesIn (named "b.") := by
  have hY := fun P hP => writesIn_mono (Y.writesIn P hP) treeNames_subset
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hY
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hY
  have hb : ∀ x ∈ flowNames, x ∈ named "b." := fun x hx => flowNames_subset hx
  simp only [flowNames, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
    forall_eq_or_imp, forall_eq] at hb
  simp only [blockingFlow, prepare, clearFlow, clearNodes, step, augment, saturate, retreat,
    deleteArc, extend, record, finish, Program.forLt, Program.writesIn_seq, writesIn_cond,
    writesIn_loop, writesIn_skip, writesIn_setNat, writesIn_setNatArray, writesIn_setReal, writesIn_setRealArray,
    h1, h2, h3, h4, h5, h6, h7, hb, and_self]

/-- The program only adds, subtracts and compares real numbers. -/
theorem blockingFlow_isAdditive : (blockingFlow Y).IsAdditive := by
  have hY := Y.isAdditive
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hY
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hY
  simp [blockingFlow, prepare, clearFlow, clearNodes, step, augment, saturate, retreat,
    deleteArc, extend, record, finish, Program.forLt, Program.IsAdditive, RealExpr.IsAdditive,
    h1, h2, h3, h4, h5, h6, h7]

end External.SleatorTarjan1983.Flow
