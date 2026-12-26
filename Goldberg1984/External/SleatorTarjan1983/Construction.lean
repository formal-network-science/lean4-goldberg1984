module

public import Goldberg1984.External.SleatorTarjan1983.LinkCut.Changes

/-! # Dynamic trees exist

The programs of the operations use only additions and subtractions of the costs and comparisons, and
assign only their own names. Together with their specifications this gives the dynamic trees of
Sleator and Tarjan, J. Comput. System Sci. 26 (1983), 362-391, with the solid paths kept as the
self-adjusting trees of "Self-adjusting binary search trees", J. ACM 32 (1985). -/

@[expose] public section

namespace External.SleatorTarjan1983

open Goldberg1984

/-- The names that the operations assign, without their prefixes. -/
private def suffixes : List String :=
  ["v", "w", "c", "a", "b", "d", "e", "f", "h", "i", "l", "m", "p", "q", "r", "s", "t", "u", "x",
    "y", "z"]

private theorem mem_treeNames {x : String}
    (h : ∃ y ∈ suffixes, x = "b.x." ++ y ∨ x = "b.y." ++ y) : x ∈ treeNames := by
  obtain ⟨y, -, h | h⟩ := h
  exacts [.inl ⟨y, h⟩, .inr ⟨y, h⟩]

section WritesIn

variable {P Q : Program} {S : Set String} {b : Test} {x : String} {i e : NatExpr} {r : RealExpr}

private theorem writesIn_skip : Program.skip.WritesIn S := by
  constructor <;> simp [Program.natWrites, Program.natArrayWrites, Program.realWrites,
    Program.realArrayWrites]

private theorem writesIn_setNat : (x ≔ e).WritesIn S ↔ x ∈ S :=
  ⟨fun h => h.nat x (by simp [Program.natWrites]), fun h => by
    constructor <;> simp [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, h]⟩

private theorem writesIn_setNatArray : (x⟦i⟧ ≔ e).WritesIn S ↔ x ∈ S :=
  ⟨fun h => h.natArray x (by simp [Program.natArrayWrites]), fun h => by
    constructor <;> simp [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, h]⟩

private theorem writesIn_setReal : (x ≔ᵣ r).WritesIn S ↔ x ∈ S :=
  ⟨fun h => h.real x (by simp [Program.realWrites]), fun h => by
    constructor <;> simp [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, h]⟩

private theorem writesIn_setRealArray : (x⟦i⟧ ≔ᵣ r).WritesIn S ↔ x ∈ S :=
  ⟨fun h => h.realArray x (by simp [Program.realArrayWrites]), fun h => by
    constructor <;> simp [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, h]⟩

private theorem writesIn_seq : (P ;; Q).WritesIn S ↔ P.WritesIn S ∧ Q.WritesIn S := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, List.mem_append, or_imp, forall_and] at h1 h2 h3 h4
    exact ⟨⟨h1.1, h2.1, h3.1, h4.1⟩, ⟨h1.2, h2.2, h3.2, h4.2⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h1', h2', h3', h4'⟩⟩
    constructor <;> simp only [Program.natWrites, Program.natArrayWrites, Program.realWrites,
      Program.realArrayWrites, List.mem_append, or_imp, forall_and]
    exacts [⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩]

private theorem writesIn_cond : (Program.cond b P Q).WritesIn S ↔ P.WritesIn S ∧ Q.WritesIn S :=
  ⟨fun h => writesIn_seq.1 ⟨h.nat, h.natArray, h.real, h.realArray⟩, fun h => by
    have := writesIn_seq.2 h
    exact ⟨this.nat, this.natArray, this.real, this.realArray⟩⟩

private theorem writesIn_loop : (Program.loop b P).WritesIn S ↔ P.WritesIn S :=
  ⟨fun h => ⟨h.nat, h.natArray, h.real, h.realArray⟩,
    fun h => ⟨h.nat, h.natArray, h.real, h.realArray⟩⟩

end WritesIn

/-- The operations. -/
private abbrev operations : List Program :=
  [initProg, rootProg, costProg, minProg, addProg, linkProg, cutProg]

private theorem operations_isAdditive : ∀ P ∈ operations, P.IsAdditive := by
  have h1 : pull.IsAdditive := by
    simp [pull, pullLeft, pullRight, Program.IsAdditive, RealExpr.IsAdditive]
  have h2 : rotProg.IsAdditive := by
    simp [rotProg, rotPointers, rotChildren, rotParents, hang, h1, Program.IsAdditive,
      RealExpr.IsAdditive]
  have h3 : splayProg.IsAdditive := by
    simp [splayProg, stepProg, h2, Program.IsAdditive]
  have h4 : exposeProg.IsAdditive := by
    simp [exposeProg, exposeStep, spliceProg, splicePointers, h1, h3, Program.IsAdditive,
      RealExpr.IsAdditive]
  simp [initProg, initNode, rootProg, costProg, minProg, addProg, linkProg, cutProg, cutPointers,
    exposeArg, Program.forLt, h1, h3, h4, Program.IsAdditive, RealExpr.IsAdditive]

private theorem operations_writesIn : ∀ P ∈ operations, P.WritesIn treeNames := by
  have h1 : pull.WritesIn treeNames := by
    simp only [pull, pullLeft, pullRight, writesIn_seq, writesIn_cond, writesIn_skip,
      writesIn_setNatArray, writesIn_setReal, writesIn_setRealArray, and_true, true_and]
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> exact mem_treeNames (by decide)
  have h2 : rotProg.WritesIn treeNames := by
    simp only [rotProg, rotPointers, rotChildren, rotParents, hang, h1, writesIn_seq, writesIn_cond,
      writesIn_skip, writesIn_setNat, writesIn_setNatArray, writesIn_setReal,
      writesIn_setRealArray, and_true, true_and]
    refine ⟨⟨?_, ?_, ?_, ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> exact mem_treeNames (by decide)
  have h3 : splayProg.WritesIn treeNames := by
    simp only [splayProg, stepProg, h2, writesIn_seq, writesIn_cond, writesIn_loop, writesIn_skip,
      writesIn_setNat, and_true, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact mem_treeNames (by decide)
  have h4 : exposeProg.WritesIn treeNames := by
    simp only [exposeProg, exposeStep, spliceProg, splicePointers, h1, h3, writesIn_seq,
      writesIn_loop, writesIn_setNat, writesIn_setNatArray, writesIn_setRealArray, and_true,
      true_and]
    refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> exact mem_treeNames (by decide)
  have h5 : exposeArg.WritesIn treeNames := by
    simp only [exposeArg, h4, writesIn_seq, writesIn_setNat, and_true]
    exact mem_treeNames (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, initProg,
    initNode, rootProg, costProg, minProg, addProg, linkProg, cutProg, cutPointers, Program.forLt,
    h1, h3, h4, h5, writesIn_seq, writesIn_loop, writesIn_setNat, writesIn_setNatArray,
    writesIn_setReal, writesIn_setRealArray, and_true, true_and]
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact mem_treeNames (by decide)

/-- Dynamic trees exist, with `O(log k)` amortized time for each operation. -/
theorem nonempty_dynamicTrees : Nonempty DynamicTrees :=
  ⟨{init := initProg
    root := rootProg
    cost := costProg
    min := minProg
    add := addProg
    link := linkProg
    cut := cutProg
    Rep := Rep
    C := 10000
    isAdditive := operations_isAdditive
    writesIn := operations_writesIn
    congr := by
      rintro k s s' F φ ⟨hF, T, c, hm, rfl⟩ hs
      have key : ∀ y, "b.y." ++ y ∉ (named "b.y.")ᶜ := fun y h => h ⟨y, rfl⟩
      refine ⟨hF, T, c, hm.congr (fun a ha => hs.natArray a ?_) (fun a ha => hs.realArray a ?_),
        rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      · obtain rfl | rfl | rfl | rfl | rfl | rfl := ha
        exacts [key "l", key "r", key "p", key "s", key "m", key "t"]
      · obtain rfl | rfl := ha
        exacts [key "c", key "d"]
    isForest := fun h => h.1
    init_spec := initProg_spec
    root_spec := rootProg_spec
    cost_spec := costProg_spec
    min_spec := minProg_spec
    add_spec := addProg_spec
    link_spec := linkProg_spec
    cut_spec := cutProg_spec}⟩

end External.SleatorTarjan1983
