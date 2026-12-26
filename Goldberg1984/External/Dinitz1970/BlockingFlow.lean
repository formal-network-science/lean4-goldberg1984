module

public import Goldberg1984.Machine.Rename
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation

/-! # Blocking flows in the layered network of the shortest paths

The algorithm of Dinitz (1970) finds a maximum flow in phases, one for each distance from the source
to the sink in the *residual network*. As in Karzanov (1974), a phase here finds one *blocking flow*
in a layered network: a flow that saturates an arc of each of its paths from the source to the sink.
This file has the residual network and its place in the memory of the machine, and says what a
program that finds a blocking flow does. The names of the phases have the prefix `d.`, and a program
for a blocking flow assigns only names with the prefix `b.`.

Departure from Dinitz and Karzanov: the layered network has the arcs of all the shortest paths from
the source, up to the level of the sink, and so has dead ends, nodes from which it has no path to
the sink. In both articles it has only the arcs of the shortest paths from the source to the sink.
The one here needs one search instead of two. It is the layered network of Even and Itai, by the
account of Dinitz ("Dinitz' algorithm: the original version and Even's version", 2006, Section 3).
-/

@[expose] public section

namespace External.Dinitz1970

open Goldberg1984

/-- A residual network: the nodes are `0, …, k - 1`, the arcs `0, …, A - 1`. Each arc `a` leads from
`tail a` to `head a`, has the residual capacity `r a`, and has a reverse arc `rev a`. -/
structure Residual where
  k : ℕ
  A : ℕ
  source : ℕ
  sink : ℕ
  tail : ℕ → ℕ
  head : ℕ → ℕ
  rev : ℕ → ℕ
  r : ℕ → ℝ

/-- The conditions on a residual network. -/
structure Residual.Valid (R : Residual) : Prop where
  source_lt : R.source < R.k
  sink_lt : R.sink < R.k
  source_ne_sink : R.source ≠ R.sink
  tail_lt : ∀ a < R.A, R.tail a < R.k
  head_lt : ∀ a < R.A, R.head a < R.k
  tail_ne_head : ∀ a < R.A, R.tail a ≠ R.head a
  rev_lt : ∀ a < R.A, R.rev a < R.A
  rev_rev : ∀ a < R.A, R.rev (R.rev a) = a
  tail_rev : ∀ a < R.A, R.tail (R.rev a) = R.head a
  head_rev : ∀ a < R.A, R.head (R.rev a) = R.tail a
  r_nonneg : ∀ a < R.A, 0 ≤ R.r a

/-- The arcs of the layered network: they have a positive residual capacity and lead from a level to
the next one, before the level of the sink. -/
def Residual.IsLayered (R : Residual) (lv : ℕ → ℕ) (a : ℕ) : Prop :=
  a < R.A ∧ 0 < R.r a ∧ lv (R.head a) = lv (R.tail a) + 1 ∧ lv (R.tail a) < lv R.sink

/-- `lv` gives the levels of the nodes: the distance from the source by arcs of positive residual
capacity, and `k` for the nodes that the source does not reach. -/
structure Residual.IsLevel (R : Residual) (lv : ℕ → ℕ) : Prop where
  source : lv R.source = 0
  eq_source : ∀ x < R.k, lv x = 0 → x = R.source
  le : ∀ x < R.k, lv x ≤ R.k
  step : ∀ a < R.A, 0 < R.r a → lv (R.tail a) < R.k → lv (R.head a) ≤ lv (R.tail a) + 1
  pred : ∀ x < R.k, 0 < lv x → lv x < R.k →
    ∃ a < R.A, 0 < R.r a ∧ R.head a = x ∧ lv x = lv (R.tail a) + 1

/-- `f` is a blocking flow of the layered network. -/
structure Residual.IsBlockingFlow (R : Residual) (lv : ℕ → ℕ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ a < R.A, 0 ≤ f a
  le : ∀ a < R.A, f a ≤ R.r a
  layered : ∀ a < R.A, f a ≠ 0 → R.IsLayered lv a
  conservation : ∀ x < R.k, x ≠ R.source → x ≠ R.sink →
    ∑ a ∈ Finset.range R.A with R.head a = x, f a =
      ∑ a ∈ Finset.range R.A with R.tail a = x, f a
  blocking : ¬ Relation.ReflTransGen
    (fun x y => ∃ a, R.IsLayered lv a ∧ R.tail a = x ∧ R.head a = y ∧ f a < R.r a) R.source R.sink

/-- `p` and the array `next` give the list `l`: `p = 0` for the empty list, and otherwise
`p = a + 1` for the first element `a`, which `next a` follows in the same way. -/
def IsLinkedList (next : ℕ → ℕ) : ℕ → List ℕ → Prop
  | p, [] => p = 0
  | p, a :: l => p = a + 1 ∧ IsLinkedList next (next a) l

/-- The memory holds the residual network. The arcs that leave the node `x` are in a list: the first
one is `d.first[x] - 1`, the one after `a` is `d.next[a] - 1`, and `0` ends the list. -/
structure HoldsResidual (s : Memory) (R : Residual) : Prop where
  nodes : s.nat "d.n" = R.k
  arcs : s.nat "d.m" = R.A
  source : s.nat "d.s" = R.source
  sink : s.nat "d.t" = R.sink
  tail : ∀ a < R.A, s.natArray "d.u" a = R.tail a
  head : ∀ a < R.A, s.natArray "d.v" a = R.head a
  rev : ∀ a < R.A, s.natArray "d.rev" a = R.rev a
  r : ∀ a < R.A, s.realArray "d.r" a = R.r a
  lists : ∀ x < R.k, ∃ l : List ℕ, l.Nodup ∧ (∀ a, a ∈ l ↔ a < R.A ∧ R.tail a = x) ∧
    IsLinkedList (s.natArray "d.next") (s.natArray "d.first" x) l

/-- The memory holds the levels, in `d.lv`, and the nodes that the source reaches, in the order of
their levels: the `d.c` first entries of `d.q`. -/
structure HoldsLevels (s : Memory) (R : Residual) (lv : ℕ → ℕ) : Prop where
  level : ∀ x < R.k, s.natArray "d.lv" x = lv x
  count_le : s.nat "d.c" ≤ R.k
  mem_iff : ∀ x < R.k, lv x < R.k ↔ ∃ i < s.nat "d.c", s.natArray "d.q" i = x
  lt : ∀ i < s.nat "d.c", s.natArray "d.q" i < R.k
  injOn : ∀ i < s.nat "d.c", ∀ j < s.nat "d.c", s.natArray "d.q" i = s.natArray "d.q" j → i = j
  sorted : ∀ i j, i ≤ j → j < s.nat "d.c" → lv (s.natArray "d.q" i) ≤ lv (s.natArray "d.q" j)

/-- The program `B` finds a blocking flow, in the array `b.f`, in the time `T k A`. -/
structure FindsBlockingFlow (B : Program) (T : ℕ → ℕ → ℕ) : Prop where
  writes : B.WritesIn (named "b.")
  spec : ∀ (R : Residual) (lv : ℕ → ℕ) (s : Memory), R.Valid → R.IsLevel lv → lv R.sink < R.k →
    HoldsResidual s R → HoldsLevels s R lv →
      Within B s (T R.k R.A) fun s' => R.IsBlockingFlow lv (s'.realArray "b.f")

end External.Dinitz1970
