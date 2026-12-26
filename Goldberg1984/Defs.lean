module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Minimal

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Goldberg1984/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Goldberg1984

/-! ### Densities -/

section Densities

variable {V : Type*} {G : SimpleGraph V}

/-- The density of a graph, for a subgraph `H` of `G`: the number of edges over the number of
vertices. -/
noncomputable def density (H : G.Subgraph) : ℝ := H.edgeSet.ncard / H.verts.ncard

/-- The sum of the weights `w` of the edges of `H`. -/
noncomputable def edgeWeight (w : Sym2 V → ℝ) (H : G.Subgraph) : ℝ := ∑ᶠ e ∈ H.edgeSet, w e

/-- The sum of the weights `v` of the vertices of `H`. -/
noncomputable def nodeWeight (v : V → ℝ) (H : G.Subgraph) : ℝ := ∑ᶠ i ∈ H.verts, v i

/-- The density of a weighted graph (Section 5): the sum of the weights of the edges over the number
of vertices. -/
noncomputable def weightedDensity (w : Sym2 V → ℝ) (H : G.Subgraph) : ℝ :=
  edgeWeight w H / H.verts.ncard

/-- The density of a graph with weights on edges and nodes (Section 6): the sum of all the weights
over the number of vertices. -/
noncomputable def nodeWeightedDensity (w : Sym2 V → ℝ) (v : V → ℝ) (H : G.Subgraph) : ℝ :=
  (edgeWeight w H + nodeWeight v H) / H.verts.ncard

/-- The second density of a graph with weights on edges and nodes (Section 6): the sum of the
weights of the edges over the sum of the weights of the nodes. -/
noncomputable def ratioDensity (w : Sym2 V → ℝ) (v : V → ℝ) (H : G.Subgraph) : ℝ :=
  edgeWeight w H / nodeWeight v H

/-- `H` is a subgraph of `G` of maximum density, for the density `d`. A subgraph without vertices
has no density. -/
def IsMaximum (d : G.Subgraph → ℝ) (H : G.Subgraph) : Prop :=
  H.verts.Nonempty ∧ ∀ H' : G.Subgraph, H'.verts.Nonempty → d H' ≤ d H

/-- `D`, the maximum density of a subgraph of `G`, for the density `d`. -/
noncomputable def maximum (d : G.Subgraph → ℝ) : ℝ := sSup (d '' {H | H.verts.Nonempty})

variable (G) in
/-- The subgraph of `G` induced by the set of vertices `V₁`. -/
def induced (V₁ : Set V) : G.Subgraph := (⊤ : G.Subgraph).induce V₁

end Densities

/-! ### Networks and cuts -/

section Networks

/-- A network: a set of arcs between the nodes, their capacities, a source and a sink. -/
structure Network (N : Type*) where
  source : N
  sink : N
  arcs : Set (N × N)
  capacity : N → N → ℝ

namespace Network

variable {N : Type*} (𝒩 : Network N)

/-- The conditions on a network: the source is not the sink, no arc is a loop, the capacities are
nonnegative, and `0` where there is no arc. -/
structure IsProper : Prop where
  source_ne_sink : 𝒩.source ≠ 𝒩.sink
  loopless : ∀ i, (i, i) ∉ 𝒩.arcs
  capacity_nonneg : ∀ i j, 0 ≤ 𝒩.capacity i j
  capacity_eq_zero : ∀ i j, (i, j) ∉ 𝒩.arcs → 𝒩.capacity i j = 0

/-- `(S, T)`, with `T` the complement of `S`, is an `s`-`t` cut. -/
def IsCut (S : Set N) : Prop := 𝒩.source ∈ S ∧ 𝒩.sink ∉ S

/-- `c(S, T)`, the capacity of the cut: the sum of `c_ij` over `i ∈ S` and `j ∈ T`. -/
noncomputable def cutCapacity (S : Set N) : ℝ :=
  ∑ᶠ p ∈ {p : N × N | p.1 ∈ S ∧ p.2 ∉ S}, 𝒩.capacity p.1 p.2

/-- `(S, T)` is a minimum capacity cut. -/
def IsMinimumCut (S : Set N) : Prop :=
  𝒩.IsCut S ∧ ∀ S', 𝒩.IsCut S' → 𝒩.cutCapacity S ≤ 𝒩.cutCapacity S'

end Network

variable {V : Type*}

/-- The nodes of the network of Section 2: the source `s`, the sink `t` and the vertices of `G`. -/
inductive Node (V : Type*)
  | source
  | sink
  | vertex (i : V)

/-- `V₁ = S - {s}`, for a cut `(S, T)`. -/
def innerNodes (S : Set (Node V)) : Set V := {i | .vertex i ∈ S}

/-- `d_i`, the sum of the weights of the edges of `G` at the node `i`. -/
noncomputable def weightedDegree (G : SimpleGraph V) (w : Sym2 V → ℝ) (i : V) : ℝ :=
  ∑ᶠ j ∈ G.neighborSet i, w s(i, j)

open scoped Classical in
/-- The network for the guess `g`: an arc of capacity `w_ij` in each direction for each edge of
`G`, an arc of capacity `M` from the source to each node, and one of capacity
`M + 2 g b_i - d_i - 2 a_i` from each node `i` to the sink. In Section 2, `w = 1`, `M = m`, `a = 0`
and `b = 1`. In Section 5, `w` is the weight of the edges, and `M` its sum `W`. In Section 6, `a` is
the weight of the nodes for the first density, with `b = 1`, and `b` for the second, with `a = 0`,
and `M` is the number `m'`. -/
noncomputable def guessNetwork (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b : V → ℝ) (M g : ℝ) :
    Network (Node V) where
  source := .source
  sink := .sink
  arcs := {p | (∃ i j, G.Adj i j ∧ p = (.vertex i, .vertex j)) ∨
    (∃ i, p = (.source, .vertex i)) ∨ ∃ i, p = (.vertex i, .sink)}
  capacity
    | .vertex i, .vertex j => if G.Adj i j then w s(i, j) else 0
    | .source, .vertex _ => M
    | .vertex i, .sink => M + 2 * g * b i - weightedDegree G w i - 2 * a i
    | _, _ => 0

/-- The network of Section 2: the capacity of the arcs is `1` between vertices, `m` from the source,
and `m + 2 g - d_i` to the sink. -/
noncomputable def network (G : SimpleGraph V) (g : ℝ) : Network (Node V) :=
  guessNetwork G (fun _ => 1) (fun _ => 0) (fun _ => 1) G.edgeSet.ncard g

/-- The loop of the algorithm of Section 3, for the networks `𝒩 g` and the precision `δ`:
`Search 𝒩 δ i l u V₁ V₂` when it can start with the values `l`, `u`, `V₁` of its variables, be
executed `i` times, and return `V₂`. The algorithm leaves open which minimum cut it finds. -/
inductive Search (𝒩 : ℝ → Network (Node V)) (δ : ℝ) : ℕ → ℝ → ℝ → Set V → Set V → Prop
  | stop {l u : ℝ} {V₁ : Set V} (small : u - l < δ) : Search 𝒩 δ 0 l u V₁ V₁
  | lower {i : ℕ} {l u : ℝ} {V₁ V₂ : Set V} {S : Set (Node V)} (large : δ ≤ u - l)
      (cut : (𝒩 ((u + l) / 2)).IsMinimumCut S) (eq : S = {.source})
      (rest : Search 𝒩 δ i l ((u + l) / 2) V₁ V₂) : Search 𝒩 δ (i + 1) l u V₁ V₂
  | raise {i : ℕ} {l u : ℝ} {V₁ V₂ : Set V} {S : Set (Node V)} (large : δ ≤ u - l)
      (cut : (𝒩 ((u + l) / 2)).IsMinimumCut S) (ne : S ≠ {.source})
      (rest : Search 𝒩 δ i ((u + l) / 2) u (innerNodes S) V₂) : Search 𝒩 δ (i + 1) l u V₁ V₂

/-- The algorithm of Section 3, applied to `G`, can execute its loop `i` times and return the
subgraph induced by `V₁`. The graph must have two vertices: for `n = 1`, the paper's
`1 / (n (n - 1))` has no meaning, and it is `0` here, so that the loop does not end. -/
def Algorithm (G : SimpleGraph V) (i : ℕ) (V₁ : Set V) : Prop :=
  Search (network G) (1 / (Nat.card V * (Nat.card V - 1))) i 0 G.edgeSet.ncard ∅ V₁

end Networks

/-! ### The machine

The running times are those of programs on a random-access machine with unit costs. Its memory has
registers and arrays of natural numbers, which can be addresses, and registers and arrays of real
numbers. A program can copy, compare, and address indirectly. On natural numbers it can only add or
subtract one, so that the numbers it computes exceed those of the input by at most the number of
steps, times a constant that depends on the program. The arithmetic operations on real numbers have
unit cost whatever the size of the numbers: the paper does not say which operations it counts, and
its bounds hold for these. -/

section Machine

/-- The memory of the machine. Registers and arrays have names. -/
@[ext]
structure Memory where
  nat : String → ℕ
  natArray : String → ℕ → ℕ
  real : String → ℝ
  realArray : String → ℕ → ℝ

/-- The expressions whose values are natural numbers. -/
inductive NatExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | succ (e : NatExpr)
  | pred (e : NatExpr)

/-- The value of an expression. -/
def NatExpr.eval (s : Memory) : NatExpr → ℕ
  | zero => 0
  | reg x => s.nat x
  | get a i => s.natArray a (i.eval s)
  | succ e => e.eval s + 1
  | pred e => e.eval s - 1

/-- The expressions whose values are real numbers. -/
inductive RealExpr
  | zero
  | one
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | add (e e' : RealExpr)
  | sub (e e' : RealExpr)
  | mul (e e' : RealExpr)
  | div (e e' : RealExpr)

/-- The value of an expression. -/
noncomputable def RealExpr.eval (s : Memory) : RealExpr → ℝ
  | zero => 0
  | one => 1
  | reg x => s.real x
  | get a i => s.realArray a (i.eval s)
  | add e e' => e.eval s + e'.eval s
  | sub e e' => e.eval s - e'.eval s
  | mul e e' => e.eval s * e'.eval s
  | div e e' => e.eval s / e'.eval s

/-- The expression uses only additions, and subtractions, of numbers in the memory. -/
def RealExpr.IsAdditive : RealExpr → Prop
  | zero | reg _ | get _ _ => True
  | add e e' | sub e e' => e.IsAdditive ∧ e'.IsAdditive
  | one | mul _ _ | div _ _ => False

/-- The tests: comparisons of two numbers. -/
inductive Test
  | natLt (e e' : NatExpr)
  | natEq (e e' : NatExpr)
  | realLt (e e' : RealExpr)

/-- The test succeeds. -/
def Test.Holds (s : Memory) : Test → Prop
  | natLt e e' => e.eval s < e'.eval s
  | natEq e e' => e.eval s = e'.eval s
  | realLt e e' => e.eval s < e'.eval s

/-- The number of comparisons of real numbers that the test makes: `0` or `1`. -/
def Test.comparisons : Test → ℕ
  | realLt _ _ => 1
  | _ => 0

/-- The programs. -/
inductive Program
  | skip
  | setNat (x : String) (e : NatExpr)
  | setNatArray (a : String) (i e : NatExpr)
  | setReal (x : String) (e : RealExpr)
  | setRealArray (a : String) (i : NatExpr) (e : RealExpr)
  | seq (P Q : Program)
  | cond (b : Test) (P Q : Program)
  | loop (b : Test) (P : Program)

/-- The program uses only additions and comparisons of real numbers, besides operations on natural
numbers. -/
def Program.IsAdditive : Program → Prop
  | skip | setNat _ _ | setNatArray _ _ _ => True
  | setReal _ e | setRealArray _ _ e => e.IsAdditive
  | seq P Q => P.IsAdditive ∧ Q.IsAdditive
  | cond b P Q => (∀ e e', b = .realLt e e' → e.IsAdditive ∧ e'.IsAdditive) ∧
      P.IsAdditive ∧ Q.IsAdditive
  | loop b P => (∀ e e', b = .realLt e e' → e.IsAdditive ∧ e'.IsAdditive) ∧ P.IsAdditive

/-- `Runs P s t q s'`: started on the memory `s`, the program `P` halts after `t` steps, of which
`q` are comparisons of real numbers, with the memory `s'`. Each assignment and each test takes one
step. (A program is a fixed finite text, so that counting the operations inside its expressions
would change `t` by a constant factor only.) -/
inductive Runs : Program → Memory → ℕ → ℕ → Memory → Prop
  | skip (s) : Runs .skip s 1 0 s
  | setNat (s x e) : Runs (.setNat x e) s 1 0 { s with nat := Function.update s.nat x (e.eval s) }
  | setNatArray (s a i e) : Runs (.setNatArray a i e) s 1 0
      { s with
        natArray := Function.update s.natArray a
          (Function.update (s.natArray a) (i.eval s) (e.eval s)) }
  | setReal (s x e) : Runs (.setReal x e) s 1 0
      { s with real := Function.update s.real x (e.eval s) }
  | setRealArray (s a i e) : Runs (.setRealArray a i e) s 1 0
      { s with
        realArray := Function.update s.realArray a
          (Function.update (s.realArray a) (i.eval s) (e.eval s)) }
  | seq {P Q s s' s'' t t' q q'} (first : Runs P s t q s') (second : Runs Q s' t' q' s'') :
      Runs (.seq P Q) s (t + t') (q + q') s''
  | condTrue {b P Q s s' t q} (test : b.Holds s) (branch : Runs P s t q s') :
      Runs (.cond b P Q) s (t + 1) (q + b.comparisons) s'
  | condFalse {b P Q s s' t q} (test : ¬ b.Holds s) (branch : Runs Q s t q s') :
      Runs (.cond b P Q) s (t + 1) (q + b.comparisons) s'
  | loopTrue {b P s s' s'' t t' q q'} (test : b.Holds s) (body : Runs P s t q s')
      (rest : Runs (.loop b P) s' t' q' s'') :
      Runs (.loop b P) s (t + t' + 1) (q + q' + b.comparisons) s''
  | loopFalse {b P s} (test : ¬ b.Holds s) : Runs (.loop b P) s 1 b.comparisons s

/-! ### The input and the output of the programs -/

variable {n : ℕ}

/-- The memory holds the graph `G` on the vertices `0, …, n - 1`: the register `n` is the number of
vertices, the register `m` that of edges, and the arrays `u` and `v` give the two ends of the edges,
which are numbered from `0`. -/
structure Memory.HoldsGraph (s : Memory) (G : SimpleGraph (Fin n)) : Prop where
  nodes : s.nat "n" = n
  edges : s.nat "m" = G.edgeSet.ncard
  adj_iff : ∀ i j, G.Adj i j ↔ ∃ e < s.nat "m",
    (s.natArray "u" e = i ∧ s.natArray "v" e = j) ∨ (s.natArray "u" e = j ∧ s.natArray "v" e = i)

/-- The array `x` gives the numbers `f` of the edges of `G`. -/
def Memory.HoldsEdgeArray (s : Memory) (G : SimpleGraph (Fin n)) (x : String)
    (f : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ e < s.nat "m", ∀ i j : Fin n, G.Adj i j → s.natArray "u" e = i → s.natArray "v" e = j →
    s.realArray x e = f s(i, j)

/-- The array `x` gives the numbers `f` of the vertices. -/
def Memory.HoldsNodeArray (s : Memory) (x : String) (f : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, s.realArray x i = f i

/-- The memory holds the network `𝒩` on the nodes `0, …, k - 1`: the registers `n`, `m`, `s` and `t`
are the number of nodes, the number of arcs, the source and the sink, and the arrays `u`, `v` and
`c` give the tails, the heads and the capacities of the arcs, which are numbered from `0`. -/
structure Memory.HoldsNetwork {k : ℕ} (s : Memory) (𝒩 : Network (Fin k)) : Prop where
  nodes : s.nat "n" = k
  arcs : s.nat "m" = 𝒩.arcs.ncard
  source : s.nat "s" = 𝒩.source
  sink : s.nat "t" = 𝒩.sink
  mem_arcs_iff : ∀ i j, (i, j) ∈ 𝒩.arcs ↔
    ∃ e < s.nat "m", s.natArray "u" e = i ∧ s.natArray "v" e = j
  capacity : ∀ e < s.nat "m", ∀ i j : Fin k, s.natArray "u" e = i → s.natArray "v" e = j →
    s.realArray "c" e = 𝒩.capacity i j

/-- The set that a program returns, marked by ones in the array `S`. -/
def Memory.marked (s : Memory) (k : ℕ) : Set (Fin k) := {i | s.natArray "S" i = 1}

/-- `M(v, e)` is a time in which the program `Q` finds a minimum capacity cut in every network with
`v` vertices and `e` edges. -/
def FindsMinimumCut (Q : Program) (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (𝒩 : Network (Fin k)), 𝒩.IsProper → ∀ s : Memory, s.HoldsNetwork 𝒩 →
    ∃ t q s', Runs Q s t q s' ∧ t ≤ M k 𝒩.arcs.ncard ∧ 𝒩.IsMinimumCut (s'.marked k)

/-- The program `Q` finds in every network with `v` vertices and `e` edges a minimum capacity cut
`(S, T)` whose set `S` is maximal, in the time `M(v, e)` and with `p(v, e)` comparisons of real
numbers. -/
def FindsMaximalMinimumCut (Q : Program) (M p : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (𝒩 : Network (Fin k)), 𝒩.IsProper → ∀ s : Memory, s.HoldsNetwork 𝒩 →
    ∃ t q s', Runs Q s t q s' ∧ t ≤ M k 𝒩.arcs.ncard ∧ q ≤ p k 𝒩.arcs.ncard ∧
      Maximal 𝒩.IsMinimumCut (s'.marked k)

end Machine

end Goldberg1984

-- END SHARED DEFINITIONS
