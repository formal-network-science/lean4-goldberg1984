module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Minimal

/-! # Goldberg 1984: the statements of record

A. V. Goldberg, *Finding a Maximum Density Subgraph*, Technical Report UCB/CSD 84/171, University of
California, Berkeley, 1984,
<https://www2.eecs.berkeley.edu/Pubs/TechRpts/1984/Archive/CSD-84-171.pdf>.

The paper finds a subgraph with the largest ratio of edges to vertices by a binary search, where
each guess is compared with the maximum density by one minimum capacity cut. The theorems below are
its main results, with `sorry` proofs.

* `density_eq_half_averageDegree`, `isMinimumCut_iff_flow` and `runs_unique` tie the definitions to
  known facts: the density is half the average degree, a cut is minimum when a flow has its
  capacity as value, and the machine is deterministic.
* `cutCapacity_eq` is the formula of Section 2 for the capacity of a cut, `theorem1` compares the
  guess `g` with the maximum density `D`, and `remark_theorem1` is its sharper form for a cut with
  the largest set `S`, which Section 5 uses.
* `theorem2` is the condition to stop the search. `algorithm_terminates`, `algorithm_isMaximum` and
  `algorithm_iterations` say that the algorithm of Section 3 ends, is correct, and executes its loop
  `O(log n)` times. The algorithm returns the empty graph, which has no density, when `G` has no
  edges.
* `theorem3` is the running time `O(M(n + 2, 2 n + 2 m) log n)`, when a minimum cut takes the time
  `M(v, e)`, and `theorem3_printed` is the bound `O(M(n, n + m) log n)`, for `M` that grows by a
  constant factor at most from `(v, e)` to `(v + 2, 2 e)`. `running_time_karzanov` and
  `running_time_sleatorTarjan` are the bounds with the algorithms of Karzanov and of Sleator and
  Tarjan, which are proved too, so that these theorems have no hypothesis on `M`.
* `rational_weights`, `rational_weights_karzanov`, `real_weights` and `real_weights_karzanov` are
  the results of Section 5 for nonnegative weights on the edges, with a binary search and with
  Megiddo's technique.
* `nodeWeighted_rational`, `nodeWeighted_real`, `ratio_rational` and `ratio_real` are those of
  Section 6, for its two densities of a graph with weights on the edges and the nodes.

A bound `O(f)` means: there are one program and one constant `C` such that, on every input, the
program halts within `C · f` steps with the right output. The programs are those of a random-access
machine with unit costs, defined below, whose memory outside the input is arbitrary. The arrays of
the input are numbered from `0`. -/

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

open Goldberg1984

namespace Goldberg1984Challenge

/-! ### The definitions and known facts -/

/-- "The density of a graph is half the average degree." -/
theorem density_eq_half_averageDegree {V : Type*} [Finite V] {G : SimpleGraph V} (H : G.Subgraph) :
    density H = (∑ᶠ i ∈ H.verts, ((H.neighborSet i).ncard : ℝ)) / H.verts.ncard / 2 := by
  sorry

/-- The max-flow min-cut theorem: a cut is a minimum cut if and only if there is a flow `f` whose
value, the net flow out of the source, is the capacity of the cut. -/
theorem isMinimumCut_iff_flow {N : Type*} [Finite N] {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S : Set N}
    (hS : 𝒩.IsCut S) : 𝒩.IsMinimumCut S ↔ ∃ f : N → N → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 𝒩.capacity i j) ∧
        (∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → ∑ᶠ j, f j i = ∑ᶠ j, f i j) ∧
          ∑ᶠ j, f 𝒩.source j - ∑ᶠ j, f j 𝒩.source = 𝒩.cutCapacity S := by
  sorry

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ q₁ q₂ : ℕ} (h₁ : Runs P s t₁ q₁ s₁)
    (h₂ : Runs P s t₂ q₂ s₂) : t₁ = t₂ ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  sorry

/-! ### Section 2 -/

/-- `c(S, T) = m |V| + 2 |V₁| (g - D₁)`, where `D₁` is the density of the subgraph of `G` induced by
`V₁`. -/
theorem cutCapacity_eq {V : Type*} [Finite V] {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}
    (hS : (network G g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V +
      2 * (innerNodes S).ncard * (g - density (induced G (innerNodes S))) := by
  sorry

/-- **Theorem 1**. Assume that `S` and `T` give a minimum capacity cut. If `|V₁| ≠ 0`, then `g ≤ D`;
if `|V₁| = 0` (that is, `S = {s}`), then `g ≥ D`. -/
theorem theorem1 {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}
    (hS : (network G g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (density (G := G))) ∧
      (innerNodes S = ∅ → maximum (density (G := G)) ≤ g) := by
  sorry

/-- The remark to Theorem 1 that Section 5 uses: for a maximal set `S`, `V₁` is nonempty if and only
if `g ≤ D`. -/
theorem remark_theorem1 {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {g : ℝ}
    {S : Set (Node V)} (hS : Maximal (network G g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (density (G := G)) := by
  sorry

/-! ### Section 3 -/

/-- **Theorem 2**. If `G'` is a subgraph of `G` with density `D'`, and no subgraph of `G` has a
density greater than or equal to `D' + 1 / (n (n - 1))`, then `G'` is a maximum density subgraph. -/
theorem theorem2 {V : Type*} [Finite V] {G : SimpleGraph V} {G' : G.Subgraph}
    (h : G'.verts.Nonempty) (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      density G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ density H) :
    IsMaximum density G' := by
  sorry

/-- The algorithm terminates, whatever minimum cuts it finds. -/
theorem algorithm_terminates {V : Type*} [Finite V] (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ∃ i V₁, Algorithm G i V₁ := by
  sorry

/-- "The subgraph returned is a maximum density subgraph", for a graph with an edge. -/
theorem algorithm_isMaximum {V : Type*} [Finite V] {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}
    (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) : IsMaximum density (induced G V₁) := by
  sorry

/-- The number of executions of the loop is `⌊log₂ (m n (n - 1))⌋ + 1`, which is at most the printed
`⌈log₂ ((m + 1) n (n - 1))⌉`, and `O(log n)`. -/
theorem algorithm_iterations {V : Type*} [Finite V] {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}
    (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i = Nat.log 2 (G.edgeSet.ncard * (Nat.card V * (Nat.card V - 1))) + 1 ∧
      i ≤ Nat.clog 2 ((G.edgeSet.ncard + 1) * (Nat.card V * (Nat.card V - 1))) ∧
        i ≤ 8 * Nat.log 2 (Nat.card V) := by
  sorry

/-! ### Section 4 -/

/-- By Karzanov 1974, a minimum capacity cut in a network with `v` vertices in `O(v³)` steps. The
article has the maximum flow, and the cut is supplied here. -/
theorem karzanov_minimumCut : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v _ => C * v ^ 3) (fun v _ => C * v ^ 3) := by
  sorry

/-- Sleator and Tarjan 1983: a minimum capacity cut in a network with `v` vertices and `e` arcs in
`O(v (v + e) log v)` steps, which is `O(v e log v)` when `v = O(e)`. -/
theorem sleatorTarjan_minimumCut : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v e => C * (v * (v + e) * Nat.log 2 v))
      (fun v e => C * (v * (v + e) * Nat.log 2 v)) := by
  sorry

/-- **Theorem 3**. Let `M(v, e)` be the time required to find a minimum capacity cut in a network
with `v` vertices and `e` edges. Then the algorithm runs in time `O(M(n + 2, 2 n + 2 m) log n)`,
which is the bound of its proof. The program returns the result of a run of the algorithm, and also
a maximum density subgraph when `G` has no edges, where the algorithm returns the empty graph. The
graph has at least two vertices, because the precision `1 / (n (n - 1))` has no meaning for one
vertex. -/
theorem theorem3 {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M (n + 2) (2 * (n + G.edgeSet.ncard)) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  sorry

/-- **Theorem 3**. As printed: the time is `O(M(n, n + m) log n)`, when `M` grows by a constant
factor at most from `(v, e)` to `(v + 2, 2 e)`. The paper uses this condition without stating it. -/
theorem theorem3_printed {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) {c : ℕ}
    (hM : ∀ v e, 2 ≤ v → v ≤ e → M (v + 2) (2 * e) ≤ c * M v e) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M n (n + G.edgeSet.ncard) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) := by
  sorry

/-- With Karzanov's algorithm, "we can find a maximum density subgraph in time `O(n³ log n)`". -/
theorem running_time_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n ^ 3 * Nat.log 2 n) ∧ IsMaximum density (induced G (s'.marked n)) := by
  sorry

/-- With the algorithm of Sleator and Tarjan, the time is `O(n (n + m) log n log (n + m))`. -/
theorem running_time_sleatorTarjan :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n * (n + G.edgeSet.ncard) * Nat.log 2 n * Nat.log 2 (n + G.edgeSet.ncard)) ∧
          IsMaximum density (induced G (s'.marked n)) := by
  sorry

/-! ### Section 5 -/

/-- The algorithm for rational weights `p / q`, with a program for the minimum cut. The input has
the numerators and the denominators in the arrays `p` and `q`. The length `l` of the input is any
number that is at least `n` and at least the total length of the numerators and the denominators in
base `2`. -/
theorem rational_weights {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- "If we use Karzanov min-cut algorithm, the running time is `O(l n³) ≤ O(l⁴)`." The length `l` is
as in `rational_weights`. -/
theorem rational_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- The algorithm for real weights, with Megiddo's technique. The program for the minimum cut uses
only additions and comparisons, and finds a maximal `S`. When it takes `M` steps, of which `p` are
comparisons, the algorithm takes `O(p M)` steps. The paper has `O(p (p + q))` for `p` comparisons
and `q` additions, and supposes that the program runs in time `O(p + q)`. Here `M` counts every
step, also those that are neither. -/
theorem real_weights {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧
          t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
            M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
              IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  sorry

/-- "If Karzanov min-cut algorithm is used, the running time is `O(n⁶)`." -/
theorem real_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧ t ≤ C * n ^ 6 ∧
          IsMaximum (weightedDensity w) (induced G (s'.marked n)) := by
  sorry

/-! ### Section 6 -/

/-- The first density with rational weights: `p / q` for the edges and `p' / q'` for the nodes. The
length `l` of the input is any number that is at least `n` and at least the total length of the
numerators and the denominators in base `2`. -/
theorem nodeWeighted_rational {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' : Fin n → ℤ) (q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i).natAbs + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                  IsMaximum (nodeWeightedDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- The first density with rational weights, with Karzanov's algorithm: the time is
`O(l n³) ≤ O(l⁴)`, as in Section 5. -/
theorem nodeWeighted_rational_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' : Fin n → ℤ) (q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i).natAbs + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                  IsMaximum (nodeWeightedDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- The first density with real weights, with a program for the minimum cut as in `real_weights`, in
`O(p M)` steps. -/
theorem nodeWeighted_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) := by
  sorry

/-- The first density with real weights, with Karzanov's algorithm: the time is `O(n⁶)`, as in
Section 5. -/
theorem nodeWeighted_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) := by
  sorry

/-- The second density with rational weights: `p / q` for the edges and `p' / q'` for the nodes,
with the length `l` as in `nodeWeighted_rational`. The weights of the nodes are positive, a
condition that the paper leaves out. -/
theorem ratio_rational {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < p' i ∧ 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i) + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                  IsMaximum (ratioDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- The second density with rational weights, with Karzanov's algorithm: the time is
`O(l n³) ≤ O(l⁴)`, as in Section 5. The weights of the nodes are positive, a condition that the
paper leaves out. -/
theorem ratio_rational_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ)
      (p' q' : Fin n → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → (∀ i, 0 < p' i ∧ 0 < q' i) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) +
          ∑ i, (Nat.size (p' i) + Nat.size (q' i)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → s.HoldsNodeArray "p'" (fun i => p' i) →
              s.HoldsNodeArray "q'" (fun i => q' i) → ∃ t c s', Runs P s t c s' ∧
                t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                  IsMaximum (ratioDensity (fun e => (p e / q e : ℝ))
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) := by
  sorry

/-- The second density with real weights, with a program for the minimum cut as in `real_weights`,
in `O(p M)` steps. The weights of the nodes are positive, a condition that the paper leaves out. -/
theorem ratio_real {Q : Program} {M p : ℕ → ℕ → ℕ} (hQ : FindsMaximalMinimumCut Q M p)
    (hA : Q.IsAdditive) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * (p (n + 2) (2 * (n + G.edgeSet.ncard)) *
              M (n + 2) (2 * (n + G.edgeSet.ncard))) ∧
                IsMaximum (ratioDensity w v) (induced G (s'.marked n)) := by
  sorry

/-- The second density with real weights, with Karzanov's algorithm: the time is `O(n⁶)`, as in
Section 5. The weights of the nodes are positive, a condition that the paper leaves out. -/
theorem ratio_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (ratioDensity w v) (induced G (s'.marked n)) := by
  sorry

end Goldberg1984Challenge
