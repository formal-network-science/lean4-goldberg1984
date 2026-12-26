module

public import Goldberg1984.External.MaxFlowMinCut
public import Goldberg1984.Machine.Basic
public import Goldberg1984.RunningTimes.Section4
public import Goldberg1984.RunningTimes.Section6
public import Goldberg1984.Section1

/-! # Goldberg 1984: the proofs of the statements of record

Each theorem of `Goldberg1984.Challenge`, restated word for word in the namespace
`Goldberg1984Challenge` and proved from the library, of which this module is the entry point. -/

@[expose] public section

open Goldberg1984

namespace Goldberg1984Challenge

/-! ### The definitions and known facts -/

/-- "The density of a graph is half the average degree." -/
theorem density_eq_half_averageDegree {V : Type*} [Finite V] {G : SimpleGraph V} (H : G.Subgraph) :
    density H = (∑ᶠ i ∈ H.verts, ((H.neighborSet i).ncard : ℝ)) / H.verts.ncard / 2 :=
  Goldberg1984.density_eq_half_averageDegree H

/-- The max-flow min-cut theorem: a cut is a minimum cut if and only if there is a flow `f` whose
value, the net flow out of the source, is the capacity of the cut. -/
theorem isMinimumCut_iff_flow {N : Type*} [Finite N] {𝒩 : Network N} (h𝒩 : 𝒩.IsProper) {S : Set N}
    (hS : 𝒩.IsCut S) : 𝒩.IsMinimumCut S ↔ ∃ f : N → N → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 𝒩.capacity i j) ∧
        (∀ i, i ≠ 𝒩.source → i ≠ 𝒩.sink → ∑ᶠ j, f j i = ∑ᶠ j, f i j) ∧
          ∑ᶠ j, f 𝒩.source j - ∑ᶠ j, f j 𝒩.source = 𝒩.cutCapacity S :=
  External.MaxFlowMinCut.isMinimumCut_iff_flow h𝒩 hS

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ q₁ q₂ : ℕ} (h₁ : Runs P s t₁ q₁ s₁)
    (h₂ : Runs P s t₂ q₂ s₂) : t₁ = t₂ ∧ q₁ = q₂ ∧ s₁ = s₂ :=
  Goldberg1984.runs_unique h₁ h₂

/-! ### Section 2 -/

/-- `c(S, T) = m |V| + 2 |V₁| (g - D₁)`, where `D₁` is the density of the subgraph of `G` induced by
`V₁`. -/
theorem cutCapacity_eq {V : Type*} [Finite V] {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}
    (hS : (network G g).IsCut S) (hV : (innerNodes S).Nonempty) :
    (network G g).cutCapacity S = G.edgeSet.ncard * Nat.card V +
      2 * (innerNodes S).ncard * (g - density (induced G (innerNodes S))) :=
  Goldberg1984.cutCapacity_eq hS hV

/-- **Theorem 1**. Assume that `S` and `T` give a minimum capacity cut. If `|V₁| ≠ 0`, then `g ≤ D`;
if `|V₁| = 0` (that is, `S = {s}`), then `g ≥ D`. -/
theorem theorem1 {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {g : ℝ} {S : Set (Node V)}
    (hS : (network G g).IsMinimumCut S) :
    ((innerNodes S).Nonempty → g ≤ maximum (density (G := G))) ∧
      (innerNodes S = ∅ → maximum (density (G := G)) ≤ g) :=
  Goldberg1984.theorem1 hS

/-- The remark to Theorem 1 that Section 5 uses: for a maximal set `S`, `V₁` is nonempty if and only
if `g ≤ D`. -/
theorem remark_theorem1 {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {g : ℝ}
    {S : Set (Node V)} (hS : Maximal (network G g).IsMinimumCut S) :
    (innerNodes S).Nonempty ↔ g ≤ maximum (density (G := G)) :=
  Goldberg1984.remark_theorem1 hS

/-! ### Section 3 -/

/-- **Theorem 2**. If `G'` is a subgraph of `G` with density `D'`, and no subgraph of `G` has a
density greater than or equal to `D' + 1 / (n (n - 1))`, then `G'` is a maximum density subgraph. -/
theorem theorem2 {V : Type*} [Finite V] {G : SimpleGraph V} {G' : G.Subgraph}
    (h : G'.verts.Nonempty) (h' : ¬ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      density G' + 1 / (Nat.card V * (Nat.card V - 1)) ≤ density H) :
    IsMaximum density G' :=
  Goldberg1984.theorem2 h h'

/-- The algorithm terminates, whatever minimum cuts it finds. -/
theorem algorithm_terminates {V : Type*} [Finite V] (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) :
    ∃ i V₁, Algorithm G i V₁ :=
  Goldberg1984.algorithm_terminates G hn

/-- "The subgraph returned is a maximum density subgraph", for a graph with an edge. -/
theorem algorithm_isMaximum {V : Type*} [Finite V] {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}
    (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) : IsMaximum density (induced G V₁) :=
  Goldberg1984.algorithm_isMaximum hG h

/-- The number of executions of the loop is `⌊log₂ (m n (n - 1))⌋ + 1`, which is at most the printed
`⌈log₂ ((m + 1) n (n - 1))⌉`, and `O(log n)`. -/
theorem algorithm_iterations {V : Type*} [Finite V] {G : SimpleGraph V} {i : ℕ} {V₁ : Set V}
    (hG : G.edgeSet.Nonempty) (h : Algorithm G i V₁) :
    i = Nat.log 2 (G.edgeSet.ncard * (Nat.card V * (Nat.card V - 1))) + 1 ∧
      i ≤ Nat.clog 2 ((G.edgeSet.ncard + 1) * (Nat.card V * (Nat.card V - 1))) ∧
        i ≤ 8 * Nat.log 2 (Nat.card V) := by
  have hn : 2 ≤ Nat.card V := by
    obtain ⟨e, he⟩ := hG
    induction e with
    | h a b =>
      have : Nontrivial V := ⟨a, b, G.ne_of_adj he⟩
      exact Finite.one_lt_card
  exact ⟨Goldberg1984.algorithm_iterations hG h, algorithm_iterations_le hG h,
    algorithm_iterations_le_log hn h⟩

/-! ### Section 4 -/

/-- By Karzanov 1974, a minimum capacity cut in a network with `v` vertices in `O(v³)` steps. The
article has the maximum flow, and the cut is supplied here. -/
theorem karzanov_minimumCut : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v _ => C * v ^ 3) (fun v _ => C * v ^ 3) :=
  External.Karzanov1974.exists_minimumCut_program

/-- Sleator and Tarjan 1983: a minimum capacity cut in a network with `v` vertices and `e` arcs in
`O(v (v + e) log v)` steps, which is `O(v e log v)` when `v = O(e)`. -/
theorem sleatorTarjan_minimumCut : ∃ (Q : Program) (C : ℕ), Q.IsAdditive ∧
    FindsMaximalMinimumCut Q (fun v e => C * (v * (v + e) * Nat.log 2 v))
      (fun v e => C * (v * (v + e) * Nat.log 2 v)) :=
  External.SleatorTarjan1983.exists_minimumCut_program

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
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) :=
  Goldberg1984.theorem3 hQ

/-- **Theorem 3**. As printed: the time is `O(M(n, n + m) log n)`, when `M` grows by a constant
factor at most from `(v, e)` to `(v + 2, 2 e)`. The paper uses this condition without stating it. -/
theorem theorem3_printed {Q : Program} {M : ℕ → ℕ → ℕ} (hQ : FindsMinimumCut Q M) {c : ℕ}
    (hM : ∀ v e, 2 ≤ v → v ≤ e → M (v + 2) (2 * e) ≤ c * M v e) :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (M n (n + G.edgeSet.ncard) * Nat.log 2 n) ∧
          IsMaximum density (induced G (s'.marked n)) ∧
            (G.edgeSet.Nonempty → ∃ i, Algorithm G i (s'.marked n)) :=
  Goldberg1984.theorem3_printed hQ hM

/-- With Karzanov's algorithm, "we can find a maximum density subgraph in time `O(n³ log n)`". -/
theorem running_time_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n ^ 3 * Nat.log 2 n) ∧ IsMaximum density (induced G (s'.marked n)) :=
  Goldberg1984.running_time_karzanov

/-- With the algorithm of Sleator and Tarjan, the time is `O(n (n + m) log n log (n + m))`. -/
theorem running_time_sleatorTarjan :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
      ∀ s : Memory, s.HoldsGraph G → ∃ t q s', Runs P s t q s' ∧
        t ≤ C * (n * (n + G.edgeSet.ncard) * Nat.log 2 n * Nat.log 2 (n + G.edgeSet.ncard)) ∧
          IsMaximum density (induced G (s'.marked n)) :=
  Goldberg1984.running_time_sleatorTarjan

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
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.rational_weights hQ

/-- "If we use Karzanov min-cut algorithm, the running time is `O(l n³) ≤ O(l⁴)`." The length `l` is
as in `rational_weights`. -/
theorem rational_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p q : Sym2 (Fin n) → ℕ) (l : ℕ),
      2 ≤ n → (∀ e ∈ G.edgeSet, 0 < q e) → n ≤ l →
        ∑ᶠ e ∈ G.edgeSet, (Nat.size (p e) + Nat.size (q e)) ≤ l →
          ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "p" (fun e => p e) →
            s.HoldsEdgeArray G "q" (fun e => q e) → ∃ t c s', Runs P s t c s' ∧
              t ≤ C * (l * n ^ 3) ∧ t ≤ C * l ^ 4 ∧
                IsMaximum (weightedDensity fun e => (p e / q e : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.rational_weights_karzanov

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
              IsMaximum (weightedDensity w) (induced G (s'.marked n)) :=
  Goldberg1984.real_weights hQ hA

/-- "If Karzanov min-cut algorithm is used, the running time is `O(n⁶)`." -/
theorem real_weights_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), 1 ≤ n →
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w →
        ∃ t c s', Runs P s t c s' ∧ t ≤ C * n ^ 6 ∧
          IsMaximum (weightedDensity w) (induced G (s'.marked n)) :=
  Goldberg1984.real_weights_karzanov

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
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.nodeWeighted_rational hQ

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
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.nodeWeighted_rational_karzanov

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
                IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) :=
  Goldberg1984.nodeWeighted_real hQ hA

/-- The first density with real weights, with Karzanov's algorithm: the time is `O(n⁶)`, as in
Section 5. -/
theorem nodeWeighted_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (nodeWeightedDensity w v) (induced G (s'.marked n)) :=
  Goldberg1984.nodeWeighted_real_karzanov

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
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.ratio_rational hQ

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
                    fun i => (p' i / q' i : ℝ)) (induced G (s'.marked n)) :=
  Goldberg1984.ratio_rational_karzanov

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
                IsMaximum (ratioDensity w v) (induced G (s'.marked n)) :=
  Goldberg1984.ratio_real hQ hA

/-- The second density with real weights, with Karzanov's algorithm: the time is `O(n⁶)`, as in
Section 5. The weights of the nodes are positive, a condition that the paper leaves out. -/
theorem ratio_real_karzanov :
    ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
      (v : Fin n → ℝ), 1 ≤ n → (∀ e ∈ G.edgeSet, 0 ≤ w e) → (∀ i, 0 < v i) →
        ∀ s : Memory, s.HoldsGraph G → s.HoldsEdgeArray G "w" w → s.HoldsNodeArray "v'" v →
          ∃ t c s', Runs P s t c s' ∧
            t ≤ C * n ^ 6 ∧ IsMaximum (ratioDensity w v) (induced G (s'.marked n)) :=
  Goldberg1984.ratio_real_karzanov

end Goldberg1984Challenge
