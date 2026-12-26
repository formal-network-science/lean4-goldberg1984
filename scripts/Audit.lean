module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Goldberg1984/`
-- (`External/` and the paper's library), the paper's Solution in `palomar/`, and the modules of the
-- libraries this repository requires (of CSLib Frontier, those that the max-flow min-cut theorem
-- needs), but no Challenge, which holds a copy of the paper's definitions under the library's names.
-- Generate the lines of this repository with
--   { find Goldberg1984 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import all CslibFrontier.Foundations.Combinatorics.WeightedCut
import all CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import all CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import all CslibFrontier.Init
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciDenseSubgraphs
import all Goldberg1984.Basic.Arithmetic
import all Goldberg1984.Basic.EdgeSum
import all Goldberg1984.Basic.Finsum
import all Goldberg1984.Defs
import all Goldberg1984.Densities
import all Goldberg1984.External.Dinitz1970.BlockingFlow
import all Goldberg1984.External.Dinitz1970.Build
import all Goldberg1984.External.Dinitz1970.MinimumCut
import all Goldberg1984.External.Dinitz1970.Phases
import all Goldberg1984.External.Dinitz1970.Search
import all Goldberg1984.External.Karzanov1974.BlockingFlow
import all Goldberg1984.External.Karzanov1974.Code
import all Goldberg1984.External.Karzanov1974.Iteration
import all Goldberg1984.External.Karzanov1974.MinimumCut
import all Goldberg1984.External.Karzanov1974.Preflow
import all Goldberg1984.External.Karzanov1974.Representation
import all Goldberg1984.External.Karzanov1974.Start
import all Goldberg1984.External.Karzanov1974.Steps
import all Goldberg1984.External.MaxFlowMinCut
import all Goldberg1984.External.Megiddo1979.Comparison
import all Goldberg1984.External.Megiddo1979.Lines
import all Goldberg1984.External.Megiddo1979.Parametric
import all Goldberg1984.External.Megiddo1979.Simulation
import all Goldberg1984.External.SleatorTarjan1983.BlockingFlow
import all Goldberg1984.External.SleatorTarjan1983.Construction
import all Goldberg1984.External.SleatorTarjan1983.DynamicTrees
import all Goldberg1984.External.SleatorTarjan1983.Flow.Augment
import all Goldberg1984.External.SleatorTarjan1983.Flow.Code
import all Goldberg1984.External.SleatorTarjan1983.Flow.Extend
import all Goldberg1984.External.SleatorTarjan1983.Flow.Invariant
import all Goldberg1984.External.SleatorTarjan1983.Flow.Paths
import all Goldberg1984.External.SleatorTarjan1983.Flow.Potential
import all Goldberg1984.External.SleatorTarjan1983.Flow.Retreat
import all Goldberg1984.External.SleatorTarjan1983.Flow.Search
import all Goldberg1984.External.SleatorTarjan1983.Flow.State
import all Goldberg1984.External.SleatorTarjan1983.LinkCut.Changes
import all Goldberg1984.External.SleatorTarjan1983.LinkCut.Expose
import all Goldberg1984.External.SleatorTarjan1983.LinkCut.Forest
import all Goldberg1984.External.SleatorTarjan1983.LinkCut.Operations
import all Goldberg1984.External.SleatorTarjan1983.LinkCut.Paths
import all Goldberg1984.External.SleatorTarjan1983.MinimumCut
import all Goldberg1984.External.SleatorTarjan1983.Splay.Access
import all Goldberg1984.External.SleatorTarjan1983.Splay.Memory
import all Goldberg1984.External.SleatorTarjan1983.Splay.Programs
import all Goldberg1984.External.SleatorTarjan1983.Splay.Rotate
import all Goldberg1984.External.SleatorTarjan1983.Splay.Tree
import all Goldberg1984.General
import all Goldberg1984.Machine.Basic
import all Goldberg1984.Machine.Compose
import all Goldberg1984.Machine.Loops
import all Goldberg1984.Machine.Notation
import all Goldberg1984.Machine.Reads
import all Goldberg1984.Machine.Rename
import all Goldberg1984.Networks
import all Goldberg1984.Programs.BinarySearch
import all Goldberg1984.Programs.BinarySearch.Code
import all Goldberg1984.Programs.Load
import all Goldberg1984.Programs.Load.Code
import all Goldberg1984.Programs.Load.Degree
import all Goldberg1984.Programs.Load.Loops
import all Goldberg1984.Programs.LowerBound
import all Goldberg1984.Programs.LowerBound.Adversary
import all Goldberg1984.Programs.LowerBound.Bipartition
import all Goldberg1984.Programs.LowerBound.Comparisons
import all Goldberg1984.Programs.LowerBound.Network
import all Goldberg1984.Programs.Marks
import all Goldberg1984.Programs.Parametric
import all Goldberg1984.Programs.Parametric.Guess
import all Goldberg1984.Programs.Parametric.Oracle
import all Goldberg1984.Programs.Parametric.Stages
import all Goldberg1984.Programs.Parametric.Symbolic
import all Goldberg1984.RunningTimes.Section4
import all Goldberg1984.RunningTimes.Section5
import all Goldberg1984.RunningTimes.Section6
import all Goldberg1984.RunningTimes.Setup.Bounds
import all Goldberg1984.RunningTimes.Setup.Edges
import all Goldberg1984.RunningTimes.Setup.Inputs
import all Goldberg1984.RunningTimes.Setup.Loops
import all Goldberg1984.RunningTimes.Setup.Products
import all Goldberg1984.RunningTimes.Setup.Scaling
import all Goldberg1984.RunningTimes.Setup.Search
import all Goldberg1984.RunningTimes.Setup.Totals
import all Goldberg1984.Section1
import all Goldberg1984.Section2
import all Goldberg1984.Section3
import all Goldberg1984.Section5
import all Goldberg1984.Section6
import all Goldberg1984.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the results that
the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/`.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("max flow min cut", ``External.MaxFlowMinCut.isMinimumCut_iff_flow),
   ("karzanov", ``External.Karzanov1974.exists_minimumCut_program),
   ("sleator tarjan", ``External.SleatorTarjan1983.exists_minimumCut_program),
   ("megiddo", ``External.Megiddo1979.exists_simulation)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("sec1:average-degree", ``Goldberg1984.density_eq_half_averageDegree),
   ("sec1:equivalent", ``Goldberg1984.isMaximum_density_iff_averageDegree),
   ("sec1:directed.density", ``Goldberg1984.directed_density),
   ("sec1:directed", ``Goldberg1984.directed_isMaximum),
   ("sec1:directed.simple", ``Goldberg1984.undirected_simple_fails),
   ("cited:max-flow-min-cut", ``External.MaxFlowMinCut.isMinimumCut_iff_flow),
   ("sec2:degree", ``Goldberg1984.weightedDegree_one_le),
   ("sec2:nonnegative", ``Goldberg1984.network_isProper),
   ("sec2:guess", ``Goldberg1984.algorithm_guess_nonneg),
   ("sec2:empty", ``Goldberg1984.cutCapacity_of_innerNodes_eq_empty),
   ("sec2:capacity.sum", ``Goldberg1984.cutCapacity_eq_sum),
   ("sec2:capacity", ``Goldberg1984.cutCapacity_eq_degrees),
   ("sec2:twice", ``Goldberg1984.sum_degrees_sub),
   ("sec2:density.induced", ``Goldberg1984.density_induced_eq),
   ("sec2:density", ``Goldberg1984.cutCapacity_eq),
   ("thm:1.cut", ``Goldberg1984.cutCapacity_le_of_subgraph),
   ("thm:1.first", ``Goldberg1984.le_density_of_isMinimumCut),
   ("thm:1", ``Goldberg1984.theorem1),
   ("sec3:values.density", ``Goldberg1984.density_mem),
   ("sec3:values", ``Goldberg1984.maximum_density_mem),
   ("sec3:interval", ``Goldberg1984.maximum_density_mem_Icc),
   ("sec3:difference.eq", ``Goldberg1984.difference_of_eq),
   ("sec3:difference.ne", ``Goldberg1984.difference_of_ne),
   ("sec3:difference", ``Goldberg1984.smallest_difference),
   ("thm:2", ``Goldberg1984.theorem2),
   ("sec3:invariant", ``Goldberg1984.algorithm_invariant),
   ("sec3:end", ``Goldberg1984.algorithm_end),
   ("sec3:terminates", ``Goldberg1984.algorithm_terminates),
   ("sec3:algorithm", ``Goldberg1984.algorithm_isMaximum),
   ("sec3:no-edges", ``Goldberg1984.algorithm_eq_empty),
   ("thm:3.iterations.exact", ``Goldberg1984.algorithm_iterations),
   ("thm:3.iterations", ``Goldberg1984.algorithm_iterations_le),
   ("thm:3.log", ``Goldberg1984.algorithm_iterations_le_log),
   ("thm:3.vertices", ``Goldberg1984.card_node),
   ("thm:3.edges", ``Goldberg1984.ncard_arcs_network),
   ("thm:3.dominating", ``Goldberg1984.exists_le_time),
   ("thm:3", ``Goldberg1984.theorem3),
   ("thm:3.printed", ``Goldberg1984.theorem3_printed),
   ("cited:karzanov", ``External.Karzanov1974.exists_minimumCut_program),
   ("sec4:karzanov", ``Goldberg1984.running_time_karzanov),
   ("cited:sleator-tarjan", ``External.SleatorTarjan1983.exists_minimumCut_program),
   ("sec4:sleator-tarjan", ``Goldberg1984.running_time_sleatorTarjan),
   ("sec4:sparse", ``Goldberg1984.sleatorTarjan_isLittleO),
   ("sec4:sparse.linear", ``Goldberg1984.sleatorTarjan_isLittleO_of_linear),
   ("sec5:multigraph", ``Goldberg1984.multigraph_density),
   ("sec5:multigraph.maximum", ``Goldberg1984.multigraph_isMaximum),
   ("sec5:multigraph.converse", ``Goldberg1984.exists_multigraph),
   ("sec5:scaling", ``Goldberg1984.isMaximum_weightedDensity_mul),
   ("sec5:integer", ``Goldberg1984.scaled_weight_integer),
   ("sec5:nonnegative", ``Goldberg1984.weighted_isProper),
   ("sec5:negative", ``Goldberg1984.weighted_not_isProper),
   ("sec5:capacity-m", ``Goldberg1984.weighted_not_isProper_of_edges),
   ("sec5:capacity", ``Goldberg1984.weighted_cutCapacity),
   ("sec5:theorem1", ``Goldberg1984.weighted_theorem1),
   ("sec5:stop", ``Goldberg1984.weighted_theorem2),
   ("sec5:sum", ``Goldberg1984.weightedDensity_le),
   ("sec5:algorithm", ``Goldberg1984.weighted_algorithm_isMaximum),
   ("sec5:product", ``Goldberg1984.scaled_sum_le),
   ("sec5:product.printed", ``Goldberg1984.printed_bound_false),
   ("sec5:length.product", ``Goldberg1984.scaled_product_le_two_pow),
   ("sec5:length", ``Goldberg1984.scaled_sum_le_two_pow),
   ("sec5:iterations", ``Goldberg1984.weighted_iterations),
   ("sec5:rational", ``Goldberg1984.rational_weights),
   ("sec5:rational.karzanov", ``Goldberg1984.rational_weights_karzanov),
   ("sec5:remark", ``Goldberg1984.remark_theorem1),
   ("sec5:remark.weighted", ``Goldberg1984.weighted_remark_theorem1),
   ("sec5:remark.weighted, other form", ``Goldberg1984.innerNodes_nonempty_iff_of_maximal),
   ("sec5:linear", ``External.Megiddo1979.eval_realExpr),
   ("sec5:critical", ``External.Megiddo1979.isCritical_subsingleton),
   ("sec5:branch", ``External.Megiddo1979.holds_iff_of_not_isCritical),
   ("sec5:plausible", ``Goldberg1984.maximum_eq_of_interval),
   ("sec5:final", ``Goldberg1984.isMaximum_of_maximal),
   ("cited:megiddo", ``External.Megiddo1979.exists_simulation),
   ("sec5:real", ``Goldberg1984.real_weights),
   ("sec5:real.karzanov", ``Goldberg1984.real_weights_karzanov),
   ("sec6:nonnegative", ``Goldberg1984.exists_isProper),
   ("sec6:capacity.sum", ``Goldberg1984.nodeWeighted_cutCapacity_sum),
   ("sec6:twice", ``Goldberg1984.nodeWeighted_twice),
   ("sec6:density", ``Goldberg1984.nodeWeighted_density),
   ("sec6:capacity", ``Goldberg1984.nodeWeighted_cutCapacity),
   ("sec6:theorem1", ``Goldberg1984.nodeWeighted_theorem1),
   ("sec6:theorem2", ``Goldberg1984.nodeWeighted_theorem2),
   ("sec6:start", ``Goldberg1984.nodeWeighted_start),
   ("sec6:algorithm", ``Goldberg1984.nodeWeighted_algorithm_isMaximum),
   ("sec6:rational", ``Goldberg1984.nodeWeighted_rational),
   ("sec6:rational.karzanov", ``Goldberg1984.nodeWeighted_rational_karzanov),
   ("sec6:real", ``Goldberg1984.nodeWeighted_real),
   ("sec6:real.karzanov", ``Goldberg1984.nodeWeighted_real_karzanov),
   ("sec6:ratio.capacity", ``Goldberg1984.ratio_cutCapacity),
   ("sec6:ratio.theorem1", ``Goldberg1984.ratio_theorem1),
   ("sec6:ratio.theorem2", ``Goldberg1984.ratio_theorem2),
   ("sec6:ratio.precision", ``Goldberg1984.ratio_precision),
   ("sec6:ratio.algorithm", ``Goldberg1984.ratio_algorithm_isMaximum),
   ("sec6:ratio.rational", ``Goldberg1984.ratio_rational),
   ("sec6:ratio.rational.karzanov", ``Goldberg1984.ratio_rational_karzanov),
   ("sec6:ratio.real", ``Goldberg1984.ratio_real),
   ("sec6:ratio.real.karzanov", ``Goldberg1984.ratio_real_karzanov)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Goldberg1984/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Goldberg1984Challenge.density_eq_half_averageDegree,
   ``Goldberg1984Challenge.isMinimumCut_iff_flow,
   ``Goldberg1984Challenge.runs_unique,
   ``Goldberg1984Challenge.cutCapacity_eq,
   ``Goldberg1984Challenge.theorem1,
   ``Goldberg1984Challenge.remark_theorem1,
   ``Goldberg1984Challenge.theorem2,
   ``Goldberg1984Challenge.algorithm_terminates,
   ``Goldberg1984Challenge.algorithm_isMaximum,
   ``Goldberg1984Challenge.algorithm_iterations,
   ``Goldberg1984Challenge.karzanov_minimumCut,
   ``Goldberg1984Challenge.sleatorTarjan_minimumCut,
   ``Goldberg1984Challenge.theorem3,
   ``Goldberg1984Challenge.theorem3_printed,
   ``Goldberg1984Challenge.running_time_karzanov,
   ``Goldberg1984Challenge.running_time_sleatorTarjan,
   ``Goldberg1984Challenge.rational_weights,
   ``Goldberg1984Challenge.rational_weights_karzanov,
   ``Goldberg1984Challenge.real_weights,
   ``Goldberg1984Challenge.real_weights_karzanov,
   ``Goldberg1984Challenge.nodeWeighted_rational,
   ``Goldberg1984Challenge.nodeWeighted_rational_karzanov,
   ``Goldberg1984Challenge.nodeWeighted_real,
   ``Goldberg1984Challenge.nodeWeighted_real_karzanov,
   ``Goldberg1984Challenge.ratio_rational,
   ``Goldberg1984Challenge.ratio_rational_karzanov,
   ``Goldberg1984Challenge.ratio_real,
   ``Goldberg1984Challenge.ratio_real_karzanov]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Goldberg1984` (`External/`, the
paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib and CSLib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Goldberg1984.Challenge &&
    [`Goldberg1984, `NetworkScience, `NetSciDenseSubgraphs, `CslibFrontier].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
