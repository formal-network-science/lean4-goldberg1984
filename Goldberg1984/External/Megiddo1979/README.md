# Search with a parameter: Megiddo 1979

Nimrod Megiddo, "Combinatorial optimization with rational objective functions", Mathematics of
Operations Research 4 (1979) 414-424, <https://doi.org/10.1287/moor.4.4.414>. It is reference [3] of the
paper. The main result is the theorem of its Section 2: if the minimization of a linear function is solvable
within `O(p(n))` comparisons and `O(q(n))` additions, then the minimization of a ratio of two linear functions
under the same constraints is solvable in time `O(p(n) (q(n) + p(n)))`.

The paper uses it in Section 5, for a maximum density subgraph when the weights are real numbers: the
algorithm for the minimum cut is followed on the network whose guess `g` is a symbolic parameter.

## The statement

What is formalized is the algorithm in the proof of this theorem, in a general form, and not the theorem on
problems A and B itself. It is stated in [`Parametric.lean`](Parametric.lean) as `exists_simulation`, for the
programs of the machine and without an optimization problem: `A` is any additive program, and the unknown
number `D` (the optimal value `t*` of problem B in the source) is given by a program `O` that decides whether
`g' ≤ D` for a number `g'` inside the first interval.

- `A` is a program that uses only additions, subtractions and comparisons of real numbers. Its input is a
  memory whose real numbers are linear functions of `g`.
- The simulation starts with an interval `[x, y)` that contains `D`, and ends with an interval inside it that
  contains `D`. For every `g` in the open interval, `A` makes the same steps, and its real numbers are the
  linear functions that the simulation has computed.
- When `A` takes at most `t` steps, `p` of them comparisons, and `O` takes `tO` steps, the simulation takes
  `O(t + p tO)` steps. Here `t` counts every step, also those on natural numbers. When it is `O(q + p)`, as
  the source supposes, and a run of `A` is the main part of `O`, this is the time `O(p (q + p))` of the
  theorem. The paper's use, with its problem B, is
  [`Programs/Parametric.lean`](../../Programs/Parametric.lean).

## The argument

It is the B-algorithm of the source.

| Step of the source | Lean |
| --- | --- |
| the data are linear functions of the parameter, and additions generate others | `lineOf`, `eval_realExpr` |
| two linear functions have at most one critical value `t'` | `isCritical_subsingleton` |
| the outcome of the comparison does not depend on `t` in an interval without `t'` | `holds_iff_of_not_isCritical`; `compare_spec` uses the form `neg_iff_of_neg` and `neg_iff_of_pos`, which gives the outcome on each side of `t'` |
| steps 2 and 3: solve `g₁(t) = g₂(t)`, test the solution if it is inside the interval, and reduce the interval | `cut_spec`, `compare_spec` |
| steps 1 and 4: follow the A-algorithm for all the parameters in the interval | `simulate_spec`, by induction on the program |
| there are at most as many tests as comparisons in one run of the A-algorithm | the time in `simulate_spec` |

The formalization differs from the source in these points:

- The source stops when a test finds that `t'` is the unknown value. Here `O` only answers whether `g' ≤ D`,
  the interval becomes `[g', y)` if it is, and the simulation goes on to the end.
- The source starts with the whole line. Here the first interval is given, because the capacities of the
  paper's networks are nonnegative only for `g` large enough.
- Step 5 of the source, which finds the unknown value from the last linear function, depends on the
  optimization problem. The paper replaces it by the remark that only one value in the last interval is
  plausible ([`maximum_eq_of_interval`](../../Section5.lean#L421)).

| Module | Contents |
| --- | --- |
| [`Lines.lean`](Lines.lean) | memories whose real numbers are linear functions, assignments, expressions and critical values |
| [`Comparison.lean`](Comparison.lean) | the comparison of two linear functions, with the cut of the interval |
| [`Simulation.lean`](Simulation.lean) | the simulation of a program |
| [`Parametric.lean`](Parametric.lean) | the theorem |
