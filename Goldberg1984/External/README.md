# The results the paper cites

Each result that the paper takes from another work is stated here and proved. A source has a directory
`Goldberg1984/External/<Source>/`, whose README gives the statement, how the paper uses it, the argument and
its differences from the source. The declarations are in the namespace `External.<Source>`.

| Source | Result | The paper |
| --- | --- | --- |
| [`MaxFlowMinCut.lean`](MaxFlowMinCut.lean): Ford and Fulkerson (1956, 1957) | the max-flow min-cut theorem | Section 1 |
| [`Dinitz1970`](Dinitz1970/README.md) | a minimum cut from one blocking flow for each distance from the source to the sink | not cited; the next two rest on it |
| [`Karzanov1974`](Karzanov1974/README.md) | a minimum cut in `O(v³)` steps, by additions and comparisons, with a maximal `S` | Sections 4 to 6, reference [1] |
| [`SleatorTarjan1983`](SleatorTarjan1983/README.md) | a minimum cut in `O(v (v + e) log v)` steps, with dynamic trees | Section 4, reference [6] |
| [`Megiddo1979`](Megiddo1979/README.md) | the simulation of a program whose numbers depend on a parameter | Section 5, reference [3] |

The statements on minimum cuts are in the terms of the paper: its networks, and a cut given by the set `S`. The
sources find maximum flows, and what leads from one to the other is in [`Dinitz1970`](Dinitz1970). What is proved for Megiddo is the
algorithm in the proof of his theorem, without its two optimization problems.

The max-flow min-cut theorem is derived from that of
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier), which treats a matrix of real capacities on the
ordered pairs of nodes.

These modules import Mathlib, CSLib Frontier, [`Goldberg1984/Basic/`](../Basic/README.md), the machine ([`Goldberg1984/Machine/`](../Machine)), and the
networks and cuts of the paper ([`Goldberg1984/Defs.lean`](../Defs.lean) and [`Goldberg1984/Networks.lean`](../Networks.lean)), but no result of the
paper's sections.
