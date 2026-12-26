# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, with the
  conventions of the collection. The choices that they leave open were made without questions to the maintainer: every
  result that the proofs cite is proved, the running times are theorems about programs of a machine defined here, and
  each statement that fails as printed is stated in the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.6, checked the
  statements against the scan, compared the proofs and the programs with the paper's arguments and with the cited
  sources, and checked the report, with its findings and its account of the literature, against the scan and the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its claims, the definitions,
  the machine and the statements of every section, with the Challenge. A sub-agent compared the statements with the scan
  while the first proofs were written, and its corrections were applied.
- Sub-agents proved in parallel the mathematics of the paper's sections, the programs of the binary search and of the
  search with a parameter, and the running times.
- Others proved the cited results: the max-flow min-cut theorem, the lower bound for the time of a minimum cut, the phases
  of Dinitz, Karzanov's blocking flow, that of Sleator and Tarjan, the dynamic trees, and Megiddo's simulation.
- A sub-agent compared the proofs and the programs with the paper's arguments, and another the cited results with their
  sources. Their findings led to a proof of the invariant of the algorithm through Theorem 1, as in the paper, to a
  stronger example for the capacities of weighted graphs, and to corrections of the attributions.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the report, the README and the
  metadata of the submission.
- A sub-agent searched the literature. Two others checked the report and the README: one the findings, the readings and
  the departures against the scan and the Lean code, the other the account of the literature and the simpler proofs
  against the sources. Their corrections were applied.

Figures, from the start (2026-12-26 07:01 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 08:19 PST):

- Elapsed time: 1.3 h.
- Sub-agents: 17, at most 12 at once, with 3.9 h of work in all; some of them were resumed, for five further tasks.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 295 | 0.39 M | 1.58 M | 43 M |
| Sub-agents | 960 | 1.53 M | 5.76 M | 100 M |

- Model calls: Claude Opus 5.6, 194 by the main session and 601 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after
that commit: these credits, the metadata of the submission and the last checks.
