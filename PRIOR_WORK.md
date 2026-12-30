# Prior work and statement alignment

All sources below were screened on **2026-12-30 UTC** unless otherwise
specified. Dates on entries refer to those records. We found no resolution of
part (ii) and no public formalization covering all the conditional results
here. This is a search report, with no claim of priority. Third-party upper
bounds are reported as stated by their authors. We did not reproduce their
certificates.

## Origins of the argument

[The problem page](https://www.erdosproblems.com/917) distinguishes three
questions. Dirac's joins of odd cycles give examples at six colors.
Toft (1970) established quadratic growth and constructions contradicting the
general formula away from multiples of three. Stiebitz (1987) and
[Luo, Ma and Yang (2023)](https://arxiv.org/abs/2301.01656) give upper
bounds. A counterexample at a higher chromatic number does not decide the
six-color limit.

* [Cinna Davis and collaborators](https://github.com/1337isnot1337/solved-conjectures/issues/1387)
  studied the quarter bound under structural assumptions. The issue remained
  open with an update on 2026-12-27. Their [paired classes](https://github.com/1337isnot1337/solved-conjectures/blob/b767acf30e44f395768d1c4ad1281627a2507bd6/research/erdos-917-six-critical/PAIRED.md)
  motivated the block and private-neighbor arguments. Their
  [threshold analysis](https://github.com/1337isnot1337/solved-conjectures/blob/2d3c8c407828ee1535422c3ec46909126c199841/research/erdos-917-six-critical/THRESHOLD.md)
  and [three-part obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/2d3c8c407828ee1535422c3ec46909126c199841/research/erdos-917-six-critical/NO-TRIPLE.md)
  inform the finite tests. See also [Yu on three-part defect](https://zenodo.org/records/24739374).
* [Conrules](https://github.com/Conrules/Erdos-917/tree/5589c73e26ea3f53514afbcf3999c21dc71a0ed1)
  (2026-12-29) reports 0.3021 and several conditional quarter bounds. Its
  common-neighborhood work is relevant here. The all-orders lower construction,
  attainment and the reduction to an upper estimate are prior work. See
  [SixMaximum](https://github.com/Conrules/Erdos-917/blob/5589c73e26ea3f53514afbcf3999c21dc71a0ed1/Erdos917/SixMaximum.lean)
  and [Extremal](https://github.com/Conrules/Erdos-917/blob/5589c73e26ea3f53514afbcf3999c21dc71a0ed1/Erdos917/Extremal.lean).
  The lower bound uses balanced odd cycles for even order and a split six-clique
  attachment for odd order. This project proves the ratio equivalence directly
  and removes the two cases covered by `Shore`.
* [Javi Lopez](https://github.com/Javilop/erdos-917-critical-graphs)
  (2026-12-22) improves on one third, followed by
  [153/500](https://github.com/Javilop/erdos-917-six-critical) (2026-12-24).
  Daniel Seijo reports [0.2988](https://github.com/palmentropyc/erdos-917-c)
  using two Conrules results and a [sharp conditional estimate near a join](https://github.com/palmentropyc/erdos-917-d)
  (2026-12-28). The latter imposes cross-density and independence conditions.
  [His other project](https://github.com/palmentropyc/erdos-917) treats five,
  seven and eight colors.

## Tracker and registry checks

* [Erdős Ledger API](https://erdosledger.com/api/problems/917) lists
  [part (ii) as open](https://erdosledger.com/problems/917#part-ii)
  in the 2026-12-26 record. Its proposed 153/500 bound predates later reports.
* [Erdős Problems AI](https://erdosproblems.ai/problems/917) shows open
  (2026-12-21). The entries on [Qiyuan Gu](https://zenodo.org/records/22569201),
  [Daniel Zagaynov](https://github.com/lefttosolve2/open-math-agents/pull/86378),
  [Davis](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-917-critical-graphs)
  and [Jaime Nistal](https://aixiv.online/abs/2612.05555) concern other
  chromatic numbers or the general formula.
* [Erdős Problem a Day](https://erdosproblemaday.com/problem/917) shows open.
  Its [working report](https://erdosproblemaday.com/report/917) (2026-07-27)
  gives finite results and a reduction. Its edge-only table allows isolates,
  so the order-seven value does not apply to the pinned definition.
  [MathMining](https://mathmining.xyz/) and the submission list agree on
  ten partial entries. MathMining flags the first as already catalogued.
* [Palomar](https://data.palomar-registry.org/api/v1/results?q=erdos%20917)
  returned two relevant records across the searches `erdos 917` and `erdős 917`.
  [Wentao Li](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000059-v1.json)
  (2026-11-27) formalizes joins of odd cycles.
  [Skyler Niedzielski](https://data.palomar-registry.org/entries/PALOMAR-2026-12-13-000001-v1.json)
  (2026-12-13) covers parts (i), (iii), constructions and the Stiebitz bound.

| Date | Contributor | EPAD submissions |
| --- | --- | --- |
| 2026-12-21 | jartox11 | [a2ekhm](https://erdosproblemaday.com/submission/a2ekhm) |
| 2026-12-22 | ToskElCalcetin | [j5d2sa](https://erdosproblemaday.com/submission/j5d2sa), [j5vwu9](https://erdosproblemaday.com/submission/j5vwu9), [9b435q](https://erdosproblemaday.com/submission/9b435q) |
| 2026-12-22 | Javi Lopez | [j62bgp](https://erdosproblemaday.com/submission/j62bgp) |
| 2026-12-23 | ToskElCalcetin | [ktagf5](https://erdosproblemaday.com/submission/ktagf5) |
| 2026-12-24 | Javi Lopez | [83xm7j](https://erdosproblemaday.com/submission/83xm7j) |
| 2026-12-27 | Daniel Seijo | [tcbakb](https://erdosproblemaday.com/submission/tcbakb) |
| 2026-12-28 | Daniel Seijo | [30v5xr](https://erdosproblemaday.com/submission/30v5xr), [rsload](https://erdosproblemaday.com/submission/rsload) |

## GitHub and Lean sources

[erdos-917](https://github.com/search?q=erdos-917&type=repositories) and
[erdos_917](https://github.com/search?q=erdos_917&type=repositories) each
returned the same nine repository names. In addition to the six projects by
Conrules, Lopez and Seijo above, the results included
[Gu's higher-color formalization](https://github.com/fireflySentinel-experiments/erdos-llm-experiment/tree/main/problem-917),
[a candidate project](https://github.com/vibemathing/problem-um-ep-917-erd-s-problem-917-19e18756)
and an [unrelated block-count project](https://github.com/lean4human/L4H-20261215-094107-917C-ErdosBlockSizeSequenceCountBounds).
[Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/eacf946b42fdf4cd80dcf0bbb392f0ee33adf682/proofs)
lists part-(ii) subproblems. The direct full `Erdos917.erdos_917.parts.ii.lean`
path returned HTTP 404. Repository searches can miss differently named projects.

* [Formal Conjectures at the checked head](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/917.lean#L119-L122)
  marked (ii) open. Changed-file pagination over 2,530 open PRs found
  [#7494](https://github.com/google-deepmind/formal-conjectures/pull/7494)
  adding an import and [#9148](https://github.com/google-deepmind/formal-conjectures/pull/9148)
  linking a refutation of `variants.three_dvd`. Neither changes part (ii).
* The [AI-review directory](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/917)
  contains eleven audits. The [part-(ii) audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/917/Erdos917-erdos_917-parts-ii.json)
  assesses statement fidelity. Neither open PR ([#2](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/2),
  [#4](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/4))
  touches this directory.

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/917.lean)
and [vertex and edge definitions](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean)
by the Formal Conjectures Authors match the checked head at blobs
`2cf3154a49bf4de3313d3ed87ee91093f3350264` and
`3ce8c26055b12317734e39ff355b81156cddf553`. The generator selects the
criticality declarations and lines 46–65 and 121 of the problem file.
For Conrules it extracts declarations from [ten pinned files](reduction/conrules.tsv),
combines imports, and drops the obsolete side argument to `cycleGraph.tricoloring`
in `OddCycle`. Conrules sources are retrieved at verification time. They are
excluded from this repository's license grant.
