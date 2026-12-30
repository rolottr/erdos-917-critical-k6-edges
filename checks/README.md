# Gate-0 finite checks

Run `python3 checks/gate.py` from the repository root with Python 3.12 and
g++ supporting C++20. The runner compares regenerated constants against the
committed manifests without changing the inputs. A successful run includes
expected `VIOLATION` lines from planted faults followed by restored controls.
These finite tests are separate from Lean and give no asymptotic conclusion.

| Packet | Scope |
| --- | --- |
| [Component](component/proof.md) | 53,510 connected bipartite inputs through order eight, plus arithmetic samples |
| [Matched](matched/proof.md) | 50,440 eligible graphs, a mixed-side obstruction and 46,656 scalar triples |
| [Overlap](overlap/proof.md) | 118 subset pairs, 240 labelings and 141,220 incidence matrices |
| [Fibers](fibers/proof.md) | 19,208 small reachability cases and a five-type control. No SAT census is certified. |
| [Compute](compute/verify_917_compute.py) | Seeded block and branch tests, a witness obstruction, a polynomial identity, small template filters and rational substitutions |
| [Independent checks](r1/verify_917_r1.py) | Construction tests, local and path tests, and 40,413 scalar probes compared with [C++](r1/917_r1_independent.cpp) |

The compute packet uses seed 9172601 for 200 block trees and samples
792 matched branches. Its 46-vertex graph has 523 edges. For the distinguished
vertex 0, the verifier checks all 13 deletions of the form `(0,q)` with
`q` in `H` and obtains $2e(H)=68$ against a proposed right side of zero.
This refutes a proposed restriction on witnesses in that local model.
Criticality under **every** deletion is unverified. The small template tests
enumerate 34 and 156 graph classes at orders five and six respectively.
They test specific filters and substitutions, with no global optimization
claim.

The independent packet compares complete JSON values, including the edge
lists of ten constructed graphs and the sampled reserve $1/52$. The
[dependency graph](r1/dependencies.tsv) records an exploratory argument
separate from the Lean reduction. Its labels refer only to that argument.
The [DAG test](r1/917_r1_dag.py) checks syntax, acyclicity and dependencies.
An unchecked node remains a hypothesis even when that test succeeds.

The 14 planted faults comprise one in each of the first four packets, five
in the compute packet, three in the independent Python checks, a stricter
C++ inequality and an invalid dependency. A crash or unrelated failure
cannot stand in for the required diagnostic.
