# Finite checks for the component estimate

For every labelled graph with a fixed bipartition of sizes p ≤ q, p ≥ 1 and p+q ≤ 8, take every subset of the p q possible edges. Reversing the two parts only relabels this enumeration. For each of the <!-- const:checked -->53510<!-- /const --> connected inputs let k count vertices whose deletion preserves connectivity. The test checks that <!-- const:scale -->4<!-- /const --> times the edge count is at most k² + 4(n−k) and tests the resulting hole estimate. The three-vertex path is tight and fails with the penalty reduced to three.

The arithmetic samples include both parities for the Conrules lower construction and extreme cut sizes in the upper-bound transfer. They do not test criticality, the existence of the required two-color restrictions or the universal asymptotic. The formal proof does not depend on these samples.
