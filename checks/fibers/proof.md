# Finite checks for restoring a color

Test the six states of the five-type triangle control directly, by checking all pairs of role colors on each join and enumerating the permitted colors in the marked fiber. Removing both sparse edges destroys the forced color at an endpoint. This control graph has only three full joins and lies below the density threshold.

For all labelled sparse graphs on one to three types, enumerate a root and three proper states on three colors. The first state has root color zero and the other two avoid zero at the root. The test compares directed reachability with direct enumeration of the intersection of the marked and row options with the marked and column options, with zero disallowed at the root. All <!-- const:cases -->19208<!-- /const --> cases agree. The check is independent of the SAT implementation and does not certify its negative runs.
