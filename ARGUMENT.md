# A conditional quarter bound for Erdős #917(ii)

## Result

Let G be six-critical on n vertices. Suppose that for each x in R one can choose an edge xy with y outside R and a five-coloring of G−xy using at most two colors on R−x. The choice of y, coloring and pair of colors may depend on x. If Δ ≤ |R|+g, then

    4e(G) ≤ n² + (2g + 6)n.

This is Shore.restricted_bound. A sufficient condition is that each x sees some vertex of a non-bipartite graph Y outside R with every vertex of R−x joined to every vertex of Y. Indeed, at least three colors are used on Y after the deletion, leaving at most two on R−x. Shore.anchored_bound checks this for the chromatic number and edge-deletion conditions obtained by unfolding the pinned criticality definitions. The vertex-deletion condition is unnecessary for this upper bound. In particular any common neighborhood of a triangle or odd cycle works with its own value of g. A fixed positive excess above 1/4 requires a linear shortfall from Δ for every such set.

## Argument

If R is nonempty, delete one vertex to obtain a bipartite set A. Put S = V−A. Each x in A retains its original deletion witness. On A−x record the two colors as Boolean labels. Every color occurs in the neighborhood of x in the original graph under this coloring, since a missing color would allow x to be recolored, contradicting six-chromaticity.

In a connected component C of A, let k count vertices whose removal leaves C connected. For order m at least two,

    k ≥ 2,      4e(C) ≤ k² + 4(m−k).

If there is no cut vertex this is the bipartite bound. Otherwise split at one cut vertex into two connected pieces sharing only that vertex. Noncut vertices other than the shared one remain noncut in C. Thus k ≥ k₁+k₂−2. The equivalent inequality 4(e−m+1) ≤ (k−2)² adds over the split since both kᵢ−2 are nonnegative.

For a noncut x, the two labels on C−x agree with the original bipartition up to interchange. A witness w for the color of the original side of x is outside A, since all its neighbors in A at x have the opposite label. This w is adjacent to x but misses every other vertex on the same side of C. Consequently, if the two sides have a and b noncut vertices, at least a(a−1)+b(b−1) cross pairs from C to S are missing. A witness may be reused across opposite sides or different components, which charge disjoint sets of missing pairs. Since a²+b² ≥ k²/2, summing over components gives 2e(A) ≤ M + 2|A| for M missing A–S pairs. A singleton has no internal edges.

It follows that the degree sum on A is at most |A||S| + 2|A|. On S it is at most Δ|S|. Use Δ ≤ |A|+g+1 and 4|A||S| ≤ n². Empty R is harmless.

## Balanced matched parts

Let G have no five-coloring but admit one after deletion of any edge. Partition its vertices into U, W, S, where |U| = |W| = m ≥ 3. Suppose all U–W edges are present and each of U and W has a perfect matching. Write s = |S| and e(X) for the number of unordered edges internal to X. For every integer L ≥ 1, Shore.matched_bound gives

    4 L e(G) ≤ L n² + 4 L [e(U)+e(W)+e(S)] + 8 L s + 8 n [n+(L+3)²].

In Lean, edges G X X counts each internal edge twice. Taking L of order √n proves the quarter upper coefficient whenever the three internal edge counts are subquadratic. S may have linear size. Its edges to U and W are arbitrary.

For a deleted edge xy with x in U and y in W, x and y have a common color 0, which no other vertex of U or W has. A matching edge survives in each of U−x and W−y, so they use disjoint pairs of colors. Let A be the vertices in S with more than m/2+1 neighbors in W, and B the analogous set for U. Any vertex in A sees both ordinary W colors, as a single color class has size at most m/2 by the matching. If it sees y as well it has an ordinary U color. Thus A and B are disjoint, by choosing y appropriately.

Fix y. Remove one matched pair from U to get P. Let T consist of those vertices of A adjacent to y having at least L neighbors in P. Write a=|A|, b=|B|, t=|T|. The graph H on P ∪ T is bipartite, as seen by deleting xy at a removed x. For every q in P the deletion qy similarly gives two colors on H−q. In the component of a root p in T, every noncut vertex q of P on the same side as p therefore has a private witness outside H, as in the first argument. Here the witness has an ordinary U color so it lies outside W and B. At most s−b−t+2 such witnesses are available. They are distinct within that side of the component.

For each neighbor x of p in P, take its mate r. The region consisting of r and all vertices it separates from p lies in this component. These regions are disjoint, since p reaches each r via x while avoiding the other mates. A region meeting T contains all L or more neighbors in P of at least one of its members of T. There are at most n/L such regions. Each remaining region lies entirely in P and contains a noncut vertex on the side of p. To see this, minimize a nested region with its separating vertex q on the side of p and with its mate outside. Start with q=r. If the region has more than one vertex, q has a neighbor z inside it. The mate of z is inside too and differs from q. Its own region lies strictly inside the first, with z outside by the path through q. This contradicts the choice of a smallest region. A singleton region gives the required noncut vertex. This is the argument of Shore.branch_count.

Consequently d_U(p) ≤ s−b−t+4+n/L. Adding the contributions of vertices with fewer than L neighbors in P yields Shore.row,

    L e(A ∩ N(y), U) ≤ L t(s−b−t) + E,      E = n [n+(L+3)²].

For a row with x on the other side write u ≤ b for the corresponding count. Then

    t(s−b−t) + u(s−a−u) ≤ (t+u)(s−t−u) ≤ s²/4.

Sum over x and y. For z in A or B use m(d_U(z)+d_W(z)) ≤ m²+d_U(z)d_W(z). For z outside both sets use d_U(z)+d_W(z) ≤ m+2. The product terms are exactly the row sums. This gives Shore.external_bound,

    4 L [e(S,U)+e(S,W)] ≤ 4 L s(m+2) + L s² + 8 E.

Adding m² and the internal counts proves the claim. This conclusion requires a completely joined, equally sized matched pair. There is no reduction of arbitrary critical graphs to this case.

## A local inequality for unequal parts

A single witness can serve two sides. The following form also allows vertices with no prescribed deletion property.

Assume the same five-color obstruction and edge-deletion hypothesis as above. Let K be connected and bipartite, with |K|≥2, and let W⊆K have a perfect matching. Let U be disjoint from K, and let S contain every neighbor of K outside K∪U. Let Q be an exceptional set. For each p in K outside Q, require the following.

* Some x in U sees all of K. There is an edge ab avoiding p with both endpoints joined to all of U.
* Each q in K−p has an edge ij in U−x whose endpoints see both p and q. If U has a perfect matching, it suffices to have 2[d_U(p)+d_U(q)] > 3|U|+2, by the bound on independent sets. This is Shore.degree_pivot.

In the five-coloring after deletion of px, the common color of p and x and the two colors of i,j are distinct. All three are absent at a,b. Thus q has a color from a,b, giving Shore.split_palette. The choice of i,j can depend on q. As before, each noncut p outside Q has a private witness in S for the side of p. Write k for the number of noncut vertices in K. The proof of Shore.pivot_cost uses this count to exhibit a k satisfying

    4 e(K) + 4 k ≤ k² + 4 |K|,
    |W| k + 2 e(W,S) ≤ 2 |W| (|S|+1) + |W| |K ∩ Q|.

Indeed, for each vertex w of W, all but possibly one of the eligible vertices on its side have distinct witnesses missing w. Add this observation for w and its mate and sum over W.

For an application take U completely joined to a second matched set of size at least four. Fix x in U and form H by adjoining to that second set further neighbors z of x with d_U(z) > (1/2+h)|U|+1, for 0 ≤ h ≤ 1/4. Allow the added vertices with d_U(z) ≤ (1−h)|U|+1 to be in Q. The hypotheses on degrees hold at every other vertex. The second matched set supplies the anchor edge. Apply the bound in a bipartite component K of H using its matched vertices for W. One can first remove an anchor vertex and its mate to ensure bipartiteness by the deletion coloring at that vertex. Include the removed vertices in S. Every vertex outside H and U that can be adjacent to K must be included in S, even a vertex with high U-degree that misses x. There is no global bound here without controlling the exceptional counts and the distribution among components.
