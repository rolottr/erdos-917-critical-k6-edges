# Finite checks for the overlap inequality

With a fixed perfect matching on u = 2,4,6,8 vertices, check pairs of subsets containing the first vertex x. Each of the <!-- const:pairs -->118<!-- /const --> pairs with doubled sum of sizes greater than 3u+2 has a full matching edge left in the intersection after removing x. Check the five-color conclusion on the <!-- const:labels -->240<!-- /const --> labelings with the three used colors on x,i,j and the two distinct anchor colors outside them, and q avoiding all three.

For even w from 2 through 8 and 1 ≤ s ≤ 5 with ws ≤ 16, enumerate all <!-- const:masks -->141220<!-- /const --> adjacency matrices between a paired set of w vertices and s witnesses. On each side count every vertex with a witness having no other neighbor on that side. If the total count is t and the matrix has e ones, test wt + 2e ≤ 2w(s+1). The complete matrix with w=2 and s=1 is tight. Reduce its right side by one to test rejection.
