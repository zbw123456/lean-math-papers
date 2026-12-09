import MathPapers.Combinatorics.MZNCompleteBipartite
import MathPapers.Examples.BKWTotalColoring

namespace MathPapers.Examples.MZNCompleteBipartite

open MathPapers.Combinatorics BKWCompleteBipartite
open MathPapers.Examples.BKWTotalColoring (check)
open MathPapers.Combinatorics.MZNCompleteBipartite (solve)

-- K₂,₀ has two isolated vertices and no edges. K₂,₁ has maximum degree two.
#guard let V := #v[[8,9],[8,9]]
       check (graph 2 0) V #v[] (solve 0 V #v[])
#guard let V := #v[[1,2,3,7],[0,2,3,4],[0,1,2,3]]
       let E := #v[[0,1,3],[0,1,2]]
       check (graph 2 1) V E (solve 1 V E)

-- On the square, the same four vertex colours and same three edge colours
-- suffice. The repeated entries do not enlarge either palette.
#guard let V := Vector.replicate 4 [0,1,2,3,2]
       let E := Vector.replicate 4 [0,1,2,0]
       check (graph 2 2) V E (solve 2 V E)

-- The first size using the two-shore extension, with overlapping, unequal rows.
#guard let V := #v[[0,1,2,3,4],[1,2,3,4,5],[2,3,0,1,5],[0,1,2,3,4],[1,2,3,4,5]]
       let E := #v[[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,2,3,4],[1,2,3,4],[0,1,2,3]]
       check (graph 2 3) V E (solve 3 V E)

-- Exercise the solver's stronger edge budget of four at maximum degree four.
#guard let V := Vector.replicate 6 (List.range 6)
       let E := Vector.replicate 8 (List.range 4)
       check (graph 2 4) V E (solve 4 V E)

end MathPapers.Examples.MZNCompleteBipartite
