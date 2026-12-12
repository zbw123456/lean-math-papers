import MathPapers.Combinatorics.JMSBoundTheorem

/-! A sharp triple bundle, and a gap bound for all loopless subcubic multigraphs. -/
namespace MathPapers.Combinatorics.JMSBoundSharp
open BKWCut BKWShannon BKWForestBundles JMSBoundSubcubic CGMNColorGap BKWCrownNumbers
variable {n m : ℕ}

def theta : Multi 2 3 := ⟨#v[0,1,0],#v[1,0,1],by decide⟩

theorem sharp : totalNumber theta = 5 ∧ totalListNumber theta = 5 := by
  have lower := bundle_lower theta (ordinary_min theta).1
    (show BKWVertexGraph.linked theta 0 1 by decide)
  rw [show (bundle theta 0 1).card = 3 by decide] at lower
  have := list_number theta (by decide)
  have := comparison theta
  omega

theorem gap (G : Multi n m) (cap : maxDegree G ≤ 3) :
    totalListNumber G ≤ totalNumber G + 1 := by
  by_contra! h
  have non : 0 < n := by
    by_contra! nil
    have eq : n=0 := by omega
    subst n
    have := CGMNBipartiteGap.no_vertices G
    omega
  have := CGMNBipartiteGap.degree_plus_one G non
  have := BKWCrownBrooks.positive_gap G (by omega)
  have := list_number G cap
  omega

theorem equality (G : Multi n m) (cap : maxDegree G ≤ 3) (five : totalNumber G = 5) :
    totalListNumber G = totalNumber G := by
  have := list_number G cap
  have := comparison G
  omega

end MathPapers.Combinatorics.JMSBoundSharp
