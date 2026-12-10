import MathPapers.Combinatorics.CGMNSubdivisionCases
import MathPapers.Combinatorics.CGMNSubdivisionTriangle

/-! All reductions when the induced graph has one vertex of degree at most two. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionLow

open Finset CGMNSubdivisionReduction CGMNSubdivisionCases CGMNSubdivisionTriangle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem low_step (hs : 4 ≤ S.card) (x : V) (hx : x ∈ S) (low : deg G S x < 3)
    (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : Smaller G S := by
  by_cases few : deg G S x ≤ 1
  · exact few_neighbours x hs hx few good
  have two : (near G S x).card = 2 := by change deg G S x = 2; omega
  obtain ⟨y,z,dist,nx⟩ := card_eq_two.mp two
  have hy : y ∈ near G S x := by simp [nx]
  have hz : z ∈ near G S x := by simp [nx]
  by_cases yz : G.Adj y z
  · by_cases dy : 4 ≤ deg G S y
    · exact erase_high_neighbour x y z hs hx nx dy good
    by_cases dz : 4 ≤ deg G S z
    · exact erase_high_neighbour x z y hs hx (nx.trans (pair_comm y z)) dz good
    have gy := good y (mem_near.mp hy).1 (mem_near.mp hy).2.ne.symm
    have gz := good z (mem_near.mp hz).1 (mem_near.mp hz).2.ne.symm
    exact triangle_reduce x y z hx hy hz dist nx yz (by omega) (by omega) good
  · apply smooth_pair x y z y hs hx hy hz dist yz _ good
    intro w hw wy wz
    simp [nx,wy,wz] at hw

end MathPapers.Combinatorics.CGMNSubdivisionLow
