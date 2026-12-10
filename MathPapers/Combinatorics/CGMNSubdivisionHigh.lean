import MathPapers.Combinatorics.CGMNSubdivisionCases

/-! The minimum-degree-three case of the subdivision induction. If every
degree is at least four, deleting one vertex leaves minimum degree three.
At degree three, either the neighbourhood forms a triangle or we smooth
a nonadjacent neighbour pair, leaving at most one low-degree vertex. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionHigh

open Finset CGMNSubdivisionReduction CGMNSubdivisionCases CGMNSubdivisionLift
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem high_step (hs : 4 ≤ S.card) (good : ∀ v ∈ S, 3 ≤ deg G S v) :
    Witness G S ∨ Smaller G S := by
  classical
  by_cases three : ∃ v ∈ S, deg G S v = 3
  · obtain ⟨x,hx,dx⟩ := three
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp dx
    have ha : a ∈ near G S x := by simp [eq]
    have hb : b ∈ near G S x := by simp [eq]
    have hc : c ∈ near G S x := by simp [eq]
    have smooth (i j k : V) (hi : i ∈ near G S x) (hj : j ∈ near G S x)
        (ij : i ≠ j) (non : ¬G.Adj i j)
        (rem : ∀ w ∈ near G S x, w ≠ i → w ≠ j → w = k) : Smaller G S :=
      smooth_pair x i j k hs hx hi hj ij non rem (fun v hv _ => good v hv)
    by_cases edgeAB : G.Adj a b
    · by_cases edgeAC : G.Adj a c
      · by_cases edgeBC : G.Adj b c
        · exact Or.inl (clique_witness x a b c hx ha hb hc edgeAB edgeAC edgeBC)
        · apply Or.inr (smooth b c a hb hc bc edgeBC ?_)
          intro w hw wb wc
          simpa [eq,wb,wc] using hw
      · apply Or.inr (smooth a c b ha hc ac edgeAC ?_)
        intro w hw wa wc
        simpa [eq,wa,wc] using hw
    · apply Or.inr (smooth a b c ha hb ab edgeAB ?_)
      intro w hw wa wb
      simpa [eq,wa,wb] using hw
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    apply Or.inr (smaller_erase hs hx (one_exception x ?_))
    intro w hw _
    have ws := mem_of_mem_erase hw
    have lo := good w ws
    have neq : deg G S w ≠ 3 := fun h => three ⟨w,ws,h⟩
    have loss := lose_one (G := G) (S := S) x w
    omega

end MathPapers.Combinatorics.CGMNSubdivisionHigh
