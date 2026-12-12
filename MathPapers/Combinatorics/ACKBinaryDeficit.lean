import MathPapers.Combinatorics.ACKBinaryExact
import MathPapers.Combinatorics.BKWWidthOrder

/-! Propagate the sharp one-unit deficit bound to larger deficits.
The application uses only the incidence volume of the non-greedy shore. -/
namespace MathPapers.Combinatorics.ACKBinaryDeficit
open Finset ACKTransversals BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWBalancedOrder BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs
variable {b w k n m : ℕ}

theorem sufficient (one : 1≤k) (room : 2*k+1≤w) (few : b<3*2^(w-2*k-1)) :
    shoreChoosable w b 2 (w-k) := by
  induction k,one using Nat.le_induction generalizing w with
  | base =>
    have eq : w-1=w-3+2 := by omega
    rw [eq]
    have h := ACKBinaryPositive.positive (a:=w-3) (b:=b) (by rwa [show w-3=w-2*1-1 by omega])
    rwa [show w-3+3=w by omega] at h
  | succ k pos ih =>
    intro L R hl hr
    by_cases dis : ∀ i j, i≠j → Disjoint (L i) (L j)
    · apply BKWWidthPacking.packed (k:=k+1) L R (by decide : 0<2) hl (fun j => by have := hr j; omega) dis
      have step : b<2^(w-2*(k+1)-1+2) := by rw [pow_add]; norm_num; omega
      calc
        _ < 2^(w-2*(k+1)-1+2)*2^(k+1) := Nat.mul_lt_mul_of_pos_right step (Nat.two_pow_pos _)
        _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · push_neg at dis
      obtain ⟨i,j,ne,both⟩ := dis
      obtain ⟨z,hi,hj⟩ := not_disjoint_iff.mp both
      exact BKWWidthDeficit.reduce L R hl hr i j ne z hi hj (ih (by omega)
        (by rwa [show w-2-2*k-1=w-2*(k+1)-1 by omega]))

theorem directed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (room : 2*w≤maxDegree G+2+k)
    (one : 1≤k) (depth : 2*k+1≤w)
    (few : 2*w*maxDegree G<3*2^(w-2*k-1)*(maxDegree G+2)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply BKWWidthThreshold.local_lists G hs s bp width room
  apply sufficient one depth
  have bound := BKWWidthThreshold.volume G s bp
  rw [width] at bound
  exact lt_of_mul_lt_mul_right (bound.trans_lt few) (Nat.zero_le _)

theorem seven (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤7) (d : maxDegree G=10) : mixedChoosable G 12 10 := by
  by_cases small : (shoreSet s false).card≤6
  · have h := BKWWidthThreshold.boundary G hs s bp rfl (by omega)
    rwa [d] at h
  have h := directed (w:=7) (k:=2) G hs s bp (by omega) (by omega)
    (by decide) (by decide) (by rw [d]; decide)
  rwa [d] at h

theorem seventeen (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : n≤17) (d : maxDegree G=10) : mixedChoosable G 12 10 := by
  have bound := BKWWidthOrder.width_bound G hs s bp
  rcases min_le_iff.mp (by omega : min (shoreSet s false).card (shoreSet s true).card≤7) with l|r
  · exact seven G hs s bp l d
  · apply seven G hs (fun x => !(s x)) (flip G bp) _ d
    simpa [shoreSet] using r

end MathPapers.Combinatorics.ACKBinaryDeficit
