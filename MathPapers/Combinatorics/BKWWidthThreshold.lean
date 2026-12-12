import MathPapers.Combinatorics.BKWWidthDeficit
import MathPapers.Combinatorics.BKWTenHighAlgorithm

/-! Apply the transversal bound only to the non-greedy vertices.
Their number is bounded by the incidence count, even for arbitrarily large graphs. -/
namespace MathPapers.Combinatorics.BKWWidthThreshold
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs ACKTransversals
variable {n m k w : ℕ}

def hard (G : Multi n m) (s : Fin n → Bool) :=
  (shoreSet s true).filter (fun x => maxDegree G+2≤2*(star G x).card)

theorem volume (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) :
    (hard G s).card*(maxDegree G+2)≤2*(shoreSet s false).card*maxDegree G := by
  calc
    _ = ∑ _ ∈ hard G s, (maxDegree G+2) := by simp
    _ ≤ ∑ x ∈ hard G s, 2*(star G x).card := sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ shoreSet s true, 2*(star G x).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = 2*∑ x ∈ shoreSet s false, (star G x).card := by
      rw [←mul_sum,BKWCubicShores.shore_degree_sum G s bp true,BKWCubicShores.shore_degree_sum G s bp false]
    _ ≤ 2*∑ _ ∈ shoreSet s false, maxDegree G :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => BKWSectionSeven.degree_le_max G x))
    _ = _ := by simp [Nat.mul_assoc]

theorem local_lists (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (room : 2*w≤maxDegree G+2+k)
    (host : shoreChoosable w (hard G s).card 2 (w-k)) : mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  intro V E hv he
  rw [←width] at host
  apply BKWHardShore.local_edges_first G s bp (hard G s) V E host
  · intro x _
    exact (Nat.add_le_add_right (BKWSectionSeven.degree_le_max G x) 2).trans (hv x)
  · intro y hy
    have py : s y=true := (mem_filter.mp (mem_filter.mp hy).1).2
    have d := degree_le_opposite G hs s bp y
    simp only [py,Bool.not_true,width] at d
    have := BKWSectionSeven.degree_le_max G y
    have := hv y
    omega
  · intro y hy out
    have easy : ¬maxDegree G+2≤2*(star G y).card := fun h => out (mem_filter.mpr ⟨hy,h⟩)
    have := neighbor_degree G univ y
    have := hv y
    omega
  · exact fun i => (max_le (BKWSectionSeven.degree_le_max G _) (BKWSectionSeven.degree_le_max G _)).trans (he i)

theorem threshold (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (room : 2*w≤maxDegree G+2+k) (depth : 2*k≤w)
    (few : 2*w*maxDegree G<2^(w-2*k)*(maxDegree G+2)) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply local_lists G hs s bp width room
  apply BKWWidthDeficit.sufficient (by decide) depth
  have bound := volume G s bp
  rw [width] at bound
  exact lt_of_mul_lt_mul_right (bound.trans_lt few) (Nat.zero_le _)

theorem twice_le (w : ℕ) : 2*w≤2^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos w
    omega

theorem boundary (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=w) (room : 2*w≤maxDegree G+2) :
    mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  apply threshold (k:=0) G hs s bp width room (by omega)
  simp only [Nat.mul_zero,Nat.sub_zero]
  have step := Nat.mul_le_mul_right (maxDegree G) (twice_le w)
  rw [Nat.mul_add]
  have := Nat.two_pow_pos w
  omega

end MathPapers.Combinatorics.BKWWidthThreshold
