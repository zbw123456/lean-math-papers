import MathPapers.Combinatorics.BKWFourBankMatch

namespace MathPapers.Combinatorics.BKWFourBankVolume
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume

theorem mass (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) :
    (∑ y ∈ hard G s, (star G y).card)≤4*maxDegree G := by
  calc
    _ ≤ ∑ y ∈ shoreSet s true, (star G y).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ x ∈ shoreSet s false, (star G x).card :=
      (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
    _ ≤ ∑ _ ∈ shoreSet s false, maxDegree G := sum_le_sum (fun x _ => degree_le_max G x)
    _ = _ := by simp [width]

theorem load (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (y) (hy : y∈hard G s) :
    max ((maxDegree G+3)/2) (maxDegree G-2)≤(star G y).card := by
  obtain ⟨h,c⟩ := mem_filter.mp hy
  have nd := neighbor_degree G univ y
  have b := (card_le_card (BKWThreeBankVolume.sub G s bp y (mem_filter.mp h).2)).trans width.le
  omega

theorem six (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (many : 6≤(hard G s).card) :
    maxDegree G=6 ∧ (hard G s).card=6 ∧ ∀ y∈hard G s, (star G y).card=4 := by
  let k := max ((maxDegree G+3)/2) (maxDegree G-2)
  have cap := mass G s bp width
  have low (T : Nodes n) (hT : T⊆hard G s) : T.card*k≤∑ y ∈ T, (star G y).card := by
    simpa using sum_le_sum (s:=T) (fun y hy => show k≤(star G y).card from load G s bp width y (hT hy))
  have b := (low _ (Subset.refl _)).trans cap
  have lim := (Nat.mul_le_mul_right k many).trans b
  have d : maxDegree G=6 := by unfold k at lim; omega
  have eq : k=4 := by simp [k,d]
  rw [eq] at b
  refine ⟨d,by omega,fun y hy => ?_⟩
  have rest := low _ (erase_subset y (hard G s))
  rw [eq,card_erase_of_mem hy] at rest
  rw [←add_sum_erase _ (fun y => (star G y).card) hy] at cap
  have lower : k≤(star G y).card := load G s bp width y hy
  omega

theorem exact_degree (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (H : Nodes n) (subH : H⊆hard G s)
    (sat : ∀ y∈H, (star G y).card=maxDegree G) : H.card≤4 := by
  by_cases empty : H=∅
  · simp [empty]
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
  have pos : 0<maxDegree G := by
    have := load G s bp width y (subH hy)
    have := sat y hy
    omega
  apply le_of_mul_le_mul_right _ pos
  calc
    H.card*maxDegree G = ∑ _ ∈ H, maxDegree G := by simp
    _ = ∑ z ∈ H, (star G z).card := sum_congr rfl fun z hz => (sat _ hz).symm
    _ ≤ ∑ z ∈ hard G s, (star G z).card := sum_le_sum_of_subset subH
    _ ≤ 4*maxDegree G := mass G s bp width

end MathPapers.Combinatorics.BKWFourBankVolume
