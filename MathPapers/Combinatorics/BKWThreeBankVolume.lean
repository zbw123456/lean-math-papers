import MathPapers.Combinatorics.BKWThreeBankSplit
import MathPapers.Combinatorics.BKWCubicShores
import MathPapers.Combinatorics.BKWHardShore
import MathPapers.Combinatorics.BKWTwoBank

namespace MathPapers.Combinatorics.BKWThreeBankVolume
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def hard (G : Multi n m) (s : Fin n → Bool) :=
  (shoreSet s true).filter (fun y => maxDegree G+2≤(star G y).card+(nbr G univ y).card)

theorem sub (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (y) (hy : s y=true) : nbr G univ y ⊆ shoreSet s false := by
  intro x hx
  have ne := bp y (mem_univ _) x (mem_univ _) (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by cases h : s x with
    | false => rfl
    | true => exact (ne (hy.trans h.symm)).elim⟩

theorem load (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=3) (high : 3≤maxDegree G) (y) (hy : y∈hard G s) :
    max 3 (maxDegree G-1)≤(star G y).card := by
  obtain ⟨h,c⟩ := mem_filter.mp hy
  have d := degree_le_max G y
  have nd := neighbor_degree G univ y
  have b := (card_le_card (sub G s bp y (mem_filter.mp h).2)).trans width.le
  omega

theorem several (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=3) (high : 3≤maxDegree G)
    (many : 4≤(hard G s).card) :
    (hard G s).card=4 ∧ ∀ y∈hard G s, (star G y).card<maxDegree G := by
  let k := max 3 (maxDegree G-1)
  have cap : (∑ y ∈ hard G s, (star G y).card)≤3*maxDegree G := by
    calc
      _ ≤ ∑ y ∈ shoreSet s true, (star G y).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ x ∈ shoreSet s false, (star G x).card :=
        (BKWCubicShores.shore_degree_sum G s bp true).trans (BKWCubicShores.shore_degree_sum G s bp false).symm
      _ ≤ ∑ _ ∈ shoreSet s false, maxDegree G := sum_le_sum (fun x _ => degree_le_max G x)
      _ = _ := by simp [width]
  have low (T : Nodes n) (hT : T⊆hard G s) : T.card*k≤∑ y ∈ T, (star G y).card := by
    simpa using sum_le_sum (s:=T) (fun y hy => show k≤(star G y).card from load G s bp width high y (hT hy))
  have four := (Nat.mul_le_mul_right k many).trans ((low _ (Subset.refl _)).trans cap)
  have d : maxDegree G=4 := by unfold k at four; omega
  have eq : k=3 := by simp [k,d]
  have b := (low _ (Subset.refl _)).trans cap
  rw [eq] at b
  refine ⟨by omega,fun y hy => ?_⟩
  have rest := low _ (erase_subset y (hard G s))
  rw [eq,card_erase_of_mem hy] at rest
  rw [←add_sum_erase _ (fun y => (star G y).card) hy] at cap
  omega

end MathPapers.Combinatorics.BKWThreeBankVolume
