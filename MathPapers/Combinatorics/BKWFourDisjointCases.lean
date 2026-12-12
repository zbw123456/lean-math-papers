import MathPapers.Combinatorics.BKWFourDisjointWide

namespace MathPapers.Combinatorics.BKWFourDisjointCases
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
def small (G : Multi n m) (s : Fin n → Bool) :=
  (saturatedRows G s).card≤1 ∨ ∃ t∈hard G s, (star G t).card+2≤maxDegree G

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (ok : small G s ∨ apart G s V ∨ (∃ t∈hard G s, (star G t).card+4≤(V.get t).toFinset.card) ∨
      ∃ c, ∀ y∈hard G s, c∈(V.get y).toFinset) : ∃ t, totalLegal G V E t := by
  rcases ok with (a|⟨t,ht,le⟩)|b|⟨t,ht,le⟩|⟨c,all⟩
  · exact few_rows G s bp V E hv he width num a
  · exact wide G s bp V E hv he width num t ht (by have := hv t; omega)
  · exact BKWFourDisjoint.local_lists G s bp width num V E hv he b
  · exact wide G s bp V E hv he width num t ht le
  · exact common G s bp V E hv he c all

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (ok : small G s) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  fun V E hv he => local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num (.inl ok)

theorem obstruction (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    2≤(saturatedRows G s).card ∧ 2≤(tight G s V).card ∧
    (∀ y∈hard G s, (V.get y).toFinset.card≤(star G y).card+3) ∧
    ∃ z∈hard G s, ∃ c, (∀ y∈hard G s, y≠z → c∈(V.get y).toFinset) ∧
      c∉(V.get z).toFinset ∧ 2≤(active G s V z c).card ∧ (active G s V z c).card≤3 ∧
      (V.get z).toFinset.card≤(star G z).card+(active G s V z c).card ∧
      ((star G z).card<maxDegree G →
        (star G z).card+1=maxDegree G ∧ saturatedRows G s=shoreSet s false ∧
        (hard G s).erase z⊆tight G s V) := by
  obtain ⟨z,hz,c,shared⟩ := witness G s bp V E hv he bad width num
  obtain ⟨Y,sub,miss⟩ := deficiency G s bp width V E (standard G s V hv) he bad
  rw [allowance,if_pos num.le] at miss
  refine ⟨?_,(show 2≤Y.card by omega).trans (card_le_card sub),?_,
    z,hz,c,shared,shared_bounds G s bp V E hv he bad width num z hz c shared⟩
  · by_contra! h
    exact bad (few_rows G s bp V E hv he width num (by omega))
  · intro y hy
    by_contra! h
    exact bad (wide G s bp V E hv he width num y hy h)

end MathPapers.Combinatorics.BKWFourDisjointCases
