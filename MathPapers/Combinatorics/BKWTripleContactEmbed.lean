import MathPapers.Combinatorics.BKWTripleContactTwo

namespace MathPapers.Combinatorics.BKWTripleContactEmbed
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs
open BKWTripleContactSlots
open BKWTripleContactOverlap
open BKWTripleContactCross
open BKWTripleContactRows
open BKWTripleContactFlags
open BKWTripleContactColumn BKWThreeFullGrid
open BKWTripleContactTwo
open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual

def completeRows (G : Multi n m) (s : Fin n → Bool) :=
  (shoreSet s false).filter fun x => nbr G (hard G s) x=hard G s

theorem member (G : Multi n m) (s : Fin n → Bool) (x y z t)
    (hx : x∈shoreSet s false) (shape : hard G s={y,z,t}) (full : allThree G y z t x) :
    x∈completeRows G s := by
  refine mem_filter.mpr ⟨hx,Subset.antisymm (filter_subset _ _) ?_⟩
  intro i hi
  refine mem_filter.mpr ⟨hi,?_⟩
  rw [shape] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e
  · rw [e]; exact full.1
  · rw [e]; exact full.2.1
  · rw [e]; exact full.2.2

theorem grid (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (w) (ok : coloring G E w)
    (y z t) (shape : hard G s={y,z,t}) (yz : y≠z) (yt : y≠t) (zt : z≠t) :
    flagged G y z t (shoreSet s false) (paletteAt G V w) (paletteAt G V w y)
      (paletteAt G V w z) (paletteAt G V w t) := by
  intro a ma b mb c mc
  let f (i) := if i=y then a else if i=z then b else c
  have pick (i) (hi : i∈hard G s) : f i∈paletteAt G V w i := by
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with e|e|e <;> subst i
    · simpa [f] using ma
    · simpa [f,yz.symm] using mb
    · simpa [f,yt.symm,zt.symm] using mc
  obtain ⟨u,hu,block⟩ := blocker G s bp V E (standard G s V hv) bad w ok f pick
  have hit (d) (hd : d∈paletteAt G V w u) :
      (d=a ∧ linked G u y) ∨ (d=b ∧ linked G u z) ∨ (d=c ∧ linked G u t) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (block hd)
    obtain ⟨mem,link⟩ := mem_filter.mp hi
    rw [shape] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with e|e|e <;> subst i
    · exact .inl ⟨by simp [f],link⟩
    · exact .inr (.inl ⟨by simp [f,yz.symm],link⟩)
    · exact .inr (.inr ⟨by simp [f,yt.symm,zt.symm],link⟩)
  refine ⟨u,hu,?_,hit⟩
  intro d hd
  rcases hit d hd with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp

theorem labels (H : Nodes n) (num : H.card=3) (y) (hy : y∈H) :
    ∃ z t, H={y,z,t} ∧ y≠z ∧ y≠t ∧ z≠t := by
  obtain ⟨z,t,zt,eq⟩ := card_eq_two.mp (show (H.erase y).card=2 by rw [card_erase_of_mem hy,num])
  exact ⟨z,t,by rw [←eq,insert_erase hy],(mem_erase.mp (show z∈H.erase y by simp [eq])).1.symm,
    (mem_erase.mp (show t∈H.erase y by simp [eq])).1.symm,zt⟩

end MathPapers.Combinatorics.BKWTripleContactEmbed
