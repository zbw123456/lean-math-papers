import MathPapers.Combinatorics.BKWMixedTenCommon

namespace MathPapers.Combinatorics.BKWMixedTenPrepare
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}
open BKWBalancedOrder BKWMixedHoldArm BKWMixedTenShape
open BKWMixedTenBank BKWMixedTenTriple BKWMixedTenLeg BKWMixedTenAssign
  BKWMixedChainRoom BKWMixedCubePalette BKWSevenBatch
open BKWMixedTenMiddle
variable {L : Item n m → List ℕ} {v : Table n m ℕ} {U V : Finset ℕ} {c : Fin m → ℕ}
open BKWMixedTenPlan
open BKWMixedTenFree BKWMixedThetaGuard
open BKWMixedTenPalette BKWMixedThetaShared

theorem ready (g : Cubic h i) (s : Supply L) :
    ∃ t, valid G L (base h) t ∧ Robust h i (fun k => (free G L (base h) t k).toFinset) ∧
      Correct h (fun a => (free G L (base h) t (.inl a)).toFinset) := by
  obtain ⟨v,p,U,V,c,old⟩ := BKWMixedTenPlan.initial h i L s
  have plan : Plan h i L v := by
    by_cases q : linked G (z h i) (w h i)
    · exact BKWMixedTenCommon.plan g q s v
    exact BKWMixedTenGap.plan g q s old
  obtain ⟨W,Y,l,leg,P,⟨C,memC,diffC⟩,ok⟩ := plan
  obtain ⟨t,a,b,keep⟩ := BKWMixedTenPlan.change p leg
  obtain ⟨left,right⟩ := BKWMixedHoldPalette.preserved h i L leg.1 t b
  refine ⟨t,a,?_,C,?_,diffC⟩
  · intro r w
    dsimp only
    rw [unchanged h L t i (show Sum.inl (x i) ∈ cluster G (x i) (y i) by simp [cluster]),
      unchanged h L t i (show Sum.inl (y i) ∈ cluster G (x i) (y i) by simp [cluster])]
    obtain ⟨p,hp,q,hq,k⟩ := BKWMixedCubePair.actual _ _ _ _ (s.1 _) (s.1 _)
      leg.1.1 leg.1.2.1 leg.1.2.2.2.2.1 r w
    exact ⟨p,left hp,q,right hq,k⟩
  intro u hu
  obtain ⟨mem,miss⟩ := ok u hu _ (memC u hu)
  unfold avail at mem
  rw [free_set] at mem
  dsimp only
  rw [free_set]
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp mem).1,?_⟩
  intro hit
  obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hit
  obtain ⟨o,q⟩ := mem_filter.mp hj
  by_cases arm : j ∈ arms h i
  · obtain ⟨k,rfl,_⟩ := BKWMixedTightRoom.old h o
    rw [b k arm] at hc
    exact miss k ⟨hu,q,(fixed_rows h i).mp arm⟩ (by simpa using hc)
  have incl : j ∈ inner h i := mem_sdiff.mpr ⟨o,arm⟩
  rw [keep j incl] at hc
  exact (mem_sdiff.mp mem).2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨incl,q⟩,hc⟩)

end MathPapers.Combinatorics.BKWMixedTenPrepare
