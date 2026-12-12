import MathPapers.Combinatorics.BKWMixedTenGap

namespace MathPapers.Combinatorics.BKWMixedTenCommon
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

theorem unused {t : Bool} {p q r} (row : Row (bank h t) p q r)
    (a : p ∈ ports h i t) (cnt : (ports h i t).card = 1) :
    q ∉ ports h i t ∧ r ∉ ports h i t :=
  ⟨fun b => row.pq (card_le_one.mp cnt.le _ a _ b),fun b => row.pr (card_le_one.mp cnt.le _ a _ b)⟩

theorem plan (g : Cubic h i) (link : linked G (z h i) (w h i))
    (s : Supply L) (v : Table n m ℕ) : Plan h i L v := by
  obtain ⟨p,q,r,u,y',t,l,rw',hp,hu,pu⟩ := BKWMixedTenTriple.adjacent g link
  obtain ⟨k,hk,pk⟩ := BKWMixedTenLeg.left g hp
  obtain ⟨j,hj,uj⟩ := BKWMixedTenLeg.right g hu
  obtain ⟨o,co⟩ := BKWMixedTenLeg.crossing h i link
  have kj := leg_ne g pk uj (fun eq => pu (by
    have a := (mem_filter.mp (row_mem l).1).2
    have b := (mem_filter.mp (row_mem rw').1).2
    rw [eq,b] at a
    contradiction))
  have ko : k ≠ o := fun z => cross_miss g co pk.1 (z ▸ pk.2.1)
  have jo : j ≠ o := fun z => cross_miss g co uj.1 (z ▸ uj.2.1)
  obtain ⟨lp,rp⟩ := BKWMixedTenSize.sizes g
  rw [if_pos link] at lp rp
  obtain ⟨mq,mr⟩ := unused l hp lp
  obtain ⟨my,mt⟩ := unused rw' hu rp
  obtain ⟨sp,sk⟩ := BKWMixedTenFree.room g pk s v
  obtain ⟨su,sj⟩ := BKWMixedTenFree.room g uj s v
  have low := BKWMixedTenFree.two h i s v
  obtain ⟨a,ha,d,hd,guard,cp,mp,cu,mu,pa,ud,
    ⟨cy,iy,ct,it,cq,iq,cr,ir,qy,qt,ry,rt,py,pt,uq,ur⟩⟩ :=
    BKWMixedThetaCommon.solve (low y') (low t) (low q) (low r) sp su sk sj
      (s.1 (x i)) (s.1 (y i)) (s.2 (e h i)) (s.2 (f h i)) (shared co s v)
  obtain ⟨U',V',c',legal,ca,cd⟩ := BKWMixedTenRepaint.common hk hj co kj ko jo ha hd guard
  refine ⟨U',V',c',legal,works h i L v c' ?_⟩
  apply BKWMixedTenAssign.colors l rw' pu (a:=cp) (b':=cq) (c:=cr) (d:=cu) (e:=cy) (f:=ct)
    _ _ _ _ _ _ py pt uq.symm (fun _ => qy) qt ur.symm ry rt
  · rw [BKWMixedTenFree.erase g pk,ca]; exact mem_erase.mpr ⟨pa,mp⟩
  · rw [away g (row_mem l).2.1 mq]; exact iq
  · rw [away g (row_mem l).2.2 mr]; exact ir
  · rw [BKWMixedTenFree.erase g uj,cd]; exact mem_erase.mpr ⟨ud,mu⟩
  · rw [away g (row_mem rw').2.1 my]; exact iy
  rw [away g (row_mem rw').2.2 mt]; exact it

end MathPapers.Combinatorics.BKWMixedTenCommon
