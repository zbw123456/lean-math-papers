import MathPapers.Combinatorics.BKWMixedTenRepaint

namespace MathPapers.Combinatorics.BKWMixedTenGap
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
    (a : p ∈ ports h i t) (b : q ∈ ports h i t) (cnt : (ports h i t).card = 2) :
    r ∉ ports h i t := by
  have eq := BKWMixedTenLeg.cover cnt a b row.pq
  simp [eq,row.pr.symm,row.qr.symm]

theorem plan (g : Cubic h i) (no : ¬ linked G (z h i) (w h i))
    (s : Supply L) (ok : Legal h i L v U V c) : Plan h i L v := by
  obtain ⟨p,q,r,u,y,t,l,rw',hp,hq,hu,hy,pu,qy⟩ := BKWMixedTenTriple.gap g no
  obtain ⟨k,hk,pk⟩ := BKWMixedTenLeg.left g hp
  obtain ⟨j,hj,qj⟩ := BKWMixedTenLeg.left g hq
  obtain ⟨o,ho,uo⟩ := BKWMixedTenLeg.right g hu
  obtain ⟨b,hb,yb⟩ := BKWMixedTenLeg.right g hy
  have kj := leg_ne g pk qj l.pq
  have d : c k ≠ c j := fun z => kj (ok.1.2.2.2.2.2.1.1 hk hj z)
  have sizeY : 3 ≤ (pal L (.inl (BKWMixedPackPair.y i)) \ V).card := by
    have := card_le_card_sdiff_add_card (s:=pal L (.inl (BKWMixedPackPair.y i))) (t:=V)
    have : 5 ≤ (pal L (.inl (BKWMixedPackPair.y i))).card := s.1 _
    have := ok.1.2.1
    omega
  obtain ⟨lp,rp⟩ := BKWMixedTenSize.sizes g
  rw [if_neg no] at lp rp
  have mr := unused l hp hq lp
  have mt := unused rw' hu hy rp
  have op := BKWMixedTenFree.room g pk s v
  have oq := BKWMixedTenFree.room g qj s v
  have ou := BKWMixedTenFree.room g uo s v
  have oy := BKWMixedTenFree.room g yb s v
  have cm : c k ∈ edge h i L v k := ok.2 _ ((fixed_rows h i).mpr (.inl hk))
  have cn : c j ∈ edge h i L v j := ok.2 _ ((fixed_rows h i).mpr (.inl hj))
  obtain ⟨a,ha,f,hf,af,guard,good⟩ := BKWMixedThetaSolve.solve
    (BKWMixedTenFree.two h i s v t) (BKWMixedTenFree.two h i s v r)
    op.1 (BKWMixedThetaSolve.size oy.1 (c b)) oq.1 (BKWMixedThetaSolve.size ou.1 (c o))
    (s.1 (x i)) sizeY (s.2 (e h i)) op.2 oq.2 cm cn d (BKWMixedTenPalette.safe ok hk hj)
  obtain ⟨U',c',legal,ca,cf,same⟩ := BKWMixedTenRepaint.gap ok no hk hj kj ha hf af guard
  obtain ⟨ct,ht,cr,hr,tr,⟨cp,hp',pt,cy,hy',yr,py⟩,⟨cq,hq',qt,cu,hu',ur,qu⟩⟩ := good
  refine ⟨U',V,c',legal,works h i L v c' ?_⟩
  apply BKWMixedTenAssign.colors l rw' pu (a:=cp) (b':=cq) (c:=cr) (d:=cu) (e:=cy) (f:=ct)
    _ _ _ _ _ _ py pt qu (fun z => (qy z).elim) qt ur.symm yr.symm tr.symm
  · rw [BKWMixedTenFree.erase g pk,ca]; exact hp'
  · rw [BKWMixedTenFree.erase g qj,cf]; exact hq'
  · rw [away g (row_mem l).2.2 mr]; exact hr
  · rw [BKWMixedTenFree.erase g uo,same o ho]; exact hu'
  · rw [BKWMixedTenFree.erase g yb,same b hb]; exact hy'
  rw [away g (row_mem rw').2.2 mt]; exact ht

end MathPapers.Combinatorics.BKWMixedTenGap
