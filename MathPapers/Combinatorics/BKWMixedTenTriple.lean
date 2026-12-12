import MathPapers.Combinatorics.BKWMixedTenSize

namespace MathPapers.Combinatorics.BKWMixedTenTriple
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

open BKWMixedTenBank BKWMixedTenHoles BKWMixedTenSize

structure Row (S : Nodes n) (p q r : Fin n) : Prop where
  eq : S = {p,q,r}
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r

theorem row_mem {S : Nodes n} {p q r} (t : Row S p q r) : p ∈ S ∧ q ∈ S ∧ r ∈ S := by
  simp [t.eq]

theorem complete {S : Nodes n} (sz : S.card = 3) {p q} (a : p ∈ S) (c : q ∈ S) (d : p ≠ q) :
    ∃ r, Row S p q r := by
  have m : q ∈ S.erase p := mem_erase.mpr ⟨d.symm,c⟩
  obtain ⟨r,k⟩ := card_eq_one.mp (show ((S.erase p).erase q).card = 1 by
    rw [card_erase_of_mem m,card_erase_of_mem a,sz])
  have u : r ∈ (S.erase p).erase q := by rw [k]; simp
  obtain ⟨e,j⟩ := mem_erase.mp u
  refine ⟨r,?_,d,(mem_erase.mp j).1.symm,e.symm⟩
  have h := insert_erase m
  rw [k] at h
  exact (insert_erase a).symm.trans (congrArg (insert p) h.symm)

theorem one {S : Nodes n} (sz : S.card = 3) {p} (a : p ∈ S) :
    ∃ q r, Row S p q r := by
  obtain ⟨q,r,d,k⟩ := card_eq_two.mp (show (S.erase p).card = 2 by rw [card_erase_of_mem a,sz])
  have qin : q ∈ S.erase p := by simp [k]
  exact ⟨q,complete sz a (mem_of_mem_erase qin) (mem_erase.mp qin).1.symm⟩

theorem adjacent (g : Cubic h i) (edge : linked G (z h i) (w h i)) :
    ∃ p q r u v w, Row (bank h false) p q r ∧ Row (bank h true) u v w ∧
      p ∈ ports h i false ∧ u ∈ ports h i true ∧ ¬ linked G p u := by
  obtain ⟨l,_⟩ := sizes g
  rw [if_pos edge] at l
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (ports h i false).card by omega)
  obtain ⟨u,hu,miss⟩ := hole g hp
  obtain ⟨q,r,left⟩ := one (width g false) (mem_filter.mp hp).1
  obtain ⟨v,w,right⟩ := one (width g true) (mem_filter.mp hu).1
  exact ⟨p,q,r,u,v,w,left,right,hp,hu,miss⟩

theorem gap (g : Cubic h i) (no : ¬ linked G (z h i) (w h i)) :
    ∃ p q r u v w, Row (bank h false) p q r ∧ Row (bank h true) u v w ∧
      p ∈ ports h i false ∧ q ∈ ports h i false ∧ u ∈ ports h i true ∧ v ∈ ports h i true ∧
      ¬ linked G p u ∧ ¬ linked G q v := by
  obtain ⟨l,_⟩ := sizes g
  rw [if_neg no] at l
  obtain ⟨p,q,d,k⟩ := card_eq_two.mp l
  have hp : p ∈ ports h i false := by simp [k]
  have hq : q ∈ ports h i false := by simp [k]
  obtain ⟨u,hu,x⟩ := hole g hp
  obtain ⟨v,hv,y⟩ := hole g hq
  obtain ⟨r,left⟩ := complete (width g false) (mem_filter.mp hp).1 (mem_filter.mp hq).1 d
  obtain ⟨w,right⟩ := complete (width g true) (mem_filter.mp hu).1 (mem_filter.mp hv).1
    (distinct g hp hq hu d x y)
  exact ⟨p,q,r,u,v,w,left,right,hp,hq,hu,hv,x,y⟩

end MathPapers.Combinatorics.BKWMixedTenTriple
