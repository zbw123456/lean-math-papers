import MathPapers.Combinatorics.BKWElevenCubicHard
import MathPapers.Combinatorics.BKWElevenCubicRestore

/-! The retained graph has five rows, three columns, and the original
degree at every column. Its row degrees may be zero. -/
namespace MathPapers.Combinatorics.BKWElevenCubicThree
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWCoreSets BKWCoreInduced BKWRectangleSubgraphs
open BKWNineRestriction BKWBalancedOrder BKWTwoHighShore BKWCoreCircuits
open BKWElevenCubicProfile BKWElevenCubicCounts
variable {n m : ℕ}

theorem image (G : Multi n m) (s : Fin n → Bool) (b : Bool) :
    (shoreSet (s ∘ embed (keep G s)) b).map (embed (keep G s)) =
      if b then hard G s else shoreSet s false := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    have mem := member (keep G s) i
    have eq : s (embed (keep G s) i)=b := (mem_filter.mp hi).2
    cases b
    · exact mem_filter.mpr ⟨mem_univ _,eq⟩
    · exact (mem_union.mp mem).resolve_left (fun bad => (by decide : true≠false) (eq.symm.trans (mem_filter.mp bad).2))
  · intro hx
    have pair : x∈keep G s ∧ s x=b := by
      cases b
      · exact ⟨mem_union_left _ hx,(mem_filter.mp hx).2⟩
      · exact ⟨mem_union_right _ hx,(mem_filter.mp (mem_filter.mp hx).1).2⟩
    exact mem_map.mpr ⟨index _ x pair.1,mem_filter.mpr ⟨mem_univ _,by simpa using pair.2⟩,embed_index ..⟩

theorem three (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (width : (shoreSet s false).card=5) (many : (hard G s).card=3) :
    mixedChoosable G 5 4 := by
  let S := keep G s
  let H := induced G S
  let t := s ∘ embed S
  have bi : twoColor H univ t := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  apply BKWElevenCubicRestore.reduce G s bp cap
  apply BKWElevenCubicHard.hard H (BKWCubicSmallOrder.induced_simple G S hs) t bi
  · simpa only [←image G s false,card_map] using (show (if false then hard G s else shoreSet s false).card=5 from width)
  · have h := congrArg Finset.card (image G s true)
    rw [card_map] at h
    exact h.trans many
  · intro y hy
    have right : s (embed S y)=true := (mem_filter.mp hy).2
    have hit : embed S y∈hard G s := by
      have h : embed S y∈(shoreSet t true).map (embed S) := mem_map.mpr ⟨y,hy,rfl⟩
      rw [show (shoreSet t true).map (embed S)=hard G s from image G s true] at h
      exact h
    have lo := (mem_filter.mp hit).2
    have hi := (BKWSectionSeven.degree_le_max G (embed S y)).trans cap
    have eq := BKWElevenCubicCounts.split G S y
    rw [right_zero G s bp (member S y) right] at eq
    unfold H
    omega

theorem at_most_three (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (width : (shoreSet s false).card=5) (few : (hard G s).card≤3) :
    mixedChoosable G 5 4 := by
  by_cases eq : (hard G s).card=3
  · exact three G hs s bp cap width eq
  intro V E hv he
  exact BKWTwoHighShore.mixed G s bp (fun x => (BKWSectionSeven.degree_le_max G x).trans cap)
    (by omega) V E hv (fun e => (by decide : 3≤4).trans (he e))

end MathPapers.Combinatorics.BKWElevenCubicThree
