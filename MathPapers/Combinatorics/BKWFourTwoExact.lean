import MathPapers.Combinatorics.BKWFourTwoTriple

namespace MathPapers.Combinatorics.BKWFourTwoExact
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
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
theorem exact_rows (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card=2) (w) (ok : coloring G E w) :
    (∀ y∈hard G s, (paletteAt G V w y).card=2) ∧
    ∀ x∈unsat G s, nbr G (hard G s) x=hard G s ∧ (paletteAt G V w x).card=3 := by
  obtain ⟨y,z,t,c,shape,ty,tz,yz,cy,cz,ct⟩ :=
    configuration G s bp V E hv bad width num sat w ok
  obtain ⟨size,all⟩ := all_rows G s bp V E hv bad sat w ok y z t c shape ty tz cy cz ct
  let L := paletteAt G V w
  have rest (i) : ((L i).erase c).Nonempty := by
    have := two G s V (standard G s V hv) w i
    have := pred_card_le_card_erase (s:=paletteAt G V w i) (a:=c)
    unfold L
    exact card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := rest y
  obtain ⟨b,hb⟩ := rest z
  have applyRow := every G s bp V E hv bad width num sat w ok y z t c shape ty tz yz ct all
  have h := applyRow a b ha hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(unsat G s).card by rw [count G s width sat]; decide)
  obtain ⟨d,hd,eq⟩ := (h.2.2 x hx).2
  have left : L y⊆{c,a} := by
    intro u hu
    by_cases same : u=c
    · exact mem_insert.mpr (.inl same)
    have alt := applyRow u b (mem_erase.mpr ⟨same,hu⟩) hb
    obtain ⟨_,_,p⟩ := (alt.2.2 x hx).2
    have mem : u∈paletteAt G V w x := by rw [p]; simp
    rw [eq] at mem
    have ne := (alt.2.1 d hd).1.symm
    simp only [mem_insert,mem_singleton,ne,alt.1,false_or,or_false] at mem
    exact mem_insert.mpr (.inr (mem_singleton.mpr mem))
  have right : L z⊆{c,b} := by
    intro u hu
    by_cases same : u=c
    · exact mem_insert.mpr (.inl same)
    have alt := applyRow a u ha (mem_erase.mpr ⟨same,hu⟩)
    obtain ⟨_,_,p⟩ := (alt.2.2 x hx).2
    have mem : u∈paletteAt G V w x := by rw [p]; simp
    rw [eq] at mem
    have ne := (alt.2.1 d hd).2.symm
    simp only [mem_insert,mem_singleton,ne,Ne.symm alt.1,false_or] at mem
    exact mem_insert.mpr (.inr (mem_singleton.mpr mem))
  constructor
  · intro j hj
    rw [shape] at hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact size
    · exact le_antisymm ((card_le_card left).trans Finset.card_le_two) (two G s V (standard G s V hv) w _)
    · exact le_antisymm ((card_le_card right).trans Finset.card_le_two) (two G s V (standard G s V hv) w _)
  · intro r hr
    obtain ⟨adj,d',_,eq'⟩ := h.2.2 r hr
    refine ⟨adj,le_antisymm ?_ (loose G s V hv w r hr)⟩
    rw [eq']
    exact (card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_two 1)

theorem row_fixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x) (hx : x∈unsat G s)
    (always : ∀ w, coloring G E w → (paletteAt G V w x).card=3) :
    (V.get x).toFinset.card=maxDegree G+2 ∧
      ∀ e, incident G x e → (E.get e).toFinset⊆(V.get x).toFinset := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hx
  have ne : (star G x).card≠maxDegree G := fun h => out (mem_filter.mpr ⟨mem,h⟩)
  have := degree_le_max G x
  have := hv x
  constructor
  · obtain ⟨w,ok,_⟩ := BKWFourBankPair.avoid G s bp E he 0
    have := residual_count G V w x
    have eq := always w ok
    unfold paletteAt at eq
    omega
  · intro e inc c hc
    obtain ⟨w,ok,eq⟩ := BKWThreeBankForce.force G s bp E he e c (List.mem_toFinset.mp hc)
    by_contra miss
    have usedC : c∈used G w x := mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,inc⟩,eq⟩
    have cap : (used G w x).card≤(star G x).card := card_image_le
    have cover : (V.get x).toFinset⊆paletteAt G V w x ∪ (used G w x).erase c := by
      intro a ha
      by_cases h : a∈used G w x
      · exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩)
      · exact mem_union_left _ (List.mem_toFinset.mpr ((residual_mem G V w x a).mpr ⟨List.mem_toFinset.mp ha,h⟩))
    have rem := (card_le_card cover).trans (card_union_le _ _)
    rw [always w ok,card_erase_of_mem usedC] at rem
    have pos := card_pos.mpr (show (used G w x).Nonempty from ⟨c,usedC⟩)
    omega

end MathPapers.Combinatorics.BKWFourTwoExact
