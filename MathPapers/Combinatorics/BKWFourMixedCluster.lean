import MathPapers.Combinatorics.BKWFourMixedSlack

namespace MathPapers.Combinatorics.BKWFourMixedCluster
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
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
theorem no_common (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s) (c) (hits : ∀ u∈(shoreSet s false).erase x, c∈(V.get u).toFinset) :
    False := by
  have absent : c∉(V.get x).toFinset := by
    intro h
    apply bad
    apply BKWThreeBankCommon.common G s bp V E hv he c
    intro u hu
    apply List.mem_toFinset.mp
    by_cases ne : u=x
    · exact ne.symm ▸ h
    · exact hits u (mem_erase.mpr ⟨ne,hu⟩)
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  have b := reverse_bound G s bp V E hv bad w ok c avoid x absent
    (fun u hu ne => hits u (mem_erase.mpr ⟨ne,hu⟩))
  obtain ⟨mem,out⟩ := mem_sdiff.mp hx
  have ne : (star G x).card≠maxDegree G := fun h => out (mem_filter.mpr ⟨mem,h⟩)
  have := degree_le_max G x
  have := hv x
  have eq : ((tight G s V).filter fun y => c∈(V.get y).toFinset)=hard G s :=
    eq_of_subset_of_card_le ((filter_subset _ _).trans (filter_subset _ _)) (by omega)
  exact bad (BKWFourDisjointShared.common G s bp V E hv he c
    (fun y hy => (mem_filter.mp (show y∈(tight G s V).filter fun v => c∈(V.get v).toFinset from
      eq.symm ▸ hy)).2))

theorem common_of_close (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s) (high : 3≤maxDegree G)
    (u) (hu : u∈(shoreSet s false).erase x)
    (close : ∀ v∈(shoreSet s false).erase x, ((V.get u).toFinset \ (V.get v).toFinset).card≤2) :
    False := by
  let X := (shoreSet s false).erase x
  let P := (V.get u).toFinset
  let gap (v) := P \ (V.get v).toFinset
  have size : X.card=3 := by unfold X; rw [card_erase_of_mem (mem_sdiff.mp hx).1,width]
  have cap : ((X.erase u).biUnion gap).card≤4 := calc
    _ ≤ ∑ v ∈ X.erase u, (gap v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X.erase u, 2 := sum_le_sum (fun v h => close v (mem_erase.mp h).2)
    _ = _ := by simp [card_erase_of_mem (show u∈X from hu),size]
  obtain ⟨c,hc,out⟩ := exists_mem_not_mem_of_card_lt_card
    (by have := hv u; unfold P; omega : ((X.erase u).biUnion gap).card<P.card)
  apply no_common G s bp V E hv he bad num x hx c
  intro v hv'
  by_cases ne : v=u
  · subst v; exact hc
  by_contra miss
  exact out (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,hv'⟩,mem_sdiff.mpr ⟨hc,miss⟩⟩)

theorem close_pair (A B P : Finset ℕ) {d : ℕ}
    (la : d+1≤(A ∩ P).card) (lb : d+1≤(B ∩ P).card)
    (sa : A.card≤d+2) (sp : P.card≤d+2) : (A \ B).card≤2 := by
  have sub : A \ B⊆(A \ P) ∪ (P \ B) := by
    intro c hc
    obtain ⟨h,no⟩ := mem_sdiff.mp hc
    by_cases p : c∈P
    · exact mem_union_right _ (mem_sdiff.mpr ⟨p,no⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,p⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter A P
  have h := card_sdiff_add_card_inter P B
  rw [inter_comm] at lb
  omega

end MathPapers.Combinatorics.BKWFourMixedCluster
