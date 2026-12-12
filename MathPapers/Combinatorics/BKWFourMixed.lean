import MathPapers.Combinatorics.BKWFourMixedCluster

namespace MathPapers.Combinatorics.BKWFourMixed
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
open BKWFourMixedCluster
theorem no_easy (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (easy : (nbr G (hard G s) x).card≤2 ∨ (star G x).card+4≤(V.get x).toFinset.card) : False := by
  by_cases high : 3≤maxDegree G
  · have small := dropped G s bp V E hv bad width num x hx easy
    have room := standard G s V hv
    have fixed (v) (h : v∈(shoreSet s false).erase x ∨ v∈hard G s) :=
      BKWFourBankPair.forced G s bp V E room he v (fun w hw => small w hw v h)
    have large (u) (hu : u∈(shoreSet s false).erase x) (y) (hy : y∈nbr G (hard G s) u) :
        maxDegree G+1≤((V.get u).toFinset ∩ (V.get y).toFinset).card := by
      obtain ⟨ym,edge⟩ := mem_filter.mp hy
      obtain ⟨i,a,b⟩ : ∃ i, incident G u i ∧ incident G y i := by
        obtain ⟨i,h|h⟩ := edge
        · exact ⟨i,.inl h.1.symm,.inr h.2.symm⟩
        · exact ⟨i,.inr h.2.symm,.inl h.1.symm⟩
      have le : (star G y).card≤endpointMax G i := by
        unfold endpointMax
        rcases b with h|h
        · rw [h]; exact le_max_left ..
        · rw [h]; exact le_max_right ..
      have yt : y∈tight G s V := (all_tight G s bp V E hv he bad width num x hx) ▸ ym
      rw [(saturated G s V room y yt).1] at le
      exact (Nat.add_le_add_right le 1).trans ((he i).trans (card_le_card
        (subset_inter ((fixed u (.inl hu)).2 i a) ((fixed y (.inr ym)).2 i b))))
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<((shoreSet s false).erase x).card by
      rw [card_erase_of_mem (mem_sdiff.mp hx).1,width]; decide)
    apply common_of_close G s bp V E hv he bad width num x hx high u hu
    intro v h
    let H := hard G s
    have low := BKWFourMixedSlack.unused G s bp V E hv he bad width num x hx easy
    have := low u hu
    have := low v h
    have sub : nbr G H u ∪ nbr G H v⊆H := union_subset (filter_subset _ _) (filter_subset _ _)
    have cap : (nbr G H u ∪ nbr G H v).card≤3 := (card_le_card sub).trans num.le
    have eq := card_union_add_card_inter (nbr G H u) (nbr G H v)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<(nbr G H u ∩ nbr G H v).card by unfold H at cap eq ⊢; omega)
    obtain ⟨a,b⟩ := mem_inter.mp hy
    exact close_pair _ _ _ (large u hu y a) (large v h y b)
      (fixed u (.inl hu)).1 (fixed y (.inr (mem_filter.mp a).1)).1
  · have shape : BKWTwoBank.shape G s := fun y _ => .inl
      (((neighbor_degree G univ y).trans (degree_le_max G y)).trans (by omega))
    obtain ⟨t,_,ok⟩ := BKWTwoBank.solve_correct G s bp shape V E hv he
    exact bad ⟨t,ok⟩

theorem profile (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s) :
    hard G s=tight G s V ∧ (star G x).card+1=maxDegree G ∧
    (V.get x).toFinset.card=maxDegree G+2 ∧ nbr G (hard G s) x=hard G s := by
  have out := no_easy G s bp V E hv he bad width num x hx
  have one : ¬(nbr G (hard G s) x).card≤2 := fun h => out (.inl h)
  have two : ¬(star G x).card+4≤(V.get x).toFinset.card := fun h => out (.inr h)
  have := hv x
  have := degree_le_max G x
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
  have ne : (star G x).card≠maxDegree G := fun h => miss (mem_filter.mpr ⟨mem,h⟩)
  exact ⟨all_tight G s bp V E hv he bad width num x hx,by omega,by omega,
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (slack : (∃ t∈hard G s, (star G t).card+3≤(V.get t).toFinset.card) ∨
      (nbr G (hard G s) x).card≤2 ∨ (star G x).card+4≤(V.get x).toFinset.card) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  rcases slack with ⟨t,ht,large⟩|h
  · have eq := all_tight G s bp V E hv he bad width num x hx
    have := (mem_filter.mp (show t∈tight G s V from eq ▸ ht)).2
    omega
  · exact no_easy G s bp V E hv he bad width num x hx h

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈unsat G s)
    (slack : (∃ t∈hard G s, (star G t).card<maxDegree G) ∨
      (nbr G (hard G s) x).card≤2 ∨ (star G x).card+2≤maxDegree G) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  apply local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num x hx
  rcases slack with ⟨t,ht,h⟩|h|h
  · exact .inl ⟨t,ht,by have := hv t; omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (by have := hv x; omega))

end MathPapers.Combinatorics.BKWFourMixed
