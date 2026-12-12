import MathPapers.Combinatorics.BKWFullContactShared

namespace MathPapers.Combinatorics.BKWFullContact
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
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWTripleContactEmbed BKWTripleContactTwin BKWContactStarTree BKWContactStarFault
open BKWFullContactSingle
open BKWFullContactDisjoint
open BKWFullContactReserve
open BKWFullContactShared

theorem adjacent (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (r) (hr : r∈shoreSet s false) (y) (hy : y∈hard G s) :
    linked G r y := by
  by_contra miss
  obtain ⟨x,hx,⟨v,mv,fault⟩,group⟩ := clustered G s bp V E hv he bad width num y hy r hr miss
  have high := BKWSparseTailSmall.degree G s bp V E hv he bad width num
  have two' := BKWContactStarSplit.many G s bp y hy
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<((nbr G (shoreSet s false) y).erase x).card by
    have := pred_card_le_card_erase (s:=nbr G (shoreSet s false) y) (a:=x); omega)
  obtain ⟨ux,mem⟩ := mem_erase.mp hu
  obtain ⟨uh,link⟩ := mem_filter.mp mem
  have hu' := mem_erase.mpr ⟨ux,uh⟩
  obtain ⟨f,uf,yf⟩ : ∃ f, incident G u f ∧ incident G y f := by
    obtain ⟨e,h|h⟩ := link
    · exact ⟨e,.inr h.2.symm,.inl h.1.symm⟩
    · exact ⟨e,.inl h.1.symm,.inr h.2.symm⟩
  have available := prepare G s bp V E hv he bad width num y hy r hr miss x hx v mv fault u hu' y
    (mem_erase.mpr ⟨(mem_erase.mp mv).1.symm,hy⟩) f uf yf
  obtain ⟨sat,sz,sub⟩ := BKWContactStarFault.vertex G V E hv he u f uf
    (fun c hc => by obtain ⟨w,eq,cap,_⟩ := available c hc; exact ⟨w,eq,cap⟩)
  have cost : (star G u).card≤endpointMax G f := by
    unfold endpointMax
    rcases uf with p|p
    · rw [p]; exact le_max_left ..
    · rw [p]; exact le_max_right ..
  have gap : ((V.get u).toFinset \ (E.get f).toFinset).card≤1 := by
    rw [card_sdiff sub,sz]
    have := he f
    omega
  obtain ⟨c,hc,rows,cols⟩ := gather ((shoreSet s false).erase x) ((hard G s).erase y) V u hu'
    (by rw [card_erase_of_mem hx,width]) (by rw [card_erase_of_mem hy,num]) (E.get f).toFinset
    (by omega) gap group
  have cx := BKWFullContactReserve.required G s bp V E hv he bad width y hy x hx u hu' f uf yf c hc cols
  apply bad
  refine BKWThreeBankCommon.common G s bp V E hv he c ?_
  intro i hi
  apply List.mem_toFinset.mp
  by_cases same : i=x
  · subst i; exact cx
  exact rows i (mem_erase.mpr ⟨same,hi⟩)

theorem twelve (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    (∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card)=12 := by
  have all (x) (hx : x∈shoreSet s false) : nbr G (hard G s) x=hard G s :=
    filter_eq_self.mpr fun y hy => BKWFullContact.adjacent G s bp V E hv he bad width num x hx y hy
  calc
    _ = ∑ _ ∈ shoreSet s false, 3 := sum_congr rfl fun x hx => by rw [all x hx,num]
    _ = _ := by simp [width]

def incomplete (G : Multi n m) (s : Fin n → Bool) :=
  (∃ x∈shoreSet s false, ∃ y∈hard G s, ¬linked G x y) ∨
    (∑ x ∈ shoreSet s false, (nbr G (hard G s) x).card)≤11

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : incomplete G s) : ∃ t, totalLegal G V E t := by
  by_contra bad
  rcases h with ⟨x,hx,y,hy,no⟩|q
  · exact no (BKWFullContact.adjacent G s bp V E hv he bad width num x hx y hy)
  have := twelve G s bp V E hv he bad width num
  omega

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (h : incomplete G s) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact BKWFullContact.local_lists G s bp V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    width num h

end MathPapers.Combinatorics.BKWFullContact
