import MathPapers.Combinatorics.BKWFourBankPair

namespace MathPapers.Combinatorics.BKWFourBankCases
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall

theorem no_tight (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i≤(E.get i).toFinset.card)
    (none : tight G s V=∅) : ∃ t, totalLegal G V E t := by
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ he
  exact separated G s bp width V E hv w hw (by simp [none])

theorem matched (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (cover : hall G V E (tight G s V)) : ∃ t, totalLegal G V E t := by
  obtain ⟨w,ok,more⟩ := escape G s bp V E he (tight G s V)
    ((filter_subset _ _).trans (filter_subset _ _)) (fun y _ => base G s V hv y) cover
  exact separated G s bp width V E hv w ok more

theorem one_free (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (a) (few : ((hard G s).erase a).card≤2) (cover : hall G V E ((tight G s V).erase a)) :
    ∃ t, totalLegal G V E t := by
  obtain ⟨w,ok,more⟩ := escape G s bp V E he ((tight G s V).erase a)
    ((erase_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _)))
    (fun y _ => base G s V hv y) cover
  apply BKWFourBankPair.finish G s bp V E hv w ok
  apply BKWTenFourOne.pad s width _ a few
  · intro x
    have := (base G s V hv x).trans (residual_count G V w x)
    omega
  · intro y hy
    obtain ⟨ne,inside⟩ := mem_erase.mp hy
    by_cases h : y∈tight G s V
    · exact more y (mem_erase.mpr ⟨ne,h⟩)
    · exact slack G s V w y inside h

theorem trivial (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (T : Nodes n) (eq : T=∅) :
    hall G V E T := by
  intro S
  have bound := card_le_univ S
  rw [Fintype.card_coe] at bound
  exact bound.trans ((show T.card=0 by simp [eq]).le.trans (Nat.zero_le _))

theorem low (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card) (few : (hard G s).card≤2) :
    ∃ t, totalLegal G V E t := by
  by_cases shape : BKWTwoBank.shape G s
  · obtain ⟨z,_,ok⟩ := BKWTwoBank.solve_correct G s bp shape V E hv he
    exact ⟨z,ok⟩
  have room : budget G s V := ⟨fun x _ => (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x),
    fun y _ => hv y⟩
  unfold BKWTwoBank.shape at shape
  push_neg at shape
  obtain ⟨y,hy,three,hi⟩ := shape
  have h : y∈hard G s := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,by omega⟩
  by_cases small : (hard G s).card≤1
  · apply one_free G s bp width V E room he y ((card_le_card (erase_subset ..)).trans (by omega))
    apply trivial
    apply subset_empty.mp
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact (ne (card_le_one.mp small z (mem_filter.mp mem).1 y h)).elim
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((hard G s).erase y).card=1 by
    rw [card_erase_of_mem h]; omega)
  have both : hard G s={y,z} := by rw [←hz,insert_erase h]
  have zmem : z∈hard G s := by simp [both]
  obtain ⟨zh,zn⟩ := mem_filter.mp zmem
  have zs := BKWThreeBankVolume.sub G s bp z (mem_filter.mp zh).2
  have ys := BKWThreeBankVolume.sub G s bp y hy
  have big := (card_le_card (union_subset ys zs)).trans width.le
  have eq := card_union_add_card_inter (nbr G univ y) (nbr G univ z)
  have := degree_le_max G z
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(nbr G univ y ∩ nbr G univ z).card)
  obtain ⟨xy,xz⟩ := mem_inter.mp hx
  exact BKWFourBankPair.pair G s bp width y z both x (ys xy)
    (mem_filter.mp xy).2 (mem_filter.mp xz).2 V E room he

end MathPapers.Combinatorics.BKWFourBankCases
