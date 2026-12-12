import MathPapers.Combinatorics.BKWFourBankBarrier

namespace MathPapers.Combinatorics.BKWFourBank
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankCases BKWFourBankGap BKWFourBankBarrier

def full (G : Multi n m) (s : Fin n → Bool) :=
  (hard G s).filter fun y => (star G y).card=maxDegree G

def shape (G : Multi n m) (s : Fin n → Bool) :=
  (hard G s).card≤2 ∨ (full G s).card≤allowance G s ∨ BKWTwoBank.shape G s

theorem profile (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t) :
    ¬shape G s ∧ (hard G s).card≤5 ∧
    (allowance G s+1)*maxDegree G≤(constrained G s V E).card ∧
    ∃ Y : Nodes n, Y⊆tight G s V ∧ Y.card≤4 ∧
      (Y.biUnion (exits G V E)).card+allowance G s<Y.card := by
  have room : budget G s V := ⟨fun x _ => (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x),
    fun y _ => hv y⟩
  obtain ⟨Y,subY,short⟩ := deficiency G s bp width V E room he bad
  have subF : Y⊆full G s := fun y hy => mem_filter.mpr
    ⟨(mem_filter.mp (subY hy)).1,(saturated G s V room y (subY hy)).1⟩
  refine ⟨?_,?_,lower G s bp width V E room he bad,Y,subY,
    (card_le_card subY).trans (BKWFourBankLists.cap G s bp width V room),short⟩
  · rintro (few|little|two)
    · exact bad (low G s bp width V E hv he few)
    · have := (card_le_card subF).trans little
      omega
    · obtain ⟨z,_,ok⟩ := BKWTwoBank.solve_correct G s bp two V E hv he
      exact bad ⟨z,ok⟩
  · by_contra! h
    obtain ⟨d,_,deg⟩ := BKWFourBankVolume.six G s bp width h
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<Y.card)
    obtain ⟨mem,sat⟩ := mem_filter.mp (subF hy)
    have := deg y mem
    omega

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (ok : (shoreSet s false).card≤3 ∨ shape G s ∨
      (constrained G s V E).card<(allowance G s+1)*maxDegree G ∨
      gap G V E (tight G s V) (allowance G s)) : ∃ t, totalLegal G V E t := by
  by_cases small : (shoreSet s false).card≤3
  · exact BKWThreeBank.directed G s bp small V E hv he
  have eq : (shoreSet s false).card=4 := by omega
  by_contra bad
  obtain ⟨out,_,bound,_⟩ := profile G s bp eq V E hv he bad
  rcases ok with a|b|c|d
  · contradiction
  · contradiction
  · exact (not_lt_of_ge bound) c
  · exact bad (by_gap G s bp eq V E
      ⟨fun x _ => (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x),fun y _ => hv y⟩ he d)

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card≤4) (ok : (shoreSet s false).card≤3 ∨ shape G s) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  fun V E hv he => local_lists G s bp width V E hv (fun i =>
    (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 1).trans (he i))
    (ok.imp_right Or.inl)

theorem unsaturated (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (none : full G s=∅)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i≤(E.get i).toFinset.card) :
    ∃ t, totalLegal G V E t := by
  apply no_tight G s bp width V E hv he
  have sub : tight G s V⊆full G s := fun y hy => mem_filter.mpr
    ⟨(mem_filter.mp hy).1,(saturated G s V hv y hy).1⟩
  exact subset_empty.mp (none ▸ sub)

end MathPapers.Combinatorics.BKWFourBank
