import MathPapers.Combinatorics.BKWFourDisjointOpposite

namespace MathPapers.Combinatorics.BKWFourDisjointProfile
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
def saturatedRows (G : Multi n m) (s : Fin n → Bool) :=
  (shoreSet s false).filter fun x => (star G x).card=maxDegree G

theorem three_active (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (z : Fin n) (hz : z∈hard G s) (c) (shared : ∀ y∈hard G s, y≠z → c∈(V.get y).toFinset)
    (three : (active G s V z c).card=3) :
    saturatedRows G s=shoreSet s false ∧ (hard G s).erase z⊆tight G s V := by
  let A := active G s V z c
  let X := shoreSet s false
  let T := (tight G s V).filter fun y => c∈(V.get y).toFinset
  have sub : A⊆X := filter_subset _ _
  have small : (X \ A).card=1 := by rw [card_sdiff sub]; unfold X A; omega
  obtain ⟨r,rr⟩ := card_eq_one.mp small
  have hits (x) (hx : x∈X) (ne : x≠r) : x∈A := by
    by_contra no
    exact ne (mem_singleton.mp (rr ▸ mem_sdiff.mpr ⟨hx,no⟩))
  have miss : c∉(V.get r).toFinset := by
    intro h
    apply bad
    apply BKWThreeBankCommon.common G s bp V E hv he c
    intro x hx
    apply List.mem_toFinset.mp
    by_cases ne : x=r
    · exact ne.symm ▸ h
    · exact (mem_filter.mp (hits x hx ne)).2.2.2.1
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  have b : (V.get r).toFinset.card≤(star G r).card+T.card :=
    reverse_bound G s bp V E hv bad w ok c avoid r miss
      (fun x hx ne => (mem_filter.mp (hits x hx ne)).2.2.2.1)
  have no : c∉(V.get z).toFinset := by
    intro inside
    exact bad (common G s bp V E hv he c
      (fun y hy => if h : y=z then h.symm ▸ inside else shared y hy h))
  have inc : T⊆(hard G s).erase z := by
    intro y hy
    obtain ⟨a,p⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => no (eq ▸ p),(mem_filter.mp a).1⟩
  have count : ((hard G s).erase z).card=2 := by rw [card_erase_of_mem hz,num]
  have := card_le_card inc
  have := hv r
  have := degree_le_max G r
  constructor
  · apply eq_of_subset_of_card_le (filter_subset _ _)
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_cases ne : x=r
    · subst x; omega
    · exact (mem_filter.mp (hits x hx ne)).2.1
  · rw [←eq_of_subset_of_card_le inc (by omega)]
    exact filter_subset _ _

theorem shared_bounds (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (z : Fin n) (hz : z∈hard G s) (c) (shared : ∀ y∈hard G s, y≠z → c∈(V.get y).toFinset) :
    c∉(V.get z).toFinset ∧ 2≤(active G s V z c).card ∧ (active G s V z c).card≤3 ∧
    (V.get z).toFinset.card≤(star G z).card+(active G s V z c).card ∧
    ((star G z).card<maxDegree G →
      (star G z).card+1=maxDegree G ∧ saturatedRows G s=shoreSet s false ∧
      (hard G s).erase z⊆tight G s V) := by
  have no : c∉(V.get z).toFinset := by
    intro inside
    exact bad (common G s bp V E hv he c
      (fun y hy => if h : y=z then h.symm ▸ inside else shared y hy h))
  have b := bound G s bp V E hv he bad z hz c shared
  have u := upper G s bp V E hv he bad width z c
  have := hv z
  have := degree_le_max G z
  exact ⟨no,by omega,u,b,fun _ => ⟨by omega,three_active G s bp V E hv he bad width num z hz c shared
    (by omega)⟩⟩

theorem witness (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) :
    ∃ z∈hard G s, ∃ c, ∀ y∈hard G s, y≠z → c∈(V.get y).toFinset := by
  by_contra none
  apply bad
  apply BKWFourDisjoint.local_lists G s bp width num V E hv he
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro c hc hd
  apply none
  have inc : ({x,y} : Finset (Fin n))⊆hard G s := by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
  have size : (hard G s \ {x,y}).card=1 := by rw [card_sdiff inc,num]; simp [ne]
  obtain ⟨z,eq⟩ := card_eq_one.mp size
  refine ⟨z,(mem_sdiff.mp (show z∈hard G s \ {x,y} by simp [eq])).1,c,fun t ht tz => ?_⟩
  have h : t∈({x,y} : Finset (Fin n)) := by
    by_contra miss
    exact tz (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨ht,miss⟩))
  rcases mem_insert.mp h with rfl|e
  · exact hc
  · exact (mem_singleton.mp e).symm ▸ hd

theorem few_rows (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)

    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (few : (saturatedRows G s).card≤1) : ∃ t, totalLegal G V E t := by
  by_contra bad
  obtain ⟨z,hz,c,shared⟩ := witness G s bp V E hv he bad width num
  have sub : active G s V z c⊆saturatedRows G s := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have := (shared_bounds G s bp V E hv he bad width num z hz c shared).2.1.trans
    ((card_le_card sub).trans few)
  omega

end MathPapers.Combinatorics.BKWFourDisjointProfile
