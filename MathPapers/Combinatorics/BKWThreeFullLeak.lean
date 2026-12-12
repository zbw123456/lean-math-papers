import MathPapers.Combinatorics.BKWThreeFullForce

namespace MathPapers.Combinatorics.BKWThreeFullLeak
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

open BKWThreeFullResidual
open BKWThreeFullForce

theorem unique (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (y) (hy : y∈hard G s)
    (w) (ok : coloring G E w) (e) (xe : incident G x e) (ye : incident G y e)
    (miss : w.get e∉(V.get x).toFinset ∩ (V.get y).toFinset)
    (i) (hi : i∈(shoreSet s false).erase x ∨ i∈(hard G s).erase y) :
    (paletteAt G V w i).card≤2 := by
  by_contra! h
  apply miss
  refine mem_inter.mpr ⟨?_,?_⟩
  · refine Classical.byContradiction fun out => ?_
    have d := (BKWFourMixed.profile G s bp V E hv he bad width num x hx).2.1
    have four := extra_four G V w x e xe out (by have := hv x; omega)
    have three := (pinned G s bp V E hv bad width num w ok x hx i
      (hi.imp_right mem_of_mem_erase) h).1
    unfold paletteAt at three
    omega
  · refine Classical.byContradiction fun out => ?_
    have big := BKWFourBankHall.extra G V w y e ye out (by
      have := hv y; have := degree_le_max G y; omega)
    rcases hi with hu|hv'
    · exact (by omega : ¬3≤2) (big.trans (no_pair G s bp V E hv bad width num w ok x hx i hu h y hy))
    · exact (by omega : ¬3≤2) ((show 3≤_ from h).trans (no_cols G s bp V E hv bad width num w ok y hy big i hv'))

theorem wall (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3) (x) (hx : x∈unsat G s)
    (y) (hy : y∈hard G s)
    (leak : leaks G V E x y) (u) (hu : u∈(shoreSet s false).erase x) :
    (V.get u).toFinset.card≤maxDegree G+2 ∧
    ∀ v∈(hard G s).erase y, ¬leaks G V E u v := by
  obtain ⟨e,xe,ye,c,ce,miss⟩ := leak
  constructor
  · obtain ⟨w,ok,eq⟩ := BKWThreeBankForce.force G s bp E he e c ce
    have cap := unique G s bp V E hv he bad width num x hx y hy w ok e xe ye (by rw [eq]; exact miss) u (.inl hu)
    have := residual_count G V w u
    have := degree_le_max G u
    unfold paletteAt at cap
    omega
  intro v hv' h
  obtain ⟨f,uf,vf,d,df,miss'⟩ := h
  obtain ⟨w,ok,ec,fd⟩ := duo G s bp E he x u y v
    (mem_filter.mp (mem_sdiff.mp hx).1).2 (mem_filter.mp (mem_erase.mp hu).2).2
    (mem_filter.mp (mem_filter.mp hy).1).2 (mem_filter.mp (mem_filter.mp (mem_erase.mp hv').2).1).2
    (mem_erase.mp hu).1 (mem_erase.mp hv').1 e f xe ye uf vf c d ce df
  have cap := unique G s bp V E hv he bad width num x hx y hy w ok e xe ye (by rw [ec]; exact miss)
  have pick (i) (hi : i∈(shoreSet s false).erase x ∨ i∈(hard G s).erase y)
      (inc : incident G i f) : d∈(V.get i).toFinset := by
    by_contra out
    have big := BKWFourBankHall.extra G V w i f inc (by rw [fd]; exact out)
      (by have := degree_le_max G i; have := hv i; omega)
    exact (by omega : ¬3≤2) (big.trans (cap i hi))
  exact miss' (mem_inter.mpr ⟨pick u (.inl hu) uf,pick v (.inr hv') vf⟩)

end MathPapers.Combinatorics.BKWThreeFullLeak
