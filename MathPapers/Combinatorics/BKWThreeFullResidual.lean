import MathPapers.Combinatorics.BKWThreeFullTriple

namespace MathPapers.Combinatorics.BKWThreeFullResidual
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

open BKWThreeFullPairs BKWThreeFullGrid BKWThreeFullTriple

theorem row_degree (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈unsat G s) (v) (hv' : v∈(shoreSet s false).erase x) :
    2≤(nbr G (hard G s) v).card := by
  classical
  have room := standard G s V hv
  have size : ((shoreSet s false).erase v).card=3 := by
    rw [card_erase_of_mem (mem_erase.mp hv').2,width]
  obtain ⟨A,left,right⟩ := BKWThreeBankResidual.hits_of_extra _ _ (residual G V w) size num
    (two G s V room w) x (.inl (mem_erase.mpr ⟨(mem_erase.mp hv').1.symm,(mem_sdiff.mp hx).1⟩)) (loose G s V hv w x hx)
  let f (y) := if hy : y∈hard G s then (right y hy).choose else 0
  have pick (y) (hy : y∈hard G s) : f y∈paletteAt G V w y ∧ f y∉A := by
    simpa [f,hy,paletteAt] using (right y hy).choose_spec
  obtain ⟨u,hu,block⟩ := blocker G s bp V E room bad w ok f (fun y hy => (pick y hy).1)
  have eq : u=v := by
    by_contra ne
    obtain ⟨c,hc,inside⟩ := left u (mem_erase.mpr ⟨ne,hu⟩)
    obtain ⟨y,hy,e⟩ := mem_image.mp (block hc)
    exact (pick y (mem_filter.mp hy).1).2 (e.symm ▸ inside)
  subst u
  have cap := (card_le_card block).trans card_image_le
  exact (two G s V room w v).trans cap

theorem no_pair (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (x) (hx : x∈unsat G s)
    (u) (hu : u∈(shoreSet s false).erase x) (big : 3≤(paletteAt G V w u).card)
    (v) (hv' : v∈hard G s) : (paletteAt G V w v).card≤2 := by
  let R := paletteAt G V w
  have sub : tightRows (shoreSet s false) R⊆((shoreSet s false).erase x).erase u := by
    intro i hi
    obtain ⟨mem,few⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem⟩⟩
    · rintro rfl
      exact (by omega : ¬3≤2) (big.trans few)
    · rintro rfl
      exact (by omega : ¬3≤2) ((loose G s V hv w i hx).trans few)
  have size := card_le_card sub
  rw [card_erase_of_mem hu,card_erase_of_mem (mem_sdiff.mp hx).1,width] at size
  obtain ⟨y,z,t,c,shape,ty,tz,yz,cy,cz⟩ := BKWThreeFullTriple.triple G s bp V E hv bad width num x hx w ok
  have ready := two G s V (standard G s V hv) w
  have no := BKWThreeFullTriple.obstruction G s bp V E hv bad w ok y z t shape ty tz yz
  obtain ⟨a,b,d⟩ := collision _ R _ _ _ width (fun i _ => ready i) size
    (ready y) (ready z) (ready t) no c cy cz
  rw [shape] at hv'
  simp only [mem_insert,mem_singleton] at hv'
  rcases hv' with rfl|rfl|rfl
  · exact d.le
  · exact a.le
  · exact b.le

theorem no_cols (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (w) (ok : coloring G E w) (y) (hy : y∈hard G s) (big : 3≤(paletteAt G V w y).card)
    (v) (hv' : v∈(hard G s).erase y) : (paletteAt G V w v).card≤2 := by
  by_contra! h
  have size : (((hard G s).erase y).erase v).card=1 := by
    rw [card_erase_of_mem hv',card_erase_of_mem hy,num]
  obtain ⟨a,eq⟩ := card_eq_one.mp size
  have ha := mem_of_mem_erase (mem_of_mem_erase (show a∈((hard G s).erase y).erase v by simp [eq]))
  have room := standard G s V hv
  apply bad
  refine BKWFourBankPair.finish G s bp V E room w ok
    (BKWTenFourOne.pad s width _ a (by rw [card_erase_of_mem ha,num]) _ (two G s V room w) ?_)
  intro i hi
  by_cases iy : i=y
  · subst i; exact big
  by_cases iv : i=v
  · subst i; exact h
  have mem : i∈((hard G s).erase y).erase v := mem_erase.mpr
    ⟨iv,mem_erase.mpr ⟨iy,mem_of_mem_erase hi⟩⟩
  rw [eq] at mem
  exact False.elim ((mem_erase.mp hi).1 (mem_singleton.mp mem))

end MathPapers.Combinatorics.BKWThreeFullResidual
