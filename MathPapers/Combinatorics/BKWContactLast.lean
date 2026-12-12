import MathPapers.Combinatorics.BKWSparseTail

namespace MathPapers.Combinatorics.BKWContactLast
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

theorem must_block (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (w) (f : Fin n → ℕ) (u) (block : paletteAt G V w u⊆(nbr G (hard G s) u).image f) :
    2≤(nbr G (hard G s) u).card :=
  (two G s V (standard G s V hv) w u).trans ((card_le_card block).trans card_image_le)

theorem no_extra (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) (w) (ok : coloring G E w)
    (t) (ht : t∈(shoreSet s false).erase x ∨ t∈hard G s) : (paletteAt G V w t).card≤2 := by
  by_contra! h
  classical
  have size : ((shoreSet s false).erase x).card=3 := by rw [card_erase_of_mem hx,width]
  have room := standard G s V hv
  obtain ⟨A,left,right⟩ := BKWThreeBankResidual.hits_of_extra _ _ (residual G V w) size num
    (two G s V room w) t ht h
  let f (y) := if hy : y∈hard G s then (right y hy).choose else 0
  have pick (y) (hy : y∈hard G s) : f y∈paletteAt G V w y ∧ f y∉A := by
    simpa [f,hy,paletteAt] using (right y hy).choose_spec
  obtain ⟨u,hu,block⟩ := blocker G s bp V E room bad w ok f (fun y hy => (pick y hy).1)
  have size' := must_block G s V hv w f u block
  have ne : u≠x := fun e => by subst u; omega
  obtain ⟨c,hc,inside⟩ := left u (mem_erase.mpr ⟨ne,hu⟩)
  obtain ⟨y,hy,e⟩ := mem_image.mp (block hc)
  exact (pick y (mem_filter.mp hy).1).2 (e.symm ▸ inside)

theorem no_second (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (hx : x∈shoreSet s false) (low : (nbr G (hard G s) x).card≤1) (w) (ok : coloring G E w)
    (v) (hv' : v∈(shoreSet s false).erase x) : 2≤(nbr G (hard G s) v).card := by
  classical
  have size : ((shoreSet s false).erase x).card=3 := by rw [card_erase_of_mem hx,width]
  have room := standard G s V hv
  let Z : Input n ℕ := Vector.ofFn fun i => if i=v then [0,1,2] else (residual G V w).get i
  have off (i) (ne : i≠v) : (Z.get i).toFinset=paletteAt G V w i := by
    simp [Z,Vector.get,ne,paletteAt]
  have large : 3≤(Z.get v).toFinset.card := by simp [Z,Vector.get]
  have base (i) : 2≤(Z.get i).toFinset.card := by
    by_cases ne : i=v
    · subst i; omega
    rw [off i ne]
    exact two G s V room w i
  obtain ⟨A,left,right⟩ := BKWThreeBankResidual.hits_of_extra _ _ Z size num base v (.inl hv') large
  let f (y) := if hy : y∈hard G s then (right y hy).choose else 0
  have pick (y) (hy : y∈hard G s) : f y∈paletteAt G V w y ∧ f y∉A := by
    have ne : y≠v := by
      intro eq
      subst y
      have st := (mem_filter.mp (mem_filter.mp hy).1).2
      have := (mem_filter.mp (mem_of_mem_erase hv')).2
      rw [st] at this; contradiction
    rw [←off y ne]
    simpa [f,hy] using (right y hy).choose_spec
  obtain ⟨u,hu,block⟩ := blocker G s bp V E room bad w ok f (fun y hy => (pick y hy).1)
  have size' := must_block G s V hv w f u block
  by_cases same : u=v
  · exact same ▸ size'
  have ne : u≠x := fun e => by subst u; omega
  obtain ⟨c,hc,inside⟩ := left u (mem_erase.mpr ⟨ne,hu⟩)
  rw [off u same] at hc
  obtain ⟨y,hy,e⟩ := mem_image.mp (block hc)
  exact False.elim ((pick y (mem_filter.mp hy).1).2 (e.symm ▸ inside))

end MathPapers.Combinatorics.BKWContactLast
