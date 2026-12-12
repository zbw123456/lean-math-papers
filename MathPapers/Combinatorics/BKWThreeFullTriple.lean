import MathPapers.Combinatorics.BKWThreeFullGrid

namespace MathPapers.Combinatorics.BKWThreeFullTriple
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

open BKWThreeFullPairs

theorem residual_overlap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (xm : x∈unsat G s) (w) (ok : coloring G E w) :
    ∃ y∈hard G s, ∃ z∈hard G s, y≠z ∧ ∃ c, c∈paletteAt G V w y ∧ c∈paletteAt G V w z := by
  by_contra! h
  have dis (y) (hy : y∈hard G s) (z) (hz : z∈hard G s) (ne : y≠z) :
      Disjoint (paletteAt G V w y) (paletteAt G V w z) := disjoint_left.mpr
    (fun c cy cz => h y hy z hz ne c cy cz)
  have hx := (mem_sdiff.mp xm).1
  let X := shoreSet s false
  let Y := hard G s
  let u := X.equivFin.trans (finCongr width)
  let v := Y.equivFin.trans (finCongr num)
  let idx (y) := if h : y∈Y then v ⟨y,h⟩ else 0
  let L (i) := paletteAt G V w (v.symm i).val
  let R (j) := paletteAt G V w (u.symm j).val
  let D (j) := (nbr G Y (u.symm j).val).image idx
  have sep (i j) (ne : i≠j) : Disjoint (L i) (L j) := by
    have d := dis _ (v.symm i).property _ (v.symm j).property
      (fun h => ne (v.symm.injective (Subtype.ext h)))
    exact d
  have no (f : Fin 3 → ℕ) (mem : ∀ i, f i∈L i) : ∃ j, R j⊆(D j).image f := by
    have available (y) (hy : y∈Y) : (f ∘ idx) y∈paletteAt G V w y := by
      simpa [idx,hy,L] using mem (v ⟨y,hy⟩)
    obtain ⟨a,ha,block⟩ := blocker G s bp V E (standard G s V hv) bad w ok (f ∘ idx) available
    exact ⟨u ⟨a,ha⟩,by simpa [R,D,Y,image_image,Function.comp_def] using block⟩
  have r := BKWFourDisjointPacking.rigid L R D (fun _ => two G s V (standard G s V hv) w _)
    (fun _ => two G s V (standard G s V hv) w _) sep no (u ⟨x,hx⟩)
  have size : (paletteAt G V w x).card=2 := by simpa [R] using r.1
  have := loose G s V hv w x xm
  omega

theorem triple (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (x) (xm : x∈unsat G s) (w) (ok : coloring G E w) :
    ∃ y z t c, hard G s={t,y,z} ∧ t≠y ∧ t≠z ∧ y≠z ∧ c∈paletteAt G V w y ∧ c∈paletteAt G V w z := by
  obtain ⟨y,hy,z,hz,ne,c,cy,cz⟩ := residual_overlap G s bp V E hv bad width num x xm w ok
  have inc : ({y,z} : Finset (Fin n))⊆hard G s := by
    intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
  have size : (hard G s \ {y,z}).card=1 := by rw [card_sdiff inc,num]; simp [ne]
  obtain ⟨t,eq⟩ := card_eq_one.mp size
  have shape : hard G s={t,y,z} := by rw [insert_eq t,←eq,sdiff_union_of_subset inc]
  have no := (mem_sdiff.mp (show t∈hard G s \ {y,z} by simp [eq])).2
  simp at no
  exact ⟨y,z,t,c,shape,no.1,no.2,ne,cy,cz⟩

theorem obstruction (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)

    (w) (ok : coloring G E w) (y z t) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z) (yz : y≠z) :
    blocks (shoreSet s false) (paletteAt G V w)
      (paletteAt G V w y) (paletteAt G V w z) (paletteAt G V w t) := by
  intro a ha b hb d hd
  let f (i) := if i=y then a else if i=z then b else d
  have pick (i) (hi : i∈hard G s) : f i∈paletteAt G V w i := by
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h <;> subst i
    · simpa [f,ty,tz] using hd
    · simpa [f] using ha
    · simpa [f,yz.symm] using hb
  obtain ⟨i,hi,sub⟩ := blocker G s bp V E (standard G s V hv) bad w ok f pick
  refine ⟨i,hi,fun c hc => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hc)
  unfold f
  split_ifs <;> simp

end MathPapers.Combinatorics.BKWThreeFullTriple
