import MathPapers.Combinatorics.BKWFourDisjointCases

namespace MathPapers.Combinatorics.BKWFourTwoOverlap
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
def unsat (G : Multi n m) (s : Fin n → Bool) := shoreSet s false \ saturatedRows G s

theorem count (G : Multi n m) (s : Fin n → Bool) (width : (shoreSet s false).card=4)
    (sat : (saturatedRows G s).card=2) : (unsat G s).card=2 := by
  rw [unsat,card_sdiff (show saturatedRows G s⊆shoreSet s false from filter_subset _ _),width,sat]

theorem loose (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (w : Vector ℕ m) (x) (hx : x∈unsat G s) : 3≤(paletteAt G V w x).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  have ne : (star G x).card≠maxDegree G := fun h => b (mem_filter.mpr ⟨a,h⟩)
  have := degree_le_max G x
  have := (hv x).trans (residual_count G V w x)
  unfold paletteAt
  omega

theorem overlap (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card=2) (w) (ok : coloring G E w) :
    ∃ y∈hard G s, ∃ z∈hard G s, y≠z ∧ ∃ c, c∈paletteAt G V w y ∧ c∈paletteAt G V w z := by
  by_contra! h
  have dis (y) (hy : y∈hard G s) (z) (hz : z∈hard G s) (ne : y≠z) :
      Disjoint (paletteAt G V w y) (paletteAt G V w z) := disjoint_left.mpr
    (fun c cy cz => h y hy z hz ne c cy cz)
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<(unsat G s).card by rw [count G s width sat]; decide)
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

theorem configuration (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card=2) (w) (ok : coloring G E w) :
    ∃ y z t c, hard G s={t,y,z} ∧ t≠y ∧ t≠z ∧ y≠z ∧ c∈paletteAt G V w y ∧
      c∈paletteAt G V w z ∧ c∉paletteAt G V w t := by
  obtain ⟨y,hy,z,hz,ne,c,cy,cz⟩ := overlap G s bp V E hv bad width num sat w ok
  have inc : ({y,z} : Finset (Fin n))⊆hard G s := by
    intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
  have size : (hard G s \ {y,z}).card=1 := by rw [card_sdiff inc,num]; simp [ne]
  obtain ⟨t,eq⟩ := card_eq_one.mp size
  have shape : hard G s={t,y,z} := by rw [insert_eq t,←eq,sdiff_union_of_subset inc]
  have no := (mem_sdiff.mp (show t∈hard G s \ {y,z} by simp [eq])).2
  simp at no
  refine ⟨y,z,t,c,shape,no.1,no.2,ne,cy,cz,?_⟩
  intro ct
  have ready (v) (h : v∈hard G s) : c∈paletteAt G V w v := by
    rw [shape] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have room := standard G s V hv
  obtain ⟨x,_,block⟩ := blocker G s bp V E room bad w ok (fun _ => c) ready
  have sub : paletteAt G V w x⊆{c} := by
    intro a ha
    obtain ⟨_,_,eq'⟩ := mem_image.mp (block ha)
    exact mem_singleton.mpr eq'.symm
  have := (two G s V room w x).trans (card_le_card sub)
  simp at this

end MathPapers.Combinatorics.BKWFourTwoOverlap
