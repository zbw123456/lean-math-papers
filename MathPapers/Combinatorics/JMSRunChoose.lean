import MathPapers.Combinatorics.JMSRunCases

/-! Deterministic scans choose a valid reduction in a nonempty support core. -/
namespace MathPapers.Combinatorics.JMSRunChoose
open Finset BKWCut BKWVertexGraph BKWSevenPaint BKWVariableLists BKWShannon JMSRunTable
  BKWCrownMultiCounts BKWForestBundles BKWCoreSets
variable {n m : ℕ}

def choose (p : Fin n → Prop) [DecidablePred p] (h : ∃ i, p i) : {i // p i} :=
  let test := fun i => decide (p i)
  let hit : ∃ i, test i = true := by obtain ⟨i,hi⟩ := h; exact ⟨i,decide_eq_true hi⟩
  ⟨JMSWalkFrame.first test hit,of_decide_eq_true (JMSWalkFrame.first_ok test hit)⟩

theorem has_row (G : Multi n m) (two : minTwo G univ) (x) : ∃ e, incident G x e := by
  have pair := two x (mem_univ _)
  obtain ⟨y,mem⟩ := card_pos.mp (show 0 < (nbr G univ x).card from by omega)
  obtain ⟨e,ends⟩ := (mem_filter.mp mem).2
  exact ⟨e,ends.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)⟩

theorem two_rows (G : Multi n m) (cap : maxDegree G ≤ 3) (two : minTwo G univ)
    (hs : ¬ BKWRectangleSubgraphs.simple G) :
    ∃ x y, linked G x y ∧ mult G x y = 2 := by
  obtain ⟨x,y,link,many⟩ := JMSBoundParallel.duplicate G hs
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have pair : 2 ≤ sdeg G x := two x (mem_univ _)
  have := distinct_bound G ne
  have dx : d G x ≤ 3 := (star_le G x).trans cap
  exact ⟨x,y,link,by omega⟩

local instance (G : Multi n m) : Decidable (BKWRectangleSubgraphs.simple G) := by
  unfold BKWRectangleSubgraphs.simple Function.Injective
  infer_instance

def step (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (non : 0 < n) (two : minTwo G univ) (recall : Recurse G V E) :
    Answer G V E :=
  if hs : BKWRectangleSubgraphs.simple G then
    if reg : ∀ x, (BKWCut.star G x).card = 3 then
      JMSRunCases.cubic G V E hv he recall non hs reg
    else
      let x := choose (fun i => (BKWCut.star G i).card ≠ 3) (by push_neg at reg; exact reg)
      let e := choose (incident G x.val) (has_row G two x.val)
      JMSRunCases.light G V E hv he cap recall x.val e.val e.property
        (by have := (star_le G x.val).trans cap; have := x.property; omega)
  else
    let x := choose (fun i => ∃ j, linked G i j ∧ mult G i j = 2) (two_rows G cap two hs)
    let y := choose (fun j => linked G x.val j ∧ mult G x.val j = 2) x.property
    let e := choose (fun r => incident G x.val r ∧ ¬ incident G y.val r)
      (JMSBoundParallel.spare G two y.property.1)
    JMSRunCases.parallel G V E hv he cap recall x.val y.val e.val y.property.1
      e.property.1 e.property.2 y.property.2

end MathPapers.Combinatorics.JMSRunChoose
