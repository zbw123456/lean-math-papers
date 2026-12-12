import MathPapers.Combinatorics.BKWComponentBound
import MathPapers.Combinatorics.BKWCoreTime

/-! Solve the small components of the 2-core and extend their actual
returned assignments to all leaves in the original numbering. -/
namespace MathPapers.Combinatorics.BKWComponentCore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentTables
open BKWShannon BKWComponentSearch
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def paint (G : Multi n m) (V : Input n C) (E : Input m C) := do
  let S := core G
  let (v,c) ← (BKWComponentTables.solve (induced G S) (takeInput S V) (takeInput (rows G S) E)).1
  BKWCoreTime.result (BKWCoreFill.restoreOn G (lists V E) (seed G S v c) n univ)

theorem correct (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component (BKWCoreTransfer.graph G) univ x) ≤ 9) (V : Input n C) (E : Input m C)
    (hv : ∀ x,maxDegree G+2≤(V.get x).toFinset.card) (he : ∀ e,maxDegree G+1≤(E.get e).toFinset.card) :
    ∃ z,paint G V E=some z ∧ totalLegal G V E z := by
  let S := core G
  let H := induced G S
  let V' := takeInput S V
  let E' := takeInput (rows G S) E
  have cap := BKWSmallComponents.induced_cap G S
  have enough := global_budget H V' E'
    (fun i => (Nat.add_le_add_right cap 2).trans (by simpa only [V',take_get] using hv (embed S i)))
    (fun i => (Nat.add_le_add_right cap 1).trans (by simpa only [E',take_get] using he (embed (rows G S) i)))
  obtain ⟨⟨v,c⟩,got,good⟩ := BKWComponentSearch.nine H (BKWCubicSmallOrder.induced_simple G S hs) (s ∘ embed S)
    (BKWCoreCircuits.induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))) ord V' E' enough
  obtain ⟨v',c',out,proper,_,_⟩ := BKWCoreTransfer.solve_correct G V E v c le_rfl hv he good
  refine ⟨(v',c'),?_,proper⟩
  change (do let z ← (BKWComponentTables.solve H V' E').1; BKWCoreTransfer.solve G V E z.1 z.2)=some (v',c')
  rw [got]
  exact out

end MathPapers.Combinatorics.BKWComponentCore
