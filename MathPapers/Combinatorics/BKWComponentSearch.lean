import MathPapers.Combinatorics.BKWComponentTables
import MathPapers.Combinatorics.BKWMixedNineAlgorithm

/-! Gluing the returned vertex and edge vectors over all components.
Local budgets are measured inside each component; the total order of
the graph is unrestricted. -/
namespace MathPapers.Combinatorics.BKWComponentSearch
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint BKWSectionSevenQuestions
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets BKWComponentAssembly BKWComponentTables
open BKWShannon
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def fits (G : Multi n m) (V : Input n C) (E : Input m C) (S : Nodes n) :=
  let d := maxDegree (induced G S)
  (∀ i,d+2≤((takeInput S V).get i).toFinset.card) ∧
  (∀ e,d+1≤((takeInput (rows G S) E).get e).toFinset.card)

theorem read (G : Multi n m) (V : Input n C) (E : Input m C) (i : Item n m) :
    entry (output G (cells G V E)) i = entry (block G (group G i) V E).1 i := by
  simp only [output,outputWith,lookup,read_key,selected,part_get,group]

theorem assemble_correct (G : Multi n m) (V : Input n C) (E : Input m C)
    (ok : ∀ i : Item n m,valid G (lists V E) (active G (group G i)) (block G (group G i) V E).1) :
    ∃ z,(BKWComponentTables.solve G V E).1=some z ∧ totalLegal G V E z := by
  let T := output G (cells G V E)
  have good : valid G (lists V E) univ T := by
    constructor
    · intro i _
      obtain ⟨c,mem,get⟩ := (ok i).1 i (active_group G i)
      exact ⟨c,mem,(read G V E i).trans get⟩
    · intro i _ j _ adj
      have eq := same_group G i j adj
      have other : j∈active G (group G i) := eq ▸ active_group G j
      have sep := (ok i).2 i (active_group G i) j other adj
      change entry (output G (cells G V E)) i ≠ entry (output G (cells G V E)) j
      rw [read,read,←eq]
      exact sep
  obtain ⟨v,e,hv,he,legal⟩ := BKWTheoremSeven.total_result G V E T (by simpa [BKWTheoremSeven.start] using good)
  refine ⟨(v,e),?_,legal⟩
  change (do let a ← BKWVariableLists.decode T.1; let b ← BKWVariableLists.decode T.2; pure (a,b))=some (v,e)
  simp [hv,he]

theorem of_components (G : Multi n m) (V : Input n C) (E : Input m C)
    (can : ∀ x,let H := induced G (component G univ x); let d := maxDegree H; mixedChoosable H (d+2) (d+1))
    (large : ∀ x,fits G V E (component G univ x)) :
    ∃ z,(BKWComponentTables.solve G V E).1=some z ∧ totalLegal G V E z := by
  apply assemble_correct
  intro i
  apply local_valid
  exact CGMNPartialColorSearch.solve _ _ _ (can (rootVertex G i)) _ _
    (large (rootVertex G i)).1 (large (rootVertex G i)).2

theorem nine (G : Multi n m) (hs : BKWRectangleSubgraphs.simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ord : ∀ x,size (component G univ x) ≤ 9) (V : Input n C) (E : Input m C)
    (large : ∀ x,fits G V E (component G univ x)) :
    ∃ z,(BKWComponentTables.solve G V E).1=some z ∧ totalLegal G V E z := by
  apply of_components G V E _ large
  intro x
  let S := component G univ x
  apply BKWMixedNine.nine (induced G S) (BKWCubicSmallOrder.induced_simple G S hs) (s ∘ embed S)
  · exact BKWCoreCircuits.induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  · exact ord x

theorem global_budget (G : Multi n m) (V : Input n C) (E : Input m C) (hv : ∀ x,maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e,maxDegree G+1≤(E.get e).toFinset.card) (x) : fits G V E (component G univ x) := by
  let S := component G univ x
  have cap := BKWSmallComponents.induced_cap G S
  exact ⟨fun i => (Nat.add_le_add_right cap 2).trans (by simpa only [take_get] using hv (embed S i)),
    fun e => (Nat.add_le_add_right cap 1).trans (by simpa only [take_get] using he (embed (rows G S) e))⟩

end MathPapers.Combinatorics.BKWComponentSearch
