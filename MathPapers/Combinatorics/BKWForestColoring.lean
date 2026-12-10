import MathPapers.Combinatorics.BKWForestRank
import MathPapers.Combinatorics.BKWForestOrder
import MathPapers.Combinatorics.BKWForestFill
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! A local consequence for BKW Conjecture C on loopless multigraphs with
acyclic underlying simple graph. Process a parent, each parallel bundle to a
child, and then the child. Lists and edge identities are the original rows. -/
namespace MathPapers.Combinatorics.BKWForestColoring

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWForestLeaves BKWForestRank BKWForestOrder BKWForestFill
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def paint (G : Multi n m) (V : Input n C) (E : Input m C) : Table n m C :=
  let r := Vector.ofFn (rank G)
  let vkey := Vector.ofFn fun v => key G r.get (.inl v)
  let ekey := Vector.ofFn fun e => key G r.get (.inr e)
  run G (lists V E) (Sum.elim vkey.get ekey.get) ((n+1)*(m+1))

theorem paint_eq (G : Multi n m) (V : Input n C) (E : Input m C) :
    paint G V E = run G (lists V E) (key G (rank G)) ((n+1)*(m+1)) := by
  have r : (Vector.ofFn (rank G)).get = rank G := funext (fun _ => BKWRegularize.row_get _ _)
  dsimp only [paint]
  apply congrArg (fun k => run G (lists V E) k ((n+1)*(m+1)))
  funext i
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,BKWRegularize.row_get,r]

def solve (G : Multi n m) (V : Input n C) (E : Input m C) : Option (Vector C n × Vector C m) := do
  let w := paint G V E
  let v ← decode w.1
  let e ← decode w.2
  pure (v,e)

theorem solve_local (G : Multi n m) (forest : IsForest G) (V : Input n C) (E : Input m C)
    (room : ∀ i, budget G (rank G) i ≤ ((lists V E) i).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  have inj := rank_injective G forest
  have valid := run_full G (lists V E) _ ((n+1)*(m+1)) (key_injective G _ inj)
    (key_lt G _ (rank_bound G forest)) (slack G _ inj (unique_parent G forest) _ room)
  rw [←paint_eq] at valid
  obtain ⟨v,e,hv,he,ok⟩ := BKWTheoremSeven.total_result G V E (paint G V E)
    (by simpa only [BKWTheoremSeven.start,one_ne_zero,if_false] using valid)
  exact ⟨(v,e),by simp [solve,hv,he],ok⟩

theorem solve_rooted (G : Multi n m) (forest : IsForest G) (V : Input n C) (E : Input m C)
    (roots : ∀ v, ¬(olderVertices G (rank G) v).Nonempty → 1 ≤ (V.get v).toFinset.card)
    (children : ∀ v p, p ∈ olderVertices G (rank G) v →
      ((star G v).filter (fun e => incident G p e)).card+2 ≤ (V.get v).toFinset.card)
    (edges : ∀ e, (star G (parentEnd G (rank G) e)).card+1 ≤ (E.get e).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  apply solve_local G forest V E
  rintro (v | e)
  · by_cases parent : (olderVertices G (rank G) v).Nonempty
    · obtain ⟨p,hp⟩ := parent
      rw [child_budget G _ (rank_injective G forest) (unique_parent G forest) v p hp]
      exact children v p hp
    · rw [root_budget G _ v parent]
      exact roots v parent
  · exact edges e

theorem forest_conjecture_C (G : Multi n m) (forest : IsForest G) :
    BKWSectionSevenQuestions.mixedChoosable G (BKWShannon.maxDegree G+2) (BKWShannon.maxDegree G+1) := by
  intro V E hv he
  have cap (v : Fin n) : (star G v).card ≤ BKWShannon.maxDegree G :=
    Finset.le_sup (f := fun x => (star G x).card) (mem_univ v)
  obtain ⟨w,_,ok⟩ := solve_local G forest V E (fun i => by
    rcases i with v | e
    · exact (vertex_budget_le G (rank G) v).trans ((Nat.add_le_add_right (cap v) 2).trans (hv v))
    · exact (Nat.add_le_add_right (cap _) 1).trans (he e))
  exact ⟨w,ok⟩

end MathPapers.Combinatorics.BKWForestColoring
