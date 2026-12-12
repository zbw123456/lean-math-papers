import MathPapers.Combinatorics.BKWCubicPullback

/-! Seven incidence tables for five rows and three degree-three columns.
An edge uses the row endpoint first. -/
namespace MathPapers.Combinatorics.BKWElevenCubicTables
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint

def graph : Fin 7 → Multi 8 9
  | ⟨0,_⟩ => ⟨#v[0,0,0,1,1,1,2,2,2],#v[5,6,7,5,6,7,5,6,7],by decide⟩
  | ⟨1,_⟩ => ⟨#v[0,0,0,1,1,1,2,2,3],#v[5,6,7,5,6,7,5,6,7],by decide⟩
  | ⟨2,_⟩ => ⟨#v[0,0,0,1,1,2,2,3,4],#v[5,6,7,5,6,5,6,7,7],by decide⟩
  | ⟨3,_⟩ => ⟨#v[0,0,0,1,1,2,2,3,3],#v[5,6,7,5,6,5,7,6,7],by decide⟩
  | ⟨4,_⟩ => ⟨#v[0,0,0,1,1,1,2,3,4],#v[5,6,7,5,6,7,5,6,7],by decide⟩
  | ⟨5,_⟩ => ⟨#v[0,0,0,1,1,2,2,3,4],#v[5,6,7,5,6,5,7,6,7],by decide⟩
  | ⟨6,_⟩ => ⟨#v[0,0,1,1,2,2,3,3,4],#v[5,6,5,6,5,7,6,7,7],by decide⟩

def vNeed (G : Multi 8 9) (x : Fin 8) := if x.val<5 then (star G x).card+2 else 5

def eNeed (G : Multi 8 9) (e : Fin 9) := (star G (G.first.get e)).card+1

def admits (G : Multi 8 9) :=
  ∀ (V : Input 8 ℕ) (E : Input 9 ℕ), (∀ x, vNeed G x≤(V.get x).toFinset.card) →
    (∀ e, eNeed G e≤(E.get e).toFinset.card) → ∃ w, totalLegal G V E w

end MathPapers.Combinatorics.BKWElevenCubicTables
