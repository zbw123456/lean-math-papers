import MathPapers.Combinatorics.BKWProtocolTime
import MathPapers.Combinatorics.BKWSixBoundary
import MathPapers.Combinatorics.BKWSixEvenTime

namespace MathPapers.Examples.BKWTheoremSix
open MathPapers.Combinatorics
open BKWCut BKWSixBoundary BKWSixRemainder BKWSixFactorColor BKWSixEvenColor BKWSixEvenTime
variable {n m k : ℕ}

def check (G : Multi n m) (w : Option (Vector (Fin k) n × Vector (Fin k) m)) : Bool :=
  match w with
  | none => false
  | some (v,c) => (List.finRange m).all fun e => decide (v.get (G.first.get e) ≠ v.get (G.second.get e) ∧
      c.get e ≠ v.get (G.first.get e) ∧ c.get e ≠ v.get (G.second.get e)) &&
      (List.finRange m).all (fun f => decide (e = f ∨ ¬touch G e f ∨ c.get e ≠ c.get f))

def cycleAndIsolate : Multi 4 3 := ⟨#v[0,1,2],#v[1,2,0],by decide⟩
def doubledTriangle : Multi 3 6 := ⟨#v[0,1,1,2,2,0],#v[1,0,2,1,0,2],by decide⟩
def empty : Multi 0 0 := ⟨#v[],#v[],by decide⟩

#guard check cycleAndIsolate (twoRun cycleAndIsolate).value
#guard check (parallel 2) (twoRun (parallel 2)).value
#guard check empty (twoRun empty).value
#guard check (parallel 3) (bipColor (parallel 3) 3)
#guard check kFour (some kFourColors)
#guard check doubledTriangle (evenRun doubledTriangle 2 (by decide)).value
#guard check doubledTriangle (evenColor doubledTriangle 2 (by decide))

/-- A tiny independent decision engine used only for concrete protocol checks. -/
def smallMatching (rows : List (BKWMatchingInterface.Pair n)) : ℕ → List (Fin n) → Bool
  | _, [] => true
  | 0, _::_ => false
  | fuel+1, x::xs => xs.any fun y =>
    rows.any (fun e => decide ((e.val.1=x ∧ e.val.2=y) ∨ (e.val.1=y ∧ e.val.2=x))) &&
      smallMatching rows fuel (xs.erase y)

def smallPeer : BKWMatchingInterface.Decision := fun n rows => smallMatching rows n (List.finRange n)

def joinedTriangles : Multi 6 7 := ⟨#v[0,1,2,2,3,4,5],#v[1,2,0,3,4,5,3],by decide⟩

#guard (BKWCutSearch.cuts joinedTriangles).isSome
#guard check joinedTriangles (BKWProtocolTime.drive (M := Id) smallPeer (BKWQueryProgram.tree 3 (by decide) 7 joinedTriangles))
#guard 0 < BKWProtocolTime.calls smallPeer (BKWQueryProgram.tree 3 (by decide) 3 (parallel 3))
#guard check (parallel 3) (BKWProtocolTime.drive (M := Id) smallPeer (BKWQueryProgram.tree 3 (by decide) 3 (parallel 3)))

theorem sharp_two {w : Vector (Fin 3) 2 × Vector (Fin 3) 2} : ¬ordinary (parallel 2) w := by
  intro h; exact (by decide : ¬2+2 ≤ 3) (parallel_lower (by decide) h)

theorem sharp_three {w : Vector (Fin 4) 2 × Vector (Fin 4) 3} : ¬ordinary (parallel 3) w := by
  intro h; exact (by decide : ¬3+2 ≤ 4) (parallel_lower (by decide) h)

end MathPapers.Examples.BKWTheoremSix
