import MathPapers.Combinatorics.BKWHubsSharp

/-! Three length-four paths between two prescribed centres. Each
path has one doubled internal edge. -/
namespace MathPapers.Combinatorics.BKWHubsExamples
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWHubsBalance BKWHubsLight BKWHubsVertices BKWBouquetBalance BKWHubs
set_option maxHeartbeats 1500000

def paths : Multi 11 15 :=
  ⟨#v[0,2,3,3,4, 0,5,6,6,7, 0,8,9,9,10],#v[2,3,2,4,1, 5,6,5,7,1, 8,9,8,10,1],by decide⟩

def side : Fin 11 → Bool := ![false,false,true,false,true,true,false,true,true,false,true]

def hubs : Nodes 11 := {0,1}

def prescribed (x : Fin 11) := x.val

def vertices : Input 11 ℕ :=
  Vector.ofFn fun x => if x∈hubs then [prescribed x] else [0,1,2,3,4]

def edges : Input 15 ℕ := Vector.ofFn fun e =>
  if incident paths 1 e then [1,2,3,4] else [2,3,4]

theorem bp : twoColor paths univ side := by
  have diff : ∀ i, side (paths.first.get i)≠side (paths.second.get i) := by decide
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact diff e
  · exact (diff e).symm

theorem data : maxDegree paths=3 ∧ light paths hubs ∧
    (∀ x∈hubs, maxDegree paths+2 < (star paths x).card+(nbr paths univ x).card) ∧
    (∀ x, x∉hubs → (nbr paths univ x).card≤2) := by unfold light; decide

theorem two_centres : ∃ t, solve paths hubs prescribed vertices edges=some t ∧
    totalLegal paths vertices edges t ∧ ∀ z∈hubs, t.1.get z=prescribed z := by
  apply solve_correct paths side bp false hubs (by unfold mono; decide)
    (fun x hx => .inl (data.2.2.2 x hx)) (light_clear paths hubs data.2.1)
    prescribed vertices edges <;> decide

end MathPapers.Combinatorics.BKWHubsExamples
