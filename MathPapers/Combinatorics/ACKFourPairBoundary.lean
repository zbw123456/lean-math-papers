import MathPapers.Combinatorics.ACKFourPairThreshold

/-! Six triples obstruct the family formed by a triangle and a disjoint pair.
All larger right shores repeat its first triple on the extra vertices. -/
namespace MathPapers.Combinatorics.ACKFourPairBoundary
open Finset ACKTransversals HMTPartitionLayers

def pairs : Fin 4 → Finset (Fin 5) := ![{0,1},{1,2},{2,0},{3,4}]

def triples : Fin 6 → Finset (Fin 5) := ![{0,1,3},{0,1,4},{0,2,3},{0,2,4},{1,2,3},{1,2,4}]

def pad {b : ℕ} (j : Fin b) : Fin 6 := if h : j.val<6 then ⟨j.val,h⟩ else 0

theorem obstruction {b : ℕ} (long : 6≤b) : ¬shoreChoosable 4 b 2 3 := by
  intro good
  have left : ∀ i, 2≤((pairs i).image Fin.val).card := by decide
  have right : ∀ i, 3≤((triples i).image Fin.val).card := by decide
  obtain ⟨A,hits,avoids⟩ := good (fun i => (pairs i).image Fin.val) (fun j => (triples (pad j)).image Fin.val)
    left (fun j => right (pad j))
  let S := (univ : Finset (Fin 5)).filter (fun x => x.val∈A)
  have meets (i) : (pairs i ∩ S).Nonempty := by
    obtain ⟨z,hz,ha⟩ := hits i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,ha⟩⟩⟩
  have finite : ∀ T : Finset (Fin 5), (∀ i, (pairs i ∩ T).Nonempty) → ∃ j, triples j ⊆ T := by decide
  obtain ⟨j,sub⟩ := finite S meets
  obtain ⟨z,hz,out⟩ := avoids (Fin.castLE long j)
  have atj : pad (Fin.castLE long j)=j := by simp [pad,j.isLt]
  change z∈(triples (pad (Fin.castLE long j))).image Fin.val at hz
  rw [atj] at hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact out (mem_filter.mp (sub hx)).2

theorem exact_threshold {b : ℕ} : shoreChoosable 4 b 2 3 ↔ b<6 :=
  ⟨fun h => by by_contra! long; exact obstruction long h,ACKFourPairThreshold.positive⟩

end MathPapers.Combinatorics.ACKFourPairBoundary
