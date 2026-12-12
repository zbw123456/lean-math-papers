import MathPapers.Combinatorics.BKWBouquet

/-! Boundary sums for a set of prescribed vertices on one shore. -/
namespace MathPapers.Combinatorics.BKWHubsBalance
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWBouquetBalance
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def closed (G : Multi n m) (H D : Nodes n) :=
  Disjoint D H ∧ ∀ x∈D, ∀ y, y∉H → linked G x y → y∈D

def boundary (H D : Nodes n) (w : Fin n → Fin n → ℕ) :=
  ∑ y∈D, ∑ z∈H, w y z

def mono (s : Fin n → Bool) (b : Bool) (H : Nodes n) := ∀ z∈H, s z=b

theorem balance (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H D : Nodes n) (centres : mono s b H) (cl : closed G H D)
    (w : Fin n → Fin n → ℕ) (desc : describes G w)
    (d : ℕ) (full : ∀ x∈D, ∑ y, w x y=d) :
    (D.filter (fun y => s y≠b)).card*d=(D.filter (fun x => s x=b)).card*d+boundary H D w := by
  let A := D.filter (fun x => s x=b)
  let B := D.filter (fun y => s y≠b)
  have sx (x) (hx : x∈A) : ∑ y∈B, w x y=d := by
    obtain ⟨inD,col⟩ := mem_filter.mp hx
    rw [← full x inD]
    refine sum_subset (subset_univ B) ?_
    intro y _ out
    by_contra bad
    have adj := (desc.2 x y).mp (Nat.pos_of_ne_zero bad)
    have ne : s y≠b := fun eq => bp x (mem_univ _) y (mem_univ _) adj (col.trans eq.symm)
    exact out (mem_filter.mpr ⟨cl.2 x inD y (fun e => ne (centres y e)) adj,ne⟩)
  have sy (y) (hy : y∈B) : (∑ x∈A, w y x)+(∑ z∈H, w y z)=d := by
    obtain ⟨inD,col⟩ := mem_filter.mp hy
    have dis : Disjoint A H := Disjoint.mono_left (filter_subset _ _) cl.1
    rw [← full y inD,← sum_union dis]
    refine sum_subset (subset_univ _) ?_
    intro x _ out
    by_contra bad
    have adj := (desc.2 y x).mp (Nat.pos_of_ne_zero bad)
    have ne := bp y (mem_univ _) x (mem_univ _) adj
    have eq : s x=b := (by decide : ∀ a b c : Bool, a≠b → a≠c → b=c) _ _ _ ne col
    have xz : x∉H := fun h => out (mem_union_right _ h)
    exact out (mem_union_left _ (mem_filter.mpr ⟨cl.2 y inD x xz adj,eq⟩))
  have bd : (∑ y∈B, ∑ z∈H, w y z)=boundary H D w := by
    refine sum_subset (filter_subset _ _) ?_
    intro y hy out
    apply sum_eq_zero
    intro z hz
    by_contra bad
    have adj := (desc.2 y z).mp (Nat.pos_of_ne_zero bad)
    have ne : s y≠b := fun eq => bp y (mem_univ _) z (mem_univ _) adj (eq.trans (centres z hz).symm)
    exact out (mem_filter.mpr ⟨hy,ne⟩)
  calc
    B.card*d = ∑ _y∈B, d := by simp
    _ = ∑ y∈B, ((∑ x∈A, w x y)+∑ z∈H, w y z) := sum_congr rfl fun y hy => by
      simpa only [desc.1 y] using (sy y hy).symm
    _ = (∑ x∈A, ∑ y∈B, w x y)+∑ y∈B, ∑ z∈H, w y z := by rw [sum_add_distrib,sum_comm]
    _ = A.card*d+boundary H D w := by rw [sum_congr rfl sx,bd]; simp

theorem ratio (a b d k l : ℕ) (one : b*d=a*d+k) (two : b*2=a*2+l) : 2*k=d*l := by
  have eq : (a*d+k)*2 = (a*2+l)*d := by rw [← one,← two]; ac_rfl
  rw [Nat.add_mul,Nat.add_mul,show a*d*2=a*2*d by ac_rfl] at eq
  simpa only [Nat.mul_comm] using Nat.add_left_cancel eq

theorem uniform (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H D : Nodes n) (centres : mono s b H) (cl : closed G H D)
    (full : ∀ x∈D, (star G x).card=maxDegree G)
    (two : ∀ x∈D, (nbr G univ x).card=2) :
    2 * boundary H D (mult G) = maxDegree G * boundary H D (simpleWeight G) :=
  ratio _ _ _ _ _
    (balance G s bp b H D centres cl (mult G) (mult_ok G) (maxDegree G)
      (fun x hx => (mult_degree G x).trans (full x hx)))
    (balance G s bp b H D centres cl (simpleWeight G) (simple_ok G) 2
      (fun x hx => (simple_degree G x).trans (two x hx)))

end MathPapers.Combinatorics.BKWHubsBalance
