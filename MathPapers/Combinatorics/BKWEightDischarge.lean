import MathPapers.Combinatorics.BKWEightEuler
import MathPapers.Combinatorics.BKWEightMasters

/-! Pooled discharging on the input drawing. Charge for the faces incident
to a 2-vertex is obtained by deleting all 2-vertices. The remaining
neighbour transfers are counted on the bipartite graph at degrees 3–5. -/
namespace MathPapers.Combinatorics.BKWEightDischarge
open Finset BKWCut BKWSevenSurface BKWEightConfigurations BKWEightMasters BKWEightEuler
variable {n m : ℕ}

def quota (G : Multi n m) (x : Fin n) :=
  6 + 2*capacity (deg G x) + (if x∈middle G then 2 else 0) + (if x∈upper G then 2 else 0)

def paid (G : Multi n m) (x : Fin n) :=
  deg G x + (if x∈twos G then 2 else 0) + (if x∈low G then 2 else 0) +
    (if x∈middle G then deg G x else 0)

theorem vertex_charge (G : Multi n m) (x) (h : 2≤deg G x) : quota G x≤paid G x := by
  simp only [quota,paid,middle,upper,twos,low,mem_filter,mem_univ,true_and,capacity]
  split_ifs <;> omega

theorem strict_vertex (G : Multi n m) (x) (a : 7≤deg G x) (b : deg G x<11) :
    quota G x<paid G x := by
  simp only [quota,paid,middle,upper,twos,low,mem_filter,mem_univ,true_and,capacity]
  split_ifs <;> omega

theorem collected (G : Multi n m) :
    (∑ x, quota G x) = 6*n + 2*(∑ x, capacity (deg G x)) + 2*(middle G).card+2*(upper G).card := by
  simp [quota,sum_add_distrib,←mul_sum,sum_ite_mem,Nat.mul_comm]

theorem distributed (G : Multi n m) :
    (∑ x, paid G x) = 2*m+2*(twos G).card+2*(low G).card+∑ x∈middle G, deg G x := by
  simp [paid,sum_add_distrib,sum_ite_mem,all_degrees,Nat.mul_comm]

theorem discharge {G : Multi n m} {χ} (d : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (pos : 0<n) (minDeg : ∀ x, 2≤deg G x) (hv : heavy G) :
    threeAlternator G (peel G n (low G)) := by
  obtain result|⟨_,short⟩ := peel_result G hv sg n (low G) (fun _ h => h)
    ((low G).card_le_univ.trans_eq (Fintype.card_fin n))
  · exact result
  exfalso
  have a := deleted_two_charge d sign sg hv
  have b := bipartite_charge d sign sg hv
  have le := sum_le_sum (s := univ) (fun x _ => vertex_charge G x (minDeg x))
  have totals := collected G
  have uses := distributed G
  have pool : budget G (low G) ≤ ∑ x, capacity (deg G x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_cases ne : (low G).Nonempty
  · have s := short ne; omega
  · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
    have cap : (∑ x, capacity (deg G x))=0 := by omega
    have small (x) : deg G x<11 := by
      have l := single_le_sum (f := fun x => capacity (deg G x)) (fun x _ => Nat.zero_le _) (mem_univ x)
      rw [cap] at l
      change capacity (deg G x) ≤ 0 at l
      unfold capacity at l; split_ifs at l <;> omega
    let x : Fin n := ⟨0,pos⟩
    have nne : (BKWCut.star G x).Nonempty := card_pos.mp (by have := minDeg x; change 2≤(BKWCut.star G x).card at this; omega)
    obtain ⟨e,_⟩ := nne
    have high := heavy_adj hv (pair_adj G e)
    have one : ∃ v, 7≤deg G v := by
      by_cases h : 7≤deg G (G.first.get e)
      · exact ⟨_,h⟩
      · exact ⟨G.second.get e,by omega⟩
    obtain ⟨v,hv'⟩ := one
    have lt := sum_lt_sum (s := univ) (fun x _ => vertex_charge G x (minDeg x))
      ⟨v,mem_univ _,strict_vertex G v hv' (small v)⟩
    omega

end MathPapers.Combinatorics.BKWEightDischarge
