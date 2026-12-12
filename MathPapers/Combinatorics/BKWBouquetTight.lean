import MathPapers.Combinatorics.BKWBouquetBalance

/-! A tight component meeting the centre uses its entire star, and
exactly two distinct neighbours there. -/
namespace MathPapers.Combinatorics.BKWBouquetTight
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWBouquetBalance
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

theorem saturation (a b d k : ℕ) (pos : 0<k) (cap : k≤d)
    (eq : b*d=a*d+k) : b=a+1 ∧ k=d := by
  have gt : a<b := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have u := Nat.mul_le_mul_right d gt
  rw [Nat.succ_mul] at u
  have k_eq : k=d := by omega
  refine ⟨?_,k_eq⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0<d by omega)
  rw [Nat.add_mul,one_mul,eq,k_eq]

theorem tight (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (D : Nodes n) (iso : isolated G z D)
    (full : ∀ x∈D, (star G x).card=maxDegree G)
    (two : ∀ x∈D, (nbr G univ x).card=2) (touches : ∃ x∈D, linked G z x) :
    (star G z).card=maxDegree G ∧ (nbr G univ z).card=2 := by
  let B := opp s z D
  let k := ∑ x∈B, mult G z x
  have eq := balance G s bp z D iso (mult G) (mult_ok G) (maxDegree G)
    (fun x hx => (mult_degree G x).trans (full x hx))
  have pos : 0<k := by
    obtain ⟨x,hx,h⟩ := touches
    have mem : x∈B := mem_filter.mpr ⟨hx,(bp z (mem_univ _) x (mem_univ _) h).symm⟩
    exact ((mult_ok G).2 z x |>.mpr h).trans_le
      (single_le_sum (f:=mult G z) (fun _ _ => Nat.zero_le _) mem)
  have lim : k≤(star G z).card := by
    rw [← mult_degree G z]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)
  have upper := degree_le_max G z
  obtain ⟨gap,sat⟩ := saturation _ _ _ _ pos (lim.trans upper) eq
  have incl (x) (hx : linked G z x) : x∈B := by
    by_contra out
    have mx := sum_le_sum_of_subset_of_nonneg (f:=mult G z) (subset_univ (insert x B))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert out,mult_degree] at mx
    have p := ((mult_ok G).2 z x).mpr hx
    change mult G z x + k ≤ _ at mx
    omega
  have low := balance G s bp z D iso (simpleWeight G) (simple_ok G) 2
    (fun x hx => (simple_degree G x).trans (two x hx))
  have tidy : (∑ x∈B, simpleWeight G z x)=(nbr G univ z).card := by
    rw [← simple_degree]
    refine sum_subset (subset_univ _) ?_
    intro x _ out
    exact if_neg (fun adj => out (incl x adj))
  unfold B at tidy
  rw [gap,tidy] at low
  exact ⟨by omega,by omega⟩

end MathPapers.Combinatorics.BKWBouquetTight
