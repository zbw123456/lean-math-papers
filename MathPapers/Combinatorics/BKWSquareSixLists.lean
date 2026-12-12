import MathPapers.Combinatorics.BKWSquareSixPolynomial
import MathPapers.Combinatorics.CompleteTotalLists

/-! Transfer a top nonzero coefficient of the actual total-graph polynomial
to arbitrary individual colour lists. -/
namespace MathPapers.Combinatorics.BKWSquareSixLists

open Finset MvPolynomial BKWSquareSixBorder BKWSquareSixPolynomial CompleteTotalLists
open scoped BigOperators

def lists (L M : Side → Finset ℕ) (N : Side → Side → Finset ℕ) : Node → Finset ℕ
  | .inl (.inl i) => L i
  | .inl (.inr (i,j)) => N i j
  | .inr j => M j

theorem output (x : Node → ℤ) (nz : eval x polynomial ≠ 0) :
    (∀ i j, x (l i) ≠ x (r j)) ∧ (∀ i j, x (e i j) ≠ x (l i) ∧ x (e i j) ≠ x (r j)) ∧
    (∀ i, Function.Injective (fun j => x (e i j))) ∧ ∀ j, Function.Injective (fun i => x (e i j)) := by
  have atV {k : ℕ} (f : Fin k → MvPolynomial Node ℤ) : eval x (vand f) = vand (fun i => eval x (f i)) := by
    simp [vand]
  have expanded := nz
  simp only [polynomial,corePoly,map_mul,map_prod] at expanded
  have rv (i : Side) : Function.Injective (Fin.cons (x (l i)) (fun j => x (e i j))) := by
    have h := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp expanded).1).1 i (mem_univ i)
    rw [atV,vand,←Matrix.det_vandermonde,Matrix.det_vandermonde_ne_zero_iff] at h
    convert h using 1
    funext j; exact Fin.cases (by simp) (fun _ => by simp) j
  have cv (j : Side) : Function.Injective (fun i => x (e i j)) := by
    have h := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp expanded).1).2 j (mem_univ j)
    rw [atV,vand,←Matrix.det_vandermonde,Matrix.det_vandermonde_ne_zero_iff] at h
    simpa only [eval_X] using h
  have cross := (mul_ne_zero_iff.mp expanded).2
  have right (j : Side) := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp cross j (mem_univ j))
  refine ⟨?_,?_,?_,cv⟩
  · intro i j
    have h := prod_ne_zero_iff.mp (right j).2 i (mem_univ i)
    exact (sub_ne_zero.mp (by simpa using h)).symm
  · intro i j
    have h := prod_ne_zero_iff.mp (right j).1 i (mem_univ i)
    exact ⟨fun eq => j.succ_ne_zero (rv i eq),(sub_ne_zero.mp (by simpa using h)).symm⟩
  · intro i j k eq
    exact Fin.succ_injective _ (rv i eq)

theorem local_lists (coefficient : polynomial.coeff target ≠ 0) (L M : Side → Finset ℕ) (N : Side → Side → Finset ℕ)
    (hl : ∀ i, 6 ≤ (L i).card) (hr : ∀ j, 8 ≤ (M j).card) (he : ∀ i j, 7 ≤ (N i j).card) : Nonempty (Coloring L M N) := by
  let S := lists L M N
  let A (v : Node) := (S v).image Int.ofNat
  have large (v : Node) : target v < (A v).card := by
    change target v < ((S v).image Int.ofNat).card
    rw [card_image_of_injective _ Int.ofNat_injective,target_apply]
    rcases v with (i|⟨i,j⟩)|j
    · exact hl i
    · exact he i j
    · exact hr j
  have bound : polynomial.totalDegree ≤ target.degree := by
    change polynomial.totalDegree ≤ target.sum (fun _ k => k)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),target_sum]
    exact degree_bound
  have exactDegree := le_antisymm bound (le_totalDegree (mem_support_iff.mpr coefficient))
  obtain ⟨x,xe,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ coefficient exactDegree A large
  let f (v : Node) := (x v).toNat
  have valid (v : Node) : f v ∈ S v ∧ ((f v : ℕ):ℤ) = x v := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (xe v)
    dsimp [f]; rw [←eq]; exact ⟨hz,rfl⟩
  have same {u v : Node} (h : f u = f v) : x u=x v := (valid u).2.symm.trans ((congrArg Int.ofNat h).trans (valid v).2)
  obtain ⟨lr,inc,rr,cc⟩ := output x nz
  exact ⟨⟨fun i => f (l i),fun j => f (r j),fun i j => f (e i j),
    fun i => (valid _).1,fun j => (valid _).1,fun i j => (valid _).1,
    fun i j h => lr i j (same h),fun i j h => (inc i j).1 (same h),fun i j h => (inc i j).2 (same h),
    fun i _ _ h => rr i (same h),fun j _ _ h => cc j (same h)⟩⟩

end MathPapers.Combinatorics.BKWSquareSixLists
