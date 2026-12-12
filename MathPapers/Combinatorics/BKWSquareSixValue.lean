import MathPapers.Combinatorics.BKWSquareSixPolynomial

/-! Completing the row and column Vandermondes isolates their permutation
signs. The absolute weights of all surviving grids are identical. -/
namespace MathPapers.Combinatorics.BKWSquareSixValue

open Finset Equiv BKWSquareSixWeights BKWSquareSixColumns BKWSquareSixBorder BKWSquareSixPolynomial BKWLatinSign
open scoped BigOperators

set_option maxRecDepth 3000

def V : ℤ := vand (fun i : Color => (i.val:ℤ))
def W : ℤ := ∏ z : Color, edgeWeight z
def J (j : Side) : ℤ := ∏ z : Color, if z=j.castSucc then 1 else (z.val:ℤ)-j.val
def denom : ℤ := ∏ j : Side, edgeWeight j.castSucc * J j
def scalar : ℤ := (∏ j : Side, leftWeight j.castSucc) * V^6 * (W*V)^6 * ∏ j : Side, scale*unit j

theorem det_vand {n : ℕ} (a : Fin n → ℤ) : (Matrix.vandermonde a).det = vand a := by
  unfold vand
  exact Matrix.det_vandermonde a

theorem vand_permute {n : ℕ} (p : Perm (Fin n)) (a : Fin n → ℤ) :
    vand (fun i => a (p i)) = (p.sign:ℤ)*vand a := by
  let A := Matrix.vandermonde a
  have permuted : Matrix.vandermonde (fun i => a (p i)) = A.submatrix p id :=
    Matrix.ext fun _ _ => rfl
  calc
    _ = (Matrix.vandermonde (fun i => a (p i))).det := (det_vand _).symm
    _ = (A.submatrix p id).det := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.det) permuted
    _ = (p.sign:ℤ)*A.det := Matrix.det_permute p A
    _ = _ := congrArg (fun z : ℤ => (p.sign:ℤ)*z) (det_vand a)

theorem vand_sign (p : Perm Color) : vand (fun i => ((p i).val:ℤ)) = (p.sign:ℤ)*V :=
  vand_permute p (fun i => (i.val:ℤ))

theorem nonzero_injective {k : ℕ} (a : Fin k → Color)
    (h : vand (fun i => ((a i).val:ℤ)) ≠ 0) : Function.Injective a := by
  rw [vand,←Matrix.det_vandermonde,Matrix.det_vandermonde_ne_zero_iff] at h
  intro i j e
  exact h (congrArg (fun z : Color => (z.val:ℤ)) e)

theorem vand_all {k : ℕ} (a : Fin k → ℤ) : vand a = ∏ i, ∏ j, if i<j then a j-a i else 1 := by
  unfold vand
  have h (i : Fin k) : Ioi i = univ.filter (fun j => i<j) := by ext j; simp
  simp [h,prod_filter]

theorem vand_cons {k : ℕ} (z : ℤ) (a : Fin k → ℤ) : vand (Fin.cons z a) = (∏ i, (a i-z))*vand a := by
  simp only [vand_all]
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem left_product (c : Live) : (∏ i, leftWeight (left c.val i)) = ∏ i : Side, leftWeight i.castSucc := by
  let f (i : Side) : Side := ⟨(left c.val i).val,c.property.1 i⟩
  have fi : Function.Injective f := fun i j h => c.property.2.1 (Fin.ext (congrArg (fun t : Side => t.val) h))
  exact Equiv.prod_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)) (fun i : Side => leftWeight i.castSucc)

theorem column_weight (c : Live) (j : Side) :
    ((∏ i, edgeWeight (edge c.val i j))*colV c.val j) * (edgeWeight j.castSucc * J j) = W*V*(colPerm0 c j).sign := by
  let p := colPerm0 c j
  have weights := Equiv.prod_comp p edgeWeight
  rw [Fin.prod_univ_succ] at weights
  change edgeWeight j.castSucc * (∏ i, edgeWeight (edge c.val i j)) = W at weights
  let g (z : Color) : ℤ := if z=j.castSucc then 1 else (z.val:ℤ)-j.val
  have factors := Equiv.prod_comp p g
  rw [Fin.prod_univ_succ] at factors
  have miss (i : Side) : edge c.val i j ≠ j.castSucc := fun eq => i.succ_ne_zero (p.injective eq)
  change g j.castSucc * (∏ i, g (edge c.val i j)) = J j at factors
  simp only [g,if_pos rfl,one_mul,if_neg (miss _)] at factors
  have val := vand_sign p
  have same : (fun i => ((p i).val:ℤ)) = Fin.cons (j.val:ℤ) (fun i => ((edge c.val i j).val:ℤ)) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [same,vand_cons,factors] at val
  change J j * colV c.val j = (p.sign:ℤ)*V at val
  calc
    _ = (edgeWeight j.castSucc * ∏ i, edgeWeight (edge c.val i j)) * (J j * colV c.val j) := by ring
    _ = _ := by rw [weights,val]; ring

theorem ready_score (c : Live) : score c.val * denom = scalar * (interior (complete c):ℤ) := by
  have r (i : Side) : rowV c.val i = ((rowPerm0 c i).sign:ℤ)*V := vand_sign (rowPerm0 c i)
  have cols (j : Side) := column_weight c j
  have missing (i j : Side) : edge c.val i j ≠ j.castSucc := fun eq => i.succ_ne_zero ((colPerm0 c j).injective eq)
  have cc (j : Side) := forced_column j (left c.val) (edge c.val) c.property.1 ⟨c.property.2.1,missing⟩
    (fun j => fun i k eq => Fin.succ_injective _ ((colPerm0 c j).injective eq))
  have comb : ((∏ j : Side, ∏ i, edgeWeight (edge c.val i j)) * (∏ j, colV c.val j)) * denom =
      (W*V)^6 * ∏ j, ((colPerm0 c j).sign:ℤ) := by
    unfold denom
    rw [←prod_mul_distrib,←prod_mul_distrib,prod_congr rfl (fun j _ => cols j),prod_mul_distrib]
    simp [Side]
  unfold score scalar
  rw [Finset.prod_comm (f:=fun i j => edgeWeight (edge c.val i j)),left_product c]
  simp only [r,cc,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin]
  rw [interior_value,Units.val_mul]
  have coe_prod (f : Side → ℤˣ) : ((∏ i, f i : ℤˣ) : ℤ) = ∏ i, (f i : ℤ) :=
    map_prod (Units.coeHom ℤ) f univ
  simp only [coe_prod]
  linear_combination (∏ j : Side, leftWeight j.castSucc) * (∏ i, ((rowPerm0 c i).sign:ℤ)) * V^6 *
    (scale^6 * ∏ j : Side, unit j) * comb

theorem nonzero_ready (c : Grid) (nz : score c ≠ 0) : Ready c := by
  have lw (i : Side) : leftWeight (left c i) ≠ 0 := by
    intro eq
    apply nz
    simp [score,Finset.prod_eq_zero (s:=univ) (f:=fun i => leftWeight (left c i)) (mem_univ i) eq]
  have low (i : Side) : (left c i).val<6 := (by decide : ∀ z : Color, leftWeight z ≠ 0 → z.val<6) _ (lw i)
  have rv (i : Side) : rowV c i ≠ 0 := by
    intro eq
    apply nz
    simp [score,Finset.prod_eq_zero (s:=univ) (f:=rowV c) (mem_univ i) eq]
  have cv (j : Side) : colV c j ≠ 0 := by
    intro eq
    apply nz
    simp [score,Finset.prod_eq_zero (s:=univ) (f:=colV c) (mem_univ j) eq]
  have rr (i : Side) : Function.Bijective (row c i) := Finite.injective_iff_bijective.mp (nonzero_injective _ (rv i))
  have ce (j : Side) := nonzero_injective (fun i => edge c i j) (cv j)
  have nzcol := (mul_ne_zero_iff.mp nz).2
  have forced := forced_of_nonzero (left c) (edge c) low (fun i => (rr i).surjective) ce
    (fun j => prod_ne_zero_iff.mp nzcol j (mem_univ j))
  exact ⟨low,forced.1,rr,fun j => Finite.injective_iff_bijective.mp
    (Fin.cons_injective_of_injective (fun ⟨i,eq⟩ => forced.2 i j eq) (ce j))⟩

theorem scalar_identity : denom * (∏ v, leading v) = scalar := by decide

theorem coefficient_sum : polynomial.coeff target = ∑ a : BKWLatinBorder.Bordered 6, (interior a:ℤ) := by
  classical
  have gather : (∑ c : Grid, score c * denom) = ∑ c : Live, score c.val * denom := by
    rw [←Finset.sum_subtype (univ.filter Ready) (by intro x; simp) (fun c => score c * denom)]
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro x _ no
    by_contra! h
    exact no (mem_filter.mpr ⟨mem_univ _,nonzero_ready x (mul_ne_zero_iff.mp h).1⟩)
  rw [←sum_mul,grid_extraction] at gather
  simp only [ready_score,←mul_sum] at gather
  rw [←(liveEquiv.sum_comp (fun a => (interior a:ℤ)))]
  apply mul_left_cancel₀ (by decide : scalar≠0)
  convert gather using 1
  rw [←scalar_identity]; ring

end MathPapers.Combinatorics.BKWSquareSixValue
