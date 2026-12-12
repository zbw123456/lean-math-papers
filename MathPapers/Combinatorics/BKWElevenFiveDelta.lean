import MathPapers.Combinatorics.BKWElevenFiveSwap

/-! A coefficient functional on degree-two monomials. Its two alternating
relations come from the row transpositions (0 1) and (1 3). -/
namespace MathPapers.Combinatorics.BKWElevenFiveDelta
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph BKWElevenFiveSwap

theorem invariant (j : I) : rename (shift j) polynomial = polynomial := by
  have eq (k : I) : shift j ∘ shift k = ⇑(shift (plus j k)) := by
    funext x
    rcases x with ⟨i,s⟩
    simp [plus,shift,add_assoc]
  simp only [polynomial,norm,map_prod,rename_rename,eq]
  exact Equiv.prod_comp (plus j) (fun k => rename (shift k) (block : Poly))

def adjacent (j : I) : Equiv.Perm Cell := ((shift (-j)).trans perm).trans (shift j)
def other : Equiv.Perm Cell := ((adjacent 1).trans (adjacent 2)).trans (adjacent 1)

theorem other_sign : rename other polynomial = -polynomial := by
  have eq (j : I) : rename (adjacent j) polynomial = -polynomial := by
    change rename (shift j ∘ (perm ∘ shift (-j))) polynomial = _
    rw [←rename_rename,←rename_rename,invariant,sign,map_neg,invariant]
  change rename (adjacent 1 ∘ (adjacent 2 ∘ adjacent 1)) polynomial = _
  rw [←rename_rename,←rename_rename,eq,map_neg,eq,neg_neg,eq]

abbrev Pos := I × I
def var (a : Pos) := edge a.1 a.2
def delta (a : Pos) (u : Cell) := if var a=u then 1 else 0
def high (u : Cell) := degreeAt u.2 + delta (0,0) u + delta (1,1) u
def low (a b : Pos) (u : Cell) := high u - (delta a u + delta b u)

noncomputable def M := lift target + Finsupp.single (edge 0 0) 1 + Finsupp.single (edge 1 1) 1
noncomputable def exp (a b : Pos) : Cell →₀ ℕ := Finsupp.equivFunOnFinite.symm (low a b)
noncomputable def value (a b : Pos) := polynomial.coeff (exp a b)

theorem M_apply (u : Cell) : M u = high u := by
  simp [M,high,lift_apply,target_apply,Finsupp.single_apply,delta,var]

theorem exp_apply (a b : Pos) (u : Cell) : exp a b u=low a b u :=
  Finsupp.equivFunOnFinite_symm_apply_toFun _ _

theorem base : value (0,0) (1,1) ≠ 0 := by
  have eq : exp (0,0) (1,1) = lift target := by
    ext u
    rw [exp_apply,lift_apply,target_apply]
    unfold low high
    omega
  unfold value
  rw [eq]
  exact BKWFiveFive.coefficient_nonzero

theorem negative (a b c d : Pos) (p : Equiv.Perm Cell) (sg : rename p polynomial = -polynomial)
    (test : ∀ u, low a b u=low c d (p u)) : value a b = -value c d := by
  have eq : (exp a b).mapDomain p=exp c d := by
    ext u
    rw [Finsupp.mapDomain_equiv_apply,exp_apply,exp_apply,test,p.apply_symm_apply]
  have z := coeff_rename_mapDomain p p.injective polynomial (exp a b)
  rw [sg,eq,coeff_neg] at z
  exact z.symm

theorem product (a b : Pos) : (polynomial * X (var a) * X (var b)).coeff M = value a b := by
  have eq : M = exp a b + Finsupp.single (var a) 1 + Finsupp.single (var b) 1 := by
    ext u
    rw [M_apply,Finsupp.add_apply,Finsupp.add_apply,exp_apply,Finsupp.single_apply,Finsupp.single_apply]
    have big := (by decide : ∀ u, 2≤high u) u
    unfold low delta
    split_ifs <;> omega
  rw [eq,coeff_mul_X,coeff_mul_X]
  rfl

end MathPapers.Combinatorics.BKWElevenFiveDelta
