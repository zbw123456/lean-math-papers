import MathPapers.Combinatorics.BKWFiveFive

/-! Swapping two rows negates the square polynomial. The two row
cliques exchange places, and all five column cliques change sign. -/
namespace MathPapers.Combinatorics.BKWElevenFiveSwap
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph BKWFiveLists

abbrev Poly := MvPolynomial Cell ℤ

def flip : Equiv.Perm I := Equiv.swap 0 1

def exchange : Cell → Cell := slots (fun i => left (flip i)) right (fun i j => edge (flip i) j)

def perm : Equiv.Perm Cell where
  toFun := exchange
  invFun := exchange
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def rowSwap (k : I) := Equiv.swap ((0-k).succ) ((1-k).succ)

theorem swap_clique (u : Fin 6 → Cell) (i j : Fin 6) (ne : i≠j) :
    (clique (u ∘ Equiv.swap i j) : Poly) = -clique u := by
  let v (k) : Poly := X (u k)
  have eq := Matrix.det_permute (Equiv.swap i j) (Matrix.vandermonde v)
  rw [Equiv.Perm.sign_swap ne] at eq
  have re : (Matrix.vandermonde v).submatrix (Equiv.swap i j) id =
      Matrix.vandermonde (v ∘ Equiv.swap i j) := rfl
  rw [re,Matrix.det_vandermonde,Matrix.det_vandermonde] at eq
  simpa [clique,v] using eq

theorem turn_clique (k : I) (u : Fin 6 → Cell) :
    rename perm (rename (shift k) (clique u : Poly)) = clique (perm ∘ shift k ∘ u) := by
  simp [clique,Function.comp_def]

noncomputable def rows (k : I) : Poly := rename (shift k) (clique rowNodes)
noncomputable def cols (k : I) : Poly := rename (shift k) (clique colNodes)
noncomputable def cross (k : I) : Poly := ∏ j, (X (right j)-X (left k))

theorem split : polynomial = (∏ k, rows k) * (∏ k, cols k) * ∏ k, cross k := by
  have eq (k : I) : rename (shift k) (∏ j, (X (right j)-X (left 0)) : Poly) = cross k := by
    have r := Equiv.prod_comp (plus k) (fun j => (X (right j)-X (left k) : Poly))
    have b : shift k (left 0)=left k := (shifted_slots.1 k).1
    simp only [map_prod,map_sub,rename_X,b]
    exact r
  simp only [polynomial,norm,block,map_mul,eq,prod_mul_distrib,rows,cols]

theorem sign : rename perm polynomial = -polynomial := by
  have rowEq (k : I) : rename perm (rows k) = rows (flip k) := by
    have a : perm ∘ shift k ∘ rowNodes = shift (flip k) ∘ rowNodes ∘
        (if k=0 then ![0,5,1,2,3,4] else if k=1 then ![0,2,3,4,5,1] else id) := by
      funext i
      fin_cases k <;> fin_cases i <;> decide
    rw [rows,turn_clique,a,rows]
    have b : ∀ t : I, rename (shift t) (clique rowNodes : Poly) = clique (shift t ∘ rowNodes) := by
      intro t
      simp [clique,Function.comp_def]
    rw [b]
    generalize shift (flip k) = g
    let u := g ∘ rowNodes
    have rotate (q : Fin 6 → Fin 6) (e : Equiv.Perm (Fin 6)) (same : ∀ i, e i=q i) (sg : e.sign=1) :
        (clique (g ∘ rowNodes ∘ q) : Poly) = clique (g ∘ rowNodes) := by
      let v (k) : Poly := X (u k)
      have eq := Matrix.det_permute e (Matrix.vandermonde v)
      have re : (Matrix.vandermonde v).submatrix e id = Matrix.vandermonde (v ∘ e) := rfl
      rw [re,Matrix.det_vandermonde,Matrix.det_vandermonde,sg] at eq
      simpa [clique,v,u,same] using eq
    split_ifs
    · exact rotate _ (Equiv.ofBijective ![0,5,1,2,3,4] (by unfold Function.Bijective Function.Injective Function.Surjective; decide)) (by decide) (by decide)
    · exact rotate _ (Equiv.ofBijective ![0,2,3,4,5,1] (by unfold Function.Bijective Function.Injective Function.Surjective; decide)) (by decide) (by decide)
    · rfl
  have colEq (k : I) : rename perm (cols k) = -cols k := by
    have a : perm ∘ shift k ∘ colNodes = (shift k ∘ colNodes) ∘ rowSwap k := by
      funext i
      fin_cases k <;> fin_cases i <;> decide
    rw [cols,turn_clique,a,rowSwap,swap_clique _ _ _ (by fin_cases k <;> decide)]
    simp [clique,Function.comp_def]
  have crossEq (k : I) : rename perm (cross k)=cross (flip k) := by
    have a : ∀ i, perm (right i)=right i := by decide
    have b : ∀ i, perm (left i)=left (flip i) := by decide
    simp [cross,a,b]
  rw [split,map_mul,map_mul,map_prod,map_prod,map_prod]
  simp only [rowEq,colEq,crossEq,Equiv.prod_comp flip rows,Equiv.prod_comp flip cross]
  rw [prod_neg]
  simp [I,pow_succ]

end MathPapers.Combinatorics.BKWElevenFiveSwap
