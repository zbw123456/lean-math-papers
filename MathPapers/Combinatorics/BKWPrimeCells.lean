import MathPapers.Combinatorics.BKWPrimeNorm
import MathPapers.Combinatorics.BKWPrimeFoldedTerms
import MathPapers.Combinatorics.BKWPrimeFoldedOffsets

/-! Simultaneously translating the two endpoint indices partitions the total
graph of the balanced complete bipartite graph into repeated row stars,
column stars and vertex conflicts. -/
namespace MathPapers.Combinatorics.BKWPrimeCells

open Finset MvPolynomial BKWPrimeNorm BKWPrimeFoldedTerms
open scoped BigOperators

abbrev Index (n : ℕ) := Fin (n+1)
abbrev Object (n : ℕ) := Cell n (Slot n)

variable {n : ℕ}

def leftNode (i : Index n) : Object n := (i,left)
def rightNode (j : Index n) : Object n := (j,right)
def eSlot : Index n → Slot n := Fin.cons diagonal offset
def edgeNode (i j : Index n) : Object n := (i,eSlot (j-i))
def rowNodes (n : ℕ) : Fin (n+2) → Object n := Fin.cons (leftNode 0) (edgeNode 0)
def colNodes (n : ℕ) : Fin (n+2) → Object n := Fin.cons (rightNode 0) (fun i => edgeNode i 0)

noncomputable def star {R : Type*} [CommRing R] (v : Fin (n+2) → Object n) : MvPolynomial (Object n) R :=
  ∏ i, ∏ j ∈ Ioi i, (X (v j) - X (v i))

noncomputable def block (n : ℕ) {R : Type*} [CommRing R] : MvPolynomial (Object n) R :=
  star (rowNodes n) * star (colNodes n) * ∏ j, (X (rightNode j)-X (leftNode 0))

noncomputable def polynomial (n : ℕ) : MvPolynomial (Object n) ℤ := norm (block n)

theorem negate_index (i : Fin n) : -i.succ = i.rev.succ := by
  apply (ZMod.finEquiv (n+1)).injective
  rw [map_neg]
  exact (BKWPrimeFoldedOffsets.negate_offset i).symm

theorem folded_nodes : (Prod.snd ∘ rowNodes n = row n) ∧
    Prod.snd ∘ colNodes n = col (Fin.revPerm (n:=n)) := by
  constructor <;> funext i <;> refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change eSlot (j-0) = eSlot j
    rw [sub_zero]
  · rfl
  · change eSlot (0-j) = (Fin.cons (α:=fun _ => Slot n) diagonal (fun k => offset (Fin.revPerm k))) j
    rw [zero_sub]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [neg_zero]; rfl
    · rw [negate_index]; rfl

theorem fold_block : rename Prod.snd (block n : MvPolynomial (Object n) (ZMod (n+1))) =
    folded (Fin.revPerm (n:=n)) := by
  have re (v : Fin (n+2) → Object n) : rename Prod.snd (star (R := ZMod (n+1)) v) = clique (Prod.snd ∘ v) := by
    simp [star,clique,Function.comp_def]
  simp [block,re,folded_nodes.1,folded_nodes.2,folded,rightNode,leftNode]

theorem reduce_mod_prime [Fact (n+1).Prime] :
    (((polynomial n).coeff (lift (target n)) : ℤ) : ZMod (n+1)) = (folded (Fin.revPerm (n:=n))).coeff (target n) := by
  let h := Int.castRingHom (ZMod (n+1))
  have cs (v : Fin (n+2) → Object n) : map h (star (R:=ℤ) v) = star (R:=ZMod (n+1)) v := by simp [star]
  have cb : map h (block n) = (block n : MvPolynomial (Object n) (ZMod (n+1))) := by simp [block,cs]
  have cp : map h (polynomial n) = norm (block n : MvPolynomial (Object n) (ZMod (n+1))) := by
    simp [polynomial,norm,map_rename,cb]
  change h ((polynomial n).coeff (lift (target n))) = _
  rw [←coeff_map,cp,coeff_fold,fold_block]

end MathPapers.Combinatorics.BKWPrimeCells
