import MathPapers.Combinatorics.BKWFourMissing
import MathPapers.Combinatorics.BKWGridDifference

/-! The 64 conflicts on the left vertices and the edges of K₄,₄, and
the 32 conflicts at the four right vertices, which separate into columns. -/
namespace MathPapers.Combinatorics.BKWFourPolynomial

open Finset MvPolynomial BKWFourWeights BKWFourMissing
open scoped BigOperators

abbrev Core := Fin 20
abbrev Node := Core ⊕ Fin 4

def left : Fin 4 → Core := ![0,1,2,3]
def edge : Fin 4 → Fin 4 → Core := ![![4,5,6,7],![8,9,10,11],![12,13,14,15],![16,17,18,19]]

def rank (i : Core) : ℕ := if i.val < 4 then 3 else 4

def conflicts : List (Core × Core) := [(4, 0), (5, 0), (5, 4), (6, 0), (6, 4), (6, 5), (7, 0), (7, 4), (7, 5), (7, 6), (8, 1), (8, 4), (9, 1), (9, 8), (9, 5), (10, 1), (10, 8), (10, 9), (10, 6), (11, 1), (11, 8), (11, 9), (11, 10), (11, 7), (12, 2), (12, 4), (12, 8), (13, 2), (13, 12), (13, 5), (13, 9), (14, 2), (14, 12), (14, 13), (14, 6), (14, 10), (15, 2), (15, 12), (15, 13), (15, 14), (15, 7), (15, 11), (16, 3), (16, 4), (16, 8), (16, 12), (17, 3), (17, 16), (17, 5), (17, 9), (17, 13), (18, 3), (18, 16), (18, 17), (18, 6), (18, 10), (18, 14), (19, 3), (19, 16), (19, 17), (19, 18), (19, 7), (19, 11), (19, 15)]

def coreValue (x : Core → ℤ) := (conflicts.map (fun uv => x uv.1 - x uv.2)).prod

noncomputable def gap (x y : Node) : MvPolynomial Node ℤ := X x - X y

noncomputable def corePolynomial := (conflicts.map (fun uv => gap (.inl uv.1) (.inl uv.2))).prod

noncomputable def polynomial : MvPolynomial Node ℤ :=
  corePolynomial * ∏ j : Fin 4,
    (∏ i : Fin 4, gap (.inr j) (.inl (edge i j))) * ∏ i : Fin 4, gap (.inr j) (.inl (left i))

theorem eval_eq (x : Node → ℤ) : eval x polynomial =
    coreValue (fun i => x (.inl i)) * ∏ j : Fin 4,
      (∏ i : Fin 4, (x (.inr j) - x (.inl (edge i j)))) * ∏ i : Fin 4, (x (.inr j) - x (.inl (left i))) := by
  simp [polynomial,corePolynomial,coreValue,gap,map_list_prod,List.map_map,Function.comp_def]

theorem degree_bound : polynomial.totalDegree ≤ 96 := by
  have one (u v) : (gap u v).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have block (x y : Fin 4 → Node) : (∏ i, gap (x i) (y i)).totalDegree ≤ 4 :=
    (totalDegree_finset_prod _ _).trans ((sum_le_sum (fun i _ => one (x i) (y i))).trans_eq (by simp))
  have cols := totalDegree_finset_prod (univ : Finset (Fin 4))
    (fun j => (∏ i : Fin 4, gap (.inr j) (.inl (edge i j))) * ∏ i : Fin 4, gap (.inr j) (.inl (left i)))
  have cap := (sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ =>
    (totalDegree_mul _ _).trans (add_le_add (block (fun _ => .inr j) (fun i => .inl (edge i j)))
      (block (fun _ => .inr j) (fun i => .inl (left i))))))
  have core (ls : List (Core × Core)) :
      ((ls.map (fun uv => gap (.inl uv.1) (.inl uv.2))).prod).totalDegree ≤ ls.length := by
    induction ls with
    | nil => simp
    | cons hd tl ih =>
        exact (totalDegree_mul _ _).trans ((add_le_add (one _ _) ih).trans (by simp; omega))
  apply (totalDegree_mul _ _).trans
  exact add_le_add (core conflicts) (cols.trans (cap.trans_eq (show (∑ _ : Fin 4, (4+4)) = 32 by decide)))

def degreeAt : Node → ℕ := Sum.elim rank (fun _ => 5)

noncomputable def target : Node →₀ ℕ := Finsupp.equivFunOnFinite.symm degreeAt

theorem target_apply (v : Node) : target v = degreeAt v := Finsupp.equivFunOnFinite_symm_apply_toFun _ _

def options : Node → Type
  | .inl _ => Fin 5
  | .inr _ => Fin 9

instance (v : Node) : Fintype (options v) := by cases v <;> exact inferInstanceAs (Fintype (Fin _))

def point : ∀ i, options i → ℤ
  | .inl _, j => j.val
  | .inr _, j => j.val

def weightAt : ∀ i, options i → ℤ
  | .inl s => BKWGridDifference.weight (rank s)
  | .inr j => BKWFourWeights.weight j

def leading : Node → ℤ := Sum.elim (fun i => (rank i).factorial) (fun _ => 20160)

theorem moments (v : Node) {k : ℕ} (h : k ≤ target v) :
    (∑ z, weightAt v z * point v z ^ k) = if k = target v then leading v else 0 := by
  rw [target_apply] at h ⊢
  cases v with
  | inl i =>
    have r : rank i = 2 ∨ rank i = 3 ∨ rank i = 4 := by unfold rank; split <;> simp
    exact BKWGridDifference.moments r h
  | inr j => exact BKWFourWeights.moments j h

def pair : ((Core → Fin 5) × (Fin 4 → Fin 9)) ≃ (∀ i, options i) where
  toFun p := fun i => Sum.rec (motive := fun i => options i) p.1 p.2 i
  invFun q := (fun i => q (.inl i),fun j => q (.inr j))
  left_inv _ := rfl
  right_inv q := funext (fun i => by cases i <;> rfl)

def coreWeight (c : Core → Fin 5) := ∏ i, BKWGridDifference.weight (rank i) (c i)
def leftColours (c : Core → Fin 5) := fun i => c (left i)
def edgeColours (c : Core → Fin 5) := fun i j => c (edge i j)
def coreScore (c : Core → Fin 5) := coreWeight c * coreValue (fun i => (c i).val)

theorem split_grid :
    (∑ c : ∀ i, options i, (∏ i, weightAt i (c i)) * eval (fun i => point i (c i)) polynomial) =
      ∑ c, coreScore c * ∏ j, column j (leftColours c) (fun i => edgeColours c i j) := by
  rw [←pair.sum_comp (fun c => (∏ i, weightAt i (c i)) * eval (fun i => point i (c i)) polynomial),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  let localValue (j : Fin 4) (z : Fin 9) := (∏ i : Fin 4, ((z.val : ℤ)-(c (edge i j)).val)) *
    ∏ i : Fin 4, ((z.val : ℤ)-(c (left i)).val)
  have columnSum (j) : column j (leftColours c) (fun i => edgeColours c i j) =
      ∑ z, weight j z * localValue j z := by simp [column,localValue,leftColours,edgeColours,mul_assoc]
  simp_rw [columnSum]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Fintype.prod_sum_type,eval_eq,Finset.prod_mul_distrib (f := fun i => weight i (b i)) (g := fun i => localValue i (b i))]
  change ((coreWeight c)*(∏ j, weight j (b j))) *
    (coreValue (fun i => (c i).val) * ∏ j, localValue j (b j)) =
    (coreWeight c*coreValue (fun i => (c i).val)) * ((∏ j, weight j (b j)) * ∏ j, localValue j (b j))
  ring

end MathPapers.Combinatorics.BKWFourPolynomial
