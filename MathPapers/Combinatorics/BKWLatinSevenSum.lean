import MathPapers.Combinatorics.BKWLatinSevenCatalogue

/-! Interchange five row labels and the finite catalogues without changing multiplicities. -/
namespace MathPapers.Combinatorics.BKWLatinSevenSum

open BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue Finset
open scoped BigOperators

abbrev Five := Choice 0 × Choice 1 × Choice 2 × Choice 3 × Choice 4

def assemble (x : Five) : Choices :=
  Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2.1
    (Fin.cons x.2.2.2.1 (Fin.cons x.2.2.2.2 (fun i => i.elim0)))))

def parts : Choices ≃ Five where
  toFun x := (x 0,x 1,x 2,x 3,x 4)
  invFun := assemble
  left_inv x := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun k => k.elim0) i
  right_inv _ := rfl

theorem sum_five {α : Type} [AddCommMonoid α] (f : Choices → α) :
    (∑ x : Choices, f x) = ∑ a, ∑ b, ∑ m, ∑ d, ∑ e, f (assemble (a,b,m,d,e)) := by
  rw [←parts.symm.sum_comp f]
  change (∑ x : Five, f (assemble x)) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]

theorem sum_catalogue {α : Type} [AddCommMonoid α] (i : Fin 5) (f : List X → α) :
    (∑ a : Choice i, f (List.ofFn a.val)) = ((quick i).map f).sum := by
  classical
  calc
    _ = ∑ w : {w : List X // w ∈ catalogue i}, f w.val :=
      (catalogueEquiv i).sum_comp (fun w => f w.val)
    _ = ∑ w ∈ (catalogue i).toFinset, f w :=
      (Finset.sum_subtype _ (fun _ => List.mem_toFinset) f).symm
    _ = ((catalogue i).map f).sum := List.sum_toFinset _ (catalogue_nodup i)
    _ = _ := ((quick_perm i).map f).sum_eq.symm

end MathPapers.Combinatorics.BKWLatinSevenSum
