import MathPapers.Combinatorics.BKWCrownTransport

/-! The proper full-palette grids of the crown are exactly an idempotent Latin square
and a global permutation of its symbols. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralGrid

open Equiv BKWCrownTransport BKWLatinBorder

abbrev Cell (n : ℕ) := (Fin (n+1)) ⊕ ((Fin (n+1)) × (Fin (n+1)))
abbrev Coloring (n : ℕ) := (Cell n) → (Fin (n+1))

variable {n : ℕ}

def right (j : (Fin (n+1))) : (Cell n) := .inl j

def entry (i j : (Fin (n+1))) : (Cell n) := .inr (i,j)

def left (i : (Fin (n+1))) : (Cell n) := entry i i

def column (j i : (Fin (n+1))) : (Cell n) := if i=j then right j else entry i j

def Good {α : Type*} (c : (Cell n) → α) : Prop :=
  (∀ i, Function.Injective (fun j => c (entry i j))) ∧
  (∀ j, Function.Injective (fun i => c (column j i))) ∧
  ∀ i j, i ≠ j → c (left i) ≠ c (right j)

instance goodDecidable (c : (Coloring n)) : Decidable (Good c) := by
  unfold Good Function.Injective
  infer_instance

theorem aligned {c : (Coloring n)} (h : Good c) (i : (Fin (n+1))) : c (left i) = c (right i) := by
  by_contra neq
  have miss (j : (Fin (n+1))) : c (left i) ≠ c (right j) := by
    by_cases eq : i=j
    · simpa only [←eq] using neq
    · exact h.2.2 i j eq
  choose u hu using fun j => Finite.surjective_of_injective (h.2.1 j) (c (left i))
  have off (j : (Fin (n+1))) : u j ≠ j := by
    intro eq
    exact miss j (by simpa only [column,eq,if_pos rfl] using (hu j).symm)
  have read (j : (Fin (n+1))) : c (entry (u j) j) = c (left i) := by simpa only [column,if_neg (off j)] using hu j
  have inj : Function.Injective u := by
    intro j k eq
    apply h.1 (u j)
    exact (read j).trans (by simpa only [←eq] using (read k).symm)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj i
  have eq : j=i := h.1 i (by simpa only [hj,left] using read j)
  exact off j (hj.trans eq.symm)

theorem diagonal_injective {c : (Coloring n)} (h : Good c) : Function.Injective (fun i => c (left i)) := by
  intro i j eq
  by_contra ne
  exact h.2.2 i j ne (eq.trans (aligned h j))

theorem column_entry {c : (Coloring n)} (h : Good c) (i j : (Fin (n+1))) : c (column j i) = c (entry i j) := by
  by_cases eq : i=j
  · subst i
    simpa only [column,if_pos rfl,left] using (aligned h j).symm
  · simp [column,eq]

noncomputable def diagonal (c : {c : (Coloring n) // Good c}) : Perm (Fin (n+1)) :=
  Equiv.ofBijective _ ⟨diagonal_injective c.property,Finite.surjective_of_injective (diagonal_injective c.property)⟩

noncomputable def normalize (c : {c : (Coloring n) // Good c}) : (Idempotent n) := by
  let d := diagonal c
  let a : (Fin (n+1)) → (Fin (n+1)) → (Fin (n+1)) := fun i j => d.symm (c.val (entry i j))
  have rows (i : (Fin (n+1))) : Function.Bijective (a i) :=
    d.symm.bijective.comp ⟨c.property.1 i,Finite.surjective_of_injective (c.property.1 i)⟩
  have cols (j : (Fin (n+1))) : Function.Bijective (fun i => a i j) := by
    have read : (fun i => c.val (entry i j)) = fun i => c.val (column j i) :=
      funext fun i => (column_entry c.property i j).symm
    apply d.symm.bijective.comp
    rw [read]
    exact ⟨c.property.2.1 j,Finite.surjective_of_injective (c.property.2.1 j)⟩
  refine ⟨⟨a,rows,cols⟩,fun i => ?_⟩
  exact d.symm_apply_apply i

def paint (d : Perm (Fin (n+1))) (a : (Idempotent n)) : (Coloring n)
  | .inl j => d j
  | .inr (i,j) => d (a.val.val i j)

theorem paint_column (d : Perm (Fin (n+1))) (a : (Idempotent n)) (i j : (Fin (n+1))) :
    paint d a (column j i) = d (a.val.val i j) := by
  by_cases eq : i=j
  · subst i; simp [column,right,paint,a.property]
  · simp [column,eq,entry,paint]

theorem paint_good (d : Perm (Fin (n+1))) (a : (Idempotent n)) : Good (paint d a) := by
  refine ⟨fun i => d.injective.comp (a.val.property.1 i).1,fun j => ?_,fun i j ne eq => ?_⟩
  · intro i k eq
    simp only [paint_column] at eq
    exact (a.val.property.2 j).1 (d.injective eq)
  · change d (a.val.val i i) = d j at eq
    exact ne ((a.property i).symm.trans (d.injective eq))

noncomputable def gridEquiv : {c : (Coloring n) // Good c} ≃ Perm (Fin (n+1)) × (Idempotent n) where
  toFun c := (diagonal c,normalize c)
  invFun v := ⟨paint v.1 v.2,paint_good ..⟩
  left_inv c := by
    apply Subtype.ext; funext v
    rcases v with j | ⟨i,j⟩
    · exact aligned c.property j
    · exact (diagonal c).apply_symm_apply _
  right_inv v := by
    obtain ⟨d,a⟩ := v
    let c : {c : (Coloring n) // Good c} := ⟨paint d a,paint_good ..⟩
    have eq : diagonal c = d := by
      apply Equiv.ext; intro i
      change d (a.val.val i i) = d i
      rw [a.property]
    apply Prod.ext
    · exact eq
    · apply Subtype.ext; apply Subtype.ext; funext i j
      change (diagonal c).symm (d (a.val.val i j)) = a.val.val i j
      rw [eq,d.symm_apply_apply]

end MathPapers.Combinatorics.BKWCrownGeneralGrid
