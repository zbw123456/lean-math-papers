import MathPapers.Combinatorics.BKWElevenFiveTriangleGrid
import MathPapers.Combinatorics.BKWElevenFiveSplice

/-! A common square indexing for all six polynomial choices. The three
displaced edges occupy (2,0), (3,1), (4,2) in this indexing. -/
namespace MathPapers.Combinatorics.BKWElevenFiveTriangleSlots
open Finset BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph
open BKWElevenFiveDelta BKWElevenFiveCut BKWElevenFiveTriangle BKWElevenFiveTriangleGrid
open BKWElevenFiveSplice (Tag)
open BKWElevenFiveSplice.Tag

def R : Fin 3 → I → I :=
  ![![4,1,0,2,3],![1,3,0,2,4],![3,4,0,2,1]]
def K : Fin 2 → I → I := ![![0,2,3,1,4],![1,2,3,0,4]]

def cell (i : Fin 2) (j : Fin 3) : Tag → Cell
  | l x => left (R j x)
  | r y => right (K i y)
  | e x y => edge (R j x) (K i y)

def triangle (x y : I) := (x=2 ∧ y=0) ∨ (x=3 ∧ y=1) ∨ (x=4 ∧ y=2)
instance (x y : I) : Decidable (triangle x y) := by unfold triangle; infer_instance

def clash : Tag → Tag → Prop
  | l _, l _ | r _, r _ => False
  | l _, r _ | r _, l _ => True
  | l x, e u _ | e u _, l x => x=u
  | r y, e _ v | e _ v, r y => y=v
  | e x y, e u v => (x=u ∧ y≠v) ∨ (y=v ∧ x≠u ∧ (y≠2 ∨ (x≠4 ∧ u≠4))) ∨
      (triangle x y ∧ triangle u v ∧ x≠u)

instance (x y : Tag) : Decidable (clash x y) := by cases x <;> cases y <;> unfold clash <;> infer_instance

theorem col_test : ∀ i j x u y, x≠u → (y≠2 ∨ (x≠4 ∧ u≠4)) →
    allowed (K i y) ((R j x-K i y).succ) ((R j u-K i y).succ) ∨
    (cell i j (e x y)=third j ∧ cell i j (e u y)=second j) ∨
    (cell i j (e x y)=second j ∧ cell i j (e u y)=third j) := by decide

theorem good (i : Fin 2) (j : Fin 3) (f : Cell → ℕ) (g : Good i j f) :
    ∀ x y, clash x y → f (cell i j x)≠f (cell i j y) := by
  have row (x y) : f (cell i j (e x y))≠f (cell i j (l x)) := by
    simp only [cell]
    rw [←(shifted_slots.2.1 _ _).1,←(shifted_slots.1 _).1]
    exact g.row _ _ _ (Fin.succ_ne_zero _)
  have col (x y) : f (cell i j (e x y))≠f (cell i j (r y)) := by
    simp only [cell]
    rw [←(shifted_slots.2.1 _ _).2,←(shifted_slots.1 _).2]
    exact g.col _ _ _ ((by decide : ∀ k a : I, allowed k a.succ 0) _ _)
  have extras : cell i j (e 2 0)=Y i ∧ cell i j (e 3 1)=Z ∧ cell i j (e 4 2)=pivot j :=
    (by decide : ∀ i j, cell i j (e 2 0)=Y i ∧ cell i j (e 3 1)=Z ∧ cell i j (e 4 2)=pivot j) i j
  intro x z
  cases x with
  | l a =>
    cases z with
    | l _ => exact False.elim
    | r b => exact fun _ => g.across _ _
    | e u v => intro h; change a=u at h; subst u; exact (row a v).symm
  | r b =>
    cases z with
    | l a => exact fun _ => (g.across _ _).symm
    | r _ => exact False.elim
    | e u v => intro h; change b=v at h; subst v; exact (col u b).symm
  | e x y =>
    cases z with
    | l a => intro h; change a=x at h; subst a; exact row x y
    | r b => intro h; change b=y at h; subst b; exact col x y
    | e u v =>
      unfold clash
      rintro (⟨rfl,ne⟩|⟨rfl,ne,out⟩|⟨a,b,ne⟩)
      · simp only [cell]
        rw [←(shifted_slots.2.1 _ _).1,←(shifted_slots.2.1 _ _).1]
        apply g.row
        exact (by decide : ∀ i j x y v, y≠v → (K i y-R j x).succ≠(K i v-R j x).succ) i j x y v ne
      · rcases col_test i j x u y ne out with h|⟨a,b⟩|⟨a,b⟩
        · simp only [cell]
          rw [←(shifted_slots.2.1 _ _).2,←(shifted_slots.2.1 _ _).2]
          exact g.col _ _ _ h
        · rw [a,b]; exact g.kept
        · rw [a,b]; exact g.kept.symm
      · rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try contradiction
        all_goals simp only [extras.1,extras.2.1,extras.2.2]
        all_goals first | exact g.one | exact g.two | exact g.three | exact g.one.symm | exact g.two.symm | exact g.three.symm

end MathPapers.Combinatorics.BKWElevenFiveTriangleSlots
