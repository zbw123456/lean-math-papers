import MathPapers.Combinatorics.ACKTransversals
import Mathlib.Algebra.BigOperators.Fin

/-! Cartesian-product lists witnessing the Alon–Cambie–Kang threshold.
Right rows beyond the threshold repeat one fixed transversal. -/
namespace MathPapers.Combinatorics.ACKProductLists
open Finset HMTPartitionLayers ACKTransversals
variable {a b p q : ℕ}

def cell (i : Fin a) (x : Fin p) : ℕ := (finProdFinEquiv (i,x)).val

theorem cell_eq {i j : Fin a} {x y : Fin p} (eq : cell i x = cell j y) : i=j ∧ x=y := by
  have pair := finProdFinEquiv.injective (Fin.ext eq)
  exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩

def block (i : Fin a) := univ.image (cell (p := p) i)

def transversal (g : Fin a → Fin p) := univ.image (fun i => cell i (g i))

def rightRow (hp : 0 < p) (j : Fin b) : Finset ℕ :=
  if h : j.val < p^a then transversal (finFunctionFinEquiv.symm (⟨j.val,h⟩ : Fin (p^a)))
  else transversal (fun _ : Fin a => (⟨0,hp⟩ : Fin p))

theorem block_card (i : Fin a) : (block (p := p) i).card = p := by
  rw [block,card_image_of_injective _ (fun _ _ h => (cell_eq h).2)]
  simp

theorem transversal_card (g : Fin a → Fin p) : (transversal g).card = a := by
  rw [transversal,card_image_of_injective _ (fun _ _ h => (cell_eq h).1)]
  simp

theorem row_card (hp : 0 < p) (j : Fin b) : (rightRow (a := a) hp j).card = a := by
  unfold rightRow
  split <;> apply transversal_card

theorem indexed (wide : p^a ≤ b) (hp : 0 < p) (g : Fin a → Fin p) :
    rightRow (a := a) hp (Fin.castLE wide (finFunctionFinEquiv g)) = transversal g := by
  unfold rightRow
  split
  · exact congrArg transversal (finFunctionFinEquiv.symm_apply_apply g)
  · rename_i h
    exact (h (finFunctionFinEquiv g).isLt).elim

theorem obstruction (wide : p^a ≤ b) (hp : 0 < p) :
    ¬ hits (block (a := a) (p := p)) (rightRow (a := a) (b := b) hp) := by
  rintro ⟨A,left,right⟩
  have pick (i : Fin a) : ∃ z : Fin p, cell i z ∈ A := by
    obtain ⟨v,hv,ha⟩ := left i
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact ⟨z,ha⟩
  choose g good using pick
  obtain ⟨v,hv,out⟩ := right (Fin.castLE wide (finFunctionFinEquiv g))
  rw [indexed wide hp g] at hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact out (good i)

theorem proposition_5 (hp : 0 < p) (wide : p^a ≤ b) : ¬shoreChoosable a b p a := by
  intro ok
  exact obstruction wide hp (ok _ _ (fun i => (block_card i).ge) (fun j => (row_card hp j).ge))

theorem sharp (hp : 0 < p) : shoreChoosable a b p a ↔ b < p^a :=
  ⟨fun ok => by by_contra! h; exact proposition_5 hp h ok,small_sharp hp⟩

theorem fewer (hp : 0 < p) (side : a < q) : shoreChoosable a b p q := by
  intro L R hl hr
  choose f mem using fun i => card_pos.mp (hp.trans_le (hl i))
  refine ⟨chosen f,fun i => ⟨_,mem i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,fun j => ?_⟩
  by_contra! inside
  have lt := lt_of_lt_of_le side (hr j)
  have cap : (chosen f).card ≤ a := by simpa [chosen] using (card_image_le (s := univ) (f := f))
  exact (not_le_of_gt lt) ((card_le_card inside).trans cap)

example : shoreChoosable 3 26 3 3 := sharp (by decide) |>.2 (by decide)
example : ¬shoreChoosable 3 27 3 3 := proposition_5 (by decide) (by decide)
example : shoreChoosable 0 0 1 0 := sharp (by decide) |>.2 (by decide)
example : ¬shoreChoosable 0 1 1 0 := proposition_5 (by decide) (by decide)
example : shoreChoosable 2 100 1 3 := fewer (by decide) (by decide)

end MathPapers.Combinatorics.ACKProductLists
