import MathPapers.Combinatorics.CGMNTailRectangle
import MathPapers.Combinatorics.CGMNSquareExtension

/-! Among restrictions of the specific CGMN degree profile, the last rows
attain the minimum number of positions requiring the extra colour. -/
namespace MathPapers.Combinatorics.CGMNProfileMinimum
open Finset CGMNTailRectangle
variable {a b r : ℕ}

theorem distinct_sum (s : Finset ℕ) (pos : ∀ x∈s,0<x) :
    s.card*(s.card+1)≤2*∑ x∈s,x := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step v s gt ih =>
    have hv := pos v (mem_insert_self ..)
    have old := ih (fun x hx => pos x (mem_insert_of_mem hx))
    have cap : s ⊆ Ico 1 v := fun x hx => mem_Ico.mpr ⟨pos x (mem_insert_of_mem hx),gt x hx⟩
    have le := card_le_card cap
    rw [Nat.card_Ico] at le
    have nv : v∉s := fun h => (Nat.lt_irrefl _) (gt v h)
    rw [card_insert_of_not_mem nv,sum_insert nv]
    have lower : s.card+1≤v := by omega
    nlinarith

def highCells (place : Fin a ↪ Fin r) :=
  ∑ i : Fin a,(univ.filter (fun j : Fin (r+1) => JanssenRectangle.high (place i) j=1)).card

theorem lower (place : Fin a ↪ Fin r) : a*(a+1)≤2*highCells place := by
  let f (i : Fin a) := r-(place i).val
  have pos (i) : 0<f i := Nat.sub_pos_of_lt (place i).isLt
  have inj : Function.Injective f := by
    intro i j h
    apply place.injective
    apply Fin.ext
    have := (place i).isLt
    have := (place j).isLt
    dsimp [f] at h
    omega
  have h := distinct_sum (univ.image f) (by intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact pos i)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,sum_image (fun _ _ _ _ eq => inj eq)] at h
  simpa only [highCells,CGMNSquareExtension.high_count] using h

theorem attained (a b : ℕ) : 2*highCells (tail (a:=a) b)=a*(a+1) := by
  simpa only [highCells,tail_high] using total a b

theorem minimum (a b : ℕ) (place : Fin a ↪ Fin (b+a)) :
    highCells (tail (a:=a) b)≤highCells place := by
  have := attained a b
  have := lower place
  omega

end MathPapers.Combinatorics.CGMNProfileMinimum
