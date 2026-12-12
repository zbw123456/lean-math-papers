import MathPapers.Combinatorics.BKWCubicPatterns

/-! A row of degree at most four in a four-by-five board has a missing
column. Sorting the four missing columns by multiplicity gives the five
integer partitions of four. -/
set_option Elab.async false

namespace MathPapers.Combinatorics.BKWFourFivePatterns
open Finset

def mask : Fin 5 → Fin 4 → Fin 5 := ![![0,0,0,0],![0,0,0,1],![0,0,1,1],![0,0,1,2],![0,1,2,3]]

def below {n : ℕ} (key : Fin n → ℕ) (i : Fin n) := univ.filter (fun j => key j < key i)

def orderRank {n : ℕ} (key : Fin n → ℕ) (i : Fin n) : Fin n :=
  ⟨(below key i).card,by
    have h : below key i ⊂ (univ : Finset (Fin n)) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eq => by
      have hi : i∈below key i := eq.symm ▸ (mem_univ i : i∈univ)
      exact lt_irrefl _ (mem_filter.mp hi).2⟩
    simpa using card_lt_card h⟩

theorem order_strict {n : ℕ} {key : Fin n → ℕ} {i j : Fin n} (lt : key i < key j) :
    orderRank key i < orderRank key j := by
  change (below key i).card < (below key j).card
  apply card_lt_card
  have sub : below key i ⊆ below key j := fun t ht => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans lt⟩
  apply Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
  intro eq
  have h : i∈below key i := eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,lt⟩ : i∈below key j)
  exact lt_irrefl _ (mem_filter.mp h).2

theorem order_injective {n : ℕ} (key : Fin n → ℕ) (inj : Function.Injective key) : Function.Injective (orderRank key) := by
  intro a b eq
  apply inj
  apply le_antisymm <;> apply le_of_not_gt
  · intro lt; exact (ne_of_lt (order_strict lt)) eq.symm
  · intro lt; exact (ne_of_lt (order_strict lt)) eq

def multiplicity (f : Fin 4 → Fin 5) (j : Fin 5) := (univ.filter (fun i => f i=j)).card

def colKey (f : Fin 4 → Fin 5) (j : Fin 5) := 5*(4-multiplicity f j)+j.val

def col (f : Fin 4 → Fin 5) := orderRank (colKey f)

def rowKey (f : Fin 4 → Fin 5) (i : Fin 4) := 4*(col f (f i)).val + i.val

def row (f : Fin 4 → Fin 5) := orderRank (rowKey f)

theorem col_injective (f : Fin 4 → Fin 5) : Function.Injective (col f) := by
  apply order_injective
  intro i j h
  change 5*_+i.val = 5*_+j.val at h
  apply Fin.ext
  omega

theorem row_injective (f : Fin 4 → Fin 5) : Function.Injective (row f) := by
  apply order_injective
  intro i j h
  change 4*_+i.val = 4*_+j.val at h
  apply Fin.ext
  omega

def kind (f : Fin 4 → Fin 5) : Fin 5 :=
  if ∃ j, multiplicity f j=4 then 0 else
  if ∃ j, multiplicity f j=3 then 1 else
  if 2 ≤ (univ.filter (fun j => multiplicity f j=2)).card then 2 else
  if ∃ j, multiplicity f j=2 then 3 else 4

theorem renumber (f : Fin 4 → Fin 5) (k : ℕ) (cap : k≤4) :
    ∃ r : Fin 5 ≃ Fin 5, ∀ i : Fin 4, i.val<k → (r (f i)).val ≤ i.val := by
  induction k with
  | zero => exact ⟨Equiv.refl _,fun i h => by omega⟩
  | succ k ih =>
    obtain ⟨r,old⟩ := ih (by omega)
    let i : Fin 4 := ⟨k,by omega⟩
    let j : Fin 5 := ⟨k,by omega⟩
    by_cases small : (r (f i)).val≤k
    · refine ⟨r,fun x hx => ?_⟩
      by_cases early : x.val<k
      · exact old x early
      · have eq : x=i := Fin.ext (by change x.val=k; omega)
        exact eq ▸ small
    · let e := Equiv.swap (r (f i)) j
      refine ⟨r.trans e,fun x hx => ?_⟩
      by_cases early : x.val<k
      · have before := old x early
        have a : r (f x) ≠ r (f i) := fun h => by rw [h] at before; omega
        have b : r (f x) ≠ j := fun h => by rw [h] at before; change k≤x.val at before; omega
        simpa [e,Equiv.swap_apply_of_ne_of_ne a b] using before
      · have eq : x=i := Fin.ext (by change x.val=k; omega)
        subst x
        simp [e,i,j]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem normalize (f : Fin 4 → Fin 5) (small : ∀ i, (f i).val ≤ i.val) :
    ∀ i, mask (kind f) (row f i) = col f (f i) := by
  have zero : f 0=0 := Fin.ext (Nat.eq_zero_of_le_zero (small 0))
  let a : Fin 2 := ⟨(f 1).val,by have := small 1; change (f 1).val≤1 at this; omega⟩
  let b : Fin 3 := ⟨(f 2).val,by have := small 2; change (f 2).val≤2 at this; omega⟩
  let c : Fin 4 := ⟨(f 3).val,by have := small 3; change (f 3).val≤3 at this; omega⟩
  let make (x : Fin 2) (y : Fin 3) (z : Fin 4) : Fin 4 → Fin 5 :=
    ![0,x.castLE (by decide),y.castLE (by decide),z.castSucc]
  have eq : f=make a b c := by
    funext i
    fin_cases i
    · exact zero
    · rfl
    · rfl
    · rfl
  rw [eq]
  exact (by decide : ∀ x : Fin 2, ∀ y : Fin 3, ∀ z : Fin 4, ∀ i : Fin 4,
    mask (kind (make x y z)) (row (make x y z) i) = col (make x y z) (make x y z i)) a b c

theorem classify (f : Fin 4 → Fin 5) :
    ∃ (h : Fin 5) (l : Fin 4 → Fin 4) (r : Fin 5 → Fin 5), Function.Injective l ∧ Function.Injective r ∧
      ∀ i, mask h (l i)=r (f i) := by
  obtain ⟨e,he⟩ := renumber f 4 le_rfl
  let g := e ∘ f
  exact ⟨kind g,row g,col g ∘ e,row_injective g,(col_injective g).comp e.injective,
    normalize g (fun i => he i i.isLt)⟩

end MathPapers.Combinatorics.BKWFourFivePatterns
