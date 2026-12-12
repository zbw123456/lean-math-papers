import MathPapers.Combinatorics.BKWElevenFiveLists
import MathPapers.Combinatorics.BKWElevenFiveHosts

/-! Move the edges of a small column to the empty cells in the square,
keeping their old conflicts by two extra comparisons. -/
namespace MathPapers.Combinatorics.BKWElevenFiveSplice
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWElevenFivePartitions BKWElevenFiveHosts BKWPartialHost

inductive Tag
  | l : I → Tag
  | r : I → Tag
  | e : I → I → Tag
open Tag

def clash : Tag → Tag → Prop
  | l _, l _ | r _, r _ => False
  | l _, r _ | r _, l _ => True
  | l i, e k _ | e k _, l i => i=k
  | r j, e _ t | e _ t, r j => j=t
  | e i j, e k t => (i=k ∧ j≠t) ∨ (j=t ∧ i≠k) ∨
      ((i=3 ∨ i=2) ∧ j=0 ∧ k=4 ∧ t=1) ∨ ((k=3 ∨ k=2) ∧ t=0 ∧ i=4 ∧ j=1)

instance (x y : Tag) : Decidable (clash x y) := by cases x <;> cases y <;> unfold clash <;> infer_instance

def slot : Item 11 25 → Tag
  | .inl x => ![l 0,l 1,l 2,l 3,l 4,r 0,r 0,r 1,r 2,r 3,r 4] x
  | .inr z => let p := (finProdFinEquiv.symm z : I × I)
              e p.1 (if p.1=4 then Equiv.swap 0 1 p.2 else p.2)

def orig : Tag → Item 11 25
  | l x => .inl ⟨x.val,by omega⟩
  | r x => .inl ⟨x.val+6,by omega⟩
  | e i j => .inr (finProdFinEquiv (i,if i=4 then Equiv.swap 0 1 j else j))

theorem back : ∀ i : Item 11 25, i≠.inl 5 → orig (slot i)=i := by decide

set_option maxHeartbeats 1600000 in
theorem compat : ∀ h : Kind, h=3 ∨ h=4 → ∀ i j, i≠.inl 5 → j≠.inl 5 →
    conflict (host h) i j → clash (slot i) (slot j) := by decide

theorem color (P : Tag → Finset ℕ) (hl : ∀ i, 7≤(P (l i)).card) (hr : ∀ j, 7≤(P (r j)).card)
    (he : ∀ i j, 6≤(P (e i j)).card) :
    ∃ f : Tag → ℕ, (∀ x, f x∈P x) ∧ ∀ x y, clash x y → f x≠f y := by
  obtain ⟨w,ac,bc⟩ := BKWElevenFiveLists.stronger (fun i => P (l i)) (fun j => P (r j))
    (fun i j => P (e i j)) hl hr he
  let f : Tag → ℕ := fun x => match x with | l i => w.l i | r j => w.b j | e i j => w.e i j
  refine ⟨f,?_,?_⟩
  · intro x
    cases x with
    | l i => exact w.lm i
    | r j => exact w.bm j
    | e i j => exact w.em i j
  · intro x y
    cases x with
    | l i =>
      cases y with
      | l _ => exact False.elim
      | r j => exact fun _ => w.across i j
      | e k t => intro h; change i=k at h; subst k; exact (w.atLeft i t).symm
    | r j =>
      cases y with
      | l i => exact fun _ => (w.across i j).symm
      | r _ => exact False.elim
      | e k t => intro h; change j=t at h; subst t; exact (w.atRight k j).symm
    | e i j =>
      cases y with
      | l k => intro h; change k=i at h; subst k; exact w.atLeft i j
      | r t => intro h; change t=j at h; subst t; exact w.atRight i j
      | e k t =>
        unfold clash
        rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨h,rfl,rfl,rfl⟩|⟨h,rfl,rfl,rfl⟩)
        · exact (w.inRow i).ne h
        · exact (w.inColumn j).ne h
        · rcases h with rfl|rfl
          · exact ac
          · exact bc
        · rcases h with rfl|rfl
          · exact ac.symm
          · exact bc.symm

theorem mixed (h : Kind) (ok : h=3 ∨ h=4) : mixedChoosable (host h) 7 6 := by
  intro V E hv he
  let P (x) := (lists V E (orig x)).toFinset
  obtain ⟨f,mem,sep⟩ := color P (fun i => hv ⟨i.val,by omega⟩) (fun j => hv ⟨j.val+6,by omega⟩)
    (fun i j => he (finProdFinEquiv (i,if i=4 then Equiv.swap 0 1 j else j)))
  apply one_last (host h) V E (.inl 5) (f ∘ slot)
  · constructor
    · intro i hi
      have eq := back i (mem_erase.mp hi).1
      simpa only [P,eq,Function.comp_apply] using mem (slot i)
    · exact fun i hi j hj rel => sep _ _ (compat h ok i j (mem_erase.mp hi).1 (mem_erase.mp hj).1 rel)
  · apply lt_of_lt_of_le _ (hv 5)
    rcases ok with rfl|rfl <;> decide

end MathPapers.Combinatorics.BKWElevenFiveSplice
