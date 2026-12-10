import MathPapers.Combinatorics.ERTPathLists
import Mathlib.Data.Fintype.Prod

/-! Erdős–Rubin–Taylor: three internally disjoint paths of lengths 2, 2, 2m. -/
namespace MathPapers.Combinatorics.ERTThetaPairs

open Finset ERTPathLists
variable {C : Type*}

theorem three_wide {R S T : Relation} (hr : wide R) (hs : wide S) (ht : wide T) :
    ∃ i j, R i j ∧ S i j ∧ T i j := by
  classical
  let bad (F : Relation) := (univ : Finset (Bool × Bool)).filter (fun x => ¬F x.1 x.2)
  have bound (F : Relation) (w : wide F) : (bad F).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨i,j⟩ h ⟨k,l⟩ h'
    exact Prod.ext_iff.mpr (w i j k l (mem_filter.mp h).2 (mem_filter.mp h').2)
  by_contra! h
  have all : (univ : Finset (Bool × Bool)) ⊆ (bad R ∪ bad S) ∪ bad T := by
    rintro ⟨i,j⟩ _
    specialize h i j
    simp [bad]
    tauto
  have b := Finset.card_le_card all
  have b₁ := Finset.card_union_le (bad R) (bad S)
  have b₂ := Finset.card_union_le (bad R ∪ bad S) (bad T)
  have := bound R hr
  have := bound S hs
  have := bound T ht
  change 4 ≤ ((bad R ∪ bad S) ∪ bad T).card at b
  omega

theorem outside (P : Palette C) (c : C) : ∃ k, P k ≠ c := by
  by_contra! h
  exact Bool.noConfusion (P.injective ((h false).trans (h true).symm))

theorem short_same (P A Q : Palette C) {i j : Bool} (eq : P i = Q j) : path P [A] Q i j := by
  obtain ⟨k,h⟩ := outside A (Q j)
  exact ⟨k,by simpa only [step,eq] using h.symm,h⟩

theorem ends (P Q A B : Palette C) (ts : List (Palette C)) (even : (ts.length+1)%2=0) :
    ∃ i j, path P [A] Q i j ∧ path P [B] Q i j ∧ path P ts Q i j := by
  classical
  by_cases same : Set.range P = Set.range Q
  · have pick (i : Bool) : ∃ j, Q j = P i := by
      change P i ∈ Set.range Q
      exact same ▸ Set.mem_range_self i
    choose f hf using pick
    have allowed : ∃ i, path P ts Q i (f i) := by
      obtain w | ⟨_,uniform⟩ := path_wide_or_uniform P ts Q
      · by_contra! h
        exact Bool.noConfusion (w _ _ _ _ (h false) (h true)).1
      · refine ⟨false,uniform_path ts (P false) (P true) (P.injective.ne (by decide)) ?_ rfl ?_⟩
        · intro U hU
          rw [← uniform U hU]
          exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩
        · simpa [finalColor,even] using hf false
    obtain ⟨i,h⟩ := allowed
    exact ⟨i, f i,short_same _ _ _ (hf i).symm,short_same _ _ _ (hf i).symm,h⟩
  · have w (l : List (Palette C)) : wide (path P l Q) :=
      (path_wide_or_uniform P l Q).resolve_right (fun hs => same hs.1)
    exact three_wide (w [A]) (w [B]) (w ts)

def middle : (n : ℕ) → (Fin (n+2) → Palette C) → List (Palette C)
  | 0, _ => []
  | n+1, A => A 1 :: middle n (fun x => A x.succ)

theorem middle_length (n : ℕ) (A : Fin (n+2) → Palette C) : (middle n A).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [middle,ih]

theorem realize (n : ℕ) (A : Fin (n+2) → Palette C) {i j : Bool}
    (pathOK : path (A 0) (middle n A) (A (Fin.last (n+1))) i j) :
    ∃ c : Fin (n+2) → C, (∀ a, c a ∈ Set.range (A a)) ∧
      c 0 = A 0 i ∧ c (Fin.last (n+1)) = A (Fin.last (n+1)) j ∧
      ∀ a : Fin (n+1), c a.castSucc ≠ c a.succ := by
  induction n generalizing i with
  | zero =>
    let c : Fin 2 → C := Fin.cases (A 0 i) (fun _ => A 1 j)
    refine ⟨c,?_,rfl,rfl,?_⟩
    · intro a
      refine Fin.cases (Set.mem_range_self i) (fun x => ?_) a
      have ex : x=0 := Subsingleton.elim _ _
      subst x
      exact Set.mem_range_self j
    · intro a
      have e : a=0 := Fin.ext (by have := a.isLt; omega)
      subst a
      exact pathOK
  | succ n ih =>
    obtain ⟨k,first,remain⟩ := pathOK
    obtain ⟨d,mem,start,last,adj⟩ := ih (fun x => A x.succ) remain
    let c : Fin (n+3) → C := Fin.cases (A 0 i) d
    refine ⟨c,?_,rfl,last,?_⟩
    · intro a
      exact Fin.cases (Set.mem_range_self i) (fun x => mem x) a
    · intro a
      refine Fin.cases ?_ (fun x => ?_) a
      · change A 0 i ≠ d 0
        rwa [start]
      · exact adj x

end MathPapers.Combinatorics.ERTThetaPairs
