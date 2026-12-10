import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-! Two-color lists along a path. A change of palette leaves at most one
forbidden pair of endpoint choices. -/
namespace MathPapers.Combinatorics.ERTPathLists

variable {C : Type*}

abbrev Palette (C : Type*) := Bool ↪ C
abbrev Relation := Bool → Bool → Prop

def wide (R : Relation) := ∀ i j k l, ¬R i j → ¬R k l → i = k ∧ j = l

def matching (R : Relation) := ∃ f : Equiv.Perm Bool, ∀ i, R i (f i)

def compose (R S : Relation) : Relation := fun i j => ∃ k, R i k ∧ S k j

def step (P Q : Palette C) : Relation := fun i j => P i ≠ Q j

def path (P : Palette C) : List (Palette C) → Palette C → Relation
  | [], Q => step P Q
  | T :: ts, Q => compose (step P T) (path T ts Q)

theorem step_matching (P Q : Palette C) : matching (step P Q) := by
  classical
  by_cases straight : ∀ i, P i ≠ Q i
  · exact ⟨Equiv.refl _,straight⟩
  push_neg at straight
  obtain ⟨i,hi⟩ := straight
  refine ⟨(⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Equiv.Perm Bool),?_⟩
  intro j eq
  change P j = Q (!j) at eq
  cases i <;> cases j <;> dsimp only [Bool.not] at eq
  · exact Bool.noConfusion (Q.injective (hi.symm.trans eq))
  · exact Bool.noConfusion (P.injective (eq.trans hi.symm))
  · exact Bool.noConfusion (P.injective (eq.trans hi.symm))
  · exact Bool.noConfusion (Q.injective (hi.symm.trans eq))

theorem compose_matching {R S : Relation} (hr : matching R) (hs : matching S) :
    matching (compose R S) := by
  obtain ⟨f,h⟩ := hr
  obtain ⟨g,h'⟩ := hs
  exact ⟨f.trans g,fun i => ⟨f i,h i,h' _⟩⟩

theorem path_matching (P : Palette C) (ts : List (Palette C)) (Q : Palette C) :
    matching (path P ts Q) := by
  induction ts generalizing P with
  | nil => exact step_matching P Q
  | cons T ts ih => exact compose_matching (step_matching P T) (ih T)

theorem wide_left {R S : Relation} (hr : wide R) (hs : matching S) : wide (compose R S) := by
  obtain ⟨f,m⟩ := hs
  intro i j k l h h'
  have lift (x y) (forbid : ¬compose R S x y) : ¬R x (f.symm y) := fun ok =>
    forbid ⟨_,ok,by simpa using m (f.symm y)⟩
  obtain ⟨a,b⟩ := hr _ _ _ _ (lift _ _ h) (lift _ _ h')
  exact ⟨a,f.symm.injective b⟩

theorem wide_right {R S : Relation} (hr : matching R) (hs : wide S) : wide (compose R S) := by
  obtain ⟨f,m⟩ := hr
  intro i j k l h h'
  have lift (x y) (forbid : ¬compose R S x y) : ¬S (f x) y := fun ok => forbid ⟨_,m _,ok⟩
  obtain ⟨a,b⟩ := hs _ _ _ _ (lift _ _ h) (lift _ _ h')
  exact ⟨f.injective a,b⟩

theorem step_wide {P Q : Palette C} (diff : Set.range P ≠ Set.range Q) : wide (step P Q) := by
  classical
  intro i j k l h h'
  have a : P i = Q j := not_ne_iff.mp h
  have b : P k = Q l := not_ne_iff.mp h'
  by_cases e : i=k
  · exact ⟨e,Q.injective (a.symm.trans ((congrArg P e).trans b))⟩
  have ne : j ≠ l := fun s => e (P.injective (a.trans ((congrArg Q s).trans b.symm)))
  exfalso
  apply diff
  ext c
  constructor
  · rintro ⟨z,rfl⟩
    have choices : z=i ∨ z=k := by cases z <;> cases i <;> cases k <;> simp_all
    rcases choices with rfl | rfl
    · exact ⟨j,a.symm⟩
    · exact ⟨l,b.symm⟩
  · rintro ⟨z,rfl⟩
    have choices : z=j ∨ z=l := by cases z <;> cases j <;> cases l <;> simp_all
    rcases choices with rfl | rfl
    · exact ⟨i,a⟩
    · exact ⟨k,b⟩

theorem path_wide_or_uniform (P : Palette C) (ts : List (Palette C)) (Q : Palette C) :
    wide (path P ts Q) ∨ (Set.range P = Set.range Q ∧ ∀ T ∈ ts, Set.range P = Set.range T) := by
  classical
  induction ts generalizing P with
  | nil =>
    by_cases h : Set.range P = Set.range Q
    · exact Or.inr ⟨h,by simp⟩
    · exact Or.inl (step_wide h)
  | cons T ts ih =>
    by_cases h : Set.range P = Set.range T
    · obtain w | ⟨hq,ht⟩ := ih T
      · exact Or.inl (wide_right (step_matching P T) w)
      · exact Or.inr ⟨h.trans hq,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) (fun e => h.trans (ht _ e))⟩
    · exact Or.inl (wide_left (step_wide h) (path_matching T ts Q))

def finalColor (steps : ℕ) (a b : C) : C := if steps % 2 = 0 then a else b

theorem finalColor_succ (n : ℕ) (a b : C) : finalColor (n+1) a b = finalColor n b a := by
  by_cases h : n%2=0 <;> simp [finalColor,h,show (n+1)%2=0 ↔ ¬n%2=0 by omega]

theorem uniform_path {P Q : Palette C} (ts : List (Palette C)) (a b : C) (ne : a ≠ b)
    (each : ∀ T ∈ ts, a ∈ Set.range T ∧ b ∈ Set.range T) {i j : Bool}
    (first : P i = a) (last : Q j = finalColor (ts.length+1) a b) : path P ts Q i j := by
  induction ts generalizing P a b i with
  | nil =>
    change P i ≠ Q j
    simpa [first,last,finalColor] using ne
  | cons T ts ih =>
    obtain ⟨k,eq⟩ := (each T (by simp)).2
    refine ⟨k,?_,ih b a ne.symm (fun U h => (each U (List.mem_cons_of_mem _ h)).symm) eq ?_⟩
    · simpa [step,first,eq] using ne
    · simpa [List.length_cons,finalColor_succ] using last

end MathPapers.Combinatorics.ERTPathLists
