import MathPapers.Combinatorics.BKWMixedChainReduction

/-! Hall's test for the four remaining items after preassigning a spoke. -/
namespace MathPapers.Combinatorics.BKWMixedCornerHall
open Finset
variable {I : Type} [DecidableEq I]

def Match (B : Finset I) (P : I → Finset ℕ) :=
  ∃ f : I → ℕ, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ P i

theorem test (B : Finset I) (P : I → Finset ℕ) {x y : I}
    (four : B.card = 4) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (small : ∀ i ∈ B, 2 ≤ (P i).card) (a : 3 ≤ (P x).card) (b : 3 ≤ (P y).card) :
    Match B P ↔ 4 ≤ (B.biUnion P).card := by
  constructor
  · rintro ⟨f,inj,mem⟩
    have le : B.image f ⊆ B.biUnion P := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨i,hi,mem i hi⟩
    simpa [card_image_of_injOn inj,four] using card_le_card le
  intro wide
  let F : ↥B → Finset ℕ := fun i => P i
  have hall (A : Finset ↥B) : A.card ≤ (A.biUnion F).card := by
    by_cases full : A = univ
    · subst A
      have sub : B.biUnion P ⊆ univ.biUnion F := by
        intro z hz
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
        exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,h⟩
      simpa only [card_univ,Fintype.card_coe,four] using wide.trans (card_le_card sub)
    have less : A.card < 4 := by
      simpa [four] using card_lt_card (ssubset_univ_iff.mpr full)
    have le (i) (hi : i ∈ A) : (P i.val).card ≤ (A.biUnion F).card :=
      card_le_card fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    let u : ↥B := ⟨x,hx⟩
    let v : ↥B := ⟨y,hy⟩
    by_cases au : u ∈ A
    · exact le_trans (by omega : A.card ≤ 3) (a.trans (le u au))
    by_cases av : v ∈ A
    · exact le_trans (by omega : A.card ≤ 3) (b.trans (le v av))
    rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have bound := card_le_univ (insert u (insert v A))
    have nv : u ≠ v := fun h => ne (congrArg Subtype.val h)
    rw [card_insert_of_not_mem (by simp [nv,au]),card_insert_of_not_mem av,Fintype.card_coe,four] at bound
    exact le_trans (by omega : A.card ≤ 2) ((small i i.property).trans (le i hi))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let g (i : I) := if h : i ∈ B then f ⟨i,h⟩ else 0
  refine ⟨g,?_,?_⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val (inj (show f ⟨i,hi⟩ = f ⟨j,hj⟩ by
      simpa [g,show i ∈ B from hi,show j ∈ B from hj] using eq))
  · intro i hi; simpa [g,hi,F] using mem ⟨i,hi⟩

def after (P : I → Finset ℕ) (x : I) (t : ℕ) (i : I) :=
  if i = x then P i else (P i).erase t

def Room (B : Finset I) (P : I → Finset ℕ) (x y : I) :=
  B.card = 4 ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧
  (∀ i ∈ B, 3 ≤ (P i).card) ∧ 4 ≤ (P y).card

theorem criterion (B : Finset I) (P : I → Finset ℕ) {x y : I} (r : Room B P x y) (t : ℕ) :
    Match B (after P x t) ↔ 4 ≤ (B.biUnion (after P x t)).card := by
  obtain ⟨four,hx,hy,ne,all,b⟩ := r
  apply test B _ four hx hy ne
  · intro i hi
    have := all i hi
    unfold after
    split
    · omega
    exact le_trans (by omega : 2 ≤ (P i).card - 1) (pred_card_le_card_erase ..)
  · simpa [after] using all x hx
  · simp only [after,if_neg ne.symm]
    exact le_trans (by omega : 3 ≤ (P y).card - 1) (pred_card_le_card_erase ..)

end MathPapers.Combinatorics.BKWMixedCornerHall
