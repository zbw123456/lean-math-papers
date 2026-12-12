import MathPapers.Combinatorics.BKWMixedChainHall

/-! Synchronise two cliques meeting through a row. A possible outer adjacency is handled too. -/
namespace MathPapers.Combinatorics.BKWMixedChainChoice
open Finset BKWMixedChainHall
variable {I : Type} [DecidableEq I]

def ban (P : Finset ℕ) (c : Bool) (z : ℕ) := if c then P.erase z else P

theorem ban_size (P : Finset ℕ) (c : Bool) (z : ℕ)
    (a : 3 ≤ P.card) (b : c = true → 4 ≤ P.card) : 3 ≤ (ban P c z).card := by
  cases c
  · exact a
  · exact (Nat.sub_le_sub_right (b rfl) 1).trans (pred_card_le_card_erase ..)

theorem outer (X Y : Finset ℕ) (a : 4 ≤ X.card) (b : 4 ≤ Y.card) :
    ∃ p : ℕ, ∀ u v : ℕ, u ≠ v → u ≠ p → 4 ≤ (X.erase u ∪ Y.erase v).card := by
  by_cases sub : X ⊆ Y
  · refine ⟨0,fun u v ne _ => a.trans (card_le_card ?_)⟩
    intro w hw
    by_cases h : w = u
    · exact mem_union_right _ (mem_erase.mpr ⟨h.symm ▸ ne,sub hw⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨h,hw⟩)
  obtain ⟨p,hp,out⟩ := Finset.not_subset.mp sub
  refine ⟨p,fun u v _ ne => ?_⟩
  have strict : Y.erase v ⊂ X.erase u ∪ Y.erase v :=
    (ssubset_iff_of_subset subset_union_right).mpr ⟨p,
      mem_union_left _ (mem_erase.mpr ⟨Ne.symm ne,hp⟩),fun h => out (mem_of_mem_erase h)⟩
  have := card_lt_card strict
  have := pred_card_le_card_erase (s := Y) (a := v)
  omega

theorem guard (X Y R : Finset ℕ) (c : Bool) (a : 3 ≤ X.card) (b : 5 ≤ Y.card)
    (r : 3 ≤ R.card) (more : c = true → 4 ≤ X.card) :
    ∃ t ∈ R, ∃ p : ℕ, ∀ u v, u ≠ v → (c = true → u ≠ p) →
      4 ≤ (ban X c u ∪ (Y.erase t).erase v).card := by
  cases c
  · obtain ⟨t,ht,good⟩ := protect X Y R a b r
    exact ⟨t,ht,0,fun _ v _ _ => good v⟩
  · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < R.card)
    have four : 4 ≤ (Y.erase t).card :=
      (Nat.sub_le_sub_right b 1).trans (pred_card_le_card_erase ..)
    obtain ⟨p,h⟩ := outer X _ (more rfl) four
    exact ⟨t,ht,p,fun u v ne avoid => h u v ne (avoid rfl)⟩

def Room (B : Finset I) (P : I → Finset ℕ) (x y : I) (c : Bool) :=
  B.card = 4 ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧
  (∀ i ∈ B, 3 ≤ (P i).card) ∧ 5 ≤ (P y).card ∧ (c = true → 4 ≤ (P x).card)

def Pick (B : Finset I) (P : I → Finset ℕ) (x : I) (t : ℕ) (f : I → ℕ) :=
  Set.InjOn f B ∧ (∀ i ∈ B, f i ∈ P i) ∧ ∀ i ∈ B, i ≠ x → f i ≠ t

theorem choose (B : Finset I) (P : I → Finset ℕ) {x y : I} (c : Bool)
    (room : Room B P x y c) (t p : ℕ) (Y : Finset ℕ)
    (wide : 3 ≤ Y.card) (sub : Y ⊆ (P y).erase t)
    (pair : 4 ≤ (ban (P x) c p ∪ Y).card) :
    ∃ f, Pick B P x t f ∧ (c = true → f x ≠ p) ∧ f y ∈ Y := by
  obtain ⟨four,hx,hy,ne,all,big,more⟩ := room
  let L (i) := if i = x then ban (P x) c p else if i = y then Y else (P i).erase t
  have ex : L x = ban (P x) c p := if_pos rfl
  have ey : L y = Y := by simp [L,Ne.symm ne]
  have a : 3 ≤ (L x).card := ex.symm ▸ ban_size _ _ _ (all x hx) more
  have b : 3 ≤ (L y).card := by rwa [ey]
  have ok (i) (hi : i ∈ B) : 2 ≤ (L i).card := by
    by_cases ix : i = x
    · subst i; omega
    by_cases iy : i = y
    · subst i; omega
    simp only [L,if_neg ix,if_neg iy]
    exact (Nat.sub_le_sub_right (all i hi) 1).trans (pred_card_le_card_erase ..)
  obtain ⟨f,inj,mem⟩ := hall B L four hx hy ne ok a b (by rwa [ex,ey])
  have fx := mem x hx
  have fy := mem y hy
  rw [ex] at fx
  rw [ey] at fy
  have rest (i) (hi : i ∈ B) (ix : i ≠ x) : f i ∈ (P i).erase t := by
    by_cases iy : i = y
    · subst i; exact sub fy
    simpa [L,ix,iy] using mem i hi
  refine ⟨f,⟨inj,?_,fun i hi ix => (mem_erase.mp (rest i hi ix)).1⟩,?_,fy⟩
  · intro i hi
    by_cases ix : i = x
    · subst i
      cases c
      · exact fx
      · exact mem_of_mem_erase fx
    exact mem_of_mem_erase (rest i hi ix)
  · intro h; subst c; exact (mem_erase.mp fx).1

theorem both (B C : Finset I) (P : I → Finset ℕ) {x y u v : I} (c : Bool)
    (a : Room B P x y c) (b : Room C P u v c) (R : Finset ℕ) (r : 3 ≤ R.card) :
    ∃ t ∈ R, ∃ f g, Pick B P x t f ∧ Pick C P u t g ∧ f y ≠ g v ∧ (c = true → f x ≠ g u) := by
  obtain ⟨t,ht,p,safe⟩ := guard (P x) (P y) R c (a.2.2.2.2.1 x a.2.1) a.2.2.2.2.2.1 r a.2.2.2.2.2.2
  have wide : 4 ≤ ((P v).erase t).card :=
    (Nat.sub_le_sub_right b.2.2.2.2.2.1 1).trans (pred_card_le_card_erase ..)
  obtain ⟨g,pick,avoid,_⟩ := choose C P c b t p _ (le_trans (by decide : 3 ≤ 4) wide)
    (Subset.refl _) (wide.trans (card_le_card subset_union_right))
  have ok := safe _ _ (fun eq => b.2.2.2.1 (pick.1 b.2.1 b.2.2.1 eq)) avoid
  have big : 3 ≤ (((P y).erase t).erase (g v)).card := by
    have := a.2.2.2.2.2.1
    have := pred_card_le_card_erase (s := P y) (a := t)
    have := pred_card_le_card_erase (s := (P y).erase t) (a := g v)
    omega
  obtain ⟨f,ready,diff,mem⟩ := choose B P c a t (g u) _ big (erase_subset ..) ok
  exact ⟨t,ht,f,g,ready,pick,(mem_erase.mp mem).1,diff⟩

end MathPapers.Combinatorics.BKWMixedChainChoice
