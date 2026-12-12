import MathPapers.Combinatorics.BKWTenFourResidual

/-! If four pairs prevent a choice from two lists, the lists must be
disjoint pairs and every left list must be a distinct cross pair. -/
namespace MathPapers.Combinatorics.BKWTenFourPairs

open Finset

variable {α : Type} [Fintype α]

def splitLists (L : α → Finset ℕ) (R S : Finset ℕ) :=
  ∃ A : Finset ℕ, (∀ i, ∃ c ∈ L i, c ∉ A) ∧ (∃ c ∈ R, c ∈ A) ∧ ∃ c ∈ S, c ∈ A

theorem rigid (L : α → Finset ℕ) (R S : Finset ℕ) (size : Fintype.card α = 4)
    (hl : ∀ i, 2 ≤ (L i).card) (hr : 2 ≤ R.card) (hs : 2 ≤ S.card)
    (bad : ¬splitLists L R S) :
    Disjoint R S ∧ R.card = 2 ∧ S.card = 2 ∧ ∀ i, (L i).card = 2 := by
  classical
  have sep : Disjoint R S := by
    apply disjoint_left.mpr
    intro x hx hy
    apply bad
    refine ⟨{x}, fun i => not_subset.mp ?_, ⟨x,hx,by simp⟩, ⟨x,hy,by simp⟩⟩
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    exact (by omega : ¬2 ≤ (L i).card) (hl i)
  have failure (p : ↥R × ↥S) : ∃ i, L i = {p.1.val,p.2.val} := by
    by_contra! h
    apply bad
    refine ⟨{p.1.val,p.2.val}, fun i => not_subset.mp ?_,
      ⟨_,p.1.property,by simp⟩, ⟨_,p.2.property,by simp⟩⟩
    intro sub
    apply h i (eq_of_subset_of_card_le sub ?_)
    exact (card_insert_le _ _).trans (by simpa using hl i)
  choose block eq using failure
  have inj : Function.Injective block := by
    intro p q same
    have sets := (eq p).symm.trans ((congrArg L same).trans (eq q))
    have left : p.1.val ∈ ({q.1.val,q.2.val} : Finset ℕ) := sets ▸ (by simp : p.1.val ∈ ({p.1.val,p.2.val} : Finset ℕ))
    have right : p.2.val ∈ ({q.1.val,q.2.val} : Finset ℕ) := sets ▸ (by simp : p.2.val ∈ ({p.1.val,p.2.val} : Finset ℕ))
    simp only [mem_insert, mem_singleton] at left right
    exact Prod.ext (Subtype.ext (left.resolve_right (fun h => disjoint_left.mp sep p.1.property (h.symm ▸ q.2.property))))
      (Subtype.ext (right.resolve_left (fun h => disjoint_left.mp sep q.1.property (h ▸ p.2.property))))
  have bound := Fintype.card_le_of_injective block inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, size] at bound
  have lo := Nat.mul_le_mul_right S.card hr
  have hi := Nat.mul_le_mul_left R.card hs
  have r : R.card = 2 := by omega
  have s : S.card = 2 := by omega
  have surj := (Fintype.bijective_iff_injective_and_card block).mpr
    ⟨inj, by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, size, r, s]⟩
  refine ⟨sep,r,s,fun i => ?_⟩
  obtain ⟨p,rfl⟩ := surj.2 i
  apply le_antisymm _ (hl _)
  rw [eq p]
  exact (card_insert_le _ _).trans (by simp)

end MathPapers.Combinatorics.BKWTenFourPairs
