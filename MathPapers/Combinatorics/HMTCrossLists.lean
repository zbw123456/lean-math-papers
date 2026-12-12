import MathPapers.Combinatorics.HMTSquareWitness

/-! The mutual-transversal observation for the recursive examples in the conclusion of HMT. -/
namespace MathPapers.Combinatorics.HMTCrossLists
open Finset HMTSelectorParity HMTRecurrenceRows HMTSquareWitness
variable {k a b : ℕ}

def cross (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) := ∀ i j, (L i ∩ R j).Nonempty

theorem trans_meet (f g : Bits k) (odd : outside f) (even : inside g) :
    (transversal f ∩ transversal g).Nonempty := by
  classical
  by_contra miss
  have cmp : mirror g = f := by
    funext i
    have ne : f i ≠ g i := by
      intro eq
      apply miss
      refine ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩⟩
      exact mem_image.mpr ⟨i,mem_univ _,by rw [eq]⟩
    cases ef : f i <;> cases eg : g i <;> simp_all [mirror]
  rw [inside,cmp,show parity f=true from odd] at even
  contradiction

theorem enlarged_trans (i : Fin k) (S : Finset ℕ) (f : Bits k) :
    (enlarged i S ∩ transversal f).Nonempty :=
  ⟨label i (f i),mem_inter.mpr ⟨mem_union_left _ ((pair_member ..).2 ⟨_,rfl⟩),
    mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩⟩

theorem preserve (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (h : cross L R) :
    cross (rows k true L) (rows k false R) := by
  intro i j
  obtain ⟨u,rfl⟩ := (index k a).surjective i
  obtain ⟨v,rfl⟩ := (index k b).surjective j
  rw [rows_index,rows_index]
  rcases u with ⟨i,x⟩|f <;> rcases v with ⟨j,y⟩|g
  · obtain ⟨z,hz⟩ := h x y
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    exact ⟨_,mem_inter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨z,hx,rfl⟩),
      mem_union_right _ (mem_image.mpr ⟨z,hy,rfl⟩)⟩⟩
  · exact enlarged_trans .. 
  · rw [inter_comm]
    exact enlarged_trans ..
  · exact trans_meet _ _ (encode_parity ..) (by simp [inside,mirror_twice,encode_parity])

theorem square_cross (k : ℕ) (positive : 0<k) : cross (assignment true k) (assignment false k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 => unfold cross; decide
    | 2 => unfold cross; decide
    | q+3 => exact preserve _ _ (ih (q+1) (by omega) (by omega))

end MathPapers.Combinatorics.HMTCrossLists
