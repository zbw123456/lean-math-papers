import MathPapers.Combinatorics.HMTRecurrenceRows

/-! The two obstruction lists are genuine finite functions arising from the original bad assignment. -/
namespace MathPapers.Combinatorics.HMTRecurrenceConstruction
open Finset HMTPartitionLayers HMTMinimalPalette HMTSelectorParity HMTRecurrenceRows
variable {a b k : ℕ}

theorem inherited_cover (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (bad : ¬hits L R) (A : Finset ℕ)
    (l : ∀ i j, ∃ z∈enlarged (k := k) i (L j), z∈A) (r : ∀ i j, ∃ z∈enlarged (k := k) i (R j), z∉A) :
    (∀ i : Fin k, ∃ d, label i d ∈ A) ∨ ∀ i : Fin k, ∃ d, label i d ∉ A := by
  let old := (pool L R).filter (fun z => 2*k+z∈A)
  by_cases left : ∀ j, ∃ z∈L j, z∈old
  · right
    have right : ¬∀ j, ∃ z∈R j, z∉old := fun good => bad ⟨old,left,good⟩
    push_neg at right
    obtain ⟨j,hj⟩ := right
    intro i
    obtain ⟨z,hz,out⟩ := r i j
    rcases mem_union.mp hz with zpair | zrow
    · obtain ⟨d,rfl⟩ := (pair_member ..).mp zpair
      exact ⟨d,out⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp zrow
      exact (out ((mem_filter.mp (hj v hv)).2)).elim
  · left
    push_neg at left
    obtain ⟨j,hj⟩ := left
    intro i
    obtain ⟨z,hz,inside⟩ := l i j
    rcases mem_union.mp hz with zpair | zrow
    · obtain ⟨d,rfl⟩ := (pair_member ..).mp zpair
      exact ⟨d,inside⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp zrow
      exact (hj v hv (mem_filter.mpr ⟨left_sub _ _ _ hv,inside⟩)).elim

theorem non_hits (k : ℕ) (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (fail : ¬hits L R) :
    ¬ hits (rows k true L) (rows k false R) := by
  rintro ⟨A,l,r⟩
  have inheritedL (i : Fin (k+1)) (j : Fin a) : ∃ z∈enlarged i (L j), z∈A := by
    simpa only [rows_index,family] using l (index k a (.inl (i,j)))
  have inheritedR (i : Fin (k+1)) (j : Fin b) : ∃ z∈enlarged i (R j), z∉A := by
    simpa only [rows_index,family] using r (index k b (.inl (i,j)))
  rcases covers (fun i d => label i d∈A) (inherited_cover L R fail A inheritedL inheritedR) with
    ⟨f,none,odd⟩|⟨f,all,even⟩
  · obtain ⟨j,eq⟩ := left_trans odd L
    obtain ⟨z,hz,inside⟩ := l j
    rw [eq] at hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact none i inside
  · obtain ⟨j,eq⟩ := right_trans even R
    obtain ⟨z,hz,out⟩ := r j
    rw [eq] at hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact out (all i)

theorem sizes {t : ℕ} (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (h : listsOfSize L R t) :
    listsOfSize (rows (t+1) true L) (rows (t+1) false R) (t+2) :=
  ⟨row_size _ _ L fun j => by rw [h.1],row_size _ _ R fun j => by rw [h.2]⟩

end MathPapers.Combinatorics.HMTRecurrenceConstruction
