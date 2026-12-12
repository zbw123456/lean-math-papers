import MathPapers.Combinatorics.HMTPartitionLayers

/-! Alon–Cambie–Kang, Proposition 5 and the sharpness observation that
follows it. The small part has a vertices, each with a list of p colours. -/
namespace MathPapers.Combinatorics.ACKTransversals
open Finset HMTPartitionLayers
variable {a b p : ℕ}

def shoreChoosable (a b p q : ℕ) := ∀ (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ),
  (∀ i, p ≤ (L i).card) → (∀ j, q ≤ (R j).card) → hits L R

def chosen (f : Fin a → ℕ) := univ.image f

theorem blocked (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (bad : ¬hits L R)
    (room : ∀ j, a ≤ (R j).card) (f : Fin a → ℕ) (mem : ∀ i, f i ∈ L i) :
    ∃ j, R j = chosen f := by
  by_contra! h
  apply bad
  refine ⟨chosen f,fun i => ⟨f i,mem i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,fun j => ?_⟩
  by_contra! cover
  have cap : (chosen f).card ≤ a := by simpa [chosen] using (card_image_le (s := univ) (f := f))
  exact h j (eq_of_subset_of_card_le cover (cap.trans (room j)))

theorem disjoint_rows (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (bad : ¬hits L R)
    (room : ∀ j, a ≤ (R j).card) (positive : ∀ i, (L i).Nonempty) {i j : Fin a} (ne : i ≠ j) :
    Disjoint (L i) (L j) := by
  classical
  apply disjoint_left.mpr
  intro z hi hj
  choose base bm using positive
  let f := fun u => if u=i ∨ u=j then z else base u
  have mem (u) : f u ∈ L u := by
    unfold f
    split
    · rename_i h
      rcases h with rfl|rfl <;> assumption
    · exact bm u
  obtain ⟨v,hv⟩ := blocked L R bad room f mem
  have lower := room v
  rw [hv] at lower
  have eq : (univ.image f).card = (univ : Finset (Fin a)).card := le_antisymm card_image_le (by simpa [chosen] using lower)
  have inj := (card_image_iff.mp eq)
  exact ne (inj (mem_univ _) (mem_univ _) (by simp [f]))

theorem small_sharp (hp : 0 < p) (short : b < p^a) : shoreChoosable a b p a := by
  classical
  intro L R hl hr
  by_contra bad
  have pos := fun i => card_pos.mp (hp.trans_le (hl i))
  have dis := @disjoint_rows _ _ L R bad hr pos
  let e (i : Fin a) : Fin p ↪ ↥(L i) :=
    (Fin.castLEEmb (hl i)).trans ((L i).equivFin.symm.toEmbedding)
  let f (g : Fin a → Fin p) (i : Fin a) := (e i (g i)).val
  have mem (g) (i) : f g i ∈ L i := (e i (g i)).property
  choose row hrow using fun g => blocked L R bad hr (f g) (mem g)
  have inject : Function.Injective row := by
    intro g h same
    have eq := (hrow g).symm.trans ((congrArg R same).trans (hrow h))
    funext i
    have inside : f g i ∈ chosen (f h) := eq ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp inside
    have ji : j=i := by
      by_contra ne
      exact disjoint_left.mp (dis ne) (mem h j) (hj ▸ mem g i)
    subst j
    exact (e i).injective (Subtype.ext hj.symm)
  have bound := Fintype.card_le_of_injective row inject
  simpa using (not_le_of_gt short) (by simpa [Fintype.card_fun] using bound)

end MathPapers.Combinatorics.ACKTransversals
