import MathPapers.Combinatorics.ACKTransversals

/-! A transversal avoiding short obstructions on the other shore.
With pairwise disjoint rows a blocking list fixes all but at most k coordinates. -/
namespace MathPapers.Combinatorics.BKWWidthPacking
open Finset HMTPartitionLayers ACKTransversals
variable {a b k p : ℕ}

def free (L : Fin a → Finset ℕ) (R : Finset ℕ) := univ.filter (fun i => Disjoint (L i) R)

theorem bound (L : Fin a → Finset ℕ) (R : Finset ℕ) (size : a≤R.card+k)
    (f : Fin a → ℕ) (mem : ∀ i, f i∈L i) (blocked : R⊆chosen f) : (free L R).card≤k := by
  have sub : R ⊆ (free L R)ᶜ.image f := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (blocked hx)
    exact mem_image.mpr ⟨i,mem_compl.mpr (fun bad =>
      disjoint_left.mp (mem_filter.mp bad).2 (mem i) hx),rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_compl,Fintype.card_fin] at h
  have cap : (free L R).card≤a := by simpa using card_le_univ (free L R)
  omega

theorem packed (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ) (hp : 0<p)
    (hl : ∀ i, p≤(L i).card) (hr : ∀ j, a≤(R j).card+k)
    (dis : ∀ i j, i≠j → Disjoint (L i) (L j)) (short : b*p^k<p^a) : hits L R := by
  classical
  by_contra bad
  let e (i : Fin a) : Fin p ↪ ↥(L i) :=
    (Fin.castLEEmb (hl i)).trans ((L i).equivFin.symm.toEmbedding)
  let f (g : Fin a → Fin p) (i : Fin a) := (e i (g i)).val
  have mem (g i) : f g i∈L i := (e i (g i)).property
  have fails (g) : ∃ j, R j⊆chosen (f g) := by
    by_contra! h
    exact bad ⟨chosen (f g),fun i => ⟨f g i, mem g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,
      fun j => not_subset.mp (h j)⟩
  choose row sub using fails
  let F (j) := free L (R j)
  let pack (j : Fin b) (g : Fin a → Fin p) (u : Fin k) : Fin p :=
    if h : u.val<(F j).card then g ((F j).equivFin.symm ⟨u.val,h⟩).val else ⟨0,hp⟩
  let code (g) := (row g, pack (row g) g)
  have inj : Function.Injective code := by
    intro g h same
    have eq : row g=row h := congrArg Prod.fst same
    have packs : pack (row g) g=pack (row g) h := (congrArg Prod.snd same).trans (by rw [eq])
    funext i
    by_cases active : i∈F (row g)
    · have low : (F (row g)).card≤k := bound L _ (hr _) (f g) (mem g) (sub g)
      let t := (F (row g)).equivFin ⟨i,active⟩
      have z := congrFun packs (Fin.castLE low t)
      unfold pack at z
      rw [dif_pos (show (Fin.castLE low t).val < (F (row g)).card from t.isLt),
        dif_pos (show (Fin.castLE low t).val < (F (row g)).card from t.isLt)] at z
      change g ((F (row g)).equivFin.symm t).val=h ((F (row g)).equivFin.symm t).val at z
      simpa [t] using z
    · have both : ¬Disjoint (L i) (R (row g)) := by simpa [F,free] using active
      obtain ⟨x,hi,hx⟩ := not_disjoint_iff.mp both
      have fixed (u) (j : row u=row g) : f u i=x := by
        obtain ⟨l,_,hit⟩ := mem_image.mp (sub u (j.symm ▸ hx))
        by_cases ne : l=i
        · exact ne ▸ hit
        · exact (disjoint_left.mp (dis l i ne) (mem u l) (hit.symm ▸ hi)).elim
      exact (e i).injective (Subtype.ext ((fixed g rfl).trans (fixed h eq.symm).symm))
  have card := Fintype.card_le_of_injective code inj
  exact (not_le_of_gt short) (by simpa [Fintype.card_fun] using card)

end MathPapers.Combinatorics.BKWWidthPacking
