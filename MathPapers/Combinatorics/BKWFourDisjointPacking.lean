import MathPapers.Combinatorics.BKWFourBank

namespace MathPapers.Combinatorics.BKWFourDisjointPacking
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWWidthPacking

theorem rigid (L : Fin 3 → Finset ℕ) (R : Fin 4 → Finset ℕ) (D : Fin 4 → Finset (Fin 3))
    (hl : ∀ i, 2≤(L i).card) (hr : ∀ j, 2≤(R j).card)
    (dis : ∀ i j, i≠j → Disjoint (L i) (L j))
    (bad : ∀ f : Fin 3 → ℕ, (∀ i, f i∈L i) → ∃ j, R j⊆(D j).image f) :
    ∀ j, (R j).card=2 ∧ 2≤(D j).card := by
  classical
  let e (i : Fin 3) : Fin 2 ↪ ↥(L i) :=
    (Fin.castLEEmb (hl i)).trans ((L i).equivFin.symm.toEmbedding)
  let f (g : Fin 3 → Fin 2) (i : Fin 3) := (e i (g i)).val
  have mem (g i) : f g i∈L i := (e i (g i)).property
  choose row actual using fun g => bad (f g) (mem g)
  have sub (g) : R (row g)⊆chosen (f g) :=
    (actual g).trans (image_mono _ (subset_univ _))
  let F (j) := free L (R j)
  let pack (j : Fin 4) (g : Fin 3 → Fin 2) (u : Fin 1) : Fin 2 :=
    if h : u.val<(F j).card then g ((F j).equivFin.symm ⟨u.val,h⟩).val else ⟨0,by decide⟩
  let code (g) := (row g, pack (row g) g)
  have inj : Function.Injective code := by
    intro g h same
    have eq : row g=row h := congrArg Prod.fst same
    have packs : pack (row g) g=pack (row g) h := (congrArg Prod.snd same).trans (by rw [eq])
    funext i
    by_cases active : i∈F (row g)
    · have low : (F (row g)).card≤1 := bound L _ (by have := hr (row g); omega) (f g) (mem g) (sub g)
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
  have surj := ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨inj,by simp [Fintype.card_fun]⟩).surjective
  intro j
  obtain ⟨g,hg⟩ := surj (j,fun _ => 1)
  have eq : row g=j := congrArg Prod.fst hg
  subst j
  have one : pack (row g) g 0=1 := congrFun (congrArg Prod.snd hg) 0
  have small := (card_le_card (actual g)).trans card_image_le
  have low := hr (row g)
  refine ⟨?_,low.trans small⟩
  by_contra ne
  have none : (F (row g)).card≤0 := bound L _ (by omega) (f g) (mem g) (sub g)
  unfold pack at one
  rw [dif_neg (by omega)] at one
  contradiction

end MathPapers.Combinatorics.BKWFourDisjointPacking
