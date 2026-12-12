import MathPapers.Combinatorics.BKWThresholdValent

/-! When all lower valencies peel, only the maximum-valency support matters. -/
namespace MathPapers.Combinatorics.BKWThresholdValentPeel
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition BKWThresholdPalette
  ERTCoreLists BKWThresholdDrop BKWSectionSevenQuestions BKWThresholdPressure
  BKWThresholdValent BKWVertexPaint
variable {n m D c : ℕ}

def Peelable (G : Multi n m) (D c : ℕ) :=
  ∀ S : Nodes n, top G D ⊆ S → S ≠ top G D → ∃ x ∈ S, x ∉ top G D ∧ weight G S x < D+c

theorem pointwise (G : Multi n m)
    (low : ∀ x ∉ top G D, weight G univ x < D+c) : Peelable G D c := by
  intro S sub ne
  obtain ⟨x,hx,out⟩ := Set.exists_of_ssubset (show (↑(top G D) : Set (Fin n)) ⊂ (↑S : Set (Fin n)) from
    coe_ssubset.mpr ⟨sub,fun h => ne (Subset.antisymm h sub)⟩)
  have le : (nbr G S x).card ≤ (nbr G univ x).card := card_le_card (filter_subset_filter _ (subset_univ _))
  exact ⟨x,hx,out,lt_of_le_of_lt (Nat.add_le_add_left le _) (low x out)⟩

theorem lift (G : Multi n m) (peel : Peelable G D c) (ok : Choose G (top G D) c)
    (R : Input n ℕ) (budget : ∀ x, D+c ≤ (pal R x).card + (star G x).card)
    (S : Nodes n) (sub : top G D ⊆ S) : Can G R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S = top G D
    · subst S
      have room (x) (hx : x ∈ top G D) : c ≤ (pal R x).card := by
        have h := budget x
        rw [(mem_filter.mp hx).2] at h
        omega
      obtain ⟨f,mem,good⟩ := ok (pal R) room
      exact ⟨f,fun x hx => List.mem_toFinset.mp (mem x hx),good⟩
    obtain ⟨x,hx,out,h⟩ := peel S sub eq
    have le := budget x
    unfold weight at h
    apply add G R S (x := x) (by omega)
    exact ih _ (erase_ssubset hx) (fun y hy => mem_erase.mpr ⟨fun e => out (e ▸ hy),sub hy⟩)

theorem extend (G : Multi n m) (peel : Peelable G D c) (ok : Choose G (top G D) c)
    (V : Input n ℕ) (hv : ∀ x, D+c ≤ (V.get x).toFinset.card)
    (E : Input m ℕ) (w : Vector ℕ m) (good : coloring G E w) : ∃ v, totalLegal G V E (v,w) := by
  have ready := lift G peel ok (residual G V w) (fun x => (hv x).trans (residual_count G V w x))
    univ (subset_univ _)
  obtain ⟨v,hv⟩ := finish G _ ready
  exact ⟨v,extend_edges G V E v w good hv⟩

theorem iff_choose (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D) (peel : Peelable G D c) :
    mixedChoosable G (D+c) D ↔ Choose G (top G D) c := by
  refine ⟨forced G,?_⟩
  intro ok V E hv he
  obtain ⟨w,_,good⟩ := edgeStage_correct G E bp (fun e => cap.trans (he e))
  obtain ⟨v,h⟩ := extend G peel ok V hv E w good
  exact ⟨(v,w),h⟩

end MathPapers.Combinatorics.BKWThresholdValentPeel
