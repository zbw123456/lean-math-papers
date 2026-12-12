import MathPapers.Combinatorics.HMTNineOverlap

/-! A repeated palette colour yields a distinct repeated missing four-set for a linear triple family. -/
namespace MathPapers.Combinatorics.HMTNineLinear
open Finset HMTPartitionLayers HMTNineOverlap

def linear (L : Fin 6 → Finset ℕ) := ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 1

theorem shared_four (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L)
    {i j} (one : (L i ∩ L j).card=1) :
    U \ (L i ∪ L j) ∈ missingLayer U (L i) 4 ∩ missingLayer U (L j) 4 := by
  have united := card_union_add_card_inter (L i) (L j)
  rw [(hl i).2,(hl j).2,one] at united
  have rest := card_sdiff_add_card_eq_card (union_subset (hl i).1 (hl j).1)
  have four : (U \ (L i ∪ L j)).card=4 := by omega
  exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Subset.refl _) subset_union_left,four⟩,
    mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Subset.refl _) subset_union_right,four⟩⟩

theorem same_pair (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (hl : triple U L) (lin : linear L)
    {i j k} (ij : i ≠ j) (eq : U \ (L i ∪ L j) = U \ (L i ∪ L k)) : j=k := by
  by_contra jk
  have unionEq : L i ∪ L j = L i ∪ L k := by
    simpa only [sdiff_sdiff_eq_self (union_subset (hl i).1 (hl j).1),
      sdiff_sdiff_eq_self (union_subset (hl i).1 (hl k).1)] using congrArg (fun T => U \ T) eq
  have sub : L j \ L i ⊆ L j ∩ L k := by
    intro z hz
    obtain ⟨jz,iz⟩ := mem_sdiff.mp hz
    have mem : z ∈ L i ∪ L k := unionEq ▸ mem_union_right _ jz
    exact mem_inter.mpr ⟨jz,(mem_union.mp mem).resolve_left iz⟩
  have upper := (card_le_card sub).trans (lin j k jk)
  have small := lin j i ij.symm
  have big := card_sdiff_add_card_inter (L j) (L i)
  rw [(hl j).2] at big
  omega

theorem repeated (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (lin : linear L)
    (I : Finset (Fin 6)) (i) (fresh : i∉I) :
    (L i ∩ I.biUnion L).card ≤ (missingLayer U (L i) 4 ∩ badFour U L I).card := by
  classical
  let T := L i ∩ I.biUnion L
  have earlier (x) (hx : x∈T) : ∃ j∈I, x∈L j := mem_biUnion.mp (mem_inter.mp hx).2
  let prev (x : ℕ) := if hx : x∈T then (earlier x hx).choose else i
  have ok (x) (hx : x∈T) : prev x ∈ I ∧ x∈L (prev x) := by
    simpa [prev,hx] using (earlier x hx).choose_spec
  have ne (x) (hx : x∈T) : i ≠ prev x := fun eq => fresh (eq ▸ (ok x hx).1)
  let four (x) := U \ (L i ∪ L (prev x))
  apply card_le_card_of_injOn four
  · intro x hx
    have seen : x ∈ L i ∩ L (prev x) := mem_inter.mpr ⟨(mem_inter.mp hx).1,(ok x hx).2⟩
    have one := Nat.le_antisymm (lin i (prev x) (ne x hx)) (card_pos.mpr ⟨x,seen⟩)
    obtain ⟨a,b⟩ := mem_inter.mp (shared_four U L nine hl one)
    exact mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨prev x,(ok x hx).1,b⟩⟩
  · intro x hx y hy eq
    have same := same_pair U L hl lin (ne x hx) eq
    have a : x∈L i ∩ L (prev x) := mem_inter.mpr ⟨(mem_inter.mp hx).1,(ok x hx).2⟩
    have b : y∈L i ∩ L (prev x) := mem_inter.mpr ⟨(mem_inter.mp hy).1,same ▸ (ok y hy).2⟩
    exact card_le_one.mp (lin i (prev x) (ne x hx)) x a y b

theorem account (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (lin : linear L)
    (I : Finset (Fin 6)) : (badFour U L I).card + 3*I.card ≤ 15*I.card+(I.biUnion L).card := by
  induction I using Finset.induction_on with
  | empty => simp [badFour]
  | @insert i I fresh ih =>
    have save := repeated U L nine hl lin I i fresh
    let M := missingLayer U (L i) 4
    let B := badFour U L I
    have eq : badFour U L (insert i I) = M ∪ B := by simp [badFour,M,B]
    have count := card_union_add_card_inter M B
    have inc := card_union_add_card_inter (L i) (I.biUnion L)
    rw [(hl i).2] at inc
    have singleSize : M.card=15 := single U L nine hl i
    change (L i ∩ I.biUnion L).card ≤ (M ∩ B).card at save
    change B.card+3*I.card ≤ 15*I.card+(I.biUnion L).card at ih
    rw [eq,card_insert_of_not_mem fresh,biUnion_insert]
    omega

theorem linear_bound (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (lin : linear L) :
    (badFour U L univ).card ≤ 81 := by
  have a := account U L nine hl lin univ
  simp only [card_univ,Fintype.card_fin] at a
  have sub : univ.biUnion L ⊆ U := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (hl i).1 h
  have b := card_le_card sub
  omega

end MathPapers.Combinatorics.HMTNineLinear
