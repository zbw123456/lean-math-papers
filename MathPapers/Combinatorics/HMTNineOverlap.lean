import MathPapers.Combinatorics.HMTPartitionLayers

/-! Neighbourhood accounting for the six triples in the nine-colour case of HMT Theorem 2. -/
namespace MathPapers.Combinatorics.HMTNineOverlap
open Finset HMTPartitionLayers

def badFour (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (I : Finset (Fin 6)) :=
  I.biUnion fun i => missingLayer U (L i) 4

def triple (U : Finset ℕ) (L : Fin 6 → Finset ℕ) := ∀ i, L i ⊆ U ∧ (L i).card = 3

theorem single (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (i) :
    (missingLayer U (L i) 4).card = 15 := by rw [missing_count (hl i).1,nine,(hl i).2]; decide

theorem weight (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (i j) :
    (missingLayer U (L i) 4 ∩ missingLayer U (L j) 4).card = (3+(L i ∩ L j).card).choose 4 := by
  have eq : missingLayer U (L i) 4 ∩ missingLayer U (L j) 4 = missingLayer U (L i ∪ L j) 4 := by
    ext X
    simp only [missingLayer,mem_inter,mem_powersetCard]
    constructor
    · rintro ⟨⟨a,b⟩,c,_⟩
      exact ⟨fun z hz => mem_sdiff.mpr ⟨(mem_sdiff.mp (a hz)).1,fun v => (mem_union.mp v).elim (mem_sdiff.mp (a hz)).2 (mem_sdiff.mp (c hz)).2⟩,b⟩
    · rintro ⟨h,c⟩
      exact ⟨⟨h.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left),c⟩,h.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_right),c⟩
  rw [eq,missing_count (union_subset (hl i).1 (hl j).1),nine]
  have count := card_union_add_card_inter (L i) (L j)
  rw [(hl i).2,(hl j).2] at count
  congr 1
  omega

theorem raw (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L) (I) :
    (badFour U L I).card ≤ I.card*15 :=
  card_biUnion_le_card_mul I _ _ (fun i _ => (single U L nine hl i).le)

theorem erase_gain (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L)
    (I : Finset (Fin 6)) {i j} (hi : i∈I) (hj : j∈I) (ne : i≠j) {d}
    (save : d ≤ (3+(L i ∩ L j).card).choose 4) :
    (badFour U L I).card+d ≤ (badFour U L (I.erase i)).card+15 := by
  let M := missingLayer U (L i) 4
  let B := badFour U L (I.erase i)
  have incl : missingLayer U (L j) 4 ⊆ B := fun X hX => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hX⟩
  have saved := save.trans ((weight U L nine hl i j).ge.trans (card_le_card (inter_subset_inter (Subset.refl M) incl)))
  have eq : badFour U L I = M∪B := by
    conv_lhs => rw [←insert_erase hi]
    simp [badFour,M,B]
  have card := card_union_add_card_inter M B
  have msize : M.card=15 := single U L nine hl i
  rw [eq]
  change (M ∪ B).card+d ≤ B.card+15
  omega

theorem meeting (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L)
    (I : Finset (Fin 6)) (four : 4 ≤ I.card) : ∃ i∈I, ∃ j∈I, i≠j ∧ 1 ≤ (L i ∩ L j).card := by
  by_contra! no
  have dis : (I : Set (Fin 6)).PairwiseDisjoint L := by
    intro i hi j hj ne
    apply disjoint_iff_inter_eq_empty.mpr
    exact card_eq_zero.mp (by have := no i hi j hj ne; omega)
  have united : I.biUnion L ⊆ U := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (hl i).1 h
  have small := card_le_card united
  rw [card_biUnion dis,nine] at small
  simp only [fun i => (hl i).2,sum_const,nsmul_eq_mul,Nat.cast_id] at small
  omega

theorem remove_one (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L)
    (I : Finset (Fin 6)) (four : 4 ≤ I.card) : ∃ i ∈ I, (badFour U L I).card+1 ≤ (badFour U L (I.erase i)).card+15 := by
  obtain ⟨i,hi,j,hj,ne,h⟩ := meeting U L nine hl I four
  refine ⟨i,hi,erase_gain U L nine hl I hi hj ne ?_⟩
  exact (by decide : 1 ≤ Nat.choose 4 4).trans (Nat.choose_le_choose 4 (show 4 ≤ 3+(L i ∩ L j).card by omega))

theorem heavy_bound (U : Finset ℕ) (L : Fin 6 → Finset ℕ) (nine : U.card=9) (hl : triple U L)
    {i j} (ne : i≠j) (heavy : 2 ≤ (L i ∩ L j).card) : (badFour U L univ).card ≤ 83 := by
  let J := univ.erase i
  have saved : 5 ≤ (3+(L i ∩ L j).card).choose 4 :=
    (by decide : 5 ≤ Nat.choose 5 4).trans (Nat.choose_le_choose 4 (by omega))
  have a := erase_gain U L nine hl univ (mem_univ i) (mem_univ j) ne saved
  change (badFour U L univ).card+5 ≤ (badFour U L J).card+15 at a
  have five : J.card=5 := by simp [J,card_erase_of_mem]
  obtain ⟨q,hq,b⟩ := remove_one U L nine hl J (by omega)
  have four : (J.erase q).card=4 := by rw [card_erase_of_mem hq,five]
  obtain ⟨s,hs,c⟩ := remove_one U L nine hl (J.erase q) four.ge
  have three : ((J.erase q).erase s).card=3 := by rw [card_erase_of_mem hs,four]
  have tail := raw U L nine hl ((J.erase q).erase s)
  rw [three] at tail
  omega

end MathPapers.Combinatorics.HMTNineOverlap
