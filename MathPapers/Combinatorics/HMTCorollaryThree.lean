import MathPapers.Combinatorics.HMTTheoremThree

/-! Exact bases n(1)=2 and n(2)=6, concrete obstructions, and HMT Corollary 3.1. -/
namespace MathPapers.Combinatorics.HMTCorollaryThree
open Finset HMTPartitionLayers HMTMinimalPalette HMTSmallOrders HMTTheoremTwo HMTBadFamilies
open HMTRecurrenceRows HMTRecurrenceConstruction HMTTheoremThree

def triangle (i : Fin 3) : Finset ℕ := (univ.erase i).image Fin.val

theorem triangle_size (i) : (triangle i).card=2 := by rw [triangle,card_image_of_injective _ Fin.val_injective]; simp [card_erase_of_mem]

theorem triangle_bad : ¬hits triangle triangle := by
  rintro ⟨A,l,r⟩
  let f (i : Fin 3) := decide (i.val∈A)
  have pigeon : ∀ g : Fin 3 → Bool, (∃ i, ∀ j, j≠i → g j=true) ∨ ∃ i, ∀ j, j≠i → g j=false := by decide
  rcases pigeon f with ⟨i,all⟩|⟨i,none⟩
  · obtain ⟨z,hz,out⟩ := r i
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact out (of_decide_eq_true (all j (mem_erase.mp hj).1))
  · obtain ⟨z,hz,inside⟩ := l i
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (of_decide_eq_false (none j (mem_erase.mp hj).1)) inside

theorem six : familyOrder 6 2 := ⟨3,3,rfl,triangle,triangle,⟨triangle_size,triangle_size⟩,triangle_bad⟩

theorem least_one : leastOrder 1=2 := by
  apply Nat.le_antisymm (minimum (to_graph one_base))
  obtain ⟨a,b,eq,L,R,size,bad⟩ := least_assignment 1
  have count := theorem_1 (pool L R) L R (fun i => ⟨left_sub ..,size.1 i⟩) (fun j => ⟨right_sub ..,size.2 j⟩) bad 0
  simpa [containCount,eq] using count

theorem least_two : leastOrder 2=6 := by
  apply Nat.le_antisymm (minimum (to_graph six))
  by_contra! less
  obtain ⟨a,b,eq,L,R,sz,fail⟩ := least_assignment 2
  obtain ⟨S,T,size,bad,pairs⟩ := minimal L R sz fail
  let U := pool S T
  have low : 3 ≤ U.card := lemma_2 S T size bad
  have tot := pair_count S T size pairs
  have upper : U.card < 4 := by
    by_contra! h
    have le := Nat.choose_le_choose 2 h
    change 6 ≤ U.card.choose 2 at le
    change U.card.choose 2 ≤ (a+b)*1 at tot
    omega
  have u3 : U.card=3 := by omega
  have count := theorem_1 U S T (fun i => ⟨left_sub ..,size.1 i⟩) (fun j => ⟨right_sub ..,size.2 j⟩) bad 1
  rw [u3] at count
  change 6 ≤ (a+b)*1 at count
  omega

def fourLeft := rows 3 true triangle

def fourRight := rows 3 false triangle

def sixLeft := rows 5 true fourLeft

def sixRight := rows 5 false fourRight

theorem forty_rows : listsOfSize fourLeft fourRight 4 ∧ ¬hits fourLeft fourRight :=
  ⟨sizes triangle triangle (t := 2) ⟨triangle_size,triangle_size⟩,non_hits 3 triangle triangle triangle_bad⟩

theorem three_hundred_four_rows : listsOfSize sixLeft sixRight 6 ∧ ¬hits sixLeft sixRight :=
  ⟨sizes fourLeft fourRight forty_rows.1,non_hits 5 fourLeft fourRight forty_rows.2⟩

theorem forty : badOrder 40 4 := to_graph ⟨20,20,rfl,fourLeft,fourRight,forty_rows⟩

theorem three_hundred_four : badOrder 304 6 := to_graph ⟨152,152,rfl,sixLeft,sixRight,three_hundred_four_rows⟩

theorem corollary_3_1 : leastOrder 4 ≤ 40 ∧ leastOrder 6 ≤ 304 := by
  have four := theorem_3 4 (by decide)
  change leastOrder 4 ≤ 4*leastOrder 2+16 at four
  rw [least_two] at four
  have sixBound := theorem_3 6 (by decide)
  change leastOrder 6 ≤ 6*leastOrder 4+64 at sixBound
  omega

end MathPapers.Combinatorics.HMTCorollaryThree
