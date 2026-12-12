import MathPapers.Combinatorics.BKWSquareBadLists
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-! The random partition argument after Alon–Tarsi Corollary 3.4, written
as a finite count. The empty part misses every left list at once. -/
namespace MathPapers.Combinatorics.ATColorPartitions

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWCompleteBipartite BKWRegularLists BKWSquareBadLists
variable {a t c : ℕ}

def missing (U S : Finset ℕ) := (U \ S).powerset

def containsList (U S : Finset ℕ) := ((U \ S).powerset).image (fun T => T ∪ S)

theorem missing_bound {U S : Finset ℕ} (sub : S ⊆ U) (hc : c ≤ S.card) :
    (missing U S).card ≤ 2^(U.card-c) := by
  have count := card_sdiff_add_card_eq_card sub
  rw [missing,card_powerset]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem contains_bound {U S : Finset ℕ} (sub : S ⊆ U) (hc : c ≤ S.card) :
    (containsList U S).card ≤ 2^(U.card-c) := card_image_le.trans (missing_bound sub hc)

theorem contains_of_subset {A U S : Finset ℕ} (h : A ⊆ U) (inside : S ⊆ A) : A ∈ containsList U S := by
  exact mem_image.mpr ⟨A \ S,mem_powerset.mpr (sdiff_subset_sdiff h (Subset.rfl)),sdiff_union_of_subset inside⟩

theorem union_estimate (a t w : ℕ) (two : 2 ≤ a) (pos : 0 < w) :
    a*(w-1) + t*w + 1 < (a+t)*w := by
  have factor : a*(w-1) + a = a*w := by
    rw [←Nat.mul_succ]; congr 1; omega
  rw [Nat.add_mul]
  omega

theorem partition (L : Fin a → Finset ℕ) (R : Fin t → Finset ℕ) (two : 2 ≤ a)
    (room : a+t ≤ 2^c) (hl : ∀ i, c ≤ (L i).card) (hr : ∀ j, c ≤ (R j).card) :
    ∃ A : Finset ℕ, (∀ i, ∃ z ∈ L i, z ∈ A) ∧ ∀ j, ∃ z ∈ R j, z ∉ A := by
  let U := univ.biUnion L ∪ univ.biUnion R
  have left (i) : L i ⊆ U := fun _ hz => mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)
  have right (j) : R j ⊆ U := fun _ hz => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)
  let w := 2^(U.card-c)
  have cw : c ≤ U.card := (hl ⟨0,by omega⟩).trans (card_le_card (left _))
  have pos : 0 < w := Nat.two_pow_pos _
  let M := fun i => (missing U (L i)).erase ∅
  let C := fun j => containsList U (R j)
  let bad := insert ∅ (univ.biUnion M ∪ univ.biUnion C)
  have lm (i) : (M i).card ≤ w-1 := by
    have empty : ∅ ∈ missing U (L i) := mem_powerset.mpr (empty_subset _)
    change ((missing U (L i)).erase ∅).card ≤ w-1
    rw [card_erase_of_mem empty]
    exact Nat.sub_le_sub_right (missing_bound (left i) (hl i)) 1
  have lb : (univ.biUnion M).card ≤ a*(w-1) := by
    simpa using card_biUnion_le_card_mul univ M (w-1) (fun i _ => lm i)
  have rb : (univ.biUnion C).card ≤ t*w := by
    simpa using card_biUnion_le_card_mul univ C w (fun j _ => contains_bound (right j) (hr j))
  have count : bad.card < U.powerset.card := by
    have ins := card_insert_le (∅ : Finset ℕ) (univ.biUnion M ∪ univ.biUnion C)
    have union := card_union_le (univ.biUnion M) (univ.biUnion C)
    have less := union_estimate a t w two pos
    have bound := Nat.mul_le_mul_right w room
    have all : 2^c*w = U.powerset.card := by
      rw [card_powerset,show w = 2^(U.card-c) from rfl,←pow_add]
      congr 1; omega
    dsimp only [bad]
    omega
  obtain ⟨A,inU,avoid⟩ := exists_mem_not_mem_of_card_lt_card count
  have nonempty : A ≠ ∅ := fun eq => avoid (eq ▸ mem_insert_self _ _)
  have chosen_sub :=  mem_powerset.mp inU
  refine ⟨A,fun i => ?_,fun j => ?_⟩
  · by_contra! h
    apply avoid
    apply mem_insert_of_mem
    apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_erase.mpr ⟨nonempty,mem_powerset.mpr ?_⟩⟩
    exact fun z hz => mem_sdiff.mpr ⟨chosen_sub hz,fun eq => h z eq hz⟩
  · by_contra! h
    exact avoid (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,contains_of_subset chosen_sub h⟩)))

theorem vertex_lists (two : 2 ≤ a) (room : a+t ≤ 2^c) : vertexChoosable (graph a t) c := by
  intro V hv
  let L := fun i => V.get (left t i)
  let R := fun j => V.get (right a j)
  have eq : joinRows L R = V := by
    apply Vector.ext
    intro k hk
    change (joinRows L R).get ⟨k,hk⟩ = V.get ⟨k,hk⟩
    exact Fin.addCases (fun i => left_row L R i) (fun j => right_row L R j) ⟨k,hk⟩
  rw [←eq]
  apply (split_iff L R).2
  obtain ⟨A,l,r⟩ := partition (fun i => (L i).toFinset) (fun j => (R j).toFinset) two room
    (fun i => hv (left t i)) (fun j => hv (right a j))
  simpa only [List.mem_toFinset] using (show ∃ A : Finset ℕ,
    (∀ i, ∃ z ∈ (L i).toFinset, z ∈ A) ∧ ∀ j, ∃ z ∈ (R j).toFinset, z ∉ A from ⟨A,l,r⟩)

/-- The equal-shore case explicitly stated after Alon–Tarsi Corollary 3.4. -/
theorem equal_shores (c : ℕ) (hc : 2 ≤ c) :
    vertexChoosable (graph (2^(c-1)) (2^(c-1))) c := by
  apply vertex_lists
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c-1)
    simpa using le
  · have ec : c-1+1 = c := by omega
    calc 2^(c-1) + 2^(c-1) = 2^(c-1+1) := by rw [pow_succ]; omega
         _ ≤ 2^c := by rw [ec]

theorem square_total (two : 2 ≤ t) (room : t+t ≤ 2^c) :
    BKWSectionSevenQuestions.mixedChoosable (graph t t) (t+c) t :=
  (regular_iff _ degree (bipartite ..)).2 (vertex_lists two room)

end MathPapers.Combinatorics.ATColorPartitions
