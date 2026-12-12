import MathPapers.Combinatorics.HMTLayerOrders

/-! Erdős's fixed-ground-set Property B lower bound, restated as
Corollary 1.2 in Hanson–MacGillivray–Toft. A family is a finite set of
distinct k-sets; unused elements of the ground set are permitted. -/
namespace MathPapers.Combinatorics.HMTPropertyB
open Finset HMTPartitionLayers HMTBadFamilies HMTTheoremThree
variable {N M k : ℕ}

def propertyB (F : Finset (Finset ℕ)) := ∃ A : Finset ℕ,
  (∀ S ∈ F, ∃ z ∈ S, z ∈ A) ∧ ∀ S ∈ F, ∃ z ∈ S, z ∉ A

def sizes (N k : ℕ) := {u | ∃ F : Finset (Finset ℕ), F.card=u ∧ F ⊆ (range N).powersetCard k ∧ ¬propertyB F}

noncomputable def extremal (N k : ℕ) := sInf (sizes N k)

theorem layer_fails (size : 2*k-1 ≤ N) : ¬propertyB ((range N).powersetCard k) := by
  rintro ⟨A,left,right⟩
  let U := range N
  by_cases large : k ≤ (U ∩ A).card
  · obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
    obtain ⟨z,hz,out⟩ := right S (mem_powersetCard.mpr ⟨sub.trans inter_subset_left,card⟩)
    exact out (mem_inter.mp (sub hz)).2
  · have total := card_sdiff_add_card_inter U A
    have sc : U.card = N := card_range N
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show k ≤ (U\A).card by omega)
    obtain ⟨z,hz,inside⟩ := left S (mem_powersetCard.mpr ⟨sub.trans sdiff_subset,card⟩)
    exact (mem_sdiff.mp (sub hz)).2 inside

theorem attained (size : 2*k-1 ≤ N) : extremal N k ∈ sizes N k :=
  Nat.sInf_mem ⟨_,_,rfl,Subset.rfl,layer_fails size⟩

theorem ground_mono (size : 2*k-1 ≤ N) (le : N ≤ M) : extremal M k ≤ extremal N k := by
  obtain ⟨F,card,sub,bad⟩ := attained size
  apply Nat.sInf_le (s := sizes M k)
  exact ⟨F,card,fun S h => mem_powersetCard.mpr ⟨(mem_powersetCard.mp (sub h)).1.trans (range_mono le),(mem_powersetCard.mp (sub h)).2⟩,bad⟩

noncomputable def row (F : Finset (Finset ℕ)) (i : Fin F.card) := (F.equivFin.symm i).val

theorem row_mem (F : Finset (Finset ℕ)) (i) : row F i ∈ F := (F.equivFin.symm i).property

theorem indexed (F : Finset (Finset ℕ)) : hits (row F) (row F) ↔ propertyB F := by
  constructor
  · rintro ⟨A,l,r⟩
    refine ⟨A,fun S h => ?_,fun S h => ?_⟩
    · simpa only [row,Equiv.symm_apply_apply] using l (F.equivFin ⟨S,h⟩)
    · simpa only [row,Equiv.symm_apply_apply] using r (F.equivFin ⟨S,h⟩)
  · rintro ⟨A,l,r⟩
    exact ⟨A,fun i => l _ (row_mem F i),fun j => r _ (row_mem F j)⟩

theorem middle_bound (le : k ≤ M) :
    (2*M).choose M ≤ 2*extremal (2*M) k * (2*M-k).choose (M-k) := by
  obtain ⟨F,card,sub,bad⟩ := attained (show 2*k-1 ≤ 2*M by omega)
  have rows (i) := mem_powersetCard.mp (sub (row_mem F i))
  have fail := fun h => bad ((indexed F).mp h)
  have counts := layer_bound (range (2*M)) (row F) (row F) rows rows fail M
  rw [card_range,containCount,if_pos le,card] at counts
  have eq : (2*M-k).choose M = (2*M-k).choose (M-k) := Nat.choose_symm_of_eq_add (by omega)
  rw [eq] at counts
  simpa only [two_mul,add_mul] using counts

theorem corollary_1_2 (le : k ≤ M) :
    extremal (2*M) k ≤ extremal (2*M-1) k ∧
    (2*M).choose M ≤ 2*extremal (2*M) k * (2*M-k).choose (M-k) :=
  ⟨ground_mono (by omega) (by omega),middle_bound le⟩

def globalSizes (k : ℕ) := {u | ∃ F : Finset (Finset ℕ), F.card=u ∧
  (∀ S ∈ F, S.card=k) ∧ ¬propertyB F}

theorem graph_witness (h : N ∈ globalSizes k) : HMTTheoremTwo.badOrder (N+N) k := by
  obtain ⟨F,rfl,sz,bad⟩ := h
  have len := fun i => sz _ (row_mem F i)
  exact to_graph ⟨F.card,F.card,rfl,row F,row F,⟨len,len⟩,fun h => bad ((indexed F).mp h)⟩

def triples := univ.image fun i : Fin 7 => (ERTSevenTriples.row i).toFinset

theorem seven : 7 ∈ globalSizes 3 := by
  refine ⟨triples,by decide,?_,?_⟩
  · intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact (by decide : ∀ i, (ERTSevenTriples.row i).toFinset.card=3) i
  · rintro ⟨A,l,r⟩
    obtain ⟨i,sub|dis⟩ := ERTSevenTriples.row_obstruction A
    · obtain ⟨z,h,out⟩ := r _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      exact out (sub h)
    · obtain ⟨z,h,inside⟩ := l _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      exact disjoint_left.mp dis h inside

theorem m_three : IsLeast (globalSizes 3) 7 := by
  refine ⟨seven,fun u h => ?_⟩
  have low := HMTTheoremTwo.theorem_2.2 (graph_witness h)
  omega

theorem exact_double : leastOrder 3 = 2*sInf (globalSizes 3) := by
  have min : IsLeast (globalSizes 3) (sInf (globalSizes 3)) := ⟨Nat.sInf_mem ⟨7,seven⟩,fun _ h => Nat.sInf_le h⟩
  rw [min.unique m_three,least_three]

end MathPapers.Combinatorics.HMTPropertyB
