import MathPapers.Combinatorics.BKWCrownBrooksCritical

/-! Account exactly for the overlap between endpoint stars. -/
namespace MathPapers.Combinatorics.BKWCrownMultiCounts
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
variable {n m : ℕ}

def d (G : Multi n m) (x : Fin n) := (BKWCut.star G x).card
def sdeg (G : Multi n m) (x : Fin n) := (nbr G univ x).card
def mult (G : Multi n m) (x y : Fin n) := (bundle G x y).card

theorem overlap (G : Multi n m) (x y : Fin n) :
    (BKWCut.star G x ∪ BKWCut.star G y).card + mult G x y = d G x + d G y := by
  have eq : bundle G x y = BKWCut.star G x ∩ BKWCut.star G y := by
    ext; simp [mem_bundle,BKWCut.star]
  unfold mult
  rw [eq]
  exact card_union_add_card_inter ..

theorem distinct_bound (G : Multi n m) {x y : Fin n} (ne : x ≠ y) :
    sdeg G x + mult G x y ≤ d G x + 1 := by
  let A := BKWCut.star G x \ bundle G x y
  have sub : nbr G univ x ⊆ insert y (A.image (opposite G x)) := by
    intro z hz
    by_cases h : z=y
    · exact mem_insert.mpr (Or.inl h)
    obtain ⟨e,he⟩ := (mem_filter.mp hz).2
    refine mem_insert_of_mem (mem_image.mpr ⟨e,?_,?_⟩)
    · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [A,BKWCut.star,mem_bundle,incident,Ne.symm h,Ne.symm ne]
    · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [opposite,G.distinct e]
  have le : sdeg G x ≤ A.card + 1 :=
    (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  have eq : A.card + mult G x y = d G x := card_sdiff_add_card_eq_card (filter_subset ..)
  omega

theorem vertex_count (G : Multi n m) (x : Fin n) :
    (neighbors G univ (.inl x)).card = sdeg G x + d G x := by
  have eq : neighbors G univ (.inl x) = (nbr G univ x).disjSum (BKWCut.star G x) := by
    ext (v|e) <;> simp [neighbors,nbr,BKWCut.star,conflict]
  rw [eq,card_disjSum]
  rfl

theorem edge_count (G : Multi n m) (e : Fin m) {x} (hit : incident G x e) :
    (neighbors G (univ.erase (.inl x)) (.inr e)).card +
      mult G (G.first.get e) (G.second.get e) = d G (G.first.get e) + d G (G.second.get e) := by
  let A := BKWCut.star G (G.first.get e) ∪ BKWCut.star G (G.second.get e)
  have he : e ∈ A := mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩))
  have eq : neighbors G (univ.erase (.inl x)) (.inr e) =
      ({opposite G x e} : Nodes n).disjSum (A.erase e) := by
    ext (v|f)
    · have ne := G.distinct e
      rcases hit with rfl|rfl <;>
        simp [neighbors,opposite,conflict,incident,G.distinct e,(G.distinct e).symm] <;> aesop
    · simp [neighbors,conflict,touch,A,BKWCut.star,ne_comm]
  rw [eq,card_disjSum,card_singleton,add_comm 1,card_erase_add_one he]
  exact overlap G _ _

end MathPapers.Combinatorics.BKWCrownMultiCounts
