import MathPapers.Combinatorics.BKWCrownMultiFill

/-! The only possible equality has equal endpoint degrees and simple remaining stars. -/
namespace MathPapers.Combinatorics.BKWCrownMulti
open Finset BKWCut BKWVertexGraph BKWSevenState BKWForestBundles BKWCrownMultiCounts
  BKWCrownMultiFill BKWCrownEdge CGMNColorGap
variable {n m : ℕ} {strict : Bool}

theorem opposite_of_mem (G : Multi n m) {x z : Fin n} (ne : x ≠ z) {e}
    (h : e ∈ bundle G x z) : opposite G x e = z := by
  obtain ⟨a,b⟩ := (mem_bundle G).mp h
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all [opposite,G.distinct e]

theorem outside (G : Multi n m) {x y : Fin n} (ne : x ≠ y)
    (tight : sdeg G x + mult G x y = d G x + 1) :
    ∀ z, z ≠ x → z ≠ y → mult G x z ≤ 1 := by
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
  have le : sdeg G x ≤ (A.image (opposite G x)).card + 1 :=
    (card_le_card sub).trans (card_insert_le ..)
  have eq : A.card + mult G x y = d G x := card_sdiff_add_card_eq_card (filter_subset ..)
  have inj : Set.InjOn (opposite G x) A :=
    card_image_iff.mp (le_antisymm card_image_le (by omega))
  intro z zx zy
  have mem {e} (h : e ∈ bundle G x z) : e ∈ A := by
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,((mem_bundle G).mp h).1⟩,fun b =>
      zy ((opposite_of_mem G zx.symm h).symm.trans (opposite_of_mem G ne b))⟩
  exact card_le_one.mpr fun _ a _ b =>
    inj (mem a) (mem b) ((opposite_of_mem G zx.symm a).trans (opposite_of_mem G zx.symm b).symm)

def Strong (G : Multi n m) (x y : Fin n) :=
  totalNumber G + mult G x y + 1 ≤ d G x + d G y ∨
    (2*d G x = totalNumber G + mult G x y ∧
     2*d G y = totalNumber G + mult G x y ∧
     sdeg G x + mult G x y = d G x + 1 ∧ sdeg G y + mult G x y = d G y + 1 ∧
     ∀ z, z ≠ x → z ≠ y → mult G x z ≤ 1 ∧ mult G y z ≤ 1)

theorem precise (G : Multi n m) (ok : Critical strict G) (e : Fin m) :
    Strong G (G.first.get e) (G.second.get e) := by
  unfold Strong
  apply or_iff_not_imp_left.mpr
  intro low
  have a := forced G ok e (x := G.first.get e) (Or.inl rfl) (by omega)
  have b := forced G ok e (x := G.second.get e) (Or.inr rfl) (by omega)
  have u := distinct_bound G (G.distinct e)
  have v := distinct_bound G (G.distinct e).symm
  have swap : mult G (G.second.get e) (G.first.get e) = mult G (G.first.get e) (G.second.get e) :=
    congrArg Finset.card (bundle_swap G _ _)
  exact ⟨by omega,by omega,by omega,by omega,fun z zx zy =>
    ⟨outside G (G.distinct e) (by omega) z zx zy,outside G (G.distinct e).symm (by omega) z zy zx⟩⟩

theorem linked_bound (G : Multi n m) (ok : Critical strict G) {x y}
    (h : linked G x y) : Strong G x y := by
  obtain ⟨e,he⟩ := h
  have strong := precise G ok e
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact strong
  · unfold Strong at *
    have swap : mult G (G.second.get e) (G.first.get e) = mult G (G.first.get e) (G.second.get e) :=
      congrArg Finset.card (bundle_swap G _ _)
    rw [swap]
    rcases strong with h|⟨a,b,c,d',f⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨b,a,d',c,fun z zx zy => (f z zy zx).symm⟩

end MathPapers.Combinatorics.BKWCrownMulti
