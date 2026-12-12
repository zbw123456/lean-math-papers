import MathPapers.Combinatorics.JMSPasteLayout

/-! Count only neighbours that survive deletion. Rows through the outer end are charged once. -/
namespace MathPapers.Combinatorics.JMSPasteExternal
open Finset JMSRingShortest JMSRingFrame JMSRingRows JMSCyclePolynomial BKWCut
  BKWSevenPaint BKWSevenState JMSPasteLayout JMSPatternBudget BKWVertexGraph
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)

theorem vertex_count (i) : (neighbors G (deleted F)ᶜ (.inl (F.v i))).card ≤ 1 := by
  letI : Nonempty (Item n m) := ⟨.inl (F.z i)⟩
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨.inl (F.z i),?_⟩
  rintro (x|e) h
  · obtain ⟨keep,link⟩ := mem_filter.mp h
    obtain ⟨e,hit⟩ := (show linked G (F.v i) x from link)
    have inc : incident G (F.v i) e := hit.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)
    have inc' : incident G x e := hit.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)
    have no (j) : x ≠ F.v j := by rintro rfl; exact mem_compl.mp keep (vertex F j)
    have p : e ∈ BKWCut.star G (F.v i) := mem_filter.mpr ⟨mem_univ _,inc⟩
    rw [star_rows] at p
    simp only [mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|rfl
    · exact ((endpoints (F.along _) |>.mp inc').elim (no _) (no _)).elim
    · exact ((endpoints (F.along _) |>.mp inc').elim (no _) (no _)).elim
    · have eq := (endpoints (F.spoke _) |>.mp inc').resolve_left (no _)
      simp [eq]
  · exact (mem_compl.mp (mem_filter.mp h).1 (absent F (mem_filter.mp h).2)).elim

theorem touch_iff {e x y f} (h : Ends G e x y) : touch G e f ↔ incident G x f ∨ incident G y f := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact or_comm

theorem rim_count (i) : (neighbors G (deleted F)ᶜ (.inr (F.e i))).card = 0 := by
  apply card_eq_zero.mpr
  rw [←not_nonempty_iff_eq_empty]
  rintro ⟨x,h⟩
  rcases x with (x|e)
  · obtain ⟨keep,inc⟩ := mem_filter.mp h
    rcases (endpoints (F.along i)).mp inc with rfl|rfl <;> exact mem_compl.mp keep (vertex F _)
  · obtain ⟨keep,inc⟩ := mem_filter.mp h
    change _ ≠ _ ∧ touch G _ _ at inc
    rcases (touch_iff (F.along i)).mp inc.2 with a|a <;> exact mem_compl.mp keep (absent F a)

def pool (G : Multi n m) (x : Fin n) : Active n m :=
  insert (.inl x) ((BKWCut.star G x).image Sum.inr)

include F in
theorem pool_card (x) : (pool G x).card ≤ 4 := by
  have b : ((BKWCut.star G x).image (Sum.inr : Fin m → Item n m)).card ≤ (BKWCut.star G x).card := card_image_le
  exact (card_insert_le ..).trans (Nat.succ_le_succ (b.trans (F.degree x).le))

theorem pool_edge {x e} (inc : incident G x e) : Sum.inr e ∈ pool G x :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,inc⟩))

theorem external (i) : neighbors G (deleted F)ᶜ (.inr (F.t i)) ⊆ pool G (F.z i) := by
  rintro (x|e) h
  · obtain ⟨keep,inc⟩ := mem_filter.mp h
    rcases (endpoints (F.spoke i)).mp inc with rfl|rfl
    · exact (mem_compl.mp keep (vertex F _)).elim
    · exact mem_insert_self ..
  · obtain ⟨keep,inc⟩ := mem_filter.mp h
    change _ ≠ _ ∧ touch G _ _ at inc
    rcases (touch_iff (F.spoke i)).mp inc.2 with a|a
    · exact (mem_compl.mp keep (absent F a)).elim
    · exact pool_edge a

theorem spoke_count (i) : (neighbors G (deleted F)ᶜ (.inr (F.t i))).card +
    (groupAt F.z i).card ≤ 4 := by
  let f : Circ k → Item n m := fun j => .inr (F.t j)
  let A := (groupAt F.z i).image f
  let B := neighbors G (deleted F)ᶜ (.inr (F.t i))
  have small : A ⊆ pool G (F.z i) := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [←(mem_filter.mp hj).2]
    exact pool_edge ((endpoints (F.spoke j)).mpr (Or.inr rfl))
  have dis : Disjoint B A := by
    apply disjoint_left.mpr
    intro x hx ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_compl.mp (mem_filter.mp hx).1 (outer F j)
  have size : A.card = (groupAt F.z i).card :=
    card_image_of_injective _ (fun _ _ h => spoke_inj F (Sum.inr.inj h))
  rw [←size,←card_union_of_disjoint dis]
  exact (card_le_card (union_subset (external F i) small)).trans (pool_card F _)

end MathPapers.Combinatorics.JMSPasteExternal
