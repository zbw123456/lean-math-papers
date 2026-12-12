import MathPapers.Combinatorics.JMSPatternColor

/-! The deleted set contains exactly the cycle vertices and all rows at them. -/
namespace MathPapers.Combinatorics.JMSPasteLayout
open Finset JMSRingShortest JMSRingFrame JMSRingRows JMSCyclePolynomial BKWCut
  BKWSevenPaint BKWSevenState
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)

def item (p : Slot (k+1)) : Item n m :=
  if p.2 = 0 then .inl (F.v p.1) else if p.2 = 1 then .inr (F.e p.1) else .inr (F.t p.1)

def deleted : Active n m := univ.image (item F)

theorem inj : Function.Injective (item F) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [item,F.best.1.1.eq_iff,(edge_inj F).eq_iff,(spoke_inj F).eq_iff,
      JMSRingRows.disjoint F,Ne.symm (JMSRingRows.disjoint F j i)]

theorem here (i) (a : Fin 3) : item F (i,a) ∈ deleted F := mem_image_of_mem _ (mem_univ _)

theorem vertex (i) : Sum.inl (F.v i) ∈ deleted F := here F i 0
theorem rim (i) : Sum.inr (F.e i) ∈ deleted F := here F i 1
theorem outer (i) : Sum.inr (F.t i) ∈ deleted F := here F i 2

theorem absent {i e} (hit : incident G (F.v i) e) : Sum.inr e ∈ deleted F := by
  have mem : e ∈ BKWCut.star G (F.v i) := mem_filter.mpr ⟨mem_univ _,hit⟩
  rw [star_rows] at mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact rim F _
  · exact rim F _
  · exact outer F _

theorem preserve : held G (deleted F)ᶜ := by
  intro e one two
  apply mem_compl.mpr
  intro bad
  have avoid (i) : ¬ incident G (F.v i) e := by
    rintro (eq|eq)
    · exact mem_compl.mp one (eq ▸ vertex F i)
    · exact mem_compl.mp two (eq ▸ vertex F i)
  obtain ⟨⟨i,a⟩,_,eq⟩ := mem_image.mp bad
  fin_cases a <;> simp [item] at eq
  · subst e
    exact avoid i ((along F i i).mpr (Or.inl rfl))
  · subst e
    exact avoid i ((spoke F i i).mpr rfl)

theorem proper_subset : edges (deleted F)ᶜ ≠ univ := by
  intro eq
  have h : F.e 0 ∈ edges (deleted F)ᶜ := eq.symm ▸ mem_univ _
  exact mem_compl.mp (mem_filter.mp h).2 (rim F 0)

end MathPapers.Combinatorics.JMSPasteLayout
