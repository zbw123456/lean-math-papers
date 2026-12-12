import MathPapers.Combinatorics.BKWCrownBundleHall

/-! Extend a colouring of the complement via distinct representatives. -/
namespace MathPapers.Combinatorics.BKWCrownBundlePaste
open Finset BKWCut BKWSevenPaint BKWCrownBundleHall
variable {n m : ℕ}

theorem paste (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (ok : valid G L Dᶜ w) (f : Item n m → ℕ)
    (supply : ∀ i ∈ D, f i ∈ (free G L Dᶜ w i).toFinset)
    (proper : ∀ i ∈ D, ∀ j ∈ D, conflict G i j → f i ≠ f j) :
    ∃ v, valid G L univ v := by
  let v := table fun i => if i ∈ D then some (f i) else entry w i
  have new {i} (h : i ∈ D) : entry v i = some (f i) := by simp [v,lookup,h]
  have old {i} (h : i ∉ D) : entry v i = entry w i := by simp [v,lookup,h]
  have cross {i j} (a : i ∈ D) (b : j ∉ D) (link : conflict G i j) : entry v i ≠ entry v j := by
    rw [new a,old b]
    intro eq
    have mem := supply i a
    rw [free_set] at mem
    exact (mem_sdiff.mp mem).2 (mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨mem_compl.mpr b,link⟩,by simp [←eq]⟩)
  refine ⟨v,?_,?_⟩
  · intro i _
    by_cases h : i ∈ D
    · have mem := supply i h
      rw [free_set] at mem
      exact ⟨_,List.mem_toFinset.mp (mem_sdiff.mp mem).1,new h⟩
    rw [old h]
    exact ok.1 _ (mem_compl.mpr h)
  · intro i _ j _ link
    by_cases a : i ∈ D
    · by_cases b : j ∈ D
      · rw [new a,new b]
        exact fun eq => proper i a j b link (Option.some.inj eq)
      exact cross a b link
    by_cases b : j ∈ D
    · exact (cross b a (flip_conflict G link)).symm
    rw [old a,old b]
    exact ok.2 _ (mem_compl.mpr a) _ (mem_compl.mpr b) link

theorem block (G : Multi n m) (L : Item n m → List ℕ) (B : Active n m) {x y t : Item n m}
    (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (ht : t ∉ B) (skip : ¬ conflict G y t)
    (w : Table n m ℕ) (ok : valid G L (insert t B)ᶜ w)
    (room : ∀ i ∈ B, i ≠ y → B.card ≤ (free G L (insert t B)ᶜ w i).toFinset.card)
    (exception : B.card ≤ (free G L (insert t B)ᶜ w y).toFinset.card+1)
    (two : 2 ≤ (free G L (insert t B)ᶜ w t).toFinset.card) :
    ∃ v, valid G L univ v := by
  obtain ⟨f,supply,inj,sep⟩ := reserve B (fun i => (free G L (insert t B)ᶜ w i).toFinset)
    hx hy ne ht room exception two
  apply paste G L (insert t B) w ok f supply
  intro i hi j hj link
  rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
  · exact (BKWSevenPaint.no_self G _ link).elim
  · exact (sep j b (by rintro rfl; exact skip (flip_conflict G link))).symm
  · exact sep i a (by rintro rfl; exact skip link)
  · exact fun eq => BKWSevenPaint.no_self G j ((inj a b eq) ▸ link)

end MathPapers.Combinatorics.BKWCrownBundlePaste
