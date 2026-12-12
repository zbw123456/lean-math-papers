import MathPapers.Combinatorics.BKWThresholdCross

/-! Restore the internal rows of the omitted side before its vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdInternal
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWSevenPaint
  BKWSevenBlock BKWSevenBatch BKWThresholdCross BKWVariableLists BKWTotalColoring
  BKWCoreInduced BKWSectionSevenQuestions BKWNineRestriction
open BKWThresholdCut (middle)
variable {n m D : ℕ}

theorem absent (G : Multi n m) {S : Nodes n} {e} (miss : e ∉ afterRows G S) :
    G.first.get e ∉ S ∧ G.second.get e ∉ S := by
  simp [afterRows,rows,cross] at miss
  tauto

theorem internal (G : Multi n m) {S : Nodes n} (ok : Admissible G D S)
    {e} (miss : e ∉ afterRows G S) :
    (neighbors G (middle S) (.inr e)).card ≤ D := by
  obtain ⟨a,b⟩ := absent G miss
  have none : verticesOn (middle S : Active n m) (G.first.get e) (G.second.get e) = ∅ := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,mz⟩ := mem_inter.mp hz
      rcases mem_insert.mp h with rfl|h
      · exact (a (inl_mem_disjSum.mp mz)).elim
      · obtain rfl := mem_singleton.mp h
        exact (b (inl_mem_disjSum.mp mz)).elim
    · simp
  have h := edge_neighbors G (middle S) (e := e) (by simp [middle])
  rw [none,card_empty,BKWThresholdCut.all_rows] at h
  have := ok.2.1 e miss
  omega

theorem extend_rows (G : Multi n m) {S : Nodes n} (ok : Admissible G D S) (L : Item n m → List ℕ)
    (budget : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card)
    (k : ℕ) (T : Active n m) (fuel : (middle S \ T).card ≤ k)
    (lo : visible G S ⊆ T) (hi : T ⊆ middle S)
    (w) (good : valid G L T w) : ∃ t, valid G L (middle S) t := by
  by_cases eq : T = middle S
  · exact ⟨w,eq ▸ good⟩
  induction k generalizing T w with
  | zero =>
    exact (eq (Subset.antisymm hi (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel))))).elim
  | succ k ih =>
    obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr (show middle S \ T ≠ ∅ from
      fun p => eq (Subset.antisymm hi (sdiff_eq_empty_iff_subset.mp p)))
    obtain ⟨present,fresh⟩ := mem_sdiff.mp h
    cases i with
    | inl x => exact (fresh (lo (inl_mem_disjSum.mpr (inl_mem_disjSum.mp present)))).elim
    | inr e =>
      have miss : e ∉ afterRows G S := fun p => fresh (lo (inr_mem_disjSum.mpr p))
      have sub : neighbors G T (.inr e) ⊆ neighbors G (middle S) (.inr e) := filter_subset_filter _ hi
      have count := (card_le_card sub).trans (internal G ok miss)
      have done := BKWSevenPaint.extend G L T _ w good fresh (lt_of_le_of_lt count (budget e))
      by_cases last : insert (Sum.inr e) T = middle S
      · exact ⟨_,last ▸ done⟩
      have less : middle S \ insert (Sum.inr e) T = (middle S \ T).erase (Sum.inr e) := by
        ext t; simp; tauto
      have := card_erase_add_one h
      exact ih _ (by rw [less]; omega) (lo.trans (subset_insert ..)) (insert_subset present hi)
        _ done last

theorem transfer (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (cut : Admissible G D S)
    (sub : mixedChoosable (induced G S) (D+2) (D+1)) : mixedChoosable G (D+2) (D+1) := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,ok⟩ := sub (takeInput S V) (takeInput (rows G S) E)
    (fun x => by simpa using hv (embed S x)) (fun e => by simpa using he (embed (rows G S) e))
  have start := seed_valid G S V E v c ok
  rw [←before] at start
  have good := batch_correct G (lists V E) (visible G S) (cross G S) (sideOf S) _ start
    (separated_rows G S) (room G cap cut _ he) (fun e => lt_of_lt_of_le (Nat.succ_pos _) (he e))
  have hi : visible G S ⊆ middle S := by
    rintro (x|e) h
    · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp h)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  obtain ⟨t,ready⟩ := extend_rows G cut (lists V E) he _ _ le_rfl (Subset.refl _) hi _ good
  obtain ⟨w,done⟩ := BKWThresholdBatch.vertices G (lists V E) (D := D) hv _ S le_rfl cut.1 t ready
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w
    (by simpa [BKWTheoremSeven.start] using done)
  exact ⟨(a,b),legal⟩

end MathPapers.Combinatorics.BKWThresholdInternal
