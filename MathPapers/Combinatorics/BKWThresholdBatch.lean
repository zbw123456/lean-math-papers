import MathPapers.Combinatorics.BKWThresholdCut

/-! Edges first, then the omitted vertices. -/
namespace MathPapers.Combinatorics.BKWThresholdBatch
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWSevenPaint
  BKWSevenBlock BKWSevenBatch BKWThresholdCut BKWVariableLists BKWTotalColoring
  BKWCoreInduced BKWSectionSevenQuestions BKWNineRestriction
variable {n m D : ℕ}

theorem count (G : Multi n m) (S : Nodes n) (x) :
    (neighbors G (middle S) (.inl x)).card ≤ (nbr G univ x).card + degree G univ x := by
  have sub : neighbors G (middle S) (.inl x) ⊆ (nbr G univ x).disjSum (incidentRows G univ x) := by
    rintro (v|e) h
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    · exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  exact (card_le_card sub).trans_eq (card_disjSum ..)

theorem vertices (G : Multi n m) (L : Item n m → List ℕ)
    (budget : ∀ x, D+2 ≤ (L (.inl x)).toFinset.card)
    (k : ℕ) (S : Nodes n) (fuel : (univ \ S).card ≤ k)
    (low : ∀ x ∉ S, (nbr G univ x).card + degree G univ x < D+2)
    (w) (ok : valid G L (middle S) w) : ∃ t, valid G L univ t := by
  induction k generalizing S w with
  | zero =>
    have eq : S = univ := eq_univ_of_forall fun x => by
      by_contra h
      have := card_pos.mpr (show (univ \ S).Nonempty from ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)
      omega
    have all : (middle S : Active n m) = univ := by ext (x|e) <;> simp [middle,eq]
    exact ⟨w,all ▸ ok⟩
  | succ k ih =>
    by_cases eq : S = univ
    · have all : (middle S : Active n m) = univ := by ext (x|e) <;> simp [middle,eq]
      exact ⟨w,all ▸ ok⟩
    obtain ⟨x,_,hx⟩ := Set.exists_of_ssubset (show (S : Set (Fin n)) ⊂ (↑(univ : Nodes n) : Set (Fin n)) from
      coe_ssubset.mpr (ssubset_univ_iff.mpr eq))
    have less : univ \ insert x S = (univ \ S).erase x := by ext y; simp
    have f := card_erase_add_one (show x ∈ univ \ S from mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    have fresh : Sum.inl x ∉ (middle S : Active n m) := by simpa [middle] using (show x ∉ S from hx)
    have room := lt_of_le_of_lt (count G S x) ((low x hx).trans_le (budget x))
    have good := BKWSevenPaint.extend G L (middle S) _ w ok fresh room
    have id : insert (Sum.inl x) (middle S : Active n m) = middle (insert x S) := by
      ext (y|e) <;> simp [middle]
    rw [id] at good
    exact ih _ (by rw [less]; omega) (fun y hy => low y (fun h => hy (mem_insert_of_mem h))) _ good

theorem transfer (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (cut : Condition G D S)
    (sub : mixedChoosable (induced G S) (D+2) (D+1)) : mixedChoosable G (D+2) (D+1) := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,ok⟩ := sub (takeInput S V) (takeInput (rows G S) E)
    (fun x => by simpa using hv (embed S x)) (fun e => by simpa using he (embed (rows G S) e))
  have start := seed_valid G S V E v c ok
  rw [←before] at start
  have good := batch_correct G (lists V E) (middle S) (batchRows G S) (sideOf S) _ start
    (separated_rows G cut) (room G cap cut _ he) (fun e => lt_of_lt_of_le (Nat.succ_pos _) (he e))
  obtain ⟨w,done⟩ := vertices G (lists V E) (D := D) hv _ S le_rfl cut.1 _ good
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w
    (by simpa [BKWTheoremSeven.start] using done)
  exact ⟨(a,b),legal⟩

end MathPapers.Combinatorics.BKWThresholdBatch
