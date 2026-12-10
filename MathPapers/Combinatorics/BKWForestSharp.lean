import MathPapers.Combinatorics.BKWForestBundles

/-! Exact ordinary and uniform list total chromatic numbers of finite
loopless multigraphs with forest support. A maximum-size parallel bundle
adds a second compulsory vertex colour; otherwise the maximum star and its
centre suffice. Both parameters include isolated vertices. -/
namespace MathPapers.Combinatorics.BKWForestSharp

open Finset BKWCut BKWTotalColoring BKWVariableLists BKWVertexGraph BKWSevenChoice BKWShannon
open BKWForestLeaves BKWForestRank BKWForestOrder BKWForestColoring BKWForestBundles
open CGMNReplacementBounds BKWSevenPaint
variable {n m : ℕ} (G : Multi n m)

def number :=
  if n=0 then 0 else if m=0 then 1 else if MaxBundle G then maxDegree G+2 else maxDegree G+1

theorem budget_le_number (forest : IsForest G) (i : Item n m) : budget G (rank G) i ≤ number G := by
  by_cases hn : n=0
  · subst n
    rcases i with v | e
    · exact Fin.elim0 v
    · exact Fin.elim0 (G.first.get e)
  by_cases hm : m=0
  · subst m
    rcases i with v | e
    · have root : ¬(olderVertices G (rank G) v).Nonempty := by
        rintro ⟨p,hp⟩
        obtain ⟨f,_⟩ := ((mem_older G _).mp hp).1
        exact Fin.elim0 f
      simp [number,hn,root_budget G _ v root]
    · exact Fin.elim0 e
  by_cases full : MaxBundle G
  · simp only [number,if_neg hn,if_neg hm,if_pos full]
    rcases i with v | e
    · exact (vertex_budget_le G _ v).trans (Nat.add_le_add_right (star_le G v) 2)
    · exact (Nat.add_le_add_right (star_le G _) 1).trans (by omega)
  · simp only [number,if_neg hn,if_neg hm,if_neg full]
    rcases i with v | e
    · by_cases parent : (olderVertices G (rank G) v).Nonempty
      · obtain ⟨p,hp⟩ := parent
        have rel := ((mem_older G _).mp hp).1
        have neq : v ≠ p := fun eq => BKWVertexGraph.no_self G p (eq ▸ rel)
        have strict := lt_of_le_of_ne (bundle_le G v p) (fun eq => full ⟨v,p,neq,eq⟩)
        rw [child_budget G _ (rank_injective G forest) (unique_parent G forest) v p hp]
        change (bundle G v p).card + 2 ≤ _
        omega
      · rw [root_budget G _ v parent]; omega
    · exact Nat.add_le_add_right (star_le G _) 1

theorem solve_optimal (forest : IsForest G) {C : Type*} [DecidableEq C] (V : Input n C) (E : Input m C)
    (hv : ∀ x, number G ≤ (V.get x).toFinset.card) (he : ∀ e, number G ≤ (E.get e).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  apply solve_local G forest V E
  rintro (v | e)
  · exact (budget_le_number G forest (.inl v)).trans (hv v)
  · exact (budget_le_number G forest (.inr e)).trans (he e)

theorem ordinary_lower {k : ℕ} (h : ordinaryColorable G k) : number G ≤ k := by
  by_cases hn : n=0
  · simp [number,hn]
  have base : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨v,_,eq⟩ := exists_mem_eq_sup _ base (fun x => (star G x).card)
  change maxDegree G = _ at eq
  have lower := star_lower G h v
  by_cases hm : m=0
  · simp only [number,if_neg hn,if_pos hm]
    omega
  by_cases full : MaxBundle G
  · simp only [number,if_neg hn,if_neg hm,if_pos full]
    obtain ⟨x,y,xy,xycard⟩ := full
    have link := (isolated_pair G xy xycard (by omega)).1
    exact xycard ▸ bundle_lower G h link
  · simp only [number,if_neg hn,if_neg hm,if_neg full,eq]
    exact lower

theorem exact_numbers (forest : IsForest G) :
    IsLeast {k | ordinaryColorable G k} (number G) ∧ IsLeast {k | totalChoosable G k} (number G) := by
  have upper : totalChoosable G (number G) := by
    intro V E hv he
    obtain ⟨w,_,ok⟩ := solve_optimal G forest V E hv he
    exact ⟨w,ok⟩
  exact ⟨⟨ordinary_of_lists G upper,fun _ => ordinary_lower G⟩,
    ⟨upper,fun _ h => ordinary_lower G (ordinary_of_lists G h)⟩⟩

end MathPapers.Combinatorics.BKWForestSharp
