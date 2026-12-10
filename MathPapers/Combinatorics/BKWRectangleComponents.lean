import MathPapers.Combinatorics.BKWRectangleSubgraphs

/-! A sufficient condition for the mixed budgets of BKW Conjecture C.
At degree at most two there is no shore-size condition. For larger D,
every nontrivial component fits in K_(D-1,D), after choosing its shores.
The degree parameter in the conclusion belongs to the original graph. -/
namespace MathPapers.Combinatorics.BKWRectangleComponents

open Finset BKWCut BKWShannon BKWVertexGraph BKWRectangleSubgraphs BKWTotalColoring
open MZNCompleteBipartite (edgeStage_correct residual residual_count extend_edges small_vertices)
variable {n m : ℕ}

theorem small_degree (G : Multi n m) (bp : ∃ s, twoColor G univ s) (hd : maxDegree G ≤ 2) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  intro V E hv he
  obtain ⟨w,_,hw⟩ := edgeStage_correct G E bp he
  have two (x) : 2 ≤ (BKWVertexPaint.pal (residual G V w) x).card := by
    have le := (hv x).trans (residual_count G V w x)
    have deg := BKWSectionSeven.degree_le_max G x
    unfold BKWVertexPaint.pal
    omega
  obtain ⟨v,_,ok⟩ := small_vertices G _ hd bp two
  exact ⟨(v,w),extend_edges G V E v w hw ok⟩

def part (G : Multi n m) (side : Fin n → Bool) (x : Fin n) (b : Bool) :=
  (component G univ x).filter (fun y => side y = b)

theorem part_eq (G : Multi n m) (side : Fin n → Bool) (x : Fin n) (b : Bool) :
    shore (component G univ) side (component G univ x) b = part G side x b := by
  ext y
  simp only [shore,part,mem_filter,mem_univ,true_and]
  constructor
  · intro ⟨eq,hb⟩
    exact ⟨eq ▸ (component_spec G univ (mem_univ y)).1,hb⟩
  · intro ⟨hy,hb⟩
    exact ⟨component_eq_of_mem G (mem_univ _) hy,hb⟩

theorem isolated_component (G : Multi n m) {x : Fin n} (hx : ¬(star G x).Nonempty) :
    component G univ x = {x} := by
  have no {y} (h : linked G x y) : False := by
    obtain ⟨e,⟨a,_⟩ | ⟨_,a⟩⟩ := h
    · exact hx ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl a.symm⟩⟩
    · exact hx ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr a.symm⟩⟩
  obtain ⟨self,sub,_⟩ := component_spec G univ (mem_univ x)
  refine Subset.antisymm (connected_subset G (component_connected G univ x) sub ⟨x,self,mem_singleton_self _⟩ ?_)
    (singleton_subset_iff.mpr self)
  intro z hz y _ h
  exact False.elim (no ((mem_singleton.mp hz) ▸ h))

theorem component_edges (G : Multi n m) (e : Fin m) :
    component G univ (G.first.get e) = component G univ (G.second.get e) := by
  obtain ⟨hx,_,closed⟩ := component_spec G univ (mem_univ (G.first.get e))
  exact (component_eq_of_mem G (mem_univ _) (closed _ hx _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩)).symm

theorem shore_bound (G : Multi n m) (side : Fin n → Bool) (b : Bool) (k : ℕ) (one : 1 ≤ k)
    (size : ∀ x, (star G x).Nonempty → (part G side x b).card ≤ k) (c : Nodes n) :
    (shore (component G univ) side c b).card ≤ k := by
  by_cases h : (shore (component G univ) side c b).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨eq,_⟩ := (mem_filter.mp hx).2
    rw [← eq,part_eq]
    by_cases active : (star G x).Nonempty
    · exact size x active
    · unfold part
      rw [isolated_component G active]
      exact (card_filter_le _ _).trans ((card_singleton x).le.trans one)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- Component tests only use vertices incident with an edge. A choice of the
bipartition can be flipped independently on each component. -/
theorem componentwise (G : Multi n m) (side : Fin n → Bool) (hs : simple G) (bp : twoColor G univ side)
    (sizes : 3 ≤ maxDegree G → ∀ x, (star G x).Nonempty →
      (part G side x false).card < maxDegree G ∧ (part G side x true).card ≤ maxDegree G) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  by_cases hd : 3 ≤ maxDegree G
  · apply rectangles (component G univ) side G hs bp (component_edges G) (a := maxDegree G-1)
    · apply shore_bound _ _ _ _ (by omega)
      intro x hx
      have := (sizes hd x hx).1
      omega
    · exact shore_bound _ _ _ _ (by omega) (fun x hx => (sizes hd x hx).2)
    · omega
    · omega
  · intro V E hv he
    exact small_degree G ⟨side,bp⟩ (by omega) V E hv (fun e => (Nat.le_succ _).trans (he e))

/-- The same bound with a single rectangle containing every component. -/
theorem single_rectangle (G : Multi n m) (side : Fin n → Bool) (hs : simple G) (bp : twoColor G univ side)
    (sizes : 3 ≤ maxDegree G → (univ.filter (fun x => side x = false)).card < maxDegree G ∧
      (univ.filter (fun x => side x = true)).card ≤ maxDegree G) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  apply componentwise G side hs bp
  intro hd x _
  have sub (b : Bool) : part G side x b ⊆ univ.filter (fun y => side y = b) :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  exact ⟨(card_le_card (sub false)).trans_lt (sizes hd).1,(card_le_card (sub true)).trans (sizes hd).2⟩

/-- K_(3,4) with one edge missing. The first edge row is reversed. -/
def punctured : Multi 7 11 :=
  ⟨#v[3,0,0,0,1,1,1,1,2,2,2],#v[0,4,5,6,3,4,5,6,3,4,5],by decide⟩

def puncturedSide (x : Fin 7) := decide (3 ≤ x.val)

theorem punctured_case : BKWSectionSevenQuestions.mixedChoosable punctured 6 5 := by
  have hd : maxDegree punctured = 4 := by decide
  rw [←show maxDegree punctured + 2 = 6 by rw [hd],←show maxDegree punctured + 1 = 5 by rw [hd]]
  apply single_rectangle punctured puncturedSide
  · unfold simple
    decide
  · unfold twoColor
    decide
  · rw [hd]
    decide

-- Deleting a three-edge matching from K_(3,4) drops the maximum degree.
-- The old four-column host no longer supplies the new degree-three budget.
example :
    let G : Multi 7 9 := ⟨#v[0,0,0,1,1,1,2,2,2],#v[4,5,6,3,5,6,3,4,6],by decide⟩
    maxDegree G = 3 ∧ maxDegree G < (univ.filter (fun x => puncturedSide x = true)).card := by decide

-- Two nontrivial components and an isolated vertex use separate rectangles.
-- Six true-shore vertices in total cannot fit in a single three-column host.
example :
    let G : Multi 9 7 := ⟨#v[3,0,0,1,1,5,5],#v[0,2,4,2,3,6,7],by decide⟩
    let s := fun x : Fin 9 => decide (x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ 6 ≤ x.val)
    maxDegree G = 3 ∧ (univ.filter (fun x => s x = true)).card = 6 ∧
      BKWSectionSevenQuestions.mixedChoosable G 5 4 := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  let c (x : Fin 9) : Fin 3 := if x.val < 5 then 0 else if x.val < 8 then 1 else 2
  let side := fun x : Fin 9 => decide (x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ 6 ≤ x.val)
  apply rectangles c side _ (a := 2) (t := 3)
  · unfold simple
    decide
  · unfold twoColor
    decide
  · decide
  · decide
  · decide
  · decide
  · decide

end MathPapers.Combinatorics.BKWRectangleComponents
