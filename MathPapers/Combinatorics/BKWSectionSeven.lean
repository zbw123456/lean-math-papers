import MathPapers.Combinatorics.BKWEndBlock
import MathPapers.Combinatorics.BKWEightConfigurations
import MathPapers.Combinatorics.BKWSevenChoice
import MathPapers.Combinatorics.BKWTotalTime

/-! BKW §7, p. 202. Separate budgets count distinct colours. The same
vertex-first program receives only the graph and its lists. The component
and block arguments below discharge the hypotheses of Corollaries 5.1–5.2. -/
namespace MathPapers.Combinatorics.BKWSectionSeven

open Finset BKWCut BKWVertexGraph BKWVertexPaint BKWVertexTheorem BKWShannon
open BKWVariableLists BKWTotalColoring BKWTotalTime BKWSevenChoice
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def completeGraph (G : Multi n m) := BKWSevenSurface.simple G ∧ clique G univ

def oddCycleGraph (G : Multi n m) :=
  BKWSevenSurface.simple G ∧ connected G univ ∧ oddCycle G univ

theorem degree_le_max (G : Multi n m) (x) : (star G x).card ≤ maxDegree G :=
  le_sup (f := fun z => (star G z).card) (mem_univ x)

theorem vertex_budget (G : Multi n m) (V : Input n C) (hv : ∀ x, maxDegree G ≤ (pal V x).card) :
    sufficient G univ V :=
  fun x _ => (neighbor_degree G univ x).trans ((degree_le_max G x).trans (hv x))

theorem tight_or_slack (G : Multi n m) (D : Nodes n) (V : Input n C)
    (hv : ∀ x, maxDegree G ≤ (pal V x).card) :
    (∃ x ∈ D, (nbr G D x).card < (pal V x).card) ∨ ∀ x ∈ D, (nbr G D x).card = maxDegree G := by
  classical
  by_cases slack : ∃ x ∈ D, (nbr G D x).card < (pal V x).card
  · exact Or.inl slack
  push_neg at slack
  exact Or.inr fun x hx => le_antisymm ((neighbor_degree G D x).trans (degree_le_max G x))
    ((hv x).trans (slack x hx))

theorem bipartite_nonclique (G : Multi n m) {D : Nodes n} {r : Fin n} (hr : r ∈ D)
    (two : 2 ≤ (nbr G D r).card) {b} (bp : twoColor G D b) : ¬ clique G D := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  obtain ⟨xd,rx⟩ := mem_filter.mp hx
  obtain ⟨yd,ry⟩ := mem_filter.mp hy
  intro cl
  have h₁ := bp r hr x xd rx
  have h₂ := bp r hr y yd ry
  have h₃ := bp x xd y yd (cl x xd y yd ne)
  have impossible : ∀ i j k : Bool, i ≠ j → i ≠ k → j ≠ k → False := by decide
  exact impossible _ _ _ h₁ h₂ h₃

theorem bipartite_components (G : Multi n m) (V : Input n C) (hd : 2 ≤ maxDegree G)
    (bp : ∃ b, twoColor G univ b) (hv : ∀ x, maxDegree G ≤ (pal V x).card) : componentCondition G V := by
  obtain ⟨b,hb⟩ := bp
  intro r
  let D := component G univ r
  obtain ⟨hr,sub,_⟩ := component_spec G univ (mem_univ r)
  rcases tight_or_slack G D V hv with slack | reg
  · exact Or.inl slack
  have part : twoColor G D b := fun x hx y hy => hb x (sub hx) y (sub hy)
  exact Or.inr (BKWEndBlock.regular_good_block G (component_connected G univ r) reg
    (bipartite_nonclique G hr ((reg r hr).symm ▸ hd) part) (fun h => h.2 ⟨b,part⟩))

theorem tight_simple (G : Multi n m) (reg : ∀ x ∈ univ, (nbr G univ x).card = maxDegree G) :
    BKWSevenSurface.simple G := by
  intro x
  apply injOn_of_card_image_eq
  rw [← BKWEightConfigurations.neighbors_eq, reg x (mem_univ x)]
  exact le_antisymm (by rw [← reg x (mem_univ x)]; exact neighbor_degree G univ x) (degree_le_max G x)

theorem connected_components (G : Multi n m) (V : Input n C) (con : connected G univ)
    (nc : ¬ completeGraph G) (no : ¬ oddCycleGraph G) (hv : ∀ x, maxDegree G ≤ (pal V x).card) :
    componentCondition G V := by
  intro r
  obtain ⟨hr,sub,closed⟩ := component_spec G univ (mem_univ r)
  have eq := Subset.antisymm sub (connected_subset G con (Subset.refl _) ⟨r,mem_univ _,hr⟩ closed)
  rw [eq]
  rcases tight_or_slack G univ V hv with slack | reg
  · exact Or.inl slack
  have simpG := tight_simple G reg
  exact Or.inr (BKWEndBlock.regular_good_block G con reg (fun cl => nc ⟨simpG,cl⟩)
    (fun odd => no ⟨simpG,con,odd⟩))

theorem theorem_C (G : Multi n m) (V : Input n C) (E : Input m C) (bp : ∃ b, twoColor G univ b)
    (hd : 2 ≤ maxDegree G) (hv : ∀ x, maxDegree G ≤ (V.get x).toFinset.card)
    (he : ∀ e, maxDegree G + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve true G V E = some w ∧ totalLegal G V E w := by
  apply corollary_5_1 G V E bp (vertex_budget G V hv) (bipartite_components G V hd bp hv)
  intro e
  exact (Nat.add_le_add_right (max_le (degree_le_max G _) (degree_le_max G _)) 2).trans (he e)

theorem theorem_C_uniform (G : Multi n m) (bp : ∃ b, twoColor G univ b) (hd : 2 ≤ maxDegree G) :
    totalChoosable G (maxDegree G + 2) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := theorem_C G V E bp hd (fun x => (Nat.le_add_right _ _).trans (hv x)) he
  exact ⟨w,ok⟩

theorem theorem_D (G : Multi n m) (V : Input n C) (E : Input m C) (con : connected G univ)
    (nc : ¬ completeGraph G) (no : ¬ oddCycleGraph G)
    (hv : ∀ x, maxDegree G ≤ (V.get x).toFinset.card)
    (he : ∀ e, 3 * maxDegree G / 2 + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve false G V E = some w ∧ totalLegal G V E w := by
  apply corollary_5_2 G V E (vertex_budget G V hv) (connected_components G V con nc no hv)
  intro e
  apply le_trans _ (he e)
  have h₁ := degree_le_max G (G.first.get e)
  have h₂ := degree_le_max G (G.second.get e)
  simp only [edgeBound]
  omega

theorem theorem_D_uniform (G : Multi n m) : totalChoosable G (3 * maxDegree G / 2 + 2) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := shannon_uniform G V E hv he
  exact ⟨w,ok⟩

/-- Both branches, including the uniform D branch on exceptional graphs,
return the solver value within the same charged-operation bound. -/
theorem algorithm_time (bip : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) :
    (execute bip G V E).value = solve bip G V E ∧
    (execute bip G V E).clock () ≤ 1000000 * (inputSize V E + 1)^12 :=
  ⟨execute_value bip G V E, time_bound bip G V E⟩

end MathPapers.Combinatorics.BKWSectionSeven
