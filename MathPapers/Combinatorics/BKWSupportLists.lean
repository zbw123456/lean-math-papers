import MathPapers.Combinatorics.BKWShorePrecolor

/-! A local consequence of BKW's degree-list vertex theorem and Theorem 3.
We distinguish the number of different neighbours from the degree counting
parallel edges. The edge-first proof also covers bipartite multicircuits. -/
namespace MathPapers.Combinatorics.BKWSupportLists

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWVertexPaint BKWVertexTheorem
open BKWShannon BKWTotalColoring BKWSectionSeven MZNCompleteBipartite
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def demand (G : Multi n m) (x : Fin n) := max 2 (nbr G univ x).card

/-- A nonempty bipartite component with two different neighbours at every
vertex has an end block which is neither complete nor an odd cycle. -/
theorem good_block (G : Multi n m) {D : Nodes n} {r : Fin n} (hr : r ∈ D)
    (con : connected G D) {side} (bp : twoColor G D side) (two : ∀ x ∈ D, 2 ≤ (nbr G D x).card) :
    ∃ B, block G D B ∧ ¬clique G B ∧ ¬oddCycle G B := by
  obtain ⟨y,hy⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (two r hr))
  obtain ⟨yd,ry⟩ := mem_filter.mp hy
  have yr : y ≠ r := fun eq => no_self G r (eq ▸ ry)
  obtain ⟨B,a,sub,rob,ab,inside,closed⟩ := BKWEndBlock.terminal_piece G D D.card hr
    ⟨y,mem_erase.mpr ⟨yr,yd⟩⟩ (Subset.refl _) con (fun _ _ _ _ hv _ => hv) le_rfl
  have ⟨z,hz⟩ := inside
  obtain ⟨za,zb⟩ := mem_erase.mp hz
  have keep : nbr G D z ⊆ nbr G B z := by
    intro w hw
    obtain ⟨wd,adj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨closed z zb za w wd adj,adj⟩
  have part : twoColor G B side := fun x hx y hy => bp x (sub hx) y (sub hy)
  exact ⟨B,BKWEndBlock.terminal_block G sub rob ab inside closed,
    bipartite_nonclique G zb ((two z (sub zb)).trans (card_le_card keep)) part,fun h => h.2 ⟨side,part⟩⟩

theorem support_vertices (G : Multi n m) (L : Input n C) (bp : ∃ s, twoColor G univ s)
    (large : ∀ x, demand G x ≤ (pal L x).card) :
    ∃ v, BKWVariableLists.decode (table G L) = some v ∧ vertexLegal G L v := by
  obtain ⟨side,hside⟩ := bp
  apply decode_valid
  apply vertex_correct
  · exact fun x _ => (le_max_right ..).trans (large x)
  intro r
  let D := component G univ r
  obtain ⟨hr,sub,_⟩ := component_spec G univ (mem_univ r)
  by_cases slack : ∃ x ∈ D, (nbr G D x).card < (pal L x).card
  · exact Or.inl slack
  push_neg at slack
  exact Or.inr (good_block G hr (component_connected G univ r)
    (fun x hx y hy => hside x (sub hx) y (sub hy))
    (fun x hx => (le_max_left ..).trans ((large x).trans (slack x hx))))

def solve (G : Multi n m) (V : Input n C) (E : Input m C) := do
  let w ← edgeStage G E
  let v ← BKWVariableLists.decode (table G (residual G V w))
  return (v,w)

theorem solve_correct (G : Multi n m) (V : Input n C) (E : Input m C)
    (bp : ∃ s, twoColor G univ s) (hv : ∀ x, (star G x).card + demand G x ≤ (V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) :
    ∃ w, solve G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨w,out,ok⟩ := BKWShorePrecolor.local_edges G E bp he
  obtain ⟨v,pick,vert⟩ := support_vertices G (residual G V w) bp (fun x => by
    have left := residual_count G V w x
    have large := hv x
    unfold pal
    omega)
  exact ⟨(v,w),by simp [solve,out,pick],extend_edges G V E v w ok vert⟩

theorem mixed_budget (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (room : ∀ x, (star G x).card + (nbr G univ x).card ≤ maxDegree G + 2) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G + 2) (maxDegree G) := by
  intro V E hv he
  obtain ⟨w,_,ok⟩ := solve_correct G V E bp (fun x => (show _ ≤ maxDegree G + 2 from by
    unfold demand
    have d := degree_le_max G x
    have h := room x
    omega).trans (hv x)) (fun e => (max_le (degree_le_max G _) (degree_le_max G _)).trans (he e))
  exact ⟨w,ok⟩

theorem two_neighbours (G : Multi n m) (bp : ∃ s, twoColor G univ s)
    (two : ∀ x, (nbr G univ x).card ≤ 2) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G + 2) (maxDegree G) :=
  mixed_budget G bp fun x => Nat.add_le_add (degree_le_max G x) (two x)

end MathPapers.Combinatorics.BKWSupportLists
