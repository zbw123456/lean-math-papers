import MathPapers.Combinatorics.MZNCompleteBipartite

/-! A local deduction from BKW (1997), Theorem 3, for the mixed
budgets of §7, Conjecture C. Fix the colours of the false shore,
colour the edge lists after deleting the precoloured endpoint colour,
and finally choose colours on the independent true shore. -/
namespace MathPapers.Combinatorics.BKWShorePrecolor

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWDecomposition
open MZNCompleteBipartite (edgeStage used pickRows pickRows_correct)
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def preEnd (G : Multi n m) (side : Fin n → Bool) (e : Fin m) :=
  if side (G.first.get e) then G.second.get e else G.first.get e

def edgeLists (G : Multi n m) (side : Fin n → Bool) (c : Fin n → C) (E : Input m C) : Input m C :=
  Vector.ofFn fun e => (E.get e).filter fun a => decide (a ≠ c (preEnd G side e))

theorem edge_mem (G : Multi n m) (side : Fin n → Bool) (c : Fin n → C) (E : Input m C) (e a) :
    a ∈ (edgeLists G side c E).get e ↔ a ∈ E.get e ∧ a ≠ c (preEnd G side e) := by
  simp [edgeLists,BKWRegularize.row_get]

theorem edge_palette (G : Multi n m) (side : Fin n → Bool) (c : Fin n → C) (E : Input m C) (e) :
    ((edgeLists G side c E).get e).toFinset = (E.get e).toFinset.erase (c (preEnd G side e)) := by
  ext a
  simp only [List.mem_toFinset,mem_erase,edge_mem,and_comm]

theorem local_edges (G : Multi n m) (E : Input m C) (bp : ∃ s, twoColor G univ s)
    (room : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) :
    ∃ w, edgeStage G E = some w ∧ coloring G E w := by
  let F := Vector.replicate m true
  let s := partition G
  obtain ⟨w,out,mem,pr⟩ := BKWTheoremThree.theorem_3 (BKWBipartitePart.bipartite G F s) E
    (fun e => (max_le (bip_demand G s e false) (bip_demand G s e true)).trans (room e))
  exact ⟨w,out,mem,fun e f adj => pr e (mem_univ _) f (mem_univ _)
    (BKWBipartitePart.bip_adj G F s (partition_correct G bp) (by simp [F,Vector.get]) (by simp [F,Vector.get]) adj)⟩

def neighborColors (G : Multi n m) (c : Fin n → C) (x : Fin n) := (nbr G univ x).image c

def candidates (G : Multi n m) (V : Input n C) (c : Fin n → C) (w : Vector C m) (x : Fin n) :=
  (V.get x).filter fun a => decide (a ∉ neighborColors G c x ∧ a ∉ used G w x)

theorem candidates_mem (G : Multi n m) (V : Input n C) (c : Fin n → C) (w : Vector C m) (x a) :
    a ∈ candidates G V c w x ↔ a ∈ V.get x ∧ a ∉ neighborColors G c x ∧ a ∉ used G w x := by
  simp [candidates]

theorem candidates_exact (G : Multi n m) (V : Input n C) (c : Fin n → C) (w : Vector C m) (x) :
    (candidates G V c w x).toFinset =
      ((V.get x).toFinset \ neighborColors G c x) \ used G w x := by
  ext a
  simp [candidates_mem,and_assoc]

theorem candidate_card (G : Multi n m) (V : Input n C) (c : Fin n → C) (w : Vector C m) (x) :
    (candidates G V c w x).toFinset.card +
      ((V.get x).toFinset ∩ (neighborColors G c x ∪ used G w x)).card = (V.get x).toFinset.card := by
  have eq : (candidates G V c w x).toFinset = (V.get x).toFinset \ (neighborColors G c x ∪ used G w x) := by
    ext a
    simp [candidates_mem,not_or]
  rw [eq,card_sdiff_add_card_inter]

theorem candidates_count (G : Multi n m) (V : Input n C) (c : Fin n → C) (w : Vector C m) (x) :
    ((V.get x).toFinset \ neighborColors G c x).card ≤
    (candidates G V c w x).toFinset.card + (star G x).card := by
  rw [candidates_exact]
  exact (card_le_card_sdiff_add_card ..).trans (Nat.add_le_add_left (card_image_le (f := w.get)) _)

def choices (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (c : Fin n → C)
    (w : Vector C m) (x : Fin n) := if side x then candidates G V c w x else [c x]

def solve (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (c : Fin n → C) := do
  let w ← edgeStage G (edgeLists G side c E)
  let v ← pickRows (choices G side V c w) ∅
  pure (v,w)

/-- Sufficient budgets depend only on the colours left after precolouring.
The algorithm keeps the prescribed colours on every false-shore vertex. -/
theorem solve_correct (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (V : Input n C) (E : Input m C) (c : Fin n → C)
    (fixed : ∀ x, side x = false → c x ∈ V.get x)
    (edges : ∀ e, endpointMax G e ≤ ((E.get e).toFinset.erase (c (preEnd G side e))).card)
    (last : ∀ x, side x = true → (star G x).card < ((V.get x).toFinset \ neighborColors G c x).card) :
    ∃ z, solve G side V E c = some z ∧ totalLegal G V E z ∧
      ∀ x, side x = false → z.1.get x = c x := by
  let K := edgeLists G side c E
  obtain ⟨w,ew,ok⟩ := local_edges G K ⟨side,bp⟩ (fun e => (edge_palette G side c E e) ▸ edges e)
  have room (x) : 0 < (choices G side V c w x).toFinset.card := by
    cases hx : side x with
    | false => simp [choices,hx]
    | true =>
      simp only [choices,hx,if_true]
      have := candidates_count G V c w x
      have := last x hx
      omega
  obtain ⟨v,ev,pick⟩ := pickRows_correct (choices G side V c w) ∅ (by simpa using room)
  have low (x) (hx : side x = false) : v.get x = c x := by simpa [choices,hx] using (pick x).1
  have high (x) (hx : side x = true) : v.get x ∈ V.get x ∧ v.get x ∉ neighborColors G c x ∧ v.get x ∉ used G w x := by
    simpa [choices,hx,candidates_mem] using (pick x).1
  have cross (x y) (hx : side x = true) (hy : side y = false) (adj : linked G x y) : v.get x ≠ v.get y := by
    rw [low y hy]
    exact fun eq => (high x hx).2.1 (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,adj⟩,eq.symm⟩)
  have avoid (x e) (xe : incident G x e) : w.get e ≠ v.get x := by
    cases hx : side x with
    | true => exact fun eq => (high x hx).2.2 (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,xe⟩,eq⟩)
    | false =>
      rw [low x hx]
      have ne := ((edge_mem G side c E e _).mp (ok.1 e)).2
      rcases xe with rfl | rfl
      · simpa [preEnd,hx] using ne
      · have opp := bp _ (mem_univ _) _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
        have hfirst : side (G.first.get e) = true := by cases h : side (G.first.get e) <;> simp_all
        simpa [preEnd,hfirst] using ne
  refine ⟨(v,w),by simp [solve,show edgeLists G side c E = K from rfl,ew,ev],⟨⟨?_,?_⟩,⟨?_,ok.2⟩,?_⟩,low⟩
  · intro x
    cases hx : side x with
    | false => rw [low x hx]; exact fixed x hx
    | true => exact (high x hx).1
  · intro x y adj
    have ne := bp x (mem_univ _) y (mem_univ _) adj
    cases hx : side x <;> cases hy : side y <;> simp only [hx,hy,ne_eq,not_true_eq_false] at ne
    · exact (cross y x hy hx (swap G adj)).symm
    · exact cross x y hx hy adj
  · exact fun e => ((edge_mem G side c E e _).mp (ok.1 e)).1
  · exact fun e => ⟨avoid _ e (Or.inl rfl),avoid _ e (Or.inr rfl)⟩

theorem precolored_shore (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (V : Input n C) (E : Input m C) (c : Fin n → C) (fixed : ∀ x, side x = false → c x ∈ V.get x)
    (edges : ∀ e, endpointMax G e + 1 ≤ (E.get e).toFinset.card)
    (last : ∀ x, side x = true → (star G x).card + (neighborColors G c x).card + 1 ≤ (V.get x).toFinset.card) :
    ∃ z, solve G side V E c = some z ∧ totalLegal G V E z ∧
      ∀ x, side x = false → z.1.get x = c x := by
  apply solve_correct G side bp V E c fixed
  · intro e
    have := pred_card_le_card_erase (s := (E.get e).toFinset) (a := c (preEnd G side e))
    have := edges e
    omega
  · intro x hx
    have := card_le_card_sdiff_add_card (s := (V.get x).toFinset) (t := neighborColors G c x)
    have := last x hx
    omega


/-- For each nonempty false shore of a component, its vertex lists have a
common colour. Different components may use different common colours. -/
def componentCommon (G : Multi n m) (side : Fin n → Bool) (V : Input n C) :=
  ∀ x, side x = false → ∃ a : C, ∀ y ∈ component G univ x, side y = false → a ∈ V.get y

def options (side : Fin n → Bool) (V : Input n C) (K : Nodes n) : List C :=
  ((List.finRange n).flatMap V.get).filter fun a =>
    decide (∀ y ∈ K, side y = false → a ∈ V.get y)

theorem options_nonempty (G : Multi n m) (side : Fin n → Bool) (V : Input n C)
    (common : componentCommon G side V)
    (nonempty : ∀ x, side x = true → 0 < (V.get x).toFinset.card) (x) :
    options side V (component G univ x) ≠ [] := by
  let K := component G univ x
  have xx : x ∈ K := (component_spec G univ (mem_univ x)).1
  have enter (a : C) (v) (lv : a ∈ V.get v) (all : ∀ y ∈ K, side y = false → a ∈ V.get y) :
      a ∈ options side V K := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨v,List.mem_finRange v,lv⟩,decide_eq_true all⟩
  by_cases hit : ∃ v ∈ K, side v = false
  · obtain ⟨v,hv,sv⟩ := hit
    obtain ⟨a,all⟩ := common v sv
    rw [component_eq_of_mem G (mem_univ x) hv] at all
    exact List.ne_nil_of_mem (enter a v (all v hv sv) all)
  · have sx : side x = true := by cases h : side x <;> simp_all
    obtain ⟨a,ha⟩ := card_pos.mp (nonempty x sx)
    exact List.ne_nil_of_mem (enter a x (List.mem_toFinset.mp ha)
      (fun y hy sy => False.elim (hit ⟨y,hy,sy⟩)))

def componentPicks (G : Multi n m) (side : Fin n → Bool) (V : Input n C) :=
  BKWVariableLists.decode (Vector.ofFn fun x => (options side V (component G univ x)).head?)

theorem component_picks (G : Multi n m) (side : Fin n → Bool) (V : Input n C)
    (common : componentCommon G side V) (nonempty : ∀ x, side x = true → 0 < (V.get x).toFinset.card) :
    ∃ c, componentPicks G side V = some c ∧ (∀ x, side x = false → c.get x ∈ V.get x) ∧
      ∀ x y, linked G x y → c.get x = c.get y := by
  let rows := fun x => options side V (component G univ x)
  let a := Vector.ofFn fun x => (rows x).head?
  have ok (x) : rows x ≠ [] := options_nonempty G side V common nonempty x
  have get (x) : a.get x = some ((rows x).head (ok x)) := by
    simpa only [a,BKWRegularize.row_get] using List.head?_eq_head (ok x)
  obtain ⟨c,out,ec⟩ := BKWTheoremSeven.decode_full (fun x => ⟨_,get x⟩)
  have pick (x) : c.get x = (rows x).head (ok x) := Option.some.inj ((ec x).symm.trans (get x))
  refine ⟨c,out,fun x hx => ?_,fun x y linked => ?_⟩
  · have member : c.get x ∈ options side V (component G univ x) := pick x ▸ List.head_mem (ok x)
    exact (of_decide_eq_true (List.mem_filter.mp member).2) x (component_spec G univ (mem_univ x)).1 hx
  · obtain ⟨xx,_,closed⟩ := component_spec G univ (mem_univ x)
    have sides := component_eq_of_mem G (mem_univ x) (closed x xx y (mem_univ _) linked)
    have eq : a.get y = a.get x := by simp only [a,BKWRegularize.row_get,rows,sides]
    exact Option.some.inj ((ec x).symm.trans (eq.symm.trans (ec y)))

def solveComponents (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) := do
  let c ← componentPicks G side V
  solve G side V E c.get

theorem component_shore_local (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (V : Input n C) (E : Input m C) (common : componentCommon G side V)
    (edges : ∀ e, endpointMax G e + 1 ≤ (E.get e).toFinset.card)
    (last : ∀ x, side x = true → (star G x).card + min 1 (nbr G univ x).card + 1 ≤ (V.get x).toFinset.card) :
    ∃ z, solveComponents G side V E = some z ∧ totalLegal G V E z := by
  obtain ⟨c,out,fixed,across⟩ := component_picks G side V common
    (fun x hx => (Nat.zero_lt_succ _).trans_le (last x hx))
  have one (x) : (neighborColors G c.get x).card ≤ 1 := by
    letI : Nonempty C := ⟨c.get x⟩
    apply card_le_one_iff_subset_singleton.mpr
    use c.get x
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact mem_singleton.mpr (across x y (mem_filter.mp hy).2).symm
  obtain ⟨z,sol,ok,_⟩ := precolored_shore G side bp V E c.get fixed edges (fun x hx => by
    have le : (neighborColors G c.get x).card ≤ min 1 (nbr G univ x).card := le_min (one x) card_image_le
    have := last x hx
    omega)
  exact ⟨z,by simp [solveComponents,out,sol],ok⟩

theorem component_shore (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (V : Input n C) (E : Input m C) (common : componentCommon G side V)
    (edges : ∀ e, endpointMax G e + 1 ≤ (E.get e).toFinset.card)
    (last : ∀ x, side x = true → (star G x).card + 2 ≤ (V.get x).toFinset.card) :
    ∃ z, solveComponents G side V E = some z ∧ totalLegal G V E z := by
  apply component_shore_local G side bp V E common edges
  intro x hx
  have := last x hx
  omega

theorem conjecture_C_lists (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (V : Input n C) (E : Input m C) (common : componentCommon G side V)
    (vertices : ∀ x, BKWShannon.maxDegree G + 2 ≤ (V.get x).toFinset.card)
    (edges : ∀ e, BKWShannon.maxDegree G + 1 ≤ (E.get e).toFinset.card) :
    ∃ z, solveComponents G side V E = some z ∧ totalLegal G V E z := by
  apply component_shore G side bp V E common
  · intro e
    exact (Nat.add_le_add_right (max_le (BKWSectionSeven.degree_le_max G _) (BKWSectionSeven.degree_le_max G _)) 1).trans (edges e)
  · exact fun x _ => (Nat.add_le_add_right (BKWSectionSeven.degree_le_max G x) 2).trans (vertices x)

-- Two parallel edges between 0 and 2, another neighbour at 1,
-- a separate edge from 3 to 4, and isolated vertex 5.
def sample : Multi 6 4 := ⟨#v[0,2,1,3],#v[2,0,2,4],by decide⟩

def sampleSide (x : Fin 6) := decide (x = 2 ∨ x = 4 ∨ x = 5)
def sampleV : Input 6 ℕ := #v[[7,7],[7],[1,2,3,4,5],[11],[21,22,23],[30,30]]
def sampleE : Input 4 ℕ := #v[[7,1,2,3],[7,1,2,3],[7,1,2,3],[11,22]]
def sampleC (x : Fin 6) := if x = 3 then 11 else 7

example : (star sample 2).card = 3 ∧ (nbr sample univ 2).card = 2 ∧
    (neighborColors sample sampleC 2).card = 1 ∧ (neighborColors sample sampleC 5).card = 0 := by decide

example : ∃ z, solveComponents sample sampleSide sampleV sampleE = some z ∧ totalLegal sample sampleV sampleE z := by
  apply component_shore_local
  · unfold twoColor
    decide
  · intro x hx
    refine ⟨sampleC x,?_⟩
    exact (by decide : ∀ x : Fin 6, sampleSide x = false → ∀ y ∈ component sample univ x,
      sampleSide y = false → sampleC x ∈ sampleV.get y) x hx
  · decide
  · decide

-- Only two colours are supplied on the isolated-edge component.
#guard endpointMax sample 3 == 1 && BKWShannon.maxDegree sample == 3
#guard (solveComponents sample sampleSide sampleV sampleE).isSome
#guard (candidates sample sampleV sampleC #v[1,2,3,22] 2).toFinset == {4,5}

end MathPapers.Combinatorics.BKWShorePrecolor
