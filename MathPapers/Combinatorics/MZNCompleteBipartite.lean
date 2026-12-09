import MathPapers.Combinatorics.BKWCompleteBipartite
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! The mixed budgets of BKW Conjecture C on every simple K₂,ₙ. This is a
specialization of Matsuo–Zhou–Nishizeki (2007), Theorem 1. The local proof
colours edges first using BKW Theorem 3, then extends on the two shores. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.MZNCompleteBipartite

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWVertexPaint BKWVertexTheorem
open BKWShannon BKWTotalColoring BKWSectionSeven BKWCompleteBipartite

variable {a b k n m : ℕ} {C : Type*} [DecidableEq C]

theorem left_degree (i : Fin a) : (star (graph a b) (left b i)).card = b := by
  rw [left_star, card_image_of_injective]
  · simp
  · exact fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem right_degree (j : Fin b) : (star (graph a b) (right a j)).card = a := by
  rw [right_star, card_image_of_injective]
  · simp
  · exact fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)

theorem maximum_two (n : ℕ) : maxDegree (graph 2 n) = if n = 0 then 0 else max n 2 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    refine le_antisymm (Finset.sup_le ?_) (max_le ?_ ?_)
    · intro x _
      exact Fin.addCases (fun i => (left_degree i).le.trans (le_max_left _ _))
        (fun j => (right_degree j).le.trans (le_max_right _ _)) x
    · exact (left_degree (b := n+1) (0 : Fin 2)).ge.trans (degree_le_max _ _)
    · exact (right_degree (a := 2) (0 : Fin (n+1))).ge.trans (degree_le_max _ _)

def edgeStage (G : Multi n m) (E : Input m C) :=
  BKWTheoremThree.solve (BKWBipartitePart.bipartite G (Vector.replicate m true) (partition G)) E

theorem edgeStage_correct (G : Multi n m) (E : Input m C) (bp : ∃ s, twoColor G univ s)
    (he : ∀ e, maxDegree G ≤ (E.get e).toFinset.card) :
    ∃ w, edgeStage G E = some w ∧ BKWDecomposition.coloring G E w := by
  let F := Vector.replicate m true
  let s := partition G
  obtain ⟨w, out, mem, pr⟩ := BKWTheoremThree.theorem_3 (BKWBipartitePart.bipartite G F s) E (by
    intro e
    exact (max_le (bip_demand G s e false) (bip_demand G s e true)).trans
      ((max_le (degree_le_max G _) (degree_le_max G _)).trans (he e)))
  exact ⟨w, out, mem, fun e f adj => pr e (mem_univ _) f (mem_univ _)
    (BKWBipartitePart.bip_adj G F s (partition_correct G bp)
      (by simp [F,Vector.get]) (by simp [F,Vector.get]) adj)⟩

def used (G : Multi n m) (w : Vector C m) (x : Fin n) := (star G x).image w.get

def residual (G : Multi n m) (V : Input n C) (w : Vector C m) : Input n C :=
  Vector.ofFn fun x => (V.get x).filter (fun c => decide (c ∉ used G w x))

theorem residual_mem (G : Multi n m) (V : Input n C) (w : Vector C m) (x c) :
    c ∈ (residual G V w).get x ↔ c ∈ V.get x ∧ c ∉ used G w x := by
  simp [residual, BKWRegularize.row_get]

theorem residual_count (G : Multi n m) (V : Input n C) (w : Vector C m) (x) :
    (V.get x).toFinset.card ≤ ((residual G V w).get x).toFinset.card + (star G x).card := by
  have eq : ((residual G V w).get x).toFinset = (V.get x).toFinset \ used G w x := by
    ext c
    simp [residual_mem]
  rw [eq]
  exact (card_le_card_sdiff_add_card ..).trans (Nat.add_le_add_left card_image_le _)

theorem extend_edges (G : Multi n m) (V : Input n C) (E : Input m C)
    (v : Vector C n) (w : Vector C m) (hw : BKWDecomposition.coloring G E w)
    (hv : vertexLegal G (residual G V w) v) : totalLegal G V E (v,w) := by
  have avoid (x) := (residual_mem G V w x _).mp (hv.1 x)
  refine ⟨⟨fun x => (avoid x).1, hv.2⟩, hw, fun e => ⟨?_, ?_⟩⟩
  · intro eq
    exact (avoid _).2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, eq⟩)
  · intro eq
    exact (avoid _).2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩, eq⟩)

theorem small_vertices (G : Multi n m) (R : Input n C) (hd : maxDegree G ≤ 2)
    (bp : ∃ s, twoColor G univ s) (h : ∀ x, 2 ≤ (pal R x).card) :
    ∃ v, decode (table G R) = some v ∧ vertexLegal G R v := by
  apply decode_valid
  apply vertex_correct
  · exact vertex_budget G R (fun x => hd.trans (h x))
  · by_cases two : 2 ≤ maxDegree G
    · exact bipartite_components G R two bp (fun x => hd.trans (h x))
    · exact (uniform_vertices G R (fun x => (Nat.lt_of_not_ge two).trans_le (h x))).2

def pickRows (rows : Fin k → List C) (ban : Finset C) : Option (Vector C k) :=
  decode (Vector.ofFn fun i => (rows i).find? fun c => decide (c ∉ ban))

theorem pickRows_correct (rows : Fin k → List C) (ban : Finset C)
    (room : ∀ i, ban.card < (rows i).toFinset.card) :
    ∃ w, pickRows rows ban = some w ∧ ∀ i, w.get i ∈ rows i ∧ w.get i ∉ ban := by
  let choices := Vector.ofFn fun i => (rows i).find? fun c => decide (c ∉ ban)
  have present (i) : ∃ c, choices.get i = some c := by
    simp only [choices, BKWRegularize.row_get]
    cases hit : (rows i).find? (fun c => decide (c ∉ ban)) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      apply (Nat.not_le_of_lt (room i))
      apply card_le_card
      intro c hc
      simpa using List.find?_eq_none.mp hit c (List.mem_toFinset.mp hc)
  obtain ⟨w, out, eq⟩ := BKWTheoremSeven.decode_full present
  refine ⟨w, out, fun i => ?_⟩
  have hit := eq i
  simp only [choices, BKWRegularize.row_get] at hit
  exact ⟨List.mem_of_find?_eq_some hit, of_decide_eq_true (List.find?_some (p := fun c => decide (c ∉ ban)) hit)⟩

def joinShores (l : Vector C 2) (r : Vector C n) : Vector C (2+n) :=
  Vector.ofFn (Fin.addCases (motive := fun _ => C) l.get r.get)

def shoreVertices (n : ℕ) (R : Input (2+n) C) := do
  let l ← pickRows (fun i => R.get (left n i)) ∅
  let r ← pickRows (fun j => R.get (right 2 j)) (univ.image l.get)
  pure (joinShores l r)

theorem shoreVertices_correct (R : Input (2+n) C)
    (hl : ∀ i, 0 < (pal R (left n i)).card) (hr : ∀ j, 3 ≤ (pal R (right 2 j)).card) :
    ∃ v, shoreVertices n R = some v ∧ vertexLegal (graph 2 n) R v := by
  obtain ⟨l, el, ml⟩ := pickRows_correct (fun i => R.get (left n i)) ∅ (by simpa [pal] using hl)
  let ban := univ.image l.get
  have bound : ban.card ≤ 2 := card_image_le.trans (by simp)
  obtain ⟨r, er, mr⟩ := pickRows_correct (fun j => R.get (right 2 j)) ban
    (fun j => Nat.lt_of_succ_le ((Nat.succ_le_succ bound).trans (hr j)))
  let v := joinShores l r
  have vl (i) : v.get (left n i) = l.get i := by simp [v,joinShores,left,BKWRegularize.row_get]
  have vr (j) : v.get (right 2 j) = r.get j := by simp [v,joinShores,right,BKWRegularize.row_get]
  dsimp [ban] at er
  refine ⟨v, by simp [v,shoreVertices,el,er], ?_, ?_⟩
  · exact Fin.addCases (fun i => (vl i) ▸ (ml i).1) (fun j => (vr j) ▸ (mr j).1)
  · have ends (e) : v.get ((graph 2 n).first.get e) ≠ v.get ((graph 2 n).second.get e) := by
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
      change v.get ((graph 2 n).first.get (edge i j)) ≠ v.get ((graph 2 n).second.get (edge i j))
      rw [first_edge,second_edge,vl,vr]
      exact fun eq => (mr j).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    rintro x y ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ends e
    · exact (ends e).symm

def solve (n : ℕ) (V : Input (2+n) C) (E : Input (2*n) C) := do
  let G := graph 2 n
  let w ← edgeStage G E
  let R := residual G V w
  let v ← if n ≤ 2 then decode (table G R) else shoreVertices n R
  pure (v,w)

theorem solve_correct (n : ℕ) (V : Input (2+n) C) (E : Input (2*n) C)
    (hv : ∀ x, maxDegree (graph 2 n) + 2 ≤ (V.get x).toFinset.card)
    (he : ∀ e, maxDegree (graph 2 n) ≤ (E.get e).toFinset.card) :
    ∃ z, solve n V E = some z ∧ totalLegal (graph 2 n) V E z := by
  let G := graph 2 n
  obtain ⟨w, ew, hw⟩ := edgeStage_correct G E (BKWCompleteBipartite.bipartite 2 n) he
  let R := residual G V w
  have count (x) : maxDegree G + 2 ≤ (pal R x).card + (star G x).card :=
    (hv x).trans (residual_count G V w x)
  have two (x) : 2 ≤ (pal R x).card := by
    have := count x
    have := degree_le_max G x
    omega
  by_cases small : n ≤ 2
  · have hd : maxDegree G ≤ 2 := by
      rw [show G = graph 2 n from rfl,maximum_two]
      split <;> omega
    obtain ⟨v,ev,ok⟩ := small_vertices G R hd (BKWCompleteBipartite.bipartite 2 n) two
    dsimp only [R,G] at ew ev
    exact ⟨(v,w),by simp [solve,ew,small,ev],
      extend_edges G V E v w hw ok⟩
  · have hd : n ≤ maxDegree G :=
      (left_degree (b := n) (0 : Fin 2)).ge.trans (degree_le_max G _)
    obtain ⟨v,ev,ok⟩ := shoreVertices_correct R (fun i => Nat.zero_lt_of_lt (two (left n i))) (fun j => by
      have h := count (right 2 j)
      rw [show (star G (right 2 j)).card = 2 from right_degree j] at h
      omega)
    dsimp only [R,G] at ew ev
    exact ⟨(v,w),by simp [solve,ew,small,ev],
      extend_edges G V E v w hw ok⟩

theorem k_two_n (n : ℕ) : BKWSectionSevenQuestions.mixedChoosable (graph 2 n)
    (maxDegree (graph 2 n) + 2) (maxDegree (graph 2 n) + 1) := by
  intro V E hv he
  obtain ⟨z,_,ok⟩ := solve_correct n V E hv (fun e => (Nat.le_succ _).trans (he e))
  exact ⟨z,ok⟩

end MathPapers.Combinatorics.MZNCompleteBipartite
