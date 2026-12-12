import MathPapers.Combinatorics.BKWCoreTransfer
import MathPapers.Combinatorics.BKWRectangleSubgraphs

/-! Restore the original 2-core solver under individual fringe vertex budgets.
During the edge scan previously coloured vertices keep their entries.
A restored vertex only sees its surviving neighbours and incident rows. -/
namespace MathPapers.Combinatorics.BKWCoreListProfile

open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreLeaf
open BKWForestRank BKWCoreFill BKWCoreInduced BKWVariableLists BKWTotalColoring BKWNineRestriction

variable {n m : ℕ}

def padded (L : Item n m → List ℕ) (D : ℕ) : Item n m → List ℕ :=
  Sum.elim (fun x => L (.inl x) ++ List.range (D+2)) (fun e => L (.inr e))

theorem padded_supply (L : Item n m → List ℕ) (D : ℕ) (edge : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card) :
    supplied (padded L D) D := by
  refine ⟨fun x => ?_,edge⟩
  have sub : (List.range (D+2)).toFinset ⊆ ((padded L D) (.inl x)).toFinset := by
    intro c hc
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hc))
  simpa only [List.toFinset_card_of_nodup List.nodup_range,List.length_range] using card_le_card sub

theorem scan_pad (G : Multi n m) (L : Item n m → List ℕ) (D) (S) (x) (w : Table n m ℕ) (k) :
    scan G (padded L D) S x w k = scan G L S x w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,ih]
    split <;> rfl

theorem scan_edges (G : Multi n m) (L : Item n m → List ℕ) (S : Nodes n) (x) (w : Table n m ℕ)
    {D} (cap : maxDegree G ≤ D) (edge : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card)
    (leaf : (nbr G S x).card ≤ 1) (ok : valid G L (active G (S.erase x)) w) :
    valid G L (stage G S x m) (scan G L S x w m) ∧
    preserved (active G (S.erase x)) (scan G L S x w m) w := by
  have ok' : valid G (padded L D) (active G (S.erase x)) w := by
    refine ⟨?_,ok.2⟩
    intro i hi
    obtain ⟨c,hc,assign⟩ := ok.1 i hi
    refine ⟨c,?_,assign⟩
    cases i with
    | inl v => exact List.mem_append_left _ hc
    | inr e => exact hc
  obtain ⟨checked,same⟩ := scan_correct G (padded L D) S x w cap (padded_supply L D edge) leaf ok' m le_rfl
  rw [scan_pad] at checked same
  refine ⟨⟨?_,checked.2⟩,same⟩
  intro i hi
  cases i with
  | inr e => exact checked.1 _ hi
  | inl v =>
    have old : Sum.inl v ∈ active G (S.erase x) := (vertex_active ..).mpr
      (mem_erase.mpr ((stage_vertex ..).mp hi))
    obtain ⟨c,hc,hval⟩ := ok.1 _ old
    exact ⟨c,hc,(same _ old).trans hval⟩

def survivingRows (G : Multi n m) (S : Nodes n) (x : Fin n) :=
  (rows G S).filter (incident G x)

theorem vertex_room (G : Multi n m) (S : Nodes n) (x : Fin n) :
    (neighbors G (stage G S x m) (.inl x)).card ≤ (nbr G S x).card + (survivingRows G S x).card := by
  have sub : neighbors G (stage G S x m) (.inl x) ⊆ (nbr G S x).disjSum (survivingRows G S x) := by
    intro j hj
    obtain ⟨hj,rel⟩ := mem_filter.mp hj
    cases j with
    | inl v => exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨((stage_vertex ..).mp hj).2,rel⟩)
    | inr e => exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((stage_edge ..).mp hj).1⟩,rel⟩)
  simpa only [card_disjSum] using card_le_card sub

def room (G : Multi n m) (L : Item n m → List ℕ) (S : Nodes n) (x : Fin n) : Prop :=
  (nbr G S x).card + (survivingRows G S x).card < (L (.inl x)).toFinset.card

theorem add_leaf (G : Multi n m) (L : Item n m → List ℕ) (S : Nodes n) {x} (hx : x∈S)
    (w : Table n m ℕ) {D} (cap : maxDegree G ≤ D) (edge : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card)
    (leaf : (nbr G S x).card ≤ 1) (enough : room G L S x)
    (ok : valid G L (active G (S.erase x)) w) :
    valid G L (active G S) (addLeaf G L S x w) ∧ preserved (active G (S.erase x)) (addLeaf G L S x w) w := by
  obtain ⟨checked,same⟩ := scan_edges G L S x w cap edge leaf ok
  refine ⟨?_,?_⟩
  · rw [←finish_stage G S hx]
    exact extend _ _ _ _ _ checked (by simp) ((vertex_room G S x).trans_lt enough)
  · intro j hj
    have ne : j ≠ Sum.inl x := by intro eq; subst j; simp at hj
    simpa [addLeaf,fill,lookup,ne] using same j hj

theorem restore (G : Multi n m) (L : Item n m → List ℕ) (w : Table n m ℕ) {D}
    (cap : maxDegree G ≤ D) (edge : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card)
    (fixed : Nodes n) (slack : ∀ x, x∉fixed → ∀ S, x∈S → (nbr G S x).card ≤ 1 → room G L S x)
    (k) (S : Nodes n) (included : fixed ⊆ coreOn G k S) (ok : valid G L (active G (coreOn G k S)) w) :
    valid G L (active G S) (restoreOn G L w k S) ∧
      preserved (active G (coreOn G k S)) (restoreOn G L w k S) w := by
  induction k generalizing S with
  | zero => exact ⟨ok,fun _ _ => rfl⟩
  | succ k ih =>
    cases h : leaf? G S with
    | none => simp only [coreOn,h,restoreOn] at *; exact ⟨ok,fun _ _ => rfl⟩
    | some x =>
      simp only [coreOn,h,restoreOn] at included ok ⊢
      obtain ⟨hx,leaf⟩ := picked h
      have outside : x∉fixed := fun hin => (mem_erase.mp ((coreOn_subset ..) (included hin))).1 rfl
      obtain ⟨good,old⟩ := ih _ included ok
      obtain ⟨done,keep⟩ := add_leaf G L S hx _ cap edge leaf (slack x outside S hx leaf) good
      exact ⟨done,fun j hj => (keep j (active_mono G (coreOn_subset ..) hj)).trans (old j hj)⟩

theorem solve_correct (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (v c) {D}
    (cap : maxDegree G ≤ D) (edges : ∀ e, D+1 ≤ (E.get e).toFinset.card)
    (fringe : ∀ x, x∉core G → ∀ S, x∈S → (nbr G S x).card ≤ 1 → room G (lists V E) S x)
    (ok : totalLegal (BKWCoreTransfer.graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E) (v,c)) :
    ∃ a b, BKWCoreTransfer.solve G V E v c = some (a,b) ∧ totalLegal G V E (a,b) ∧
      (∀ i, a.get (embed (core G) i) = v.get i) ∧ (∀ i, b.get (embed (rows G (core G)) i) = c.get i) := by
  obtain ⟨good,old⟩ := restore G (lists V E) _ cap edges (core G) fringe n univ (fun _ h => h)
    (seed_valid G (core G) V E v c ok)
  let w := BKWCoreTransfer.liftTable G V E v c
  have full : valid G (lists V E) (BKWTheoremSeven.start n m 1) w := by
    simpa only [BKWTheoremSeven.start,reduceCtorEq,if_false,active_all] using good
  have present (i : Item n m) : ∃ t, entry w i = some t := by
    obtain ⟨t,_,h⟩ := full.1 i (by simp [BKWTheoremSeven.start]); exact ⟨t,h⟩
  obtain ⟨a,b,da,db,legal⟩ := BKWTheoremSeven.total_result G V E w full
  obtain ⟨a',da',va⟩ := BKWTheoremSeven.decode_full (a := w.1) fun x => present (.inl x)
  obtain ⟨b',db',vb⟩ := BKWTheoremSeven.decode_full (a := w.2) fun e => present (.inr e)
  have ea := Option.some.inj (da'.symm.trans da); subst a'
  have eb := Option.some.inj (db'.symm.trans db); subst b'
  refine ⟨a,b,?_,legal,?_,?_⟩
  · change (do let s ← BKWVariableLists.decode w.1; let t ← BKWVariableLists.decode w.2; pure (s,t)) = _
    simp [da,db]
  · intro i
    apply Option.some.inj
    exact (va _).symm.trans ((old (.inl _) (by simp [core,member])).trans (seed_get G (core G) v c (.inl i)))
  · intro i
    apply Option.some.inj
    have hi := row_ends G (core G) i
    exact (vb _).symm.trans ((old (.inr _) ((edge_active ..).mpr hi)).trans (seed_get G (core G) v c (.inr i)))

end MathPapers.Combinatorics.BKWCoreListProfile
