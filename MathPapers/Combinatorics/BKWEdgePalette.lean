import MathPapers.Combinatorics.BKWLocalShore
import MathPapers.Combinatorics.BKWShorePrecolor

/-! Paint vertices first. Only the tight incident row palettes constrain the first shore. -/
namespace MathPapers.Combinatorics.BKWEdgePalette
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWShannon
open MZNCompleteBipartite (edgeStage)
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def tight (G : Multi n m) (E : Input m C) (e : Fin m) := (E.get e).toFinset.card ≤ endpointMax G e + 1

instance (G : Multi n m) (E : Input m C) (e) : Decidable (tight G E e) := inferInstanceAs (Decidable (_ ≤ _))

def excluded (G : Multi n m) (E : Input m C) (x : Fin n) : Finset C :=
  ((star G x).filter (tight G E)).biUnion fun e => (E.get e).toFinset

theorem excluded_iff (G : Multi n m) (E : Input m C) (x c) : c ∈ excluded G E x ↔
    ∃ e, incident G x e ∧ tight G E e ∧ c ∈ E.get e := by simp [excluded,BKWCut.star,and_assoc]

def reduced (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) : Input n C :=
  Vector.ofFn fun x => if side x then V.get x else (V.get x).filter fun c => decide (c ∉ excluded G E x)

theorem reduced_mem (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (x c) :
    c ∈ (reduced G side V E).get x ↔ c ∈ V.get x ∧ (side x = false → c ∉ excluded G E x) := by
  cases h : side x <;> simp [reduced,Vector.get,h]

theorem trim_one (G : Multi n m) (E : Input m C) (v : Vector C n) {e}
    (escape : v.get (G.first.get e) ∉ E.get e ∨ v.get (G.second.get e) ∉ E.get e) :
    (E.get e).toFinset.card ≤ ((trim G E v).get e).toFinset.card+1 := by
  let P := (E.get e).toFinset
  have subset (a : C) (h : ∀ c ∈ E.get e, c ≠ a → c ∈ (trim G E v).get e) :
      P.erase a ⊆ ((trim G E v).get e).toFinset := by
    intro c hc
    obtain ⟨ne,mem⟩ := mem_erase.mp hc
    exact List.mem_toFinset.mpr (h c (List.mem_toFinset.mp mem) ne)
  have bound (a : C) (h : ∀ c ∈ E.get e, c ≠ a → c ∈ (trim G E v).get e) : P.card ≤ ((trim G E v).get e).toFinset.card + 1 := by
    have low := pred_card_le_card_erase (s := P) (a := a)
    have high := card_le_card (subset a h)
    omega
  rcases escape with h|h
  · exact bound (v.get (G.second.get e)) fun c hc ne => (trim_mem ..).mpr ⟨hc,fun eq => h (eq ▸ hc),ne⟩
  · exact bound (v.get (G.first.get e)) fun c hc ne => (trim_mem ..).mpr ⟨hc,ne,fun eq => h (eq ▸ hc)⟩

theorem edge_room (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (v : Vector C n)
    (bp : twoColor G univ side) (ok : vertexLegal G (reduced G side V E) v)
    (he : ∀ e, endpointMax G e + 1 ≤ (E.get e).toFinset.card) (e) : endpointMax G e ≤ ((trim G E v).get e).toFinset.card := by
  by_cases h : tight G E e
  · have avoid (x) (hx : side x = false) (inc : incident G x e) : v.get x ∉ E.get e := fun hc =>
      ((reduced_mem ..).mp (ok.1 x)).2 hx ((excluded_iff ..).mpr ⟨e,inc,h,hc⟩)
    have ends := bp _ (mem_univ _) _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    have either : side (G.first.get e) = false ∨ side (G.second.get e) = false := by
      cases a : side (G.first.get e) <;> cases b : side (G.second.get e) <;> simp_all
    have one := trim_one G E v (either.imp (fun a => avoid _ a (Or.inl rfl)) (fun b => avoid _ b (Or.inr rfl)))
    have := he e
    omega
  · have two := trim_card G E v e
    unfold tight at h
    omega

def solve (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) := do
  let v ← BKWLocalShore.paint G side (reduced G side V E)
  let w ← edgeStage G (trim G E v)
  pure (v,w)

theorem solve_correct (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C)
    (bp : twoColor G univ side) (left : ∀ x, side x = false → ∃ c ∈ V.get x, c ∉ excluded G E x)
    (right : ∀ x, side x = true → (nbr G univ x).card < (V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e+1 ≤ (E.get e).toFinset.card) : ∃ w, solve G side V E = some w ∧ totalLegal G V E w := by
  let R := reduced G side V E
  have last (x) (hx : side x = true) : (nbr G univ x).card < (R.get x).toFinset.card := by
    simpa [R,reduced,Vector.get,hx] using right x hx
  have nonempty (x) : 0 < (R.get x).toFinset.card := by
    cases hx : side x with
    | true => exact (Nat.zero_le _).trans_lt (last x hx)
    | false =>
      obtain ⟨c,hc,h⟩ := left x hx
      exact card_pos.mpr ⟨c,List.mem_toFinset.mpr ((reduced_mem ..).mpr ⟨hc,fun _ => h⟩)⟩
  obtain ⟨v,out,vert⟩ := BKWLocalShore.paint_correct G side R bp nonempty last
  have vertex : vertexLegal G V v := ⟨fun x => ((reduced_mem ..).mp (vert.1 x)).1,vert.2⟩
  obtain ⟨w,edge,legal⟩ := BKWShorePrecolor.local_edges G (trim G E v) ⟨side,bp⟩ (edge_room G side V E v bp vert he)
  exact ⟨(v,w),by simp [solve,show reduced G side V E = R from rfl,out,edge],assemble G V E v w vertex legal⟩

end MathPapers.Combinatorics.BKWEdgePalette
