import MathPapers.Combinatorics.MZNCompleteBipartite

/-! A local sufficient condition for the mixed budgets in BKW Conjecture C.
The true side is coloured last. Its colour exclusions count distinct
neighbouring vertices, whereas edge exclusions count edge identities. -/
namespace MathPapers.Combinatorics.BKWLocalShore

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWTotalColoring
open MZNCompleteBipartite (edgeStage edgeStage_correct residual residual_count extend_edges pickRows pickRows_correct)
variable {n m k : ℕ} {C : Type*} [DecidableEq C]

def fits (G : Multi n m) (side : Fin n → Bool) (D : ℕ) :=
  ∀ x, side x = true → (star G x).card + (nbr G univ x).card ≤ D+1

def banned (G : Multi n m) (first : Vector C n) (x : Fin n) :=
  (nbr G univ x).image first.get

def remaining (G : Multi n m) (side : Fin n → Bool) (R : Input n C) (first : Vector C n) (x : Fin n) :=
  if side x then (R.get x).filter (fun c => decide (c ∉ banned G first x))
  else [first.get x]

theorem remaining_nonempty (G : Multi n m) (side : Fin n → Bool) (R : Input n C) (first : Vector C n)
    (room : ∀ x, side x = true → (nbr G univ x).card < (R.get x).toFinset.card) (x : Fin n) :
    0 < (remaining G side R first x).toFinset.card := by
  cases h : side x with
  | false => simp [remaining,h]
  | true =>
    have eq : (remaining G side R first x).toFinset = (R.get x).toFinset \ banned G first x := by
      ext c; simp [remaining,h]
    have count := card_le_card_sdiff_add_card (s := (R.get x).toFinset) (t := banned G first x)
    have bound : (banned G first x).card ≤ (nbr G univ x).card := card_image_le
    rw [eq]
    have := room x h
    omega

/-- Fix the false-shore coordinates of the first table, then choose freely
among the remaining colours on the true shore. -/
def paint (G : Multi n m) (side : Fin n → Bool) (R : Input n C) := do
  let first ← pickRows R.get ∅
  pickRows (remaining G side R first) ∅

theorem paint_correct (G : Multi n m) (side : Fin n → Bool) (R : Input n C)
    (bp : twoColor G univ side) (nonempty : ∀ x, 0 < (R.get x).toFinset.card)
    (room : ∀ x, side x = true → (nbr G univ x).card < (R.get x).toFinset.card) :
    ∃ v, paint G side R = some v ∧ vertexLegal G R v := by
  obtain ⟨first,out₁,valid₁⟩ := pickRows_correct R.get ∅ (by simpa using nonempty)
  obtain ⟨v,out₂,valid₂⟩ := pickRows_correct (remaining G side R first) ∅
    (by simpa using remaining_nonempty G side R first room)
  have fixed (x) (hx : side x = false) : v.get x = first.get x := by
    simpa [remaining,hx] using (valid₂ x).1
  have last (x) (hx : side x = true) : v.get x ∈ R.get x ∧ v.get x ∉ banned G first x := by
    simpa [remaining,hx] using (valid₂ x).1
  have cross (x y) (hx : side x = true) (hy : side y = false) (adj : linked G x y) :
      v.get x ≠ v.get y := by
    rw [fixed y hy]
    exact fun eq => (last x hx).2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,adj⟩,eq.symm⟩)
  refine ⟨v,by simp [paint,out₁,out₂],fun x => ?_,fun x y adj => ?_⟩
  · cases h : side x with
    | false => rw [fixed x h]; exact (valid₁ x).1
    | true => exact (last x h).1
  · have ne := bp x (mem_univ _) y (mem_univ _) adj
    cases hx : side x <;> cases hy : side y <;> simp only [hx,hy,ne_eq,not_true_eq_false] at ne
    · exact (cross y x hy hx (swap G adj)).symm
    · exact cross x y hx hy adj

def solve (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) := do
  let w ← edgeStage G E
  let v ← paint G side (residual G V w)
  pure (v,w)

/-- A fixed upper bound D is useful when restricting to an edge subgraph. -/
theorem solve_correct (G : Multi n m) (side : Fin n → Bool) (D : ℕ) (bp : twoColor G univ side)
    (hd : maxDegree G ≤ D) (hs : fits G side D) (V : Input n C) (E : Input m C)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, maxDegree G ≤ (E.get e).toFinset.card) :
    ∃ z, solve G side V E = some z ∧ totalLegal G V E z := by
  obtain ⟨w,ew,ok⟩ := edgeStage_correct G E ⟨side,bp⟩ he
  let R := residual G V w
  have count (x) : D+2 ≤ (R.get x).toFinset.card + (star G x).card := (hv x).trans (residual_count G V w x)
  obtain ⟨v,ev,vok⟩ := paint_correct G side R bp (fun x => by
    have := (BKWSectionSeven.degree_le_max G x).trans hd
    have := count x
    omega) (fun x hx => by
    have := hs x hx
    have := count x
    omega)
  dsimp only [R] at ev
  exact ⟨(v,w),by simp [solve,ew,ev],extend_edges G V E v w ok vok⟩

theorem local_shore (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (hs : fits G side (maxDegree G)) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G) := by
  intro V E hv he
  obtain ⟨z,_,ok⟩ := solve_correct G side _ bp le_rfl hs V E hv he
  exact ⟨z,ok⟩

theorem conjecture_C (G : Multi n m) (side : Fin n → Bool) (bp : twoColor G univ side)
    (hs : fits G side (maxDegree G)) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  exact local_shore G side bp hs V E hv (fun e => (Nat.le_succ _).trans (he e))

/-- Keep any subset of the edges, retaining their endpoints and the original degree budget. -/
theorem restriction_bounds (G : Multi n m) (H : Multi n k) (f : Fin k ↪ Fin m)
    (fst : ∀ e, G.first.get (f e) = H.first.get e)
    (snd : ∀ e, G.second.get (f e) = H.second.get e) :
    (∀ x, (star H x).card ≤ (star G x).card) ∧ (∀ x, nbr H univ x ⊆ nbr G univ x) ∧
    ∀ x y, linked H x y → linked G x y := by
  have linked' (x y) (h : linked H x y) : linked G x y := by
    obtain ⟨e,he⟩ := h
    exact ⟨f e,by simpa only [fst,snd] using he⟩
  refine ⟨fun x => ?_,fun x y hy => mem_filter.mpr ⟨mem_univ _,linked' x y (mem_filter.mp hy).2⟩,linked'⟩
  have sub : (star H x).image f ⊆ star G x := by
    rintro _ h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [incident,fst,snd] using (mem_filter.mp he).2⟩
  simpa only [card_image_of_injective _ f.injective] using card_le_card sub

theorem delete_edges (G : Multi n m) (H : Multi n k) (f : Fin k ↪ Fin m)
    (fst : ∀ e, G.first.get (f e) = H.first.get e) (snd : ∀ e, G.second.get (f e) = H.second.get e)
    (side : Fin n → Bool) (bp : twoColor G univ side) (hs : fits G side (maxDegree G)) :
    BKWSectionSevenQuestions.mixedChoosable H (maxDegree G+2) (maxDegree H) := by
  obtain ⟨ds,ns,adj⟩ := restriction_bounds G H f fst snd
  have bp' : twoColor H univ side := fun x hx y hy h => bp x hx y hy (adj x y h)
  have hs' : fits H side (maxDegree G) := fun x hx =>
    (Nat.add_le_add (ds x) (card_le_card (ns x))).trans (hs x hx)
  have hd : maxDegree H ≤ maxDegree G :=
    Finset.sup_le fun x _ => (ds x).trans (BKWSectionSeven.degree_le_max G x)
  intro V E hv he
  obtain ⟨z,_,ok⟩ := solve_correct H side _ bp' hd hs' V E hv he
  exact ⟨z,ok⟩

def triple : Multi 3 3 := ⟨#v[0,0,0],#v[1,1,1],by decide⟩

def tripleSide (x : Fin 3) := decide (x ≠ 0)

example : twoColor triple univ tripleSide ∧ fits triple tripleSide 3 := by
  unfold twoColor fits
  decide

-- Multiplicity three, one distinct neighbour and one isolated vertex.
#guard (star triple 1).card == 3 && (nbr triple univ 1).card == 1 && (nbr triple univ 2).card == 0
#guard let V := Vector.replicate 3 [0,1,2,3,4,0]
       let E := Vector.replicate 3 [0,1,2]
       (solve triple tripleSide V E).isSome

-- Removing a disjoint 3-star from a square-plus-star lowers Δ. The square
-- still meets the old shore budget, while demanding the new Δ would fail.
example :
    let G : Multi 8 7 := ⟨#v[0,0,1,1,4,4,4],#v[2,3,2,3,5,6,7],by decide⟩
    let H : Multi 8 4 := ⟨#v[0,0,1,1],#v[2,3,2,3],by decide⟩
    let side := fun x : Fin 8 => decide (2 ≤ x.val ∧ x.val ≠ 4)
    maxDegree G = 3 ∧ maxDegree H = 2 ∧ fits G side 3 ∧ fits H side 3 ∧ ¬fits H side 2 := by
  dsimp only
  unfold fits
  decide

end MathPapers.Combinatorics.BKWLocalShore
