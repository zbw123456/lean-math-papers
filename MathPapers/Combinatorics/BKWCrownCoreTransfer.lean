import MathPapers.Combinatorics.BKWCrownCoreLeaf
import MathPapers.Combinatorics.BKWCoreTransfer

/-! Strengthen the existing BKWCoreTransfer.solve contract to uniform lists. -/
namespace MathPapers.Combinatorics.BKWCrownCoreTransfer
open BKWCoreTransfer BKWCrownCoreLeaf BKWForestBundles BKWSevenChoice
open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreFill BKWCoreInduced
open BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWNineRestriction
variable {n m : ℕ} {C : Type*} [DecidableEq C]

theorem solve_uniform (G : Multi n m) (V : Input n C) (E : Input m C) (v c) {D}
    (cap : maxDegree G ≤ D) (room : Reserve G D) (hv : ∀ x, D+1 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card)
    (ok : totalLegal (graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E) (v,c)) :
    ∃ a b, solve G V E v c = some (a,b) ∧ totalLegal G V E (a,b) ∧
      (∀ i, a.get (embed (core G) i) = v.get i) ∧ (∀ i, b.get (embed (rows G (core G)) i) = c.get i) := by
  obtain ⟨good,old⟩ := restore_uniform G (lists V E) _ cap room (fun j => by cases j with | inl x => exact hv x | inr e => exact he e) n univ (seed_valid G (core G) V E v c ok)
  let w := liftTable G V E v c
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
  · change (do let s ← decode w.1; let t ← decode w.2; pure (s,t)) = _
    simp [da,db]
  · intro i
    apply Option.some.inj
    exact (va _).symm.trans ((old (.inl _) (by simp [core,member])).trans (seed_get G (core G) v c (.inl i)))
  · intro i
    apply Option.some.inj
    have hi := row_ends G (core G) i
    exact (vb _).symm.trans ((old (.inr _) ((edge_active ..).mpr hi)).trans (seed_get G (core G) v c (.inr i)))

theorem lift_uniform (G : Multi n m) {D} (cap : maxDegree G ≤ D) (room : Reserve G D) (ok : totalChoosable (graph G) (D+1)) :
    totalChoosable G (D+1) := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,good⟩ := ok (takeInput (core G) V) (takeInput (rows G (core G)) E)
    (fun x => by simpa using hv (embed (core G) x)) (fun e => by simpa using he (embed (rows G (core G)) e))
  obtain ⟨a,b,_,legal,_⟩ := solve_uniform G V E v c cap room hv he good
  exact ⟨(a,b),legal⟩

theorem reserve_of_lists (G : Multi n m) {D} (ok : totalChoosable G (D+1)) :
    Reserve G D := by
  intro x y h
  have := bundle_lower G (ordinary_of_lists G ok) h
  omega

theorem uniform_iff (G : Multi n m) {D} (cap : maxDegree G ≤ D) :
    totalChoosable G (D+1) ↔ totalChoosable (graph G) (D+1) ∧ Reserve G D :=
  ⟨fun h => ⟨induced_mixed G (core G) (a := D+1) (b := D+1) h,reserve_of_lists G h⟩,
   fun h => lift_uniform G cap h.2 h.1⟩

theorem saturation (G : Multi n m) {D} (cap : maxDegree G ≤ D) :
    ¬ Reserve G D ↔ ∃ x y, linked G x y ∧ (bundle G x y).card = D ∧
      bundle G x y = star G x ∧ bundle G x y = star G y ∧
      (∀ z, linked G x z → z = y) ∧ (∀ z, linked G y z → z = x) := by
  constructor
  · intro bad
    unfold Reserve at bad
    push_neg at bad
    obtain ⟨x,y,h,ge⟩ := bad
    have ne : x ≠ y := by rintro rfl; exact no_self G x h
    have le := bundle_le G x y
    have eq : (bundle G x y).card = maxDegree G := by omega
    obtain ⟨a,b⟩ := full_stars G eq
    have pos : 0 < m := by obtain ⟨e,_⟩ := h; exact Fin.pos e
    exact ⟨x,y,h,by omega,a,b,(isolated_pair G ne eq pos).2⟩
  · rintro ⟨x,y,h,eq,_⟩ room
    exact (room x y h).ne eq

theorem max_iff (G : Multi n m) (edges : 0 < m) :
    totalChoosable G (maxDegree G+1) ↔ totalChoosable (graph G) (maxDegree G+1) ∧ ¬ MaxBundle G := by
  rw [uniform_iff G le_rfl]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro room ⟨x,y,ne,eq⟩
    exact (room x y (isolated_pair G ne eq edges).1).ne eq
  · intro no x y h
    exact lt_of_le_of_ne (bundle_le G x y) fun eq =>
      no ⟨x,y,by rintro rfl; exact no_self G x h,eq⟩

end MathPapers.Combinatorics.BKWCrownCoreTransfer
