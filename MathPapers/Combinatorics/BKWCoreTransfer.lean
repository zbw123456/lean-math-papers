import MathPapers.Combinatorics.BKWCoreFill
import MathPapers.Combinatorics.BKWCoreInduced
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! A common degree parameter gives an equivalence with the mixed list problem on the 2-core. -/
namespace MathPapers.Combinatorics.BKWCoreTransfer
open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreFill BKWCoreInduced
open BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWNineRestriction
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def graph (G : Multi n m) := induced G (core G)

def liftTable (G : Multi n m) (V : Input n C) (E : Input m C) (v c) :=
  restoreOn G (lists V E) (seed G (core G) v c) n univ

def solve (G : Multi n m) (V : Input n C) (E : Input m C)
    (v : Vector C (size (core G))) (c : Vector C (size (rows G (core G)))) : Option (Vector C n × Vector C m) := do
  let w := liftTable G V E v c
  let a ← decode w.1
  let b ← decode w.2
  pure (a,b)

theorem solve_correct (G : Multi n m) (V : Input n C) (E : Input m C) (v c) {D}
    (cap : maxDegree G ≤ D) (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, D+1 ≤ (E.get e).toFinset.card)
    (ok : totalLegal (graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E) (v,c)) :
    ∃ a b, solve G V E v c = some (a,b) ∧ totalLegal G V E (a,b) ∧
      (∀ i, a.get (embed (core G) i) = v.get i) ∧ (∀ i, b.get (embed (rows G (core G)) i) = c.get i) := by
  obtain ⟨good,old⟩ := restoreOn_correct G (lists V E) _ cap ⟨hv,he⟩ n univ (seed_valid G (core G) V E v c ok)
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

theorem lift_mixed (G : Multi n m) {D} (cap : maxDegree G ≤ D) (ok : mixedChoosable (graph G) (D+2) (D+1)) :
    mixedChoosable G (D+2) (D+1) := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,good⟩ := ok (takeInput (core G) V) (takeInput (rows G (core G)) E)
    (fun x => by simpa using hv (embed (core G) x)) (fun e => by simpa using he (embed (rows G (core G)) e))
  obtain ⟨a,b,_,legal,_⟩ := solve_correct G V E v c cap hv he good
  exact ⟨(a,b),legal⟩

def restrictValues {k} (S : Nodes k) (v : Vector C k) : Vector C (size S) := Vector.ofFn fun x => v.get (embed S x)

omit [DecidableEq C] in
@[simp]
theorem restrict_get {k} (S : Nodes k) (v : Vector C k) (x) : (restrictValues S v).get x = v.get (embed S x) := by
  simp [restrictValues,Vector.get]

omit [DecidableEq C] in
theorem legal_restrict (G : Multi n m) (S : Nodes n) (V : Input n C) (E : Input m C) (a b)
    (ok : totalLegal G V E (a,b)) : totalLegal (induced G S) (takeInput S V) (takeInput (rows G S) E)
      (restrictValues S a,restrictValues (rows G S) b) := by
  refine ⟨⟨fun x => ?_,fun x y h => ?_⟩,⟨fun e => ?_,fun e f h eq => ?_⟩,fun e => ?_⟩
  · simpa only [Prod.fst,Prod.snd,take_get,restrict_get] using ok.1.1 (embed S x)
  · simpa only [Prod.fst,restrict_get] using ok.1.2 _ _ ((link_iff ..).mp h)
  · simpa only [Prod.fst,Prod.snd,take_get,restrict_get] using ok.2.1.1 (embed (rows G S) e)
  · exact (embed (rows G S)).injective (ok.2.1.2 _ _ ((touch_equiv ..).mp h) (by simpa only [Prod.snd,restrict_get] using eq))
  · simpa only [Prod.fst,Prod.snd,restrict_get,first_end,second_end] using ok.2.2 (embed (rows G S) e)

def extendInput {k : ℕ} (S : Nodes k) (V : Input (size S) ℕ) (d : ℕ) : Input k ℕ :=
  Vector.ofFn fun x => if h : x ∈ S then V.get (index S x h) else List.range d

theorem extend_bound {k} (S : Nodes k) (V : Input (size S) ℕ) (d) (hV : ∀ x, d ≤ (V.get x).toFinset.card) (v) :
    d ≤ ((extendInput S V d).get v).toFinset.card := by
  by_cases h : v ∈ S
  · simpa [extendInput,Vector.get,h] using hV (index S v h)
  · simp [extendInput,Vector.get,h,List.toFinset_card_of_nodup List.nodup_range]

@[simp]
theorem take_extend {k} (S : Nodes k) (V : Input (size S) ℕ) (d) : takeInput S (extendInput S V d) = V := by
  apply Vector.ext
  intro i hi
  have h := take_get S (extendInput S V d) ⟨i,hi⟩
  change (takeInput S (extendInput S V d)).get ⟨i,hi⟩ = _
  rw [h]
  simp [extendInput,Vector.get,member]

theorem induced_mixed (G : Multi n m) (S : Nodes n) {a b} (ok : mixedChoosable G a b) : mixedChoosable (induced G S) a b := by
  intro V E hv he
  obtain ⟨⟨v,c⟩,legal⟩ := ok _ _ (extend_bound S V a hv) (extend_bound (rows G S) E b he)
  exact ⟨_,by simpa only [take_extend] using legal_restrict G S _ _ v c legal⟩

theorem mixed_iff_core (G : Multi n m) (D : ℕ) (cap : maxDegree G ≤ D) :
    mixedChoosable G (D+2) (D+1) ↔ mixedChoosable (graph G) (D+2) (D+1) :=
  ⟨induced_mixed G (core G),lift_mixed G cap⟩

end MathPapers.Combinatorics.BKWCoreTransfer
