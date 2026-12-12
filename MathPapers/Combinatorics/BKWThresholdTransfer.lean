import MathPapers.Combinatorics.BKWThresholdRestore

/-! Exact mixed-list reduction, preserving a supplied kernel colouring. -/
namespace MathPapers.Combinatorics.BKWThresholdTransfer
open Finset BKWCut BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreInduced
  BKWVariableLists BKWTotalColoring BKWSectionSevenQuestions BKWNineRestriction
  BKWThresholdKernel BKWThresholdRestore
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def graph (G : Multi n m) (a b : ℕ) := induced G (kernel G a b)

def liftTable (G : Multi n m) (a b : ℕ) (V : Input n C) (E : Input m C) (v c) :=
  restoreOn G a b (lists V E) (seed G (kernel G a b) v c) n univ

def solve (G : Multi n m) (a b : ℕ) (V : Input n C) (E : Input m C)
    (v : Vector C (size (kernel G a b))) (c : Vector C (size (rows G (kernel G a b)))) :
    Option (Vector C n × Vector C m) := do
  let w := liftTable G a b V E v c
  let u ← decode w.1
  let f ← decode w.2
  pure (u,f)

theorem solve_correct (G : Multi n m) (V : Input n C) (E : Input m C) {r s : ℕ} (v : Vector C (size (kernel G r s))) (c : Vector C (size (rows G (kernel G r s))))
    (hv : ∀ x, r ≤ (V.get x).toFinset.card) (he : ∀ e, s ≤ (E.get e).toFinset.card)
    (ok : totalLegal (graph G r s) (takeInput (kernel G r s) V) (takeInput (rows G (kernel G r s)) E) (v,c)) :
    ∃ a b, solve G r s V E v c = some (a,b) ∧ totalLegal G V E (a,b) ∧
      (∀ i, a.get (embed (kernel G r s) i) = v.get i) ∧ (∀ i, b.get (embed (rows G (kernel G r s)) i) = c.get i) := by
  obtain ⟨good,old⟩ := BKWThresholdRestore.restoreOn_correct G (lists V E) _ (a := r) (b := s) ⟨hv,he⟩ n univ (seed_valid G (kernel G r s) V E v c ok)
  let w := liftTable G r s V E v c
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
    exact (va _).symm.trans ((old (.inl _) (by simp [kernel,member])).trans (seed_get G (kernel G r s) v c (.inl i)))
  · intro i
    apply Option.some.inj
    have hi := row_ends G (kernel G r s) i
    exact (vb _).symm.trans ((old (.inr _) ((edge_active ..).mpr hi)).trans (seed_get G (kernel G r s) v c (.inr i)))

theorem lift (G : Multi n m) (a b : ℕ) (ok : mixedChoosable (graph G a b) a b) :
    mixedChoosable G a b := by
  intro V E hv he
  let S := kernel G a b
  obtain ⟨⟨v,c⟩,good⟩ := ok (takeInput S V) (takeInput (rows G S) E)
    (fun x => by simpa using hv (embed S x)) (fun e => by simpa using he (embed (rows G S) e))
  obtain ⟨u,f,_,legal,_⟩ := solve_correct G V E v c hv he good
  exact ⟨(u,f),legal⟩

theorem iff_kernel (G : Multi n m) (a b : ℕ) :
    mixedChoosable G a b ↔ mixedChoosable (graph G a b) a b :=
  ⟨BKWCoreTransfer.induced_mixed G _,lift G a b⟩

end MathPapers.Combinatorics.BKWThresholdTransfer
