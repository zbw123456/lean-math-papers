import MathPapers.Combinatorics.BKWThresholdTime
import MathPapers.Combinatorics.JMSRunAPI

/-! Run the subcubic algorithm on the residual graph and retain every returned colour. -/
namespace MathPapers.Combinatorics.BKWThresholdAPI
open BKWCut BKWVariableLists BKWTotalColoring BKWShannon BKWCoreInduced BKWCoreSets
  BKWThresholdKernel BKWThresholdTransfer BKWThresholdRestore BKWVertexGraph
  BKWSevenPaint BKWNineRestriction
variable {n m a b : ℕ}

def Allowed (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ) :=
  5 ≤ a ∧ 5 ≤ b ∧ (∀ x, a ≤ (V.get x).toFinset.card) ∧ (∀ e, b ≤ (E.get e).toFinset.card) ∧
  maxDegree (graph G a b) ≤ 3

def finish (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ) (S : Nodes n) :
    Option (Vector ℕ n × Vector ℕ m) := do
  let t ← JMSRunAPI.run (induced G S) (takeInput S V) (takeInput (rows G S) E)
  BKWCoreTime.result (restoreOn G a b (lists V E) (seed G S t.1 t.2) n Finset.univ)

def run (G : Multi n m) (a b : ℕ) (V : Input n ℕ) (E : Input m ℕ) :
    Option (Vector ℕ n × Vector ℕ m) :=
  if 5 ≤ a ∧ 5 ≤ b ∧ (∀ x, a ≤ (V.get x).toFinset.card) ∧ (∀ e, b ≤ (E.get e).toFinset.card)
  then finish G a b V E (kernel G a b)
  else none

theorem success (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (ok : Allowed G a b V E) :
    ∃ w, run G a b V E = some w ∧ totalLegal G V E w := by
  obtain ⟨av,be,hv,he,cap⟩ := ok
  let S := kernel G a b
  obtain ⟨⟨v,c⟩,found,legal⟩ := JMSRunAPI.success (induced G S) (takeInput S V) (takeInput (rows G S) E)
    (fun x => by simpa using av.trans (hv (embed S x)))
    (fun e => by simpa using be.trans (he (embed (rows G S) e))) cap
  obtain ⟨u,f,h,good,_⟩ := solve_correct G V E v c hv he legal
  refine ⟨(u,f),?_,good⟩
  rw [run,if_pos ⟨av,be,hv,he⟩,finish,found]
  exact h

theorem failure (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) :
    run G a b V E = none ↔ ¬ Allowed G a b V E := by
  constructor
  · intro bad ok
    obtain ⟨_,h,_⟩ := success G V E ok
    rw [h] at bad
    contradiction
  · intro bad
    unfold run
    split
    next h =>
      have cap : ¬ maxDegree (graph G a b) ≤ 3 := fun c => bad ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,c⟩
      unfold finish; unfold graph at cap
      rw [(JMSRunAPI.failure ..).mpr (fun ok => cap ok.2.2)]
      rfl
    next => rfl

theorem correct (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) {w}
    (found : run G a b V E = some w) : totalLegal G V E w := by
  have ok : Allowed G a b V E := by
    by_contra h
    rw [(failure G V E).mpr h] at found
    contradiction
  obtain ⟨_,h,good⟩ := success G V E ok
  exact Option.some.inj (h.symm.trans found) ▸ good

end MathPapers.Combinatorics.BKWThresholdAPI
