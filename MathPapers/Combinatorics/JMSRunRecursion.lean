import MathPapers.Combinatorics.JMSRunChoose

/-! One recursive call per reduction, with fuel given by vertices plus row count. -/
namespace MathPapers.Combinatorics.JMSRunRecursion
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWVariableLists
  BKWCoreInduced BKWShannon JMSRunTable BKWCoreSets BKWCoreTransfer BKWCoreReduction
  BKWCrownCoreTransfer BKWCrownCoreLeaf BKWCrownSplitFirst BKWCrownEdgeRows BKWForestBundles
variable {n m : ℕ}

def empty (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (none : ¬ 0 < n) :
    Answer G V E :=
  let no : ∀ _ : Fin n, False := fun i => none (Fin.pos i)
  let bad : ∀ _ : Fin m, False := fun i => no (G.first.get i)
  ⟨(Vector.replicate n 0,Vector.replicate m 0),
    ⟨fun i => (no i).elim,fun i => (no i).elim⟩,
    ⟨fun i => (bad i).elim,fun i => (bad i).elim⟩,fun i => (bad i).elim⟩

theorem wide_take (V : Input n ℕ) (h : Wide V) (S : Nodes n) : Wide (takeInput S V) :=
  fun i => by simpa using h (embed S i)

def transfer (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (a : Answer (graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E)) :
    Answer G V E :=
  get _ (BKWCoreTransfer.solve G V E a.val.1 a.val.2) (by
    have room : Reserve G 4 := fun x y _ => Nat.lt_succ_of_le ((bundle_le G x y).trans cap)
    obtain ⟨v,c,eq,ok,_⟩ := solve_uniform G V E _ _ (D := 4) (by omega) room hv he a.property
    exact ⟨(v,c),eq,ok⟩)

local instance (G : Multi n m) : Decidable (minTwo G univ) := by unfold minTwo; infer_instance

def below : (b : ℕ) → ∀ {n m : ℕ}, n+m < b → (G : Multi n m) → (V : Input n ℕ) →
    (E : Input m ℕ) → Wide V → Wide E → maxDegree G ≤ 3 → Answer G V E
  | 0, _, _, h, _, _, _, _, _, _ => (Nat.not_lt_zero _ h).elim
  | b+1, n, m, size, G, V, E, hv, he, cap =>
    if non : 0 < n then
      if two : minTwo G univ then
        JMSRunChoose.step G V E hv he cap non two (fun A proper =>
          below b (by have := size_lt A proper; omega) (select G A) V (takeInput A E)
            hv (wide_take E he A) ((JMSBoundRows.select_bound G A).trans cap))
      else
        transfer G V E hv he cap
          (below b (by
             have := BKWCrownWitnessCore.smaller G two
             have := size_le (rows G (core G))
             omega) (graph G) (takeInput (core G) V) (takeInput (rows G (core G)) E)
             (wide_take V hv _) (wide_take E he _) ((max_induced G _).trans cap))
    else empty G V E non

def color (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) : Answer G V E :=
  below (n+m+1) (Nat.lt_succ_self _) G V E hv he cap

theorem correct (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) : BKWTotalColoring.totalLegal G V E (color G V E hv he cap).val :=
  (color G V E hv he cap).property

end MathPapers.Combinatorics.JMSRunRecursion
