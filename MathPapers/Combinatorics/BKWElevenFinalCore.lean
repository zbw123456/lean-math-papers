import MathPapers.Combinatorics.BKWElevenFinal
import MathPapers.Combinatorics.BKWWidthOrder

/-! Apply a separate order or width criterion to each component of the two-core. -/
namespace MathPapers.Combinatorics.BKWElevenFinalCore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreCircuits BKWCoreSets BKWCubicSmallOrder
variable {n m : ℕ}

def allowed (n w d : ℕ) := n≤11 ∨ w≤4 ∨ (w≤5 ∧ d≤3) ∨ 2*w≤d+3 ∨ BKWWidthOrder.enough w d

def width (s : Fin n → Bool) := min (shoreSet s false).card (shoreSet s true).card

theorem local_case (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (ok : allowed n (width s) (maxDegree G)) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  rcases ok with a|b|h|c|d
  · exact BKWElevenFinal.mixed G hs s bp a
  · exact BKWWidthFour.four G hs s bp b
  · exact BKWElevenCubicWidth.five G hs s bp h.2 h.1
  · exact BKWWidthFour.mixed G hs s bp (.inr c)
  · intro V E hv he
    exact BKWWidthOrder.either G hs s bp d V E hv (fun i => (Nat.le_succ _).trans (he i))

def partOK (G : Multi n m) (s : Fin n → Bool) (x : Fin (size (core G))) :=
  let K := BKWCoreTransfer.graph G
  let C := component K univ x
  allowed (size C) (width ((s ∘ embed (core G)) ∘ embed C)) (maxDegree (induced K C))

theorem core_components (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (each : ∀ x, partOK G s x) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  let S := core G
  let K := induced G S
  let q := s ∘ embed S
  have simpleK : simple K := induced_simple G S hs
  have biK : twoColor K univ q := induced_twoColor G S (fun x _ y _ => bp x (mem_univ _) y (mem_univ _))
  apply BKWCoreTransfer.lift_mixed G le_rfl
  apply BKWComponentAssembly.mixed
  intro x
  let C := component K univ x
  let H := induced K C
  let r := q ∘ embed C
  have simpleH : simple H := induced_simple K C simpleK
  have biH : twoColor H univ r := induced_twoColor K C (fun x _ y _ => biK x (mem_univ _) y (mem_univ _))
  have cap := (BKWSmallComponents.induced_cap K C).trans (BKWSmallComponents.induced_cap G S)
  intro V E hv he
  exact local_case H simpleH r biH (each x) V E
    (fun v => (Nat.add_le_add_right cap 2).trans (hv v)) (fun e => (Nat.add_le_add_right cap 1).trans (he e))

theorem small_components (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (each : ∀ x, size (component (BKWCoreTransfer.graph G) univ x)≤11) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  core_components G hs s bp (fun x => Or.inl (each x))

theorem necessary (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (bad : ¬mixedChoosable G (maxDegree G+2) (maxDegree G+1)) :
    ∃ x, let K := BKWCoreTransfer.graph G
         let C := component K univ x
         let w := width ((s ∘ embed (core G)) ∘ embed C)
         let d := maxDegree (induced K C)
         11<size C ∧ 4<w ∧ (w≤5 → 3<d) ∧ d+3<2*w ∧ 2^(2*d+4-3*w)<2*w := by
  have h : ¬∀ x, partOK G s x := fun yes => bad (core_components G hs s bp yes)
  obtain ⟨x,hx⟩ := Classical.not_forall.mp h
  exact ⟨x,by simpa only [partOK,allowed,BKWWidthOrder.enough,not_or,not_and,not_le] using hx⟩

end MathPapers.Combinatorics.BKWElevenFinalCore
