import MathPapers.Combinatorics.BKWLocalShore
import MathPapers.Combinatorics.BKWShorePrecolor

/-! Colour the edges at their endpoint degree budget, then choose freely on
one shore. The other shore counts exactly its distinct neighbours. -/
namespace MathPapers.Combinatorics.BKWThinRectangles

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWCompleteBipartite
open BKWLocalShore MZNCompleteBipartite
variable {n m a t : ℕ} {C : Type*} [DecidableEq C]

def demand (G : Multi n m) (b : Fin n → Bool) (x : Fin n) :=
  (star G x).card + 1 + if b x then (nbr G univ x).card else 0

theorem solve_local (G : Multi n m) (b : Fin n → Bool) (bp : twoColor G univ b)
    (V : Input n C) (E : Input m C) (hV : ∀ x, demand G b x ≤ (V.get x).toFinset.card)
    (hE : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) :
    ∃ z, BKWLocalShore.solve G b V E = some z ∧ totalLegal G V E z := by
  obtain ⟨w,ew,hw⟩ := BKWShorePrecolor.local_edges G E ⟨b,bp⟩ hE
  let R := residual G V w
  have room (x) : 1 + (if b x then (nbr G univ x).card else 0) ≤ (R.get x).toFinset.card := by
    have counted := (hV x).trans (residual_count G V w x)
    unfold demand at counted
    change 1 + _ ≤ ((residual G V w).get x).toFinset.card
    omega
  obtain ⟨v,ev,hv⟩ := paint_correct G b R bp (fun x => by have := room x; omega)
    (fun x hx => by have := room x; simp [hx] at this; omega)
  dsimp only [R] at ev
  exact ⟨(v,w),by simp [BKWLocalShore.solve,ew,ev],
    extend_edges G V E v w hw hv⟩

def side (a t : ℕ) (x : Fin (a+t)) := decide (a ≤ x.val)

theorem side_left (i : Fin a) : side a t (left t i) = false := by simp [side,left,i.isLt]

theorem side_right (j : Fin t) : side a t (right a j) = true := by simp [side,right]

theorem complete_partition : twoColor (graph a t) univ (side a t) := by
  intro x _ y _ adj
  obtain ⟨e,h⟩ := adj
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  change ((graph a t).first.get (edge i j) = x ∧ (graph a t).second.get (edge i j) = y) ∨
    ((graph a t).first.get (edge i j) = y ∧ (graph a t).second.get (edge i j) = x) at h
  simp only [first_edge,second_edge] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [side_left,side_right]

theorem rectangle (V : Input (a+t) C) (E : Input (a*t) C)
    (hl : ∀ i, t+1 ≤ (V.get (left t i)).toFinset.card)
    (hr : ∀ j, 2*a+1 ≤ (V.get (right a j)).toFinset.card)
    (he : ∀ e, max t a ≤ (E.get e).toFinset.card) :
    ∃ z, BKWLocalShore.solve (graph a t) (side a t) V E = some z ∧ totalLegal (graph a t) V E z := by
  apply solve_local _ _ complete_partition
  · intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · change demand _ _ (left t i) ≤ _
      simpa only [demand,side_left,Bool.false_eq_true,if_false,Nat.add_zero,left_degree] using hl i
    · change demand _ _ (right a j) ≤ (V.get (right a j)).toFinset.card
      simp only [demand,side_right,if_true,right_degree]
      have h := neighbor_degree (graph a t) univ (right a j)
      rw [right_degree] at h
      have := hr j
      omega
  · intro e
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
    change endpointMax _ (edge i j) ≤ _
    simpa only [endpointMax,first_edge,second_edge,left_degree,right_degree] using he (edge i j)

theorem mixed (hat : a ≤ t) (slack : 2*a ≤ t+1) :
    BKWSectionSevenQuestions.mixedChoosable (graph a t) (t+2) t := by
  intro V E hv he
  obtain ⟨z,_,hz⟩ := rectangle V E (fun i => (Nat.le_succ _).trans (hv (left t i)))
    (fun j => (by omega : 2*a+1 ≤ t+2).trans (hv (right a j))) (by simpa only [max_eq_left hat] using he)
  exact ⟨z,hz⟩

end MathPapers.Combinatorics.BKWThinRectangles
