import MathPapers.Combinatorics.BKWSixSix
import MathPapers.Combinatorics.BKWBalancedSubgraphs

/-! Any collection of simple rectangular subgraphs with both shore sizes at
most six admits six colours on one shore, eight on the other and seven per edge. -/
namespace MathPapers.Combinatorics.BKWSixSubgraphs

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWRectangleRestriction BKWRectangleSubgraphs BKWRectangleComponents BKWSectionSevenQuestions

variable {n m a b : ℕ} {I : Type*}

def shoreBudget (right : Bool) : ℕ := if right then 8 else 6

def widen (G : Multi n m) (P : Layout G I a b) (ha : a ≤ 6) (hb : b ≤ 6) : Layout G I 6 6 := by
  let l := Fin.castLEEmb ha
  let r := Fin.castLEEmb hb
  let v := (Function.Embedding.refl I).prodMap (l.sumMap r)
  let c := (Function.Embedding.refl I).prodMap (l.prodMap r)
  refine ⟨P.vertex.trans v,P.edge.trans c,?_⟩
  intro e
  have left (p : Cell I a b) : v (leftPos p) = leftPos (c p) := rfl
  have right (p : Cell I a b) : v (rightPos p) = rightPos (c p) := rfl
  rcases P.ends e with ⟨f,s⟩ | ⟨f,s⟩
  · exact Or.inl ⟨(congrArg v f).trans (left _),(congrArg v s).trans (right _)⟩
  · exact Or.inr ⟨(congrArg v f).trans (right _),(congrArg v s).trans (left _)⟩

theorem layout_profile (G : Multi n m) (P : Layout G I a b) (ha : a≤6) (hb : b≤6)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, (P.vertex x).2.elim (fun _ => 6) (fun _ => 8) ≤ (V.get x).toFinset.card)
    (he : ∀ e, 7 ≤ (E.get e).toFinset.card) : ∃ w, totalLegal G V E w := by
  apply pullback_profile G (widen G P ha hb) (fun _ => 6) (fun _ => 8) (fun _ _ => 7)
    BKWSixSix.side_lists V E _ he
  intro x
  have same (p : Fin a ⊕ Fin b) :
      ((Sum.map (Fin.castLE ha) (Fin.castLE hb) p).elim (fun _ => 6) (fun _ => 8)) =
      (p.elim (fun _ => 6) (fun _ => 8) : ℕ) := by cases p <;> rfl
  exact le_of_eq_of_le (same (P.vertex x).2) (hv x)

theorem layout_uniform (G : Multi n m) (P : Layout G I a b) (ha : a ≤ 6) (hb : b ≤ 6) :
    mixedChoosable G 8 7 := by
  intro V E hv he
  apply layout_profile G P ha hb V E _ he
  intro x
  cases h : (P.vertex x).2 <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> have := hv x <;> omega

theorem components_profile (G : Multi n m) (side : Fin n → Bool) (hs : simple G) (bp : twoColor G univ side)
    (size : ∀ x, (star G x).Nonempty → (part G side x false).card ≤ 6 ∧ (part G side x true).card ≤ 6)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, shoreBudget (side x) ≤ (V.get x).toFinset.card) (he : ∀ e, 7 ≤ (E.get e).toFinset.card) :
    ∃ w, totalLegal G V E w := by
  let hl := shore_bound G side false 6 (by decide) (fun x hx => (size x hx).1)
  let hr := shore_bound G side true 6 (by decide) (fun x hx => (size x hx).2)
  let P := shoreLayout (component G univ) side G hs bp (component_edges G) hl hr
  apply layout_profile G P le_rfl le_rfl V E _ he
  intro x
  change (slot (component G univ) side hl hr x).2.elim (fun _ => 6) (fun _ => 8) ≤ _
  cases h : side x <;> simpa [slot,shoreBudget,h] using hv x

theorem components_uniform (G : Multi n m) (side : Fin n → Bool) (hs : simple G) (bp : twoColor G univ side)
    (size : ∀ x, (star G x).Nonempty → (part G side x false).card ≤ 6 ∧ (part G side x true).card ≤ 6) :
    mixedChoosable G 8 7 := by
  intro V E hv he
  apply components_profile G side hs bp size V E _ he
  intro x
  cases h : side x <;> simp [shoreBudget] <;> have := hv x <;> omega

end MathPapers.Combinatorics.BKWSixSubgraphs
