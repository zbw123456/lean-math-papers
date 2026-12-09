import MathPapers.Combinatorics.BKWSevenAlternator
import MathPapers.Combinatorics.BKWSevenBatch

/-! A constructive replacement for a minimal shore: repeatedly remove a vertex
failing (5). The surplus cannot go down, and the last high vertex cannot fail. -/
namespace MathPapers.Combinatorics.BKWSevenPrune
open Finset BKWCut BKWSevenState BKWSevenAlternator
variable {n m : ℕ}

def bad (G : Multi n m) (A : Finset (Fin m)) (N d) (W : Finset (Fin n)) (w : Fin n) :=
  w ∈ W ∧ degree G (rows G A (inside G A d W)) w ≤ excess G A N d w

instance (G : Multi n m) (A : Finset (Fin m)) (N d W w) : Decidable (bad G A N d W w) := by
  unfold bad; infer_instance

def prune (G : Multi n m) (A : Finset (Fin m)) (N d : ℕ) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0,W => W
  | j+1,W => match (List.finRange n).find? (fun w => decide (bad G A N d W w)) with
    | none => W
    | some w => prune G A N d j (W.erase w)

def demand (G : Multi n m) (A : Finset (Fin m)) (N d) (W : Finset (Fin n)) :=
  ∑ w ∈ W, excess G A N d w

theorem prune_correct (G : Multi n m) (A : Finset (Fin m)) {N d} (half : 2*d ≤ N)
    (minimum : ∀ x ∈ support G A, 2 ≤ degree G A x) (j : ℕ) (W : Finset (Fin n))
    (sub : W ⊆ high G A N d) (ne : W.Nonempty) (bal : demand G A N d W ≤ (inside G A d W).card)
    (fuel : W.card ≤ j) :
    let T := prune G A N d j W
    T ⊆ W ∧ T.Nonempty ∧ demand G A N d T ≤ (inside G A d T).card ∧
      ∀ w ∈ T, excess G A N d w < degree G (rows G A (inside G A d T)) w := by
  induction j generalizing W with
  | zero => have := card_pos.mpr ne; omega
  | succ j ih =>
    cases h : (List.finRange n).find? (fun w => decide (bad G A N d W w)) with
    | none =>
      simp only [prune,h]
      refine ⟨Subset.rfl,ne,bal,?_⟩
      intro w hw
      by_contra! hle
      exact List.find?_eq_none.mp h w (List.mem_finRange w) (decide_eq_true (show bad G A N d W w from ⟨hw,hle⟩))
    | some w =>
      obtain ⟨hw,fail⟩ := of_decide_eq_true (List.find?_some (p := fun v => decide (bad G A N d W v)) h)
      have sub' := (erase_subset w W).trans sub
      have drop := loss G A d W w
      have add : demand G A N d (W.erase w)+excess G A N d w = demand G A N d W :=
        sum_erase_add _ _ hw
      have bal' : demand G A N d (W.erase w) ≤ (inside G A d (W.erase w)).card := by omega
      have ne' : (W.erase w).Nonempty := by
        by_contra no
        have empty := not_nonempty_iff_eq_empty.mp no
        have same : W={w} := by rw [←insert_erase hw,empty]; rfl
        subst W
        have one := singleton_rows G A half w sub minimum
        have pos := (mem_filter.mp (sub (mem_singleton_self w))).2
        simp only [demand,sum_singleton] at bal
        omega
      obtain ⟨sm,rest⟩ := ih _ sub' ne' bal' (by have := card_erase_add_one hw; omega)
      simp only [prune,h]
      exact ⟨sm.trans (erase_subset ..),rest⟩

end MathPapers.Combinatorics.BKWSevenPrune
