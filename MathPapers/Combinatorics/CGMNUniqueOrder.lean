import MathPapers.Combinatorics.CGMNRankProfile

/-! Forced clique ranks in Proposition 12 and the remaining rectangular board. -/
namespace MathPapers.Combinatorics.CGMNUniqueOrder

open Finset JanssenRectangle CGMNRankProfile
variable {r : ℕ}

theorem canonical_scores :
    (∀ i : Fin r, score (canonical r) (A i) = r+2) ∧
    (∀ i : Fin r, score (canonical r) (U i) = r+1) ∧
    (∀ j : Fin (r+1), score (canonical r) (B j) = r) ∧
    ∀ i j, score (canonical r) (E i j) = r + high i j := by
  refine ⟨fun i => ?_,fun i => ?_,fun j => ?_,fun i j => ?_⟩ <;>
    simp [score_a,score_u,score_b,score_e,localRank,canonical,rank,row,col,cross,edge_profile]

theorem forced (p : Order r) (eq : score p = score (canonical r)) :
    (∀ i, localRank p (row i) (.inr false) = r+2) ∧
    (∀ i, localRank p (row i) (.inr true) = r+1) ∧
    (∀ i j b, p (cross i j) b = b) ∧
    ∀ j, localRank p (col j) (.inr ()) = 0 := by
  obtain ⟨a,u,b,e⟩ := @canonical_scores r
  have aux (i) : localRank p (row i) (.inr true) = r+1 := by rw [← score_u,eq,u]
  have first (i) : localRank p (row i) (.inr false) = r+2 := by
    obtain ⟨s,hs⟩ := (p (row i)).surjective (.inr false)
    have top : localRank p (row i) s = r+2 := by simp only [localRank,hs]; rfl
    rcases s with j | bit
    · have h := e i j
      rw [← eq,score_e] at h
      have small : high i j ≤ 1 := by unfold high; split <;> decide
      omega
    · cases bit with
      | false => exact top
      | true => have := aux i; omega
  have pair (i j b) : p (cross i j) b = b := by
    have h := a i
    rw [← eq,score_a,first] at h
    have z : ∑ j, localRank p (cross i j) false = 0 := by omega
    have hz := (Finset.sum_eq_zero_iff.mp z) j (mem_univ _)
    have f : p (cross i j) false = false :=
      rank_injective (cross i j) (show localRank p (cross i j) false = rank (cross i j) false from hz)
    cases b with
    | false => exact f
    | true =>
      cases h : p (cross i j) true with
      | true => rfl
      | false => exact Bool.noConfusion ((p (cross i j)).injective (h.trans f.symm))
  refine ⟨first,aux,pair,fun j => ?_⟩
  have h := b j
  rw [← eq,score_b] at h
  have one (i) : localRank p (cross i j) true = 1 := by rw [localRank,pair]; rfl
  simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  omega

theorem row_moment (p : Order r) (i : Fin r) (f : ℕ → ℤ)
    (ha : localRank p (row i) (.inr false) = r+2)
    (hu : localRank p (row i) (.inr true) = r+1) :
    ∑ j, f (localRank p (row i) (.inl j)) = ∑ j, f (rowRank i j) := by
  have h := Equiv.sum_comp (p (row i)) (fun s => f (rank (row i) s))
  change (∑ s : Fin (r+1) ⊕ Bool, f (localRank p (row i) s)) = ∑ s : Fin (r+1) ⊕ Bool, _ at h
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,ha,hu] at h
  change _ + _ = (∑ j, f (rowRank i j)) + _ at h
  exact add_right_cancel h

theorem col_moment (p : Order r) (j : Fin (r+1)) (f : ℕ → ℤ)
    (hb : localRank p (col j) (.inr ()) = 0) :
    ∑ i, f (localRank p (col j) (.inl i)) = ∑ i, f (colRank i j) := by
  have h := Equiv.sum_comp (p (col j)) (fun s => f (rank (col j) s))
  change (∑ s : Fin r ⊕ Unit, f (localRank p (col j) s)) = ∑ s : Fin r ⊕ Unit, _ at h
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,hb] at h
  exact add_right_cancel h

theorem proposition_12 (p : Order r) (eq : score p = score (canonical r)) : p = canonical r := by
  obtain ⟨ha,hu,hq,hb⟩ := forced p eq
  have cell (i j) : localRank p (row i) (.inl j) + localRank p (col j) (.inl i) =
      rowRank i j + colRank i j := by
    rw [← score_e,eq,canonical_scores.2.2.2,edge_profile]
  have rr := rigidity (fun i j => (localRank p (row i) (.inl j) : ℤ))
    (fun i j => (localRank p (col j) (.inl i) : ℤ))
    (fun i => row_moment p i (fun x => x) (ha i) (hu i))
    (fun i => row_moment p i (fun x => (x : ℤ)^2) (ha i) (hu i))
    (fun j => col_moment p j (fun x => x) (hb j))
    (fun j => col_moment p j (fun x => (x : ℤ)^2) (hb j))
    (fun i j => by dsimp only; exact_mod_cast cell i j)
  have hr (i j) : localRank p (row i) (.inl j) = rowRank i j := by
    have h := rr i j
    dsimp only at h
    exact_mod_cast h
  funext c
  apply Equiv.ext
  intro s
  apply rank_injective
  rcases c with i | j | ⟨i,j⟩
  · rcases s with j | b
    · exact hr i j
    · cases b
      · exact ha i
      · exact hu i
  · rcases s with i | ⟨⟩
    · exact Nat.add_left_cancel ((hr i j) ▸ cell i j)
    · exact hb j
  · exact congrArg (rank (cross i j)) (hq i j s)

theorem coefficient_one (r : ℕ) :
    MvPolynomial.coeff (score (canonical r)) (CliqueRankPolynomial.polynomial (@node r) rank) = 1 := by
  rw [CliqueRankPolynomial.unique_coefficient node rank (canonical r) proposition_12]
  simp [CliqueRankPolynomial.signs,canonical]

end MathPapers.Combinatorics.CGMNUniqueOrder
