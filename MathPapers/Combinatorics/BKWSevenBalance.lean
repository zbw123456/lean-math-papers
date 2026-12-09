import MathPapers.Combinatorics.BKWSevenPrune
import MathPapers.Combinatorics.BKWSevenWeights

/-! The discharging contradiction, summed over the support of the current
edge mask. Equality in the density estimate leaves a regular fallback. -/
namespace MathPapers.Combinatorics.BKWSevenBalance
open Finset BKWCut BKWSevenState BKWSevenDensity BKWSevenThreshold BKWSevenWeights BKWSevenAlternator BKWSevenPrune
variable {n m : ℕ}

theorem weighted_sum {ι : Type*} (T : Finset ι) (q r : ℕ) (f : ι → ℕ → ℕ) :
    ∑ v ∈ T, weighted q r (f v) = weighted q r (fun j => ∑ v ∈ T, f v j) := by
  simp only [weighted,sum_add_distrib,←mul_sum]
  rw [sum_comm]

theorem low_count (G : Multi n m) (A : Finset (Fin m)) (k j : ℕ) :
    (low G A (k+j)).card = ∑ x ∈ support G A, (if degree G A x ≤ k+j then 1 else 0) := card_filter ..

theorem high_count (G : Multi n m) (A : Finset (Fin m)) {D k j : ℕ} (hj : j ≤ D) :
    demand G A (D+k) (k+j) (high G A (D+k) (k+j)) = ∑ x ∈ support G A, (degree G A x+j-D) := by
  have eq (x) : excess G A (D+k) (k+j) x = degree G A x+j-D := by unfold excess; omega
  have sub : high G A (D+k) (k+j) ⊆ support G A := by
    intro x hx
    have := (mem_filter.mp hx).2
    rw [eq] at this
    apply mem_filter.mpr; exact ⟨mem_univ _,by omega⟩
  unfold demand
  simp only [eq]
  apply sum_subset sub
  intro x _ no
  simp [high,eq] at no; omega

theorem measure (G : Multi n m) (A : Finset (Fin m)) {D k p : ℕ} (hp : 2 ≤ p) (big : k+p ≤ D)
    (cap : ∀ x, degree G A x ≤ D) (minimum : ∀ x ∈ support G A, k+1 ≤ degree G A x)
    (mad : madLE G (numerator k p) (q p)) (nonempty : (support G A).Nonempty) :
    (∀ x, degree G A x ≤ k+q p) ∧ r p=q p ∨
    ∃ j ≤ q p-1, (low G A (k+j)).Nonempty ∧
      demand G A (D+k) (k+j) (high G A (D+k) (k+j)) ≤ (low G A (k+j)).card := by
  let T := support G A
  let Q := q p
  let R := r p
  have qpos : 1 ≤ Q := (row_spec p).1
  have rpos : 0 < R := (row_spec p).2.2.2 (by omega)
  have rle : R ≤ Q := (row_spec p).2.1
  have half := (half_bound hp).1
  change 2*(Q-1) ≤ p at half
  let lo := fun j => (low G A (k+j)).card
  let hi := fun j => demand G A (D+k) (k+j) (high G A (D+k) (k+j))
  by_cases noLow : lo (Q-1)=0
  · have lower (x) (hx : x ∈ T) : k+Q ≤ degree G A x := by
      by_contra! h
      have inc : x ∈ low G A (k+(Q-1)) := mem_filter.mpr ⟨hx,by omega⟩
      exact (by have := card_pos.mpr ⟨x,inc⟩; change 0<lo (Q-1) at this; omega : False)
    have sum := handshake G A
    have budget := mad A
    have shape : numerator k p = Q*(k+Q-1)+R := by simp [numerator,Q,R,Nat.add_comm]
    rw [shape] at budget
    change 2*A.card*Q ≤ _*T.card at budget
    have tn := card_pos.mpr nonempty
    have base := sum_le_sum (s := T) (f := fun _ => k+Q) lower
    simp only [sum_const,nsmul_eq_mul] at base
    change ∑ x ∈ T, degree G A x = _ at sum
    rw [sum] at base
    have plus : Q*(k+Q) = Q*(k+Q-1)+Q := by
      rw [←Nat.mul_succ]; congr 1; omega
    have le : Q*(k+Q) ≤ Q*(k+Q-1)+R := by
      apply Nat.le_of_mul_le_mul_right (c := T.card) _ tn
      exact (by nlinarith only [Nat.mul_le_mul_right Q base,budget])
    have rr : R=Q := by omega
    refine Or.inl ⟨fun x => ?_,rr⟩
    by_cases hx : x ∈ T
    · by_contra! high
      have strict := sum_lt_sum (s := T) lower ⟨x,hx,high⟩
      simp only [sum_const,nsmul_eq_mul,sum] at strict
      have eq : Q*(k+Q-1)+R=Q*(k+Q) := by omega
      rw [eq] at budget
      nlinarith only [Nat.mul_lt_mul_of_pos_right strict qpos,budget]
    · have h : degree G A x = 0 := by simpa [T,support] using hx
      omega
  · apply Or.inr
    by_contra! no
    have weak (j) (hj : j ≤ Q-1) : lo j ≤ hi j := by
      by_cases ne : (low G A (k+j)).Nonempty
      · exact (no j hj ne).le
      · change (low G A (k+j)).card ≤ _
        simp [not_nonempty_iff_eq_empty.mp ne]
    have strong : lo (Q-1)<hi (Q-1) := no _ (le_refl _) (card_pos.mp (Nat.pos_of_ne_zero noLow))
    have comparison : weighted Q R lo < weighted Q R hi := by
      apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum (fun j hj => weak j (by have := mem_range.mp hj; omega))))
        (Nat.mul_lt_mul_of_pos_left strong rpos)
    have forAll := sum_le_sum (s := T) (fun z hz => pointwise hp big ((Nat.le_succ k).trans (minimum z hz)) (cap z))
    unfold Q R at comparison
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,handshake,T] at forAll
    rw [weighted_sum,weighted_sum] at forAll
    have eqH : weighted (q p) (r p) hi = weighted (q p) (r p) (fun j => ∑ x ∈ T, (degree G A x+j-D)) := by
      unfold weighted; congr 1
      · congr 1; apply sum_congr rfl; intro j hj; apply high_count; have := mem_range.mp hj; change j< Q-1 at this; omega
      · congr 1; apply high_count; change Q-1 ≤ D; omega
    have eqL : lo = fun j => ∑ x ∈ T, (if degree G A x ≤ k+j then 1 else 0) := funext (fun j => low_count ..)
    rw [eqL,eqH] at comparison
    have budget := mad A
    rw [Nat.mul_comm] at budget
    change _ < _ at comparison
    dsimp only [T] at comparison
    nlinarith only [budget,comparison,forAll]

end MathPapers.Combinatorics.BKWSevenBalance
