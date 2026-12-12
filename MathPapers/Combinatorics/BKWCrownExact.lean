import MathPapers.Combinatorics.BKWCrownGeneralCoefficient

/-! Exact signed coefficient of the crown for every positive order. -/
namespace MathPapers.Combinatorics.BKWCrownExact

open Finset BKWCrownGeneralMoment BKWCrownGeneralGrid BKWCrownGeneralPolynomial
  BKWCrownGeneralWeights BKWCrownGeneralCoefficient

variable {n : ℕ}

theorem moment_prod (s : Finset (Fin (n+1))) (k : ℕ) (bound : k + s.card ≤ n) :
    (∑ i : Fin (n+1), weight i * natural i ^ k * ∏ j ∈ s, (natural i - natural j)) =
      if k + s.card = n then lead n else 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using moment k (n := n) (by simpa using bound)
  | @insert a s ha ih =>
    rw [card_insert_of_not_mem ha] at bound ⊢
    have split (i : Fin (n+1)) :
        weight i * natural i ^ k * (∏ j ∈ insert a s, (natural i - natural j)) =
          weight i * natural i ^ (k+1) * (∏ j ∈ s, (natural i - natural j)) -
            weight i * natural i ^ k * (∏ j ∈ s, (natural i - natural j)) * natural a := by
      rw [prod_insert ha,pow_succ]
      ring
    simp only [split,sum_sub_distrib,←sum_mul]
    rw [ih (k+1) (by omega),ih k (by omega),if_neg (by omega : k + s.card ≠ n),
      zero_mul,sub_zero,show k + 1 + s.card = k + (s.card+1) by omega]

theorem weight_row (a : Fin (n+1)) :
    weight a * (∏ j : Fin (n+1), BKWCrownGeneralWeights.guard j a) = lead n := by
  have h := moment_prod (univ.erase a) 0 (by simp)
  rw [sum_eq_single_of_mem a (mem_univ _)] at h
  · have eq : (∏ j : Fin (n+1), BKWCrownGeneralWeights.guard j a) =
        ∏ j ∈ univ.erase a, (natural a - natural j) := by
      rw [←mul_prod_erase univ (fun j => BKWCrownGeneralWeights.guard j a) (mem_univ a)]
      rw [show BKWCrownGeneralWeights.guard a a = 1 by simp [BKWCrownGeneralWeights.guard], one_mul]
      exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [eq]
    simpa using h
  · intro i _ ne
    rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ i⟩) (by simp),mul_zero]

theorem mass_links (n : ℕ) : mass n * links n = lead n ^ (n+1) := by
  unfold mass links
  rw [prod_comm,←prod_mul_distrib]
  simp [weight_row]

theorem triangular (f : Fin (n+1) → Fin (n+1) → ℤ) :
    (∏ i, ∏ j, if i < j then f i j else 1) = ∏ i, ∏ j ∈ Ioi i, f i j := by
  apply prod_congr rfl
  intro i _
  rw [←prod_filter]
  congr 1
  ext j
  simp

theorem links_sign (n : ℕ) : links n = (-1)^pairs n * (lead n * lead n) := by
  have eq (i j : Fin (n+1)) :
      BKWCrownGeneralWeights.guard i j = (if i < j then natural j - natural i else 1) *
        (if j < i then (-1) * (natural i - natural j) else 1) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [BKWCrownGeneralWeights.guard,h,h.ne,not_lt_of_ge h.le]
    · simp [BKWCrownGeneralWeights.guard,h]
    · simp [BKWCrownGeneralWeights.guard,h,h.ne',not_lt_of_ge h.le]
  unfold links
  simp only [eq,prod_mul_distrib]
  conv_lhs => rhs; rw [prod_comm]
  rw [triangular,triangular]
  unfold lead pairs
  simp only [Matrix.det_vandermonde,prod_mul_distrib,prod_const,sum_const,smul_eq_mul,
    mul_one,prod_pow_eq_pow_sum]
  ring

theorem signed_mass (n : ℕ) :
    mass n * (lead n * lead n) = (-1)^pairs n * lead n ^ (n+1) := by
  rw [←mass_links,links_sign]
  have h : (-1 : ℤ)^pairs n * (-1)^pairs n = 1 := by rw [←mul_pow]; simp
  conv_lhs => rw [←one_mul (mass n),←h]
  ring

theorem scale_value (n : ℕ) :
    scale n = (-1)^(pairs n * (n+1)) * ∏ _v : Cell n, lead n := by
  have eq : scale n = (mass n * links n) * (mass n * (lead n * lead n))^(n+1) := by
    simp only [scale,mul_pow]
    ring
  rw [eq,mass_links,signed_mass,mul_pow,←pow_mul,←pow_mul]
  simp only [prod_const,card_univ,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [pow_add]
  ring

theorem exact_coefficient (n : ℕ) :
    (poly n).coeff (target n) = (-1)^(pairs n * (n+1)) * (n+1).factorial * excess n := by
  have nz : (∏ _v : Cell n, lead n) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => lead_ne_zero n
  apply mul_right_cancel₀ nz
  rw [weighted_identity,scale_value]
  ring

end MathPapers.Combinatorics.BKWCrownExact
