import MathPapers.Probability.BhatiaDavis

/-! Boundary and sharpness examples for the finite weighted interface. -/

namespace MathPapers.Examples

open MathPapers.Probability

/-- A singleton of mass one has zero variance, including a degenerate interval. -/
theorem singleton_variance (a : ℝ) :
    variance ({0} : Finset ℕ) (fun _ => 1) (fun _ => a) = 0 := by
  simp [variance, mean]

/-- An empty support cannot carry normalized weights. -/
theorem empty_not_normalized (w : ℕ → ℝ) :
    ¬ (∑ i ∈ (∅ : Finset ℕ), w i) = 1 := by
  simp

/-- Two equally weighted endpoints attain the range bound, for arbitrary real endpoints. -/
theorem endpoints_variance (m M : ℝ) :
    variance ({false, true} : Finset Bool) (fun _ => (1 : ℝ) / 2)
      (fun b => if b then M else m) = (M - m) ^ 2 / 4 := by
  simp [variance, mean]
  ring

/-- A zero-weight point does not change the distribution, even at an interior value. -/
theorem zero_weight_variance (a b : ℝ) :
    variance ({false, true} : Finset Bool) (fun b => if b then (0 : ℝ) else 1)
      (fun t => if t then b else a) = 0 := by
  simp [variance, mean]

end MathPapers.Examples
