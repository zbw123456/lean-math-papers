import MathPapers.Combinatorics.BKWPrimeLists
import MathPapers.Combinatorics.BKWPrimeFoldedValue
import MathPapers.Combinatorics.BKWSquareBadLists

/-! For every prime p, the balanced graph K_{p,p} satisfies the BKW mixed
list budget. On the smaller-budget shore p+1 vertex colours suffice; a
prescribed diagonal matching needs only p edge colours. -/
namespace MathPapers.Combinatorics.BKWPrimeSquare

open BKWPrimeNorm BKWPrimeCells BKWPrimeFoldedTerms CompleteTotalLists

variable {n : ℕ}

theorem coefficient_mod_prime [Fact (n+1).Prime] :
    (((polynomial n).coeff (lift (target n)) : ℤ) : ZMod (n+1)) = -1 :=
  reduce_mod_prime.trans (BKWPrimeFoldedValue.reversed_coefficient n)

theorem coefficient_nonzero [Fact (n+1).Prime] :
    (polynomial n).coeff (lift (target n)) ≠ 0 := by
  intro zero
  have eq := coefficient_mod_prime (n:=n)
  rw [zero,Int.cast_zero] at eq
  exact (neg_ne_zero.mpr one_ne_zero) eq.symm

theorem matching_lists {p : ℕ} (prime : Nat.Prime p) (L M : Fin p → Finset ℕ) (N : Fin p → Fin p → Finset ℕ)
    (hl : ∀ i, p+1 ≤ (L i).card) (hr : ∀ j, p+2 ≤ (M j).card)
    (he : ∀ i j, (if i=j then p else p+1) ≤ (N i j).card) : Nonempty (Coloring L M N) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
  letI : Fact (n+1).Prime := ⟨prime⟩
  exact BKWPrimeLists.local_lists coefficient_nonzero L M N hl hr he

theorem conjecture_C_prime_square {p : ℕ} (prime : Nat.Prime p) :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph p p) (p+2) (p+1) := by
  intro V E hv he
  obtain ⟨w⟩ := matching_lists prime _ _ _
    (fun i => (Nat.le_succ (p+1)).trans (hv (BKWCompleteBipartite.left p i)))
    (fun j => hv (BKWCompleteBipartite.right p j))
    (fun i j => (show (if i=j then p else p+1) ≤ p+1 by split <;> omega).trans (he (BKWCompleteBipartite.edge i j)))
  exact to_totalLegal V E w

theorem sharp_budgets {p : ℕ} (prime : Nat.Prime p) (three : 3 ≤ p) :
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph p p) (p+1) (p+1) ∧
    ¬BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph p p) (p+2) p := by
  constructor
  · have h := BKWTheoremCCounterexamples.uniform_failure p prime.pos
    rwa [BKWCompleteBipartite.maximum] at h
  · exact BKWSquareBadLists.padded_failure (c:=2) three

example : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 2 2) 4 3 :=
  conjecture_C_prime_square (by decide : Nat.Prime 2)

example : BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 7 7) 9 8 :=
  conjecture_C_prime_square (by decide : Nat.Prime 7)

end MathPapers.Combinatorics.BKWPrimeSquare
