import MathPapers.Combinatorics.HMTMinimalPalette

/-! The numerical reduction for Theorem 2 before the nine-colour overlap
argument. For at most thirteen vertices only K₆,₆ and K₆,₇ can remain. -/
namespace MathPapers.Combinatorics.HMTSmallOrders

open Finset HMTPartitionLayers HMTMinimalPalette
variable {a b k : ℕ}

theorem lemma_2 (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (sizes : listsOfSize L R k) (bad : ¬hits L R) : 2*k-1 ≤ (pool L R).card := by
  by_contra! less
  let U := pool L R
  obtain ⟨A,sub,count⟩ := exists_subset_card_eq (s := U) (min_le_left U.card (k-1))
  have dif := card_sdiff_add_card_eq_card sub
  change U.card < 2*k-1 at less
  have sm : A.card < k := by omega
  have sd : (U\A).card < k := by omega
  apply bad
  refine ⟨A,fun i => ?_,fun j => ?_⟩
  · by_contra! miss
    have le : L i ⊆ U\A := fun z hz => mem_sdiff.mpr ⟨left_sub _ _ _ hz,miss _ hz⟩
    exact (Nat.not_le_of_lt sd) ((sizes.1 i) ▸ card_le_card le)
  · by_contra! inside
    exact (Nat.not_le_of_lt sm) ((sizes.2 j) ▸ card_le_card inside)

theorem nine_only (L : Fin a → Finset ℕ) (R : Fin b → Finset ℕ)
    (sizes : listsOfSize L R 3) (bad : ¬hits L R) (pairs : pairsCovered L R) (order : a+b ≤ 13) :
    (pool L R).card = 9 ∧ ((a=6 ∧ (b=6 ∨ b=7)) ∨ (a=7 ∧ b=6)) := by
  let U := pool L R
  let N := U.card
  have ls := fun i => And.intro (left_sub L R i) (sizes.1 i)
  have rs := fun j => And.intro (right_sub L R j) (sizes.2 j)
  have low : 5 ≤ N := lemma_2 L R sizes bad
  have cap := pair_count L R sizes pairs
  change N.choose 2 ≤ (a+b)*3 at cap
  have high : N < 10 := by
    by_contra! ge
    have bot := Nat.choose_le_choose 2 ge
    change 45 ≤ N.choose 2 at bot
    omega
  have exactNine : N=9 := by
    by_contra ne
    have bound := theorem_1 U L R ls rs bad (N/2)
    change 2*N.choose (N/2) ≤ (a+b)*((N-3).choose (N/2)+containCount N 3 (N/2)) at bound
    have table : ∀ i : Fin 10, 5 ≤ i.val → i.val ≤ 8 →
      13*((i.val-3).choose (i.val/2) + containCount i.val 3 (i.val/2)) < 2*i.val.choose (i.val/2) := by decide
    have eight : N ≤ 8 := by omega
    have fail := table ⟨N,high⟩ low eight
    exact (Nat.not_le_of_lt fail) (bound.trans (Nat.mul_le_mul_right _ order))
  have lower := layer_bound U L R ls rs bad 4
  have upper := layer_bound U R L rs ls (fun ok => bad (swap R L ok)) 4
  change N.choose 4 ≤ a*(N-3).choose 4+b*containCount N 3 4 at lower
  change N.choose 4 ≤ b*(N-3).choose 4+a*containCount N 3 4 at upper
  rw [exactNine] at lower upper
  change 126 ≤ a*15 + b*6 at lower
  change 126 ≤ b*15 + a*6 at upper
  exact ⟨exactNine,by omega⟩

end MathPapers.Combinatorics.HMTSmallOrders
