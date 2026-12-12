import MathPapers.Combinatorics.BKWThresholdPressure

/-! A sparse high-degree support suffices for arbitrary precoloured edges. -/
namespace MathPapers.Combinatorics.BKWThresholdSparse
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWNineRestriction BKWThresholdDrop BKWThresholdPressure
  BKWSectionSevenQuestions BKWThresholdHigh BKWSevenState
variable {n m k D : ℕ}

theorem contained (G : Multi n m) {S : Nodes n} (ex : Excess G D S) (half : 2*k ≤ D+1) :
    S ⊆ highSet G k := by
  intro x hx
  have high := ex.1 x hx
  have le : (nbr G S x).card ≤ (nbr G univ x).card := card_le_card (filter_subset_filter _ (subset_univ _))
  have := BKWThresholdAlternating.few G x
  unfold weight at high
  change D+2 ≤ degree G univ x + (nbr G S x).card at high
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem weighted (G : Multi n m) {S : Nodes n} (ex : Excess G D S) :
    S.card * (D+2) < ∑ x ∈ S, weight G S x := by
  simpa using sum_lt_sum ex.1 ex.2

theorem average (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (ex : Excess G D S) :
    S.card * 2 < ∑ x ∈ S, (nbr G S x).card := by
  have le (x) (hx : x ∈ S) : 2 ≤ (nbr G S x).card := by
    have := ex.1 x hx
    unfold weight at this
    have := (BKWSectionSeven.degree_le_max G x).trans cap
    omega
  obtain ⟨y,hy,big⟩ := ex.2
  unfold weight at big
  have := (BKWSectionSeven.degree_le_max G y).trans cap
  have lt : 2 < (nbr G S y).card := by omega
  simpa using sum_lt_sum le ⟨y,hy,lt⟩

def Sparse (G : Multi n m) (k : ℕ) :=
  ∀ S ⊆ highSet G k, (∑ x ∈ S, (nbr G S x).card) ≤ S.card * 2

theorem criterion (G : Multi n m) (cap : maxDegree G ≤ D) (half : 2*k ≤ D+1)
    (sparse : Sparse G k) : ∀ S, ¬ Excess G D S :=
  fun _ ex => not_le.mpr (average G cap ex) (sparse _ (contained G ex half))

theorem lists (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D) (half : 2*k ≤ D+1)
    (sparse : Sparse G k) : mixedChoosable G (D+2) (maxDegree G) :=
  strong G bp cap (criterion G cap half sparse)

theorem local_lists (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D) (half : 2*k ≤ D+1)
    (low : ∀ x ∈ highSet G k, weight G (highSet G k) x ≤ D+2) :
    mixedChoosable G (D+2) (maxDegree G) := by
  apply strong G bp cap
  intro S ex
  have sub := contained G ex half
  obtain ⟨x,hx,big⟩ := ex.2
  have le : (nbr G S x).card ≤ (nbr G (highSet G k) x).card :=
    card_le_card (filter_subset_filter _ sub)
  exact not_le.mpr big ((Nat.add_le_add_left le _).trans (low x (sub hx)))

theorem subcubic (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ 3)
    (two : ∀ x ∈ highSet G 2, (nbr G (highSet G 2) x).card ≤ 2) :
    mixedChoosable G 5 (maxDegree G) := by
  apply local_lists G bp cap (k := 2) (by decide)
  intro x hx
  exact Nat.add_le_add ((BKWSectionSeven.degree_le_max G x).trans cap) (two x hx)

end MathPapers.Combinatorics.BKWThresholdSparse
