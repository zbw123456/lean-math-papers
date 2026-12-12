import MathPapers.Combinatorics.BKWThresholdSparse

/-! A concrete five-high-vertices obstruction valid also for parallel rows. -/
namespace MathPapers.Combinatorics.BKWThresholdSides
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWThresholdDrop
  BKWThresholdPressure BKWThresholdSparse BKWSectionSevenQuestions BKWThresholdHigh
variable {n m k D : ℕ}

def shore (side : Fin n → Bool) (S : Nodes n) (b : Bool) := S.filter fun x => side x = b

theorem union (side : Fin n → Bool) (S : Nodes n) : shore side S false ∪ shore side S true = S := by
  ext x
  cases h : side x <;> simp [shore,h]

theorem separate (side : Fin n → Bool) (S : Nodes n) : Disjoint (shore side S false) (shore side S true) := by
  apply disjoint_left.mpr
  intro x a b
  exact Bool.false_ne_true ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem sizes (side : Fin n → Bool) (S : Nodes n) :
    (shore side S false).card + (shore side S true).card = S.card :=
  (card_union_of_disjoint (separate side S)).symm.trans (congrArg Finset.card (union side S))

theorem bound (G : Multi n m) {side} (bp : twoColor G univ side) (S : Nodes n) (b : Bool) :
    (∑ x ∈ shore side S b, (nbr G S x).card) ≤ (shore side S b).card * (shore side S (!b)).card := by
  have item (x) (hx : x ∈ shore side S b) : (nbr G S x).card ≤ (shore side S (!b)).card := by
    apply card_le_card
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    have ne := bp x (mem_univ _) y (mem_univ _) h
    rw [(mem_filter.mp hx).2] at ne
    exact mem_filter.mpr ⟨hy,by cases b <;> cases t : side y <;> simp_all⟩
  simpa using sum_le_sum item

theorem bound_all (G : Multi n m) {side} (bp : twoColor G univ side) (S : Nodes n) :
    (∑ x ∈ S, (nbr G S x).card) ≤ (shore side S false).card * (shore side S true).card * 2 := by
  have a := bound G bp S false
  have b := bound G bp S true
  have h := Nat.add_le_add a b
  rw [←sum_union (separate side S),union side S] at h
  simpa only [Bool.not_false,Bool.not_true,mul_two,mul_comm (shore side S true).card] using h

theorem rectangle (G : Multi n m) {side} (bp : twoColor G univ side) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) {S : Nodes n} (ex : Excess G D S) :
    ∃ b, 2 ≤ (shore side (highSet G k) b).card ∧ 3 ≤ (shore side (highSet G k) (!b)).card := by
  have sub (b) : (shore side S b).card ≤ (shore side (highSet G k) b).card :=
    card_le_card (filter_subset_filter _ (contained G ex half))
  have p := lt_of_lt_of_le (average G cap ex) (bound_all G bp S)
  have size := sizes side S
  have a : 2 ≤ (shore side S false).card := by
    by_contra! h
    have := Nat.mul_le_mul_right (shore side S true).card (show (shore side S false).card ≤ 1 by omega)
    omega
  have b : 2 ≤ (shore side S true).card := by
    by_contra! h
    have := Nat.mul_le_mul_left (shore side S false).card (show (shore side S true).card ≤ 1 by omega)
    omega
  by_cases z : 3 ≤ (shore side S true).card
  · exact ⟨false,a.trans (sub _),z.trans (sub _)⟩
  have e : (shore side S true).card = 2 := by omega
  rw [e] at p
  exact ⟨true,b.trans (sub _),le_trans (show 3 ≤ (shore side S false).card by omega) (sub _)⟩

theorem four (G : Multi n m) (bp : Bip G) (cap : maxDegree G ≤ D)
    (half : 2*k ≤ D+1) (few : (highSet G k).card ≤ 4) :
    mixedChoosable G (D+2) (maxDegree G) := by
  apply strong G bp cap
  intro S ex
  obtain ⟨side,part⟩ := bp
  obtain ⟨b,h,l⟩ := rectangle G part cap half ex
  have := sizes side (highSet G k)
  cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

end MathPapers.Combinatorics.BKWThresholdSides
