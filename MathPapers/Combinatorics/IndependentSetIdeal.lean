import MathPapers.Combinatorics.GraphIdeals
import MathPapers.Combinatorics.GreedySpecialization

open MvPolynomial MonomialOrder MathPapers.Combinatorics.AlonGraphIdeals
open MathPapers.Combinatorics.AlonDiagonal

namespace MathPapers.Combinatorics.AlonIndependentIdeal

variable {n k : ℕ}

/-- The disjoint union of the cliques on the fibers of the block assignment. -/
def partitionGraph (b : Fin n → Fin k) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ b i = b j
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

def blockTail (b : Fin n → Fin k) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i < j ∧ b j = b i)

noncomputable def partitionProduct (b : Fin n → Fin k) : MvPolynomial (Fin n) ℤ :=
  ∏ i, ∏ j ∈ blockTail b i, (X i - X j)

theorem partitionProduct_eq_graphPolynomial (b : Fin n → Fin k) :
    partitionProduct b = graphPolynomial ℤ (partitionGraph b) := by
  classical
  unfold partitionProduct graphPolynomial
  simp only [edgePairs, blockTail, Finset.prod_filter, Finset.univ_product_univ, Finset.prod_product]
  rw [← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [h, h.ne, Ne.symm h.ne, partitionGraph, eq_comm]
  · simp [h, partitionGraph]

noncomputable def partitionIdeal (n k : ℕ) : Ideal (MvPolynomial (Fin n) ℤ) :=
  Ideal.span (Set.range (partitionProduct (n := n) (k := k)))

theorem factor_lex_data {i j : Fin n} (hij : i < j) :
    lex.degree (X i - X j : MvPolynomial (Fin n) ℤ) = Finsupp.single i 1 ∧
      lex.Monic (X i - X j : MvPolynomial (Fin n) ℤ) := by
  classical
  have h : lex.degree (X j : MvPolynomial (Fin n) ℤ) ≺[lex] lex.degree (X i : MvPolynomial (Fin n) ℤ) := by
    rw [lex.degree_X, lex.degree_X]
    refine ⟨i, fun t ht => ?_, ?_⟩
    · change (Finsupp.single j (1 : ℕ)) t = (Finsupp.single i (1 : ℕ)) t
      simp [Finsupp.single_apply, ht.ne, (ht.trans hij).ne, Ne.symm ht.ne, Ne.symm (ht.trans hij).ne]
    · change (Finsupp.single j (1 : ℕ)) i < (Finsupp.single i (1 : ℕ)) i
      simp [Finsupp.single_apply, hij.ne, hij.ne']
  exact ⟨(lex.degree_sub_of_lt h).trans lex.degree_X, (lex.leadingCoeff_sub_of_lt h).trans lex.leadingCoeff_X⟩

theorem partition_monic (b : Fin n → Fin k) : lex.Monic (partitionProduct b) := by
  apply MonomialOrder.Monic.prod
  intro i _
  exact MonomialOrder.Monic.prod (fun j hj => (factor_lex_data ((Finset.mem_filter.mp hj).2.1)).2)

theorem partition_degree (b : Fin n → Fin k) (v : Fin n) :
    lex.degree (partitionProduct b) v = (blockTail b v).card := by
  classical
  have HM (i : Fin n) : lex.Monic (∏ j ∈ blockTail b i, (X i - X j : MvPolynomial (Fin n) ℤ)) :=
    MonomialOrder.Monic.prod (fun j hj => (factor_lex_data ((Finset.mem_filter.mp hj).2.1)).2)
  rw [partitionProduct, lex.degree_prod_of_regular fun i _ => (HM i).leadingCoeff_eq_one ▸ isRegular_one]
  simp only [Finsupp.finset_sum_apply]
  have H (i : Fin n) : lex.degree (∏ j ∈ blockTail b i, (X i - X j : MvPolynomial (Fin n) ℤ)) v =
      if i = v then (blockTail b i).card else 0 := by
    have hdata (j : Fin n) (hj : j ∈ blockTail b i) := factor_lex_data ((Finset.mem_filter.mp hj).2.1)
    rw [lex.degree_prod_of_regular (fun j hj => (hdata j hj).2.leadingCoeff_eq_one ▸ isRegular_one)]
    rw [Finset.sum_congr rfl (fun j hj => (hdata j hj).1)]
    by_cases hi : i = v <;> simp [Finsupp.single_apply, hi, Finsupp.finset_sum_apply]
  simp [H]

/-- Vanishing on every tuple with more than k equal entries. -/
def VanishesOnDiagonal (f : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ (x : Fin n → ℤ) (a : ℤ), k < (Finset.univ.filter (fun i => x i = a)).card → eval x f = 0

theorem partitionIdeal_vanishes {f : MvPolynomial (Fin n) ℤ} (hf : f ∈ partitionIdeal n k) :
    VanishesOnDiagonal f k := by
  classical
  intro x a hbig
  have hle : partitionIdeal n k ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change eval x (partitionProduct b) = 0
    rw [partitionProduct_eq_graphPolynomial]
    by_contra h
    have hinj : Set.InjOn b (↑(Finset.univ.filter (fun i => x i = a)) : Set (Fin n)) := by
      intro i hi j hj he
      by_contra hne
      exact (eval_graph_ne_zero_iff _ _).mp h i j ⟨hne, he⟩
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have hc := Finset.card_le_card_of_injOn b (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
    exact not_le_of_gt hbig (by simpa using hc)
  exact hle hf

theorem rank_lt_multiplicity (x : Fin n → ℤ) (i : Fin n) :
    rank x i < (Finset.univ.filter (fun j => x j = x i)).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  · intro h
    have hi : i ∈ Finset.univ.filter (fun j => x j = x i) := by simp
    rw [← h] at hi
    simp [later] at hi

/-- Over the integers every polynomial vanishing on the (k+1)-equal arrangement
belongs to the ideal of the partition Vandermonde products. -/
theorem diagonal_ideal_iff (f : MvPolynomial (Fin n) ℤ) :
    f ∈ partitionIdeal n k ↔ VanishesOnDiagonal f k := by
  classical
  refine ⟨partitionIdeal_vanishes, fun hv => ?_⟩
  have hu (b : Fin n → Fin k) : IsUnit (lex.leadingCoeff (partitionProduct b)) := by
    rw [(partition_monic b).leadingCoeff_eq_one]
    exact isUnit_one
  obtain ⟨q, r, he, _, hred⟩ := lex.div hu f
  have hq : Finsupp.linearCombination _ partitionProduct q ∈ partitionIdeal n k := by
    change _ ∈ Submodule.span (MvPolynomial (Fin n) ℤ) (Set.range _)
    rw [← Finsupp.range_linearCombination]
    exact ⟨q, rfl⟩
  suffices r = 0 by simpa [he, this] using hq
  by_contra hr
  have hrv : VanishesOnDiagonal r k := by
    intro x a ha
    have hf := hv x a ha
    rw [he, map_add, partitionIdeal_vanishes hq x a ha, zero_add] at hf
    exact hf
  obtain ⟨x, hx, hp⟩ := exists_greedy_evaluation r hr
  have hbound (a : ℤ) : (Finset.univ.filter (fun j => x j = a)).card ≤ k :=
    not_lt.mp (fun h => hx (hrv x a h))
  let b : Fin n → Fin k := fun i => ⟨rank x i, (rank_lt_multiplicity x i).trans_le (hbound _)⟩
  apply hred (lex.degree r) (mem_support_iff.mpr ((MonomialOrder.leadingCoeff_ne_zero_iff (m := lex)).mpr hr)) b
  intro i
  rw [partition_degree]
  simpa [blockTail, b, rankPeers] using hp i

/-- This threshold formulation includes independent sets of any larger size. -/
def NoLargeIndependentSet (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ T : Finset (Fin n), k < T.card → ∃ i ∈ T, ∃ j ∈ T, G.Adj i j

theorem independent_iff_vanishes (G : SimpleGraph (Fin n)) :
    NoLargeIndependentSet G k ↔ VanishesOnDiagonal (graphPolynomial ℤ G) k := by
  classical
  constructor
  · intro h x a hbig
    obtain ⟨i, hi, j, hj, hij⟩ := h _ hbig
    by_contra hn
    exact (eval_graph_ne_zero_iff G x).mp hn i j hij
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  · intro h T hT
    by_contra! hind
    let x : Fin n → ℤ := fun i => if i ∈ T then 0 else position i
    have hsub : T ⊆ Finset.univ.filter (fun i => x i = 0) := by
      intro i hi
      simp [x, hi]
    apply ((eval_graph_ne_zero_iff G x).mpr ?_) (h x 0 (hT.trans_le (Finset.card_le_card hsub)))
    intro i j hij
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · exact (hind i hi j hj hij).elim
    · simpa [x, hi, hj] using (ne_of_lt (show 0 < position j by unfold position; omega))
    · simpa [x, hi, hj] using (ne_of_gt (show 0 < position i by unfold position; omega))
    · simpa [x, hi, hj] using (position_injective n).ne hij.ne

/-- Li–Li (Alon Theorem 9.1), with empty clique blocks permitted. -/
theorem theorem_9_1 (G : SimpleGraph (Fin n)) :
    NoLargeIndependentSet G k ↔ graphPolynomial ℤ G ∈ partitionIdeal n k :=
  (independent_iff_vanishes G).trans (diagonal_ideal_iff _).symm

theorem noLargeIndependentSet_iff (G : SimpleGraph (Fin n)) :
    NoLargeIndependentSet G k ↔ ¬ ∃ T : Finset (Fin n), T.card = k + 1 ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j := by
  classical
  constructor
  · rintro h ⟨T, hc, hi⟩
    obtain ⟨i, hi', j, hj', hij⟩ := h T (by omega)
    exact hi i hi' j hj' hij
  · intro h T hbig
    by_contra! hind
    obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq hbig
    exact h ⟨U, hc, fun i hi j hj => hind i (hU hi) j (hU hj)⟩

/-- The original exact-cardinality formulation, with ideal generators written as graph polynomials. -/
theorem theorem_9_1_exact (G : SimpleGraph (Fin n)) :
    (¬ ∃ T : Finset (Fin n), T.card = k + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j) ↔
      graphPolynomial ℤ G ∈ Ideal.span
        (Set.range fun b : Fin n → Fin k => graphPolynomial ℤ (partitionGraph b)) := by
  have he : partitionProduct (n := n) (k := k) = fun b => graphPolynomial ℤ (partitionGraph b) :=
    funext partitionProduct_eq_graphPolynomial
  simpa only [partitionIdeal, he] using
    (noLargeIndependentSet_iff G).symm.trans (theorem_9_1 (k := k) G)

end MathPapers.Combinatorics.AlonIndependentIdeal
