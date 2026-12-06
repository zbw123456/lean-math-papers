import MathPapers.Combinatorics.RegularSubgraph
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Alon's inclusion–exclusion proof of Proposition 6.2

The inner polynomial is indexed by nonempty vertex subsets, weighted by the
number of cliques containing the subset. Regrouping its terms counts each
intersected clique exactly once, over the integers as well as modulo a prime.
-/

open MvPolynomial
open MathPapers.Combinatorics.AlonGraph

namespace MathPapers.Combinatorics.AlonClique

variable {V : Type*} [DecidableEq V]

def extensionCount (H : Finset (Finset V)) (I : Finset V) : ℕ :=
  (H.filter fun T => I ⊆ T).card

def hitCount (H : Finset (Finset V)) (U : Finset V) : ℕ :=
  (H.filter fun T => ¬ Disjoint T U).card

theorem extensionCount_zero {H : Finset (Finset V)} {d : ℕ} (hd : ∀ T ∈ H, T.card ≤ d)
    (I : Finset V) (hi : d < I.card) : extensionCount H I = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr fun T hT hI =>
    (Nat.not_le_of_lt hi) ((Finset.card_le_card hI).trans (hd T hT))

noncomputable def signedMonomial (R : Type*) [CommRing R] (I : Finset V) : MvPolynomial V R :=
  C ((-1 : R) ^ (I.card + 1)) * ∏ v ∈ I, X v

omit [DecidableEq V] in
theorem signedMonomial_eq_neg_prod {R : Type*} [CommRing R] (I : Finset V) :
    signedMonomial R I = -(∏ v ∈ I, -(X v : MvPolynomial V R)) := by
  simp [signedMonomial, Finset.prod_neg, pow_succ]

theorem signed_powerset_sum {R : Type*} [CommRing R] (T : Finset V) :
    ∑ I ∈ T.powerset.erase ∅, signedMonomial R I = 1 - originProduct R T := by
  simp_rw [signedMonomial_eq_neg_prod]
  rw [Finset.sum_neg_distrib]
  let m := fun I : Finset V => ∏ v ∈ I, -(X v : MvPolynomial V R)
  have h := Finset.sum_erase_add T.powerset m (Finset.empty_mem_powerset T)
  have hprod : originProduct R T = ∑ I ∈ T.powerset, m I := by
    simpa only [originProduct, sub_eq_add_neg, m] using
      Finset.prod_one_add (f := fun v : V => -(X v : MvPolynomial V R)) T
  rw [hprod, ← h, show m ∅ = 1 by simp [m]]
  change -_ = 1 - (_ + 1)
  abel

variable [Fintype V]

/-- The bracket in Alon's formula: K(I) times the signed squarefree monomial. -/
noncomputable def inclusionPolynomial (R : Type*) [CommRing R] (H : Finset (Finset V)) :
    MvPolynomial V R :=
  ∑ I ∈ (Finset.univ : Finset (Finset V)).erase ∅, C (extensionCount H I : R) * signedMonomial R I

theorem inclusionPolynomial_regroup {R : Type*} [CommRing R] (H : Finset (Finset V)) :
    inclusionPolynomial R H = ∑ T ∈ H, (1 - originProduct R T) := by
  classical
  have hweight (I : Finset V) : C (extensionCount H I : R) * signedMonomial R I =
      ∑ T ∈ H, if I ⊆ T then signedMonomial R I else 0 := by
    rw [← Finset.sum_filter]
    simp [extensionCount, nsmul_eq_mul]
  unfold inclusionPolynomial
  simp_rw [hweight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter]
  have hfilter : ((Finset.univ : Finset (Finset V)).erase ∅).filter (fun I => I ⊆ T) =
      T.powerset.erase ∅ := by ext I; simp
  rw [hfilter, signed_powerset_sum]

omit [Fintype V] in
theorem originProduct_eval_on {R : Type*} [CommRing R] (T U : Finset V) :
    eval (edgePoint R U) (originProduct R T) = if Disjoint T U then 1 else 0 := by
  rw [originProduct, eval_prod]
  split_ifs with h
  · exact Finset.prod_eq_one fun v hv => by simp [edgePoint, Finset.disjoint_left.mp h hv]
  · obtain ⟨v, hv, hu⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.prod_eq_zero hv (by simp [edgePoint, hu])

theorem inclusionPolynomial_eval {R : Type*} [CommRing R] (H : Finset (Finset V)) (U : Finset V) :
    eval (edgePoint R U) (inclusionPolynomial R H) = (hitCount H U : R) := by
  rw [inclusionPolynomial_regroup, eval_sum]
  have hterm (T : Finset V) :
      eval (edgePoint R U) (1 - originProduct R T) = if ¬ Disjoint T U then 1 else 0 := by
    rw [map_sub, map_one, originProduct_eval_on]
    split_ifs <;> simp_all
  simp_rw [hterm]
  exact Finset.sum_boole _ H

theorem inclusionPolynomial_degree_le {R : Type*} [CommRing R] [Nontrivial R]
    {H : Finset (Finset V)} {d : ℕ} (hd : ∀ T ∈ H, T.card ≤ d) :
    (inclusionPolynomial R H).totalDegree ≤ d := by
  unfold inclusionPolynomial
  refine totalDegree_finsetSum_le fun I _ => ?_
  by_cases hi : I.card ≤ d
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, signedMonomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_finset_prod I _).trans (by simpa [totalDegree_X] using hi)
  · simp [extensionCount_zero hd I (Nat.lt_of_not_ge hi)]

noncomputable def cliquePolynomial (p : ℕ) (H : Finset (Finset V)) : MvPolynomial V (ZMod p) :=
  originProduct (ZMod p) Finset.univ - 1 + inclusionPolynomial (ZMod p) H ^ (p - 1)

theorem power_degree_lt {p d : ℕ} [Fact p.Prime] {H : Finset (Finset V)}
    (hd : ∀ T ∈ H, T.card ≤ d) (hn : d * (p - 1) < Fintype.card V) :
    (inclusionPolynomial (ZMod p) H ^ (p - 1)).totalDegree < Fintype.card V := by
  apply (totalDegree_pow _ _).trans_lt
  exact (Nat.mul_le_mul_left _ (inclusionPolynomial_degree_le hd)).trans_lt (Nat.mul_comm .. ▸ hn)

theorem cliquePolynomial_coeff {p d : ℕ} [Fact p.Prime] {H : Finset (Finset V)}
    (hd : ∀ T ∈ H, T.card ≤ d) (hn : d * (p - 1) < Fintype.card V) :
    coeff (edgeExponent Finset.univ) (cliquePolynomial p H) = (-1 : ZMod p) ^ Fintype.card V := by
  have hz {f : MvPolynomial V (ZMod p)} (h : f.totalDegree < Fintype.card V) :
      coeff (edgeExponent Finset.univ) f = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change _ < (edgeExponent (Finset.univ : Finset V)).degree
    simpa [edgeExponent_degree] using h
  rw [cliquePolynomial, coeff_add, coeff_sub, hz (power_degree_lt hd hn),
    hz (f := 1) (by rw [totalDegree_one]; omega), originProduct_coeff, Finset.card_univ]
  simp

theorem boolean_nonzero {p d : ℕ} [Fact p.Prime] {H : Finset (Finset V)}
    (hd : ∀ T ∈ H, T.card ≤ d) (hn : d * (p - 1) < Fintype.card V) :
    ∃ x : V → ZMod p, (∀ v, x v ∈ ({0, 1} : Finset (ZMod p))) ∧ eval x (cliquePolynomial p H) ≠ 0 := by
  have hc : coeff (edgeExponent Finset.univ) (cliquePolynomial p H) ≠ 0 := by
    rw [cliquePolynomial_coeff hd hn]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdeg : (cliquePolynomial p H).totalDegree = (edgeExponent (Finset.univ : Finset V)).degree := by
    apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr hc))
    change _ ≤ (edgeExponent (Finset.univ : Finset V)).degree
    rw [edgeExponent_degree, Finset.card_univ]
    apply (totalDegree_add _ _).trans (max_le ?_ (power_degree_lt hd hn).le)
    exact (totalDegree_sub _ _).trans (max_le (originProduct_degree_le Finset.univ) (by simp))
  apply combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc hdeg
  intro v
  simp [edgeExponent_univ_apply, zero_ne_one]

theorem cliquePolynomial_eval_ne_zero_iff {p : ℕ} [hp : Fact p.Prime] (H : Finset (Finset V))
    (U : Finset V) : eval (edgePoint (ZMod p) U) (cliquePolynomial p H) ≠ 0 ↔
      U.Nonempty ∧ p ∣ hitCount H U := by
  rw [cliquePolynomial, map_add, map_sub, map_one, originProduct_eval, map_pow,
    inclusionPolynomial_eval, ZMod.pow_card_sub_one]
  by_cases hu : U = ∅
  · subst U
    simp [hitCount]
  · by_cases hd : p ∣ hitCount H U
    · simp [hu, Finset.nonempty_iff_ne_empty, hd, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd]
    · simp [hu, hd, mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hd]

/-- Alon (1999), Proposition 6.2. Each clique is counted by its unordered vertex set. -/
theorem proposition_6_2 {p d : ℕ} (hp : p.Prime) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : d * (p - 1) < Fintype.card V) :
    ∃ U : Finset V, U.Nonempty ∧ p ∣ ((G.cliqueFinset d).filter fun T => ¬ Disjoint T U).card := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd (T : Finset V) (hT : T ∈ G.cliqueFinset d) : T.card ≤ d :=
    (SimpleGraph.mem_cliqueFinset_iff.mp hT).card_eq.le
  obtain ⟨x, hx, hF⟩ := boolean_nonzero hd hn
  obtain ⟨U, rfl⟩ := boolean_point_is_edgePoint x hx
  exact ⟨U, (cliquePolynomial_eval_ne_zero_iff _ _).mp hF⟩

end MathPapers.Combinatorics.AlonClique
