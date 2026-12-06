import MathPapers.Combinatorics.GridIdeal
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.IsAlgClosed.Basic

open MvPolynomial MathPapers.Combinatorics.AlonGrid

namespace MathPapers.Combinatorics.AlonGraphIdeals

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each unoriented edge occurs exactly once, in increasing vertex order. -/
noncomputable def edgePairs (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

theorem mem_edgePairs (G : SimpleGraph V) (p : V × V) :
    p ∈ edgePairs G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by classical simp [edgePairs]

noncomputable def graphPolynomial (K : Type*) [CommRing K] (G : SimpleGraph V) : MvPolynomial V K :=
  ∏ p ∈ edgePairs G, (X p.1 - X p.2)

theorem eval_graph_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K] (G : SimpleGraph V) (x : V → K) :
    eval x (graphPolynomial K G) ≠ 0 ↔ ∀ i j, G.Adj i j → x i ≠ x j := by
  classical
  simp only [graphPolynomial, eval_prod, map_sub, eval_X, Finset.prod_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij.ne with hij' | hji'
    · exact h (i,j) ((mem_edgePairs ..).mpr ⟨hij', hij⟩)
    · exact (h (j,i) ((mem_edgePairs ..).mpr ⟨hji', hij.symm⟩)).symm
  · intro h p hp
    exact h _ _ ((mem_edgePairs ..).mp hp).2

/-- A k-coloring with precisely k *available* colors; unused colors are allowed. -/
def AdmitsColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ i j, G.Adj i j → c i ≠ c j

noncomputable def unityGrid (K : Type*) [Field K] (k : ℕ) : Finset K := by
  classical
  exact ((Polynomial.X : Polynomial K) ^ k - 1).roots.toFinset

theorem unityGrid_card (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ} (hk : 0 < k) :
    (unityGrid K k).card = k := by
  classical
  let P := (Polynomial.X : Polynomial K) ^ k - 1
  have hs : P.Separable := Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hk.ne')
  have hsplit : P.Splits (RingHom.id K) := IsAlgClosed.splits_domain _
  change P.roots.toFinset.card = k
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)]
  have hc : P.roots.card = P.natDegree := by simpa using (Polynomial.natDegree_eq_card_roots hsplit).symm
  rw [hc]
  simpa only [P, Polynomial.C_1] using (Polynomial.natDegree_X_pow_sub_C (R := K) (n := k) (r := 1))

omit [Fintype V] [LinearOrder V] in
theorem unityGrid_factor (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ} (hk : 0 < k)
    (v : V) : (∏ a ∈ unityGrid K k, (X v - C a) : MvPolynomial V K) = X v ^ k - 1 := by
  classical
  let P := (Polynomial.X : Polynomial K) ^ k - 1
  have hs : P.Separable := Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hk.ne')
  have hm : P.Monic := by simpa [P] using (Polynomial.monic_X_pow_sub_C (1 : K) hk.ne')
  have he : (∏ a ∈ unityGrid K k, (Polynomial.X - Polynomial.C a)) = P := by
    change (P.roots.toFinset.val.map _).prod = P
    rw [Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
    exact (Polynomial.eq_prod_roots_of_monic_of_splits_id hm (IsAlgClosed.splits_domain _)).symm
  simpa [P, map_prod] using congrArg (Polynomial.aeval (X v : MvPolynomial V K)) he

/-- Theorem 9.3 over any algebraically closed field of characteristic zero. -/
theorem theorem_9_3 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    ¬ AdmitsColoring G k ↔ graphPolynomial K G ∈
      Ideal.span (Set.range (fun i : V => (X i ^ k - 1 : MvPolynomial V K))) := by
  classical
  have hI : gridIdeal (fun _ : V => unityGrid K k) =
      Ideal.span (Set.range (fun i : V => (X i ^ k - 1 : MvPolynomial V K))) := by
    simp only [gridIdeal, unityGrid_factor K hk]
  rw [← hI, mem_gridIdeal_iff]
  let e := Fintype.equivFinOfCardEq (show Fintype.card (unityGrid K k) = k by simpa using unityGrid_card K hk)
  constructor
  · intro hn x hx
    by_contra h
    apply hn
    refine ⟨fun v => e ⟨x v, hx v⟩, fun i j hij he => ?_⟩
    exact (eval_graph_ne_zero_iff G x).mp h i j hij (congrArg Subtype.val (e.injective he))
  · rintro h ⟨c, hc⟩
    let x := fun v => (e.symm (c v)).val
    apply ((eval_graph_ne_zero_iff G x).mpr ?_) (h x (fun v => (e.symm (c v)).property))
    intro i j hij he
    exact hc i j hij (e.symm.injective (Subtype.ext he))

/-- The paper numbers the positions from 1 through n. -/
def position {n : ℕ} (i : Fin n) : ℤ := i.val + 1

def positionGrid (n : ℕ) : Finset ℤ := Finset.univ.image (position : Fin n → ℤ)

theorem position_injective (n : ℕ) : Function.Injective (position : Fin n → ℤ) := by
  intro i j h
  apply Fin.ext
  simpa [position] using h

theorem positionGrid_mem {n : ℕ} (i : Fin n) : position i ∈ positionGrid n :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem position_bounds {n : ℕ} {a : ℤ} (ha : a ∈ positionGrid n) : 1 ≤ a ∧ a ≤ (n : ℤ) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  have := i.isLt
  unfold position
  omega

/-- The offsets are signed: both orientations of every excessive difference occur. -/
def forbiddenOffsets (n k : ℕ) : Finset ℤ :=
  (Finset.Ioo (-(n : ℤ)) (n : ℤ)).filter fun d => (k : ℤ) < |d|

noncomputable def bandwidthPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    MvPolynomial (Fin n) ℤ :=
  graphPolynomial ℤ ⊤ *
    ∏ p ∈ edgePairs G, ∏ d ∈ forbiddenOffsets n k, (X p.1 - X p.2 - C d)

theorem eval_bandwidth_ne_zero_iff {n k : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℤ)
    (hx : ∀ i, x i ∈ positionGrid n) :
    eval x (bandwidthPolynomial G k) ≠ 0 ↔ Function.Injective x ∧
      ∀ i j, G.Adj i j → |x i - x j| ≤ (k : ℤ) := by
  classical
  have hfull : eval x (graphPolynomial ℤ (⊤ : SimpleGraph (Fin n))) ≠ 0 ↔ Function.Injective x := by
    rw [eval_graph_ne_zero_iff]
    constructor
    · intro h i j he
      by_contra hne
      exact h i j hne he
    · exact fun h _ _ hij => h.ne hij
  rw [bandwidthPolynomial, map_mul, mul_ne_zero_iff, hfull]
  apply and_congr_right
  intro _
  simp only [eval_prod, Finset.prod_ne_zero_iff, map_sub, eval_X, eval_C, sub_ne_zero]
  constructor
  · intro hn
    have ho (i j : Fin n) (hlt : i < j) (hij : G.Adj i j) : |x i - x j| ≤ (k : ℤ) := by
      by_contra! hwide
      have hi := position_bounds (hx i)
      have hj := position_bounds (hx j)
      have hd : x i - x j ∈ forbiddenOffsets n k := by
        simp only [forbiddenOffsets, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, by omega⟩, hwide⟩
      exact hn (i,j) ((mem_edgePairs ..).mpr ⟨hlt, hij⟩) _ hd rfl
    intro i j hij
    rcases lt_or_gt_of_ne hij.ne with h | h
    · exact ho i j h hij
    · rw [abs_sub_comm]
      exact ho j i h hij.symm
  · intro h p hp d hd he
    have hwide := (Finset.mem_filter.mp hd).2
    exact (not_lt_of_ge (h p.1 p.2 ((mem_edgePairs ..).mp hp).2)) (he ▸ hwide)

def HasBandwidthAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i j, G.Adj i j → |position (π i) - position (π j)| ≤ (k : ℤ)

theorem exists_bandwidth_bound {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ k, HasBandwidthAtMost G k := by
  refine ⟨n, Equiv.refl _, fun i j _ => ?_⟩
  have hi := position_bounds (positionGrid_mem i)
  have hj := position_bounds (positionGrid_mem j)
  change |position i - position j| ≤ (n : ℤ)
  rw [abs_le]
  omega

noncomputable def bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Nat.find (exists_bandwidth_bound G)

theorem bandwidth_le_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    bandwidth G ≤ k ↔ HasBandwidthAtMost G k := by
  classical
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := Nat.find_spec (exists_bandwidth_bound G)
    exact ⟨π, fun i j hij => (hπ i j hij).trans (Int.ofNat_le.mpr h)⟩
  · exact Nat.find_min' _

theorem bandwidth_grid_witness_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (∃ x : Fin n → ℤ, (∀ i, x i ∈ positionGrid n) ∧ eval x (bandwidthPolynomial G k) ≠ 0) ↔
      HasBandwidthAtMost G k := by
  classical
  constructor
  · rintro ⟨x, hx, hn⟩
    obtain ⟨hinj, hw⟩ := (eval_bandwidth_ne_zero_iff G x hx).mp hn
    have hx' (i : Fin n) : ∃ j : Fin n, position j = x i := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hx i)
      exact ⟨j, hj⟩
    choose g hg using hx'
    have hgi : Function.Injective g := fun i j he => hinj ((hg i).symm.trans ((congrArg position he).trans (hg j)))
    refine ⟨Equiv.ofBijective g ⟨hgi, Finite.injective_iff_surjective.mp hgi⟩, ?_⟩
    simpa only [Equiv.ofBijective_apply, hg] using hw
  · rintro ⟨π, hπ⟩
    let x := fun i => position (π i)
    have hx : ∀ i, x i ∈ positionGrid n := fun i => positionGrid_mem _
    exact ⟨x, hx, (eval_bandwidth_ne_zero_iff G x hx).mpr ⟨(position_injective n).comp π.injective, hπ⟩⟩

/-- Proposition 9.4 with the minimum over bijective layouts, including the empty graph. -/
theorem proposition_9_4 {n k : ℕ} (G : SimpleGraph (Fin n)) :
    k + 1 ≤ bandwidth G ↔ bandwidthPolynomial G k ∈ gridIdeal (fun _ => positionGrid n) := by
  classical
  change k < bandwidth G ↔ _
  rw [mem_gridIdeal_iff, ← Nat.not_le, bandwidth_le_iff, ← bandwidth_grid_witness_iff]
  push_neg
  rfl

end MathPapers.Combinatorics.AlonGraphIdeals
