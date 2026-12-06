import Mathlib.Combinatorics.Nullstellensatz

open MvPolynomial MonomialOrder

namespace MathPapers.Combinatorics.AlonDiagonal

variable {n : ℕ}

/-- Later occurrences of a given value in an ordered evaluation tuple. -/
def later (x : Fin n → ℤ) (i : Fin n) (a : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun j => i < j ∧ x j = a

def rank (x : Fin n → ℤ) (i : Fin n) : ℕ := (later x i (x i)).card

def rankPeers (x : Fin n → ℤ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => i < j ∧ rank x j = rank x i

theorem rank_lt_earlier_count (x : Fin n → ℤ) {i j : Fin n} (h : i < j) :
    rank x j < (later x i (x j)).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro l hl
    simp only [later, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨h.trans hl.1, hl.2⟩
  · intro he
    have hj : j ∈ later x i (x j) := by simp [later, h]
    rw [← he] at hj
    simp [later] at hj

theorem rankPeers_inj (x : Fin n → ℤ) (i : Fin n) : Set.InjOn x (rankPeers x i) := by
  intro j hj l hl he
  have hr : rank x j = rank x l := ((Finset.mem_filter.mp hj).2.2).trans ((Finset.mem_filter.mp hl).2.2).symm
  rcases lt_trichotomy j l with h | h | h
  · have : rank x l < rank x j := by simpa only [rank, he] using rank_lt_earlier_count x h
    omega
  · exact h
  · have : rank x j < rank x l := by simpa only [rank, he] using rank_lt_earlier_count x h
    omega

theorem later_congr {x y : Fin n → ℤ} (i : Fin n) (a : ℤ) (h : ∀ j, i < j → x j = y j) :
    later x i a = later y i a := by
  apply Finset.filter_congr
  intro j _
  by_cases hij : i < j <;> simp [hij, h j]

theorem rank_congr {x y : Fin n → ℤ} (i : Fin n) (h : ∀ j, i ≤ j → x j = y j) :
    rank x i = rank y i := by
  unfold rank
  rw [h i le_rfl, later_congr i (y i) fun j hj => h j hj.le]

theorem rankPeers_congr {x y : Fin n → ℤ} (i : Fin n) (h : ∀ j, i ≤ j → x j = y j) :
    rankPeers x i = rankPeers y i := by
  apply Finset.filter_congr
  intro j _
  by_cases hij : i < j
  · simp [hij, rank_congr i h, rank_congr j (fun l hl => h l (hij.le.trans hl))]
  · simp [hij]

/-- A specialization retaining only terms with the prescribed leading prefix. -/
def prefixMatches (m d : Fin n →₀ ℕ) (b : ℕ) : Prop := ∀ j : Fin n, j.val < b → m j = d j

noncomputable def tailValue (x : Fin n → ℤ) (m : Fin n →₀ ℕ) (b : ℕ) : ℤ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => b ≤ j.val), x j ^ m j

noncomputable def slice (f : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) (x : Fin n → ℤ) (b : ℕ) : ℤ := by
  classical
  exact ∑ m ∈ f.support.filter (fun m => prefixMatches m d b), coeff m f * tailValue x m b

noncomputable def slicePolynomial (f : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) (x : Fin n → ℤ)
    (i : Fin n) : Polynomial ℤ := by
  classical
  exact ∑ m ∈ f.support.filter (fun m => prefixMatches m d i.val),
    Polynomial.monomial (m i) (coeff m f * tailValue x m (i.val+1))

theorem prefix_succ_iff (m d : Fin n →₀ ℕ) (i : Fin n) :
    prefixMatches m d (i.val+1) ↔ prefixMatches m d i.val ∧ m i = d i := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, hi⟩ j hj
    by_cases he : j = i
    · simpa [he] using hi
    · exact h j (by have hne := mt Fin.ext he; omega)

theorem slice_degree_le (f : MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (i : Fin n) :
    (slicePolynomial f (lex.degree f) x i).natDegree ≤ lex.degree f i := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_monomial_le _).trans
  by_contra! h
  have hh := Finset.mem_filter.mp hm
  exact (not_lt_of_ge (lex.le_degree hh.1)) (show lex.degree f ≺[lex] m from
    ⟨i, fun j hj => (hh.2 j hj).symm, h⟩)

theorem slice_top_coeff (f : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) (x : Fin n → ℤ) (i : Fin n) :
    (slicePolynomial f d x i).coeff (d i) = slice f d x (i.val+1) := by
  classical
  unfold slicePolynomial slice
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : prefixMatches m d i.val <;> by_cases hi : m i = d i <;>
    simp [hm, hi, prefix_succ_iff]

theorem tailValue_update (x : Fin n → ℤ) (m : Fin n →₀ ℕ) (i : Fin n) (a : ℤ) :
    tailValue (Function.update x i a) m i.val = a ^ m i * tailValue x m (i.val+1) := by
  classical
  let T := Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val)
  have hi : i ∉ T := by simp [T]
  have hf : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) = insert i T := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]
    omega
  unfold tailValue
  rw [hf, Finset.prod_insert hi, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  rw [Function.update_of_ne hji]

theorem slice_update (f : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) (x : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    slice f d (Function.update x i a) i.val = (slicePolynomial f d x i).eval a := by
  classical
  unfold slice slicePolynomial
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.eval_monomial, tailValue_update, mul_left_comm, mul_comm]

theorem slice_at_ends (f : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) (x : Fin n → ℤ) :
    slice f d x 0 = eval x f ∧ slice f d x n = coeff d f := by
  classical
  constructor
  · simp [slice, prefixMatches, tailValue, eval_eq']
  · have hp (m : Fin n →₀ ℕ) : prefixMatches m d n ↔ m = d :=
      ⟨fun h => Finsupp.ext (fun j => h j j.isLt), fun he j _ => congrArg (fun z : Fin n →₀ ℕ => z j) he⟩
    simp only [slice, tailValue, hp]
    have he : Finset.univ.filter (fun j : Fin n => n ≤ j.val) = ∅ := by
      ext j
      simp [not_le.mpr j.isLt]
    rw [he]
    by_cases hd : d ∈ f.support
    · simp [Finset.filter_eq', hd]
    · simp [Finset.filter_eq', hd, not_mem_support_iff.mp hd]

/-- Select a non-root of maximal frequency in the already specialized suffix. -/
theorem maximal_nonroot (q : Polynomial ℤ) (hq : q ≠ 0) (x : Fin n → ℤ) (i : Fin n) :
    ∃ a : ℤ, q.eval a ≠ 0 ∧ ∀ b, q.eval b ≠ 0 → (later x i b).card ≤ (later x i a).card := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_not_mem_finset q.roots.toFinset
  have hzq : q.eval z ≠ 0 := fun h => hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h))
  let P := fun r : ℕ => ∃ b : ℤ, q.eval b ≠ 0 ∧ (later x i b).card = r
  have bounded (b : ℤ) : (later x i b).card ≤ n := by simpa using (later x i b).card_le_univ
  obtain ⟨a, ha, hcount⟩ := Nat.findGreatest_spec (P := P) (bounded z) ⟨z, hzq, rfl⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hcount]
  by_contra! hl
  exact Nat.findGreatest_is_greatest hl (bounded b) ⟨b, hb, rfl⟩

theorem update_rankPeers_le (q : Polynomial ℤ) (hq : q ≠ 0) (x : Fin n → ℤ) (i : Fin n)
    (a : ℤ) (hmax : ∀ b, q.eval b ≠ 0 → (later x i b).card ≤ (later x i a).card) :
    (rankPeers (Function.update x i a) i).card ≤ q.natDegree := by
  classical
  let y := Function.update x i a
  have he (b : ℤ) : later y i b = later x i b :=
    later_congr i b (fun j hj => Function.update_of_ne hj.ne' _ _)
  have ha : rank y i = (later x i a).card := by simp [rank, he, y]
  have hm (j : Fin n) (hj : j ∈ rankPeers y i) : y j ∈ q.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hq).mpr
    by_contra hbad
    obtain ⟨hij, hr⟩ := (Finset.mem_filter.mp hj).2
    have hlt := rank_lt_earlier_count y hij
    rw [hr, ha, he] at hlt
    exact (not_lt_of_ge (hmax _ hbad)) hlt
  exact (Finset.card_le_card_of_injOn y hm (rankPeers_inj y i)).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q))

/-- The leading exponent bounds the number of later positions at the same occurrence rank.
At the resulting integer assignment the polynomial is nonzero. -/
theorem exists_greedy_evaluation (f : MvPolynomial (Fin n) ℤ) (hf : f ≠ 0) :
    ∃ x : Fin n → ℤ, eval x f ≠ 0 ∧ ∀ i, (rankPeers x i).card ≤ lex.degree f i := by
  classical
  let d := lex.degree f
  let P := fun b : ℕ => ∃ x : Fin n → ℤ, slice f d x b ≠ 0 ∧
    ∀ j : Fin n, b ≤ j.val → (rankPeers x j).card ≤ d j
  have base : P n := by
    refine ⟨0, ?_, fun j h => (not_le_of_gt j.isLt h).elim⟩
    rw [(slice_at_ends f d 0).2]
    exact (MonomialOrder.leadingCoeff_ne_zero_iff (m := lex)).mpr hf
  have step (b : ℕ) (hb : b < n) (ih : P (b+1)) : P b := by
    obtain ⟨x, hx, hpeers⟩ := ih
    let i : Fin n := ⟨b, hb⟩
    let q := slicePolynomial f d x i
    have hq : q ≠ 0 := by
      intro h
      apply hx
      rw [← slice_top_coeff f d x i]
      change q.coeff _ = 0
      simp [h]
    obtain ⟨a, ha, hmax⟩ := maximal_nonroot q hq x i
    refine ⟨Function.update x i a, ?_, ?_⟩
    · exact (slice_update f d x i a).symm ▸ ha
    · intro j hj
      by_cases he : j = i
      · subst j
        exact (update_rankPeers_le q hq x i a hmax).trans (slice_degree_le f x i)
      · have hlt : i < j := lt_of_le_of_ne (show i ≤ j from hj) (Ne.symm he)
        rw [rankPeers_congr j (y := x) fun l hl => Function.update_of_ne (hlt.trans_le hl).ne' _ _]
        exact hpeers j hlt
  obtain ⟨x, hx, hpeers⟩ := Nat.decreasingInduction (motive := fun b _ => P b) step base (Nat.zero_le n)
  exact ⟨x, (slice_at_ends f d x).1 ▸ hx, fun i => hpeers i (Nat.zero_le _)⟩

end MathPapers.Combinatorics.AlonDiagonal
