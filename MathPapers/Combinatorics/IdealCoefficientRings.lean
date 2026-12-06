import MathPapers.Combinatorics.IndependentSetIdeal
import MathPapers.Combinatorics.HypergraphIdeal
import MathPapers.Combinatorics.NullstellensatzFoundations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! # Coefficient rings for Alon's ideal tests in Section 9 -/

open MvPolynomial MathPapers.Combinatorics.AlonGraphIdeals
open MathPapers.Combinatorics.AlonIndependentIdeal MathPapers.Combinatorics.AlonHypergraph

namespace MathPapers.Combinatorics.AlonIdealRings

variable {V I R K : Type*} [CommRing R] [CommRing K]

theorem map_span_range {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : I → A) {f : A} (hf : f ∈ Ideal.span (Set.range g)) :
    φ f ∈ Ideal.span (Set.range (φ ∘ g)) := by
  have h : Ideal.span (Set.range g) ≤ Ideal.comap φ (Ideal.span (Set.range (φ ∘ g))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩
  exact h hf

theorem map_graph [Fintype V] [LinearOrder V] (φ : R →+* K) (G : SimpleGraph V) :
    map φ (graphPolynomial R G) = graphPolynomial K G := by
  simp [graphPolynomial]

/-- Vanishing-grid membership descends across an injective coefficient map when the
mapped generators factor into distinct coordinate roots. Theorem 1.1 keeps the
certificate in the original coefficient ring even when the roots live in an extension. -/
theorem grid_descent {F : Type*} [Field F] [Finite V] (φ : R →+* F) (hi : Function.Injective φ)
    (S : V → Finset F) (hs : ∀ i, (S i).Nonempty) (g : V → MvPolynomial V R)
    (hg : ∀ i, map φ (g i) = ∏ a ∈ S i, (X i - C a))
    (f : MvPolynomial V R) :
    f ∈ Ideal.span (Set.range g) ↔ map φ f ∈ Ideal.span (Set.range ((map φ) ∘ g)) := by
  refine ⟨map_span_range (map φ) g, ?_⟩
  intro hf
  have hm : map φ f ∈ AlonGrid.gridIdeal S := by
    simpa [AlonGrid.gridIdeal, Function.comp_def, hg] using hf
  obtain ⟨h, hh, _⟩ := AlonFoundations.theorem_1_1 φ hi S hs g hg f
    ((AlonGrid.mem_gridIdeal_iff _ _).mp hm)
  change f ∈ Submodule.span _ _
  rw [← Finsupp.range_linearCombination]
  exact ⟨h, hh.symm⟩

/-- Li–Li's characteristic-zero coefficient form, including the complex ideal. -/
theorem theorem_9_1_char_zero [CharZero R] {n k : ℕ} (G : SimpleGraph (Fin n)) :
    NoLargeIndependentSet G k ↔ graphPolynomial R G ∈ Ideal.span
      (Set.range fun b : Fin n → Fin k => graphPolynomial R (partitionGraph b)) := by
  classical
  let φ := Int.castRingHom R
  constructor
  · intro hn
    have h := (theorem_9_1_exact (k := k) G).mp ((noLargeIndependentSet_iff G).mp hn)
    simpa only [Function.comp_def, map_graph] using map_span_range (map φ) _ h
  · intro hm
    apply (independent_iff_vanishes G).mpr
    intro x a hbig
    have specializes (H : SimpleGraph (Fin n)) :
        eval (φ ∘ x) (graphPolynomial R H) = φ (eval x (graphPolynomial ℤ H)) := by
      rw [← map_graph φ H, eval_map, eval₂_comp]
    have hle : Ideal.span (Set.range fun b : Fin n → Fin k => graphPolynomial R (partitionGraph b))
        ≤ RingHom.ker (eval (φ ∘ x)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨b, rfl⟩
      change eval _ _ = 0
      rw [specializes, ← partitionProduct_eq_graphPolynomial]
      have h : partitionProduct b ∈ partitionIdeal n k := Ideal.subset_span ⟨b, rfl⟩
      rw [partitionIdeal_vanishes h x a hbig, map_zero]
    have hz : eval (φ ∘ x) (graphPolynomial R G) = 0 := hle hm
    rw [specializes] at hz
    exact Int.cast_injective (α := R) (hz.trans (map_zero φ).symm)

/-- Refine a labeling by at most k blocks into k nonempty blocks, keeping one
representative per old block and extending the representative set to size k. -/
theorem refine_partition {n k : ℕ} (hkn : k ≤ n) (b : Fin n → Fin k) :
    ∃ q : Fin n → Fin k, Function.Surjective q ∧ ∀ i j, q i = q j → b i = b j := by
  classical
  let S := Finset.univ.image b
  have pick (i : S) : ∃ v, b v = i.val := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp i.property
    exact ⟨v, hv⟩
  choose rep hrep using pick
  let A := Finset.univ.image rep
  have hA : A.card ≤ k := calc
    _ ≤ (Finset.univ : Finset S).card := Finset.card_image_le
    _ = S.card := by simp
    _ ≤ k := by simpa using S.card_le_univ
  obtain ⟨T, hAT, hT⟩ := Finset.exists_superset_card_eq hA (by simpa using hkn)
  let old (v : Fin n) : S := ⟨b v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  let t (v : Fin n) : T := if h : v ∈ T then ⟨v,h⟩ else
    ⟨rep (old v), hAT (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hts : Function.Surjective t := by
    intro w
    exact ⟨w.val, Subtype.ext (by simp [t, w.property])⟩
  have htb (v : Fin n) : b (t v).val = b v := by
    by_cases hv : v ∈ T
    · simp [t,hv]
    · simpa [t,hv,old] using hrep (old v)
  let e := Fintype.equivFinOfCardEq (show Fintype.card T = k by simpa using hT)
  exact ⟨e ∘ t, e.surjective.comp hts, fun i j h =>
    (htb i).symm.trans ((congrArg (fun w : T => b w.val) (e.injective h)).trans (htb j))⟩

/-- The literal generators consisting of exactly k *nonempty* cliques suffice when k ≤ n. -/
theorem theorem_9_1_nonempty_blocks [CharZero R] {n k : ℕ} (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) :
    (¬ ∃ S : Finset (Fin n), S.card = k + 1 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) ↔
      graphPolynomial R G ∈ Ideal.span (Set.range fun q : {b : Fin n → Fin k // Function.Surjective b} =>
        graphPolynomial R (partitionGraph q.val)) := by
  rw [← noLargeIndependentSet_iff, theorem_9_1_char_zero (R := R)]
  apply Iff.of_eq
  congr 1
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨b, rfl⟩
    obtain ⟨q, hs, hq⟩ := refine_partition hkn b
    have hsub : edgePairs (partitionGraph q) ⊆ edgePairs (partitionGraph b) := by
      intro p hp
      obtain ⟨hlt, hne, he⟩ := (mem_edgePairs _ _).mp hp
      exact (mem_edgePairs _ _).mpr ⟨hlt, hne, hq _ _ he⟩
    obtain ⟨w, hw⟩ := Finset.prod_dvd_prod_of_subset _ _
      (fun p : Fin n × Fin n => (X p.1 - X p.2 : MvPolynomial (Fin n) R)) hsub
    change graphPolynomial R (partitionGraph b) = graphPolynomial R (partitionGraph q) * w at hw
    dsimp only
    rw [hw]
    apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨⟨q,hs⟩, rfl⟩
  · exact Ideal.span_mono (by rintro _ ⟨⟨q,_⟩,rfl⟩; exact ⟨q,rfl⟩)

/-- The colorability test over the original coefficient ring. Its roots of unity
are taken in an algebraic closure of its fraction field. -/
theorem theorem_9_3_char_zero [IsDomain R] [CharZero R] [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    ¬ AdmitsColoring G k ↔ graphPolynomial R G ∈
      Ideal.span (Set.range fun i : V => (X i ^ k - 1 : MvPolynomial V R)) := by
  classical
  let F := AlgebraicClosure (FractionRing R)
  let φ : R →+* F := (algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective φ :=
    (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R (FractionRing R))
  have hs : (unityGrid F k).Nonempty := Finset.card_pos.mp ((unityGrid_card F hk).symm ▸ hk)
  have h := grid_descent φ hi (fun _ : V => unityGrid F k) (fun _ => hs)
    (fun i : V => (X i ^ k - 1 : MvPolynomial V R))
    (fun i => by simp [unityGrid_factor F hk]) (graphPolynomial R G)
  exact (theorem_9_3 F G hk).trans (by simpa [Function.comp_def, map_graph] using h.symm)

noncomputable def hyperPolynomialOver (R : Type*) [CommRing R] (H : Finset (Finset V)) :
    MvPolynomial V R := ∏ e ∈ H, ((∑ i ∈ e, X i)^2 - 9)

theorem map_hyperPolynomial (φ : R →+* K) (H : Finset (Finset V)) :
    map φ (hyperPolynomialOver R H) = hyperPolynomialOver K H := by
  simp [hyperPolynomialOver]

/-- The hypergraph certificate can be chosen integral. Its specialization to every
characteristic-zero coefficient ring retains the two-colorability criterion. -/
theorem proposition_9_5_char_zero [Finite V] [CharZero R] (H : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = 3) :
    ¬ TwoColorable H ↔ hyperPolynomialOver R H ∈
      Ideal.span (Set.range fun i : V => (X i ^ 2 - 1 : MvPolynomial V R)) := by
  classical
  let ψ := Int.castRingHom ℚ
  let φ := Int.castRingHom R
  let g (i : V) := (X i ^ 2 - 1 : MvPolynomial V ℤ)
  have factor (i : V) : map ψ (g i) = ∏ a ∈ ({-1,1} : Finset ℚ), (X i - C a) := by
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton]
    simp only [g, map_sub, map_pow, map_X, map_one, map_neg]
    ring
  have hdesc := grid_descent ψ Int.cast_injective (fun _ : V => ({-1,1} : Finset ℚ))
    (fun _ => by simp) g factor (hyperPolynomialOver ℤ H)
  constructor
  · intro hn
    have hq := (proposition_9_5 H h).mp hn
    have hz := hdesc.mpr (by simpa [Function.comp_def, g, map_hyperPolynomial, hyperPolynomial,
        hyperPolynomialOver] using hq)
    simpa [map_hyperPolynomial, g, Function.comp_def] using map_span_range (map φ) g hz
  · rintro hm ⟨c, hc⟩
    let x (v : V) : ℤ := if c v then 1 else -1
    have hx (v : V) : x v ^ 2 - 1 = 0 := by cases hcv : c v <;> norm_num [x, hcv]
    have hle : Ideal.span (Set.range fun i : V => (X i ^ 2 - 1 : MvPolynomial V R))
        ≤ RingHom.ker (eval (φ ∘ x)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change eval _ _ = 0
      simpa [Function.comp_def] using congrArg φ (hx i)
    have h₁ : eval (φ ∘ x) (hyperPolynomialOver R H) = 0 := hle hm
    rw [← map_hyperPolynomial φ, eval_map, ← eval₂_comp] at h₁
    have hz := Int.cast_injective (α := R) (h₁.trans (map_zero φ).symm)
    have h₂ : eval (ψ ∘ x) (hyperPolynomialOver ℚ H) = 0 := by
      rw [← map_hyperPolynomial ψ, eval_map, ← eval₂_comp, hz, map_zero]
    have he : ψ ∘ x = fun v => signColor (c v) := by
      funext v
      cases hcv : c v <;> simp [x, ψ, hcv, signColor]
    rw [he] at h₂
    exact (eval_hyperPolynomial H h c).mpr hc h₂

end MathPapers.Combinatorics.AlonIdealRings
