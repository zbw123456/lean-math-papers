import MathPapers.Combinatorics.AlonTarsi

/-! CGMN, Theorem 9 (preprint v1, §4).  A subset of the labelled edges records
exactly the directions reversed from the arbitrary reference orientation. -/

namespace MathPapers.Combinatorics.CGMNOrientationParity

open Finset MvPolynomial
open MathPapers.Combinatorics.AlonTarsi

variable {V E : Type*} [Fintype E] [DecidableEq E]

noncomputable def score (D : Orientation V E) (S : Finset E) : V →₀ ℕ :=
  exponentVector D.head S + exponentVector D.tail Sᶜ

def flippedTail (D : Orientation V E) (S : Finset E) (e : E) : V :=
  if e ∈ S then D.head e else D.tail e

theorem score_eq_outdegree [DecidableEq V] (D : Orientation V E) (S : Finset E) (v : V) :
    score D S v = endpointCount (flippedTail D S) univ v := by
  classical
  have split := Finset.sum_add_sum_compl S
    (fun e => Finsupp.single (flippedTail D S e) (1 : ℕ))
  rw [← exponentVector_apply]
  have eq : score D S = exponentVector (flippedTail D S) univ := by
    unfold score exponentVector
    rw [← split]
    congr 1
    · exact sum_congr rfl fun e he => by simp [flippedTail,he]
    · exact sum_congr rfl fun e he => by simp [flippedTail,mem_compl.mp he]
  exact DFunLike.congr_fun eq v

theorem score_degree (D : Orientation V E) (S : Finset E) :
    (score D S).degree = Fintype.card E := by
  simp [score,Finsupp.degree_add,exponentVector_degree]

noncomputable def fiber (D : Orientation V E) (ρ : V →₀ ℕ) : Finset (Finset E) := by
  classical exact univ.filter (fun S => score D S = ρ)

noncomputable def even (D : Orientation V E) (ρ : V →₀ ℕ) : ℕ :=
  ((fiber D ρ).filter fun S => Even S.card).card

noncomputable def odd (D : Orientation V E) (ρ : V →₀ ℕ) : ℕ :=
  ((fiber D ρ).filter fun S => Odd S.card).card

theorem coefficient (D : Orientation V E) (ρ : V →₀ ℕ) :
    coeff ρ (orientationPolynomial D) = (even D ρ : ℤ) - odd D ρ := by
  classical
  rw [orientation_expansion,coeff_sum]
  calc
    _ = ∑ S ∈ fiber D ρ, (-1 : ℤ) ^ S.card := by
      simp only [coeff_monomial,fiber,sum_filter,score]
    _ = _ := by
      rw [even,odd,natCast_card_filter,natCast_card_filter,← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      by_cases h : Even S.card
      · simp [h.neg_one_pow,h,← Nat.not_even_iff_odd]
      · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow,h,← Nat.not_even_iff_odd]

theorem integer_lists [Fintype V] (D : Orientation V E) (ρ : V →₀ ℕ)
    (difference : even D ρ ≠ odd D ρ) (L : V → Finset ℤ)
    (size : ∀ v, ρ v < (L v).card) :
    ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ ∀ u v, (underlying D).Adj u v → c u ≠ c v := by
  classical
  have nonzero : coeff ρ (orientationPolynomial D) ≠ 0 := by
    rw [coefficient,sub_ne_zero]
    exact_mod_cast difference
  have existsFlip : (fiber D ρ).Nonempty := by
    by_contra! h
    exact difference (by simp [even,odd,Finset.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨S,hS⟩ := existsFlip
  have same := (mem_filter.mp hS).2
  change score D S = ρ at same
  have degree := score_degree D S
  rw [same] at degree
  have top : (orientationPolynomial D).totalDegree = ρ.degree :=
    le_antisymm ((orientation_degree_le D).trans degree.ge) (le_totalDegree (mem_support_iff.mpr nonzero))
  obtain ⟨c,lists,proper⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ nonzero top L size
  exact ⟨c,lists,(eval_ne_zero_iff D c).mp proper⟩

/-- Lists in an arbitrary color type, including an empty palette on an empty graph. -/
theorem theorem_9 [Fintype V] {Color : Type*} (D : Orientation V E) (ρ : V →₀ ℕ)
    (difference : even D ρ ≠ odd D ρ) (L : V → Finset Color)
    (size : ∀ v, ρ v < (L v).card) :
    ∃ c : V → Color, (∀ v, c v ∈ L v) ∧ ∀ u v, (underlying D).Adj u v → c u ≠ c v := by
  classical
  let pool := univ.biUnion L
  let encode : pool ↪ ℤ :=
    ⟨fun x => ((Fintype.equivFin pool x).val : ℤ), fun x y h =>
      (Fintype.equivFin pool).injective (Fin.ext (Int.ofNat.inj h))⟩
  let includeColor (v : V) : L v ↪ pool :=
    ⟨fun x => ⟨x.val,mem_biUnion.mpr ⟨v,mem_univ _,x.property⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : pool => z.val) h)⟩
  let lists (v : V) := (univ : Finset (L v)).map ((includeColor v).trans encode)
  have bound (v : V) : ρ v < (lists v).card := by simpa [lists] using size v
  obtain ⟨c,hc,proper⟩ := integer_lists D ρ difference lists bound
  have pre (v : V) : ∃ x : L v, encode (includeColor v x) = c v := by
    obtain ⟨x,_,e⟩ := mem_map.mp (hc v)
    exact ⟨x,e⟩
  choose x eq using pre
  refine ⟨fun v => (x v).val,fun v => (x v).property,?_⟩
  intro u v edge same
  apply proper u v edge
  rw [← eq u,← eq v]
  exact congrArg encode (Subtype.ext same)

end MathPapers.Combinatorics.CGMNOrientationParity
