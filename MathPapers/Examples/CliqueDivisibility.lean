import MathPapers.Combinatorics.CliqueDivisibility

open MathPapers.Combinatorics.AlonClique MathPapers.Combinatorics.AlonGraph MvPolynomial

namespace MathPapers.Examples.CliqueDivisibility

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem zero_order (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    hitCount (G.cliqueFinset 0) U = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro T hT
  have ht := SimpleGraph.isNClique_zero.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
  simp [ht]

theorem no_cliques {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.CliqueFree d)
    (U : Finset V) : hitCount (G.cliqueFinset d) U = 0 := by
  simp [hitCount, SimpleGraph.cliqueFinset_eq_empty_iff.mpr hd]

theorem oversized_order (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : Fintype.card V < d)
    (U : Finset V) : hitCount (G.cliqueFinset d) U = 0 := by
  apply no_cliques
  intro T hT
  exact (Nat.not_le_of_lt hd) (hT.card_eq ▸ T.card_le_univ)

theorem empty_vertices (p d : ℕ) : ¬ d * (p - 1) < Fintype.card (Fin 0) := by simp

theorem order_one (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    hitCount (G.cliqueFinset 1) U = U.card := by
  have hs : ((G.cliqueFinset 1).filter fun T => ¬ Disjoint T U) =
      U.image (fun v => ({v} : Finset V)) := by
    ext T
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_one,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨v, rfl⟩, h⟩
      exact ⟨v, by simpa using h, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, by simpa using hv⟩
  rw [hitCount, hs, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Two selected endpoints of one edge still contribute only one hit over the integers. -/
theorem inclusion_exclusion_overlap :
    eval (edgePoint ℤ ({0, 1} : Finset (Fin 2)))
      (inclusionPolynomial ℤ ((⊤ : SimpleGraph (Fin 2)).cliqueFinset 2)) = 1 := by
  rw [inclusionPolynomial_eval]
  decide

theorem characteristic_two :
    hitCount ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 2) {0} = 2 := by decide

theorem odd_prime_first_admissible_size :
    hitCount ((⊤ : SimpleGraph (Fin 5)).cliqueFinset 2) {0, 1, 2} = 9 ∧
      eval (edgePoint (ZMod 3) ({0, 1, 2} : Finset (Fin 5)))
        (cliquePolynomial 3 ((⊤ : SimpleGraph (Fin 5)).cliqueFinset 2)) ≠ 0 := by
  rw [cliquePolynomial_eval_ne_zero_iff]
  decide

/-- The d-cliques in a disjoint union of m copies of K_d are exactly its blocks (d > 0). -/
def blockGraph (m d : ℕ) : SimpleGraph (Fin m × Fin d) :=
  SimpleGraph.fromRel (fun x y => x.1 = y.1)

def block {m : ℕ} (d : ℕ) (i : Fin m) : Finset (Fin m × Fin d) :=
  ({i} : Finset (Fin m)) ×ˢ Finset.univ

theorem block_cliques {m d : ℕ} (hd : 0 < d) (T : Finset (Fin m × Fin d)) :
    (blockGraph m d).IsNClique d T ↔ ∃ i, T = block d i := by
  constructor
  · intro hT
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by rwa [hT.card_eq])
    refine ⟨x.1, Finset.eq_of_subset_of_card_le ?_ (by simp [block, hT.card_eq])⟩
    intro y hy
    have he : y.1 = x.1 := by
      by_cases hxy : y = x
      · simp [hxy]
      · have ha := (hT.isClique hy hx hxy)
        exact ha.2.elim id Eq.symm
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he, Finset.mem_univ _⟩
  · rintro ⟨i, rfl⟩
    refine ⟨?_, by simp [block]⟩
    intro x hx y hy hxy
    have hx' : x.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have hy' : y.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    exact ⟨hxy, Or.inl (hx'.trans hy'.symm)⟩

/-- At |V| = d(p−1) the conclusion can fail for every prime and every positive d. -/
theorem strict_threshold {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    Fintype.card (Fin (p - 1) × Fin d) = d * (p - 1) ∧
      ∀ U : Finset (Fin (p - 1) × Fin d), U.Nonempty →
        (by classical exact ¬ p ∣ hitCount ((blockGraph (p - 1) d).cliqueFinset d) U) := by
  classical
  refine ⟨by simp [Nat.mul_comm], ?_⟩
  rintro U ⟨x, hx⟩
  let H := (blockGraph (p - 1) d).cliqueFinset d
  have hpos : 0 < hitCount H U := by
    apply Finset.card_pos.mpr
    refine ⟨block d x.1, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ((block_cliques hd _).mpr ⟨_, rfl⟩), Finset.not_disjoint_iff.mpr ⟨x, by simp [block], hx⟩⟩⟩
  have hsub : H ⊆ Finset.univ.image (block d) := by
    intro T hT
    obtain ⟨i, rfl⟩ := (block_cliques hd T).mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hle : hitCount H U ≤ p - 1 := calc
    _ ≤ H.card := Finset.card_filter_le _ _
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp
  exact fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hpos h)) (by have := hp.pos; omega)

end MathPapers.Examples.CliqueDivisibility
