import MathPapers.Combinatorics.CGMNParity

/-! Häggkvist–Janssen, Lemma 2.2 (1997, p. 299). The alternating count is
zero unless the outdegrees are precisely the integers from zero to n-1. -/
namespace MathPapers.Combinatorics.CGMNSingleClique

open Finset CGMNTournament CGMNParity

def oneClique (n : ℕ) : ∀ _ : Fin 1, Fin n ↪ Fin n := fun _ => Function.Embedding.refl _

theorem one_degree (n : ℕ) (d : Family (fun _ : Fin 1 => n)) (x : Fin n) :
    totalDegree (oneClique n) d x = degree (d 0) x := by
  simp [totalDegree,oneClique,profile,Fin.sum_univ_one]

theorem rank_values (n : ℕ) (ρ : Fin n → ℕ) :
    univ.image ρ = range n ↔ ∃ p : Equiv.Perm (Fin n), ∀ x, ρ x = (p x).val := by
  classical
  constructor
  · intro eq
    have lt (x) : ρ x < n := mem_range.mp (eq ▸ mem_image_of_mem ρ (mem_univ x))
    let f : Fin n → Fin n := fun x => ⟨ρ x,lt x⟩
    have onto : Function.Surjective f := by
      intro q
      obtain ⟨x,_,e⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr q.isLt)
      exact ⟨x,Fin.ext e⟩
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩,fun _ => rfl⟩
  · rintro ⟨p,hp⟩
    ext v
    simp only [mem_image,mem_univ,true_and,mem_range]
    refine ⟨?_,fun h => ⟨p.symm ⟨v,h⟩,by simp [hp]⟩⟩
    rintro ⟨x,rfl⟩
    exact hp x ▸ (p x).isLt

theorem unique_ranked (n : ℕ) (ρ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (hp : ∀ x, ρ x = (p x).val) :
    ∃! d : Family (fun _ : Fin 1 => n), totalDegree (oneClique n) d = ρ := by
  refine ⟨fun _ => ofOrder p,funext (fun x => (one_degree _ _ _).trans ((degree_ofOrder p x).trans (hp x).symm)),?_⟩
  intro d h
  funext i
  have zero := Subsingleton.elim i (0 : Fin 1)
  subst i
  exact ordered_unique _ p fun x => (one_degree n d x).symm.trans ((congrFun h x).trans (hp x))

theorem ranked_transitive (n : ℕ) (ρ : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (hp : ∀ x, ρ x = (p x).val) :
    ∃! d : Family (fun _ : Fin 1 => n), totalDegree (oneClique n) d = ρ ∧ transitive d := by
  have valid : totalDegree (oneClique n) (fun _ => ofOrder p) = ρ := by
    funext x
    exact (one_degree _ _ _).trans ((degree_ofOrder p x).trans (hp x).symm)
  obtain ⟨_,_,only⟩ := unique_ranked n ρ p hp
  exact ⟨_,⟨valid,fun _ => ⟨p,fun _ _ => rfl⟩⟩,fun f h => (only f h.1).trans (only _ valid).symm⟩

theorem all_bad (n : ℕ) (ρ : Fin n → ℕ) (nonrank : univ.image ρ ≠ range n) (par : ℕ) :
    nontransitive (oneClique n) ρ par = orientations (oneClique n) ρ par := by
  ext d
  rw [mem_nontransitive,mem_orientations]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro ht
  obtain ⟨p,hp⟩ := ht 0
  have eq : d 0 = ofOrder p := Draw.ext (funext fun x => funext (hp x))
  apply nonrank
  apply (rank_values n ρ).2
  refine ⟨p,fun x => (congrFun h.1 x).symm.trans ?_⟩
  rw [one_degree,eq,degree_ofOrder]

theorem lemma_2_2 (n : ℕ) (ρ : Fin n → ℕ) :
    |((orientations (oneClique n) ρ 0).card : ℤ) - (orientations (oneClique n) ρ 1).card| =
      if univ.image ρ = range n then 1 else 0 := by
  split
  next h =>
    obtain ⟨p,hp⟩ := (rank_values n ρ).1 h
    exact corollary_unique _ _ (ranked_transitive n ρ p hp)
  next h =>
    rw [← all_bad _ _ h 0,← all_bad _ _ h 1,lemma_10]
    simp

end MathPapers.Combinatorics.CGMNSingleClique
