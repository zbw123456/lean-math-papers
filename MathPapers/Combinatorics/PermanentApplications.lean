import MathPapers.Combinatorics.PermanentLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Units

/-! # Additive bases and digraphs from Alon's permanent lemma -/

open MathPapers.Combinatorics.AlonPermanent

namespace MathPapers.Combinatorics.AlonPermanentApplications

variable {p n : ℕ} [Fact p.Prime]

/-- A block for each nonzero field element, and n coordinates within each block. -/
theorem block_index_card (p n : ℕ) [Fact p.Prime] :
    Fintype.card ((ZMod p)ˣ × Fin n) = (p - 1) * n := by
  rw [Fintype.card_prod, Fintype.card_units, ZMod.card, Fintype.card_fin]

def repeatedMatrix (v : ((ZMod p)ˣ × Fin n) → Fin n → ZMod p) :
    Matrix ((ZMod p)ˣ × Fin n) ((ZMod p)ˣ × Fin n) (ZMod p) := fun i j => v j i.2

theorem boolean_sum_as_subset {ι : Type*} [Fintype ι] {F : Type*} [Field F] [DecidableEq F]
    (v x : ι → F) (hx : ∀ i, x i ∈ ({0, 1} : Finset F)) :
    (∑ j, v j * x j) = ∑ j ∈ Finset.univ.filter (fun i => x i = 1), v j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (by simpa using hx j : x j = 0 ∨ x j = 1) with hj | hj <;> simp [hj]

/-- Every target is the sum of a subset of the labeled sequence, including repeated vectors. -/
theorem lemma_8_3 (v : ((ZMod p)ˣ × Fin n) → Fin n → ZMod p)
    (hA : (repeatedMatrix v).permanent ≠ 0) (b : Fin n → ZMod p) :
    ∃ S : Finset ((ZMod p)ˣ × Fin n), ∑ j ∈ S, v j = b := by
  classical
  obtain ⟨x, hx, hav⟩ := lemma_8_1 (repeatedMatrix v) hA
    (fun i => b i.2 + ↑i.1) (fun _ => ({0, 1} : Finset (ZMod p)))
    (fun _ => by simp)
  refine ⟨Finset.univ.filter (fun j => x j = 1), ?_⟩
  funext i
  rw [Finset.sum_apply]
  by_contra hne
  let u : (ZMod p)ˣ := Units.mk0 _ (sub_ne_zero.mpr hne)
  apply hav (u, i)
  change (∑ j, v j i * x j) = b i + ((∑ j ∈ Finset.univ.filter (fun j => x j = 1), v j i) - b i)
  rw [boolean_sum_as_subset (fun j => v j i) x hx, add_sub_cancel]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A spanning subrelation with one outgoing and one incoming edge at each vertex. -/
def HasOneRegularSubgraph (adj : ι → ι → Prop) : Prop :=
  ∃ H : ι → ι → Prop, (∀ i j, H i j → adj i j) ∧
    (∀ i, ∃! j, H i j) ∧ (∀ j, ∃! i, H i j)

omit [Fintype ι] [DecidableEq ι] in
theorem cycle_cover_iff (adj : ι → ι → Prop) :
    HasOneRegularSubgraph adj ↔ ∃ σ : Equiv.Perm ι, ∀ i, adj i (σ i) := by
  classical
  constructor
  · rintro ⟨H, hsub, hout, hin⟩
    choose f hf huniq using hout
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab
        exact (hin (f b)).unique (hab ▸ hf a) (hf b)
      · intro b
        obtain ⟨a, ha, _⟩ := hin b
        exact ⟨a, (huniq a b ha).symm⟩
    exact ⟨Equiv.ofBijective f hbij, fun i => hsub _ _ (hf i)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i j => σ i = j, fun i j h => h ▸ hσ i, ?_, ?_⟩
    · intro i
      exact ⟨σ i, rfl, fun j h => h.symm⟩
    · intro j
      exact ⟨σ.symm j, σ.apply_symm_apply j, fun i hi => σ.injective (hi.trans (σ.apply_symm_apply j).symm)⟩

def adjacencyMatrix (adj : ι → ι → Prop) [DecidableRel adj] : Matrix ι ι ℝ :=
  fun i j => if adj i j then 1 else 0

theorem adjacency_permanent_pos (adj : ι → ι → Prop) [DecidableRel adj]
    (h : HasOneRegularSubgraph adj) : 0 < (adjacencyMatrix adj).permanent := by
  obtain ⟨σ, hσ⟩ := (cycle_cover_iff adj).mp h
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  apply Finset.sum_pos'
  · intro τ _
    simp only [adjacencyMatrix, Matrix.transpose_apply, Fintype.prod_boole]
    split <;> norm_num
  · exact ⟨σ, Finset.mem_univ _, by simp [adjacencyMatrix, Matrix.transpose_apply, hσ]⟩

theorem proposition_8_5 (adj : ι → ι → Prop) [DecidableRel adj] (h : HasOneRegularSubgraph adj)
    (S : ι → Finset ℝ) (hS : ∀ i, (S i).card = 2) :
    ∃ c : ι → ℝ, (∀ i, c i ∈ S i) ∧ ∀ u, (∑ v ∈ Finset.univ.filter (adj u), c v) ≠ 0 := by
  obtain ⟨c, hc, hd⟩ := lemma_8_1 (adjacencyMatrix adj) (adjacency_permanent_pos adj h).ne'
    (fun _ => 0) S hS
  refine ⟨c, hc, fun u => ?_⟩
  simpa [adjacencyMatrix, Finset.sum_filter, ite_mul] using hd u

end MathPapers.Combinatorics.AlonPermanentApplications
