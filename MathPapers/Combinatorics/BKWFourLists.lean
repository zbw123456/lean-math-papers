import MathPapers.Combinatorics.BKWFourGuards
import MathPapers.Combinatorics.CompleteTotalLists
import MathPapers.Combinatorics.BKWTheoremCCounterexamples

/-! A nonzero coefficient at the specified profile suffices for arbitrary
lists on K₄,₄, including four-colour lists on the left shore. -/
namespace MathPapers.Combinatorics.BKWFourLists

open Finset MvPolynomial BKWFourPolynomial BKWFourGuards CompleteTotalLists
open scoped BigOperators

def coreLists {C : Type*} (L : Fin 4 → C) (N : Fin 4 → Fin 4 → C) : Core → C :=
  ![L 0,L 1,L 2,L 3,N 0 0,N 0 1,N 0 2,N 0 3,N 1 0,N 1 1,N 1 2,N 1 3,
    N 2 0,N 2 1,N 2 2,N 2 3,N 3 0,N 3 1,N 3 2,N 3 3]

theorem left_lists {C : Type*} (L : Fin 4 → C) (N : Fin 4 → Fin 4 → C) (i : Fin 4) :
    coreLists L N (left i) = L i := by fin_cases i <;> rfl

theorem edge_lists {C : Type*} (L : Fin 4 → C) (N : Fin 4 → Fin 4 → C) (i j : Fin 4) :
    coreLists L N (edge i j) = N i j := by fin_cases i <;> fin_cases j <;> rfl

theorem sufficient (hc : polynomial.coeff target ≠ 0)
    (L M : Fin 4 → Finset ℕ) (N : Fin 4 → Fin 4 → Finset ℕ)
    (hl : ∀ i, 4 ≤ (L i).card) (hm : ∀ j, 6 ≤ (M j).card) (hn : ∀ i j, 5 ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  let S : Node → Finset ℕ := Sum.elim (coreLists L N) M
  let T (v : Node) := (S v).image Int.ofNat
  have large (v) : target v < (T v).card := by
    rw [target_apply,show (T v).card = (S v).card from card_image_of_injective _ Int.ofNat_injective]
    rcases v with v | j
    · have eq : ∀ i : Core, rank i + 1 = coreLists (fun _ => 4) (fun _ _ => 5) i := by decide
      apply lt_of_lt_of_le (Nat.lt_succ_self (rank v))
      change rank v + 1 ≤ (coreLists L N v).card
      rw [eq]
      fin_cases v <;> first | exact hl _ | exact hn _ _
    · exact lt_of_lt_of_le (by decide : 5 < 6) (hm j)
  have dg : target.degree = 96 := by
    change target.sum (fun _ k => k) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [target_apply]; decide
  have eq := le_antisymm (dg ▸ degree_bound : polynomial.totalDegree ≤ target.degree)
    (le_totalDegree (mem_support_iff.mpr hc))
  obtain ⟨x,hx,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero polynomial target hc eq T large
  let c (v : Node) := (x v).toNat
  have member (v) : c v ∈ S v ∧ (c v : ℤ) = x v := by
    obtain ⟨q,hq,h⟩ := mem_image.mp (hx v)
    dsimp [c]; rw [←h]; exact ⟨hq,rfl⟩
  have distinct {u v} (h : x u ≠ x v) : c u ≠ c v := by
    intro same; exact h ((member u).2.symm.trans ((congrArg Int.ofNat same).trans (member v).2))
  rw [BKWFourPolynomial.eval_eq] at nz
  obtain ⟨part,columns⟩ := mul_ne_zero_iff.mp nz
  have ordered {u v} (h : (u,v) ∈ conflicts) : c (.inl u) ≠ c (.inl v) := by
    apply distinct
    intro same; apply part
    exact List.prod_eq_zero (List.mem_map.mpr ⟨(u,v),h,sub_eq_zero.mpr same⟩)
  have sep {u v} (h : adj u v) : c (.inl u) ≠ c (.inl v) := h.elim ordered (fun hv => (ordered hv).symm)
  have incident (i j : Fin 4) : c (.inr j) ≠ c (.inl (edge i j)) ∧ c (.inr j) ≠ c (.inl (left i)) := by
    obtain ⟨he,hv⟩ := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp columns j (mem_univ _))
    exact ⟨distinct (sub_ne_zero.mp (prod_ne_zero_iff.mp he i (mem_univ _))),
      distinct (sub_ne_zero.mp (prod_ne_zero_iff.mp hv i (mem_univ _)))⟩
  refine ⟨⟨fun i => c (.inl (left i)),fun j => c (.inr j),fun i j => c (.inl (edge i j)),
    fun i => left_lists L N i ▸ (member (.inl (left i))).1,fun j => (member (.inr j)).1,
    fun i j => edge_lists L N i j ▸ (member (.inl (edge i j))).1,fun i j => (incident i j).2.symm,
    fun i j => sep (links.1 i j.succ 0 (Fin.succ_ne_zero _)),fun i j => (incident i j).1.symm,?_,?_⟩⟩
  · intro i j k same
    exact Classical.byContradiction (fun h => sep (links.1 i j.succ k.succ (fun q => h (Fin.succ_injective _ q))) same)
  · intro j i k same
    exact Classical.byContradiction (fun h => sep (links.2 j i k h) same)

end MathPapers.Combinatorics.BKWFourLists
