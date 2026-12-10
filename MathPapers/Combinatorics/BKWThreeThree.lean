import MathPapers.Combinatorics.BKWThreeThreeCertificate
import MathPapers.Combinatorics.CompleteTotalLists
import MathPapers.Combinatorics.BKWTheoremCCounterexamples

/-! A local special case of the mixed budgets in BKW Conjecture C for
the balanced complete bipartite graph K₃,₃. All fifteen lists are arbitrary. -/
namespace MathPapers.Combinatorics.BKWThreeThree

open Finset MvPolynomial BKWThreeThreeCertificate CompleteTotalLists
open scoped BigOperators

def leftSlot : Fin 3 → Fin 15 := ![3,7,11]
def rightSlot : Fin 3 → Fin 15 := ![12,13,14]
def edgeSlot : Fin 3 → Fin 3 → Fin 15 := ![![0,1,2],![4,5,6],![8,9,10]]

def slots {C : Type*} (L M : Fin 3 → C) (N : Fin 3 → Fin 3 → C) : Fin 15 → C :=
  ![N 0 0,N 0 1,N 0 2,L 0,N 1 0,N 1 1,N 1 2,L 1,N 2 0,N 2 1,N 2 2,L 2,M 0,M 1,M 2]

theorem slots_left {C : Type*} (L M : Fin 3 → C) (N : Fin 3 → Fin 3 → C) (i : Fin 3) :
    slots L M N (leftSlot i) = L i := by fin_cases i <;> rfl

theorem slots_right {C : Type*} (L M : Fin 3 → C) (N : Fin 3 → Fin 3 → C) (i : Fin 3) :
    slots L M N (rightSlot i) = M i := by fin_cases i <;> rfl

theorem slots_edge {C : Type*} (L M : Fin 3 → C) (N : Fin 3 → Fin 3 → C) (i j : Fin 3) :
    slots L M N (edgeSlot i j) = N i j := by fin_cases i <;> fin_cases j <;> rfl

def Clash (u v : Fin 15) : Prop := (u,v) ∈ conflicts ∨ (v,u) ∈ conflicts
instance (u v : Fin 15) : Decidable (Clash u v) := inferInstanceAs (Decidable (_ ∨ _))

theorem all_conflicts :
    (∀ i j, Clash (leftSlot i) (rightSlot j)) ∧
    (∀ i j, Clash (edgeSlot i j) (leftSlot i) ∧ Clash (edgeSlot i j) (rightSlot j)) ∧
    (∀ i j k, j ≠ k → Clash (edgeSlot i j) (edgeSlot i k) ∧ Clash (edgeSlot j i) (edgeSlot k i)) := by
  decide

theorem choose_slots (S : Fin 15 → Finset ℕ) (large : ∀ i, degreeAt i < (S i).card) :
    ∃ c : Fin 15 → ℕ, (∀ i, c i ∈ S i) ∧ ∀ u v, Clash u v → c u ≠ c v := by
  let T (i : Fin 15) : Finset ℤ := (S i).image Int.ofNat
  have coeff : polynomial.coeff target ≠ 0 := by rw [key_coefficient]; decide
  have deg : target.degree = 45 := by
    change target.sum (fun _ k => k) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [target_apply]
    decide
  have eq : polynomial.totalDegree = target.degree :=
    le_antisymm (deg ▸ degree_bound) (le_totalDegree (mem_support_iff.mpr coeff))
  have card (i) : target i < (T i).card := by
    rw [target_apply,show (T i).card = (S i).card from card_image_of_injective _ Int.ofNat_injective]
    exact large i
  obtain ⟨x,hx,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero polynomial target coeff eq T card
  obtain valid : ∀ i, (x i).toNat ∈ S i ∧ (↑(x i).toNat : ℤ) = x i := by
    intro i
    obtain ⟨k,hk,h⟩ := mem_image.mp (hx i)
    rw [← h]
    exact ⟨hk,rfl⟩
  have sep {a b} (h : (a,b) ∈ conflicts) : x a ≠ x b := by
    intro same
    apply nz
    rw [BKWThreeThreeCertificate.eval_eq]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨(a,b),h,sub_eq_zero.mpr same⟩)
  refine ⟨fun i => (x i).toNat,fun i => (valid i).1,fun u v h same => ?_⟩
  have eqx : x u = x v := (valid u).2.symm.trans ((congrArg Int.ofNat same).trans (valid v).2)
  exact h.elim (fun h => sep h eqx) (fun h => sep h eqx.symm)

theorem local_lists (L M : Fin 3 → Finset ℕ) (N : Fin 3 → Fin 3 → Finset ℕ)
    (room : ∀ i, degreeAt i < (slots L M N i).card) : Nonempty (Coloring L M N) := by
  obtain ⟨c,mem,sep⟩ := choose_slots _ room
  have h := all_conflicts
  refine ⟨⟨fun i => c (leftSlot i),fun j => c (rightSlot j),fun i j => c (edgeSlot i j),
    fun i => slots_left L M N i ▸ mem _, fun j => slots_right L M N j ▸ mem _,
    fun i j => slots_edge L M N i j ▸ mem _, fun i j => sep _ _ (h.1 i j),
    fun i j => sep _ _ (h.2.1 i j).1,fun i j => sep _ _ (h.2.1 i j).2,?_,?_⟩⟩
  · intro i j k same
    exact Classical.byContradiction (fun ne => sep _ _ (h.2.2 i j k ne).1 same)
  · intro i j k same
    exact Classical.byContradiction (fun ne => sep _ _ (h.2.2 i j k ne).2 same)

theorem five_four (L M : Fin 3 → Finset ℕ) (N : Fin 3 → Fin 3 → Finset ℕ)
    (hl : ∀ i, 5 ≤ (L i).card) (hm : ∀ j, 5 ≤ (M j).card) (hn : ∀ i j, 4 ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  apply local_lists
  intro i
  have cap : ∀ i, degreeAt i < slots (fun _ => 5) (fun _ => 5) (fun _ _ => 4) i := by decide
  apply lt_of_lt_of_le (cap i)
  fin_cases i <;> first | exact hl _ | exact hm _ | exact hn _ _

theorem conjecture_C_three_three :
    BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 3 3) 5 4 := by
  intro V E hv he
  obtain ⟨w⟩ := five_four _ _ _ (fun i => hv (BKWCompleteBipartite.left 3 i))
    (fun j => hv (BKWCompleteBipartite.right 3 j)) (fun i j => he (BKWCompleteBipartite.edge i j))
  exact to_totalLegal V E w

/-- Lowering either common budget by one can fail, with the other budget fixed. -/
theorem sharp_budgets :
    ¬ BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 3 3) 4 4 ∧
    ¬ BKWSectionSevenQuestions.mixedChoosable (BKWCompleteBipartite.graph 3 3) 5 3 := by
  constructor
  · have h := BKWTheoremCCounterexamples.uniform_failure 3 (by decide)
    rwa [BKWCompleteBipartite.maximum] at h
  · obtain ⟨_,deg,_,_,_,bad⟩ := BKWTheoremCCounterexamples.fixed_constant_witness 2
    rw [deg] at bad
    exact bad

example : (degreeAt (leftSlot 0),degreeAt (leftSlot 1),degreeAt (leftSlot 2)) = (2,3,4) ∧
    (∀ i, degreeAt (rightSlot i) = 4) ∧
    (∀ i j, degreeAt (edgeSlot i j) = if i = j then 2 else 3) := by decide

end MathPapers.Combinatorics.BKWThreeThree
