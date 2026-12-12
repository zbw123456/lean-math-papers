import MathPapers.Combinatorics.JMSPatternCases

/-! The size budget at a spoke is one plus the number of spokes with that outer endpoint. -/
namespace MathPapers.Combinatorics.JMSPatternBudget
open JMSRingShortest JMSPatternCases JMSCycleWalk JMSCyclePolynomial JMSCycleGrid Finset
variable {k n : ℕ} {C : Type*}

def groupAt (z : Circ k → Fin n) (i : Circ k) := univ.filter (fun j => z j = z i)

def Budget (z : Circ k → Fin n) (H : Circ k → Finset C) :=
  ∀ i, (groupAt z i).card + 1 ≤ (H i).card

def Solution (z : Circ k → Fin n) (V E H : Circ k → Finset C) :=
  ∃ f : Slot (k+1) → C, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧
    ∀ i j, i ≠ j → z i = z j → f (i,2) ≠ f (j,2)

variable {z : Circ k → Fin n} {H : Circ k → Finset C}

theorem two (h : Budget z H) (i) : 2 ≤ (H i).card :=
  (Nat.succ_le_succ (card_pos.mpr ⟨i,by simp [groupAt]⟩)).trans (h i)

theorem three (h : Budget z H) {i j} (ne : i ≠ j) (same : z i = z j) : 3 ≤ (H i).card := by
  have sub : ({i,j} : Finset _) ⊆ groupAt z i := by simp [insert_subset_iff,groupAt,same]
  have le := card_le_card sub
  simp [ne] at le
  have := h i
  omega

theorem four {z : Circ 0 → Fin n} {H : Circ 0 → Finset C}
    (h : Budget z H) (all : ∀ i j, z i = z j) (i) : 4 ≤ (H i).card := by
  have eq : groupAt z i = univ := filter_true_of_mem fun j _ => all j i
  have le := h i
  rw [eq,card_univ,Fintype.card_fin] at le
  exact le

theorem plain {V E : Circ k → Finset C} (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card)
    (h : Budget z H) (unique : Function.Injective z) : Solution z V E H := by
  obtain ⟨f,mem,ok⟩ := JMSCycleLists.lemma_3_2 (n := k+1) V E H v e (two h)
  exact ⟨f,mem,ok,fun _ _ ne eq => (ne (unique eq)).elim⟩

theorem single {V E : Circ k → Finset C} (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card)
    (h : Budget z H) (one : Single z) : Solution z V E H := by
  obtain ⟨a,b,ne,eq,rest⟩ := one
  obtain ⟨f,mem,ok,d⟩ := JMSThickLists.lemma_3_3 (n := k+1) V E H ne v e
    (three h ne eq) (three h ne.symm eq.symm) (two h)
  refine ⟨f,mem,ok,fun i j n e => ?_⟩
  rcases rest i j n e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d
  · exact d.symm

end MathPapers.Combinatorics.JMSPatternBudget
