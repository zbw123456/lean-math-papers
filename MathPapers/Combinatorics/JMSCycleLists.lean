import MathPapers.Combinatorics.JMSCycleGrid

/-! Juvan–Mohar–Škrekovski, Lemma 3.2, via a signed coefficient. -/
namespace MathPapers.Combinatorics.JMSCycleLists
open Finset JMSCyclePolynomial JMSCycleWalk JMSCycleGrid
variable {n : ℕ} {C : Type*}

theorem finite_labels (L : Slot n → Finset C) (room : ∀ i, target n i < (L i).card) :
    ∃ f, (∀ i, f i ∈ L i) ∧ Proper f := by
  classical
  let U := univ.biUnion L
  let e := Fintype.equivFin ↥U
  let label (c : C) : ℤ := if h : c ∈ U then (e ⟨c,h⟩).val else 0
  have inj (i) : Set.InjOn label (L i) := by
    intro x hx y hy eq
    have a : x ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    have b : y ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,hy⟩
    simp only [label,dif_pos a,dif_pos b,Int.ofNat_inj] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  obtain ⟨g,mem,h⟩ := grid (fun i => (L i).image label)
    (fun i => by rw [card_image_of_injOn (inj i)]; exact room i)
  choose f good lab using fun i => mem_image.mp (mem i)
  refine ⟨f,good,?_⟩
  have liftNe {x y} (ne : g x ≠ g y) : f x ≠ f y :=
    fun eq => ne ((lab x).symm.trans ((congrArg label eq).trans (lab y)))
  intro i
  obtain ⟨a,b,c,d,p,q,r⟩ := h i
  exact ⟨liftNe a,liftNe b,liftNe c,liftNe d,liftNe p,liftNe q,liftNe r⟩

def lists (V E H : Site n → Finset C) (p : Slot n) :=
  if p.2 = 0 then V p.1 else if p.2 = 1 then E p.1 else H p.1

theorem sharpened (V E H : Site n → Finset C)
    (v : ∀ i, (if i.val = 0 then 3 else 4) ≤ (V i).card)
    (e : ∀ i, (if i.val = 0 then 5 else 4) ≤ (E i).card)
    (h : ∀ i, 2 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f := by
  have room (p : Slot n) : target n p < (lists V E H p).card := by
    obtain ⟨i,j⟩ := p
    fin_cases j
    · change (if i.val = 0 then 2 else 3) < (V i).card
      have := v i
      split_ifs at * <;> omega
    · change (if i.val = 0 then 4 else 3) < (E i).card
      have := e i
      split_ifs at * <;> omega
    · exact h i
  obtain ⟨f,mem,ok⟩ := finite_labels _ room
  exact ⟨f,fun i => ⟨mem (i,0),mem (i,1),mem (i,2)⟩,ok⟩

theorem lemma_3_2 (V E H : Site n → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (h : ∀ i, 2 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f := by
  exact sharpened V E H (fun i => by have := v i; split <;> omega)
    (fun i => by have := e i; split <;> omega) h

example : (polynomial 0).coeff (target 0) = -1 := by rw [JMSCycleCoefficient.coefficient]; decide
example : (polynomial 1).coeff (target 1) = 1 := by rw [JMSCycleCoefficient.coefficient]; decide

end MathPapers.Combinatorics.JMSCycleLists
