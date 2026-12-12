import MathPapers.Combinatorics.JMSThickCoefficient

/-! The halfedge at position one may be prescribed a singleton list. -/
namespace MathPapers.Combinatorics.JMSThickGrid
open Finset MvPolynomial JMSCyclePolynomial JMSCycleWalk JMSCycleGrid JMSThickCoefficient
variable {n : ℕ} {C : Type*}

theorem goal_degree (n : ℕ) : (goal n).degree = (n+2)*7 := by
  change Finsupp.sum (goal n) (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_prod_type]
  have at_site (i : Site n) : (∑ j : Fin 3, goal n (i,j)) + (if i=JMSThickWalk.one n then 1 else 0) =
      7 + (if i=0 then 1 else 0) := by
    have q : i=JMSThickWalk.one n ↔ i.val = 1 := Fin.ext_iff
    simp only [q]
    simp [Fin.sum_univ_succ,goal]
    split_ifs <;> omega
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => at_site i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at eq
  exact Nat.add_right_cancel eq

theorem top (n : ℕ) : (polynomial n).totalDegree = (goal n).degree := by
  have nz : (polynomial n).coeff (goal n) ≠ 0 := by rw [coefficient]; decide
  apply le_antisymm _ (le_totalDegree (mem_support_iff.mpr nz))
  change _ ≤ (goal n).degree
  rw [goal_degree]
  apply (totalDegree_finset_prod ..).trans
  exact (sum_le_sum (fun i _ => cell_degree i)).trans_eq (by simp [Site])

theorem grid (L : Slot n → Finset ℤ) (room : ∀ i, goal n i < (L i).card) :
    ∃ f, (∀ i, f i ∈ L i) ∧ Proper f := by
  have nz : (polynomial n).coeff (goal n) ≠ 0 := by rw [coefficient]; decide
  obtain ⟨f,mem,h⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ nz (top n) L room
  exact ⟨f,mem,nonzero f h⟩

theorem finite_labels (L : Slot n → Finset C) (room : ∀ i, goal n i < (L i).card) :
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

theorem prescribed (V E H : Site n → Finset C)
    (v : ∀ i, 4 ≤ (V i).card)
    (e : ∀ i, (if i.val = 0 then 5 else 4) ≤ (E i).card)
    (h : ∀ i, (if i.val = 1 then 1 else 2) ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f := by
  have room (p : Slot n) : goal n p < (JMSCycleLists.lists V E H p).card := by
    obtain ⟨i,j⟩ := p
    fin_cases j
    · exact v i
    · change (if i.val = 0 then 4 else 3) < (E i).card
      have := e i
      split_ifs at * <;> omega
    · change (if i.val = 1 then 0 else 1) < (H i).card
      have := h i
      split_ifs at * <;> omega
  obtain ⟨f,mem,ok⟩ := finite_labels _ room
  exact ⟨f,fun i => ⟨mem (i,0),mem (i,1),mem (i,2)⟩,ok⟩

end MathPapers.Combinatorics.JMSThickGrid
