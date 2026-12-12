import MathPapers.Combinatorics.JMSSmallDegree

/-! Local extensions when the three external edges meet at a common vertex
or each pair of opposite external edges meets at a common vertex. -/
namespace MathPapers.Combinatorics.JMSSmallLists
open Finset MvPolynomial JMSCycleTerm JMSCycleWalk JMSCyclePolynomial JMSCycleGrid
  JMSCycleLists JMSSmallDegree JMSSmallPolynomial
variable {n : ℕ} {C : Type*}

theorem labelled (q : Poly n) (g : Slot n →₀ ℕ) (nz : (polynomial n*q).coeff g = -1)
    (deg : (polynomial n*q).totalDegree = g.degree) (L : Slot n → Finset C)
    (room : ∀ i, g i < (L i).card) :
    ∃ (f : Slot n → C) (label : C → ℤ), (∀ i, f i ∈ L i) ∧ Proper f ∧ eval (label ∘ f) q ≠ 0 := by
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
  have pos : (polynomial n*q).coeff g ≠ 0 := by rw [nz]; decide
  obtain ⟨z,mem,ok⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ pos deg
    (fun i => (L i).image label) (fun i => by rw [card_image_of_injOn (inj i)]; exact room i)
  choose f good lab using fun i => mem_image.mp (mem i)
  rw [map_mul,mul_ne_zero_iff] at ok
  have proper := nonzero z ok.1
  have eq : label ∘ f = z := funext lab
  refine ⟨f,label,good,?_,by rw [eq]; exact ok.2⟩
  have liftNe {x y} (ne : z x ≠ z y) : f x ≠ f y :=
    fun h => ne ((lab x).symm.trans ((congrArg label h).trans (lab y)))
  intro i
  obtain ⟨a,b,c,d,p,q',r⟩ := proper i
  exact ⟨liftNe a,liftNe b,liftNe c,liftNe d,liftNe p,liftNe q',liftNe r⟩

theorem limits (g : Slot n →₀ ℕ) (k) (cap : ∀ i, g (i,0) < 4 ∧ g (i,1) < 5 ∧ g (i,2) < k)
    (V E H : Site n → Finset C) (v : ∀ i, 4 ≤ (V i).card)
    (e : ∀ i, 5 ≤ (E i).card) (h : ∀ i, k ≤ (H i).card) :
    ∀ i, g i < (lists V E H i).card := by
  rintro ⟨i,j⟩
  fin_cases j
  · exact lt_of_lt_of_le (cap i).1 (v i)
  · exact lt_of_lt_of_le (cap i).2.1 (e i)
  · exact lt_of_lt_of_le (cap i).2.2 (h i)

theorem triangle (V E H : Site 1 → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (hh : ∀ i, 4 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧
      f (0,2) ≠ f (1,2) ∧ f (0,2) ≠ f (2,2) ∧ f (1,2) ≠ f (2,2) := by
  have cap : ∀ i, JMSSmallTri.target (i,0) < 4 ∧ JMSSmallTri.target (i,1) < 5 ∧
      JMSSmallTri.target (i,2) < 4 := by intro i; fin_cases i <;> decide
  obtain ⟨f,l,mem,ok,more⟩ := labelled _ _ JMSSmallTri.coefficient tri_top _
    (limits _ _ cap V E H v e hh)
  rw [tri] at more
  simp only [h,variableAt,map_mul,map_sub,eval_X,Function.comp_apply,mul_ne_zero_iff,sub_ne_zero] at more
  exact ⟨f,fun i => ⟨mem (i,0),mem (i,1),mem (i,2)⟩,ok,
    fun eq => more.1.1 (congrArg l eq.symm),fun eq => more.1.2 (congrArg l eq.symm),
    fun eq => more.2 (congrArg l eq.symm)⟩

theorem square (V E H : Site 2 → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (hh : ∀ i, 3 ≤ (H i).card) :
    ∃ f, (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧
      f (0,2) ≠ f (2,2) ∧ f (1,2) ≠ f (3,2) := by
  have cap : ∀ i, JMSSmallQuad.target (i,0) < 4 ∧ JMSSmallQuad.target (i,1) < 5 ∧
      JMSSmallQuad.target (i,2) < 3 := by intro i; fin_cases i <;> decide
  obtain ⟨f,l,mem,ok,more⟩ := labelled _ _ JMSSmallQuad.coefficient quad_top _
    (limits _ _ cap V E H v e hh)
  rw [quad] at more
  simp only [h,variableAt,map_mul,map_sub,eval_X,Function.comp_apply,mul_ne_zero_iff,sub_ne_zero] at more
  exact ⟨f,fun i => ⟨mem (i,0),mem (i,1),mem (i,2)⟩,ok,
    fun eq => more.1 (congrArg l eq.symm),fun eq => more.2 (congrArg l eq.symm)⟩

end MathPapers.Combinatorics.JMSSmallLists
