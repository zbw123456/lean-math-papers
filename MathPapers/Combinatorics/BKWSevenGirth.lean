import MathPapers.Combinatorics.BKWSevenEuler

/-! Girth via the binary cycle space of the labelled multigraph. Its minimal
nonempty supports are the graphic-matroid circuits. Parallel rows are distinct. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenGirth
open Finset Matrix BKWCut BKWSevenState BKWSevenEuler BKWSevenIncidence
variable {n m f : ℕ}

def flag {E : Type*} [DecidableEq E] (B : Finset E) (e : E) : K := if e ∈ B then 1 else 0

def girthAtLeast (G : Multi n m) (g : ℕ) := ∀ B : Finset (Fin m), B.Nonempty →
    (inc G.first.get G.second.get).mulVec (flag B) = 0 → g ≤ B.card

theorem binary (x : K) : x=0 ∨ x=1 := (by decide : ∀ i : ZMod 2, i=0 ∨ i=1) x

theorem dense_cycle (G : Multi n m) (A : Finset (Fin m)) (dense : (support G A).card < A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ (inc G.first.get G.second.get).mulVec (flag B)=0 := by
  classical
  let I := inc G.first.get G.second.get
  let J : Matrix ↥(support G A) ↥A K := fun x e => I x.val e.val
  have fail : ¬Function.Injective J.mulVecLin := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi,Fintype.card_coe] at le
    omega
  have existsZ : ∃ z, J.mulVecLin z=0 ∧ z≠0 := by
    by_contra! h
    exact fail (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
  obtain ⟨z,hz,nz⟩ := existsZ
  let w (e : Fin m) : K := if h : e ∈ A then z ⟨e,h⟩ else 0
  let B := A.filter fun e => w e ≠ 0
  have eq (e) : flag B e=w e := by
    by_cases h : e ∈ A
    · rcases binary (w e) with y|y <;> simp [flag,B,h,y]
    · simp [flag,B,h,w]
  refine ⟨B,filter_subset ..,?_,?_⟩
  · by_contra no
    apply nz
    funext e
    by_contra y
    exact no ⟨e.val,mem_filter.mpr ⟨e.property,by simpa [w,e.property] using y⟩⟩
  · funext x
    change (∑ e, I x e * flag B e)=0
    simp only [eq]
    have restrict : (∑ e ∈ A, I x e*w e) = ∑ e, I x e*w e := by
      exact sum_subset (subset_univ _) (fun e _ h => by simp [w,h])
    rw [←restrict, ←sum_coe_sort (f := fun e => I x e*w e)]
    by_cases hx : x ∈ support G A
    · simpa [J,Matrix.mulVec, dotProduct,w] using congrFun hz ⟨x,hx⟩
    · apply sum_eq_zero
      intro e _
      have no : ¬incident G x e.val := fun h => hx (ends_support G e.property h)
      have a : G.first.get e.val ≠ x := fun h => no (Or.inl h.symm)
      have b : G.second.get e.val ≠ x := fun h => no (Or.inr h.symm)
      simp [I,inc,a,b]

def boundary {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) (x : faces M A) : Finset (Fin m) :=
  by classical exact univ.filter fun e => ¬((face M A (M.left e)=x) ↔ (face M A (M.right e)=x))

theorem boundary_sub {G : Multi n m} {χ} (M : CellMap G f χ) (A) (x : faces M A) : boundary M A x ⊆ A := by
  classical
  intro e he
  by_contra no
  have eq : face M A (M.left e)=face M A (M.right e) := Quot.sound ⟨⟨e,mem_compl.mpr no⟩,rfl,rfl⟩
  exact (mem_filter.mp he).2 (by rw [eq])

local instance {G : Multi n m} {χ} {M : CellMap G f χ} {A} : DecidableEq (faces M A) := Classical.decEq _

theorem facial_gradient {G : Multi n m} {χ} (M : CellMap G f χ) (A) (x : faces M A) :
    flag (boundary M A x) = grad M.left M.right (fun i => flag {x} (face M A i)) := by
  classical
  funext e
  by_cases a : face M A (M.left e)=x <;> by_cases b : face M A (M.right e)=x <;>
    simp [boundary,flag,grad,a,b]

theorem boundary_cycle {G : Multi n m} {χ} (M : CellMap G f χ) (A) (x : faces M A) :
    (inc G.first.get G.second.get).mulVec (flag (boundary M A x))=0 := by
  have closed := congrArg Matrix.transpose M.closed
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at closed
  classical
  rw [facial_gradient,←trans_gradient,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,closed,Matrix.zero_mulVec]

theorem boundary_nonempty {G : Multi n m} {χ} (M : CellMap G f χ) (A) (x y : faces M A) (ne : x≠y) :
    (boundary M A x).Nonempty := by
  classical
  letI := M.dualConnected
  by_contra no
  have empty := not_nonempty_iff_eq_empty.mp no
  have eq := facial_gradient M A x
  rw [empty] at eq
  have zero : grad M.left M.right (fun i => flag {x} (face M A i))=0 := by rw [←eq]; funext i; simp [flag]
  obtain ⟨i,rfl⟩ := Quot.exists_rep x
  obtain ⟨j,rfl⟩ := Quot.exists_rep y
  have diff : face M A j ≠ face M A i := Ne.symm ne
  have c := const_of_grad _ zero i j
  change flag {face M A i} (face M A i) = flag {face M A i} (face M A j) at c
  simp [flag,diff] at c

theorem boundary_sum {G : Multi n m} {χ} (M : CellMap G f χ) (A) [Fintype (faces M A)] :
    ∑ x, (boundary M A x).card ≤ 2*A.card := by
  classical
  have restrict (x) : (boundary M A x).card = ∑ e ∈ A, if e ∈ boundary M A x then 1 else 0 := by
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (boundary_sub M A x)]
  simp only [restrict]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ A, 2 := sum_le_sum fun e _ => by
      rw [←card_filter]
      apply le_trans (card_le_card (t := {face M A (M.left e), face M A (M.right e)}) ?_) (card_insert_le .. |>.trans (by simp))
      intro x hx
      have h := (mem_filter.mp (mem_filter.mp hx).2).2
      simp only [mem_insert,mem_singleton]
      by_contra! no
      exact h (iff_of_false (Ne.symm no.1) (Ne.symm no.2))
    _ = _ := by simp [Nat.mul_comm]

theorem facial_bound {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) {g : ℕ}
    (dense : (support G A).card < A.card)
    (girth : ∀ B ⊆ A, B.Nonempty → (inc G.first.get G.second.get).mulVec (flag B)=0 → g≤B.card) :
    g*Nat.card (faces M A) ≤ 2*A.card := by
  classical
  letI := Fintype.ofFinite (faces M A)
  rw [Nat.card_eq_fintype_card]
  by_cases multi : Nontrivial (faces M A)
  · letI := multi
    calc
      _ = ∑ _x : faces M A, g := by simp [Nat.mul_comm]
      _ ≤ ∑ x, (boundary M A x).card := sum_le_sum fun x _ => by
        obtain ⟨y,hy⟩ := exists_ne x
        exact girth _ (boundary_sub M A x) (boundary_nonempty M A x y hy.symm) (boundary_cycle M A x)
      _ ≤ _ := boundary_sum M A
  · letI := not_nontrivial_iff_subsingleton.mp multi
    obtain ⟨B,sub,ne,h⟩ := dense_cycle G A dense
    have one := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (faces M A))
    have bound := (girth B sub ne h).trans (card_le_card sub)
    nlinarith [Nat.mul_le_mul_left g one]

end MathPapers.Combinatorics.BKWSevenGirth
