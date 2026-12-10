import MathPapers.Combinatorics.BKWFourPolynomial

/-! Squared differences implement the column omissions and distinct left
colours in a signed grid sum. Their product is constant on admissible arrays. -/
namespace MathPapers.Combinatorics.BKWFourGuards

open Finset BKWFourPolynomial BKWFourMissing BKWFourWeights
open scoped BigOperators

def adj (u v : Core) : Prop := (u,v) ∈ conflicts ∨ (v,u) ∈ conflicts
instance (u v : Core) : Decidable (adj u v) := inferInstanceAs (Decidable (_ ∨ _))

def row (i : Fin 4) : Fin 5 → Core := Fin.cons (left i) (edge i)

theorem links : (∀ i u v, u ≠ v → adj (row i u) (row i v)) ∧
    (∀ j i k, i ≠ k → adj (edge i j) (edge k j)) := by decide

theorem admissible {c : Core → Fin 5} (nz : coreScore c ≠ 0) :
    (∀ i, (leftColours c i).val < 4) ∧
    (∀ i, Function.Surjective (Fin.cons (leftColours c i) (edgeColours c i))) ∧
    (∀ j, Function.Injective (fun i => edgeColours c i j)) := by
  obtain ⟨weighted,proper⟩ := mul_ne_zero_iff.mp nz
  have oriented {u v} (h : (u,v) ∈ conflicts) : c u ≠ c v := by
    intro same; apply proper
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨(u,v),h,by simp [same]⟩
  have sep {u v} (h : adj u v) : c u ≠ c v := h.elim oriented (fun x => (oriented x).symm)
  refine ⟨?_,?_,?_⟩
  · intro i
    have nonzero := (prod_ne_zero_iff.mp weighted) (left i) (mem_univ _)
    rw [show rank (left i) = 3 from (by decide : ∀ i, rank (left i) = 3) i] at nonzero
    exact (by decide : ∀ z : Fin 5, BKWGridDifference.weight 3 z ≠ 0 → z.val < 4) _ nonzero
  · intro i
    apply Finite.surjective_of_injective
    intro u v eq
    by_contra ne
    apply sep (links.1 i u v ne)
    have h : ∀ t, c (row i t) = (Fin.cons (leftColours c i) (edgeColours c i) : Fin 5 → Fin 5) t :=
      by intro t; fin_cases t <;> rfl
    exact (h u).trans (eq.trans (h v).symm)
  · intro j i k eq; exact Classical.byContradiction (fun ne => sep (links.2 j i k ne) eq)

def pairs : List (Fin 4 × Fin 4) := [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2)]

def leftGuard (a : Fin 4 → Fin 5) : ℤ :=
  (pairs.map (fun uv => ((a uv.1).val : ℤ)-(a uv.2).val)).prod

def holes (e : Fin 4 → Fin 4 → Fin 5) : ℤ := ∏ j, ∏ i, (((e i j).val : ℤ)-j.val)

def guard (c : Core → Fin 5) := leftGuard (leftColours c) * holes (edgeColours c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem left_square (a : Fin 4 → Fin 5) (low : ∀ i, (a i).val < 4) :
    leftGuard a ^ 2 = if Function.Injective a then 144 else 0 := by
  exact (by decide : ∀ f : Fin 4 → Fin 5, (∀ i, (f i).val < 4) →
    leftGuard f ^ 2 = if Function.Injective f then 144 else 0) a low

def fixed (j : Fin 4) : ℤ := ![24,-6,4,-6] j

theorem single_column (j : Fin 4) (q : Fin 4 → Fin 5) (inj : Function.Injective q)
    (miss : ∀ i, q i ≠ j.castSucc) : (∏ i, (((q i).val : ℤ)-j.val)) = fixed j := by
  have im : univ.image q = univ.erase j.castSucc := by
    apply eq_of_subset_of_card_le
    · intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact mem_erase.mpr ⟨miss i,mem_univ _⟩
    · rw [card_image_of_injective _ inj]; simp
  have h := prod_image (f := fun z : Fin 5 => (z.val : ℤ)-j.val) (s := univ) (g := q) inj.injOn
  rw [im] at h
  exact h.symm.trans ((by decide : ∀ j : Fin 4,
    (∏ z ∈ univ.erase j.castSucc, ((z.val : ℤ)-j.val)) = fixed j) j)

theorem guard_square (c : Core → Fin 5) (nz : coreScore c ≠ 0) :
    guard c ^ 2 = if Forced (leftColours c) (edgeColours c) then 1719926784 else 0 := by
  obtain ⟨low,_,cols⟩ := admissible nz
  rw [guard,mul_pow,left_square _ low]
  by_cases inj : Function.Injective (leftColours c)
  · rw [if_pos inj]
    by_cases missing : ∀ i j, edgeColours c i j ≠ j.castSucc
    · rw [if_pos (show Forced _ _ from ⟨inj,missing⟩),holes,
        prod_congr rfl (fun j _ => single_column j _ (cols j) (fun i => missing i j))]
      decide
    · rw [if_neg (fun h => missing h.2)]
      push_neg at missing
      obtain ⟨i,j,h⟩ := missing
      have zero : holes (edgeColours c) = 0 := by
        unfold holes
        apply prod_eq_zero (mem_univ j)
        exact prod_eq_zero (mem_univ i) (by rw [h]; simp)
      rw [zero]; norm_num
  · simp [if_neg inj,Forced,inj]

theorem scalar_identity (c : Core → Fin 5) :
    (20160^4*144) * (coreScore c * guard c ^ 2) =
      1719926784 * (coreScore c * ∏ j, column j (leftColours c) (fun i => edgeColours c i j)) := by
  by_cases nz : coreScore c = 0
  · simp [nz]
  · obtain ⟨lo,rows,cols⟩ := admissible nz
    rw [guard_square _ nz,product_columns _ _ lo rows cols]
    split <;> ring

end MathPapers.Combinatorics.BKWFourGuards
