import MathPapers.Combinatorics.BKWGridDifference

/-! A conflict table is certified by an integer difference-grid sum at an explicit degree profile. -/
namespace MathPapers.Combinatorics.BKWCubicGrid
open Finset MvPolynomial BKWGridDifference
variable {n : ℕ}

noncomputable def poly (pairs : List (Fin n × Fin n)) : MvPolynomial (Fin n) ℤ :=
  (pairs.map (fun uv => X uv.1 - X uv.2)).prod

noncomputable def target (rank : Fin n → ℕ) := Finsupp.equivFunOnFinite.symm rank

theorem at_rank (rank : Fin n → ℕ) (i) : target rank i = rank i := Finsupp.equivFunOnFinite_symm_apply_toFun _ _

theorem degree_bound (pairs : List (Fin n × Fin n)) : (poly pairs).totalDegree ≤ pairs.length := by
  induction pairs with
  | nil => simp [poly]
  | cons p tail ih =>
    change ((X p.1-X p.2 : MvPolynomial _ ℤ)*poly tail).totalDegree ≤ tail.length+1
    have one := (totalDegree_sub (X p.1 : MvPolynomial _ ℤ) (X p.2)).trans (by simp [totalDegree_X] : max _ _ ≤ 1)
    exact (totalDegree_mul _ _).trans (by omega)

theorem eval_eq (pairs : List (Fin n × Fin n)) (x : Fin n → ℤ) :
    eval x (poly pairs) = (pairs.map (fun uv => x uv.1 - x uv.2)).prod := by
  simp [poly,map_list_prod,List.map_map,Function.comp_def]

def expected (rank : Fin n → ℕ) (pairs : List (Fin n × Fin n)) : List (Atom (Fin n)) :=
  List.ofFn (fun i => Sum.inl (rank i,i)) ++ pairs.map (fun uv => Sum.inr (uv.1,some uv.2))

theorem sample_eq (rows : List Row) (rank : Fin rows.length → ℕ) (pairs) (c : Fin rows.length → Fin 5)
    (perm : (trace rows [] (fun i => i)).Perm (expected rank pairs)) :
    sample rows [] c = (∏ i, weight (rank i) (c i)) * eval (fun i => ((c i).val : ℤ)) (poly pairs) := by
  have drawn := trace_correct rows [] (fun i : Fin rows.length => i) c
  rw [(perm.map (value c)).prod_eq] at drawn
  rw [eval_eq]
  simpa only [expected,List.map_append,List.prod_append,List.map_map,Function.comp_def,value,
    List.map_ofFn,List.prod_ofFn,List.map_nil,Option.map_some,Option.getD_some] using drawn

theorem signed_sum (rows : List Row) (rank : Fin rows.length → ℕ) (pairs)
    (allowed : ∀ i, rank i=2 ∨ rank i=3 ∨ rank i=4) (degree : pairs.length=∑ i, rank i)
    (perm : (trace rows [] (fun i => i)).Perm (expected rank pairs)) :
    scan rows [] = (poly pairs).coeff (target rank) * ∏ i, ((rank i).factorial : ℤ) := by
  have h := coefficient (target rank) (fun i => by rw [at_rank]; exact allowed i) (poly pairs)
    (by simpa only [at_rank,←degree] using degree_bound pairs)
  have samples := scan_eq_sum rows []
  simp only [sample_eq rows rank pairs _ perm] at samples
  simpa only [at_rank,←samples] using h

def clash (pairs : List (Fin n × Fin n)) (u v : Fin n) := (u,v) ∈ pairs ∨ (v,u) ∈ pairs

instance (pairs : List (Fin n × Fin n)) (u v) : Decidable (clash pairs u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem choose_slots (rank : Fin n → ℕ) (pairs : List (Fin n × Fin n)) (dg : pairs.length = ∑ i, rank i)
    (coeff : (poly pairs).coeff (target rank) ≠ 0) (S : Fin n → Finset ℕ) (room : ∀ i, rank i < (S i).card) :
    ∃ c : Fin n → ℕ, (∀ i, c i ∈ S i) ∧ ∀ u v, clash pairs u v → c u ≠ c v := by
  let T (i : Fin n) := (S i).image Int.ofNat
  have degree : (target rank).degree = pairs.length := by
    change (target rank).sum (fun _ k => k) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),dg]
    simp only [at_rank]
  have eq := le_antisymm (degree ▸ degree_bound pairs : (poly pairs).totalDegree ≤ (target rank).degree)
    (le_totalDegree (mem_support_iff.mpr coeff))
  have card (i) : target rank i < (T i).card := by
    rw [at_rank,show (T i).card = (S i).card from card_image_of_injective _ Int.ofNat_injective]
    exact room i
  obtain ⟨x,hx,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (poly pairs) (target rank) coeff eq T card
  have valid (i) : (x i).toNat ∈ S i ∧ (↑(x i).toNat : ℤ) = x i := by
    obtain ⟨k,hk,h⟩ := mem_image.mp (hx i)
    rw [← h]
    exact ⟨hk,rfl⟩
  have sep {a b} (h : (a,b) ∈ pairs) : x a ≠ x b := by
    intro same
    apply nz
    rw [eval_eq]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨(a,b),h,sub_eq_zero.mpr same⟩)
  refine ⟨fun i => (x i).toNat,fun i => (valid i).1,fun u v h same => ?_⟩
  have eqx : x u = x v := (valid u).2.symm.trans ((congrArg Int.ofNat same).trans (valid v).2)
  exact h.elim (fun h => sep h eqx) (fun h => sep h eqx.symm)

end MathPapers.Combinatorics.BKWCubicGrid
