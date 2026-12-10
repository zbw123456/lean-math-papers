import MathPapers.Combinatorics.BKWGridDifference

/-! A mixed-list certificate for the total graph of K₃,₃. Number each row
of three edges, then its left vertex; finish with the three right vertices.
Numbered conflicts orient each difference from the later object to the earlier.
The integer finite-difference sum recovers an exact coefficient. -/
namespace MathPapers.Combinatorics.BKWThreeThreeCertificate

open Finset MvPolynomial BKWGridDifference
open scoped BigOperators

def degreeAt : Fin 15 → ℕ := ![2, 3, 3, 2, 3, 2, 3, 3, 3, 3, 2, 4, 4, 4, 4]

noncomputable def target : Fin 15 →₀ ℕ := Finsupp.equivFunOnFinite.symm degreeAt

theorem target_apply (v : Fin 15) : target v = degreeAt v := Finsupp.equivFunOnFinite_symm_apply_toFun _ _

def conflicts : List (Fin 15 × Fin 15) := [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (4, 0), (5, 1), (5, 4), (6, 2), (6, 4), (6, 5), (7, 4), (7, 5), (7, 6), (8, 0), (8, 4), (9, 1), (9, 5), (9, 8), (10, 2), (10, 6), (10, 8), (10, 9), (11, 8), (11, 9), (11, 10), (12, 0), (12, 3), (12, 4), (12, 7), (12, 8), (12, 11), (13, 1), (13, 3), (13, 5), (13, 7), (13, 9), (13, 11), (14, 2), (14, 3), (14, 6), (14, 7), (14, 10), (14, 11)]

def rows : List Row := [(2, []), (3, [0]), (3, [1, 0]), (2, [2, 1, 0]), (3, [3]), (2, [3, 0]), (3, [3, 1, 0]), (3, [2, 1, 0]), (3, [7, 3]), (3, [7, 3, 0]), (2, [7, 3, 1, 0]), (4, [2, 1, 0]), (4, [11, 8, 7, 4, 3, 0]), (4, [11, 9, 7, 5, 3, 1]), (4, [11, 10, 7, 6, 3, 2])]

noncomputable def polynomial : MvPolynomial (Fin 15) ℤ :=
  (conflicts.map (fun uv => X uv.1 - X uv.2)).prod

theorem degree_bound : polynomial.totalDegree ≤ 45 := by
  have bound (ls : List (Fin 15 × Fin 15)) :
      ((ls.map (fun uv => (X uv.1 - X uv.2 : MvPolynomial _ ℤ))).prod).totalDegree ≤ ls.length := by
    induction ls with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons,List.prod_cons,List.length_cons]
        have one := (totalDegree_sub (X hd.1 : MvPolynomial _ ℤ) (X hd.2)).trans
          (by simp [totalDegree_X] : max _ _ ≤ 1)
        exact (totalDegree_mul _ _).trans (by omega)
  exact bound conflicts

theorem eval_eq (x : Fin 15 → ℤ) : eval x polynomial =
    (conflicts.map (fun uv => x uv.1 - x uv.2)).prod := by
  simp [polynomial,map_list_prod,List.map_map,Function.comp_def]

def expected : List (Atom (Fin 15)) :=
  List.ofFn (fun i : Fin 15 => Sum.inl (degreeAt i,i)) ++
    conflicts.map (fun uv => Sum.inr (uv.1,some uv.2))

theorem trace_permutation : (trace rows [] (fun i : Fin 15 => i)).Perm expected := by decide

theorem sample_eq (c : Fin 15 → Fin 5) : sample rows [] c =
    (∏ i, weight (degreeAt i) (c i)) * eval (fun i => ((c i).val : ℤ)) polynomial := by
  have drawn := trace_correct rows [] (fun i : Fin 15 => i) c
  rw [(trace_permutation.map (value c)).prod_eq] at drawn
  rw [eval_eq]
  simpa [expected,List.map_append,List.prod_append,List.map_map,Function.comp_def,value,Fin.prod_univ_succ,mul_assoc] using drawn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem certificate_value : scan rows [] = -1486016741376 := by decide

theorem key_coefficient : polynomial.coeff target = -1 := by
  have h := coefficient target (fun i => by rw [target_apply]; exact (by decide : ∀ i, degreeAt i = 2 ∨ degreeAt i = 3 ∨ degreeAt i = 4) i)
    polynomial (by simpa only [target_apply,show (∑ i, degreeAt i) = 45 by decide] using degree_bound)
  have samples := scan_eq_sum rows []
  rw [certificate_value] at samples
  change _ = ∑ c : Fin 15 → Fin 5, sample rows [] c at samples
  simp only [sample_eq] at samples
  simp only [target_apply] at h
  rw [←samples] at h
  have mult : (∏ i, ((degreeAt i).factorial : ℤ)) = 1486016741376 := by decide
  rw [mult] at h
  omega

end MathPapers.Combinatorics.BKWThreeThreeCertificate
