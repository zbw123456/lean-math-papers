import MathPapers.Combinatorics.BKWCubicGrid

/-! Integer finite differences of orders zero through five for extracting
a top multivariate coefficient, and a sequential evaluation of their grid sum. -/
namespace MathPapers.Combinatorics.BKWHostSixGrid

open Finset MvPolynomial
open scoped BigOperators

def weight (d : ℕ) (j : Fin 6) : ℤ :=
  if d=0 then ![1, 0, 0, 0, 0, 0] j else
  if d=1 then ![-1, 1, 0, 0, 0, 0] j else
  if d=2 then ![1, -2, 1, 0, 0, 0] j else
  if d=3 then ![-1, 3, -3, 1, 0, 0] j else
  if d=4 then ![1, -4, 6, -4, 1, 0] j else
  ![-1, 5, -10, 10, -5, 1] j

theorem moments {d k : ℕ} (allowed : d ≤ 5) (hk : k ≤ d) :
    (∑ j : Fin 6, weight d j * (j.val : ℤ) ^ k) = if k = d then (d.factorial : ℤ) else 0 := by
  have ds : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ds with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ks with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem grid_moment (d s : V →₀ ℕ) (allowed : ∀ i, d i ≤ 5)
    (hs : ∑ i, s i ≤ ∑ i, d i) :
    (∑ c : V → Fin 6, (∏ i, weight (d i) (c i)) * ∏ i, ((c i).val : ℤ) ^ s i) =
      if s = d then ∏ i, ((d i).factorial : ℤ) else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => weight (d i) j * (j.val : ℤ) ^ s i)]
  split
  · rename_i eq
    subst s
    exact prod_congr rfl fun i _ => by rw [moments (allowed i) le_rfl,if_pos rfl]
  · rename_i ne
    have low : ∃ i, s i < d i := by
      by_contra! h
      have high : ∃ i, d i < s i := by
        by_contra! other
        exact ne (DFunLike.ext _ _ fun i => Nat.le_antisymm (other i) (h i))
      obtain ⟨i,hi⟩ := high
      exact (not_lt_of_ge hs) (sum_lt_sum (s := (univ : Finset V)) (fun k _ => h k) ⟨i,mem_univ _,hi⟩)
    obtain ⟨i,hi⟩ := low
    exact prod_eq_zero (mem_univ i) (by rw [moments (allowed i) hi.le,if_neg hi.ne])

theorem coefficient (d : V →₀ ℕ) (allowed : ∀ i, d i ≤ 5)
    (P : MvPolynomial V ℤ) (hd : P.totalDegree ≤ ∑ i, d i) :
    (∑ c : V → Fin 6, (∏ i, weight (d i) (c i)) * eval (fun i => ((c i).val : ℤ)) P) =
      P.coeff d * ∏ i, ((d i).factorial : ℤ) := by
  simp_rw [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  have term (s : V →₀ ℕ) (hm : s ∈ P.support) :
      (∑ c : V → Fin 6, (∏ i, weight (d i) (c i)) * (P.coeff s * ∏ i, ((c i).val : ℤ) ^ s i)) =
        P.coeff s * (if s = d then ∏ i, ((d i).factorial : ℤ) else 0) := by
    have h := (le_totalDegree hm).trans hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    simp_rw [mul_left_comm (∏ _, _) (P.coeff s), ← Finset.mul_sum]
    rw [grid_moment _ _ allowed h]
  rw [Finset.sum_congr rfl term,Finset.sum_eq_single d]
  · simp
  · intro s _ ne; simp [ne]
  · intro absent; simp [not_mem_support_iff.mp absent]

/-- At each row, look backwards in the list of previously chosen values.
All polynomials and all cardinality constraints for the concrete graph are
checked independently of this evaluation procedure. -/
abbrev Row := ℕ × List ℕ

def factor (row : Row) (prev : List ℤ) (j : Fin 6) : ℤ :=
  weight row.1 j * (row.2.map (fun k => (j.val : ℤ) - prev[k]!)).prod

def sample : (rows : List Row) → List ℤ → (Fin rows.length → Fin 6) → ℤ
  | [], _, _ => 1
  | row :: rows, prev, c =>
      factor row prev (c (0 : Fin (rows.length+1))) * sample rows ((c (0 : Fin (rows.length+1))).val :: prev) (fun i => c i.succ)

def foldSix (f : Fin 6 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem foldSix_eq_sum (f : Fin 6 → ℤ) : foldSix f = ∑ j, f j := by
  simp [foldSix,Fin.sum_univ_succ]; ring

def scan : List Row → List ℤ → ℤ
  | [], _ => 1
  | row :: rows, prev => foldSix fun j =>
      let w := factor row prev j
      if w = 0 then 0 else w * scan rows (j.val :: prev)

theorem scan_eq_sum (rows : List Row) (prev : List ℤ) :
    scan rows prev = ∑ c, sample rows prev c := by
  induction rows generalizing prev with
  | nil => simp [scan,sample]
  | cons row more ih =>
    rw [scan,foldSix_eq_sum]
    apply Eq.trans _ ((Fin.consEquiv (fun _ : Fin (more.length+1) => Fin 6)).sum_comp (fun c => sample (row :: more) prev c))
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    simp only [Fin.consEquiv,sample,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,←Finset.mul_sum]
    by_cases zero : factor row prev j = 0 <;> simp [zero,ih]

variable {V : Type*}

/-- A finite-difference weight or a conflict with a previously processed object. -/

abbrev Atom (V : Type*) := (ℕ × V) ⊕ (V × Option V)

def value (x : V → Fin 6) : Atom V → ℤ
  | .inl (d,v) => weight d (x v)
  | .inr (v,p) => (x v).val - (p.map (fun k => ((x k).val : ℤ))).getD 0

def trace : (rs : List Row) → List V → (Fin rs.length → V) → List (Atom V)
  | [], _, _ => []
  | row :: rs, past, index =>
    let v := index (0 : Fin (rs.length+1))
    .inl (row.1,v) :: (row.2.map (fun k => .inr (v,past[k]?))) ++
      trace rs (v::past) (fun i => index i.succ)

theorem trace_correct (rs : List Row) (past : List V) (index : Fin rs.length → V) (x : V → Fin 6) :
    sample rs (past.map (fun k => ((x k).val : ℤ))) (fun i => x (index i)) =
      ((trace rs past index).map (value x)).prod := by
  induction rs generalizing past with
  | nil => simp [sample,trace]
  | cons row rs ih =>
    simp only [sample,trace,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      Function.comp_def,List.map_map,factor,value]
    rw [← ih]
    simp only [List.map_cons]
    congr 2
    apply congrArg List.prod
    apply List.map_congr_left
    intro k _
    simp [value,List.getElem!_eq_getElem?_getD]

open BKWCubicGrid (poly target eval_eq at_rank degree_bound)
variable {n : ℕ}

def expected (rank : Fin n → ℕ) (pairs : List (Fin n × Fin n)) : List (Atom (Fin n)) :=
  List.ofFn (fun i => Sum.inl (rank i,i)) ++ pairs.map (fun uv => Sum.inr (uv.1,some uv.2))

theorem sample_eq (rows : List Row) (rank : Fin rows.length → ℕ) (pairs) (c : Fin rows.length → Fin 6)
    (perm : (trace rows [] (fun i => i)).Perm (expected rank pairs)) :
    sample rows [] c = (∏ i, weight (rank i) (c i)) * eval (fun i => ((c i).val : ℤ)) (poly pairs) := by
  have drawn := trace_correct rows [] (fun i : Fin rows.length => i) c
  rw [(perm.map (value c)).prod_eq] at drawn
  rw [eval_eq]
  simpa only [expected,List.map_append,List.prod_append,List.map_map,Function.comp_def,value,
    List.map_ofFn,List.prod_ofFn,List.map_nil,Option.map_some,Option.getD_some] using drawn

theorem signed_sum (rows : List Row) (rank : Fin rows.length → ℕ) (pairs)
    (allowed : ∀ i, rank i ≤ 5) (degree : pairs.length=∑ i, rank i)
    (perm : (trace rows [] (fun i => i)).Perm (expected rank pairs)) :
    scan rows [] = (poly pairs).coeff (target rank) * ∏ i, ((rank i).factorial : ℤ) := by
  have h := coefficient (target rank) (fun i => by rw [at_rank]; exact allowed i) (poly pairs)
    (by simpa only [at_rank,←degree] using degree_bound pairs)
  have samples := scan_eq_sum rows []
  simp only [sample_eq rows rank pairs _ perm] at samples
  simpa only [at_rank,←samples] using h

end MathPapers.Combinatorics.BKWHostSixGrid
