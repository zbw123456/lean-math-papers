import MathPapers.Combinatorics.BKWSixRemainder

/-! Regular completion with an explicit copy of every original row. Joining
each pair of corresponding vertices once per missing incidence also works
for disconnected graphs and isolated vertices. -/
namespace MathPapers.Combinatorics.BKWSixCompletion
open BKWCut BKWRegularize BKWSixRemainder
variable {n m : ℕ}

def joins (d : Fin n → ℕ) := (List.finRange n).flatMap fun x => List.replicate (d x) x

theorem join_count (d : Fin n → ℕ) (x) : weight (fun i => x = (joins d).get i) = d x := by
  let f := fun y : Fin n => if x = y then 1 else 0
  have count (ls : List (Fin n)) : (ls.map f).sum = ls.count x := by
    induction ls with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
      by_cases h : x = a
      · subst a; simp [f,Nat.add_comm]
      · simp [f,h,Ne.symm h]
  rw [weight,Finset.card_filter]
  change (∑ i : Fin (joins d).length, f ((joins d)[i.val])) = _
  rw [Fin.sum_univ_fun_getElem,count,joins,List.count_flatMap]
  change ((List.finRange n).map (fun z => (List.replicate (d z) z).count x)).sum = d x
  simp only [List.count_replicate,beq_iff_eq]
  rw [← List.ofFn_eq_map,Fin.sum_ofFn]
  simp

def endsAt (row : Vector (Fin n) m) (d : Fin n → ℕ) (k : Fin n → Fin (n+n)) :
    Fin ((m+m)+(joins d).length) → Fin (n+n) :=
  Fin.addCases (Fin.addCases (fun e => left n (row.get e)) (fun e => right n (row.get e))) (k ∘ (joins d).get)

def complete (G : Multi n m) (d : Fin n → ℕ) : Multi (n+n) ((m+m)+(joins d).length) :=
  ⟨Vector.ofFn (endsAt G.first d (left n)),Vector.ofFn (endsAt G.second d (right n)),by
    intro e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simpa only [row_get,endsAt,Fin.addCases_left,Fin.addCases_right,ne_eq,same_left,same_right] using G.distinct j
    · simpa only [row_get,endsAt,Fin.addCases_right,Function.comp_apply] using sides_ne ((joins d).get i) ((joins d).get i)⟩

theorem complete_degree (G : Multi n m) (d : Fin n → ℕ) (x) :
    (star (complete G d) (left n x)).card = (star G x).card + d x ∧
    (star (complete G d) (right n x)).card = (star G x).card + d x := by
  constructor <;> change weight _ = weight _ + _ <;> rw [weight_split,weight_split (a := m) (b := m)] <;>
    simp only [incident,complete,row_get,endsAt,Fin.addCases_left,Fin.addCases_right,Function.comp_apply,same_left,same_right,sides_ne,
      (fun v w => Ne.symm (sides_ne v w)),false_or,or_false,or_self,join_count] <;> simp [weight,incident] <;> rfl

def deficit (G : Multi n m) (D : ℕ) (x) := D - (star G x).card

theorem complete_regular (G : Multi n m) (D : ℕ) (h : ∀ x, (star G x).card ≤ D) :
    ∀ z, (star (complete G (deficit G D)) z).card = D := by
  have eq (x) : (star G x).card + deficit G D x = D := Nat.add_sub_of_le (h x)
  exact Fin.addCases (fun x => (complete_degree G _ x).1.trans (eq x)) (fun x => (complete_degree G _ x).2.trans (eq x))

def copyRow (d : Fin n → ℕ) (e : Fin m) := Fin.castAdd (joins d).length (Fin.castAdd m e)

def restrictColor {k} (d : Fin n → ℕ) (w : Vector (Fin k) (n+n) × Vector (Fin k) ((m+m)+(joins d).length)) :=
  (Vector.ofFn (w.1.get ∘ left n),Vector.ofFn (w.2.get ∘ copyRow d))

theorem restrict_correct {k} (G : Multi n m) (d : Fin n → ℕ) {w : Vector (Fin k) _ × Vector (Fin k) _}
    (h : ordinary (complete G d) w) : ordinary G (restrictColor d w) := by
  have fst (e) : (complete G d).first.get (copyRow d e) = left n (G.first.get e) := by
    simp [complete,copyRow,endsAt,row_get]
  have snd (e) : (complete G d).second.get (copyRow d e) = left n (G.second.get e) := by
    simp [complete,copyRow,endsAt,row_get]
  refine ⟨fun e => ?_,fun e f adj eq => ?_,fun e => ?_⟩
  · simpa only [restrictColor,row_get,Function.comp_apply,fst,snd] using h.1 (copyRow d e)
  · have ad : touch (complete G d) (copyRow d e) (copyRow d f) := by
      simpa only [touch,incident,fst,snd,same_left] using adj
    have := h.2.1 _ _ ad (by simpa only [restrictColor,row_get,Function.comp_apply] using eq)
    exact (Fin.castAdd_injective _ _ ) ((Fin.castAdd_injective _ _) this)
  · simpa only [restrictColor,row_get,Function.comp_apply,fst,snd] using h.2.2 (copyRow d e)

theorem join_length (d : Fin n → ℕ) (D : ℕ) (h : ∀ x, d x ≤ D) : (joins d).length ≤ n*D := by
  simp only [joins,List.length_flatMap,Function.comp_def,List.length_replicate]
  rw [← Fin.sum_univ_fun_getElem]
  apply le_trans (Finset.sum_le_sum (g := fun _ => D) (fun i _ => h _))
  simp

end MathPapers.Combinatorics.BKWSixCompletion
