import MathPapers.Combinatorics.BKWTotalColoring
import Mathlib.Algebra.BigOperators.Fin

/-! BKW Theorem 6, p. 191: the two-copy construction for a component with
one possible deficient vertex. Vertices and parallel joining edges have explicit indices. -/
namespace MathPapers.Combinatorics.BKWRegularize
open BKWCut BKWTotalColoring BKWVertexGraph
variable {n m : ℕ}

def left (n : ℕ) (v : Fin n) : Fin (n+n) := Fin.castAdd n v

def right (n : ℕ) (v : Fin n) : Fin (n+n) := Fin.natAdd n v

theorem sides_ne (v w : Fin n) : left n v ≠ right n w := by
  intro eq
  have := congrArg Fin.val eq
  simp [left,right] at this
  omega

theorem row_get (f : Fin m → α) (i : Fin m) : (Vector.ofFn f).get i = f i := by simp [Vector.get]

theorem same_left (x y : Fin n) : left n x = left n y ↔ x = y := (Fin.castAdd_injective n n).eq_iff

theorem same_right (x y : Fin n) : right n x = right n y ↔ x = y := by simp [right,Fin.ext_iff]

def ends (row : Vector (Fin n) m) (k : ℕ) (join : Fin (n+n)) :
    Fin ((m+m)+k) → Fin (n+n) :=
  Fin.addCases (Fin.addCases (fun e => left n (row.get e)) (fun e => right n (row.get e))) (fun _ => join)

def double (G : Multi n m) (s : Fin n) (k : ℕ) : Multi (n+n) ((m+m)+k) :=
  ⟨Vector.ofFn (ends G.first k (left n s)),Vector.ofFn (ends G.second k (right n s)),by
    intro e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simpa only [row_get,ends,Fin.addCases_left,Fin.addCases_right,ne_eq,same_left,same_right] using G.distinct j
    · simpa only [row_get,ends,Fin.addCases_right] using sides_ne s s⟩

def weight (P : Fin m → Prop) [DecidablePred P] := (Finset.univ.filter P).card

theorem weight_split {a b : ℕ} (p : Fin (a+b) → Prop) [DecidablePred p] :
    weight p = weight (fun i => p (Fin.castAdd b i)) + weight (fun i => p (Fin.natAdd a i)) := by
  simp only [weight,Finset.card_filter,Fin.sum_univ_add]

theorem left_degree (G : Multi n m) (s x : Fin n) (k : ℕ) :
    (star (double G s k) (left n x)).card = (star G x).card + if x = s then k else 0 := by
  change weight _ = weight _ + _
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [incident,double,row_get,ends,Fin.addCases_left,Fin.addCases_right,same_left,same_right,sides_ne,
    (fun v w => Ne.symm (sides_ne v w)),false_or,or_false,or_self]
  by_cases h : x = s <;> simp [h,weight,incident] <;> rfl

theorem right_degree (G : Multi n m) (s x : Fin n) (k : ℕ) :
    (star (double G s k) (right n x)).card = (star G x).card + if x = s then k else 0 := by
  change weight _ = weight _ + _
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [incident,double,row_get,ends,Fin.addCases_left,Fin.addCases_right,same_left,same_right,sides_ne,
    (fun v w => Ne.symm (sides_ne v w)),false_or,or_false,or_self]
  by_cases h : x = s <;> simp [h,weight,incident] <;> rfl

theorem regular (G : Multi n m) (s : Fin n) (D : ℕ) (hs : (star G s).card ≤ D)
    (other : ∀ x, x ≠ s → (star G x).card = D) :
    ∀ x, (star (double G s (D-(star G s).card)) x).card = D := by
  have eq (v : Fin n) : (star G v).card + (if v = s then D-(star G s).card else 0) = D := by
    by_cases h : v = s
    · subst v; simp; omega
    · simp [h,other v h]
  exact Fin.addCases (fun v => (left_degree ..).trans (eq v)) (fun v => (right_degree ..).trans (eq v))

def crossing (G : Multi n m) (b : Fin n → Bool) := weight fun e => b (G.first.get e) ≠ b (G.second.get e)

theorem cut_size (G : Multi n m) (s : Fin n) (k : ℕ) (b : Fin (n+n) → Bool) :
    crossing (double G s k) b = crossing G (b ∘ left n) + crossing G (b ∘ right n) +
      (if b (left n s) = b (right n s) then 0 else k) := by
  unfold crossing
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [double,row_get,ends,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  by_cases h : b (left n s) = b (right n s) <;> simp [h,weight]

/-- Every singleton cut of the doubled graph consists of the unique joining edge. -/
theorem single_cut (G : Multi n m) (s : Fin n) (k : ℕ) (free : ∀ b, crossing G b ≠ 1)
    (b : Fin (n+n) → Bool) (one : crossing (double G s k) b = 1) :
    k = 1 ∧ crossing G (b ∘ left n) = 0 ∧ crossing G (b ∘ right n) = 0 ∧ b (left n s) ≠ b (right n s) := by
  rw [cut_size] at one
  have := free (b ∘ left n)
  have := free (b ∘ right n)
  split at one <;> rename_i h
  · omega
  · exact ⟨by omega,by omega,by omega,h⟩

end MathPapers.Combinatorics.BKWRegularize
