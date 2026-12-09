import MathPapers.Combinatorics.BKWQueryClock
import MathPapers.Combinatorics.BKWCutSearch
import MathPapers.Combinatorics.BKWPaletteJoin

/-! Running costs of component searches and the finite palette permutations
at cut vertices. Index lists are materialised once per scan. -/
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWPieceClock
open BKWCut BKWMachine BKWRegularize BKWVertexGraph BKWVertexClock BKWSixClock BKWSixRemainder
open BKWInducedTotal BKWCutSearch BKWPaletteJoin BKWBridgeGlue BKWQueryClock
variable {n m k q : ℕ}

def mapM (f : α → β) (g : ∀ a, Meter c (f a)) (xs : List α) : Meter ((xs.length+1)*(c+4)) (xs.map f) := by
  induction xs with
  | nil => exact up (charge 1 []) (by simp)
  | cons a xs ih =>
    let step := bindM (g a) fun y => bindM ih fun ys => charge 1 (y::ys)
    exact up step (by simp only [List.length_cons]; ring_nf; omega)

def seekM (p : α → Bool) (g : ∀ a, Meter c (p a)) (xs : List α) : Meter ((xs.length+1)*(c+3)) (xs.find? p) := by
  induction xs with
  | nil => exact up (charge 1 none) (by simp)
  | cons a xs ih =>
    let cont (b : Bool) : Meter ((xs.length+1)*(c+3)) (if b then some a else xs.find? p) := by
      cases b
      · exact ih
      · exact up (charge 1 (some a)) (by nlinarith)
    let step := bindM (g a) cont
    exact up (retag step (by cases h : p a <;> simp [h,List.find?_cons])) (by simp only [List.length_cons]; ring_nf; omega)

def candidates (m n : ℕ) := (none :: (List.finRange m).map some).flatMap (fun f => (List.finRange n).map (fun x => (f,x)))

theorem candidates_len (m n : ℕ) : (candidates m n).length ≤ (m+1)*n := by
  apply (flat_bound (xs := none :: (List.finRange m).map some) (k := n) (fun _ _ => by simp)).trans
  simp

def cutCap (q : ℕ) := 10*(q+1)^2*(3*phase q+12)

def cutM (G : Multi n m) (q : ℕ) (hn : n ≤ q) (hm : m ≤ q) : Meter (cutCap q) (cuts G) := by
  let xs := candidates m n
  let f := fun (t : Option (Fin m) × Fin n) => piece G t.1 t.2
  have work (t : Option (Fin m) × Fin n) : Meter (2*phase q+1) (f t) := by
    let H := remaining G (remove t.1)
    have cap : iterCap n (passCap q) ≤ phase q := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
      unfold iterCap passCap rowCap phase; ring_nf; omega
    exact up (bindM (scan q H) (fun B => up (floodM B q Finset.univ n {t.2}) cap)) (by omega)
  let generate := mapM f work xs
  have mx : xs.length ≤ (q+1)*q := (candidates_len m n).trans (Nat.mul_le_mul (Nat.add_le_add_right hm 1) hn)
  let typed := bindM generate (fun ys => scan q (ys.take xs.length))
  -- The cap for the predicate scan uses its constructed list length.
  let checked := bindM typed (fun ys => up (seekM (fun T => decide (T ≠ Finset.univ)) (fun T => scan q (decide (T ≠ Finset.univ))) (ys.take xs.length))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ((List.length_take_le ..).trans mx) 1)))
  refine up (retag checked ?_) ?_
  · have tk : (xs.map f).take xs.length = xs.map f := List.take_of_length_le (by simp)
    rw [tk,tk]; simp [f,xs,candidates,cuts,List.map_flatMap,Function.comp_def]
  · change (xs.length+1)*(2*phase q+1+4) + phase q + 1 + (((q+1)*q+1)*(phase q+3)) + 1 ≤ _
    have a := Nat.mul_le_mul_right (2*phase q+1+4) (Nat.add_le_add_right mx 1)
    unfold cutCap; ring_nf at a ⊢; omega

def tuples (k : ℕ) := (colors k).flatMap fun c => (colors k).flatMap fun d => (colors k).flatMap fun u =>
  (colors k).map fun z => (c,d,u,z)

theorem tuples_len (k : ℕ) : (tuples k).length ≤ k^4 := by
  have len : (colors k).length = k := List.length_finRange
  apply (flat_bound (xs := colors k) (k := k*(k*k)) (fun c _ => ?_)).trans
  · rw [len]; ring_nf; exact le_rfl
  · apply (flat_bound (xs := colors k) (k := k*k) (fun d _ => ?_)).trans
    · rw [len]
    · apply (flat_bound (xs := colors k) (k := k) (fun u _ => ?_)).trans
      · rw [len]
      · simp [len]

def joinCap (q : ℕ) := 10*((q+1)^4+1)*(3*phase q+12)

def joinM (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k) (q) (hk : k ≤ q) :
    Meter (joinCap q) (join G s w) := by
  let xs := tuples k
  let f := fun (t : Fin k × Fin k × Fin k × Fin k) => recolor G s w t.1 t.2.1 t.2.2.1 t.2.2.2
  have mx : xs.length ≤ q^4 := (tuples_len k).trans (Nat.pow_le_pow_left hk _)
  let generated := mapM f (fun t => scan q (f t)) xs
  let checked := bindM generated (fun ys => up (seekM (fun z => decide (ordinary G z)) (fun z => scan q (decide (ordinary G z))) (ys.take xs.length))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ((List.length_take_le ..).trans mx) 1)))
  refine up (retag checked ?_) ?_
  · have tk : (xs.map f).take xs.length = xs.map f := List.take_of_length_le (by simp)
    rw [tk]; simp [f,xs,tuples,join,List.map_flatMap,Function.comp_def]
  · change (xs.length+1)*(phase q+4)+(q^4+1)*(phase q+3)+1 ≤ _
    have a := Nat.mul_le_mul_right (phase q+4) (Nat.add_le_add_right mx 1)
    unfold joinCap; ring_nf at a ⊢; omega

end MathPapers.Combinatorics.BKWPieceClock
