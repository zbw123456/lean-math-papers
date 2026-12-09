import MathPapers.Combinatorics.BKWQueryProgram
import MathPapers.Combinatorics.BKWTreeClock

/-! Every actual packet fits the argument supplied to the upstream time
polynomial, for every possible sequence of decision bits. -/
namespace MathPapers.Combinatorics.BKWQueryBudget
open BKWMatchingInterface BKWQueryProgram BKWCut BKWSixCompletion BKWSixRemainder BKWCoreClock
open BKWCutSearch BKWFullAlgorithm BKWInducedTotal BKWBridgeGlue BKWSixBoundary BKWCoreAlgorithm
variable {n m q : ℕ}

def fits (q : ℕ) {α : Type} : Program α → Prop
  | .done _ => True
  | .ask i ls next => (BKWMatchingWire.encode i ls).length ≤ 16*(2*q+2)^2 ∧ ∀ b, fits q (next b)

theorem fits_seq (x : Program α) {f : α → Program β} (hx : fits q x) (hf : ∀ a, fits q (f a)) : fits q (seq x f) := by
  induction x with
  | done a => exact hf a
  | ask i ls next ih => exact ⟨hx.1,fun b => ih b (hx.2 b)⟩

theorem fits_delete (hn : n ≤ q) (ls keep : List (Pair n)) (hk : keep.length ≤ q) :
    fits q (deleteRows ls keep) := by
  induction ls generalizing keep with
  | nil => trivial
  | cons e es ih =>
    let drop := keep.filter (· != e)
    have le : drop.length ≤ q := (List.length_filter_le ..).trans hk
    refine ⟨(BKWMatchingWire.encoded_size n drop).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),?_⟩
    intro b; cases b
    · exact ih keep hk
    · exact ih drop le

theorem fits_factor (G : Multi n m) (sz : (m*2+n*2)^2 ≤ q) : fits q (findFactor G) := by
  have hn : m*2+n*2 ≤ q := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans sz
  exact fits_seq _ (fits_delete hn _ _ ((BKWQueryClock.rows_bound G).trans sz)) (fun _ => trivial)

theorem fits_kernel (G : Multi n m) (D) (two : 2 ≤ D) (lim : width (n+m+D) ≤ q) : fits q (kernel G D two) := by
  by_cases e : D = 2
  · subst D; trivial
  by_cases f : D = 3
  · subst D
    have port := (sizes G 3 lim).2.1
    by_cases good : ordinary G (cyclic G)
    · simp [kernel,good,fits]
    · cases h : BKWVariableLists.decode (BKWVertexTheorem.table G (palette n 3)) with
      | none => simp [kernel,good,h,fits]
      | some v =>
        simp only [kernel,dif_neg (by decide : ¬3=2),dif_pos rfl,if_neg good,h]
        exact fits_seq _ (fits_factor _ port) (fun _ => trivial)
  · simp only [kernel,dif_neg e,dif_neg f]
    exact fits_seq _ (fits_factor _ (sizes G D lim).2.1) (fun _ => trivial)

theorem fits_tree (D) (two : 2 ≤ D) (fuel : ℕ) (G : Multi n m) (lim : width (n+m+D) ≤ q) :
    fits q (tree D two fuel G) := by
  induction fuel generalizing n m with
  | zero => trivial
  | succ k ih =>
    cases h : cuts G with
    | none => simpa only [tree,h] using fits_kernel G D two lim
    | some T =>
      let s := side T
      have c (b : Bool) : fits q (tree D two k (induced G (shore s b))) := by
        apply ih
        have len := BKWTreeClock.partition_size s
        have ln : (vertices (shore s b)).length ≤ n := by cases b <;> omega
        have r := BKWSixClock.remaining_le (delete G (shore s b))
        exact (width_mono (by omega)).trans lim
      simp only [tree,h]
      exact fits_seq _ (c false) (fun _ => fits_seq _ (c true) (fun _ => trivial))

end MathPapers.Combinatorics.BKWQueryBudget
