import MathPapers.Combinatorics.BKWFullTime

/-! Query dispatch follows one branch. Applying a continuation visits each request
in its left operand once. These extra visits are polynomial even for nested cuts. -/
namespace MathPapers.Combinatorics.BKWProtocolTime
open BKWMatchingInterface BKWQueryProgram BKWQueryBudget BKWFullTime BKWCoreClock BKWTreeClock
open BKWCut BKWCutSearch BKWSixCompletion BKWSixRemainder BKWInducedTotal BKWBridgeGlue BKWSixBoundary BKWCoreAlgorithm
variable {n m q : ℕ}

def drive {M : Type → Type} [Monad M] (peer : (i : ℕ) → List (Pair i) → M Bool) : Program α → M α
  | .done a => pure a
  | .ask i rows next => do
    let yes ← peer i rows
    drive peer (next yes)

theorem drive_id (d : Decision) (p : Program α) : drive (M := Id) d p = eval d p := by
  induction p with
  | done => rfl
  | ask i ls next ih => exact ih _

theorem drive_correct (d : Decision) (ok : correct d) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    ∃ w, drive (M := Id) d (tree _ two (n+1) G) = some w ∧ ordinary G w := by
  rw [drive_id]; exact program_correct d ok G two

def calls (d : Decision) : Program α → ℕ
  | .done _ => 0
  | .ask i ls next => calls d (next (d i ls))+1

theorem seq_calls (d : Decision) (x : Program α) (f : α → Program β) :
    calls d (seq x f) = calls d x+calls d (f (eval d x)) := by
  induction x with
  | done => simp [seq,calls,eval]
  | ask i ls next ih => change calls d (seq (next (d i ls)) f)+1 = _; rw [ih]; simp only [calls,eval]; omega

theorem delete_calls (d : Decision) (xs keep : List (Pair n)) : calls d (deleteRows xs keep) = xs.length := by
  induction xs generalizing keep with
  | nil => rfl
  | cons e xs ih => exact congrArg (· + 1) (ih _)

theorem factor_calls (d : Decision) (G : Multi n m) : calls d (findFactor G) = (BKWFactorSearch.rows G).length := by
  simp [findFactor,seq_calls,delete_calls,calls]

theorem kernel_calls (d : Decision) (G : Multi n m) (D) (two : 2 ≤ D) (lim : width (n+m+D) ≤ q) :
    calls d (kernel G D two) ≤ q := by
  by_cases e : D=2
  · subst D; exact Nat.zero_le _
  by_cases f : D=3
  · subst D
    have le := (BKWQueryClock.rows_bound (complete G (deficit G 3))).trans (sizes G 3 lim).2.1
    by_cases good : ordinary G (cyclic G)
    · simp [kernel,good,calls]
    · cases hv : BKWVariableLists.decode (BKWVertexTheorem.table G (palette n 3)) <;>
        simp [kernel,good,hv,seq_calls,calls,factor_calls,le]
  · simpa only [kernel,dif_neg e,dif_neg f,seq_calls,calls,Nat.add_zero,factor_calls] using
      (BKWQueryClock.rows_bound (complete G (deficit G D))).trans (sizes G D lim).2.1

def dispatch (d : Decision) (D) (two : 2 ≤ D) : ℕ → {i j : ℕ} → Multi i j → ℕ
  | 0,_,_,_ => 1
  | fuel+1,_,_,G =>
    match cuts G with
    | none => 6*(calls d (kernel G D two)+1)
    | some T =>
      let s := side T
      let l := induced G (shore s false)
      let r := induced G (shore s true)
      dispatch d D two fuel l + dispatch d D two fuel r +
        calls d (tree D two fuel l) + calls d (tree D two fuel r) + 4

theorem tree_visits (d : Decision) (D) (two : 2 ≤ D) (fuel : ℕ) (G : Multi n m) (lim : width (n+m+D) ≤ q) :
    calls d (tree D two fuel G) ≤ mass n*q ∧ dispatch d D two fuel G ≤ (fuel+1)*(mass n*(6*(q+1))) := by
  induction fuel generalizing n m with
  | zero =>
    have pos := positive_mass n
    constructor
    · exact Nat.zero_le _
    · change 1 ≤ (0+1)*(mass n*(6*(q+1))); nlinarith
  | succ k ih =>
    cases h : cuts G with
    | none =>
      have c := kernel_calls d G D two lim
      have m1 := positive_mass n
      constructor
      · simpa only [tree,h] using c.trans (by simpa using Nat.mul_le_mul_right q m1)
      · simp only [dispatch,h]; nlinarith [Nat.mul_le_mul m1 (show 1 ≤ k+1+1 by omega)]
    | some T =>
      let s := side T
      let L := induced G (shore s false)
      let R := induced G (shore s true)
      have len := partition_size s
      have sz (b : Bool) : width ((vertices (shore s b)).length+(ids (delete G (shore s b))).length+D) ≤ q := by
        have v : (vertices (shore s b)).length ≤ n := by cases b <;> omega
        have e := BKWSixClock.remaining_le (delete G (shore s b))
        exact (width_mono (by omega)).trans lim
      obtain ⟨cl,dl⟩ := ih L (sz false)
      obtain ⟨cr,dr⟩ := ih R (sz true)
      have ms := mass_split s (found G h).1
      constructor
      · simp only [tree,h,seq_calls,calls,Nat.add_zero]
        change calls d (tree D two k L) + calls d (tree D two k R) ≤ _
        rw [ms,Nat.add_mul,Nat.add_mul]; omega
      · simp only [dispatch,h]
        change dispatch d D two k L + dispatch d D two k R + calls d (tree D two k L) + calls d (tree D two k R) + 4 ≤ _
        rw [ms]; ring_nf at cl cr dl dr ⊢; omega

noncomputable def polynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  localPolynomial p + 12*(Polynomial.X+2)^2*(16*(32*(2*Polynomial.X+1)^3+1)^2+1)

theorem program_time (d : Decision) (p : Polynomial ℕ) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    (execution d p G two).clock () + dispatch d _ two (n+1) G ≤ (polynomial p).eval (n+m) := by
  have work := time_bound d p G two
  have path := (tree_visits d _ two (n+1) G (input_fits G)).2
  have bound : mass n ≤ 2*(n+m+2) := by unfold mass; split <;> omega
  have scale := Nat.mul_le_mul (by omega : n+1+1 ≤ n+m+2) (Nat.mul_le_mul_right (6*(rectangle n m+1)) bound)
  have pay : dispatch d _ two (n+1) G ≤ 12*(n+m+2)^2*(rectangle n m+1) := by
    apply path.trans (scale.trans _); ring_nf; exact le_rfl
  simpa [polynomial,rectangle,width] using Nat.add_le_add work pay

end MathPapers.Combinatorics.BKWProtocolTime
