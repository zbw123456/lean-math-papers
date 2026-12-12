import MathPapers.Combinatorics.BKWThresholdDrop

/-! Any failure yields a stable failure of the same maximum degree. -/
namespace MathPapers.Combinatorics.BKWThresholdStable
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreInduced BKWCoreReduction
  BKWThresholdKernel BKWThresholdTransfer BKWSectionSevenQuestions BKWNineRestriction
  BKWThresholdDrop BKWThresholdPeel
variable {n m D : ℕ}

def Bad (G : Multi n m) (D : ℕ) :=
  Bip G ∧ maxDegree G = D ∧ ¬ mixedChoosable G (D+2) (D+1)

def Fixed (G : Multi n m) (D : ℕ) := Stable G (D+2) (D+1) univ

theorem bad_kernel (G : Multi n m) (bad : Bad G D) : Bad (graph G (D+2) (D+1)) D :=
  ⟨inherited G bad.1 _ _,maximum G bad.1 bad.2.1.le bad.2.2,fun ok => bad.2.2 ((iff_kernel ..).mpr ok)⟩

theorem reduce_bad (G : Multi n m) (bad : Bad G D) :
    ∃ k l, k ≤ n ∧ l ≤ m ∧ ∃ H : Multi k l, Bad H D ∧ Fixed H D := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    let S := kernel G (D+2) (D+1)
    by_cases eq : S = univ
    · have h : Stable G (D+2) (D+1) S := (greatest G _ _).1
      rw [eq] at h
      exact ⟨n,m,le_rfl,le_rfl,G,bad,h⟩
    obtain ⟨k,l,kn,lm,H,h,f⟩ := ih (size S) (shrink eq) _ (bad_kernel G bad)
    exact ⟨k,l,kn.trans (size_le _),lm.trans (size_le _),H,h,f⟩

theorem large (G : Multi n m) (bad : Bad G D) : 3 ≤ D := by
  by_contra! h
  exact bad.2.2 (small G bad.1 (by rw [bad.2.1]; omega) bad.2.1.le)

def Question : Prop :=
  ∀ {k l D : ℕ} (H : Multi k l), Bip H → maxDegree H = D → 3 ≤ D →
    Fixed H D → mixedChoosable H (D+2) (D+1)

theorem iff_fixed : (∀ {i j : ℕ} (H : Multi i j), Bip H → mixedChoosable H (maxDegree H+2) (maxDegree H+1)) ↔ Question := by
  constructor
  · intro h k l D H bp hd _ _
    subst D
    exact h H bp
  · intro h n m G bp
    by_contra no
    obtain ⟨_,_,_,_,H,bad,f⟩ := reduce_bad G ⟨bp,rfl,no⟩
    exact bad.2.2 (h H bad.1 bad.2.1 (large H bad) f)

end MathPapers.Combinatorics.BKWThresholdStable
