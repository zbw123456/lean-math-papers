import MathPapers.Combinatorics.BKWTheoremSeven
import MathPapers.Combinatorics.BKWPieceClock

/-! Sequential clock for (5). The loops over cutoffs, pruning rounds and
high vertices are separate. One rectangular allowance covers a finite row
predicate (degree counts, set membership, palette deduplication). -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWSevenSearchTime
open Finset BKWCut BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenAlternator BKWSevenPrune BKWSevenSearch
open BKWVertexClock BKWSixClock BKWPieceClock
variable {n m q : ℕ} {C : Type*} [DecidableEq C]

def passes (k c : ℕ) := (k+1)*(c+3)

def findM (xs : List α) (test : α → Bool) (work : ∀ a, Meter c (test a)) (lim : xs.length ≤ k) :
    Meter (passes k c) (xs.find? test) :=
  up (seekM test work xs) (Nat.mul_le_mul_right _ (Nat.add_le_add_right lim 1))

def probes (q : ℕ) := passes q (phase q)

def pruneStep (q : ℕ) := probes q+phase q+4

def pruneM (G : Multi n m) (A : Finset (Fin m)) (N d) (sz : n ≤ q) :
    (j : ℕ) → (W : Finset (Fin n)) → Meter (iterCap j (pruneStep q)) (prune G A N d j W)
  | 0,W => up (charge 1 W) (by simp [iterCap])
  | j+1,W => by
    let pred := fun w => decide (bad G A N d W w)
    let query := findM (List.finRange n) pred (fun w => scan q (pred w)) (by simpa using sz)
    let cont (o : Option (Fin n)) : Meter (phase q+iterCap j (pruneStep q)+1)
        (match o with | none => W | some w => prune G A N d j (W.erase w)) := by
      cases o with
      | none => exact up (charge 1 W) (by omega)
      | some w => exact bindM (scan q (W.erase w)) (pruneM G A N d sz j)
    exact up (bindM query cont) (by simp only [iterCap,Nat.succ_mul,pruneStep,probes]; omega)

def candidateCap (q : ℕ) := phase q+iterCap q (pruneStep q)+1+phase q+1

def candidateM (G : Multi n m) (S : Active n m) (N d) (sz : n ≤ q) :
    Meter (candidateCap q) (candidate G S N d) := by
  let A := edges S
  let run := bindM (scan q (high G A N d)) fun W => up (pruneM G A N d sz n W)
    (show iterCap n (pruneStep q) ≤ iterCap q (pruneStep q) from Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1))
  exact bindM run fun W => scan q (rows G A (inside G A d W),BKWSevenBlock.sideOf (inside G A d W))

def searchCap (q : ℕ) := phase q+passes (q+1) (candidateCap q+phase q+1)+1

def searchM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (N) (hn : n≤q) (hm : m≤q) :
    Meter (searchCap q) (search G L S N) := by
  let xs : {xs : List ℕ // xs.length ≤ q+1} := ⟨List.range (m+1),by simp; omega⟩
  let test := fun d => decide (usable G L S (candidate G S N d))
  exact bindM (scan q xs) fun ys => findM ys.val test
    (fun d => bindM (candidateM G S N d hn) fun c => scan q (decide (usable G L S c))) ys.property

def firstM (G : Multi n m) (L : Item n m → List C) (S : Active n m) (sz : n+m≤q) :
    Meter (phase q+probes q+1) (first G L S) := by
  let xs : {xs : List (Item n m) // xs.length≤q} := ⟨items n m,by simpa [items] using sz⟩
  exact bindM (scan q xs) fun ys => findM ys.val _ (fun t => scan q (decide (safe G L S t))) ys.property

def tilesCap (q : ℕ) := phase q+passes (q*q*q) (phase q)+1

def tileM (G : Multi n m) (S : Active n m) (hn : n≤q) (hm : m≤q) :
    Meter (tilesCap q) (BKWSevenFour.findTile G S) := by
  let xs : {xs : List (Fin n × Fin m × Fin m) // xs.length≤q*q*q} := ⟨BKWSevenFour.triples n m,by
    simp [BKWSevenFour.triples,Nat.mul_assoc]; gcongr⟩
  exact bindM (scan q xs) fun ys => findM ys.val _ (fun (u,e,f) => scan q (decide (BKWSevenDiamond.occurs G S u e f))) ys.property

end MathPapers.Combinatorics.BKWSevenSearchTime
