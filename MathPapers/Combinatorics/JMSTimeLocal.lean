import MathPapers.Combinatorics.JMSTimeBudget

/-! Charges per local extension. Full rectangular scans use the existing BKW phase.
The polynomial factors count generated candidates, local transitions and search probes. -/
namespace MathPapers.Combinatorics.JMSTimeLocal
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWVariableLists
  JMSRingFrame JMSTimeBudget BKWSixClock
variable {n m k q : ℕ}

def clusterCost (q : ℕ) (D : Active n m) (V : Input n ℕ) (E : Input m ℕ) :=
  ((JMSLocalEnumerate.all (lists V E) (JMSLocalEnumerate.indices D)).length + 1) * phase q

def clusterCap (q : ℕ) := ((q+1)^5 + 1)*phase q

theorem cluster_bound (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E)
    (D : Active n m) (size : D.card ≤ 5) : clusterCost q D V E ≤ clusterCap q :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ (JMSLocalEnumerate.trials D _ size (width V E small)))

def cycleCost {G : Multi n m} (F : Frame G k) (V : Input n ℕ) (E : Input m ℕ) (w : Table n m ℕ) :=
  let L := lists V E
  JMSDPWork.ticks F.z (JMSLocalCubic.row F L w 0) (JMSLocalCubic.row F L w 1) (JMSLocalCubic.row F L w 2)

theorem cycle_bound {G : Multi n m} (F : Frame G k) (V : Input n ℕ) (E : Input m ℕ) (w : Table n m ℕ)
    (small : Small q V E) : cycleCost F V E w ≤ JMSDPWork.cap q q := by
  have length : k+3 ≤ n := by simpa [JMSRingShortest.Circ] using Fintype.card_le_of_injective _ F.best.1.1
  have le : k ≤ q := by have := small.1; omega
  have sub : JMSDPWork.Width q (JMSLocalCubic.row F (lists V E) w 0)
      (JMSLocalCubic.row F (lists V E) w 1) (JMSLocalCubic.row F (lists V E) w 2) :=
    fun i => ⟨available G V E small _ _ _,available G V E small _ _ _,available G V E small _ _ _⟩
  apply (JMSDPWork.time_bound F.z _ _ _ sub).trans
  unfold JMSDPWork.cap JMSDPClock.bound
  gcongr

theorem walk_bound (G : Multi n m) (hn : n ≤ q) (hm : m ≤ q) :
    JMSWalkWork.ticks G n ≤ JMSWalkWork.cap q q := by
  have le : JMSWalkWork.ticks G n ≤ JMSWalkWork.cap n m := JMSWalkWork.time_bound G le_rfl
  apply le.trans
  unfold JMSWalkWork.cap JMSWalkWork.trialCap JMSWalkWork.constructCost
    JMSWalkWork.width JMSDPClock.bound
  gcongr

def layer (q : ℕ) :=
  32*phase q + 2000000*(q+1)^10 + clusterCap q +
    (JMSWalkWork.cap q q + JMSDPWork.cap q q + 1)*phase q

def fuel (q b : ℕ) := (b+1)*layer q

theorem next (q b : ℕ) : fuel q (b+1) = fuel q b + layer q := by
  unfold fuel
  rw [Nat.succ_mul]

end MathPapers.Combinatorics.JMSTimeLocal
