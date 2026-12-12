import MathPapers.Combinatorics.JMSHalfAPI
import MathPapers.Combinatorics.BKWCoreTime
import MathPapers.Combinatorics.JMSDPWork

/-! A single input parameter dominates all recursive dimensions and every raw row width. -/
namespace MathPapers.Combinatorics.JMSTimeBudget
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWVariableLists
  BKWCoreInduced BKWCoreSets JMSRunTable
variable {n m h q : ℕ}

def input (V : Input n ℕ) (E : Input m ℕ) (H : Input h ℕ) :=
  n + m + h + entryCount V + entryCount E + entryCount H + 1

def Narrow (q : ℕ) (V : Input n ℕ) := ∀ i, (V.get i).length ≤ q

def Small (q : ℕ) (V : Input n ℕ) (E : Input m ℕ) :=
  n ≤ q ∧ m ≤ q ∧ Narrow q V ∧ Narrow q E

theorem initial (V : Input n ℕ) (E : Input m ℕ) (H : Input h ℕ) :
    Small (input V E H) V E ∧ h ≤ input V E H ∧ Narrow (input V E H) H ∧
    n+m+1 ≤ input V E H := by
  unfold Small Narrow input
  refine ⟨⟨by omega,by omega,fun i => (row_le V i).trans (by omega),
    fun i => (row_le E i).trans (by omega)⟩,by omega,
    fun i => (row_le H i).trans (by omega),by omega⟩

theorem shrink (V : Input n ℕ) (le : Narrow q V) (S : Nodes n) : Narrow q (takeInput S V) :=
  fun i => by simpa using le (embed S i)

theorem rows (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E) (A : Nodes m) :
    Small q V (takeInput A E) :=
  ⟨small.1,(size_le _).trans small.2.1,small.2.2.1,shrink E small.2.2.2 _⟩

theorem induced (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E) (S : Nodes n) (A : Nodes m) :
    Small q (takeInput S V) (takeInput A E) :=
  ⟨(size_le _).trans small.1,(size_le _).trans small.2.1,
    shrink V small.2.2.1 _,shrink E small.2.2.2 _⟩

theorem width (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E) :
    ∀ i, (lists V E i).length ≤ q := by
  rintro (x|e)
  · exact small.2.2.1 x
  · exact small.2.2.2 e

theorem available (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (small : Small q V E)
    (S : Active n m) (w : Table n m ℕ) (i) :
    (free G (lists V E) S w i).length ≤ q :=
  (List.length_filter_le ..).trans (width V E small i)

end MathPapers.Combinatorics.JMSTimeBudget
