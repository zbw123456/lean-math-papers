import MathPapers.Combinatorics.JMSCodecAPI

/-! Input trimming is linear in raw row length. Relabelling inspects the trimmed palette only. -/
namespace MathPapers.Combinatorics.JMSCodecWork
open Finset BKWVariableLists BKWTrimRows BKWPaletteWork JMSCodecPalette
variable {n m h : ℕ} {C : Type*} [DecidableEq C]

def labelCost (S : List C) (k : ℕ) (V : Input n C) :=
  ∑ i, ((labeled S (table k V)).get i).2

theorem label_bound (S : List C) (k : ℕ) (V : Input n C) :
    labelCost S k V ≤ n + n*k*(S.length+3) :=
  (cost S (table k V)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (trimmed_entries k V)) _)

def trimCost (V : Input n C) (E : Input m C) (H : Input h C) :=
  charge 5 V + charge 5 E + charge 4 H

def encodeCost (V : Input n C) (E : Input m C) (H : Input h C) :=
  let S := palette V E H
  labelCost S 5 V + labelCost S 5 E + labelCost S 4 H

def passCost (a : ℕ) := 4*(a+1)*(5*a+3)

def raw (V : Input n C) (E : Input m C) (H : Input h C) := entries V + entries E + entries H

def preCap (a s : ℕ) := a+8*s + (a + 5*a*(5*a+3)) + passCost a

def prepare (V : Input n C) (E : Input m C) (H : Input h C) :=
  trimCost V E H + encodeCost V E H + passCost (n+m+h)

theorem trim_bound (V : Input n C) (E : Input m C) (H : Input h C) :
    trimCost V E H ≤ n+m+h+8*raw V E H := by
  have := linear 5 V
  have := linear 5 E
  have := linear 4 H
  unfold trimCost raw
  omega

theorem encode_bound (V : Input n C) (E : Input m C) (H : Input h C) :
    encodeCost V E H ≤ n+m+h + 5*(n+m+h)*(5*(n+m+h)+3) := by
  let S := palette V E H
  have len : S.length ≤ 5*(n+m+h) := JMSCodecPalette.length V E H
  apply (Nat.add_le_add (Nat.add_le_add (label_bound S 5 V) (label_bound S 5 E)) (label_bound S 4 H)).trans
  rw [show n+n*5*(S.length+3)+(m+m*5*(S.length+3))+(h+h*4*(S.length+3)) =
      n+m+h+(n*5+m*5+h*4)*(S.length+3) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

theorem pre_bound (V : Input n C) (E : Input m C) (H : Input h C) :
    prepare V E H ≤ preCap (n+m+h) (raw V E H) :=
  Nat.add_le_add_right (Nat.add_le_add (trim_bound V E H) (encode_bound V E H)) _

end MathPapers.Combinatorics.JMSCodecWork
