import MathPapers.Combinatorics.JMSTimeCorollary
import MathPapers.Combinatorics.BKWPaletteWork

/-! Trim before relabelling. The common palette has length at most five times the item count. -/
namespace MathPapers.Combinatorics.JMSCodecPalette
open BKWVariableLists BKWTrimRows BKWColorLabels BKWPaletteWork
variable {n m h : ℕ} {C : Type*} [DecidableEq C]

def palette (V : Input n C) (E : Input m C) (H : Input h C) :=
  support (table 5 V) ++ support (table 5 E) ++ support (table 4 H)

theorem parts (V : Input n C) (E : Input m C) (H : Input h C) :
    support (table 5 V) ⊆ palette V E H ∧ support (table 5 E) ⊆ palette V E H ∧
    support (table 4 H) ⊆ palette V E H :=
  ⟨fun _ a => List.mem_append_left _ (List.mem_append_left _ a),
   fun _ a => List.mem_append_left _ (List.mem_append_right _ a),fun _ a => List.mem_append_right _ a⟩

theorem length (V : Input n C) (E : Input m C) (H : Input h C) :
    (palette V E H).length ≤ 5*(n+m+h) := by
  simp only [palette,List.length_append,support_length]
  have := trimmed_entries 5 V
  have := trimmed_entries 5 E
  have := trimmed_entries 4 H
  omega

def number (S : List C) (k : ℕ) (V : Input n C) := encode S (table k V)

theorem room (S : List C) (k : ℕ) (V : Input n C) (sub : support (table k V) ⊆ S) (i) :
    k ≤ ((number S k V).get i).toFinset.card ↔ k ≤ (V.get i).toFinset.card := by
  rw [number,cardinal S _ sub,BKWTrimRows.read,kept,le_min_iff]
  simp

theorem small (S : List C) (k : ℕ) (V : Input n C) :
    entryCount (number S k V) ≤ n*k :=
  BKWSixClock.entry_bound _ _ fun i => by simpa [number,encoded_row] using width k V i

theorem budget (V : Input n C) (E : Input m C) (H : Input h C) :
    JMSTimeBudget.input (number (palette V E H) 5 V) (number (palette V E H) 5 E)
      (number (palette V E H) 4 H) ≤ 6*(n+m+h)+1 := by
  have := small (palette V E H) 5 V
  have := small (palette V E H) 5 E
  have := small (palette V E H) 4 H
  unfold JMSTimeBudget.input
  omega

end MathPapers.Combinatorics.JMSCodecPalette
