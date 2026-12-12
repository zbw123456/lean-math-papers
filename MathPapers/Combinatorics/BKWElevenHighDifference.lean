import MathPapers.Combinatorics.BKWElevenHighEnd
import Mathlib.Tactic.Ring

/-! The fifth finite difference of a monic polynomial of degree six. -/
namespace MathPapers.Combinatorics.BKWElevenHighDifference
open BKWHostSixLight
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def term (a b c d e f t : Int) := (t-a)*((t-b)*((t-c)*((t-d)*((t-e)*((t-f)*1)))))

theorem difference (a b c d e f : Int) :
    -1 * term a b c d e f 0 + 5 * term a b c d e f 1 + -10 * term a b c d e f 2 +
      10 * term a b c d e f 3 + -5 * term a b c d e f 4 + 1 * term a b c d e f 5 =
      120 * (15 - (a+b+c+d+e+f)) := by
  unfold term
  ring

theorem clean (w z : Int) : (if w=0 then 0 else w*z) = w*z := by
  split <;> simp_all

theorem step (a b c d e f : Nat) (rows : List Row) (p : List Int) (z : Int)
    (rest : ∀ j : Int, scan rows (j::p) = z) :
    scan ((5,[a,b,c,d,e,f])::rows) p =
      120 * (15 - (p[a]!+p[b]!+p[c]!+p[d]!+p[e]!+p[f]!)) * z := by
  rw [scan,foldSix]
  simp only [clean,rest,←Int.add_mul]
  exact congrArg (· * z) (difference p[a]! p[b]! p[c]! p[d]! p[e]! p[f]!)

def small (a b c d t : Int) := (t-a)*((t-b)*((t-c)*((t-d)*1)))

theorem difference3 (a b c d : Int) :
    -1 * small a b c d 0 + 3 * small a b c d 1 + -3 * small a b c d 2 +
      1 * small a b c d 3 + 0 * small a b c d 4 + 0 * small a b c d 5 =
      6 * (6 - (a+b+c+d)) := by
  unfold small
  ring

theorem step3 (a b c d : Nat) (rows : List Row) (p : List Int) (z : Int)
    (rest : ∀ j : Int, scan rows (j::p) = z) :
    scan ((3,[a,b,c,d])::rows) p =
      6 * (6 - (p[a]!+p[b]!+p[c]!+p[d]!)) * z := by
  rw [scan,foldSix]
  simp only [clean,rest,←Int.add_mul]
  exact congrArg (· * z) (difference3 p[a]! p[b]! p[c]! p[d]!)

end MathPapers.Combinatorics.BKWElevenHighDifference
