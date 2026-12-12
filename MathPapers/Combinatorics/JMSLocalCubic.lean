import MathPapers.Combinatorics.JMSLocalPaint
import MathPapers.Combinatorics.JMSDPSolver
import MathPapers.Combinatorics.JMSWalkFrame

/-! Recover the colour of any deleted item by searching the slot list. -/
namespace MathPapers.Combinatorics.JMSLocalCubic
open Finset BKWCut BKWSevenPaint JMSRingFrame JMSRingShortest JMSCyclePolynomial
  JMSPasteLayout JMSDPSolver JMSLocalPaint
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)

def slots (k : ℕ) : List (Slot (k+1)) := List.finRange (k+3) ×ˢ List.finRange 3

def recover (f : Slot (k+1) → ℕ) (x : Item n m) : ℕ :=
  (((slots k).find? fun p => decide (item F p = x)).map f).getD 0

theorem read (f : Slot (k+1) → ℕ) (p) : recover F f (item F p) = f p := by
  have mem : p ∈ slots k := by rcases p with ⟨i,a⟩; simp [slots]
  unfold recover
  cases h : (slots k).find? (fun q => decide (item F q = item F p)) with
  | none => exact (List.find?_eq_none.mp h p mem (decide_eq_true rfl)).elim
  | some q =>
    have eq := List.find?_some h
    obtain rfl := inj F (of_decide_eq_true eq)
    rfl

variable (L : Item n m → List ℕ) (w : Table n m ℕ)

def row (a : Fin 3) (i : Circ k) := free G L (deleted F)ᶜ w (item F (i,a))

def solve := run F.z (row F L w 0) (row F L w 1) (row F L w 2)

theorem success (supply : ∀ i, 5 ≤ (L i).toFinset.card) : ∃ f, solve F L w = some f := by
  obtain ⟨a,b,c⟩ := JMSPasteFill.budget F L w supply
  obtain ⟨f,h,_⟩ := extend_frame F (row F L w 0) (row F L w 1) (row F L w 2) a b c
  exact ⟨f,h⟩

theorem fits {f} (h : solve F L w = some f) : Fits G L (deleted F) w (recover F f) := by
  obtain ⟨mem,ok,extra⟩ := JMSDPSolver.correct F.z (JMSPatternCases.possible F)
    (row F L w 0) (row F L w 1) (row F L w 2) h
  constructor
  · intro x hx
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hx
    rw [read,List.mem_toFinset]
    fin_cases t
    · exact (mem i).1
    · exact (mem i).2.1
    · exact (mem i).2.2
  · intro x hx y hy link
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    rw [read,read]
    exact JMSPasteConflicts.proper F ok extra p q link

theorem correct (ok : valid G L (deleted F)ᶜ w) {f} (h : solve F L w = some f) :
    valid G L univ (paint (deleted F) w (recover F f)) :=
  paint_ok G L (deleted F) w ok _ (fits F L w h)

end MathPapers.Combinatorics.JMSLocalCubic
