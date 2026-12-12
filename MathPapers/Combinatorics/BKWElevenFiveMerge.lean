import MathPapers.Combinatorics.BKWElevenFiveHosts
import MathPapers.Combinatorics.BKWFiveFive

/-! When at most two columns are deficient, merge those columns.
Keep the larger column vertex when needed and restore the small vertices last. -/
namespace MathPapers.Combinatorics.BKWElevenFiveMerge
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWElevenFivePartitions BKWElevenFiveHosts BKWPartialHost BKWCubicTenPeel

def collapse : Item 11 25 → Item 10 25 :=
  Sum.elim (fun x => .inl (![0,1,2,3,4,5,5,6,7,8,9] x)) Sum.inr

def late (h : Kind) : List (Item 11 25) :=
  if h=2 then [.inl 5,.inl 6] else [.inl 5]

def start (h : Kind) : Active 11 25 := (late h).toFinsetᶜ

theorem injective : ∀ h : Kind, h≤2 → ∀ i∈start h, ∀ j∈start h, collapse i=collapse j → i=j := by decide

set_option maxHeartbeats 2400000 in
theorem compatible : ∀ h : Kind, h≤2 → ∀ i∈start h, ∀ j∈start h, conflict (host h) i j →
    conflict (BKWCompleteBipartite.graph 5 5) (collapse i) (collapse j) := by decide

theorem finish : ∀ h : Kind, h≤2 → passes (host h) 7 6 (start h) (late h) = true := by decide

theorem lists (h : Kind) (small : h≤2) : mixedChoosable (host h) 7 6 := by
  intro V E hv he
  let L := BKWSevenPaint.lists V E
  have room (i) : need 7 6 i ≤ (L i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  have rem (i) (_ : i∈start h) : need 7 6 (collapse i) ≤ (L i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  obtain ⟨c,ok⟩ := on_subset (host h) (start h) (fun i => (L i).toFinset) _ collapse (injective h small)
    (compatible h small) BKWFiveFive.conjecture_C_five_five rem
  have init : valid (host h) L (start h) (table (fun i => some (c i))) := by
    constructor
    · exact fun i hi => ⟨c i,List.mem_toFinset.mp (ok.1 i hi),lookup _ _⟩
    · intro i hi j hj rel
      rw [lookup,lookup]
      exact fun eq => ok.2 i hi j hj rel (Option.some.inj eq)
  have good := restore_valid (host h) 7 6 L room _ _ init _ (finish h small)
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result (host h) V E _ (by simpa [BKWTheoremSeven.start] using good)
  exact ⟨(a,b),legal⟩

end MathPapers.Combinatorics.BKWElevenFiveMerge
