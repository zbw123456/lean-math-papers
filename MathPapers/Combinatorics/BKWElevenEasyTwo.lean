import MathPapers.Combinatorics.BKWElevenEasyAnchor
import MathPapers.Combinatorics.BKWElevenEasyGrid

/-! Colour the hard four-by-four remainder, then the path at the
two easy columns, using the reserved colour at the last edge. -/
namespace MathPapers.Combinatorics.BKWElevenEasyTwo
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenCubicFinish
open BKWElevenFourTables (rep2)
open BKWElevenEasyAnchor BKWElevenEasyGrid
set_option maxHeartbeats 1300000
set_option Elab.async false

def body := univ.image slot

theorem grid (L : Obj → List ℕ) (room : ∀ i, rank i < (L (slot i)).toFinset.card) :
    ∃ t, valid rep2 L body t := by
  obtain ⟨f,mem,sep⟩ := BKWCubicGrid.choose_slots rank pairs (by decide)
    (by rw [coefficient_value]; decide) (fun i => (L (slot i)).toFinset) room
  let t := table (fun i => some (f (position i)))
  have read (i) : entry t (slot i)=some (f i) := by simp [t,lookup,inverse]
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,List.mem_toFinset.mp (mem i),read i⟩
  · intro x hx y hy rel
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [read,read,ne_eq,Option.some.injEq]
    exact sep i j (conflicts i j rel)

def hard := starter∪body

theorem build (L : Obj → List ℕ) (c : ℕ) (room : ∀ x, BKWPartialHost.need 6 5 x≤(L x).toFinset.card) :
    ∃ u, valid rep2 (trim L c) hard u := by
  obtain ⟨w,old⟩ := BKWElevenEasyAnchor.start L c (fun e => room (.inr e))
  have cap : ∀ i, slot i≠root ∧ rank i + (neighbors rep2 starter (slot i)).card <
      BKWPartialHost.need 6 5 (slot i) := by decide
  have enough (i) : rank i < (free rep2 (trim L c) starter w (slot i)).toFinset.card := by
    obtain ⟨ne,d⟩ := cap i
    have same : trim L c (slot i)=L (slot i) := if_neg ne
    have a := free_card rep2 (trim L c) starter w (slot i)
    rw [same] at a
    have := room (slot i)
    omega
  obtain ⟨t,new⟩ := grid _ enough
  exact merge rep2 (trim L c) starter body w t (by decide) old new

def step1 : Active 11 20 := insert (.inr 4) hard

def step2 : Active 11 20 := insert (.inr 8) step1

def step3 : Active 11 20 := insert (.inr 1) step2

theorem path (L : Obj → List ℕ) (c : ℕ) (room : ∀ x, BKWPartialHost.need 6 5 x≤(L x).toFinset.card)
    (m : c∈L root) (guard : c∉L skip ∨ 6≤(L skip).toFinset.card) :
    ∃ t, valid rep2 L (step3∪{skip}) t := by
  obtain ⟨w,ok⟩ := build L c room
  have he (e) : 5≤(trim L c (.inr e)).toFinset.card := by
    rw [BKWElevenEasyAnchor.trim,if_neg (show (Sum.inr e : Obj)≠root by simp [root])]
    exact room (.inr e)
  have a := BKWSevenPaint.extend rep2 (trim L c) hard (.inr 4) w ok (by decide)
    ((by decide : (neighbors rep2 hard (.inr 4)).card<5).trans_le (he 4))
  have b := BKWSevenPaint.extend rep2 (trim L c) step1 (.inr 8) _ a (by decide)
    ((by decide : (neighbors rep2 step1 (.inr 8)).card<5).trans_le (he 8))
  have d := BKWSevenPaint.extend rep2 (trim L c) step2 (.inr 1) _ b (by decide)
    ((by decide : (neighbors rep2 step2 (.inr 1)).card<5).trans_le (he 1))
  exact BKWElevenEasyAnchor.last L c m guard (room skip) step3 _ d (by decide) (by decide) (by decide)

theorem two : mixedChoosable rep2 6 5 := by
  intro V E hv he
  let L := lists V E
  have room (x) : BKWPartialHost.need 6 5 x≤(L x).toFinset.card := by
    cases x with
    | inl i => exact hv i
    | inr e => exact he e
  obtain ⟨c,m,h⟩ := BKWElevenEasyAnchor.choose L (room root)
  obtain ⟨t,ok⟩ := path L c room m h
  apply fill_vertices rep2 V E _ t ok (by decide)
  have small : ∀ x, Sum.inl x∉step3∪{skip} → (star rep2 x).card≤2 := by decide
  intro x out
  have := small x out
  have := hv x
  omega

end MathPapers.Combinatorics.BKWElevenEasyTwo
