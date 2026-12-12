import MathPapers.Combinatorics.BKWElevenFourMaximal
import MathPapers.Combinatorics.BKWElevenCubicFinish

/-! Restore four uncoloured edges as a bipartite four-cycle.
The auxiliary graph controls conflicts only on the indicated items. -/
namespace MathPapers.Combinatorics.BKWElevenEasyCycle
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreSets BKWCoreCircuits BKWElevenCubicFinish BKWDecomposition
open BKWElevenFourTables (rep0 rep1 side basic)
variable {n m : ℕ}
set_option maxHeartbeats 1300000
set_option Elab.async false

def square : Multi 4 4 := ⟨#v[0,0,1,1],#v[2,3,2,3],by decide⟩

theorem square_bip : ∃ t, twoColor square univ t := by
  let t (i : Fin 4) := decide (2 ≤ i.val)
  have diff : ∀ i, t (square.first.get i)≠t (square.second.get i) := by decide
  refine ⟨t,?_⟩
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact diff e
  · exact (diff e).symm

theorem cycle (G : Multi n m) (L : Item n m → List ℕ)
    (a : Fin 4 → Item n m) (b : Item n m → Fin 4) (inv : ∀ e, b (a e)=e)
    (touches : ∀ e f, conflict G (a e) (a f) → e≠f ∧ touch square e f)
    (room : ∀ e, 2≤(L (a e)).toFinset.card) :
    ∃ w, valid G L (univ.image a) w := by
  let E : Input 4 ℕ := Vector.ofFn (fun e => L (a e))
  have cap : ∀ e, endpointMax square e≤2 := by decide
  obtain ⟨u,_,hm,hp⟩ := BKWShorePrecolor.local_edges square E square_bip
    (fun e => (cap e).trans (by simpa [E,BKWRegularize.row_get] using room e))
  let w := table (fun i => some (u.get (b i)))
  have read (e) : entry w (a e)=some (u.get e) := by simp [w,lookup,inv]
  refine ⟨w,?_,?_⟩
  · intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact ⟨_,by simpa [E,BKWRegularize.row_get] using hm e,read e⟩
  · intro i hi j hj
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    obtain ⟨f,_,rfl⟩ := mem_image.mp hj
    intro rel same
    rw [read,read,Option.some.injEq] at same
    exact (touches e f rel).1 (hp _ _ (touches e f rel).2 same)

def keep : Nodes 11 := (univ.erase 5).erase 6

def slot (e : Fin 4) : Item 11 20 := .inr (![0,1,4,5] e)

def index : Item 11 20 → Fin 4
  | .inl _ => 0
  | .inr e => if e=1 then 1 else if e=4 then 2 else if e=5 then 3 else 0

def base := active rep0 keep

def rest := univ.image slot

theorem first : mixedChoosable (induced rep0 keep) 6 5 :=
  BKWTenFivePeel.base rep0 (basic 0).1 side (basic 0).2.1 (basic 0).2.2.le keep (by decide)

theorem zero : mixedChoosable rep0 6 5 := by
  intro V E hv he
  obtain ⟨⟨a,b⟩,ok⟩ := first (takeInput keep V) (takeInput (rows rep0 keep) E)
    (fun x => by simpa using hv (embed keep x)) (fun e => by simpa using he (embed (rows rep0 keep) e))
  let L := lists V E
  obtain ⟨w,old⟩ : ∃ w, valid rep0 L base w := ⟨_,seed_valid rep0 keep V E a b ok⟩
  have cap : ∀ e, (neighbors rep0 base (slot e)).card≤3 := by decide
  have budget (e) : 2≤(free rep0 L base w (slot e)).toFinset.card := by
    have d := cap e
    have h : 5≤(L (slot e)).toFinset.card := he _
    have := free_card rep0 L base w (slot e)
    omega
  obtain ⟨t,new⟩ := cycle rep0 _ slot index (by decide) (by decide) budget
  have dis : Disjoint base rest := by decide
  obtain ⟨u,good⟩ := merge rep0 L base rest w t dis old new
  apply fill_vertices rep0 V E _ u good (by decide)
  have small : ∀ x, Sum.inl x∉base∪rest → (star rep0 x).card≤2 := by decide
  intro x out
  have := small x out
  have := hv x
  omega

theorem one : mixedChoosable rep1 6 5 :=
  BKWTenFivePeel.peel rep1 (basic 1).1 side (basic 1).2.1 (basic 1).2.2.le keep
    (by decide) [.inr 3,.inr 7,.inr 0,.inr 1,.inl 5,.inl 6] (by decide)

end MathPapers.Combinatorics.BKWElevenEasyCycle
