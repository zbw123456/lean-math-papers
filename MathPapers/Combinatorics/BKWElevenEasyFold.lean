import MathPapers.Combinatorics.BKWElevenEasyCycle

/-! Merge two disjoint degree-two columns, keep the edge names,
and discard both temporary vertex colours on expansion. -/
namespace MathPapers.Combinatorics.BKWElevenEasyFold
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWNineRestriction
open BKWCoreInduced BKWCoreSets BKWCoreCircuits BKWElevenCubicFinish BKWDecomposition
open BKWElevenFourTables (rep5)
variable {n m k : ℕ}
set_option maxHeartbeats 1300000
set_option Elab.async false

theorem transfer (G : Multi n m) (H : Multi k m) (π : Fin n → Fin k) (ι : Fin k → Fin n)
    (ends : ∀ e, π (G.first.get e)=H.first.get e ∧ π (G.second.get e)=H.second.get e)
    (retain : ∀ x, ι (π x)≠x → (star G x).card≤2) (ok : mixedChoosable H 6 5) :
    mixedChoosable G 6 5 := by
  classical
  intro V E hv he
  let U : Input k ℕ := Vector.ofFn (fun x => V.get (ι x))
  obtain ⟨⟨a,b⟩,⟨va,pa⟩,⟨eb,pb⟩,proper⟩ := ok U E
    (fun x => by simpa [U,BKWRegularize.row_get] using hv (ι x)) he
  let A := univ.filter (fun i : Item n m => Sum.elim (fun x => ι (π x)=x) (fun _ => True) i)
  let w := table (fun i : Item n m => some (Sum.elim (fun x => a.get (π x)) b.get i))
  have link (x y) (rel : linked G x y) : linked H (π x) (π y) := by
    rcases rel with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e,Or.inl ⟨(ends e).1.symm,(ends e).2.symm⟩⟩
    · exact ⟨e,Or.inr ⟨(ends e).1.symm,(ends e).2.symm⟩⟩
  have adj (e f) (rel : touch G e f) : touch H e f := by
    simp only [touch,incident,← (ends e).1,← (ends e).2,← (ends f).1,← (ends f).2]
    exact rel.imp (Or.imp (congrArg π) (congrArg π)) (Or.imp (congrArg π) (congrArg π))
  have diff (x e) (h : incident G x e) : b.get e≠a.get (π x) := by
    rcases h with rfl|rfl
    · rw [(ends e).1]
      exact (proper e).1
    · rw [(ends e).2]
      exact (proper e).2
  have old : valid G (lists V E) A w := by
    constructor
    · intro i hi
      rcases i with x|e
      · have eq : ι (π x)=x := by simpa [A] using hi
        refine ⟨a.get (π x),?_,lookup ..⟩
        simpa [lists,U,BKWRegularize.row_get,eq] using va (π x)
      · exact ⟨_,eb e,lookup ..⟩
    · intro i _ j _ rel same
      rcases i with x|e <;> rcases j with y|f <;>
        simp only [w,lookup,Sum.elim_inl,Sum.elim_inr,Option.some.injEq] at same
      · exact pa _ _ (link x y rel) same
      · exact diff x f rel same.symm
      · exact diff y e rel same
      · exact rel.1 (pb _ _ (adj e f rel.2) same)
  apply fill_vertices G V E A w old (fun e => mem_filter.mpr ⟨mem_univ _,trivial⟩)
  intro x out
  have low := retain x (fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have := hv x
  omega

def folded : Multi 10 20 := ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4],
  #v[5,6,7,8,5,6,7,9,5,6,8,9,5,7,8,9,6,7,8,9], by decide⟩

def shrink : Fin 11 → Fin 10 := ![0,1,2,3,4,5,5,6,7,8,9]

def expand : Fin 10 → Fin 11 := ![0,1,2,3,4,5,7,8,9,10]

theorem five : mixedChoosable rep5 6 5 := by
  apply transfer rep5 folded shrink expand (by decide) (by decide)
  let s (i : Fin 10) := decide (5 ≤ i.val)
  have bp : twoColor folded univ s := by
    have d : ∀ e, s (folded.first.get e)≠s (folded.second.get e) := by decide
    rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact d e
    · exact (d e).symm
  have d : maxDegree folded=4 := by decide
  simpa only [d] using BKWTenFinal.mixed folded (by unfold simple Function.Injective; decide) s bp le_rfl

end MathPapers.Combinatorics.BKWElevenEasyFold
