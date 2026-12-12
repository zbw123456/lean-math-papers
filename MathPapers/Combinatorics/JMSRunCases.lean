import MathPapers.Combinatorics.JMSRunTable

/-! The three proper-row reductions, each evaluating the recursive call once. -/
namespace MathPapers.Combinatorics.JMSRunCases
open Finset BKWCut BKWVertexGraph BKWSevenPaint BKWSevenState BKWVariableLists
  BKWShannon JMSRunTable BKWCrownMultiCounts
variable {n m : ℕ}

def light (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (recall : Recurse G V E) (x : Fin n) (e : Fin m)
    (hit : incident G x e) (low : (BKWCut.star G x).card ≤ 2) : Answer G V E :=
  let w := JMSRunTable.restrict G V E recall (JMSLocalLight.kept x e) (JMSLocalLight.hold G hit)
    (JMSLocalLight.smaller x e)
  finish G V E _ (JMSLocalLight.correct G _ (supply V E hv he) hit low cap w.val w.property)

theorem smaller (G : Multi n m) (x y : Fin n) (e : Fin m) :
    edges (JMSLocalParallel.deleted G x y e)ᶜ ≠ univ := by
  intro eq
  have mem : e ∈ edges (JMSLocalParallel.deleted G x y e)ᶜ := by rw [eq]; exact mem_univ _
  simp [edges,JMSLocalParallel.deleted] at mem

def parallel (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (cap : maxDegree G ≤ 3) (recall : Recurse G V E) (x y : Fin n) (e : Fin m)
    (link : linked G x y) (hit : incident G x e) (far : ¬ incident G y e)
    (double : mult G x y = 2) : Answer G V E :=
  let D := JMSLocalParallel.deleted G x y e
  let L := lists V E
  let w := JMSRunTable.restrict G V E recall Dᶜ (BKWCrownBundle.holds G hit) (smaller G x y e)
  let a := JMSLocalPaint.pick G L D w.val
  let found := JMSLocalParallel.success G link hit far double cap L (supply V E hv he) w.val
  let someA : a.isSome := by obtain ⟨f,eq⟩ := found; exact Option.isSome_iff_exists.mpr ⟨f,eq⟩
  let f := a.get someA
  finish G V E (JMSLocalPaint.paint D w.val f)
    (JMSLocalPaint.correct G L D w.val w.property (Option.some_get someA).symm)

def cubic (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (hv : Wide V) (he : Wide E)
    (recall : Recurse G V E) (non : 0 < n) (hs : BKWRectangleSubgraphs.simple G)
    (reg : ∀ x, (BKWCut.star G x).card = 3) : Answer G V E :=
  let F := (JMSWalkFrame.build G non hs reg).2
  let D := JMSPasteLayout.deleted F
  let L := lists V E
  let w := JMSRunTable.restrict G V E recall Dᶜ (JMSPasteLayout.preserve F)
    (JMSPasteLayout.proper_subset F)
  let a := JMSLocalCubic.solve F L w.val
  let found := JMSLocalCubic.success F L w.val (supply V E hv he)
  let someA : a.isSome := Option.isSome_iff_exists.mpr found
  let f := a.get someA
  finish G V E (JMSLocalPaint.paint D w.val (JMSLocalCubic.recover F f))
    (JMSLocalCubic.correct F L w.val w.property (Option.some_get someA).symm)

end MathPapers.Combinatorics.JMSRunCases
