import MathPapers.Combinatorics.BKWCrownSplitFirst

/-! Compact a chosen set of rows, keeping every vertex, including isolates. -/
namespace MathPapers.Combinatorics.BKWCrownEdgeRows
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenPaint BKWSevenState
  BKWCoreTransfer BKWCoreInduced BKWVariableLists BKWTotalColoring BKWRectangleSubgraphs
  BKWSevenChoice BKWCrownNumbersPalette CGMNReplacementBounds
variable {n m k : ℕ} {C : Type*}

def select (G : Multi n m) (A : Nodes m) : Multi n (size A) where
  first := restrictValues A G.first
  second := restrictValues A G.second
  distinct e := by simpa only [restrict_get] using G.distinct (embed A e)

@[simp]
theorem left (G : Multi n m) (A : Nodes m) (e) :
    (select G A).first.get e = G.first.get (embed A e) := restrict_get ..

@[simp]
theorem right (G : Multi n m) (A : Nodes m) (e) :
    (select G A).second.get e = G.second.get (embed A e) := restrict_get ..

theorem select_simple (G : Multi n m) (A : Nodes m) (hs : simple G) : simple (select G A) := by
  intro e f eq
  apply (embed A).injective
  apply hs
  simpa only [left,right] using eq

theorem select_ordinary (G : Multi n m) (A : Nodes m) (h : ordinaryColorable G k) :
    ordinaryColorable (select G A) k := by
  obtain ⟨⟨v,c⟩,ok⟩ := h
  refine ⟨(v,restrictValues A c),⟨ok.1.1,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro x y ⟨e,he⟩
    exact ok.1.2 x y ⟨embed A e,by simpa only [left,right] using he⟩
  · intro e
    simpa [palette,Vector.get,restrictValues] using ok.2.1.1 (embed A e)
  · intro e f t eq
    exact (embed A).injective (ok.2.1.2 _ _ (by simpa only [touch,incident,left,right] using t)
      (by simpa only [restrict_get] using eq))
  · intro e
    simpa only [restrict_get,left,right] using ok.2.2 (embed A e)

def partialTable (A : Nodes m) (v : Vector C n) (c : Vector C (size A)) : Table n m C :=
  table (Sum.elim (fun x => some (v.get x))
    (fun e => if h : e ∈ A then some (c.get (index A e h)) else none))

theorem back (G : Multi n m) (S : Active n m) (pres : held G S)
    (V : Input n C) (E : Input m C) (v c)
    (ok : totalLegal (select G (edges S)) V (takeInput (edges S) E) (v,c)) :
    valid G (lists V E) S (partialTable (edges S) v c) := by
  let A := edges S
  have row {e} (he : Sum.inr e ∈ S) : e ∈ A := mem_filter.mpr ⟨mem_univ _,he⟩
  have point (x) : entry (partialTable A v c) (.inl x) = some (v.get x) := by simp [partialTable,lookup]
  have line {e} (he : Sum.inr e ∈ S) :
      entry (partialTable A v c) (.inr e) = some (c.get (index A e (row he))) := by
    simp [partialTable,lookup,row he]
  have inc {x e} (he : Sum.inr e ∈ S) (hit : incident G x e) :
      entry (partialTable A v c) (.inr e) ≠ entry (partialTable A v c) (.inl x) := by
    rw [line he,point]
    have ends := ok.2.2 (index A e (row he))
    simp only [A,left,right,embed_index] at ends
    rcases hit with rfl | rfl
    · exact fun eq => ends.1 (Option.some.inj eq)
    · exact fun eq => ends.2 (Option.some.inj eq)
  constructor
  · rintro (x|e) h
    · exact ⟨_,ok.1.1 x,point x⟩
    · refine ⟨_,?_,line h⟩
      simpa only [A,take_get,embed_index,lists,Sum.elim_inr] using ok.2.1.1 (index A e (row h))
  · rintro (x|e) a (y|f) b h
    · rw [point,point]
      intro eq
      refine ok.1.2 x y ?_ (Option.some.inj eq)
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
      · exact ⟨index A i (row (pres i a b)),Or.inl (by simp [A])⟩
      · exact ⟨index A i (row (pres i b a)),Or.inr (by simp [A])⟩
    · exact (inc b h).symm
    · exact inc a h
    · rw [line a,line b]
      intro eq
      have same := ok.2.1.2 (index A e (row a)) (index A f (row b))
        (by simpa only [A,touch,incident,left,right,embed_index] using h.2) (Option.some.inj eq)
      exact h.1 (by simpa using congrArg (embed A) same)

end MathPapers.Combinatorics.BKWCrownEdgeRows
