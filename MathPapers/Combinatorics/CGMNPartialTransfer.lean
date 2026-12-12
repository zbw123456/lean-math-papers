import MathPapers.Combinatorics.CGMNPartialEqual
import MathPapers.Combinatorics.CGMNPartialBipartition
import MathPapers.Combinatorics.CGMNBipartiteGap

/-! Transfer an existing mixed list guarantee from the base to the
outside vertices and connector edges of any partial replacement. -/
namespace MathPapers.Combinatorics.CGMNPartialTransfer
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice BKWShannon
open BKWSectionSevenQuestions CGMNPartialGlue CGMNPartialReplacement CGMNReplacementBounds
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def baseRow (L : Vertex R t → Finset ℕ) (k : ℕ) (x : Fin b) :=
  if h : x∈R then range k else L (.inr ⟨x,mem_compl.mpr h⟩)

theorem from_base {v e : ℕ} (baseGood : mixedChoosable G v e) (ht : 3≤t)
    (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (blockV : ∀ x i,t+2≤(L (.inl (x,i))).card)
    (blockE : ∀ (x : ↥R) i j,t+2≤(H (.inl (x,i,j))).card)
    (outV : ∀ x,v≤(L (.inr x)).card) (connE : ∀ k,e≤(H (.inr k)).card) : Nonempty (Colors G s R L H) := by
  classical
  let V : Input b ℕ := Vector.ofFn (fun x => (baseRow R L v x).toList)
  let E : Input m ℕ := Vector.ofFn (fun k => (H (.inr k)).toList)
  have readV (x) : (V.get x).toFinset=baseRow R L v x := by simp [V,BKWRegularize.row_get]
  have readE (k) : (E.get k).toFinset=H (.inr k) := by simp [E,BKWRegularize.row_get]
  obtain ⟨z,ok⟩ := baseGood V E (fun x => by
    rw [readV]; unfold baseRow; split <;> first | simp | apply outV)
    (fun k => (readE k).symm ▸ connE k)
  apply CGMNPartialListUpper.extend G s R L H ht blockV blockE (fun x => z.1.get x.val) z.2.get
  · intro x
    have mem := (readV x.val) ▸ List.mem_toFinset.mpr (ok.1.1 x.val)
    simpa only [baseRow,mem_compl.mp x.property,dif_neg] using mem
  · intro k
    exact (readE k) ▸ List.mem_toFinset.mpr (ok.2.1.1 k)
  · intro k _ _
    exact ok.1.2 _ _ ⟨k,Or.inl ⟨rfl,rfl⟩⟩
  · intro x k h
    exact h.elim (fun eq => eq ▸ (ok.2.2 k).1) (fun eq => eq ▸ (ok.2.2 k).2)
  · intro x k l hk hl eq
    apply ok.2.1.2 _ _ _ eq
    rcases hk with h|h <;> rcases hl with g|g
    · exact Or.inl (Or.inl (h.symm.trans g))
    · exact Or.inl (Or.inr (h.symm.trans g))
    · exact Or.inr (Or.inl (h.symm.trans g))
    · exact Or.inr (Or.inr (h.symm.trans g))

theorem bipartite_upper (bp : ∃ χ,twoColor G univ χ) (ht : 0<t) :
    totalChoosable (graph G s R) (t+2) := by
  let J := graph G s R
  have two := (CGMNPartialBipartition.equivalence G s R).2 bp
  have cap : maxDegree J≤t := Finset.sup_le (fun x _ => (CGMNPartialDegrees.partial_regular R G s ht x).le)
  apply CGMNColorGap.list_extension
  intro E he
  obtain ⟨w,_,ok⟩ := MZNCompleteBipartite.edgeStage_correct J E two (fun k => cap.trans (he k))
  exact ⟨w,ok⟩

theorem support_exact (bp : ∃ χ,twoColor G univ χ) (ht : 3≤t)
    (M : CGMNSubdivision.Model (CGMNTheoremTwo.underlying G))
    (inside : ∀ x,CGMNPartialTrace.OnModel M x → x∈R) :
    IsLeast {k | totalChoosable (graph G s R) k} (t+2) :=
  ⟨bipartite_upper G s R bp (by omega),fun _ h => CGMNPartialLower.list_lower G s R M ht inside h⟩

end MathPapers.Combinatorics.CGMNPartialTransfer
