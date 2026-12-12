import MathPapers.Combinatorics.CGMNPartialListUpper
import MathPapers.Combinatorics.CGMNPartialOrdinary
import MathPapers.Combinatorics.CGMNColorGap

/-! The boundary obstruction and an independent exterior give exact
ordinary and list-total numbers, without requiring a subdivision. -/
namespace MathPapers.Combinatorics.CGMNPartialEqual
open Finset BKWCut BKWTotalColoring BKWSevenChoice BKWVertexGraph
open CGMNPartialReplacement CGMNReplacementBounds CGMNConnectivityCore
variable {b m t : ℕ}

theorem palette_monotone (G : Multi b m) {k l} (le : k≤l) (ok : ordinaryColorable G k) : ordinaryColorable G l := by
  obtain ⟨z,h⟩ := ok
  have move {n} (x : Fin n) (c : ℕ) (mem : c∈(palette n k).get x) : c∈(palette n l).get x := by
    have low : c<k := mem_range.mp ((palette_get x k) ▸ List.mem_toFinset.mpr mem)
    exact List.mem_toFinset.mp ((palette_get x l).symm ▸ mem_range.mpr (low.trans_le le))
  exact ⟨z,⟨fun x => move x _ (h.1.1 x),h.1.2⟩,⟨fun e => move e _ (h.2.1.1 e),h.2.1.2⟩,h.2.2⟩

theorem equal_of_obstruction (G : Multi b m) (k : ℕ) (upper : totalChoosable G (k+1))
    (no : ¬ ordinaryColorable G k) :
    IsLeast {j | ordinaryColorable G j} (k+1) ∧ IsLeast {j | totalChoosable G j} (k+1) := by
  have lower (j) (h : ordinaryColorable G j) : k+1≤j := by
    by_contra! less
    exact no (palette_monotone G (by omega) h)
  exact ⟨⟨CGMNColorGap.common_total G upper,fun j h => lower j h⟩,
    ⟨upper,fun j h => lower j (CGMNColorGap.common_total G h)⟩⟩

theorem exact_thresholds (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))
    (ind : CGMNExteriorStars.independent G R) (ht : 3≤t) (connected : connected G R)
    {v x y : Fin b} (outside : v∉R) (hx : x∈R) (hy : y∈R) (xy : x≠y)
    (vx : linked G v x) (vy : linked G v y) :
    IsLeast {k | ordinaryColorable (graph G s R) k} (t+2) ∧
    IsLeast {k | totalChoosable (graph G s R) k} (t+2) :=
  equal_of_obstruction _ (t+1) (CGMNPartialListUpper.total G s R ind ht)
    (CGMNPartialOrdinary.no_ordinary G s R ht connected outside hx hy xy vx vy)

end MathPapers.Combinatorics.CGMNPartialEqual
