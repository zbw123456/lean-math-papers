import MathPapers.Combinatorics.ListColorSearch
import FourColor.Complete
import MathPapers.Integrations.FourColor.Translate
import MathPapers.Integrations.FourColor.Assemble

/-! Alon (1999), Corollary 7.5, in the toolchain of the pinned four-colour proof. -/

namespace MathPapers.Integrations.FourColor

open MathPapers.Combinatorics.PlaneFourColorBridge

/-- Close every input to the finite hypermap theorem with upstream kernel proofs. -/
theorem fromUpstream : FiniteHypermapFourColor :=
  translate fun U hs => finite_of_checks FourColor.reducibility
    FourColor.exclude5 FourColor.exclude6 FourColor.exclude7 FourColor.exclude8
    FourColor.exclude9 FourColor.exclude10 FourColor.exclude11 U hs

/-- Alon 7.5, composed with the finite hypermap four-color proof in the upstream environment. -/
theorem corollary_7_5 {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {star : V → Fin 3 → E}
    (M : MathPapers.Combinatorics.PlanarColorSigns.TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected) :
    let G := MathPapers.Combinatorics.AlonTarsi.underlying
      (MathPapers.Combinatorics.CubicEdgeColoring.lineOrientation star hinj)
    IsLeast {k | MathPapers.Combinatorics.CycleTriangleColoring.WithPalette G k} 3 ∧
      IsLeast {k | MathPapers.Combinatorics.CycleTriangleColoring.FromLists G k} 3 :=
  corollary_7_5_from_universal_4ct M hinj hsphere hconn fromUpstream

open MathPapers.Combinatorics in
/-- Section 10, manuscript p. 22: the exhaustive search returns a proper edge colouring
from the given three-colour lists. The proof that the result contains a witness uses 7.5. -/
theorem find_plane_edge_coloring {V F : Type} {m : ℕ} [Fintype V] [DecidableEq V] [Nonempty V]
    {star : V → Fin 3 → Fin m} (M : PlanarColorSigns.TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected)
    {C : Type*} [DecidableEq C] (L : Fin m → List C) (hL : ∀ e, (L e).toFinset.card = 3) :
    ∃ c, AlonGraphSearch.findPlaneEdges star hinj L = some c ∧ (∀ e, c e ∈ L e) ∧
      ∀ e f, (AlonTarsi.underlying (CubicEdgeColoring.lineOrientation star hinj)).Adj e f → c e ≠ c f :=
  AlonGraphSearch.findPlaneEdges_correct star hinj L hL (corollary_7_5 M hinj hsphere hconn).2.1

end MathPapers.Integrations.FourColor
