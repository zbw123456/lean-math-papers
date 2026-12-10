import MathPapers.Combinatorics.CGMNPartialLower
import MathPapers.Combinatorics.CGMNConnectivityCore

/-! CGMN, Section 5, p. 9. In a common palette each replaced block forces
the colour of every incident connector. Connected replaced blocks force
the same colour; two such connectors cannot meet at an unreplaced vertex. -/
namespace MathPapers.Combinatorics.CGMNPartialOrdinary

open Finset BKWCut BKWTotalColoring BKWSevenChoice BKWVertexGraph
open CGMNPartialReplacement CGMNPartialColors CGMNPartialLower CGMNBlockPalette
open CGMNReplacementBounds CGMNConnectivityCore
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

theorem common_connector (T : Rows G s R (fun _ => range (t+1)) (fun _ => range (t+1)))
    (ht : 3 ≤ t) (x : Fin b) (hx : x ∈ R) (e : Fin m) (inc : incident G x e) :
    T.connect e = (T.blocks ⟨x,hx⟩).l ⟨0,by omega⟩ := by
  let w := T.blocks ⟨x,hx⟩
  obtain ⟨_,ℓ,_,used,_⟩ := lemma_4 t ht _ (card_range _) w
  obtain ⟨j,hj⟩ := fits_edge G s R T x hx e inc
  exact ((corollary_5 t ht _ (card_range _) w used j _ hj).2 (T.listed e)).trans (used _).symm

theorem connected_labels (con : connected G R) (a : Fin b → ℕ)
    (ends : ∀ e, G.first.get e ∈ R → G.second.get e ∈ R → a (G.first.get e) = a (G.second.get e))
    {x y : Fin b} (hx : x ∈ R) (hy : y ∈ R) : a x = a y := by
  let c (v) := decide (a v = a x)
  have along (e) (hf : G.first.get e ∈ R) (hs : G.second.get e ∈ R) :
      c (G.first.get e) = c (G.second.get e) := by simp only [c,ends e hf hs]
  have equal := (connected_iff_edges G R).mp con c along x hx y hy
  exact (by simpa [c] using equal.symm : a y = a x).symm

theorem boundary_collision (ht : 3 ≤ t) (con : connected G R) {v x y : Fin b}
    (outside : v ∉ R) (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y)
    (vx : linked G v x) (vy : linked G v y)
    (T : Rows G s R (fun _ => range (t+1)) (fun _ => range (t+1))) : False := by
  let first : Fin (t-1) := ⟨0,by omega⟩
  let a (q : Fin b) := if h : q ∈ R then (T.blocks ⟨q,h⟩).l first else 0
  have forced (q) (hq : q ∈ R) (e) (inc : incident G q e) : T.connect e = a q := by
    simpa only [a,dif_pos hq] using common_connector G s R T ht q hq e inc
  have along (e) (hf : G.first.get e ∈ R) (hs : G.second.get e ∈ R) :
      a (G.first.get e) = a (G.second.get e) :=
    (forced _ hf e (Or.inl rfl)).symm.trans (forced _ hs e (Or.inr rfl))
  obtain ⟨e,ex,ve,xe⟩ := row_for_step G vx
  obtain ⟨f,fy,vf,yf⟩ := row_for_step G vy
  have colors := (forced x hx e xe).trans ((connected_labels G R con a along hx hy).trans (forced y hy f yf).symm)
  obtain rfl := T.exterior v outside e f ve vf colors
  rcases Sym2.eq_iff.mp (ex.symm.trans fy) with ⟨_,eq⟩ | ⟨vy,xv⟩
  · exact xy eq
  · exact xy (xv.trans vy)

theorem no_ordinary (ht : 3 ≤ t) (con : connected G R) {v x y : Fin b}
    (outside : v ∉ R) (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y)
    (vx : linked G v x) (vy : linked G v y) : ¬ ordinaryColorable (graph G s R) (t+1) := by
  rintro ⟨z,ok⟩
  let L : Fin b → Finset ℕ := fun _ => range (t+1)
  let Q : Fin m → Finset ℕ := fun _ => range (t+1)
  have edges (e : Edge R m t) :
      ((palette _ (t+1)).get (Fintype.equivFin _ e)).toFinset = edgePalette R L Q e := by
    rw [palette_get]
    cases e <;> rfl
  obtain ⟨T⟩ := read G s R L Q _ _ (fun x => palette_get _ _) edges ok
  exact boundary_collision G s R ht con outside hx hy xy vx vy T

end MathPapers.Combinatorics.CGMNPartialOrdinary
