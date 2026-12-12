import MathPapers.Combinatorics.BKWThresholdSides
import MathPapers.Combinatorics.ERTTwoByMany

/-! Transport K₂,₃ two-choosability to arbitrary small shores, including parallel rows. -/
namespace MathPapers.Combinatorics.BKWThresholdTwo
open Finset BKWCut BKWVertexGraph BKWCoreSets BKWThresholdSides BKWCompleteBipartite
  ERTCoreLists BKWRectangleRestriction
variable {n m : ℕ}

theorem pull (G : Multi n m) (S : Nodes n) (f : S ↪ Fin (2+3))
    (cross : ∀ x y : S, linked G x y → linked (graph 2 3) (f x) (f y)) : twoOn G S := by
  intro L width
  let R := fill f (fun x : S => L x) 2
  have large (i) : 2 ≤ (R i).card := fill_large_at _ _ _ _ _ le_rfl (fun x _ => width _ x.property)
  obtain ⟨c,mem,ok⟩ := ERTTwoByMany.two_small 3 le_rfl R (fun i _ => large i)
  refine ⟨fun x => if h : x ∈ S then c (f ⟨x,h⟩) else 0,?_,?_⟩
  · intro x hx
    dsimp only
    rw [dif_pos hx]
    simpa [R,fill_at] using mem (f ⟨x,hx⟩) (mem_univ _)
  · intro x hx y hy rel
    dsimp only
    rw [dif_pos hx,dif_pos hy]
    exact ok _ (mem_univ _) _ (mem_univ _) (cross _ _ rel)

theorem layout (G : Multi n m) {side} (bp : twoColor G univ side) (S : Nodes n) (b : Bool)
    (a : (shore side S b).card ≤ 2) (d : (shore side S (!b)).card ≤ 3) : twoOn G S := by
  classical
  let l := (shore side S b).equivFin.toEmbedding.trans (Fin.castLEEmb a)
  let r := (shore side S (!b)).equivFin.toEmbedding.trans (Fin.castLEEmb d)
  have other (x : S) (h : side x ≠ b) : x.val ∈ shore side S (!b) := by
    refine mem_filter.mpr ⟨x.property,?_⟩
    cases b <;> cases t : side x <;> simp_all
  let f (x : S) : Fin (2+3) := if h : side x = b then
    left 3 (l ⟨x,mem_filter.mpr ⟨x.property,h⟩⟩) else right 2 (r ⟨x,other x h⟩)
  have inj : Function.Injective f := by
    intro x y he
    unfold f at he
    split at he <;> split at he
    · exact Subtype.ext (congrArg (fun z : shore side S b => z.val) (l.injective (left_inj.mp he)))
    · exact (shores_distinct _ _ he).elim
    · exact (shores_distinct _ _ he.symm).elim
    · exact Subtype.ext (congrArg (fun z : shore side S (!b) => z.val) (r.injective (right_inj.mp he)))
  apply pull G S ⟨f,inj⟩
  intro x y link
  have ne := bp x (mem_univ _) y (mem_univ _) link
  change linked _ (f x) (f y)
  unfold f
  split <;> split
  · rename_i h t
    exact (ne (h.trans t.symm)).elim
  · exact cross_linked ..
  · exact swap _ (cross_linked ..)
  · rename_i h t
    exact (ne ((mem_filter.mp (other x h)).2.trans (mem_filter.mp (other y t)).2.symm)).elim

end MathPapers.Combinatorics.BKWThresholdTwo
