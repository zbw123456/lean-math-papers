import MathPapers.Combinatorics.BKWElevenFourTables
import MathPapers.Combinatorics.BKWElevenCubicFinish
import MathPapers.Combinatorics.BKWPartialHost

/-! Give the initial star distinct representatives, then use a coefficient
on its complement after deducting all initial neighbours. -/
namespace MathPapers.Combinatorics.BKWElevenHighProof
open Finset MvPolynomial BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenCubicFinish
abbrev Obj := Item 11 20
open BKWCubicGrid (poly target clash)
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {k : ℕ} (G : Multi 11 20) (rank : Fin k → ℕ) (pairs : List (Fin k × Fin k))
  (slot : Fin k → Obj) (position : Obj → Fin k)

def body := univ.image slot

theorem grid (inv : ∀ i, position (slot i)=i)
    (conf : ∀ i j, conflict G (slot i) (slot j) → clash pairs i j)
    (deg : pairs.length=∑ i, rank i) (coeff : (poly pairs).coeff (target rank) ≠ 0)
    (L : Obj → List ℕ) (room : ∀ i, rank i < (L (slot i)).toFinset.card) :
    ∃ t, valid G L (body slot) t := by
  obtain ⟨col,mem,sep⟩ := BKWCubicGrid.choose_slots rank pairs deg coeff
    (fun i => (L (slot i)).toFinset) room
  let t := table (fun i => some (col (position i)))
  have read (i) : entry t (slot i)=some (col i) := by simp [t,lookup,inv]
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,List.mem_toFinset.mp (mem i),read i⟩
  · intro x hx y hy rel
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [read,read,ne_eq,Option.some.injEq]
    exact sep i j (conf i j rel)

theorem solve (S : Active 11 20) (inv : ∀ i, position (slot i)=i)
    (conf : ∀ i j, conflict G (slot i) (slot j) → clash pairs i j)
    (deg : pairs.length=∑ i, rank i) (coeff : (poly pairs).coeff (target rank) ≠ 0)
    (small : S.card ≤ 5)
    (cap : ∀ i, rank i + (neighbors G S (slot i)).card < BKWPartialHost.need 6 5 (slot i))
    (dis : Disjoint S (body slot))
    (full : S ∪ body slot = univ) : mixedChoosable G 6 5 := by
  intro V E hv he
  let L := lists V E
  have room (x) : BKWPartialHost.need 6 5 x≤(L x).toFinset.card := by
    cases x with
    | inl i => exact hv i
    | inr j => exact he j
  obtain ⟨a,mem,sep⟩ := BKWPartialHost.representatives S (fun x => (L x).toFinset)
    (fun x _ => small.trans ((show 5≤BKWPartialHost.need 6 5 x by cases x <;> simp [BKWPartialHost.need]).trans (room x)))
  let w := table (fun i => some (a i))
  have old : valid G L S w := by
    refine ⟨fun i hi => ⟨a i,List.mem_toFinset.mp (mem i hi),lookup ..⟩,?_⟩
    intro i hi j hj rel
    simp only [w,lookup,ne_eq,Option.some.injEq]
    intro eq
    have := sep i hi j hj eq
    subst j
    exact BKWSevenPaint.no_self G i rel
  have enough (i) : rank i < (free G L S w (slot i)).toFinset.card := by
    have := room (slot i)
    have := cap i
    have := free_card G L S w (slot i)
    omega
  obtain ⟨t,new⟩ := grid G rank pairs slot position inv conf deg coeff _ enough
  obtain ⟨u,good⟩ := merge G L S (body slot) w t dis old new
  rw [full] at good
  exact fill_vertices G V E _ u good (fun _ => mem_univ _) (fun x out => (out (mem_univ _)).elim)

end MathPapers.Combinatorics.BKWElevenHighProof
