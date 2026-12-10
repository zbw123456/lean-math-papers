import MathPapers.Combinatorics.CGMNSubdivisionReduction

/-! Smoothing two nonadjacent neighbours restores their degrees. Of the
other neighbours, only the specified exceptional vertex may lose a degree. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionCases

open Finset CGMNSubdivisionLift CGMNSubdivisionReduction
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem smooth_pair (x y z ex : V) (hs : 4 ≤ S.card) (hx : x ∈ S)
    (hy : y ∈ near G S x) (hz : z ∈ near G S x) (dist : y ≠ z) (non : ¬ G.Adj y z)
    (others : ∀ w ∈ near G S x, w ≠ y → w ≠ z → w = ex)
    (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : Smaller G S := by
  obtain ⟨ys,xy⟩ := mem_near.mp hy
  obtain ⟨zs,xz⟩ := mem_near.mp hz
  apply smaller_link hs hx xy.symm xz
  apply one_exception ex
  intro v hv ve
  obtain ⟨vx,vs⟩ := mem_erase.mp hv
  have gv := good v vs vx
  by_cases vy : v = y
  · subst v
    exact gv.trans (link_degree dist non xz.ne.symm zs)
  by_cases vz : v = z
  · subst v
    rw [Sym2.eq_swap (a := y) (b := z)]
    exact gv.trans (link_degree dist.symm (fun zy => non zy.symm) xy.ne.symm ys)
  exact no_loss_except hx vs (fun n => ve (others v n vy vz)) gv

theorem few_neighbours (x : V) (hs : 4 ≤ S.card) (hx : x ∈ S) (few : deg G S x ≤ 1)
    (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : Smaller G S := by
  apply smaller_erase hs hx
  intro u hu v hv lu lv
  have adjacent (w : V) (hw : w ∈ S.erase x) (low : deg G (S.erase x) w < 3) : w ∈ near G S x := by
    obtain ⟨wx,ws⟩ := mem_erase.mp hw
    by_contra outside
    have non : x ∉ near G S w := fun n => outside ((neighbours_symm hx ws).mp n)
    exact (Nat.not_le_of_lt low) ((good w ws wx).trans (erase_non_neighbour non))
  exact card_le_one.mp few u (adjacent u hu lu) v (adjacent v hv lv)

theorem erase_high_neighbour (x y z : V) (hs : 4 ≤ S.card) (hx : x ∈ S)
    (nx : near G S x = {y,z}) (high : 4 ≤ deg G S y)
    (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : Smaller G S := by
  apply smaller_erase hs hx
  apply one_exception z
  intro v hv vz
  obtain ⟨vx,vs⟩ := mem_erase.mp hv
  by_cases vy : v = y
  · subst v
    have loss := lose_one (G := G) (S := S) x y
    omega
  have non : v ∉ near G S x := by simp [nx,vy,vz]
  have off : x ∉ near G S v := fun n => non ((neighbours_symm hx vs).mp n)
  exact (good v vs vx).trans (erase_non_neighbour off)

end MathPapers.Combinatorics.CGMNSubdivisionCases
