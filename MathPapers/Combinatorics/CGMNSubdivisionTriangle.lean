import MathPapers.Combinatorics.CGMNSubdivisionReduction

/-! The adjacent-neighbour case in the degree-two reduction. A triangle with
degrees 2,3,3 either attaches at one vertex, or is shortened to an edge
between its two attachments via one of the triangle vertices. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionTriangle

open Finset CGMNSubdivisionReduction CGMNSubdivisionLift
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem third_neighbour {N : Finset V} {a b : V} (ha : a ∈ N) (hb : b ∈ N)
    (ab : a ≠ b) (hN : N.card = 3) :
    ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ N = {a,b,c} := by
  have small : ({a,b} : Finset V).card < N.card := by simp [ab,hN]
  obtain ⟨c,hc,fresh⟩ := exists_mem_not_mem_of_card_lt_card small
  have ca : c ≠ a := fun e => fresh (by simp [e])
  have cb : c ≠ b := fun e => fresh (by simp [e])
  refine ⟨c,hc,ca,cb,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,ha,hb,hc]
  · simp [ab,Ne.symm ca,Ne.symm cb,hN]

theorem triangle_reduce (x y z : V) (hx : x ∈ S) (hy : y ∈ near G S x)
    (hz : z ∈ near G S x) (dist : y ≠ z) (nx : near G S x = {y,z})
    (yz : G.Adj y z) (dy : deg G S y = 3) (dz : deg G S z = 3)
    (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : Smaller G S := by
  have ys := (mem_near.mp hy).1
  have zs := (mem_near.mp hz).1
  have xy := (mem_near.mp hy).2
  have xz := (mem_near.mp hz).2
  obtain ⟨u,uy,ux,uz,ny⟩ := third_neighbour (mem_near.mpr ⟨hx,xy.symm⟩)
    (mem_near.mpr ⟨zs,yz⟩) xz.ne dy
  obtain ⟨v,vz,vx,vy,nz⟩ := third_neighbour (mem_near.mpr ⟨hx,xz.symm⟩)
    (mem_near.mpr ⟨ys,yz.symm⟩) xy.ne dz
  have us := (mem_near.mp uy).1
  have vs := (mem_near.mp vz).1
  have uny := (mem_near.mp uy).2.ne.symm
  have vnz := (mem_near.mp vz).2.ne.symm
  have offx {w} (ws : w ∈ S) (wy : w ≠ y) (wz : w ≠ z) : x ∉ near G S w := by
    intro inc
    have h := (neighbours_symm hx ws).mp inc
    simp [nx,wy,wz] at h
  have offz {w} (ws : w ∈ S) (wx : w ≠ x) (wy : w ≠ y) (wv : w ≠ v) :
      z ∉ near G S w := by
    intro inc
    have h := (neighbours_symm zs ws).mp inc
    simp [nz,wx,wy,wv] at h
  by_cases same : u = v
  · subst v
    let T := S \ {x,y,z}
    have tm (w : V) : w ∈ T ↔ w ∈ S ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
      simp [T,not_or]
    have sub : T ⊆ S := sdiff_subset
    have strict := (ssubset_iff_of_subset sub).mpr ⟨x,hx,fun h => ((tm _).mp h).2.1 rfl⟩
    have small : ({y,z} : Finset V).card < (near G S u).card := by
      have gu := good u us ux
      simpa [dist,deg] using gu
    obtain ⟨w,wu,avoid⟩ := exists_mem_not_mem_of_card_lt_card small
    have wy : w ≠ y := fun e => avoid (by simp [e])
    have wz : w ≠ z := fun e => avoid (by simp [e])
    have wx : w ≠ x := fun e => offx us uny uz (e ▸ wu)
    have size : 2 ≤ T.card := one_lt_card.mpr
      ⟨u,(tm _).mpr ⟨us,ux,uny,uz⟩,w,(tm _).mpr ⟨(mem_near.mp wu).1,wx,wy,wz⟩,(mem_near.mp wu).2.ne⟩
    refine ⟨G,T,card_lt_card strict,size,one_exception u ?_,enlarge sub⟩
    intro a at' au
    obtain ⟨as,ax,ay,az⟩ := (tm a).mp at'
    apply (good a as ax).trans (retain ?_)
    intro d dh
    apply (tm d).mpr
    have noy : y ∉ near G S a := by
      intro inc
      have h := (neighbours_symm ys as).mp inc
      simp [ny,ax,az,au] at h
    exact ⟨(mem_near.mp dh).1,fun e => offx as ay az (e ▸ dh),
      fun e => noy (e ▸ dh),fun e => offz as ax ay au (e ▸ dh)⟩
  · let T := (S.erase x).erase z
    have tm (w : V) : w ∈ T ↔ w ∈ S ∧ w ≠ x ∧ w ≠ z := by
      simp [T,and_comm,and_left_comm,and_assoc]
    have sub : T ⊆ S := fun _ h => ((tm _).mp h).1
    have strict := (ssubset_iff_of_subset sub).mpr ⟨x,hx,fun h => ((tm _).mp h).2.1 rfl⟩
    have size : 2 ≤ T.card := one_lt_card.mpr
      ⟨v,(tm _).mpr ⟨vs,vx,vnz⟩,y,(tm _).mpr ⟨ys,xy.ne.symm,dist⟩,vy⟩
    have non : ¬ G.Adj v y := by
      intro linked
      have vv : v ∈ near G S y := mem_near.mpr ⟨vs,linked.symm⟩
      simp [ny,vx,vnz,Ne.symm same] at vv
    refine ⟨link G s(v,y),T,card_lt_card strict,size,one_exception y ?_,?_⟩
    · intro a at' ay
      obtain ⟨as,ax,az⟩ := (tm a).mp at'
      by_cases av : a = v
      · subst a
        exact ((good v vs vx).trans (erase_non_neighbour (offx vs vy vnz))).trans
          (link_degree vy non dist (mem_erase.mpr ⟨xy.ne.symm,ys⟩))
      · apply (good a as ax).trans
        apply le_trans (retain (T := T) ?_) (near_mono_graph le_sup_left a)
        intro d dh
        exact (tm d).mpr ⟨(mem_near.mp dh).1,fun e => offx as ay az (e ▸ dh),
          fun e => offz as ax ay av (e ▸ dh)⟩
    · exact restore_link G sub v y z zs (fun h => ((tm z).mp h).2.2 rfl)
        (mem_near.mp vz).2.symm yz.symm

end MathPapers.Combinatorics.CGMNSubdivisionTriangle
