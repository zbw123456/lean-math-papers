import MathPapers.Combinatorics.BKWRegularBridge
import MathPapers.Combinatorics.BKWSixBoundary

/-! A connected bridgeless subcubic piece has no cut vertex. Its underlying
graph is three-colourable unless it is a simple complete graph on four vertices. -/
namespace MathPapers.Combinatorics.BKWCubicBlock
open BKWCut BKWRegularize BKWVertexGraph BKWTotalColoring BKWVertexPaint BKWVertexTheorem BKWSixBoundary

variable {n m : ℕ}

def boundary (G : Multi n m) (T : Nodes n) := BKWTutteGadget.cutEdges G (fun x => decide (x ∈ T))

theorem mem_boundary (G : Multi n m) (T : Nodes n) (e) : e ∈ boundary G T ↔
    ¬(G.first.get e ∈ T ↔ G.second.get e ∈ T) := by simp [boundary,BKWTutteGadget.cutEdges]

theorem two_cross (G : Multi n m) (con : connected G Finset.univ) (free : ∀ b, crossing G b ≠ 1)
    (T : Nodes n) (nt : T.Nonempty) (lt : T ≠ Finset.univ) : 2 ≤ (boundary G T).card := by
  obtain ⟨x,hx,y,_,hy,e,⟨a,b⟩ | ⟨a,b⟩⟩ := con T (Finset.subset_univ _) nt lt
  all_goals
    have mem : e ∈ boundary G T := by rw [mem_boundary,a,b]; simp [hx,hy]
    have pos := Finset.card_pos.mpr ⟨e,mem⟩
    have one : (boundary G T).card ≠ 1 := free (fun x => decide (x ∈ T))
    omega

theorem robust_of_bridgeless (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3) (con : connected G Finset.univ)
    (free : ∀ b, crossing G b ≠ 1) : robust G Finset.univ := by
  refine ⟨con,?_⟩
  intro z _ T sub nt neq
  by_contra miss
  let S := (Finset.univ : Nodes n).erase z
  let R := S \ T
  have zT : z ∉ T := fun h => Finset.not_mem_erase z _ (sub h)
  have zR : z ∉ R := fun h => Finset.not_mem_erase z _ (Finset.mem_sdiff.mp h).1
  have nr : R.Nonempty := Finset.sdiff_nonempty.mpr (fun h => neq (Finset.Subset.antisymm sub h))
  have t := two_cross G con free T nt (fun eq => zT (eq ▸ Finset.mem_univ _))
  have r := two_cross G con free R nr (fun eq => zR (eq ▸ Finset.mem_univ _))
  have side (x) (hx : x ≠ z) : x ∈ R ↔ x ∉ T := by simp [R,S,hx]
  have sep {a b} (ha : a ∈ T) (hb : b ∈ R) (adj : linked G a b) : False :=
    miss ⟨a,ha,b,(Finset.mem_sdiff.mp hb).1,(Finset.mem_sdiff.mp hb).2,adj⟩
  have both (e : Fin m) (hz : ¬incident G z e) :
      G.first.get e ∈ T ↔ G.second.get e ∈ T := by
    have a : G.first.get e ≠ z := fun eq => hz (Or.inl eq.symm)
    have b : G.second.get e ≠ z := fun eq => hz (Or.inr eq.symm)
    have adj : linked G (G.first.get e) (G.second.get e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun h => Classical.byContradiction (fun nh => sep h ((side _ b).mpr nh) adj),
      fun h => Classical.byContradiction (fun nh => sep h ((side _ a).mpr nh) (swap G adj))⟩
  have incT (e) (ht : e ∈ boundary G T) : incident G z e := by
    apply Classical.byContradiction
    intro hz
    exact (mem_boundary G T e).mp ht (both e hz)
  have incR (e) (hr : e ∈ boundary G R) : incident G z e := by
    apply Classical.byContradiction
    intro hz
    have a : G.first.get e ≠ z := fun eq => hz (Or.inl eq.symm)
    have b : G.second.get e ≠ z := fun eq => hz (Or.inr eq.symm)
    exact (mem_boundary G R e).mp hr ((side _ a).trans ((both e hz).not.trans (side _ b).symm))
  have dis : Disjoint (boundary G T) (boundary G R) := by
    apply Finset.disjoint_left.mpr
    intro e ht hr
    have a := (mem_boundary G T e).mp ht
    have b := (mem_boundary G R e).mp hr
    rcases incT e ht with ze | ze
    all_goals
      rw [← ze] at a b
      simp only [zT,zR,false_iff,iff_false,not_not] at a b
      exact (Finset.mem_sdiff.mp b).2 a
  have le : boundary G T ∪ boundary G R ⊆ star G z := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_union.mp he).elim (incT e) (incR e)⟩
  have sz := (Finset.card_le_card le).trans (bound z)
  rw [Finset.card_union_of_disjoint dis] at sz
  omega

def other (G : Multi n m) (z : Fin n) (e : Fin m) := if G.first.get e = z then G.second.get e else G.first.get e

theorem injection (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3)
    (reg : ∀ x, (nbr G Finset.univ x).card = 3) (x) : Set.InjOn (other G x) (star G x) := by
  have sub : nbr G Finset.univ x ⊆ (star G x).image (other G x) := by
    intro y hy
    obtain ⟨e,⟨a,b⟩ | ⟨a,b⟩⟩ := (Finset.mem_filter.mp hy).2
    · exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl a.symm⟩,by simp [other,a,b]⟩
    · have diff : G.first.get e ≠ x := fun eq => G.distinct e (eq.trans b.symm)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr b.symm⟩,by simpa only [other,if_neg diff] using a⟩
  apply Finset.card_image_iff.mp
  exact Nat.le_antisymm Finset.card_image_le ((bound x).trans ((reg x) ▸ Finset.card_le_card sub))

theorem four_vertices (G : Multi n m) (cl : clique G Finset.univ) (reg : ∀ x, (nbr G Finset.univ x).card = 3)
    (x : Fin n) : n = 4 := by
  have eq : nbr G Finset.univ x = Finset.univ.erase x := by
    ext y
    simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact ⟨fun xy same => no_self G x (same ▸ xy), fun ne => cl x (Finset.mem_univ _) y (Finset.mem_univ _) ne.symm⟩
  have sz := reg x
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at sz
  omega

end MathPapers.Combinatorics.BKWCubicBlock
