import MathPapers.Combinatorics.CGMNSubdivisionLift
import Mathlib.Data.Fin.VecNotation

/-! The finite-set reductions for Dirac's minimum degree theorem. The
induction allows one exceptional vertex and retains at least two vertices. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionReduction

open Finset CGMNSubdivision CGMNSubdivisionLift
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}

noncomputable def near (G : SimpleGraph V) (S : Finset V) (z : V) : Finset V := by
  classical exact S.filter (G.Adj z)

omit [DecidableEq V] in
@[simp] theorem mem_near {v w : V} : w ∈ near G S v ↔ w ∈ S ∧ G.Adj v w := by classical simp [near]

noncomputable abbrev deg (G : SimpleGraph V) (S : Finset V) (z : V) := (near G S z).card

def OneLow (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, deg G S u < 3 → deg G S v < 3 → u = v

def Smaller (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (H : SimpleGraph V) (T : Finset V), T.card < S.card ∧ 2 ≤ T.card ∧
    OneLow H T ∧ (Witness H T → Witness G S)

theorem one_exception (x : V) (good : ∀ v ∈ S, v ≠ x → 3 ≤ deg G S v) : OneLow G S := by
  intro u hu v hv lu lv
  by_contra ne
  by_cases ux : u = x
  · exact (Nat.not_le_of_lt lv) (good v hv (fun vx => ne (ux.trans vx.symm)))
  · exact (Nat.not_le_of_lt lu) (good u hu ux)

omit [DecidableEq V] in
theorem neighbours_symm {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    u ∈ near G S v ↔ v ∈ near G S u := by simp [hu,hv,G.adj_comm]

theorem near_other {u : V} : near G S u ⊆ S.erase u :=
  fun _ h => mem_erase.mpr ⟨(mem_near.mp h).2.ne.symm,(mem_near.mp h).1⟩

omit [DecidableEq V] in
theorem near_mono_graph {H : SimpleGraph V} (gh : G ≤ H) (u : V) :
    deg G S u ≤ deg H S u := card_le_card (fun _ h =>
    mem_near.mpr ⟨(mem_near.mp h).1,gh (mem_near.mp h).2⟩)

omit [DecidableEq V] in
theorem retain {u : V} (keep : near G S u ⊆ T) : deg G S u ≤ deg G T u :=
  card_le_card fun _ h => mem_near.mpr ⟨keep h,(mem_near.mp h).2⟩

theorem lose_one (x u : V) : deg G S u ≤ deg G (S.erase x) u + 1 := by
  have eq : near G (S.erase x) u = (near G S u).erase x := by ext v; simp [and_assoc]
  have h := Finset.pred_card_le_card_erase (s := near G S u) (a := x)
  unfold deg
  rw [eq]
  omega

theorem erase_non_neighbour {x u : V} (h : x ∉ near G S u) :
    deg G S u ≤ deg G (S.erase x) u := by
  apply retain
  exact fun v hv => mem_erase.mpr ⟨fun eq => h (eq ▸ hv),(mem_near.mp hv).1⟩

theorem restore_degree {H : SimpleGraph V} (u lost gain : V) (notOld : gain ∉ near G S u)
    (keep : (near G S u).erase lost ⊆ near H T u) (new : gain ∈ near H T u) :
    deg G S u ≤ deg H T u := by
  let old := (near G S u).erase lost
  have off : gain ∉ old := fun h => notOld (mem_of_mem_erase h)
  have size := card_le_card (insert_subset new keep)
  rw [card_insert_of_not_mem (by exact off)] at size
  have h := Finset.pred_card_le_card_erase (s := near G S u) (a := lost)
  change (near G S u).card ≤ (near H T u).card
  omega

theorem link_degree {u v x : V} (uv : u ≠ v) (non : ¬ G.Adj u v) (vx : v ≠ x) (vs : v ∈ S) :
    deg G S u ≤ deg (link G s(u,v)) (S.erase x) u := by
  apply restore_degree u x v (by simp [non])
  · intro y hy
    obtain ⟨yx,hy⟩ := mem_erase.mp hy
    obtain ⟨ys,uy⟩ := mem_near.mp hy
    exact mem_near.mpr ⟨mem_erase.mpr ⟨yx,ys⟩,link_adj.mpr (Or.inl uy)⟩
  · exact mem_near.mpr ⟨mem_erase.mpr ⟨vx,vs⟩,link_adj.mpr (Or.inr ⟨rfl,uv⟩)⟩

theorem enough (hS : 2 ≤ S.card) (low : OneLow G S) : 4 ≤ S.card := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp hS
  have one (w) (ws : w ∈ S) (hw : 3 ≤ deg G S w) : 4 ≤ S.card := by
    have le := hw.trans (card_le_card (near_other (u := w)))
    have eq := card_erase_add_one ws
    omega
  by_cases h : 3 ≤ deg G S u
  · exact one u hu h
  · apply one v hv
    by_contra! h'
    exact uv (low u hu v hv (by omega) h')

theorem smaller_erase {x : V} (hs : 4 ≤ S.card) (hx : x ∈ S) (low : OneLow G (S.erase x)) :
    Smaller G S := by
  have size := card_erase_add_one hx
  exact ⟨G,S.erase x,by omega,by omega,low,enlarge (erase_subset ..)⟩

theorem smaller_link {x u v : V} (hs : 4 ≤ S.card) (hx : x ∈ S) (ux : G.Adj u x) (xv : G.Adj x v)
    (low : OneLow (link G s(u,v)) (S.erase x)) : Smaller G S := by
  have size := card_erase_add_one hx
  exact ⟨_,S.erase x,by omega,by omega,low,
    restore_link G (erase_subset ..) u v x hx (Finset.not_mem_erase x S) ux xv⟩

theorem no_loss_except {x u : V} (hx : x ∈ S) (hu : u ∈ S) (absent : u ∉ near G S x)
    (good : 3 ≤ deg G S u) {e : Sym2 V} :
    3 ≤ deg (link G e) (S.erase x) u := by
  have off : x ∉ near G S u := fun h => absent ((neighbours_symm hx hu).mp h)
  exact (good.trans (erase_non_neighbour off)).trans (near_mono_graph (show G ≤ link G e from le_sup_left) u)

omit [DecidableEq V] in
theorem clique_witness (x a b c : V) (hx : x ∈ S) (ha : a ∈ near G S x)
    (hb : b ∈ near G S x) (hc : c ∈ near G S x)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : Witness G S := by
  let f : Fin 4 → V := ![x,a,b,c]
  have xa := (mem_near.mp ha).2
  have xb := (mem_near.mp hb).2
  have xc := (mem_near.mp hc).2
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f,xa.ne,xb.ne,xc.ne,ab.ne,ac.ne,bc.ne,ne_comm]
  let D : Model G :=
    { branch := ⟨f,inj⟩
      inside := fun _ => []
      chain := by
        rintro ⟨⟨i,j⟩,h⟩
        change List.Chain' G.Adj [f i,f j]
        fin_cases i <;> fin_cases j <;> simp_all [f,List.chain'_cons]
      nodup := by simp
      avoids := by simp
      disjoint := by simp }
  refine ⟨D,fun p v hv => ?_⟩
  have all (i : Fin 4) : f i ∈ S := by
    fin_cases i <;> first | exact hx | exact (mem_near.mp ha).1 | exact (mem_near.mp hb).1 | exact (mem_near.mp hc).1
  simp only [nodes,D,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> exact all _

end MathPapers.Combinatorics.CGMNSubdivisionReduction
