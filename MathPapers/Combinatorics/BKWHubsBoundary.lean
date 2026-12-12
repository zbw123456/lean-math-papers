import MathPapers.Combinatorics.BKWHubs

/-! At the half-degree threshold, a two-bundle star can obstruct
simultaneous prescription even with the full Conjecture C budgets. -/
namespace MathPapers.Combinatorics.BKWHubsBoundary
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWHubsBalance BKWHubsLight BKWHubsVertices BKWBouquetBalance BKWHubs
set_option Elab.async false
set_option maxHeartbeats 650000

def tips : Nodes 3 := {0,1}

def side (x : Fin 3) := decide (x=2)

def out (k : ℕ) (e : Fin (k+k)) : Fin 3 :=
  Sum.elim (fun _ => 0) (fun _ => 1) (finSumFinEquiv.symm e : Fin k ⊕ Fin k)

theorem tip (k : ℕ) (e : Fin (k+k)) : out k e ∈ tips := by
  unfold out
  cases (finSumFinEquiv.symm e : Fin k ⊕ Fin k) <;> simp [tips]

theorem not_end (k : ℕ) (e : Fin (k+k)) : out k e≠2 :=
  (by decide : ∀ x∈tips, x≠2) _ (tip k e)

def graph (k : ℕ) : Multi 3 (k+k) where
  first := Vector.ofFn (out k)
  second := Vector.replicate _ 2
  distinct := by
    intro e
    simpa [BKWRegularize.row_get,Vector.get] using not_end k e

theorem first (k : ℕ) (e : Fin (k+k)) : (graph k).first.get e=out k e := by
  simp [graph,BKWRegularize.row_get]

theorem second (k : ℕ) (e : Fin (k+k)) : (graph k).second.get e=2 := by
  simp [graph,Vector.get]

theorem bipartite (k : ℕ) : twoColor (graph k) univ side := by
  have diff (e) : side ((graph k).first.get e)≠side ((graph k).second.get e) := by
    rw [first,second]
    simp [side,not_end]
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact diff e
  · exact (diff e).symm

theorem middle (k : ℕ) : (star (graph k) 2).card=k+k := by
  have all : star (graph k) 2=univ := by ext; simp [BKWCut.star,incident,second]
  simp [all]

theorem maximum (k : ℕ) : maxDegree (graph k)=k+k := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_) ((middle k).symm.le.trans (BKWSectionSeven.degree_le_max (graph k) 2))
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem weight (k : ℕ) (z : Fin 3) (hz : z∈tips) :
    mult (graph k) 2 z=k := by
  simp only [mult,first,second,not_end,false_and,eq_self_iff_true,and_true,false_or]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin k ⊕ Fin k ≃ Fin (k+k))]
  simp only [Fintype.sum_sum_type,out,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  simp [tips] at hz
  rcases hz with rfl|rfl <;> simp

theorem limit (k : ℕ) : ∀ z∈tips, ∀ y, linked (graph k) y z →
    2 * mult (graph k) y z=maxDegree (graph k) := by
  intro z hz y link
  have ne := (by decide : ∀ x∈tips, x≠2) _ hz
  obtain ⟨e,rel⟩ := link
  rw [first,second] at rel
  have eq : y=2 := by rcases rel with h|h; exact (ne h.2.symm).elim; exact h.2.symm
  rw [eq,weight k z hz,maximum,two_mul]

def prescribed (k : ℕ) (x : Fin 3) := k+k+x.val

def vertices (k : ℕ) : Input 3 ℕ := Vector.replicate _ (List.range (k+k+2))

def edges (k : ℕ) : Input (k+k) ℕ :=
  Vector.ofFn fun e => prescribed k (out k e) :: List.range (k+k)

theorem vertex_list (k : ℕ) (x : Fin 3) :
    (vertices k).get x=List.range (k+k+2) := by simp [vertices,Vector.get]

theorem edge_list (k : ℕ) (e : Fin (k+k)) :
    (edges k).get e=prescribed k (out k e)::List.range (k+k) := by simp [edges,BKWRegularize.row_get]

theorem range_eq (m : ℕ) : (List.range m).toFinset=range m := by ext; simp

theorem budgets (k : ℕ) :
    (∀ x, ((vertices k).get x).toFinset.card=maxDegree (graph k)+2) ∧
    (∀ x∈tips, prescribed k x∈(vertices k).get x) ∧
    (∀ e, ((edges k).get e).toFinset.card=maxDegree (graph k)+1 ∧
      need (graph k) tips (prescribed k) (edges k) e=maxDegree (graph k)+1) := by
  rw [maximum]
  refine ⟨fun x => ?_,fun x hx => ?_,fun e => ?_⟩
  · simp [vertex_list,range_eq]
  · have := (by decide : ∀ z∈tips, z.val<2) _ hx
    simp [prescribed,vertex_list,this]
  · have demand : endpointMax (graph k) e=k+k := by
      unfold endpointMax
      rw [second,middle,max_eq_right]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have miss : prescribed k (out k e) ∉ (List.range (k+k)).toFinset := by simp [prescribed]
    rw [edge_list,List.toFinset_cons,card_insert_of_not_mem miss]
    simp [need,demand,reserved,first,tip,edge_list,range_eq]

theorem impossible (k : ℕ) (pos : 0<k) :
    ¬ ∃ t, totalLegal (graph k) (vertices k) (edges k) t ∧ ∀ z∈tips, t.1.get z=prescribed k z := by
  rintro ⟨⟨v,w⟩,⟨⟨vm,vp⟩,⟨em,ep⟩,diff⟩,fixed⟩
  change ∀ x∈tips, v.get x=prescribed k x at fixed
  have all (e) : w.get e<k+k := by
    have hm : w.get e ∈ (edges k).get e := em e
    rw [edge_list,List.mem_cons] at hm
    have no : w.get e≠v.get ((graph k).first.get e) := (diff e).1
    rw [first,fixed _ (tip k e)] at no
    exact List.mem_range.mp (hm.resolve_left no)
  have inj : Function.Injective w.get := by
    intro i j
    exact ep i j (.inr (.inr ((second k i).trans (second k j).symm)))
  have eq : univ.image w.get=range (k+k) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (all e)
    · simp [card_image_of_injective _ inj]
  have low : ¬v.get 2<k+k := by
    intro h
    obtain ⟨e,_,he⟩ := mem_image.mp (show v.get 2∈univ.image w.get by rw [eq]; exact mem_range.mpr h)
    have no : w.get e≠v.get ((graph k).second.get e) := (diff e).2
    exact no (by rw [second,he])
  have no (z : Fin 3) (hz : z∈tips) : v.get 2≠prescribed k z := by
    have link := ((mult_ok (graph k)).2 2 z).mp (by rwa [weight k z hz])
    rw [← fixed z hz]
    exact vp 2 z link
  have high : v.get 2∈(vertices k).get 2 := vm 2
  rw [vertex_list,List.mem_range] at high
  have a : v.get 2 ≠ k+k := no 0 (by decide)
  have b : v.get 2 ≠ k+k+1 := no 1 (by decide)
  omega

end MathPapers.Combinatorics.BKWHubsBoundary
