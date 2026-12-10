import MathPapers.Combinatorics.CGMNSubdivision

/-! Suppressing a two-edge path preserves subdivisions in the reverse
direction when the middle vertex is outside the smaller witness. -/
namespace MathPapers.Combinatorics.CGMNSubdivisionLift

open Finset CGMNSubdivision
variable {V : Type*}

def Within {G : SimpleGraph V} (D : Model G) (S : Finset V) : Prop :=
  ∀ p v, v ∈ nodes D p → v ∈ S

def Witness (G : SimpleGraph V) (S : Finset V) : Prop := ∃ D : Model G, Within D S

theorem enlarge {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) :
    Witness G S → Witness G T := by
  rintro ⟨D,hd⟩
  exact ⟨D,fun p v hv => h (hd p v hv)⟩

def link (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V := G ⊔ .fromEdgeSet {e}

theorem link_adj {G : SimpleGraph V} {e : Sym2 V} {x y : V} :
    (link G e).Adj x y ↔ G.Adj x y ∨ s(x,y) = e ∧ x ≠ y := by
  simp [link,SimpleGraph.fromEdgeSet_adj]

variable [DecidableEq V]

def stretch (e : Sym2 V) (x : V) (start stop : V) : List V → List V
  | [] => if s(start,stop) = e then [x] else []
  | v :: vs =>
    let tail := v :: stretch e x v stop vs
    if s(start,v) = e then x :: tail else tail

theorem mem_stretch {e : Sym2 V} {x a b v : V} (is : List V) :
    v ∈ stretch e x a b is ↔ v ∈ is ∨ v = x ∧ e ∈ steps (a :: (is ++ [b])) := by
  induction is generalizing a with
  | nil =>
    simp only [stretch,steps,List.nil_append]
    split <;> simp_all [eq_comm]
  | cons u us ih =>
    simp only [stretch,List.cons_append,steps]
    split <;> simp_all [ih,eq_comm,or_assoc]
    tauto

theorem chain_stretch (G : SimpleGraph V) (u v x a b : V) (ux : G.Adj u x) (xv : G.Adj x v)
    (is : List V) (hc : List.Chain' (link G s(u,v)).Adj (a :: (is ++ [b]))) :
    List.Chain' G.Adj (a :: (stretch s(u,v) x a b is ++ [b])) := by
  have detour {p q : V} (h : s(p,q) = s(u,v)) : G.Adj p x ∧ G.Adj x q := by
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ux,xv⟩
    · exact ⟨xv.symm,ux.symm⟩
  have direct {p q : V} (h : (link G s(u,v)).Adj p q) (ne : s(p,q) ≠ s(u,v)) : G.Adj p q :=
    (link_adj.mp h).elim id (fun e => False.elim (ne e.1))
  induction is generalizing a with
  | nil =>
    obtain ⟨ab,_⟩ := List.chain'_cons.mp hc
    simp only [stretch]
    split
    · rename_i h
      simpa only [List.cons_append,List.nil_append,List.chain'_cons,List.chain'_singleton,and_true]
        using detour h
    · rename_i h
      exact List.chain'_cons.mpr ⟨direct ab h,List.chain'_singleton _⟩
  | cons k ks ih =>
    obtain ⟨ak,rest⟩ := List.chain'_cons.mp hc
    have tail := ih k rest
    simp only [stretch]
    split
    · rename_i h
      obtain ⟨ax,xk⟩ := detour h
      exact List.chain'_cons.mpr ⟨ax,List.chain'_cons.mpr ⟨xk,tail⟩⟩
    · rename_i h
      exact List.chain'_cons.mpr ⟨direct ak h,tail⟩

theorem nodup_stretch (e : Sym2 V) (x a b : V) (is : List V)
    (nd : (a :: (is ++ [b])).Nodup) (fresh : x ∉ a :: (is ++ [b])) :
    (stretch e x a b is).Nodup := by
  induction is generalizing a with
  | nil => simp only [stretch]; split <;> simp
  | cons k ks ih =>
    have tail := (List.nodup_cons.mp nd).2
    have fx : x ∉ k :: (ks ++ [b]) := fun h => fresh (List.mem_cons_of_mem _ h)
    have kx : k ≠ x := fun e => fx (List.mem_cons.mpr (Or.inl e.symm))
    have kn : k ∉ stretch e x k b ks := by
      intro hk
      rcases (mem_stretch ks).mp hk with hi | ⟨eq,_⟩
      · exact (List.nodup_cons.mp tail).1 (List.mem_append_left _ hi)
      · exact kx eq
    have htail := List.nodup_cons.mpr ⟨kn,ih k tail fx⟩
    simp only [stretch]
    split
    · rename_i h
      apply List.nodup_cons.mpr
      refine ⟨?_,htail⟩
      simp only [List.mem_cons,not_or]
      refine ⟨Ne.symm kx,?_⟩
      intro hx
      rcases (mem_stretch ks).mp hx with hi | ⟨_,he⟩
      · exact fx (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
      · rw [← h] at he
        exact (List.nodup_cons.mp nd).1 (mem_steps_endpoints _ a k he).1
    · exact htail

theorem restore_link (G : SimpleGraph V) {S T : Finset V} (sub : T ⊆ S)
    (u v x : V) (xin : x ∈ S) (fresh : x ∉ T) (ux : G.Adj u x) (xv : G.Adj x v) :
    Witness (link G s(u,v)) T → Witness G S := by
  rintro ⟨D,hd⟩
  have xf (p) : x ∉ nodes D p := fun h => fresh (hd p x h)
  let changed := fun p : Pair => stretch s(u,v) x (D.branch p.val.1) (D.branch p.val.2) (D.inside p)
  have old (p : Pair) {y} (h : y ∈ D.inside p) : y ∈ T :=
    hd p y (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have branch_in (i : Fin 4) : D.branch i ∈ T := by
    by_cases h : i = 0
    · subst i; exact hd ⟨(0,1),by decide⟩ _ (List.mem_cons_self ..)
    · have hpos : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr h
      exact hd ⟨(0,i),hpos⟩ _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  let D' : Model G :=
    { branch := D.branch
      inside := changed
      chain := fun p => chain_stretch G u v x _ _ ux xv (D.inside p) (D.chain p)
      nodup := fun p => nodup_stretch _ x _ _ _ (nodes_nodup D p) (xf p)
      avoids := by
        intro p i h
        rcases (mem_stretch (D.inside p)).mp h with orig | ⟨eq,_⟩
        · exact D.avoids p i orig
        · exact fresh (eq ▸ branch_in i)
      disjoint := by
        intro p q ne y hp hq
        rcases (mem_stretch (D.inside p)).mp hp with hpo | ⟨ey,ep⟩
        · rcases (mem_stretch (D.inside q)).mp hq with hqo | ⟨ey,_⟩
          · exact D.disjoint p q ne hpo hqo
          · exact fresh (ey ▸ old _ hpo)
        · rcases (mem_stretch (D.inside q)).mp hq with hqo | ⟨_,eq⟩
          · exact fresh (ey ▸ old _ hqo)
          · exact Finset.disjoint_left.mp (edgeSet_disjoint D p q ne)
              (List.mem_toFinset.mpr ep) (List.mem_toFinset.mpr eq) }
  refine ⟨D',fun p y hy => ?_⟩
  simp only [nodes,D',List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | hy | rfl
  · exact sub (branch_in _)
  · rcases (mem_stretch (D.inside p)).mp hy with hi | ⟨rfl,_⟩
    · exact sub (old _ hi)
    · exact xin
  · exact sub (branch_in _)

end MathPapers.Combinatorics.CGMNSubdivisionLift
