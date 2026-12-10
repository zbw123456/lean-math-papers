import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-! Four branch vertices and six internally disjoint paths. Each path is
oriented from the smaller branch index to the larger branch index. -/
namespace MathPapers.Combinatorics.CGMNSubdivision

open Finset
variable {V : Type*}

abbrev Pair := {p : Fin 4 × Fin 4 // p.1 < p.2}

structure Model (G : SimpleGraph V) where
  branch : Fin 4 ↪ V
  inside : Pair → List V
  chain : ∀ p, List.Chain' G.Adj (branch p.val.1 :: (inside p ++ [branch p.val.2]))
  nodup : ∀ p, (inside p).Nodup
  avoids : ∀ p i, branch i ∉ inside p
  disjoint : ∀ p q, p ≠ q → (inside p).Disjoint (inside q)

def nodes {G : SimpleGraph V} (D : Model G) (p : Pair) : List V :=
  D.branch p.val.1 :: (D.inside p ++ [D.branch p.val.2])

theorem nodes_nodup {G : SimpleGraph V} (D : Model G) (p : Pair) : (nodes D p).Nodup := by
  have ne : D.branch p.val.1 ≠ D.branch p.val.2 := fun h => (ne_of_lt p.property) (D.branch.injective h)
  simp [nodes,List.nodup_append,D.nodup,D.avoids,ne,List.disjoint_singleton]

def steps : List V → List (Sym2 V)
  | a :: b :: xs => s(a,b) :: steps (b :: xs)
  | _ => []

def edgeSet [DecidableEq V] {G : SimpleGraph V} (D : Model G) (p : Pair) : Finset (Sym2 V) :=
  (steps (nodes D p)).toFinset

theorem mem_steps_of_split (pre suf : List V) (x y : V) :
    s(x,y) ∈ steps (pre ++ x :: y :: suf) := by
  induction pre with
  | nil => simp [steps]
  | cons a pre ih =>
    cases pre with
    | nil => simp [steps]
    | cons b tail => simpa only [List.cons_append,steps,List.mem_cons] using Or.inr ih

theorem mem_edgeSet_of_split [DecidableEq V] {G : SimpleGraph V} (D : Model G) (p : Pair)
    (pre suf : List V) (x y : V) (h : nodes D p = pre ++ x :: y :: suf) :
    s(x,y) ∈ edgeSet D p := by
  rw [edgeSet,List.mem_toFinset,h]
  exact mem_steps_of_split pre suf x y

theorem mem_steps_endpoints (xs : List V) (x y : V) (h : s(x,y) ∈ steps xs) : x ∈ xs ∧ y ∈ xs := by
  induction xs with
  | nil => simp [steps] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [steps] at h
    | cons b xs =>
      rcases List.mem_cons.mp h with eq | tail
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih tail).1,List.mem_cons_of_mem _ (ih tail).2⟩

theorem mem_steps_adj {G : SimpleGraph V} (xs : List V) (hc : List.Chain' G.Adj xs)
    (x y : V) (h : s(x,y) ∈ steps xs) : G.Adj x y := by
  induction xs with
  | nil => simp [steps] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [steps] at h
    | cons b xs =>
      obtain ⟨ab,hb⟩ := List.chain'_cons.mp hc
      rcases List.mem_cons.mp h with eq | rest
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ab
        · exact ab.symm
      · exact ih hb rest

theorem common_node {G : SimpleGraph V} (D : Model G) {p q : Pair} (ne : p ≠ q)
    {x : V} (hp : x ∈ nodes D p) (hq : x ∈ nodes D q) :
    ∃ i, D.branch i = x ∧ (i = p.val.1 ∨ i = p.val.2) ∧ (i = q.val.1 ∨ i = q.val.2) := by
  simp only [nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp hq
  rcases hp with rfl | inner | rfl
  · refine ⟨_,rfl,Or.inl rfl,?_⟩
    exact hq.elim (fun h => Or.inl (D.branch.injective h)) (fun h =>
      h.elim (fun hi => False.elim (D.avoids _ _ hi)) (fun he => Or.inr (D.branch.injective he)))
  · rcases hq with rfl | hit | rfl
    · exact (D.avoids _ _ inner).elim
    · exact (D.disjoint p q ne inner hit).elim
    · exact (D.avoids _ _ inner).elim
  · refine ⟨_,rfl,Or.inr rfl,?_⟩
    exact hq.elim (fun h => Or.inl (D.branch.injective h)) (fun h =>
      h.elim (fun hi => False.elim (D.avoids _ _ hi)) (fun he => Or.inr (D.branch.injective he)))

theorem edgeSet_disjoint [DecidableEq V] {G : SimpleGraph V} (D : Model G) (p q : Pair)
    (ne : p ≠ q) : Disjoint (edgeSet D p) (edgeSet D q) := by
  rw [Finset.disjoint_left]
  intro e ep eq
  induction e using Sym2.inductionOn with
  | _ x y =>
    have sp := List.mem_toFinset.mp ep
    have sq := List.mem_toFinset.mp eq
    obtain ⟨xp,yp⟩ := mem_steps_endpoints _ x y sp
    obtain ⟨xq,yq⟩ := mem_steps_endpoints _ x y sq
    obtain ⟨i,ix,ip,iq⟩ := common_node D ne xp xq
    obtain ⟨j,jy,jp,jq⟩ := common_node D ne yp yq
    have xy := (mem_steps_adj _ (D.chain p) x y sp).ne
    have ij : i ≠ j := by rintro rfl; exact xy (ix.symm.trans jy)
    apply ne
    apply Subtype.ext
    have hp := p.property
    have hq := q.property
    apply Prod.ext <;> omega

end MathPapers.Combinatorics.CGMNSubdivision
