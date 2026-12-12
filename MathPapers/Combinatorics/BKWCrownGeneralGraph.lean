import MathPapers.Combinatorics.BKWCompleteBipartite

/-! Edges in each row are indexed by all columns except the diagonal. -/
namespace MathPapers.Combinatorics.BKWCrownGeneralGraph

open Finset BKWCut BKWVertexGraph BKWShannon

abbrev Shore (n : ℕ) := Fin (n+1)
abbrev Vertex (n : ℕ) := Fin ((n+1)+(n+1))
abbrev Edge (n : ℕ) := Fin ((n+1)*n)

variable {n : ℕ}

def L (i : Shore n) : Vertex n := finSumFinEquiv (.inl i : Shore n ⊕ Shore n)
def R (i : Shore n) : Vertex n := finSumFinEquiv (.inr i : Shore n ⊕ Shore n)

@[simp]
theorem disjoint (i j : Shore n) : L i ≠ R j := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
@[simp]
theorem eq_L {i j : Shore n} : L i = L j ↔ i=j := by simp [L]
@[simp]
theorem eq_R {i j : Shore n} : R i = R j ↔ i=j := by simp [R]

def index (e : Edge n) : Shore n × Fin n := finProdFinEquiv.symm e
def row (e : Edge n) : Shore n := (index e).1
def col (e : Edge n) : Shore n := (row e).succAbove (index e).2

theorem off (e : Edge n) : row e ≠ col e := Fin.ne_succAbove _ _

theorem unique {e f : Edge n} (hr : row e = row f) (hc : col e = col f) : e = f := by
  apply (finProdFinEquiv (m := n+1) (n := n)).symm.injective
  apply Prod.ext hr
  unfold col at hc
  rw [hr] at hc
  exact Fin.succAbove_right_injective hc

def edge (i : Shore n) (k : Fin n) : Edge n := finProdFinEquiv (i,k)

@[simp]
theorem row_edge (i : Shore n) (k : Fin n) : row (edge i k) = i := by
  simp [row,index,edge]

@[simp]
theorem col_edge (i : Shore n) (k : Fin n) : col (edge i k) = i.succAbove k := by
  rw [col,row_edge]; simp [index,edge]

def graph (n : ℕ) : Multi ((n+1)+(n+1)) ((n+1)*n) where
  first := Vector.ofFn fun e => L (row e)
  second := Vector.ofFn fun e => R (col e)
  distinct := fun e => by simp [Vector.get]

@[simp]
theorem first (e : Edge n) : (graph n).first.get e = L (row e) := by
  simp [graph,Vector.get]

@[simp]
theorem second (e : Edge n) : (graph n).second.get e = R (col e) := by
  simp [graph,Vector.get]

theorem bipartite (n : ℕ) : ∃ s, twoColor (graph n) univ s := by
  refine ⟨fun x => (finSumFinEquiv.symm x : Shore n ⊕ Shore n).isLeft, ?_⟩
  intro x _ y _ adj
  obtain ⟨e,h⟩ := adj
  simp only [first,second] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [L,R,Equiv.symm_apply_apply] <;> exact fun h => Bool.noConfusion h

theorem occurs (i j : Shore n) (hne : i ≠ j) : ∃! e : Edge n, row e = i ∧ col e = j := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hne.symm
  exact ⟨edge i k, ⟨row_edge .., (col_edge ..).trans hk⟩, fun _ h =>
    unique (h.1.trans (row_edge ..).symm) (h.2.trans ((col_edge ..).trans hk).symm)⟩

theorem cross_iff (i j : Shore n) : linked (graph n) (L i) (R j) ↔ i ≠ j := by
  constructor
  · rintro ⟨e, h⟩
    simp only [first,second,eq_L,eq_R,disjoint,false_and,or_false] at h
    exact h.1 ▸ h.2 ▸ off e
  · intro h
    obtain ⟨e,⟨hr,hc⟩,_⟩ := occurs i j h
    exact ⟨e,Or.inl ⟨by rw [first,hr],by rw [second,hc]⟩⟩

theorem left_degree (i : Shore n) : (star (graph n) (L i)).card = n := by
  have eq : star (graph n) (L i) = univ.image (edge i) := by
    ext e
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective e
    change edge j k ∈ star (graph n) (L i) ↔ _
    simp only [star,mem_filter,mem_univ,true_and,incident,first,second,eq_L,disjoint,
      or_false,mem_image,row_edge]
    constructor
    · rintro rfl; exact ⟨k,rfl⟩
    · rintro ⟨t,h⟩; exact (row_edge i t).symm.trans ((congrArg row h).trans (row_edge j k))
  rw [eq,card_image_of_injective]
  · simp
  · exact fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem right_degree (j : Shore n) : (star (graph n) (R j)).card = n := by
  have mem (e : Edge n) : e ∈ star (graph n) (R j) ↔ j = col e := by
    simp [star,incident,Ne.symm (disjoint _ _)]
  have eq : (star (graph n) (R j)).image row = univ.erase j := by
    ext i
    simp only [mem_image,mem,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨e,rfl,rfl⟩
      exact off e
    · intro h
      obtain ⟨e,⟨hr,hc⟩,_⟩ := occurs i j h
      exact ⟨e,hc.symm,hr⟩
  have inj : Set.InjOn row (star (graph n) (R j) : Set (Edge n)) :=
    fun e he f hf h => unique h (((mem e).mp he).symm.trans ((mem f).mp hf))
  rw [←card_image_of_injOn inj,eq]
  simp

theorem degree (x : Vertex n) : (star (graph n) x).card = n := by
  obtain ⟨i|j,rfl⟩ := (finSumFinEquiv (m := n+1) (n := n+1)).surjective x
  · exact left_degree i
  · exact right_degree j

theorem maximum (n : ℕ) : maxDegree (graph n) = n := by
  apply le_antisymm (Finset.sup_le (fun x _ => (degree x).le))
  exact (degree (L (0 : Shore n))).ge.trans
    (le_sup (f := fun z => (star (graph n) z).card) (mem_univ _))

end MathPapers.Combinatorics.BKWCrownGeneralGraph
