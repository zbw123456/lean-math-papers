import MathPapers.Combinatorics.BKWVertexGraph
import Mathlib.Logic.Equiv.Fin.Basic

/-! Indexed endpoint rows of the complete bipartite graph. Each pair of
shore indices occurs exactly once, including for rectangular boards. -/
namespace MathPapers.Combinatorics.BKWCompleteBipartite

open Finset BKWCut BKWVertexGraph BKWShannon
variable {a b d : ℕ}

def left (b : ℕ) (i : Fin a) := Fin.castAdd b i

def right (a : ℕ) (j : Fin b) := Fin.natAdd a j

def edge (i : Fin a) (j : Fin b) : Fin (a*b) := finProdFinEquiv (i,j)

theorem shores_distinct (i : Fin a) (j : Fin b) : left b i ≠ right a j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = a + j.val at h
  omega

def graph (a b : ℕ) : Multi (a+b) (a*b) where
  first := Vector.ofFn fun e => left b (finProdFinEquiv.symm e).1
  second := Vector.ofFn fun e => right a (finProdFinEquiv.symm e).2
  distinct := fun e => by simp [Vector.get,shores_distinct]

@[simp]
theorem first_edge (i : Fin a) (j : Fin b) : (graph a b).first.get (edge i j) = left b i := by
  have get (e : Fin (a*b)) : (graph a b).first.get e = left b (finProdFinEquiv.symm e).1 := by
    simp [graph,Vector.get]
  rw [get,edge,Equiv.symm_apply_apply]

@[simp]
theorem second_edge (i : Fin a) (j : Fin b) : (graph a b).second.get (edge i j) = right a j := by
  have get (e : Fin (a*b)) : (graph a b).second.get e = right a (finProdFinEquiv.symm e).2 := by
    simp [graph,Vector.get]
  rw [get,edge,Equiv.symm_apply_apply]

theorem left_inj {i k : Fin a} : left b i = left b k ↔ i = k := ⟨fun h => Fin.ext (congrArg (fun x : Fin (a+b) => x.val) h),congrArg _⟩

theorem right_inj {j k : Fin b} : right a j = right a k ↔ j = k := by
  constructor
  · intro h
    have := congrArg Fin.val h
    change a + j.val = a + k.val at this
    exact Fin.ext (Nat.add_left_cancel this)
  · exact congrArg _

theorem cross_edge (i : Fin a) (j : Fin b) : ∃! e,
    (graph a b).first.get e = left b i ∧ (graph a b).second.get e = right a j := by
  refine ⟨edge i j,⟨first_edge ..,second_edge ..⟩,?_⟩
  rintro e he
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective e
  change (graph a b).first.get (edge k l) = _ ∧ (graph a b).second.get (edge k l) = _ at he
  simp only [first_edge,second_edge,left_inj,right_inj] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

theorem cross_linked (i : Fin a) (j : Fin b) : linked (graph a b) (left b i) (right a j) := by
  obtain ⟨e,he,_⟩ := cross_edge i j
  exact ⟨e,Or.inl he⟩

theorem bipartite (a b : ℕ) : ∃ s, twoColor (graph a b) univ s := by
  refine ⟨fun x => decide (x.val < a),?_⟩
  intro x _ y _ adj
  obtain ⟨e,h⟩ := adj
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  change ((graph a b).first.get (edge i j) = x ∧ (graph a b).second.get (edge i j) = y) ∨
    ((graph a b).first.get (edge i j) = y ∧ (graph a b).second.get (edge i j) = x) at h
  simp only [first_edge,second_edge] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [left,right,i.isLt]

theorem left_star (i : Fin a) : star (graph a b) (left b i) = univ.image (edge i) := by
  ext e
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  change edge k j ∈ star (graph a b) (left b i) ↔ _
  simp only [star,mem_filter,mem_univ,true_and,incident,first_edge,second_edge,left_inj,
    shores_distinct,or_false,mem_image]
  constructor
  · rintro rfl; exact ⟨j,rfl⟩
  · rintro ⟨l,h⟩
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem right_star (j : Fin b) : star (graph a b) (right a j) = univ.image (fun i => edge i j) := by
  ext e
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective e
  change edge i k ∈ star (graph a b) (right a j) ↔ _
  simp only [star,mem_filter,mem_univ,true_and,incident,first_edge,second_edge,
    Ne.symm (shores_distinct _ _),false_or,right_inj,mem_image]
  constructor
  · rintro rfl; exact ⟨i,rfl⟩
  · rintro ⟨l,h⟩
    exact congrArg Prod.snd (finProdFinEquiv.injective h)

theorem degree (x : Fin (d+d)) : (star (graph d d) x).card = d := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · change (star (graph d d) (left d i)).card = d
    rw [left_star,card_image_of_injective]
    · simp
    · exact fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)
  · change (star (graph d d) (right d j)).card = d
    rw [right_star,card_image_of_injective]
    · simp
    · exact fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)

theorem maximum (d : ℕ) : maxDegree (graph d d) = d := by
  apply le_antisymm (Finset.sup_le (fun x _ => (degree x).le))
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    let x := left (d+1) (0 : Fin (d+1))
    exact (degree x).ge.trans (le_sup (f := fun z => (star (graph (d+1) (d+1)) z).card) (mem_univ x))

end MathPapers.Combinatorics.BKWCompleteBipartite
