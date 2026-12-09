import MathPapers.Combinatorics.BKWVariableLists
import Mathlib.Data.List.Sublists

/-! A computable list of all c-subsets of a pool of 2c−1 extra colours.
A duplicate row pads either shore to size at least two for c = 0, 1. -/
namespace MathPapers.Combinatorics.BKWCounterPalettes

open Finset BKWVariableLists

def pool (c : ℕ) := 2*c-1

def family (c : ℕ) := List.sublistsLen c (List.range (pool c))

def side (c : ℕ) := max 2 (family c).length

theorem side_formula (c : ℕ) : side c = max 2 ((pool c).choose c) := by
  simp [side,family,List.length_sublistsLen]

def extra (c : ℕ) (i : Fin (side c)) : List ℕ :=
  if h : i.val < (family c).length then (family c)[i.val] else List.range c

theorem extra_spec (c : ℕ) (i : Fin (side c)) :
    (extra c i).Nodup ∧ (extra c i).length = c := by
  unfold extra
  split
  · rename_i h
    have mem := List.getElem_mem (l := family c) h
    obtain ⟨sub,size⟩ := List.mem_sublistsLen.mp mem
    exact ⟨List.nodup_range.sublist sub,size⟩
  · exact ⟨List.nodup_range,List.length_range⟩

theorem represents (c : ℕ) {S : Finset ℕ} (sub : S ⊆ range (pool c)) (size : S.card = c) :
    ∃ i : Fin (side c), (extra c i).toFinset = S := by
  let row := (List.range (pool c)).filter fun x => decide (x ∈ S)
  have ss : List.Sublist row (List.range (pool c)) := List.filter_sublist
  have eq : row.toFinset = S := by
    ext x
    simp [row]
    exact fun hx => mem_range.mp (sub hx)
  have len : row.length = c := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.sublist ss),eq,size]
  have mem : row ∈ family c := List.mem_sublistsLen.mpr ⟨ss,len⟩
  obtain ⟨k,hk,hrow⟩ := List.getElem_of_mem mem
  refine ⟨⟨k,hk.trans_le (le_max_right ..)⟩,?_⟩
  simpa [extra,hk,hrow] using eq

/-- Some row lies entirely on one side of any split of the extra palette. -/
theorem monochromatic_row (c : ℕ) (A : Finset ℕ) :
    ∃ i : Fin (side c), (extra c i).toFinset ⊆ A ∨ Disjoint (extra c i).toFinset A := by
  let U := range (pool c)
  let T := U ∩ A
  by_cases large : c ≤ T.card
  · obtain ⟨S,st,sz⟩ := exists_subset_card_eq large
    obtain ⟨i,eq⟩ := represents c (st.trans inter_subset_left) sz
    exact ⟨i,Or.inl (eq ▸ st.trans inter_subset_right)⟩
  · have card := card_sdiff_add_card_eq_card (s := T) (t := U) inter_subset_left
    have bound : c ≤ (U \ T).card := by
      change _ + T.card = (range (2*c-1)).card at card
      rw [card_range] at card
      omega
    obtain ⟨S,st,sz⟩ := exists_subset_card_eq bound
    obtain ⟨i,eq⟩ := represents c (st.trans sdiff_subset) sz
    refine ⟨i,Or.inr (Finset.disjoint_left.mpr ?_)⟩
    intro x hx ha
    have m := mem_sdiff.mp (st (eq ▸ hx))
    exact m.2 (mem_inter.mpr ⟨m.1,ha⟩)

def row (c : ℕ) (i : Fin (side c)) :=
  List.range (side c) ++ (extra c i).map (side c + ·)

theorem row_size (c : ℕ) (i : Fin (side c)) : (row c i).toFinset.card = side c+c := by
  obtain ⟨nd,len⟩ := extra_spec c i
  have clean : (row c i).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range,nd.map (fun _ _ h => Nat.add_left_cancel h),?_⟩
    intro x hx hm
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (List.mem_range.mp hx)
  rw [List.toFinset_card_of_nodup clean]
  simp [row,len]

def vertices (c : ℕ) : Input (side c+side c) ℕ :=
  Vector.ofFn (Fin.addCases (motive := fun _ => List ℕ) (row c) (row c))

theorem vertices_get (c : ℕ) (x : Fin (side c+side c)) :
    (vertices c).get x = Fin.addCases (motive := fun _ => List ℕ) (row c) (row c) x := by
  simp [vertices,Vector.get]

theorem vertices_left (c : ℕ) (i : Fin (side c)) :
    (vertices c).get (Fin.castAdd (side c) i) = row c i := by rw [vertices_get,Fin.addCases_left]

theorem vertices_right (c : ℕ) (i : Fin (side c)) :
    (vertices c).get (Fin.natAdd (side c) i) = row c i := by rw [vertices_get,Fin.addCases_right]

theorem vertex_size (c : ℕ) (x : Fin (side c+side c)) :
    ((vertices c).get x).toFinset.card = side c+c := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · rw [vertices_left,row_size]
  · rw [vertices_right,row_size]

end MathPapers.Combinatorics.BKWCounterPalettes
