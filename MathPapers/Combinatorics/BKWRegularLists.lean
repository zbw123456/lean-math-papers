import MathPapers.Combinatorics.BKWTheoremCCounterexamples
import MathPapers.Combinatorics.MZNCompleteBipartite

/-! At the exact degree edge budget, a regular bipartite graph reduces
the mixed total-list parameter to vertex choosability of its support. -/
namespace MathPapers.Combinatorics.BKWRegularLists

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWDecomposition BKWSevenChoice BKWSectionSevenQuestions MZNCompleteBipartite
variable {n m d c : ℕ}

def vertexChoosable (G : Multi n m) (k : ℕ) := ∀ V : Input n ℕ,
    (∀ x, k ≤ (V.get x).toFinset.card) → ∃ v, vertexLegal G V v

def regular (G : Multi n m) (d : ℕ) := ∀ x, (star G x).card = d

theorem degree_bound (G : Multi n m) (h : regular G d) : maxDegree G ≤ d :=
  Finset.sup_le fun x _ => (h x).le

theorem used_all (G : Multi n m) (reg : regular G d) {E : Input m ℕ} {w}
    (P : Finset ℕ) (size : P.card = d) (lists : ∀ e, (E.get e).toFinset = P)
    (ok : coloring G E w) (x : Fin n) : used G w x = P := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨e,_,rfl⟩ := mem_image.mp hy
    exact lists e ▸ List.mem_toFinset.mpr (ok.1 e)
  · unfold used
    rw [card_image_of_injOn (star_injection G ok x),reg x,size]

def rest (V : Input n ℕ) (P : Finset ℕ) : Input n ℕ :=
  Vector.ofFn fun x => (V.get x).filter (fun a => decide (a ∉ P))

theorem rest_mem (V : Input n ℕ) (P : Finset ℕ) (x a) :
    a ∈ (rest V P).get x ↔ a ∈ V.get x ∧ a ∉ P := by simp [rest,BKWRegularize.row_get]

theorem fixed_iff (G : Multi n m) (reg : regular G d) (bp : ∃ s, twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (P : Finset ℕ) (sz : P.card = d)
    (hs : ∀ e, (E.get e).toFinset = P) :
    (∃ z, totalLegal G V E z) ↔ ∃ v, vertexLegal G (rest V P) v := by
  constructor
  · rintro ⟨⟨v,w⟩,ok⟩
    refine ⟨v,fun x => (rest_mem ..).2 ⟨ok.1.1 x,?_⟩,ok.1.2⟩
    rw [←used_all G reg P sz hs ok.2.1 x]
    rintro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    exact BKWTheoremCCounterexamples.avoids_incident ok he eq
  · rintro ⟨v,hv⟩
    obtain ⟨w,_,hw⟩ := edgeStage_correct G E bp (fun e => by rw [hs e,sz]; exact degree_bound G reg)
    refine ⟨(v,w),extend_edges G V E v w hw ⟨fun x => ?_,hv.2⟩⟩
    rw [residual_mem,used_all G reg P sz hs hw x]
    exact (rest_mem ..).1 (hv.1 x)

theorem from_vertex (G : Multi n m) (cap : maxDegree G ≤ d) (bp : ∃ s, twoColor G univ s)
    (choose : vertexChoosable G c) : mixedChoosable G (d+c) d := by
  intro V E hv he
  obtain ⟨w,_,hw⟩ := edgeStage_correct G E bp (fun e => cap.trans (he e))
  obtain ⟨v,ok⟩ := choose (residual G V w) (fun x => by
    have reduce := (hv x).trans (residual_count G V w x)
    have deg := (BKWSectionSeven.degree_le_max G x).trans cap
    omega)
  exact ⟨(v,w),extend_edges G V E v w hw ok⟩

def addBase (d : ℕ) (V : Input n ℕ) : Input n ℕ :=
  Vector.ofFn fun x => List.range d ++ (V.get x).map (d+·)

theorem base_card (d : ℕ) (V : Input n ℕ) (x) :
    ((addBase d V).get x).toFinset.card = d+(V.get x).toFinset.card := by
  let f : ℕ ↪ ℕ := ⟨(d+·),fun _ _ h => Nat.add_left_cancel h⟩
  have eq : ((addBase d V).get x).toFinset = range d ∪ (V.get x).toFinset.map f := by
    ext y
    simp [addBase,BKWRegularize.row_get,f]
  have dis : Disjoint (range d) ((V.get x).toFinset.map f) := by
    apply disjoint_left.mpr
    intro y hy hm
    obtain ⟨z,_,rfl⟩ := mem_map.mp hm
    exact (Nat.not_lt_of_ge (Nat.le_add_right d z)) (mem_range.mp hy)
  rw [eq,card_union_of_disjoint dis,card_range,card_map]

theorem recover_vertex (G : Multi n m) (V : Input n ℕ) (d : ℕ) {v}
    (ok : vertexLegal G (rest (addBase d V) (range d)) v) : ∃ u, vertexLegal G V u := by
  let u := Vector.ofFn (fun x => v.get x-d)
  have read (x) : ∃ a ∈ V.get x, d+a = v.get x := by
    have h := (rest_mem ..).1 (ok.1 x)
    simp only [addBase,BKWRegularize.row_get,List.mem_append,List.mem_range,List.mem_map] at h
    rcases h.1 with hlow|hmap
    · exact False.elim (h.2 (mem_range.mpr hlow))
    · exact hmap
  refine ⟨u,fun x => ?_,fun x y h eq => ok.2 x y h ?_⟩
  · obtain ⟨a,ha,eq⟩ := read x
    simpa [u,BKWRegularize.row_get,←eq] using ha
  · obtain ⟨a,_,ea⟩ := read x
    obtain ⟨b,_,eb⟩ := read y
    simp [u,BKWRegularize.row_get,←ea,←eb] at eq
    omega

theorem regular_iff (G : Multi n m) (reg : regular G d) (bp : ∃ s, twoColor G univ s) :
    mixedChoosable G (d+c) d ↔ vertexChoosable G c := by
  refine ⟨?_,from_vertex G (degree_bound G reg) bp⟩
  intro choose V hv
  obtain ⟨v,ok⟩ := (fixed_iff G reg bp (addBase d V) (palette m d) (range d)
    (card_range d) (fun e => palette_get e d)).1 (choose _ _ (fun x => by rw [base_card]; exact Nat.add_le_add_left (hv x) _)
      (fun e => by rw [palette_get,card_range]))
  exact recover_vertex G V d ok

end MathPapers.Combinatorics.BKWRegularLists
