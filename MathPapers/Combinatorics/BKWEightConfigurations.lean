import MathPapers.Combinatorics.BKWSevenSurface

/-! Section 6, pp. 198–199. A low shore determines all its incident
rows, so a 3-alternator can be returned as a single vertex mask. -/
namespace MathPapers.Combinatorics.BKWEightConfigurations
open Finset BKWCut BKWVertexGraph BKWSevenState BKWSevenSurface
variable {n m : ℕ}

def deg (G : Multi n m) (x : Fin n) := (star G x).card
def light (G : Multi n m) (e : Fin m) := deg G (G.first.get e)+deg G (G.second.get e) ≤ 13
instance (G : Multi n m) (e) : Decidable (light G e) := inferInstanceAs (Decidable (_ ≤ _))
def heavy (G : Multi n m) := ∀ e, ¬light G e

theorem heavy_adj {G : Multi n m} (h : heavy G) {x y} (xy : linked G x y) : 14 ≤ deg G x+deg G y := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := xy <;> have bound := h e <;> unfold light at bound <;> omega

theorem pair_adj (G : Multi n m) (e) : linked G (G.first.get e) (G.second.get e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem neighbors_eq (G : Multi n m) (x) : nbr G univ x = (star G x).image (opposite G x) := by
  ext y
  constructor
  · intro h
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (mem_filter.mp h).2
    · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,by simp [opposite]⟩
    · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩,by simp [opposite,G.distinct]⟩
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,e,?_⟩
    rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [opposite,G.distinct]

theorem neighbor_count {G : Multi n m} (sg : simple G) (x) : (nbr G univ x).card=deg G x := by
  rw [neighbors_eq,card_image_of_injOn (sg x)]; rfl

def low (G : Multi n m) := univ.filter fun x => 2≤deg G x ∧ deg G x≤3
def shore (G : Multi n m) (U : Nodes n) := univ.filter fun w => (nbr G U w).Nonempty
def rows (G : Multi n m) (U : Nodes n) := univ.filter fun e => G.first.get e ∈ U ∨ G.second.get e ∈ U
def independent (G : Multi n m) (U : Nodes n) := ∀ x ∈ U, ∀ y ∈ U, ¬linked G x y

theorem low_independent {G : Multi n m} (h : heavy G) {U} (sub : U ⊆ low G) : independent G U := by
  intro x hx y hy adj
  have a := (mem_filter.mp (sub hx)).2
  have b := (mem_filter.mp (sub hy)).2
  have := heavy_adj h adj
  omega

def accepts (G : Multi n m) (U : Nodes n) (w : Fin n) :=
  3≤(nbr G U w).card ∨ ((nbr G U w).card=2 ∧ ∀ u ∈ nbr G U w, deg G u+deg G w=14)

instance (G : Multi n m) (U w) : Decidable (accepts G U w) := by unfold accepts; infer_instance

def threeAlternator (G : Multi n m) (U : Nodes n) :=
  U.Nonempty ∧ U ⊆ low G ∧ independent G U ∧ ∀ w ∈ shore G U, accepts G U w

theorem in_shore {G : Multi n m} {U : Nodes n} {u w} (hu : u ∈ U) (adj : linked G u w) : w ∈ shore G U :=
  mem_filter.mpr ⟨mem_univ _,u,mem_filter.mpr ⟨hu,swap G adj⟩⟩

theorem shore_mono (G : Multi n m) {U V : Nodes n} (sub : U ⊆ V) : shore G U ⊆ shore G V := by
  intro w hw
  obtain ⟨u,hu⟩ := (mem_filter.mp hw).2
  exact in_shore (sub (mem_filter.mp hu).1) (swap G (mem_filter.mp hu).2)

theorem disjoint_shores {G : Multi n m} {U} (ind : independent G U) : Disjoint U (shore G U) := by
  apply disjoint_left.mpr
  intro w hw hs
  obtain ⟨u,hu⟩ := (mem_filter.mp hs).2
  exact ind w hw u (mem_filter.mp hu).1 (mem_filter.mp hu).2

theorem all_low_rows {G : Multi n m} {U : Nodes n} {u} (hu : u∈U) :
    incidentRows G (rows G U) u = star G u := by
  ext e
  constructor
  · exact fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro h
    have i := (mem_filter.mp h).2
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,i⟩
    rcases i with rfl|rfl
    · exact Or.inl hu
    · exact Or.inr hu

theorem high_rows {G : Multi n m} (sg : simple G) {U : Nodes n} {w} (out : w∉U) :
    degree G (rows G U) w=(nbr G U w).card := by
  have eq : (incidentRows G (rows G U) w).image (opposite G w) = nbr G U w := by
    ext x; constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨row,inc⟩ := mem_filter.mp he
      have u := (mem_filter.mp row).2
      rcases inc with rfl|rfl <;> simp [opposite,G.distinct] at * <;> apply mem_filter.mpr
      · exact ⟨u.resolve_left out,pair_adj ..⟩
      · exact ⟨u.resolve_right out,swap G (pair_adj ..)⟩
    · intro hx
      obtain ⟨xu,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp hx
      · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr xu⟩,Or.inl rfl⟩,by simp [opposite]⟩
      · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl xu⟩,Or.inr rfl⟩,by simp [opposite,G.distinct]⟩
  rw [←eq,card_image_of_injOn]
  · rfl
  · exact (sg w).mono (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)

theorem three_alternator_subgraph {G : Multi n m} (sg : simple G) {U} (h : threeAlternator G U) :
    Disjoint U (shore G U) ∧ (∀ u ∈ U, 2≤deg G u ∧ deg G u≤3 ∧ degree G (rows G U) u=deg G u) ∧
    ∀ w ∈ shore G U, 3≤degree G (rows G U) w ∨
      ((nbr G U w).card=2 ∧ ∀ u ∈ nbr G U w, deg G u+deg G w=14) := by
  have dis := disjoint_shores h.2.2.1
  refine ⟨dis,fun u hu => ?_,fun w hw => ?_⟩
  · have a := (mem_filter.mp (h.2.1 hu)).2
    exact ⟨a.1,a.2,congrArg Finset.card (all_low_rows hu)⟩
  · rw [high_rows sg (fun h => disjoint_left.mp dis h hw)]
    exact h.2.2.2 w hw

/-- The paper's bipartite edge subgraph with both shores supplied. Every low
vertex retains its entire degree; consequently its neighbours in the input
are exactly its neighbours in the subgraph. -/
def paperAlternator (G : Multi n m) (F : Finset (Fin m)) (U W : Nodes n) :=
  U.Nonempty ∧ Disjoint U W ∧
  (∀ e∈F, (G.first.get e∈U ∧ G.second.get e∈W) ∨ (G.second.get e∈U ∧ G.first.get e∈W)) ∧
  (∀ u∈U, 2≤deg G u ∧ deg G u≤3 ∧ degree G F u=deg G u) ∧
  (∀ w∈W, 3≤degree G F w ∨ (degree G F w=2 ∧ ∀ u∈nbr G U w, deg G u+deg G w=14))

theorem paper_iff {G : Multi n m} (sg : simple G) (U) :
    threeAlternator G U ↔ ∃ F W, paperAlternator G F U W := by
  constructor
  · intro h
    obtain ⟨dis,lowSide,highSide⟩ := three_alternator_subgraph sg h
    refine ⟨rows G U,shore G U,h.1,dis,?_,lowSide,?_⟩
    · intro e he
      rcases (mem_filter.mp he).2 with a|b
      · exact Or.inl ⟨a,in_shore a (pair_adj G e)⟩
      · exact Or.inr ⟨b,in_shore b (swap G (pair_adj G e))⟩
    · intro w hw
      rcases highSide w hw with yes|⟨two,both⟩
      · exact Or.inl yes
      · exact Or.inr ⟨(high_rows sg (fun h => disjoint_left.mp dis h hw)).trans two,both⟩
  · rintro ⟨F,W,ne,dis,cross,small,high⟩
    have includes (u) (hu : u∈U) : incidentRows G F u=BKWCut.star G u :=
      eq_of_subset_of_card_le (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
        (small u hu).2.2.ge
    have eq : F=rows G U := by
      ext e
      constructor
      · intro he
        exact mem_filter.mpr ⟨mem_univ _,(cross e he).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      · intro he
        rcases (mem_filter.mp he).2 with a|b
        · exact (mem_filter.mp ((includes _ a).symm ▸ (show e∈BKWCut.star G _ from mem_filter.mpr ⟨mem_univ e,Or.inl rfl⟩))).1
        · exact (mem_filter.mp ((includes _ b).symm ▸ (show e∈BKWCut.star G _ from mem_filter.mpr ⟨mem_univ e,Or.inr rfl⟩))).1
    subst F
    have far {u w} (hu : u∈U) (adj : linked G u w) : w∈W := by
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adj
      · rcases cross e (mem_filter.mpr ⟨mem_univ _,Or.inl hu⟩) with a|b
        · exact a.2
        · exact (disjoint_left.mp dis hu b.2).elim
      · rcases cross e (mem_filter.mpr ⟨mem_univ _,Or.inr hu⟩) with a|b
        · exact (disjoint_left.mp dis hu a.2).elim
        · exact b.2
    refine ⟨ne,fun u hu => mem_filter.mpr ⟨mem_univ _,(small u hu).1,(small u hu).2.1⟩,
      fun u hu w hw adj => disjoint_left.mp dis hw (far hu adj),?_⟩
    intro w hw
    obtain ⟨u,nb⟩ := (mem_filter.mp hw).2
    have wW := far (mem_filter.mp nb).1 (swap G (mem_filter.mp nb).2)
    have ok := high w wW
    rw [high_rows sg (fun h => disjoint_left.mp dis h wW)] at ok
    exact ok

theorem exceptional_degrees {G : Multi n m} {U w} (h : threeAlternator G U) (hw : w∈shore G U)
    (two : (nbr G U w).card=2) : deg G w=11 ∨ deg G w=12 := by
  obtain ⟨u,hu⟩ := (mem_filter.mp hw).2
  have bounds := (mem_filter.mp (h.2.1 (mem_filter.mp hu).1)).2
  rcases h.2.2.2 w hw with three|⟨_,both⟩
  · omega
  · have := both u hu; omega

end MathPapers.Combinatorics.BKWEightConfigurations
