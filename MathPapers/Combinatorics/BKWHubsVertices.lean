import MathPapers.Combinatorics.BKWHubsLight

/-! Simultaneous extension from an arbitrary set on one shore. -/
namespace MathPapers.Combinatorics.BKWHubsVertices
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWVertexTheorem BKWVertexPaint BKWHubsBalance BKWHubsLight
open BKWBouquetVertices (pieces pieces_ok)
variable {n m : ℕ} {C : Type*} [DecidableEq C]
set_option Elab.async false
set_option maxHeartbeats 650000

def shape (G : Multi n m) (H : Nodes n) := ∀ x, x∉H →
  (nbr G univ x).card≤2 ∨ (star G x).card+(nbr G univ x).card≤maxDegree G+1

def enough (G : Multi n m) (H : Nodes n) (L : Input n C) :=
  ∀ x, x∉H → maxDegree G+2≤(pal L x).card+(star G x).card

theorem room (G : Multi n m) (H : Nodes n) (L : Input n C) (bound : shape G H) (h : enough G H L)
    (p : Paint n C) (x : Fin n) (hx : x∈univ \ H) :
    (nbr G (univ \ H) x).card≤(pal (residual G H L p) x).card ∧
    ((pal (residual G H L p) x).card≤(nbr G (univ \ H) x).card →
      (star G x).card=maxDegree G ∧ (nbr G univ x).card=2) := by
  have ne := (mem_sdiff.mp hx).2
  have lim := h x ne
  have deg := degree_le_max G x
  have part := nbr_split G univ H (subset_univ _) x
  have usedlim := used_le G H p x
  have a := Finset.card_le_card_sdiff_add_card (s:=pal L x) (t:=used G H p x)
  rw [pal_residual]
  rcases bound x ne with small|low <;> exact ⟨by omega,fun _ => ⟨by omega,by omega⟩⟩

theorem good (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (bound : shape G H) (ok : clear G H)
    (L : Input n C) (h : enough G H L) (p : Paint n C) (x : Fin n) (hx : x∈univ \ H) :
    qualifies G (component G (univ \ H) x) (residual G H L p) := by
  let D := component G (univ \ H) x
  obtain ⟨inD,sub,cl⟩ := component_spec G (univ \ H) hx
  by_cases extra : ∃ y∈D, (nbr G D y).card < (pal (residual G H L p) y).card
  · exact Or.inl extra
  push_neg at extra
  have iso : BKWHubsBalance.closed G H D :=
    ⟨disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (sub hy)).2),
      fun a ha y ne => cl a ha y (mem_sdiff.mpr ⟨mem_univ _,ne⟩)⟩
  have all (y) (hy : y∈D) : (star G y).card=maxDegree G ∧ (nbr G univ y).card=2 :=
    (room G H L bound h p y (sub hy)).2 ((extra y hy).trans (card_le_card (filter_subset_filter _ sub)))
  have none : ¬ hits G H D := fun meet =>
    ok x hx meet (uniform G s bp b H D centres iso (fun y hy => (all y hy).1) (fun y hy => (all y hy).2))
  refine Or.inr (BKWSupportLists.good_block G inD (component_connected G _ x)
    (fun a _ v _ => bp a (mem_univ _) v (mem_univ _)) ?_)
  intro y hy
  rw [← (all y hy).2]
  apply card_le_card
  intro u hu
  have link := (mem_filter.mp hu).2
  have ne : u∉H := fun hz => none ⟨y,hy,u,hz,link⟩
  exact mem_filter.mpr ⟨iso.2 y hy u ne link,link⟩

def paint (G : Multi n m) (H : Nodes n) (c : Fin n → C) (L : Input n C) :=
  let p := Vector.ofFn fun x => some (c x)
  merge H p (pieces G (univ \ H) (residual G H L p))

theorem paint_ok (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (bound : shape G H) (ok : clear G H)
    (c : Fin n → C) (L : Input n C) (mem : ∀ z∈H, c z∈L.get z) (h : enough G H L) :
    valid G univ L (paint G H c L) := by
  let p := Vector.ofFn fun x => some (c x)
  have old : valid G H L p := by
    constructor
    · intro x hx
      simpa [p,BKWRegularize.row_get] using mem x hx
    · intro x hx y hy rel
      exact (bp x (mem_univ _) y (mem_univ _) rel ((centres x hx).trans (centres y hy).symm)).elim
  have tail := pieces_ok G (univ \ H) (residual G H L p)
    (fun x hx => (room G H L bound h p x hx).1) (good G s bp b H centres bound ok L h p)
  have ans := merge_valid G _ _ L p _ old tail
  rwa [show H∪(univ \ H)=univ by simp] at ans

end MathPapers.Combinatorics.BKWHubsVertices
