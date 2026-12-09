import MathPapers.Combinatorics.BKWSevenPeel
import MathPapers.Combinatorics.BKWSevenAlternator
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum

/-! Four-list total colouring at maximum degree two. In a saturated component,
four consecutive vertex/edge items induce a diamond; a double edge has slack. -/
namespace MathPapers.Combinatorics.BKWSevenDiamond
open Finset BKWCut BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenAlternator
variable {n m : ℕ}

def diamond : Multi 4 5 := ⟨#v[0,0,1,1,2],#v[1,2,2,3,3],by decide⟩

def tile (G : Multi n m) (u : Fin n) (e f : Fin m) : Vector (Item n m) 4 :=
  #v[.inl (opposite G u e),.inr e,.inl u,.inr f]

def members (a : Vector (Item n m) 4) := Finset.univ.image a.get

theorem member_tile (a : Vector (Item n m) 4) (i) : a.get i ∈ members a := mem_image.mpr ⟨i,mem_univ _,rfl⟩

def occurs (G : Multi n m) (S : Active n m) (u : Fin n) (e f : Fin m) :=
  incident G u e ∧ incident G u f ∧ opposite G u e ≠ opposite G u f ∧ members (tile G u e f) ⊆ S

instance (G : Multi n m) (S u e f) : Decidable (occurs G S u e f) := by unfold occurs; infer_instance

theorem neighbor_cap (G : Multi n m) (cap : BKWShannon.maxDegree G ≤ 2) (t : Item n m) :
    (neighbors G univ t).card ≤ 4 := by
  cases t with
  | inl v =>
    have h := vertex_neighbors G univ (fun _ _ _ => mem_univ _) (mem_univ (Sum.inl v))
    have cap' := (degree_le G (edges (univ : Active n m)) v).trans cap
    omega
  | inr e =>
    have h := edge_neighbors G (univ : Active n m) (mem_univ (Sum.inr e))
    have both : (verticesOn (univ : Active n m) (G.first.get e) (G.second.get e)).card ≤ 2 :=
      (card_le_card inter_subset_left).trans card_le_two
    have a := (degree_le G (edges (univ : Active n m)) (G.first.get e)).trans cap
    have b := (degree_le G (edges (univ : Active n m)) (G.second.get e)).trans cap
    omega

theorem exists_tile (G : Multi n m) (S : Active n m) (cap : BKWShannon.maxDegree G ≤ 2) (ne : S.Nonempty)
    (sat : ∀ t ∈ S, 4 ≤ (neighbors G S t).card) : ∃ u e f, occurs G S u e f := by
  have closed {a b : Item n m} (ha : a ∈ S) (rel : conflict G a b) : b ∈ S := by
    have eq := eq_of_subset_of_card_le (filter_subset_filter (conflict G a) (subset_univ S)) ((neighbor_cap G cap a).trans (sat a ha))
    have mem : b ∈ neighbors G univ a := mem_filter.mpr ⟨mem_univ _,rel⟩
    change neighbors G S a = neighbors G univ a at eq
    rw [←eq] at mem
    exact (mem_filter.mp mem).1
  have vertex : ∃ u : Fin n, Sum.inl u ∈ S := by
    obtain ⟨t,ht⟩ := ne
    cases t with
    | inl u => exact ⟨u,ht⟩
    | inr e => exact ⟨_,closed ht (show conflict G (.inr e) (.inl (G.first.get e)) from Or.inl rfl)⟩
  obtain ⟨u,us⟩ := vertex
  let A := star G u
  have sub : neighbors G S (.inl u) ⊆ (A.image (fun e => Sum.inl (opposite G u e))) ∪ A.image Sum.inr := by
    intro t ht
    obtain ⟨_,rel⟩ := mem_filter.mp ht
    cases t with
    | inr e => exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rel⟩,rfl⟩)
    | inl x =>
      apply mem_union_left
      obtain ⟨e,⟨a,b⟩|⟨b,a⟩⟩ := rel
      · subst u; subst x; exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,by simp [opposite]⟩
      · subst u; subst x; exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩,by simp [opposite,G.distinct e]⟩
  let f := fun e => (Sum.inl (opposite G u e) : Item n m)
  have size := (sat _ us).trans ((card_le_card sub).trans (card_union_le ..))
  have small : A.card ≤ 2 := (Finset.le_sup (f := fun x => (star G x).card) (mem_univ u)).trans cap
  have im := card_image_le (s := A) (f := (Sum.inr : Fin m → Item n m))
  have two : 1 < (A.image f).card := by change 4 ≤ (A.image f).card+_ at size; omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  have eu := (mem_filter.mp he).2
  have gu := (mem_filter.mp hg).2
  have diff : opposite G u e ≠ opposite G u g := fun eq => ab (congrArg Sum.inl eq)
  refine ⟨u,e,g,eu,gu,diff,?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  have adj : BKWVertexGraph.linked G u (opposite G u e) := by
    rcases eu with rfl|rfl <;> refine ⟨e,?_⟩ <;> simp [opposite,G.distinct e]
  have xmem := closed us (show conflict G (.inl u) (.inl (opposite G u e)) from adj)
  have emem := closed us (show conflict G (.inl u) (.inr e) from eu)
  have gmem := closed us (show conflict G (.inl u) (.inr g) from gu)
  fin_cases i <;> first | exact xmem | exact emem | exact us | exact gmem

theorem opposite_ne (G : Multi n m) {u e} (inc : incident G u e) : opposite G u e ≠ u := by
  rcases inc with rfl|rfl <;> simp [opposite,G.distinct e,(G.distinct e).symm]

theorem tile_rel (G : Multi n m) (S : Active n m) {u e f} (ok : occurs G S u e f) (i j : Fin 4) :
    conflict G ((tile G u e f).get i) ((tile G u e f).get j) ↔ BKWVertexGraph.linked diamond i j := by
  obtain ⟨a,b,ab,_⟩ := ok
  have ef : e ≠ f := fun eq => ab (eq ▸ rfl)
  have diff := opposite_ne G a
  have opp := (BKWSevenAlternator.reverse_end G a).1
  have adj : BKWVertexGraph.linked G u (opposite G u e) := by
    rcases a with rfl|rfl <;> refine ⟨e,?_⟩ <;> simp [opposite,G.distinct e]
  have touch' : touch G e f := by rcases a with rfl|rfl <;> first | exact Or.inl b | exact Or.inr b
  have missed : ¬ incident G (opposite G u e) f := by
    rcases b with rfl|rfl <;> simp only [opposite,if_pos rfl,if_neg (G.distinct f)] at ab
    · exact fun h => h.elim diff ab
    · exact fun h => h.elim ab diff
  fin_cases i <;> fin_cases j <;> first
    | exact iff_of_false (no_self G _) (by decide)
    | exact iff_of_false missed (by decide)
    | exact iff_of_true a (by decide)
    | exact iff_of_true b (by decide)
    | exact iff_of_true opp (by decide)
    | exact iff_of_true adj (by decide)
    | exact iff_of_true (BKWVertexGraph.swap G adj) (by decide)
    | exact iff_of_true (And.intro ef touch') (by decide)
    | exact iff_of_true (And.intro ef.symm (touch_symm G touch')) (by decide)

theorem tile_injective (G : Multi n m) (S : Active n m) {u e f} (ok : occurs G S u e f) :
    Function.Injective (tile G u e f).get := by
  intro i j eq
  by_contra ne
  by_cases rel : BKWVertexGraph.linked diamond i j
  · have link := (tile_rel G S ok i j).mpr rel
    rw [eq] at link; exact no_self G _ link
  · have pairs : ∀ i j : Fin 4, i≠j → ¬ BKWVertexGraph.linked diamond i j →
        (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) := by decide
    rcases pairs i j ne rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases eq

end MathPapers.Combinatorics.BKWSevenDiamond
