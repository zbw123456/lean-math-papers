import MathPapers.Combinatorics.BKWElevenCubicProfile
import MathPapers.Combinatorics.BKWElevenCubicFinish

/-! Hit counts in the edge-only first stage. Every edge outside the
retained table touches its retained neighbours only at their false endpoint. -/
namespace MathPapers.Combinatorics.BKWElevenCubicCounts
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWCoreSets BKWCoreInduced BKWSevenBatch
open BKWNineRestriction BKWBalancedOrder BKWTwoHighShore BKWShorePrecolor BKWElevenCubicProfile
variable {n m : ℕ}

def spent (G : Multi n m) (S : Nodes n) (x : Fin n) := star G x \ rows G S

def firstStage (G : Multi n m) (S : Nodes n) : Active n m := tags (rows G S)ᶜ

theorem split (G : Multi n m) (S : Nodes n) (x) :
    (spent G S (embed S x)).card + (star (induced G S) x).card = (star G (embed S x)).card := by
  have eq : (star (induced G S) x).map (embed (rows G S)) = star G (embed S x) ∩ rows G S := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mp (mem_filter.mp hi).2⟩,member ..⟩
    · intro he
      obtain ⟨inc,r⟩ := mem_inter.mp he
      exact mem_map.mpr ⟨index _ _ r,mem_filter.mpr ⟨mem_univ _,(incident_equiv ..).mpr
        (by simpa using (mem_filter.mp inc).2)⟩,embed_index ..⟩
  have total := card_sdiff_add_card_inter (star G (embed S x)) (rows G S)
  rwa [←eq,card_map] at total

theorem left_kept (G : Multi n m) (s : Fin n → Bool) {x} (hx : s x=false) : x∈keep G s :=
  mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem right_full (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    {x} (hx : x∈keep G s) (right : s x=true) {e} (inc : incident G x e) : e∈rows G (keep G s) := by
  have diff := bp _ (mem_univ _) _ (mem_univ _) (show linked G (G.first.get e) (G.second.get e) from
    ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases inc with rfl|rfl
  · exact ⟨hx,left_kept G s (Bool.eq_false_iff.mpr (fun h => diff (right.trans h.symm)))⟩
  · exact ⟨left_kept G s (Bool.eq_false_iff.mpr (fun h => diff (h.trans right.symm))),hx⟩

theorem right_zero (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    {x} (hx : x∈keep G s) (right : s x=true) : (spent G (keep G s) x).card=0 := by
  apply card_eq_zero.mpr
  exact sdiff_eq_empty_iff_subset.mpr (fun _ h => right_full G s bp hx right (mem_filter.mp h).2)

theorem v_cost (G : Multi n m) (S : Nodes n) (x) :
    (neighbors G (firstStage G S) (.inl x)).card≤(spent G S x).card := by
  have sub : neighbors G (firstStage G S) (.inl x) ⊆ tags (spent G S x) := by
    rintro i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    exact (mem_tags ..).mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,mem_compl.mp hf⟩)
  exact (card_le_card sub).trans card_image_le

theorem e_cost (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (e : Fin m) (he : e∈rows G (keep G s)) :
    (neighbors G (firstStage G (keep G s)) (.inr e)).card ≤ (spent G (keep G s) (preEnd G s e)).card := by
  obtain ⟨a,b⟩ := (mem_filter.mp he).2
  have diff := bp _ (mem_univ _) _ (mem_univ _) (show linked G (G.first.get e) (G.second.get e) from
    ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  have sub : neighbors G (firstStage G (keep G s)) (.inr e) ⊆ tags (spent G (keep G s) (preEnd G s e)) := by
    intro i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    have out := mem_compl.mp hf
    apply (mem_tags ..).mpr
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,out⟩
    have touch : touch G e f := (mem_filter.mp hi).2.2
    unfold preEnd
    split
    · rename_i h
      exact touch.resolve_left (fun bad => out (right_full G s bp a h bad))
    · rename_i h
      have right : s (G.second.get e)=true := by
        cases q : s (G.second.get e)
        · exact (diff ((Bool.eq_false_iff.mpr h).trans q.symm)).elim
        · rfl
      exact touch.resolve_right (fun bad => out (right_full G s bp b right bad))
  exact (card_le_card sub).trans card_image_le

end MathPapers.Combinatorics.BKWElevenCubicCounts
