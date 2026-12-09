import MathPapers.Combinatorics.BKWSevenBalance

/-! Restore an alternating subgraph after the recursive colouring. Only rows
at its high endpoint and the colour of that endpoint can block the new edge. -/
namespace MathPapers.Combinatorics.BKWSevenBlock
open Finset BKWCut BKWSevenState BKWSevenPaint BKWSevenPeel BKWSevenAlternator BKWSevenBatch BKWBipartitePart
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def sideOf (U : Finset (Fin n)) := Vector.ofFn fun x => decide (x ∈ U)

theorem side_get (U : Finset (Fin n)) (x) : (sideOf U).get x=decide (x ∈ U) := by simp [sideOf,Vector.get]

theorem low_gone {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps N d}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → N-1+eps ≤ (L t).toFinset.card)
    (none : first G L S = Option.none) (half : 2*d+eps ≤ N) {x} (sm : degree G (edges S) x ≤ d) :
    Sum.inl x ∉ S := by
  intro hx
  have one := md x hx
  have b := budget (.inl x) one
  have count := vertex_neighbors G S pres hx
  exact absent none _ ⟨hx,by omega,held_vertex G S pres x⟩

theorem residual_count (G : Multi n m) (S : Active n m) (B : Finset (Fin m)) {eps : ℕ} (md : mode S eps)
    {e x w} (ew : (x=G.first.get e ∧ w=G.second.get e) ∨ (x=G.second.get e ∧ w=G.first.get e))
    (miss : Sum.inl x ∉ S) (all : incidentRows G (edges S) x ⊆ B)
    (sub : B ⊆ edges S) :
    (neighbors G (S \ tags B) (.inr e)).card + degree G B w ≤ degree G (edges S) w + eps := by
  let A := incidentRows G (edges S) w
  let T := incidentRows G B w
  let V := ({Sum.inl w} : Active n m) ∩ S
  have vt : V.card ≤ eps := by
    by_cases hw : Sum.inl w ∈ S
    · have h := md w hw
      exact (card_le_card (inter_subset_left (s₂ := S))).trans (by simp [h])
    · have em : V = ∅ := by ext t; simp [V]; aesop
      simp [em]
  have subT : T ⊆ A := filter_subset_filter _ sub
  have sum := card_sdiff_add_card_eq_card subT
  have contain : neighbors G (S \ tags B) (.inr e) ⊆ ((A \ T).image Sum.inr) ∪ V := by
    intro t ht
    obtain ⟨ts,rel⟩ := mem_filter.mp ht
    obtain ⟨sp,notB⟩ := mem_sdiff.mp ts
    cases t with
    | inl v =>
      apply mem_union_right; apply mem_inter.mpr
      refine ⟨mem_singleton.mpr ?_,sp⟩
      rcases ew with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases rel with rfl|rfl <;> first | rfl | contradiction
    | inr f =>
      have nf := mt (mem_tags B f).mpr notB
      have xa : ¬ incident G x f := fun inc => nf (all ((mem_rows ..).mpr ⟨sp,inc⟩))
      have atw : incident G w f := by
        rcases ew with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases rel.2 with l|r <;> first | assumption | contradiction
      exact mem_union_left _ (mem_image.mpr ⟨f,mem_sdiff.mpr ⟨(mem_rows ..).mpr ⟨sp,atw⟩,fun ht => nf (mem_filter.mp ht).1⟩,rfl⟩)
  have lim := (card_le_card contain).trans (card_union_le ..)
  have im := card_image_le (s := A \ T) (f := (Sum.inr : Fin m → Item n m))
  change _ + T.card ≤ A.card + eps
  omega

theorem certificate {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D k d : ℕ}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    (none : first G L S = Option.none) (half : 2*d+eps ≤ D+k) (positive : 0<k)
    (maxD : BKWShannon.maxDegree G ≤ D) {W : Finset (Fin n)}
    (shore : W ⊆ high G (edges S) (D+k) d) (ne : W.Nonempty)
    (good : ∀ w ∈ W, excess G (edges S) (D+k) d w < degree G (rows G (edges S) (inside G (edges S) d W)) w) :
    let U := inside G (edges S) d W
    let B := rows G (edges S) U
    B.Nonempty ∧ tags B ⊆ S ∧ held G (S \ tags B) ∧ separated G (mark B) (sideOf U) ∧ enough G L S B := by
  let A := edges S
  let U := inside G A d W
  let B := rows G A U
  have sub : B ⊆ A := filter_subset ..
  have lo {x} (hx : x ∈ U) : degree G A x ≤ d := (mem_filter.mp (mem_filter.mp hx).1).2
  have gone {x} (hx : x ∈ U) := low_gone pres md budget none half (lo hx)
  have dis {x} (hx : x ∈ U) := separation G A (show 2*d ≤ D+k by omega) shore hx
  obtain ⟨w,hw⟩ := ne
  have gw := good w hw
  change _ < (incidentRows G B w).card at gw
  obtain ⟨f,hf⟩ := card_pos.mp (Nat.zero_lt_of_lt gw)
  refine ⟨⟨f,(mem_filter.mp hf).1⟩,?_,?_,?_,?_⟩
  · intro t ht; obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (sub he)).2
  · intro e a b
    refine mem_sdiff.mpr ⟨pres e (mem_sdiff.mp a).1 (mem_sdiff.mp b).1,?_⟩
    intro et
    rcases (mem_filter.mp ((mem_tags B e).mp et)).2 with h|h
    · exact gone h (mem_sdiff.mp a).1
    · exact gone h (mem_sdiff.mp b).1
  · intro e h
    rcases shores G A d W ((marked B e).mp h) with left|right
    · have no : G.second.get e ∉ U := fun hit => dis hit left.2
      intro eq
      exact no (of_decide_eq_true (show decide (G.second.get e ∈ U)=true by
        simpa only [BKWSevenBlock.side_get] using eq.symm.trans ((BKWSevenBlock.side_get U _).trans (decide_eq_true left.1))))
    · have no : G.first.get e ∉ U := fun hit => dis hit right.2
      intro eq
      exact no (of_decide_eq_true (show decide (G.first.get e ∈ U)=true by
        simpa only [BKWSevenBlock.side_get] using eq.trans ((BKWSevenBlock.side_get U _).trans (decide_eq_true right.1))))
  · intro e eb
    have localCap (x w) (xu : x ∈ U) (ww : w ∈ W)
        (ends' : (x=G.first.get e ∧ w=G.second.get e) ∨ (x=G.second.get e ∧ w=G.first.get e)) :
        max (degree G B x) (degree G B w) + (neighbors G (S \ tags B) (.inr e)).card ≤ (L (.inr e)).toFinset.card := by
      have inc := full_rows G A xu
      have all : incidentRows G A x ⊆ B := by rw [←inc]; exact filter_subset ..
      have bound := residual_count G S B md ends' (gone xu) all sub
      have same : degree G B x=degree G A x := congrArg Finset.card inc
      have small := lo xu
      have need := good w ww
      change degree G A w+d-(D+k) < degree G B w at need
      have cap := (degree_le G A w).trans maxD
      have b := budget (.inr e) trivial
      change _ + degree G B w ≤ degree G A w+eps at bound
      omega
    rcases shores G A d W eb with pair|pair
    · exact localCap _ _ pair.1 pair.2 (Or.inl ⟨rfl,rfl⟩)
    · rw [max_comm]; exact localCap _ _ pair.1 pair.2 (Or.inr ⟨rfl,rfl⟩)

end MathPapers.Combinatorics.BKWSevenBlock
