import MathPapers.Combinatorics.BKWRegularLists
import MathPapers.Combinatorics.BKWRectangleComponents

/-! Explicit mixed-list obstructions for every sufficiently large square of
a fixed vertex surplus. The two-colour surplus boundary is exact. -/
namespace MathPapers.Combinatorics.BKWSquareBadLists

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice
open BKWCompleteBipartite BKWCounterPalettes BKWRegularLists BKWSectionSevenQuestions
variable {a t c : ℕ}

def joinRows (L : Fin a → List ℕ) (R : Fin t → List ℕ) : Input (a+t) ℕ :=
  Vector.ofFn (Fin.addCases (motive := fun _ => List ℕ) L R)

theorem left_row (L : Fin a → List ℕ) (R : Fin t → List ℕ) (i) :
    (joinRows L R).get (left t i) = L i := by simp [joinRows,BKWRegularize.row_get,left,Fin.addCases_left]

theorem right_row (L : Fin a → List ℕ) (R : Fin t → List ℕ) (j) :
    (joinRows L R).get (right a j) = R j := by simp [joinRows,BKWRegularize.row_get,right,Fin.addCases_right]

theorem split_iff (L : Fin a → List ℕ) (R : Fin t → List ℕ) :
    (∃ v, vertexLegal (graph a t) (joinRows L R) v) ↔
      ∃ A : Finset ℕ, (∀ i, ∃ z ∈ L i, z ∈ A) ∧ ∀ j, ∃ z ∈ R j, z ∉ A := by
  constructor
  · rintro ⟨v,hv⟩
    let A := univ.image (fun i => v.get (left t i))
    refine ⟨A,fun i => ⟨_,(left_row L R i) ▸ hv.1 _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,fun j => ?_⟩
    refine ⟨v.get (right a j),(right_row L R j) ▸ hv.1 _,?_⟩
    intro mem
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    exact hv.2 _ _ (cross_linked i j) eq
  · rintro ⟨A,hL,hR⟩
    choose l ml inL using hL
    choose r mr outR using hR
    let v := Vector.ofFn (Fin.addCases (motive := fun _ => ℕ) l r)
    have vl (i) : v.get (left t i) = l i := by simp [v,left,BKWRegularize.row_get,Fin.addCases_left]
    have vr (j) : v.get (right a j) = r j := by simp [v,right,BKWRegularize.row_get,Fin.addCases_right]
    refine ⟨v,?_,?_⟩
    · intro x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · change v.get (left t i) ∈ (joinRows L R).get (left t i)
        rw [vl,left_row]; exact ml i
      · change v.get (right a j) ∈ (joinRows L R).get (right a j)
        rw [vr,right_row]; exact mr j
    · rintro x y ⟨e,he⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
      change ((graph a t).first.get (edge i j) = x ∧ (graph a t).second.get (edge i j) = y) ∨
        ((graph a t).first.get (edge i j) = y ∧ (graph a t).second.get (edge i j) = x) at he
      simp only [first_edge,second_edge] at he
      have ne : l i ≠ r j := fun eq => outR j (eq ▸ inL i)
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa only [vl,vr] using ne
      · simpa only [vl,vr] using ne.symm

def spread (c : ℕ) (i : Fin t) : List ℕ :=
  if h : i.val < side c then extra c ⟨i.val,h⟩ else List.range c

theorem spread_size (i : Fin t) : (spread c i).toFinset.card = c := by
  unfold spread
  split
  · rename_i h
    obtain ⟨nd,len⟩ := extra_spec c ⟨i.val,h⟩
    rw [List.toFinset_card_of_nodup nd,len]
  · rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range]

theorem spread_at (size : side c ≤ t) (i : Fin (side c)) :
    spread c (Fin.castLE size i) = extra c i := by simp [spread,i.isLt]

def residualRows (c t : ℕ) : Input (t+t) ℕ := joinRows (spread c) (spread c)

theorem residual_size (x : Fin (t+t)) : ((residualRows c t).get x).toFinset.card = c := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · change ((joinRows _ _).get (left t i)).toFinset.card = _
    rw [left_row,spread_size]
  · change ((joinRows _ _).get (right t j)).toFinset.card = _
    rw [right_row,spread_size]

theorem cannot_split (size : side c ≤ t) : ¬∃ v, vertexLegal (graph t t) (residualRows c t) v := by
  intro valid
  obtain ⟨A,lo,hi⟩ := (split_iff (spread c) (spread c)).1 valid
  obtain ⟨i,hit|miss⟩ := monochromatic_row c A
  · obtain ⟨z,h,hz⟩ := hi (Fin.castLE size i)
    rw [spread_at size i] at h
    exact hz (hit (List.mem_toFinset.mpr h))
  · obtain ⟨z,h,hz⟩ := lo (Fin.castLE size i)
    rw [spread_at size i] at h
    exact disjoint_left.mp miss (List.mem_toFinset.mpr h) hz

theorem explicit_bad (size : side c ≤ t) :
    let V := addBase t (residualRows c t)
    let E := palette (t*t) t
    (∀ x, (V.get x).toFinset.card = t+c) ∧ (∀ e, (E.get e).toFinset.card = t) ∧
      ¬∃ z, totalLegal (graph t t) V E z := by
  refine ⟨fun x => by rw [base_card,residual_size],fun e => by rw [palette_get,card_range],?_⟩
  intro ok
  obtain ⟨v,legal⟩ := (fixed_iff (graph t t) degree (bipartite ..) _ _ (range t)
    (card_range t) (fun e => palette_get e t)).1 ok
  exact cannot_split size (recover_vertex _ _ _ legal)

theorem padded_failure (size : side c ≤ t) : ¬mixedChoosable (graph t t) (t+c) t := by
  intro all
  obtain ⟨hv,he,bad⟩ := explicit_bad size
  exact bad (all _ _ (fun x => (hv x).ge) (fun e => (he e).ge))

theorem surplus_two_iff (t : ℕ) : mixedChoosable (graph t t) (t+2) t ↔ t ≤ 2 := by
  constructor
  · intro h
    by_contra! hgt
    exact padded_failure (c := 2) (by change 3 ≤ t; omega) h
  · intro h
    have result := BKWRectangleComponents.small_degree (graph t t) (bipartite ..) (by rw [maximum]; exact h)
    simpa [maximum] using result

theorem vertex_two_iff (t : ℕ) : vertexChoosable (graph t t) 2 ↔ t ≤ 2 :=
  (regular_iff _ degree (bipartite ..)).symm.trans (surplus_two_iff t)

end MathPapers.Combinatorics.BKWSquareBadLists
