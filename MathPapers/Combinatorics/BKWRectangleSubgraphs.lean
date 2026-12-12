import MathPapers.Combinatorics.BKWRectangleRestriction
import Mathlib.Data.Finset.Sort

/-! A local consequence of CGMN Lemma 8 for simple bipartite graph
components whose shores fit a common nonsquare rectangle. Edge rows
may occur in either orientation; no connectedness certificate is needed. -/
namespace MathPapers.Combinatorics.BKWRectangleSubgraphs

open BKWRectangleRestriction BKWCut BKWVertexGraph BKWShannon Finset
variable {n m a t : ℕ} {I : Type*} [DecidableEq I]

def shore (label : Fin n → I) (side : Fin n → Bool) (c : I) (b : Bool) :=
  univ.filter (fun x => label x = c ∧ side x = b)

def index (S : Finset (Fin n)) (x : Fin n) := (S.sort (· ≤ ·)).idxOf x

theorem index_lt (S : Finset (Fin n)) {x : Fin n} (h : x ∈ S) : index S x < S.card := by
  simpa only [index,length_sort] using List.idxOf_lt_length ((mem_sort (· ≤ ·)).2 h)

theorem index_inj (S : Finset (Fin n)) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (eq : index S x = index S y) : x = y :=
  (List.idxOf_inj ((mem_sort (· ≤ ·)).2 hx) ((mem_sort (· ≤ ·)).2 hy)).1 eq

variable (label : Fin n → I) (side : Fin n → Bool)

theorem member (x : Fin n) (b : Bool) (hb : side x = b) : x ∈ shore label side (label x) b := by
  simp [shore,hb]

def slot (hl : ∀ c, (shore label side c false).card ≤ a) (hr : ∀ c, (shore label side c true).card ≤ t)
    (x : Fin n) : Position I a t :=
  (label x, if h : side x = true then .inr ⟨index (shore label side (label x) true) x,
      (index_lt _ (member label side x true h)).trans_le (hr _)⟩
    else .inl ⟨index (shore label side (label x) false) x,
      (index_lt _ (member label side x false (Bool.eq_false_iff.mpr h))).trans_le (hl _)⟩)

theorem slot_injective (hl : ∀ c, (shore label side c false).card ≤ a)
    (hr : ∀ c, (shore label side c true).card ≤ t) : Function.Injective (slot label side hl hr) := by
  intro x y he
  have lab : label x = label y := congrArg Prod.fst he
  have sub := congrArg Prod.snd he
  cases hx : side x <;> cases hy : side y <;> simp only [slot,hx,hy,dif_neg (by decide : false ≠ true),dif_pos rfl] at sub
  · have eq := congrArg (fun z : Fin a => z.val) (Sum.inl.inj sub)
    apply index_inj _ (member label side x false hx)
    · rw [lab]; exact member label side y false hy
    · simpa only [← lab] using eq
  · exact Sum.noConfusion sub
  · exact Sum.noConfusion sub
  · have eq := congrArg (fun z : Fin t => z.val) (Sum.inr.inj sub)
    apply index_inj _ (member label side x true hx)
    · rw [lab]; exact member label side y true hy
    · simpa only [← lab] using eq

def arranged (G : Multi n m) (v : Fin n ↪ Position I a t) (e : Fin m) (p : Cell I a t) :=
  (v (G.first.get e) = leftPos p ∧ v (G.second.get e) = rightPos p) ∨
  (v (G.first.get e) = rightPos p ∧ v (G.second.get e) = leftPos p)

omit [DecidableEq I] in
theorem same_cell (G : Multi n m) (v : Fin n ↪ Position I a t) (e f : Fin m) (p : Cell I a t)
    (x : arranged G v e p) (y : arranged G v f p) :
    s(G.first.get e,G.second.get e) = s(G.first.get f,G.second.get f) := by
  apply Sym2.eq_iff.mpr
  rcases x with ⟨el,er⟩ | ⟨er,el⟩ <;> rcases y with ⟨fl,fr⟩ | ⟨fr,fl⟩
  · exact Or.inl ⟨v.injective (el.trans fl.symm),v.injective (er.trans fr.symm)⟩
  · exact Or.inr ⟨v.injective (el.trans fl.symm),v.injective (er.trans fr.symm)⟩
  · exact Or.inr ⟨v.injective (er.trans fr.symm),v.injective (el.trans fl.symm)⟩
  · exact Or.inl ⟨v.injective (er.trans fr.symm),v.injective (el.trans fl.symm)⟩

def simple (G : Multi n m) := Function.Injective (fun e => s(G.first.get e,G.second.get e))

noncomputable def layoutOf (G : Multi n m) (hs : simple G) (v : Fin n ↪ Position I a t)
    (cross : ∀ e, ∃ p, arranged G v e p) : Layout G I a t where
  vertex := v
  edge := ⟨fun e => (cross e).choose,fun {e f} eq => hs (same_cell G v e f _
    ((cross e).choose_spec) (by change (cross e).choose = (cross f).choose at eq; rw [eq]; exact (cross f).choose_spec))⟩
  ends e := (cross e).choose_spec

noncomputable def shoreLayout (G : Multi n m) (hs : simple G) (bp : twoColor G univ side)
    (same : ∀ e, label (G.first.get e) = label (G.second.get e))
    (hl : ∀ c, (shore label side c false).card ≤ a) (hr : ∀ c, (shore label side c true).card ≤ t) : Layout G I a t := by
  let v : Fin n ↪ Position I a t := ⟨slot label side hl hr,slot_injective label side hl hr⟩
  apply layoutOf G hs v
  intro e
  have ne := bp _ (mem_univ _) _ (mem_univ _) (show linked G (G.first.get e) (G.second.get e) from
    ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  have orient (x y : Fin n) (hx : side x = false) (hy : side y = true) (lab : label x = label y) :
      ∃ p : Cell I a t, v x = leftPos p ∧ v y = rightPos p := by
    refine ⟨(label x,⟨index (shore label side (label x) false) x,(index_lt _ (member label side x _ hx)).trans_le (hl _)⟩,
      ⟨index (shore label side (label y) true) y,(index_lt _ (member label side y _ hy)).trans_le (hr _)⟩),?_,?_⟩
    · simp [v,slot,leftPos,hx]
    · simp [v,slot,rightPos,hy,lab]
  cases hx : side (G.first.get e) <;> cases hy : side (G.second.get e) <;> simp_all only [ne_eq,
    not_true_eq_false,not_false_eq_true]
  · obtain ⟨p,h⟩ := orient _ _ hx hy (same e)
    exact ⟨p,Or.inl h⟩
  · obtain ⟨p,hy',hx'⟩ := orient _ _ hy hx (same e).symm
    exact ⟨p,Or.inr ⟨hx',hy'⟩⟩

theorem rectangles (G : Multi n m) (hs : simple G) (bp : twoColor G univ side)
    (same : ∀ e, label (G.first.get e) = label (G.second.get e))
    (hl : ∀ c, (shore label side c false).card ≤ a) (hr : ∀ c, (shore label side c true).card ≤ t)
    (ha : 1 ≤ a) (hat : a < t) : BKWSectionSevenQuestions.mixedChoosable G (t+2) (t+1) := by
  exact pullback G (shoreLayout label side G hs bp same hl hr) ha hat

end MathPapers.Combinatorics.BKWRectangleSubgraphs
