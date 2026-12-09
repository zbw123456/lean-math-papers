import MathPapers.Combinatorics.BKWRegularize

/-! BKW Theorem 6, pp. 191–192: the final call to Theorem 4 on the
actual complementary edge rows, with all endpoint colours accounted for. -/
namespace MathPapers.Combinatorics.BKWSixRemainder
open BKWCut BKWShannon BKWVariableLists BKWTotalColoring BKWRegularize
variable {n m : ℕ}

def budget (D : ℕ) := 3*D/2+1

def ids (F : Vector Bool m) := (List.finRange m).filter fun e => ! F.get e

theorem mem_ids (F : Vector Bool m) (e) : e ∈ ids F ↔ F.get e = false := by simp [ids]

def row (F : Vector Bool m) (i : Fin (ids F).length) := (ids F).get i

theorem is_remaining (F : Vector Bool m) (i) : F.get (row F i) = false :=
  (mem_ids ..).mp (List.get_mem ..)

theorem row_inj (F : Vector Bool m) : Function.Injective (row F) :=
  fun _ _ h => ((List.nodup_finRange m).filter _).get_inj_iff.mp h

def index (F : Vector Bool m) (e) (h : F.get e = false) : Fin (ids F).length :=
  ⟨(ids F).idxOf e,List.idxOf_lt_length ((mem_ids ..).mpr h)⟩

theorem row_index (F : Vector Bool m) (e) (h : F.get e = false) : row F (index F e h) = e := List.idxOf_get _

def remaining (G : Multi n m) (F : Vector Bool m) : Multi n (ids F).length :=
  ⟨Vector.ofFn (G.first.get ∘ row F),Vector.ofFn (G.second.get ∘ row F),by
    intro i; simpa only [row_get,Function.comp_apply] using G.distinct (row F i)⟩

theorem remainder_degree (G : Multi n m) (F : Vector Bool m) (v) :
    (star (remaining G F) v).card = (part G F false v).card := by
  apply Finset.card_bij (fun i _ => row F i)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨?_,is_remaining F i⟩
    simpa only [star,Finset.mem_filter,Finset.mem_univ,true_and,incident,remaining,row_get,Function.comp_apply] using hi
  · intro a _ b _ eq; exact row_inj F eq
  · intro e he
    obtain ⟨inc,off⟩ := Finset.mem_filter.mp he
    refine ⟨index F e off,?_,row_index ..⟩
    simpa only [star,Finset.mem_filter,Finset.mem_univ,true_and,incident,remaining,row_get,Function.comp_apply,row_index] using inc

def lists {k} (G : Multi n m) (F : Vector Bool m) (v : Vector (Fin k) n) : Input (ids F).length (Fin k) :=
  Vector.ofFn fun i => (List.finRange k).filter fun c =>
    decide (2 ≤ c.val ∧ c ≠ v.get (G.first.get (row F i)) ∧ c ≠ v.get (G.second.get (row F i)))

theorem lists_mem {k} (G : Multi n m) (F : Vector Bool m) (v : Vector (Fin k) n) (i c) :
    c ∈ (lists G F v).get i ↔ 2 ≤ c.val ∧ c ≠ v.get (G.first.get (row F i)) ∧ c ≠ v.get (G.second.get (row F i)) := by
  simp [lists,row_get]

def extra {k} (c : Fin k) : Finset (Fin k) := if c.val < 2 then ∅ else {c}

theorem list_loss {k} (G : Multi n m) (F : Vector Bool m) (v : Vector (Fin k) n) (i) :
    let a := v.get (G.first.get (row F i))
    let b := v.get (G.second.get (row F i))
    k ≤ ((lists G F v).get i).toFinset.card + 2 + (if a.val < 2 then 0 else 1) + (if b.val < 2 then 0 else 1) := by
  intro a b
  let low : Finset (Fin k) := Finset.univ.filter fun c => c.val < 2
  have two : low.card ≤ 2 := by
    have sub : low.image Fin.val ⊆ Finset.range 2 := fun _ h => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    simpa [Finset.card_image_of_injective _ Fin.val_injective] using Finset.card_le_card sub
  have ec (c : Fin k) : (extra c).card = if c.val < 2 then 0 else 1 := by by_cases h : c.val < 2 <;> simp [extra,h]
  let bad := low ∪ extra a ∪ extra b
  have size := (Finset.card_union_le (low ∪ extra a) (extra b)).trans
    (Nat.add_le_add_right (Finset.card_union_le low (extra a)) _)
  rw [ec,ec] at size
  have eq : Finset.univ \ bad = ((lists G F v).get i).toFinset := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,List.mem_toFinset,lists_mem]
    change x ∉ low ∪ extra a ∪ extra b ↔ 2 ≤ x.val ∧ x ≠ a ∧ x ≠ b
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2 <;> simp [low,extra,ha,hb] <;> omega
  have all := Finset.card_le_card_sdiff_add_card (s := Finset.univ) (t := bad)
  rw [eq,Finset.card_univ,Fintype.card_fin] at all
  dsimp [bad] at all
  omega

theorem local_demand (D a b l r u v : ℕ) (la : 1 ≤ l) (rb : 1 ≤ r)
    (dl : a+l ≤ D) (dr : b+r ≤ D) (hu : 2 ≤ u → 2 ≤ l) (hv : 2 ≤ v → 2 ≤ r) :
    max a b + min a b / 2 + 2 + (if u < 2 then 0 else 1) + (if v < 2 then 0 else 1) ≤ budget D := by
  unfold budget
  split_ifs <;> omega

theorem lists_suffice (G : Multi n m) (D : ℕ) (bound : ∀ x, (star G x).card ≤ D)
    (F : Vector Bool m) (v : Vector (Fin (budget D)) n)
    (cover : ∀ x, 1 ≤ (part G F true x).card) (high : ∀ x, 2 ≤ (v.get x).val → 2 ≤ (part G F true x).card) :
    ∀ i, edgeBound (remaining G F) i ≤ ((lists G F v).get i).toFinset.card := by
  intro i
  let x := G.first.get (row F i)
  let y := G.second.get (row F i)
  have degree (z) : (part G F false z).card + (part G F true z).card ≤ D := by
    rw [Nat.add_comm,degree_split]; exact bound z
  have need := local_demand D _ _ _ _ _ _ (cover x) (cover y) (degree x) (degree y) (high x) (high y)
  have loss := list_loss G F v i
  change budget D ≤ _ + 2 + (if (v.get x).val < 2 then 0 else 1) + (if (v.get y).val < 2 then 0 else 1) at loss
  unfold edgeBound
  rw [remainder_degree,remainder_degree]
  simp only [remaining,row_get,Function.comp_apply]
  change max (part G F false x).card (part G F false y).card + min (part G F false x).card (part G F false y).card / 2 ≤ _
  omega

def stitch {C : Type} (F : Vector Bool m) (p : Vector C m) (q : Vector C (ids F).length) :=
  Vector.ofFn fun e => if h : F.get e = false then q.get (index F e h) else p.get e

def finish (G : Multi n m) (D : ℕ) (F : Vector Bool m) (v : Vector (Fin (budget D)) n) (p : Vector (Fin (budget D)) m) :=
  (BKWShannon.solve (remaining G F) (lists G F v)).map (fun q => (v,stitch F p q))

def ordinary {k} (G : Multi n m) (w : Vector (Fin k) n × Vector (Fin k) m) :=
  (∀ e, w.1.get (G.first.get e) ≠ w.1.get (G.second.get e)) ∧
  (∀ e f, touch G e f → w.2.get e = w.2.get f → e = f) ∧
  (∀ e, w.2.get e ≠ w.1.get (G.first.get e) ∧ w.2.get e ≠ w.1.get (G.second.get e))

theorem finish_correct (G : Multi n m) (D : ℕ) (bound : ∀ x, (star G x).card ≤ D)
    (F : Vector Bool m) (v : Vector (Fin (budget D)) n) (p : Vector (Fin (budget D)) m)
    (cover : ∀ x, 1 ≤ (part G F true x).card) (high : ∀ x, 2 ≤ (v.get x).val → 2 ≤ (part G F true x).card)
    (vp : ∀ e, v.get (G.first.get e) ≠ v.get (G.second.get e))
    (small : ∀ e, F.get e = true → (p.get e).val < 2)
    (ep : ∀ e f, F.get e = true → F.get f = true → touch G e f → p.get e = p.get f → e = f)
    (ends : ∀ e, F.get e = true → p.get e ≠ v.get (G.first.get e) ∧ p.get e ≠ v.get (G.second.get e)) :
    ∃ w, finish G D F v p = some w ∧ ordinary G w := by
  obtain ⟨q,hq,mem,pr⟩ := BKWShannon.theorem_4 (remaining G F) (lists G F v) (lists_suffice G D bound F v cover high)
  let w := stitch F p q
  have kept (e) (he : F.get e = true) : w.get e = p.get e := by simp [w,stitch,row_get,he]
  have rest (e) (he : F.get e = false) : w.get e = q.get (index F e he) := by simp [w,stitch,row_get,he]
  have ok (e) (he : F.get e = false) : 2 ≤ (w.get e).val ∧ w.get e ≠ v.get (G.first.get e) ∧ w.get e ≠ v.get (G.second.get e) := by
    simpa only [rest e he,row_index] using (lists_mem ..).mp (mem (index F e he))
  refine ⟨(v,w),by simp [finish,hq,w],vp,?_,?_⟩
  · intro e f adj eq
    cases he : F.get e <;> cases hf : F.get f
    · have ad : touch (remaining G F) (index F e he) (index F f hf) := by
        simpa only [touch,incident,remaining,row_get,Function.comp_apply,row_index] using adj
      rw [rest e he,rest f hf] at eq
      simpa only [row_index] using congrArg (row F) (pr _ _ ad eq)
    · have := (ok e he).1
      rw [eq,kept f hf] at this
      have := small f hf
      omega
    · have := (ok f hf).1
      rw [← eq,kept e he] at this
      have := small e he
      omega
    · exact ep _ _ he hf adj ((kept e he).symm.trans (eq.trans (kept f hf)))
  · intro e
    cases he : F.get e
    · exact (ok e he).2
    · simpa only [kept e he] using ends e he

end MathPapers.Combinatorics.BKWSixRemainder
