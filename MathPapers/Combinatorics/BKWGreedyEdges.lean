import MathPapers.Combinatorics.BKWCut
import MathPapers.Combinatorics.BKWVariableLists

/-! Colouring the complement of the bipartite part in BKW Lemma 4.1.
Parallel rows are separate edges even if their endpoint order is reversed. -/
namespace MathPapers.Combinatorics.BKWGreedyEdges

open BKWCut BKWMachine BKWVariableLists
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def localBound (G : Multi n m) (F : Vector Bool m) (e : Fin m) :=
  max ((star G (G.first.get e)).card + (part G F false (G.second.get e)).card)
      ((part G F false (G.first.get e)).card + (star G (G.second.get e)).card)

theorem bound_split (G : Multi n m) (F : Vector Bool m) (e) :
    localBound G F e = (part G F false (G.first.get e)).card + (part G F false (G.second.get e)).card +
      max (part G F true (G.first.get e)).card (part G F true (G.second.get e)).card := by
  have := degree_split G F (G.first.get e)
  have := degree_split G F (G.second.get e)
  unfold localBound
  omega

def neighbors (G : Multi n m) (F : Vector Bool m) (e : Fin m) :=
  (part G F false (G.first.get e) ∪ part G F false (G.second.get e)).erase e

theorem mem_neighbors (G : Multi n m) (F : Vector Bool m) (e f) :
    f ∈ neighbors G F e ↔ f ≠ e ∧ F.get f = false ∧ touch G e f := by
  simp [neighbors,part,star,touch]
  tauto

def blocked (G : Multi n m) (F : Vector Bool m) (v : Vector (Option C) m) (e) :=
  (neighbors G F e).biUnion fun f => (v.get f).toFinset

theorem blocked_le (G : Multi n m) (F : Vector Bool m) (v : Vector (Option C) m) (e) :
    (blocked G F v e).card ≤ (neighbors G F e).card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _f ∈ neighbors G F e, 1 := Finset.sum_le_sum fun f _ => by cases v.get f <;> simp
    _ = _ := by simp

theorem neighbors_lt (G : Multi n m) (F : Vector Bool m) (e) (h : F.get e = false) :
    (neighbors G F e).card < localBound G F e := by
  have mem : e ∈ part G F false (G.first.get e) ∪ part G F false (G.second.get e) := by
    simp [part,star,incident,h]
  have lt := Finset.card_erase_lt_of_mem mem
  have le := Finset.card_union_le (part G F false (G.first.get e)) (part G F false (G.second.get e))
  unfold neighbors
  rw [bound_split]
  omega

def raw (L : Input m C) (e : Fin m) : Rows C (entryCount L) := ⟨L.get e,row_le L e⟩

def freeRows (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e) :=
  seq (pay (m+3) (indices m)) fun ids =>
  select (raw L e) fun c =>
    seq (anyRow ids (fun f => pay 16 (decide
      (f ≠ e ∧ F.get f = false ∧ touch G e f ∧ v.get f = some c)))) fun used => pay 2 (!used)

theorem free_mem (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e c) :
    c ∈ (freeRows G F L v e).value.items ↔ c ∈ L.get e ∧ c ∉ blocked G F v e := by
  simp [freeRows,select,seq,anyRow,indices,pay,raw,blocked,mem_neighbors,Option.mem_def]

theorem free_card (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e) :
    (L.get e).toFinset.card ≤ (freeRows G F L v e).value.items.toFinset.card + (blocked G F v e).card := by
  have eq : (freeRows G F L v e).value.items.toFinset = (L.get e).toFinset \ blocked G F v e := by
    ext; simp [free_mem]
  rw [eq]
  exact Finset.card_le_card_sdiff_add_card

theorem has_free (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e)
    (he : F.get e = false) (hl : localBound G F e ≤ (L.get e).toFinset.card) :
    ∃ c ∈ (freeRows G F L v e).value.items, (freeRows G F L v e).value.items.head? = some c := by
  have b := blocked_le G F v e
  have f := free_card G F L v e
  have s := neighbors_lt G F e he
  cases h : (freeRows G F L v e).value.items with
  | nil => simp [h] at f; omega
  | cons c cs => exact ⟨c,List.mem_cons_self,rfl⟩

def stepCap (m l : ℕ) := 100*(m+1)*(l+1)

def step (G : Multi n m) (F : Vector Bool m) (L : Input m C) (e : Fin m) (v : Vector (Option C) m) :
    Work (stepCap m (entryCount L)) (Vector (Option C) m) :=
  if F.get e then widen (pay 2 v) (by unfold stepCap; ring_nf; omega)
  else
    seq (freeRows G F L v e) (fun xs => tabulate m fun f =>
      pay 5 (if f = e then xs.items.head? else v.get f))
    |> fun w => widen w (by unfold stepCap scanBound; ring_nf; omega)

def legal (G : Multi n m) (L : Input m C) (v : Vector (Option C) m) : Prop :=
  (∀ e c, v.get e = some c → c ∈ L.get e) ∧
  ∀ e f c, touch G e f → v.get e = some c → v.get f = some c → e = f

def ready (G : Multi n m) (F : Vector Bool m) (L : Input m C) (xs : List (Fin m)) (v : Vector (Option C) m) :=
  legal G L v ∧ (∀ e, F.get e = true → v.get e = none) ∧
    ∀ e ∈ xs, F.get e = false → ∃ c, v.get e = some c

theorem step_correct (G : Multi n m) (F : Vector Bool m) (L : Input m C) (e) (v : Vector (Option C) m)
    (hl : localBound G F e ≤ (L.get e).toFinset.card) (xs) (h : ready G F L xs v) :
    ready G F L (e :: xs) (step G F L e v).value := by
  cases he : F.get e with
  | true =>
    have eq : (step G F L e v).value = v := by simp [step,he,widen,pay]
    rw [eq]
    refine ⟨h.1,h.2.1,?_⟩
    intro f hf bad
    exact h.2.2 f ((List.mem_cons.mp hf).resolve_left (fun eq => by simp [eq,he] at bad)) bad
  | false =>
    obtain ⟨c,mem,head⟩ := has_free G F L v e he hl
    obtain ⟨allowed,unused⟩ := (free_mem ..).mp mem
    let w := (step G F L e v).value
    have get (f) : w.get f = if f = e then some c else v.get f := by
      simp only [w,step,he,Bool.false_eq_true,if_false,seq,widen,tabulate,pay,head]
      simp [Vector.get]
    have fresh (f) (ne : f ≠ e) (adj : touch G e f) : v.get f ≠ some c := by
      intro eq
      cases hf : F.get f with
      | true => rw [h.2.1 f hf] at eq; contradiction
      | false =>
        exact unused (Finset.mem_biUnion.mpr ⟨f,(mem_neighbors ..).2 ⟨ne,hf,adj⟩,by simp [eq]⟩)
    change ready G F L (e :: xs) w
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro f d hd
      rw [get] at hd
      split at hd
      · subst f; cases hd; exact allowed
      · exact h.1.1 _ _ hd
    · intro a b d adj ha hb
      rw [get] at ha hb
      by_cases ae : a = e <;> by_cases be : b = e
      · exact ae.trans be.symm
      · subst a; simp [be] at ha hb; subst d
        exact False.elim (fresh b be adj hb)
      · subst b; simp [ae] at ha hb; subst d
        exact False.elim (fresh a ae (touch_symm G adj) ha)
      · exact h.1.2 a b d adj (by simpa [ae] using ha) (by simpa [be] using hb)
    · intro f hf
      have ne : f ≠ e := fun eq => by simp [eq,he] at hf
      simpa [get,ne] using h.2.1 f hf
    · intro f hf bad
      by_cases eq : f = e
      · exact ⟨c,by simp [get,eq]⟩
      · obtain ⟨k,hk⟩ := h.2.2 _ ((List.mem_cons.mp hf).resolve_left eq) bad
        exact ⟨k,by simp [get,eq,hk]⟩

def paintH (G : Multi n m) (F : Vector Bool m) (L : Input m C) : (xs : List (Fin m)) →
    Work ((m+2)+xs.length*(stepCap m (entryCount L)+1)) (Vector (Option C) m)
  | [] => widen (pay (m+2) (Vector.replicate m none)) (by simp)
  | e :: xs => widen (seq (paintH G F L xs) (step G F L e)) (by simp [Nat.succ_mul]; omega)

theorem paintH_correct (G : Multi n m) (F : Vector Bool m) (L : Input m C)
    (hl : ∀ e, localBound G F e ≤ (L.get e).toFinset.card) (xs : List (Fin m)) :
    ready G F L xs (paintH G F L xs).value := by
  induction xs with
  | nil => simp [paintH,widen,pay,ready,legal,Vector.get]
  | cons e xs ih => exact step_correct G F L e _ (hl e) xs ih

end MathPapers.Combinatorics.BKWGreedyEdges
