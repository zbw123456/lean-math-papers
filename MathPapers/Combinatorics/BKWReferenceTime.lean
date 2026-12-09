import MathPapers.Combinatorics.BKWReference
import MathPapers.Combinatorics.BKWMachine

/-! List-machine implementation of the reference colouring. Reached vertices occupy at most
one cell per arc plus the origin, even when parallel arcs have equal heads. -/
namespace MathPapers.Combinatorics.BKWReferenceTime

open BKWReference BKWMachine

variable {m : ℕ}

theorem minimum_spec {α : Type*} [LinearOrder α] [DecidableEq α] (xs : List α) (h : xs.toFinset.Nonempty) :
    xs.min? = some (xs.toFinset.min' h) := by
  apply (List.min?_eq_some_iff le_refl min_choice (fun _ _ _ => le_min_iff) (fun _ _ _ _ => le_antisymm)).mpr
  exact ⟨List.mem_toFinset.mp (Finset.min'_mem _ _),
    fun b hb => Finset.min'_le _ _ (List.mem_toFinset.mpr hb)⟩

def freeRank (side : Vector ℕ m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m) :=
  seq (select (indices 3) fun k =>
    seq (anyRow S fun f => pay 8 (decide (side.get f = side.get e ∧ r.get f = k)))
      fun seen => pay 1 (!seen)) fun free =>
  seq (minimum free) fun result => pay 1 (result.getD 0)

theorem freeRank_value (side : Vector ℕ m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m) :
    (freeRank side S r e).value = missing side S.items.toFinset r e := by
  let F := (List.finRange 3).filter fun k =>
    !(S.items.any (fun f => decide (side.get f = side.get e ∧ r.get f = k)))
  have eq : F.toFinset = Finset.univ \ (fibre side S.items.toFinset e).image r.get := by
    ext k
    simp [F,fibre,not_exists,and_assoc]
  change F.min?.getD 0 = _
  unfold missing
  rw [← eq]
  by_cases hn : F.toFinset.Nonempty
  · simp [minimum_spec F hn,firstOr,hn]
  · have hh : F = [] := by simpa using hn
    simp [hh,firstOr]

def nextVertices {V : Type*} [DecidableEq V] (A : Rows (Edge m) m) (s d : Edge m → V) (x : V)
    (X : Rows V (m+1)) :=
  seq (select A fun f => seq (pay 5 (s f)) (member X)) fun live =>
  seq (transform live fun f => pay 5 (d f)) fun ends =>
    pay 2 (⟨x :: ends.items,by simpa using ends.size_le⟩ : Rows V (m+1))

def stepCap (m : ℕ) := scanBound m (5+scanBound (m+1) 1+1) + (scanBound m 5+2+1)+1

def reach {V : Type*} [DecidableEq V] (A : Rows (Edge m) m) (s d : Edge m → V) (x : V) :
    (n : ℕ) → Work (2+n*(stepCap m+1)) (Rows V (m+1))
  | 0 => widen (pay 2 (⟨[x],by simp⟩ : Rows V (m+1))) (by simp)
  | n+1 => widen (seq (reach A s d x n) (nextVertices A s d x))
      (by unfold stepCap; rw [Nat.succ_mul]; omega)

theorem reach_value {V : Type*} [DecidableEq V] (A : Rows (Edge m) m) (s d : Edge m → V) (x : V) (n) :
    (reach A s d x n).value.items.toFinset = closure A.items.toFinset s d x n := by
  induction n with
  | zero => simp [reach,widen,pay,closure]
  | succ n ih =>
    let X := (reach A s d x n).value
    have old : X.items.toFinset = closure A.items.toFinset s d x n := ih
    have memX (v) : v ∈ X.items ↔ v ∈ closure A.items.toFinset s d x n := by
      rw [← old,List.mem_toFinset]
    change (nextVertices A s d x X).value.items.toFinset = _
    ext v
    simp only [nextVertices,seq,select,transform,pay,member_value,List.toFinset_cons,
      Finset.mem_insert,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,⟨he,hs⟩,rfl⟩)
      · exact closure_origin _ _ _ _ _
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem d
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,(memX _).mp hs⟩))
    · intro hv
      rcases closure_origin_or_step _ _ _ _ _ _ hv with eq | ⟨e,he,eq,hs⟩
      · exact Or.inl eq
      · -- The final incoming arc already starts in the preceding round.
        rcases Finset.mem_union.mp hv with prior | new
        · rcases closure_origin_or_step _ _ _ _ _ _ prior with h | ⟨f,hf,h,hs⟩
          · exact Or.inl h
          · exact Or.inr ⟨f,⟨List.mem_toFinset.mp hf,(memX _).mpr hs⟩,h⟩
        · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp new
          obtain ⟨h,hs⟩ := Finset.mem_filter.mp hf
          exact Or.inr ⟨f,⟨List.mem_toFinset.mp h,(memX _).mpr hs⟩,rfl⟩

def active (S : Rows (Edge m) m) (r : Table m) (a b : Rank) :=
  select S fun f => pay 5 (decide (r.get f = a ∨ r.get f = b))

theorem active_value (S : Rows (Edge m) m) (r : Table m) (a b : Rank) :
    (active S r a b).value.items.toFinset = arcs S.items.toFinset r a b := by
  ext; simp [active,select,pay,arcs]

def swapRows (G : Graph m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m) (a b : Rank) :=
  seq (active S r a b) fun A =>
  seq (pay (m+3) (Sum.inl (G.left.get e) : Vertex)) fun x =>
  seq (widen (reach A (tailV G r b) (headV G r b) x A.items.length)
    (show 2 + A.items.length*(stepCap m+1) ≤ 2+m*(stepCap m+1) by gcongr; exact A.size_le)) fun X =>
  tabulate m fun f => seq (member X (.inl (G.left.get f))) fun hit =>
    pay 12 (if f = e then b else if hit then Equiv.swap a b (r.get f) else r.get f)

def extendRows (G : Graph m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m) :=
  seq (freeRank G.left S r e) fun a =>
  seq (freeRank G.right S r e) fun b => swapRows G S r e a b

theorem extendRows_value (G : Graph m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m)
    (hs : S.items.Nodup) : (extendRows G S r e).value = extend G S.items.toFinset r e := by
  let a := missing G.left S.items.toFinset r e
  let b := missing G.right S.items.toFinset r e
  let A := (active S r a b).value
  have ha : A.items.toFinset = arcs S.items.toFinset r a b := active_value _ _ _ _
  have hn : A.items.Nodup := hs.filter _
  have len : A.items.length = (arcs S.items.toFinset r a b).card := by
    rw [← ha,List.toFinset_card_of_nodup hn]
  have memX (v : Vertex) : v ∈ (reach A (tailV G r b) (headV G r b) (.inl (G.left.get e)) A.items.length).value.items ↔
      v ∈ component G S.items.toFinset r e a b := by
    rw [← List.mem_toFinset]
    have hx' := reach_value A (tailV G r b) (headV G r b) (.inl (G.left.get e)) A.items.length
    rw [hx',ha,len]; rfl
  change (swapRows G S r e (freeRank G.left S r e).value (freeRank G.right S r e).value).value = _
  rw [freeRank_value,freeRank_value]
  change (swapRows G S r e a b).value = _
  simp only [swapRows,seq,widen,pay,tabulate,extend]
  congr 1; funext f
  by_cases he : f = e
  · simp [he,b]
  · simp only [if_neg he,flipAt]
    split
    next ht =>
      have hx : (Sum.inl (G.left.get f) : Vertex) ∈ (reach A (tailV G r b) (headV G r b)
        (.inl (G.left.get e)) A.items.length).value.items := (member_true _ _).mp ht
      rw [if_pos ((memX _).mp hx)]
    next ht =>
      have hx : (Sum.inl (G.left.get f) : Vertex) ∉ component G S.items.toFinset r e a b := by
        intro hy
        exact ht ((member_true _ _).mpr ((memX _).mpr hy))
      rw [if_neg hx]
      rfl

/-- A cubic polynomial majorises a single insertion, including all alternating-path scans. -/
def insertionCap (m : ℕ) := 500*(m+1)^3

def insertTimed (G : Graph m) (S : Rows (Edge m) m) (r : Table m) (e : Edge m) :
    Work (insertionCap m) (Table m) :=
  widen (extendRows G S r e) (by unfold insertionCap stepCap scanBound; ring_nf; omega)

def rankPrefix (G : Graph m) : (xs : List (Edge m)) → (h : xs.length ≤ m) →
    Work ((m+2) + xs.length*(insertionCap m+1)) (Table m)
  | [], _ => widen (pay (m+2) (Vector.replicate m 0)) (by simp)
  | e :: es, h =>
    let hs : es.length ≤ m := Nat.le_trans (Nat.le_succ _) h
    widen (seq (rankPrefix G es hs) fun r => insertTimed G ⟨es,hs⟩ r e)
      (by simp only [List.length_cons,Nat.succ_mul]; omega)

theorem rankPrefix_value (G : Graph m) (xs : List (Edge m)) (h : xs.length ≤ m) (hn : xs.Nodup) :
    (rankPrefix G xs h).value = (build G xs).2 ∧ (build G xs).1 = xs.toFinset := by
  induction xs with
  | nil => simp [rankPrefix,build,widen,pay]
  | cons e es ih =>
    obtain ⟨hr,hs⟩ := ih (by simp at h; omega) (List.nodup_cons.mp hn).2
    simp only [rankPrefix,widen,seq,insertTimed,build,List.toFinset_cons]
    rw [hr,hs,extendRows_value _ _ _ _ (List.nodup_cons.mp hn).2]
    exact ⟨rfl,rfl⟩

def initialCap (m : ℕ) := (m+2) + m*(insertionCap m+1)

end MathPapers.Combinatorics.BKWReferenceTime
