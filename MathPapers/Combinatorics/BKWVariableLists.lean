import MathPapers.Combinatorics.BKWAlgorithm
import MathPapers.Combinatorics.BKWLocalRank

/-! Arbitrary finite input lists, including repeated labels. The cost parameter counts
raw input entries. Membership in the correctness hypothesis counts distinct entries. -/
namespace MathPapers.Combinatorics.BKWVariableLists

open BKWReference BKWListColoring BKWMachine BKWKernelTime BKWLocalRank

variable {m : ℕ} {C : Type*}
abbrev Input (m : ℕ) (C : Type*) := Vector (List C) m

def entryCount (L : Input m C) := ((List.finRange m).flatMap L.get).length

theorem row_le_flat (f : α → List C) (xs : List α) (e : α) (he : e ∈ xs) :
    (f e).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at he
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp he with rfl | h
    · omega
    · have := ih h; omega

theorem row_le (L : Input m C) (e : Edge m) : (L.get e).length ≤ entryCount L :=
  row_le_flat _ _ _ (List.mem_finRange e)

def gatherCost (f : α → List C) : List α → ℕ
  | [] => 1
  | a :: xs => 8+6*(f a).length+gatherCost f xs

theorem gatherCost_eq (f : α → List C) (xs : List α) :
    gatherCost f xs = 1+8*xs.length+6*(xs.flatMap f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [gatherCost,List.flatMap_cons,List.length_append,List.length_cons,ih]; omega

def gather (L : Input m C) : Work (1+8*m+6*entryCount L) (Rows C (entryCount L)) :=
  ⟨⟨(List.finRange m).flatMap L.get,le_refl _⟩,fun _ => gatherCost L.get (List.finRange m),
    by simp [entryCount,gatherCost_eq]⟩

variable [DecidableEq C]

def labels (L : Input m C) := seq (gather L) unique

theorem labels_value (L : Input m C) : (labels L).value.items = schedule L := by
  simp [labels,seq,gather,unique,schedule]

def eligible (L : Input m C) (S : Rows (Edge m) m) (c : C) :=
  select S fun e => seq (pay 3 (⟨L.get e,row_le L e⟩ : Rows C (entryCount L))) fun xs => member xs c

theorem eligible_value (L : Input m C) (S : Rows (Edge m) m) (c : C) :
    (eligible L S c).value.items.toFinset = offered L S.items.toFinset c := by
  ext; simp [eligible,select,seq,pay,member_value,offered,palette]

def chosen (G : Graph m) (r : Vector ℤ m) (L : Input m C) (S : Rows (Edge m) m) (c : C) :=
  seq (eligible L S c) (matchRows G r m)

theorem chosen_value (G : Graph m) (r : Vector ℤ m) (L : Input m C) (S : Rows (Edge m) m) (c : C) :
    (chosen G r L S c).value.items.toFinset = choose G r L S.items.toFinset c := by
  unfold chosen choose
  exact BKWAlgorithm.matchRows_on G r (eligible L S c) _ (eligible_value L S c)

def roundCap (m k : ℕ) := 400*(m+k+1)^3

def paint (G : Graph m) (r : Vector ℤ m) (L : Input m C) : (cs : List C) → Rows (Edge m) m →
    Work ((m+2)+cs.length*roundCap m (entryCount L)) (Vector (Option C) m)
  | [], _ => widen (pay (m+2) (Vector.replicate m none)) (by simp)
  | c :: cs, S =>
    seq (chosen G r L S c) (fun M =>
      seq (BKWAlgorithm.removeRows S M) fun rest =>
      seq (paint G r L cs rest) fun tail =>
        tabulate m fun e => seq (member M e) fun hit => pay 4 (if hit then some c else tail.get e))
    |> fun w => widen w (by
      simp only [List.length_cons,Nat.succ_mul]; unfold roundCap kernelStepCap scanBound; ring_nf; omega)

theorem paint_value (G : Graph m) (r : Vector ℤ m) (L : Input m C) (cs : List C)
    (S : Rows (Edge m) m) (e : Edge m) :
    (paint G r L cs S).value.get e = lookup e (rounds G r L cs S.items.toFinset) := by
  induction cs generalizing S with
  | nil => simp [paint,widen,pay,rounds,lookup,Vector.get]
  | cons c cs ih =>
    let M := (chosen G r L S c).value
    let T := (BKWAlgorithm.removeRows S M).value
    have hm : M.items.toFinset = choose G r L S.items.toFinset c := chosen_value _ _ _ _ _
    have ht : T.items.toFinset = S.items.toFinset \ M.items.toFinset := BKWAlgorithm.removeRows_value _ _
    have mem : e ∈ M.items ↔ e ∈ choose G r L S.items.toFinset c := by rw [← hm,List.mem_toFinset]
    have tail := ih T
    rw [ht,hm] at tail
    change (Vector.ofFn _)[e.val] = _
    simp only [Vector.getElem_ofFn,seq,pay,member_value]
    change (if decide (e ∈ M.items) then some c else (paint G r L cs T).value.get e) = _
    rw [tail]
    by_cases h : e ∈ M.items
    · simp [h,mem.mp h,rounds,lookup]
    · simp [h,mt mem.mpr h,rounds,lookup]

def sufficient (G : Graph m) (L : Input m C) :=
  ∀ e, demand G Finset.univ e ≤ (palette L e).card

def finished (G : Graph m) (L : Input m C) (v : Vector C m) :=
  (∀ e, v.get e ∈ palette L e) ∧ proper G Finset.univ v.get

def decode (v : Vector (Option C) m) : Option (Vector C m) :=
  let xs := v.toList.filterMap id
  if h : xs.length = m then some ⟨xs.toArray,by simpa using h⟩ else none

omit [DecidableEq C] in
theorem decode_some (w : Vector C m) : decode (w.map some) = some w := by
  cases w with
  | mk a ha =>
    cases a with
    | mk xs =>
      simp_all [decode,Vector.map,List.filterMap_map]

theorem paint_correct (G : Graph m) (L : Input m C) (r : Vector ℤ m) (cs : List C)
    (ids : Rows (Edge m) m) (n) (hr : good G Finset.univ r n) (hl : cs = schedule L)
    (hi : ids.items.toFinset = Finset.univ) (hL : sufficient G L) :
    ∃ w, decode (paint G r L cs ids).value = some w ∧ finished G L w := by
  subst cs
  have hb : budget G r L Finset.univ (schedule L) := by
    intro e _
    have eq : available L e (schedule L) = palette L e := Finset.inter_eq_left.mpr
      (fun c hc => List.mem_toFinset.mpr (schedule_mem L e hc))
    rw [eq]
    exact (hr.2.2 _ (Finset.mem_univ _)).trans_le (hL e)
  obtain ⟨total,hp⟩ := rounds_spec G r hr.2.1 L (schedule L) Finset.univ (List.nodup_dedup _) hb
  let v := (paint G r L (schedule L) ids).value
  have get (e : Edge m) : v.get e = lookup e (rounds G r L (schedule L) Finset.univ) := by
    simpa only [← hi] using paint_value G r L (schedule L) ids e
  have present (e : Edge m) : (v.get e).isSome := by
    obtain ⟨c,_,_,eq⟩ := total e (Finset.mem_univ _)
    simp [get,eq]
  let w := Vector.ofFn fun e => (v.get e).get (present e)
  have we (e : Edge m) : some (w.get e) = v.get e := by simp [w,Vector.get]
  have vw : v = w.map some := by
    apply Vector.ext
    intro i hi'
    simpa only [Vector.get,Vector.getElem_map] using (we ⟨i,hi'⟩).symm
  refine ⟨w,?_,?_,?_⟩
  · change decode v = some w
    rw [vw,decode_some]
  · intro e
    obtain ⟨c,hc,_,hc'⟩ := total e (Finset.mem_univ _)
    exact Option.some.inj ((we e).trans ((get e).trans hc')) ▸ hc
  · intro e he f hf ha eq
    exact hp e he f hf ha ((get e).symm.trans ((we e).symm.trans
      ((congrArg some eq).trans ((we f).trans (get f)))))

end MathPapers.Combinatorics.BKWVariableLists
