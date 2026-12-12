import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Relabel just the colours appearing in the input, even when the ambient
colour type is infinite or empty. The concrete decoder uses a bounded
index in the original palette and needs no default colour. -/
namespace MathPapers.Combinatorics.BKWColorLabels
open Finset BKWVariableLists BKWTotalColoring BKWCut
variable {n m : ℕ} {C : Type*}

def support (rows : Input n C) : List C := rows.toList.flatten

theorem contains (rows : Input n C) (i : Fin n) {c : C} (h : c ∈ rows.get i) : c ∈ support rows :=
  List.mem_flatten.mpr ⟨rows.get i,Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt),h⟩

variable [DecidableEq C]

def code (S : List C) (c : C) := S.idxOf c

def encode (S : List C) (V : Input n C) : Input n ℕ :=
  Vector.ofFn (fun x => (V.get x).map (code S))

theorem encoded_row (S : List C) (V : Input n C) (i : Fin n) :
    (encode S V).get i = (V.get i).map (code S) := BKWRegularize.row_get ..

theorem cardinal (S : List C) (V : Input n C) (sub : support V ⊆ S) (i : Fin n) :
    ((encode S V).get i).toFinset.card = (V.get i).toFinset.card := by
  have eq : ((encode S V).get i).toFinset = (V.get i).toFinset.image (code S) := by
    ext k
    simp [encoded_row]
  rw [eq]
  apply card_image_of_injOn
  intro x hx y hy same
  exact (List.idxOf_inj (l := S) (sub (contains V i (List.mem_toFinset.mp hx)))
    (sub (contains V i (List.mem_toFinset.mp hy)))).1 same

theorem in_range (S : List C) (V : Input n C) (sub : support V ⊆ S)
    (i : Fin n) {k : ℕ} (h : k ∈ (encode S V).get i) : k < S.length := by
  rw [encoded_row] at h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  exact List.idxOf_lt_length_iff.mpr (sub (contains V i hc))

def decode (S : List C) (V : Input n C) (sub : support V ⊆ S) (v : Vector ℕ n)
    (ok : ∀ i,v.get i ∈ (encode S V).get i) : Vector C n :=
  Vector.ofFn fun i => S[v.get i]'(in_range S V sub i (ok i))

theorem decoded_row (S : List C) (V : Input n C) (sub : support V ⊆ S) (v : Vector ℕ n)
    (ok : ∀ i,v.get i ∈ (encode S V).get i) (i : Fin n) :
    (decode S V sub v ok).get i ∈ V.get i ∧ code S ((decode S V sub v ok).get i)=v.get i := by
  have h := ok i
  rw [encoded_row] at h
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
  have low := in_range S V sub i (ok i)
  have read : S[v.get i]'low = c := by
    simp only [←eq,code] at *
    exact List.getElem_idxOf _
  have actual : (decode S V sub v ok).get i = c := (BKWRegularize.row_get ..).trans read
  exact ⟨actual ▸ hc,by rw [actual,eq]⟩

theorem restore (G : Multi n m) (V : Input n C) (E : Input m C) (S : List C)
    (vs : support V ⊆ S) (es : support E ⊆ S) {w} (good : totalLegal G (encode S V) (encode S E) w) :
    totalLegal G V E (decode S V vs w.1 good.1.1,decode S E es w.2 good.2.1.1) := by
  have vertex := decoded_row S V vs w.1 good.1.1
  have edge := decoded_row S E es w.2 good.2.1.1
  refine ⟨⟨fun i => (vertex i).1,fun i j adj eq => good.1.2 i j adj ?_⟩,
    ⟨fun e => (edge e).1,fun e f touch eq => good.2.1.2 e f touch ?_⟩,fun e => ⟨?_,?_⟩⟩
  · exact (vertex i).2.symm.trans ((congrArg (code S) eq).trans (vertex j).2)
  · exact (edge e).2.symm.trans ((congrArg (code S) eq).trans (edge f).2)
  · intro eq
    exact (good.2.2 e).1 ((edge e).2.symm.trans ((congrArg (code S) eq).trans (vertex _).2))
  · intro eq
    exact (good.2.2 e).2 ((edge e).2.symm.trans ((congrArg (code S) eq).trans (vertex _).2))

theorem mixed (G : Multi n m) {v e : ℕ} (h : BKWSectionSevenQuestions.mixedChoosable G v e)
    (V : Input n C) (E : Input m C) (hv : ∀ x,v ≤ (V.get x).toFinset.card)
    (he : ∀ i,e ≤ (E.get i).toFinset.card) : ∃ w,totalLegal G V E w := by
  let S := support V ++ support E
  have vs : support V ⊆ S := fun _ h => List.mem_append_left _ h
  have es : support E ⊆ S := fun _ h => List.mem_append_right _ h
  obtain ⟨w,good⟩ := h (encode S V) (encode S E) (fun x => by rw [cardinal S V vs]; exact hv x)
    (fun i => by rw [cardinal S E es]; exact he i)
  exact ⟨_,restore G V E S vs es good⟩

end MathPapers.Combinatorics.BKWColorLabels
