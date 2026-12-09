import MathPapers.Combinatorics.BKWGreedyEdges

/-! Transfer to two endpoint tables. Rows outside F use private endpoints. -/
namespace MathPapers.Combinatorics.BKWBipartitePart

open BKWCut BKWMachine BKWGreedyEdges BKWVariableLists BKWReference
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def separated (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) :=
  ∀ e, F.get e = true → s.get (G.first.get e) ≠ s.get (G.second.get e)

def port (G : Multi n m) (s : Vector Bool n) (b : Bool) (e : Fin m) :=
  if s.get (G.first.get e) = b then G.first.get e else G.second.get e

theorem port_incident (G : Multi n m) (s : Vector Bool n) (b e) : incident G (port G s b e) e := by
  unfold port incident
  split <;> simp

theorem port_at (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (sep : separated G F s)
    {e v} (he : F.get e = true) (hv : incident G v e) : port G s (s.get v) e = v := by
  rcases hv with rfl | rfl
  · simp [port]
  · simp [port,sep e he]

def side (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (b : Bool) :=
  Vector.ofFn fun e => if F.get e then (port G s b e).val else n + e.val

theorem side_get (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (b e) :
    (side G F s b).get e = if F.get e then (port G s b e).val else n+e.val := by
  simp [side,Vector.get]

def bipartite (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) : Graph m :=
  ⟨side G F s false,side G F s true⟩

theorem fibre_part (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (b e) (he : F.get e = true) :
    fibre (side G F s b) Finset.univ e ⊆ part G F true (port G s b e) := by
  intro f hf
  have eq := (Finset.mem_filter.mp hf).2
  rw [side_get,side_get,he,if_pos rfl] at eq
  cases h : F.get f with
  | false =>
    simp [h] at eq
    have := (port G s b e).isLt
    omega
  | true =>
    have same : port G s b f = port G s b e := Fin.ext (by simpa [h] using eq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,same ▸ port_incident G s b f⟩,h⟩

theorem fibre_private (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (b e) (he : F.get e = false) :
    (fibre (side G F s b) Finset.univ e).card ≤ 1 := by
  letI : Nonempty (Fin m) := ⟨e⟩
  apply Finset.card_le_one_iff_subset_singleton.mpr
  refine ⟨e,?_⟩
  intro f hf
  have eq := (Finset.mem_filter.mp hf).2
  rw [side_get,side_get,he] at eq
  cases h : F.get f with
  | false =>
    have same : f = e := Fin.ext (by simpa [h] using eq)
    simp [same]
  | true =>
    simp [h] at eq
    have := (port G s b f).isLt
    omega

theorem bip_adj (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (sep : separated G F s)
    {e f} (he : F.get e = true) (hf : F.get f = true) (adj : touch G e f) :
    adjacent (bipartite G F s) e f := by
  have common : ∃ v, incident G v e ∧ incident G v f := by
    rcases adj with h | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨v,a,b⟩ := common
  have eq : (side G F s (s.get v)).get e = (side G F s (s.get v)).get f := by
    simp [side_get,he,hf,port_at G F s sep he a,port_at G F s sep hf b]
  cases h : s.get v
  · exact Or.inl (by simpa only [h] using eq)
  · exact Or.inr (by simpa only [h] using eq)

def remRow (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e : Fin m) :
    Work (stepCap m (entryCount L)) (Rows C (entryCount L)) :=
  if F.get e then widen (freeRows G F L v e) (by unfold stepCap scanBound; ring_nf; omega)
  else widen (select (raw L e) fun c => pay 3 (decide (v.get e = some c)))
    (by unfold stepCap scanBound; ring_nf; omega)

def reduced (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) :=
  tabulate m fun e => seq (remRow G F L v e) fun xs => pay 1 xs.items

theorem reduced_get (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e) :
    (reduced G F L v).value.get e = (remRow G F L v e).value.items := by
  simp [reduced,tabulate,seq,pay,Vector.get]

theorem reduced_mem (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) (e c) :
    c ∈ (reduced G F L v).value.get e ↔ c ∈ L.get e ∧
      (if F.get e then c ∉ blocked G F v e else v.get e = some c) := by
  rw [reduced_get]
  cases h : F.get e <;> simp [remRow,h,widen,free_mem,select,pay,raw]

omit [DecidableEq C] in
theorem entry_mono (K L : Input m C) (h : ∀ e, (K.get e).length ≤ (L.get e).length) :
    entryCount K ≤ entryCount L := by
  unfold entryCount
  generalize List.finRange m = es
  induction es with
  | nil => simp
  | cons a xs ih => simpa using Nat.add_le_add (h a) ih

theorem reduced_entries (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) :
    entryCount (reduced G F L v).value ≤ entryCount L := by
  apply entry_mono
  intro e
  rw [reduced_get]
  cases he : F.get e <;> simp only [remRow,he,Bool.false_eq_true,if_true,if_false,widen,
    freeRows,seq,pay,select,raw] <;> apply List.length_filter_le

theorem remaining_demand (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (L : Input m C)
    (v : Vector (Option C) m) (ok : ready G F L (List.finRange m) v)
    (hl : ∀ e, localBound G F e ≤ (L.get e).toFinset.card) (e) :
    max (fibre (side G F s false) Finset.univ e).card (fibre (side G F s true) Finset.univ e).card ≤
      ((reduced G F L v).value.get e).toFinset.card := by
  cases he : F.get e with
  | false =>
    obtain ⟨c,hc⟩ := ok.2.2 _ (List.mem_finRange e) he
    have mem : c ∈ (reduced G F L v).value.get e := (reduced_mem ..).2
      ⟨ok.1.1 _ _ hc,by simpa [he] using hc⟩
    exact (max_le (fibre_private G F s false e he) (fibre_private G F s true e he)).trans
      (Finset.card_pos.mpr ⟨c,List.mem_toFinset.mpr mem⟩)
  | true =>
    have need (b) : (fibre (side G F s b) Finset.univ e).card ≤
        max (part G F true (G.first.get e)).card (part G F true (G.second.get e)).card := by
      apply (Finset.card_le_card (fibre_part G F s b e he)).trans
      unfold port
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    have nbound := (Finset.card_le_card (Finset.erase_subset e
      (part G F false (G.first.get e) ∪ part G F false (G.second.get e)))).trans (Finset.card_union_le _ _)
    have loss := (blocked_le G F v e).trans nbound
    have left := free_card G F L v e
    have input := hl e
    rw [bound_split] at input
    rw [reduced_get]
    simp only [remRow,he,if_true,widen]
    exact (max_le (need false) (need true)).trans (by omega)

end MathPapers.Combinatorics.BKWBipartitePart
