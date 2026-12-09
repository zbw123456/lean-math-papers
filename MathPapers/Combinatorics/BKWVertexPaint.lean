import MathPapers.Combinatorics.BKWBlockSearch

/-! Greedy list colouring with a slack vertex, and extension from an induced subgraph. -/
namespace MathPapers.Combinatorics.BKWVertexPaint

open BKWCut BKWVertexGraph BKWBlockSearch BKWVariableLists
variable {n m : ℕ} {C : Type*} [DecidableEq C]
abbrev Paint (n : ℕ) (C : Type*) := Vector (Option C) n

def pal (L : Input n C) (x : Fin n) := (L.get x).toFinset

def valid (G : Multi n m) (S : Nodes n) (L : Input n C) (p : Paint n C) :=
  (∀ x ∈ S, p.get x ∈ (L.get x).map some) ∧
  ∀ x ∈ S, ∀ y ∈ S, linked G x y → p.get x ≠ p.get y

instance (G : Multi n m) (S : Nodes n) (L : Input n C) (p : Paint n C) : Decidable (valid G S L p) := by
  unfold valid; infer_instance

def used (G : Multi n m) (A : Nodes n) (p : Paint n C) (x) :=
  (nbr G A x).biUnion fun y => (p.get y).toFinset

def available (G : Multi n m) (A : Nodes n) (L : Input n C) (p : Paint n C) (x : Fin n) :=
  let seen := used G A p x
  (L.get x).filter fun c => decide (c ∉ seen)

def residual (G : Multi n m) (A : Nodes n) (L : Input n C) (p : Paint n C) : Input n C :=
  Vector.ofFn (available G A L p)

theorem residual_get (G : Multi n m) (A : Nodes n) (L : Input n C) (p : Paint n C) (x) :
    (residual G A L p).get x = available G A L p x := by simp [residual,Vector.get]

theorem used_le (G : Multi n m) (A : Nodes n) (p : Paint n C) (x) :
    (used G A p x).card ≤ (nbr G A x).card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _y ∈ nbr G A x, 1 := Finset.sum_le_sum fun y _ => by cases p.get y <;> simp
    _ = _ := by simp

theorem pal_residual (G : Multi n m) (A : Nodes n) (L : Input n C) (p : Paint n C) (x) :
    pal (residual G A L p) x = pal L x \ used G A p x := by
  ext c
  simp [pal,residual_get,available]

def merge (A : Nodes n) (p q : Paint n C) := Vector.ofFn fun x => if x ∈ A then p.get x else q.get x

omit [DecidableEq C] in
theorem merge_get (A : Nodes n) (p q : Paint n C) (x) :
    (merge A p q).get x = if x ∈ A then p.get x else q.get x := by simp [merge,Vector.get]

theorem merge_valid (G : Multi n m) (A B : Nodes n) (L : Input n C) (p q : Paint n C)
    (hp : valid G A L p) (hq : valid G B (residual G A L p) q) :
    valid G (A ∪ B) L (merge A p q) := by
  have data (x) (hx : x ∈ B) : ∃ c ∈ L.get x, c ∉ used G A p x ∧ some c = q.get x := by
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp (hq.1 x hx)
    rw [residual_get] at mem
    obtain ⟨inL,no⟩ := List.mem_filter.mp mem
    exact ⟨c,inL,of_decide_eq_true no,eq⟩
  have mixed (x y) (xa : x ∈ A) (yb : y ∈ B) (adj : linked G x y) : p.get x ≠ q.get y := by
    obtain ⟨c,_,no,eq⟩ := data y yb
    intro same
    exact no (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨xa,swap G adj⟩,by simp [same,← eq]⟩)
  constructor
  · intro x hx
    rw [merge_get]
    split
    · exact hp.1 x ‹_›
    · obtain ⟨c,mem,_,eq⟩ := data x ((Finset.mem_union.mp hx).resolve_left ‹_›)
      exact List.mem_map.mpr ⟨c,mem,eq⟩
  · intro x hx y hy adj
    simp only [merge_get]
    split <;> split
    · exact hp.2 x ‹_› y ‹_› adj
    · exact mixed x y ‹_› ((Finset.mem_union.mp hy).resolve_left ‹_›) adj
    · exact (mixed y x ‹_› ((Finset.mem_union.mp hx).resolve_left ‹_›) (swap G adj)).symm
    · exact hq.2 x ((Finset.mem_union.mp hx).resolve_left ‹_›) y ((Finset.mem_union.mp hy).resolve_left ‹_›) adj

def sufficient (G : Multi n m) (S : Nodes n) (L : Input n C) :=
  ∀ x ∈ S, (nbr G S x).card ≤ (pal L x).card

theorem nbr_split (G : Multi n m) (S A : Nodes n) (sub : A ⊆ S) (x) :
    (nbr G (S \ A) x).card + (nbr G A x).card = (nbr G S x).card := by
  have e1 : nbr G (S \ A) x = nbr G S x \ nbr G A x := by ext; simp [nbr]; tauto
  have e2 : nbr G S x ∩ nbr G A x = nbr G A x := Finset.inter_eq_right.mpr (Finset.filter_subset_filter _ sub)
  rw [e1]
  simpa only [e2] using Finset.card_sdiff_add_card_inter (nbr G S x) (nbr G A x)

theorem residual_budget (G : Multi n m) (S A : Nodes n) (L : Input n C) (p : Paint n C)
    (sub : A ⊆ S) (h : sufficient G S L) : sufficient G (S \ A) (residual G A L p) := by
  intro x hx
  have hi := h x (Finset.mem_sdiff.mp hx).1
  have deg := nbr_split G S A sub x
  have loss := used_le G A p x
  have le := Finset.card_le_card_sdiff_add_card (s := pal L x) (t := used G A p x)
  rw [pal_residual]
  omega

def reducibleOn (G : Multi n m) (S : Nodes n) (L : Input n C) :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (nbr G T x).card < (pal L x).card

theorem boundary_slack (G : Multi n m) {S T : Nodes n} (con : connected G S) (sub : T ⊆ S)
    (ne : T.Nonempty) (diff : T ≠ S) : ∃ x ∈ T, (nbr G T x).card < (nbr G S x).card := by
  obtain ⟨x,xt,y,ys,yt,adj⟩ := con T sub ne diff
  refine ⟨x,xt,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ sub,?_⟩)⟩
  intro eq
  have mem : y ∈ nbr G T x := eq ▸ Finset.mem_filter.mpr ⟨ys,adj⟩
  exact yt (Finset.mem_filter.mp mem).1

theorem slack_reducible (G : Multi n m) {S : Nodes n} (con : connected G S) (L : Input n C)
    (h : sufficient G S L) (extra : ∃ x ∈ S, (nbr G S x).card < (pal L x).card) : reducibleOn G S L := by
  intro T sub ne
  by_cases eq : T = S
  · exact eq ▸ extra
  · obtain ⟨x,hx,lt⟩ := boundary_slack G con sub ne eq
    exact ⟨x,hx,lt.trans_le (h x (sub hx))⟩

theorem exterior_reducible (G : Multi n m) {S B : Nodes n} (con : connected G S) (L : Input n C)
    (h : sufficient G S L) (inside : ∃ x ∈ B, x ∈ S) : reducibleOn G (S \ B) L := by
  intro T sub ne
  obtain ⟨x,xb,xs⟩ := inside
  have le := sub.trans (Finset.sdiff_subset : S \ B ⊆ S)
  have diff : T ≠ S := fun eq => (Finset.mem_sdiff.mp (sub (eq ▸ xs))).2 xb
  obtain ⟨v,hv,lt⟩ := boundary_slack G con le ne diff
  exact ⟨v,hv,lt.trans_le (h v (le hv))⟩

def paintOne (G : Multi n m) (S : Nodes n) (L : Input n C) (x : Fin n) (q : Paint n C) :=
  let first := (available G S L q x).head?
  Vector.ofFn fun v => if v = x then first else q.get v

def drain (G : Multi n m) (L : Input n C) : ℕ → Nodes n → Paint n C
  | 0,_ => Vector.replicate n none
  | k+1,S =>
    match firstVertex (fun x => decide (x ∈ S ∧ (nbr G S x).card < (pal L x).card)) with
    | none => Vector.replicate n none
    | some x => paintOne G (S.erase x) L x (drain G L k (S.erase x))

theorem drain_correct (G : Multi n m) (L : Input n C) (k) (S : Nodes n) (fuel : S.card ≤ k)
    (h : reducibleOn G S L) : valid G S L (drain G L k S) := by
  have empty (q : Paint n C) : valid G ∅ L q := by simp [valid]
  induction k generalizing S with
  | zero =>
    have eq : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [eq]; exact empty _
  | succ k ih =>
    cases pick : firstVertex (fun x => decide (x ∈ S ∧ (nbr G S x).card < (pal L x).card)) with
    | none =>
      have eq : S = ∅ := by
        by_contra hn
        obtain ⟨x,hx,lt⟩ := h S (fun _ z => z) (Finset.nonempty_iff_ne_empty.mpr hn)
        exact first_none pick x (decide_eq_true ⟨hx,lt⟩)
      rw [eq]; exact empty _
    | some x =>
      obtain ⟨xs,lt⟩ := of_decide_eq_true (first_some pick)
      let A := S.erase x
      let q := drain G L k A
      have sub : A ⊆ S := Finset.erase_subset _ _
      have ok : valid G A L q := ih A (by dsimp [A]; rw [Finset.card_erase_of_mem xs]; omega)
        (fun T hs => h T (hs.trans sub))
      have le := (used_le G A q x).trans (Finset.card_le_card (Finset.filter_subset_filter (linked G x) sub))
      have diff := Finset.sdiff_nonempty_of_card_lt_card (le.trans_lt lt)
      obtain ⟨c,cmem⟩ := diff
      have ca : c ∈ available G A L q x := by simpa [available,pal] using Finset.mem_sdiff.mp cmem
      cases hd : (available G A L q x).head? with
      | none => rw [List.head?_eq_none_iff.mp hd] at ca; contradiction
      | some d =>
        have mem : d ∈ (residual G A L q).get x := by
          rw [residual_get]
          exact List.mem_of_mem_head? (by simpa using hd)
        let one : Paint n C := Vector.replicate n (some d)
        have single : valid G {x} (residual G A L q) one := by
          simp [valid,one,Vector.get,no_self]
          exact mem
        have joined := merge_valid G A {x} L q one ok single
        have union : A ∪ {x} = S := by ext y; by_cases eq : y = x <;> simp [A,eq,xs]
        rw [union] at joined
        simp only [drain,pick]
        -- Outside S the two partial arrays may differ. Only their restriction to S matters.
        have agree (v) (vs : v ∈ S) : (paintOne G A L x q).get v = (merge A q one).get v := by
          rw [merge_get]
          by_cases eq : v = x
          · subst v
            simp [paintOne,A,one,Vector.get,hd]
          · have va : v ∈ A := Finset.mem_erase.mpr ⟨eq,vs⟩
            simp [paintOne,Vector.get,eq,va]
        exact ⟨fun v vs => (agree v vs).symm ▸ joined.1 v vs,fun v vs w ws adj => by
          rw [show (paintOne G (S.erase x) L x (drain G L k (S.erase x))).get v = _ from agree v vs,
              show (paintOne G (S.erase x) L x (drain G L k (S.erase x))).get w = _ from agree w ws]
          exact joined.2 v vs w ws adj⟩

end MathPapers.Combinatorics.BKWVertexPaint
