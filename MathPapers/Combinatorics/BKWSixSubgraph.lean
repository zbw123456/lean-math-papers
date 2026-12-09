import MathPapers.Combinatorics.BKWSixRemainder
import MathPapers.Combinatorics.BKWTuttePorts

/-! Maximal spanning bipartite subgraph of degree at most two. The first
pass is confined to the two-factor; the second pass considers all edges. -/
namespace MathPapers.Combinatorics.BKWSixSubgraph
open BKWCut BKWTotalColoring BKWVertexGraph BKWSixRemainder BKWRegularize
variable {n m : ℕ}

abbrev Edges (m : ℕ) := Finset (Fin m)

def edgesAt (G : Multi n m) (S : Edges m) (v) := S.filter (incident G v)

def degree (G : Multi n m) (S : Edges m) (v) := (edgesAt G S v).card

theorem degree_mono (G : Multi n m) {S T : Edges m} (h : S ⊆ T) (v) : degree G S v ≤ degree G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem degree_insert (G : Multi n m) {S : Edges m} {e} (miss : e ∉ S) (v) :
    degree G (insert e S) v = degree G S v + if incident G v e then 1 else 0 := by
  by_cases h : incident G v e <;> simp [degree,edgesAt,Finset.filter_insert,h,miss]

theorem spare (G : Multi n m) {S T : Edges m} (st : S ⊆ T) {e} (et : e ∈ T) (es : e ∉ S) {v}
    (inc : incident G v e) (two : degree G T v ≤ 2) : degree G S v < 2 := by
  have le := degree_mono G (Finset.insert_subset et st) v
  rw [degree_insert G es,if_pos inc] at le
  omega

def sides (G : Multi n m) (S : Edges m) (b : Fin n → Bool) :=
  ∀ e ∈ S, b (G.first.get e) ≠ b (G.second.get e)

def admissible (G : Multi n m) (S : Edges m) :=
  (∀ v, degree G S v ≤ 2) ∧ ∃ b, sides G S b

theorem hereditary (G : Multi n m) {S T : Edges m} (sub : S ⊆ T) (h : admissible G T) : admissible G S :=
  ⟨fun v => (degree_mono G sub v).trans (h.1 v),by obtain ⟨b,hb⟩ := h.2; exact ⟨b,fun e he => hb e (sub he)⟩⟩

def exclude (S : Edges m) := Vector.ofFn fun e => decide (e ∉ S)

theorem included (S : Edges m) (e) : (exclude S).get e = false ↔ e ∈ S := by simp [exclude,row_get]

def computedSide (G : Multi n m) (S : Edges m) := (partition (remaining G (exclude S))).get

theorem computedSide_correct (G : Multi n m) (S : Edges m) (bp : ∃ b, sides G S b) :
    sides G S (computedSide G S) := by
  obtain ⟨b,hb⟩ := bp
  let F := exclude S
  let H := remaining G F
  have bip : twoColor H Finset.univ b := by
    rintro x _ y _ ⟨i,adj⟩
    have mem := (included S _).mp (is_remaining F i)
    have ne : b (H.first.get i) ≠ b (H.second.get i) := by
      simpa only [H,remaining,row_get,Function.comp_apply] using hb _ mem
    rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    · exact ne.symm
  have sep := partition_correct H ⟨b,bip⟩
  intro e he
  let i := index F e ((included S e).mpr he)
  have := sep i (by simp [Vector.get])
  simpa only [computedSide,H,remaining,row_get,Function.comp_apply,i,row_index] using this

def test (G : Multi n m) (S : Edges m) : Bool :=
  decide (∀ v, degree G S v ≤ 2) && decide (∀ e ∈ S, computedSide G S (G.first.get e) ≠ computedSide G S (G.second.get e))

theorem test_spec (G : Multi n m) (S : Edges m) : test G S = true ↔ admissible G S := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,_,h.2⟩,fun h => ⟨h.1,computedSide_correct G S h.2⟩⟩

def grow (G : Multi n m) : List (Fin m) → Edges m → Edges m
  | [],S => S
  | e::es,S => grow G es (if test G (insert e S) then insert e S else S)

theorem grow_spec (G : Multi n m) (xs : List (Fin m)) (S) (h : admissible G S) :
    let R := grow G xs S
    S ⊆ R ∧ R ⊆ S ∪ xs.toFinset ∧ admissible G R ∧ ∀ e ∈ xs, e ∉ R → ¬admissible G (insert e R) := by
  induction xs generalizing S with
  | nil => simp [grow,h]
  | cons e xs ih =>
    simp only [grow,List.toFinset_cons,List.mem_cons]
    split <;> rename_i pass
    · obtain ⟨lo,hi,ok,maxi⟩ := ih _ ((test_spec ..).mp pass)
      refine ⟨(Finset.subset_insert ..).trans lo,?_,ok,?_⟩
      · intro f hf; have := hi hf; simpa [or_left_comm,or_assoc] using this
      · rintro f (rfl | hf) miss
        · exact False.elim (miss (lo (Finset.mem_insert_self ..)))
        · exact maxi f hf miss
    · obtain ⟨lo,hi,ok,maxi⟩ := ih S h
      refine ⟨lo,hi.trans (Finset.union_subset_union_right (Finset.subset_insert ..)),ok,?_⟩
      rintro f (rfl | hf) miss
      · intro large
        exact pass ((test_spec ..).mpr (hereditary G (Finset.insert_subset_insert _ lo) large))
      · exact maxi f hf miss

def useful (G : Multi n m) (S : Edges m) :=
  (∀ v, 1 ≤ degree G S v) ∧ ∀ e ∈ S, 2 ≤ degree G S (G.first.get e) ∨ 2 ≤ degree G S (G.second.get e)

theorem useful_mono (G : Multi n m) {S T : Edges m} (st : S ⊆ T) (h : useful G S) : useful G T := by
  refine ⟨fun v => (h.1 v).trans (degree_mono G st v),?_⟩
  intro e he
  by_cases es : e ∈ S
  · exact (h.2 e es).imp (fun a => a.trans (degree_mono G st _)) (fun a => a.trans (degree_mono G st _))
  · left
    have le := degree_mono G (Finset.insert_subset he st) (G.first.get e)
    rw [degree_insert G es] at le
    simp [incident] at le
    have := h.1 (G.first.get e)
    omega

def closed (G : Multi n m) (S : Edges m) (K : Finset (Fin n)) :=
  ∀ e ∈ S, G.first.get e ∈ K ↔ G.second.get e ∈ K

theorem reorient (G : Multi n m) {S : Edges m} {b} (hb : sides G S b) {K} (hk : closed G S K)
    {x y} (hx : x ∈ K) (hy : y ∉ K) : ∃ c, sides G S c ∧ c x ≠ c y := by
  by_cases eq : b x = b y
  · let c := fun z => if z ∈ K then !b z else b z
    refine ⟨c,?_,by simp [c,hx,hy,eq]⟩
    intro e he
    have iff := hk e he
    by_cases h : G.first.get e ∈ K <;> simp [c,h,← iff,hb e he]
  · exact ⟨b,hb,eq⟩

theorem add_edge (G : Multi n m) {S : Edges m} (ok : admissible G S) {e} (miss : e ∉ S)
    (room : ∀ v, incident G v e → degree G S v < 2)
    (bip : ∃ c, sides G S c ∧ c (G.first.get e) ≠ c (G.second.get e)) : admissible G (insert e S) := by
  refine ⟨fun v => ?_,?_⟩
  · rw [degree_insert G miss]
    split <;> rename_i inc
    · have := room v inc; omega
    · simpa using ok.1 v
  · obtain ⟨c,hc,diff⟩ := bip
    exact ⟨c,fun a ha => (Finset.mem_insert.mp ha).elim (fun eq => eq ▸ diff) (hc a)⟩

theorem missing_incidence (G : Multi n m) {S T : Edges m} {x} (lt : degree G S x < degree G T x) :
    ∃ e ∈ T, e ∉ S ∧ incident G x e := by
  by_contra! h
  have sub : edgesAt G T x ⊆ edgesAt G S x := by
    intro e he
    obtain ⟨et,inc⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Classical.byContradiction (fun miss => h e et miss inc),inc⟩
  exact (Nat.not_le_of_lt lt) (Finset.card_le_card sub)

theorem one_edge (G : Multi n m) {S : Edges m} {x} (one : degree G S x ≤ 1) {e f}
    (es : e ∈ S) (fs : f ∈ S) (xe : incident G x e) (xf : incident G x f) : e = f :=
  Finset.card_le_one_iff.mp one (Finset.mem_filter.mpr ⟨es,xe⟩) (Finset.mem_filter.mpr ⟨fs,xf⟩)

theorem maximal_on_factor (G : Multi n m) {S T : Edges m} (st : S ⊆ T) (two : ∀ v, degree G T v = 2)
    (ok : admissible G S) (maxi : ∀ e ∈ T, e ∉ S → ¬admissible G (insert e S)) : useful G S := by
  obtain ⟨b,hb⟩ := ok.2
  have blocked {e} (inT : e ∈ T) (out : e ∉ S) {K} (cl : closed G S K)
      (hits : G.first.get e ∈ K ∨ G.second.get e ∈ K)
      (inside : G.first.get e ∈ K → G.second.get e ∈ K → b (G.first.get e) ≠ b (G.second.get e)) : False := by
    apply maxi e inT out
    apply add_edge G ok out (fun v inc => spare G st inT out inc (two v).le)
    by_cases x : G.first.get e ∈ K
    · by_cases y : G.second.get e ∈ K
      · exact ⟨b,hb,inside x y⟩
      · exact reorient G hb cl x y
    · obtain ⟨c,hc,diff⟩ := reorient G hb cl (hits.resolve_left x) x
      exact ⟨c,hc,diff.symm⟩
  constructor
  · intro x
    by_contra! none
    obtain ⟨e,et,es,inc⟩ := missing_incidence G (S := S) (T := T) (x := x) (by rw [two]; omega)
    have empty : edgesAt G S x = ∅ := Finset.card_eq_zero.mp (by change degree G S x = 0; omega)
    have no (f) (hf : f ∈ S) (hi : incident G x f) : False := by
      have mem : f ∈ edgesAt G S x := Finset.mem_filter.mpr ⟨hf,hi⟩
      simp [empty] at mem
    apply blocked et es (K := {x})
    · intro f hf
      simp only [Finset.mem_singleton]
      exact ⟨fun h => False.elim (no f hf (Or.inl h.symm)),fun h => False.elim (no f hf (Or.inr h.symm))⟩
    · simpa [eq_comm] using inc
    · intro l r; exact False.elim (G.distinct e ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm))
  · intro f fs
    by_contra! low
    let x := G.first.get f
    let y := G.second.get f
    let K : Finset (Fin n) := {x,y}
    obtain ⟨e,et,es,xe⟩ := missing_incidence G (S := S) (T := T) (x := x) (by rw [two]; change degree G S (G.first.get f) < 2; exact low.1)
    have both : x ∈ K ∧ y ∈ K := by simp [K]
    have same {z a} (sz : z ∈ K) (as : a ∈ S) (inc : incident G z a) : a = f := by
      rcases Finset.mem_insert.mp sz with rfl | sz
      · exact one_edge G (by omega : degree G S (G.first.get f) ≤ 1) as fs inc (Or.inl rfl)
      · obtain rfl := Finset.mem_singleton.mp sz
        exact one_edge G (by omega : degree G S (G.second.get f) ≤ 1) as fs inc (Or.inr rfl)
    apply blocked et es (K := K)
    · intro a ha
      exact ⟨fun h => (same h ha (Or.inl rfl)) ▸ both.2,fun h => (same h ha (Or.inr rfl)) ▸ both.1⟩
    · exact xe.elim (fun h => Or.inl (h ▸ both.1)) (fun h => Or.inr (h ▸ both.1))
    · intro hu hv
      have ne := G.distinct e
      have diff := hb f fs
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at ne ⊢ <;>
        first | exact False.elim (ne rfl) | exact diff | exact diff.symm

def subgraph (G : Multi n m) (T : Vector Bool m) : Edges m :=
  grow G (List.finRange m) (grow G ((List.finRange m).filter T.get) ∅)

theorem subgraph_correct (G : Multi n m) (T : Vector Bool m) (fac : BKWTuttePorts.factor G T) :
    let F := subgraph G T
    admissible G F ∧ useful G F ∧ ∀ e ∉ F, ¬admissible G (insert e F) := by
  let xs := (List.finRange m).filter T.get
  let S := grow G xs ∅
  have empty : admissible G ∅ := ⟨by simp [degree,edgesAt],fun _ => false,by simp [sides]⟩
  obtain ⟨_,hi,ok,maxi⟩ := grow_spec G xs ∅ empty
  have deg (v) : degree G xs.toFinset v = (part G T true v).card := by
    unfold degree
    congr 1
    ext e
    simp [edgesAt,part,star,xs,and_comm]
  have good : useful G S := maximal_on_factor G (by simpa using hi)
    (fun v => (deg v).trans (fac v)) ok (fun e he => maxi e (List.mem_toFinset.mp he))
  obtain ⟨le,_,ad,ma⟩ := grow_spec G (List.finRange m) S ok
  exact ⟨ad,useful_mono G le good,fun e => ma e (List.mem_finRange e)⟩

end MathPapers.Combinatorics.BKWSixSubgraph
