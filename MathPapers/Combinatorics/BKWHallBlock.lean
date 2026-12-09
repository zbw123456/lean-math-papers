import MathPapers.Combinatorics.BKWTightMatching

/-! Recover the minimal nonempty X of BKW's proof, without enumerating its powerset.
Contract each matched pair and select a smallest forward-reachable set. -/
namespace MathPapers.Combinatorics.BKWHallBlock

open BKWReference BKWKernel BKWTightMatching
variable {m : ℕ}

def neighbours (G : Graph m) (S : Finset (Edge m)) (X : Finset ℕ) :=
  shore G.left (S.filter fun e => G.right.get e ∈ X)

def toRight (G : Graph m) (M : Finset (Edge m)) (e : Edge m) :=
  let F := fibre G.left M e
  if h : F.Nonempty then G.right.get (F.min' h) else G.right.get e

theorem toRight_eq (G : Graph m) (M : Finset (Edge m)) (hm : matching G M) (e f : Edge m)
    (hf : f ∈ M) (hl : G.left.get f = G.left.get e) : toRight G M e = G.right.get f := by
  let F := fibre G.left M e
  have hn : F.Nonempty := ⟨f,Finset.mem_filter.mpr ⟨hf,hl⟩⟩
  have hk := Finset.mem_filter.mp (Finset.min'_mem F hn)
  have eq := hm _ hk.1 f hf (Or.inl (hk.2.trans hl.symm))
  unfold toRight
  rw [dif_pos hn,eq]

def destinations (G : Graph m) (M : Finset (Edge m)) := Vector.ofFn (toRight G M)

theorem dest_get (G : Graph m) (M : Finset (Edge m)) (e : Edge m) :
    (destinations G M).get e = toRight G M e := by simp [destinations,Vector.get]

def block (G : Graph m) (S : Finset (Edge m)) (d : Vector ℕ m) (e : Edge m) :=
  closure S G.right.get d.get (G.right.get e) S.card

theorem block_closed (G : Graph m) (S : Finset (Edge m)) (d : Vector ℕ m) (e g : Edge m)
    (hg : g ∈ S) (h : G.right.get g ∈ block G S d e) : d.get g ∈ block G S d e := by
  unfold block
  rw [← closure_closed]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,h⟩))

theorem block_subset (G : Graph m) (S : Finset (Edge m)) (d : Vector ℕ m) (e : Edge m)
    (Y : Finset ℕ) (hy : G.right.get e ∈ Y) (step : ∀ g ∈ S, G.right.get g ∈ Y → d.get g ∈ Y) :
    block G S d e ⊆ Y := by
  have bound (n) : closure S G.right.get d.get (G.right.get e) n ⊆ Y := by
    induction n with
    | zero => simpa [closure] using hy
    | succ n ih =>
      apply Finset.union_subset ih
      intro v hv
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hg
      exact step g hs (ih hi)
  exact bound _

def restrictRight (G : Graph m) (M : Finset (Edge m)) (Y : Finset ℕ) :=
  M.filter fun e => G.right.get e ∈ Y

theorem restricted_shore (G : Graph m) (M : Finset (Edge m)) (Y : Finset ℕ) (h : Y ⊆ shore G.right M) :
    shore G.right (restrictRight G M Y) = Y := by
  ext w
  constructor
  · intro hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hg).2
  · intro hw
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (h hw)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,hw⟩)

theorem matched_neighbours (G : Graph m) {S M : Finset (Edge m)} (sub : M ⊆ S) (Y : Finset ℕ) :
    shore G.left (restrictRight G M Y) ⊆ neighbours G S Y := by
  apply Finset.image_subset_image
  exact Finset.filter_subset_filter _ sub

def minimalHall (G : Graph m) (S F : Finset (Edge m)) :=
  let X := shore G.right F
  neighbours G S X = shore G.left F ∧ (neighbours G S X).card = X.card ∧
    ∀ Y ⊂ X, Y.Nonempty → Y.card < (neighbours G S Y).card

theorem block_spec (G : Graph m) (S M : Finset (Edge m)) (mc : closed G S M)
    (e : Edge m) (he : e ∈ M)
    (least : ∀ f ∈ M, (block G S (destinations G M) e).card ≤ (block G S (destinations G M) f).card) :
    let F := restrictRight G M (block G S (destinations G M) e)
    closed G S F ∧ minimalHall G S F := by
  let d := destinations G M
  let X := block G S d e
  let F := restrictRight G M X
  obtain ⟨_,sub,hm,hc⟩ := mc
  have root : G.right.get e ∈ X := closure_origin _ _ _ _ _
  have partner (g) (hg : g ∈ S) (hr : G.right.get g ∈ shore G.right M) :
      ∃ f ∈ M, G.left.get f = G.left.get g ∧ d.get g = G.right.get f := by
    obtain ⟨f,hf,hl⟩ := (cover_iff _ _ _).mp (hc g hg hr)
    exact ⟨f,hf,hl,(dest_get G M g).trans (toRight_eq G M hm g f hf hl)⟩
  have coveredX : X ⊆ shore G.right M := by
    apply block_subset _ _ _ _ _ (Finset.mem_image_of_mem _ he)
    intro g hg hr
    obtain ⟨f,hf,_,eq⟩ := partner g hg hr
    rw [eq]; exact Finset.mem_image_of_mem _ hf
  have rx : shore G.right F = X := restricted_shore G M X coveredX
  have fsub : F ⊆ M := Finset.filter_subset _ _
  have matchingF : matching G F := fun g hg f hf => hm g (fsub hg) f (fsub hf)
  have neq : neighbours G S X = shore G.left F := by
    apply Finset.Subset.antisymm _ (matched_neighbours G sub X)
    intro u hu
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨gs,gx⟩ := Finset.mem_filter.mp hg
    obtain ⟨f,hf,hl,eq⟩ := partner g gs (coveredX gx)
    have hh := block_closed G S d e g gs gx
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,eq ▸ hh⟩,hl⟩
  refine ⟨⟨⟨e,Finset.mem_filter.mpr ⟨he,root⟩⟩,fsub.trans sub,matchingF,?_⟩,?_⟩
  · intro g hg hr
    change G.right.get g ∈ shore G.right F at hr
    rw [rx] at hr
    change G.left.get g ∈ shore G.left F
    rw [← neq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,hr⟩)
  · change neighbours G S (shore G.right F) = _ ∧ _
    rw [rx]
    obtain ⟨fl,fr⟩ := shore_card G F matchingF
    refine ⟨neq,by rw [neq,fl,← fr,rx],?_⟩
    intro Y hy yn
    apply lt_of_not_ge
    intro small
    let B := restrictRight G M Y
    have bysub : B ⊆ M := Finset.filter_subset _ _
    have ry : shore G.right B = Y := restricted_shore G M Y (hy.subset.trans coveredX)
    have bm : matching G B := fun g hg f hf => hm g (bysub hg) f (bysub hf)
    obtain ⟨bl,br⟩ := shore_card G B bm
    have ny : shore G.left B = neighbours G S Y := Finset.eq_of_subset_of_card_le
      (matched_neighbours G sub Y) (by rw [bl,← br,ry]; exact small)
    obtain ⟨w,hw⟩ := yn
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp (coveredX (hy.subset hw))
    have bs : block G S d f ⊆ Y := by
      apply block_subset _ _ _ _ _ (eq ▸ hw)
      intro g hg gy
      have lh : G.left.get g ∈ neighbours G S Y :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,gy⟩)
      rw [← ny] at lh
      obtain ⟨j,hj,hl⟩ := Finset.mem_image.mp lh
      have eqj := (dest_get G M g).trans (toRight_eq G M hm g j (bysub hj) hl)
      rw [eqj]; exact (Finset.mem_filter.mp hj).2
    exact (not_lt_of_ge ((least f hf).trans (Finset.card_le_card bs))) (Finset.card_lt_card hy)

def reduceBlock (G : Graph m) (S M : Finset (Edge m)) :=
  let d := destinations G M
  match leastEdge M (fun e => (block G S d e).card) with
  | none => ∅
  | some e => restrictRight G M (block G S d e)

theorem reduceBlock_spec (G : Graph m) (S M : Finset (Edge m)) (h : closed G S M) :
    closed G S (reduceBlock G S M) ∧ minimalHall G S (reduceBlock G S M) := by
  let d := destinations G M
  have hs := leastEdge_spec M (fun e => (block G S d e).card)
  unfold reduceBlock
  dsimp only
  cases eq : leastEdge M (fun e => (block G S d e).card) with
  | none =>
    rw [eq] at hs
    exact False.elim (h.1.ne_empty hs)
  | some e =>
    rw [eq] at hs
    dsimp only [d] at eq
    simpa only [eq] using (block_spec G S M h e hs.1 hs.2)

def hallMatching (G : Graph m) (S : Finset (Edge m)) := reduceBlock G S (tightMatching G S)

theorem lemma_3_1_minimal (G : Graph m) (S : Finset (Edge m)) (ns : S.Nonempty)
    (bal : (shore G.left S).card ≤ (shore G.right S).card) :
    closed G S (hallMatching G S) ∧ minimalHall G S (hallMatching G S) :=
  reduceBlock_spec G S _ (lemma_3_1 G S ns bal)

end MathPapers.Combinatorics.BKWHallBlock
