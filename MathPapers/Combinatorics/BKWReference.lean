import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! Reference three-edge-colouring for the regular case of BKW, §2.
An edge insertion swaps two ranks on an alternating path in a bipartite graph. -/
namespace MathPapers.Combinatorics.BKWReference

abbrev Edge (m : ℕ) := Fin m
abbrev Rank := Fin 3
abbrev Table (m : ℕ) := Vector Rank m
abbrev Vertex := Sum ℕ ℕ

/-- Each row is an edge, so parallel edges have independent identities. -/
structure Graph (m : ℕ) where
  left : Vector ℕ m
  right : Vector ℕ m
  deriving Repr

variable {m : ℕ}

def adjacent (G : Graph m) (e f : Edge m) : Prop :=
  G.left.get e = G.left.get f ∨ G.right.get e = G.right.get f

instance (G : Graph m) (e f : Edge m) : Decidable (adjacent G e f) :=
  inferInstanceAs (Decidable (_ ∨ _))

def proper (G : Graph m) (S : Finset (Edge m)) (r : Edge m → α) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, adjacent G e f → r e = r f → e = f

def fibre (side : Vector ℕ m) (S : Finset (Edge m)) (e : Edge m) :=
  S.filter fun f => side.get f = side.get e

def subcubic (G : Graph m) : Prop :=
  ∀ e, (fibre G.left Finset.univ e).card ≤ 3 ∧ (fibre G.right Finset.univ e).card ≤ 3

def firstOr {α : Type*} [LinearOrder α] (s : Finset α) (fallback : α) : α :=
  if h : s.Nonempty then s.min' h else fallback

theorem firstOr_mem {α : Type*} [LinearOrder α] {s : Finset α} (h : s.Nonempty) (a : α) :
    firstOr s a ∈ s := by simpa [firstOr, h] using s.min'_mem h

def missing (side : Vector ℕ m) (S : Finset (Edge m)) (r : Table m) (e : Edge m) : Rank :=
  firstOr (Finset.univ \ (fibre side S e).image r.get) 0

theorem missing_spec (side : Vector ℕ m) (S : Finset (Edge m)) (r : Table m) (e : Edge m)
    (he : e ∉ S) (hd : (fibre side Finset.univ e).card ≤ 3) :
    ∀ q ∈ S, side.get q = side.get e → r.get q ≠ missing side S r e := by
  have hs : fibre side S e ⊂ fibre side Finset.univ e := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro q hq; simpa [fibre] using (Finset.mem_filter.mp hq).2
    · intro h
      have : e ∈ fibre side Finset.univ e := by simp [fibre]
      rw [← h] at this
      exact he (Finset.mem_filter.mp this).1
  have hk := Finset.card_lt_card hs
  have hi := Finset.card_image_le (s := fibre side S e) (f := r.get)
  have hc : ((fibre side S e).image r.get).card < (Finset.univ : Finset Rank).card := by
    simpa using (show ((fibre side S e).image r.get).card < 3 by omega)
  have hn := firstOr_mem (Finset.sdiff_nonempty_of_card_lt_card hc) (0 : Rank)
  intro q hq hside h
  apply (Finset.mem_sdiff.mp hn).2
  change missing side S r e ∈ _
  rw [← h]
  exact Finset.mem_image_of_mem r.get (Finset.mem_filter.mpr ⟨hq,hside⟩)

/-- The two ranks orient the alternating component in opposite directions. -/
def tailV (G : Graph m) (r : Table m) (b : Rank) (f : Edge m) : Vertex :=
  if r.get f = b then .inl (G.left.get f) else .inr (G.right.get f)

def headV (G : Graph m) (r : Table m) (b : Rank) (f : Edge m) : Vertex :=
  if r.get f = b then .inr (G.right.get f) else .inl (G.left.get f)

def grow {E V : Type*} [DecidableEq V] (arcs : Finset E) (src dst : E → V) (X : Finset V) :=
  X ∪ (arcs.filter fun f => src f ∈ X).image dst

def closure {E V : Type*} [DecidableEq V] (arcs : Finset E) (src dst : E → V) (x : V) :
    ℕ → Finset V
  | 0 => {x}
  | n+1 => grow arcs src dst (closure arcs src dst x n)

/-- After at most one round per arc, no new vertex can be reached. -/
theorem closure_closed {E V : Type*} [DecidableEq V] (A : Finset E) (s d : E → V) (x : V) :
    grow A s d (closure A s d x A.card) = closure A s d x A.card := by
  let X := closure A s d x
  have sub (n) : X n ⊆ X (n+1) := Finset.subset_union_left
  have bound (n) : X n ⊆ insert x (A.image d) := by
    induction n with
    | zero => simp [X, closure]
    | succ n ih =>
      apply Finset.union_subset ih
      intro v hv
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_filter.mp he).1)
  have inc (n) (hn : X (n+1) ≠ X n) : n+2 ≤ (X (n+1)).card := by
    induction n with
    | zero =>
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub 0, Ne.symm hn⟩)
      simpa [X, closure] using h
    | succ n ih =>
      have prev : X (n+1) ≠ X n := by
        intro he; exact hn (congrArg (grow A s d) he)
      have := ih prev
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub (n+1), Ne.symm hn⟩)
      omega
  by_contra h
  have := inc A.card h
  have := Finset.card_le_card (bound (A.card+1))
  have := Finset.card_insert_le x (A.image d)
  have := Finset.card_image_le (s := A) (f := d)
  omega

theorem closure_origin {E V : Type*} [DecidableEq V] (A : Finset E) (s d : E → V) (x : V) (n) :
    x ∈ closure A s d x n := by
  induction n with
  | zero => simp [closure]
  | succ n ih => exact Finset.mem_union_left _ ih

theorem closure_origin_or_step {E V : Type*} [DecidableEq V] (A : Finset E) (s d : E → V)
    (x v : V) (n) (h : v ∈ closure A s d x n) :
    v = x ∨ ∃ e ∈ A, d e = v ∧ s e ∈ closure A s d x n := by
  induction n with
  | zero => exact Or.inl (Finset.mem_singleton.mp h)
  | succ n ih =>
    rcases Finset.mem_union.mp h with old | new
    · rcases ih old with eq | ⟨e,he,hd,hs⟩
      · exact Or.inl eq
      · exact Or.inr ⟨e,he,hd,Finset.mem_union_left _ hs⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp new
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp he
      exact Or.inr ⟨e,ha,rfl,Finset.mem_union_left _ hs⟩


theorem closure_arc_iff {E V : Type*} [DecidableEq V] (A : Finset E) (s d : E → V) (x : V)
    (hi : ∀ i ∈ A, ∀ j ∈ A, d i = d j → i = j) (hx : ∀ i ∈ A, d i ≠ x)
    {e : E} (he : e ∈ A) :
    s e ∈ closure A s d x A.card ↔ d e ∈ closure A s d x A.card := by
  constructor
  · intro h
    rw [← closure_closed A s d x]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨he,h⟩))
  · intro h
    rcases closure_origin_or_step A s d x _ _ h with eq | ⟨f,hf,eq,hs⟩
    · exact False.elim (hx e he eq)
    · simpa [hi f hf e he eq] using hs

def arcs (S : Finset (Edge m)) (r : Table m) (a b : Rank) :=
  S.filter fun f => r.get f = a ∨ r.get f = b

def component (G : Graph m) (S : Finset (Edge m)) (r : Table m) (e : Edge m) (a b : Rank) :=
  let A := arcs S r a b
  closure A (tailV G r b) (headV G r b) (.inl (G.left.get e)) A.card

theorem component_spec (G : Graph m) (S : Finset (Edge m)) (r : Table m) (e : Edge m)
    (hp : proper G S r.get) (a b : Rank)
    (ha : ∀ f ∈ S, G.left.get f = G.left.get e → r.get f ≠ a)
    (hb : ∀ f ∈ S, G.right.get f = G.right.get e → r.get f ≠ b) :
    let X := component G S r e a b
    (.inl (G.left.get e) : Vertex) ∈ X ∧ (.inr (G.right.get e) : Vertex) ∉ X ∧
    ∀ f ∈ arcs S r a b, (.inl (G.left.get f) : Vertex) ∈ X ↔ (.inr (G.right.get f) : Vertex) ∈ X := by
  let A := arcs S r a b
  have data {f} (h : f ∈ A) := (Finset.mem_filter.mp h)
  have noLeft (f) (hf : f ∈ A) : headV G r b f ≠ .inl (G.left.get e) := by
    rcases data hf with ⟨hs,hr⟩
    by_cases h : r.get f = b
    · simp [headV,h]
    · simpa [headV,h] using (fun he => ha f hs he (hr.resolve_right h))
  have noRight (f) (hf : f ∈ A) : headV G r b f ≠ .inr (G.right.get e) := by
    by_cases h : r.get f = b
    · simpa [headV,h] using (fun he => hb f (data hf).1 he h)
    · simp [headV,h]
  have inj (f) (hf : f ∈ A) (g) (hg : g ∈ A) (h : headV G r b f = headV G r b g) : f = g := by
    by_cases fb : r.get f = b <;> by_cases gb : r.get g = b <;> simp [headV,fb,gb] at h
    · exact hp f (data hf).1 g (data hg).1 (Or.inr h) (fb.trans gb.symm)
    · exact hp f (data hf).1 g (data hg).1 (Or.inl h)
        (((data hf).2.resolve_right fb).trans ((data hg).2.resolve_right gb).symm)
  refine ⟨closure_origin _ _ _ _ _, ?_, ?_⟩
  · intro h
    rcases closure_origin_or_step A _ _ _ _ _ h with h | ⟨f,hf,h,_⟩
    · cases h
    · exact noRight f hf h
  · intro f hf
    have hh := closure_arc_iff A (tailV G r b) _ _ inj noLeft hf
    by_cases h : r.get f = b
    · simpa [component,A,tailV,headV,h] using hh
    · simpa [component,A,tailV,headV,h] using hh.symm

def flipAt (X : Finset Vertex) (v : Vertex) (a b : Rank) : Rank ≃ Rank :=
  if v ∈ X then Equiv.swap a b else Equiv.refl Rank

def extend (G : Graph m) (S : Finset (Edge m)) (r : Table m) (e : Edge m) : Table m :=
  let a := missing G.left S r e
  let b := missing G.right S r e
  let X := component G S r e a b
  Vector.ofFn fun f => if f = e then b else flipAt X (.inl (G.left.get f)) a b (r.get f)

theorem table_get (f : Fin m → Rank) (i : Fin m) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem extend_proper (G : Graph m) (hd : subcubic G) (S : Finset (Edge m)) (r : Table m)
    (e : Edge m) (he : e ∉ S) (hp : proper G S r.get) :
    proper G (insert e S) (extend G S r e).get := by
  let a := missing G.left S r e
  let b := missing G.right S r e
  let X := component G S r e a b
  have ha := missing_spec G.left S r e he (hd e).1
  have hb := missing_spec G.right S r e he (hd e).2
  obtain ⟨hstart,hend,harc⟩ := component_spec G S r e hp a b ha hb
  let t := extend G S r e
  have fresh : t.get e = b := by simp [t,extend,table_get,b]
  have left (f) (hf : f ∈ S) : t.get f = flipAt X (.inl (G.left.get f)) a b (r.get f) := by
    have h : f ≠ e := fun eq => he (eq ▸ hf)
    simp [t,extend,table_get,h,X,a,b]
  have right (f) (hf : f ∈ S) : t.get f = flipAt X (.inr (G.right.get f)) a b (r.get f) := by
    rw [left f hf]
    by_cases hr : r.get f = a ∨ r.get f = b
    · have h := harc f (Finset.mem_filter.mpr ⟨hf,hr⟩)
      by_cases hl : (Sum.inl (G.left.get f) : Vertex) ∈ X
      · simp [flipAt,hl,show (Sum.inr (G.right.get f) : Vertex) ∈ X from h.mp hl]
      · simp [flipAt,hl,show (Sum.inr (G.right.get f) : Vertex) ∉ X from hl ∘ h.mpr]
    · obtain ⟨fa,fb⟩ := not_or.mp hr
      simp only [flipAt]; split <;> split <;> simp [Equiv.swap_apply_of_ne_of_ne fa fb]
  have avoids (f) (hf : f ∈ S) (adj : adjacent G f e) : t.get f ≠ b := by
    rcases adj with h | h
    · rw [left f hf,h]; simp only [flipAt,if_pos (show _ ∈ X from hstart)]
      intro eq; apply ha f hf h
      exact (Equiv.swap a b).injective (eq.trans (Equiv.swap_apply_left a b).symm)
    · simpa [right f hf,h,flipAt,show _ ∉ X from hend] using hb f hf h
  intro f hf g hg hadj eq
  change t.get f = t.get g at eq
  rcases Finset.mem_insert.mp hf with rfl | oldf
  · rcases Finset.mem_insert.mp hg with rfl | hg
    · rfl
    · exact False.elim (avoids g hg (hadj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
        (eq.symm.trans fresh))
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact False.elim (avoids f oldf hadj (eq.trans fresh))
  apply hp f oldf g hg hadj
  rcases hadj with h | h
  · rw [left f oldf,left g hg,h] at eq
    exact (flipAt X (.inl (G.left.get g)) a b).injective eq
  · rw [right f oldf,right g hg,h] at eq
    exact (flipAt X (.inr (G.right.get g)) a b).injective eq

def build (G : Graph m) : List (Edge m) → Finset (Edge m) × Table m
  | [] => (∅, Vector.replicate m 0)
  | e :: es =>
    let (S,r) := build G es
    (insert e S, extend G S r e)

theorem build_spec (G : Graph m) (hd : subcubic G) (es : List (Edge m)) (hn : es.Nodup) :
    (build G es).1 = es.toFinset ∧ proper G es.toFinset (build G es).2.get := by
  induction es with
  | nil => simp [build,proper]
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.nodup_cons.mp hn
    obtain ⟨hset,hp⟩ := ih hs
    simpa [build,hset] using extend_proper G hd es.toFinset (build G es).2 e (by simpa using he) hp

def reference (G : Graph m) : Table m := (build G (List.finRange m)).2

theorem reference_proper (G : Graph m) (hd : subcubic G) :
    proper G Finset.univ (reference G).get := by
  have h := (build_spec G hd (List.finRange m) (List.nodup_finRange m)).2
  have eq : (List.finRange m).toFinset = Finset.univ := by ext; simp
  simpa [reference,eq] using h

end MathPapers.Combinatorics.BKWReference
