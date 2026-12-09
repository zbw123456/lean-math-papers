import MathPapers.Combinatorics.BKWReference

/-! BKW §2, Lemma 1.1. Left vertices propose their lowest ranked edge. A collision
at a right vertex eliminates the lower of two candidates; a survivor absorbs it. -/
namespace MathPapers.Combinatorics.BKWKernel

open BKWReference

variable {m : ℕ} {α : Type*} [LinearOrder α]

def sees (G : Graph m) (r : Vector α m) (e f : Edge m) : Prop :=
  (G.left.get e = G.left.get f ∧ r.get f < r.get e) ∨
  (G.right.get e = G.right.get f ∧ r.get e < r.get f)

instance (G : Graph m) (r : Vector α m) (e f : Edge m) : Decidable (sees G r e f) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def matching (G : Graph m) (M : Finset (Edge m)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, adjacent G e f → e = f

def proposals (G : Graph m) (r : Vector α m) (S : Finset (Edge m)) := S.filter fun e =>
  ∀ f ∈ S, G.left.get f = G.left.get e → r.get e ≤ r.get f

def losers (G : Graph m) (r : Vector α m) (P : Finset (Edge m)) := P.filter fun e =>
  ∃ f ∈ P, G.right.get e = G.right.get f ∧ r.get e < r.get f

def kernel (G : Graph m) (r : Vector α m) : ℕ → Finset (Edge m) → Finset (Edge m)
  | 0, _ => ∅
  | n+1, S =>
    let P := proposals G r S
    let D := losers G r P
    if h : D.Nonempty then kernel G r n (S.erase (D.min' h)) else P

def absorbs (G : Graph m) (r : Vector α m) (S M : Finset (Edge m)) : Prop :=
  ∀ e ∈ S, e ∈ M ∨ ∃ f ∈ M, sees G r e f

theorem proposals_absorb (G : Graph m) (r : Vector α m) (S : Finset (Edge m))
    (hp : proper G Finset.univ r.get) : absorbs G r S (proposals G r S) := by
  intro e he
  let F := fibre G.left S e
  have hem : e ∈ F := Finset.mem_filter.mpr ⟨he,rfl⟩
  obtain ⟨q,hq,least⟩ := F.exists_min_image r.get ⟨e,hem⟩
  obtain ⟨qs,ql⟩ := Finset.mem_filter.mp hq
  have qp : q ∈ proposals G r S := Finset.mem_filter.mpr ⟨qs, fun f hf hl =>
    least f (Finset.mem_filter.mpr ⟨hf,hl.trans ql⟩)⟩
  rcases (least e hem).lt_or_eq with lt | eq
  · exact Or.inr ⟨q,qp,Or.inl ⟨ql.symm,lt⟩⟩
  · exact Or.inl (hp q (by simp) e (by simp) (Or.inl ql) eq ▸ qp)

theorem proposals_matching (G : Graph m) (r : Vector α m) (S : Finset (Edge m))
    (hp : proper G Finset.univ r.get) (h : ¬ (losers G r (proposals G r S)).Nonempty) :
    matching G (proposals G r S) := by
  intro e he f hf ha
  have pe := Finset.mem_filter.mp he
  have pf := Finset.mem_filter.mp hf
  apply hp e (by simp) f (by simp) ha
  rcases ha with hl | hr
  · exact le_antisymm (pe.2 _ pf.1 hl.symm) (pf.2 _ pe.1 hl)
  · rcases lt_trichotomy (r.get e) (r.get f) with lt | eq | gt
    · exact False.elim (h ⟨e,Finset.mem_filter.mpr ⟨he,f,hf,hr,lt⟩⟩)
    · exact eq
    · exact False.elim (h ⟨f,Finset.mem_filter.mpr ⟨hf,e,he,hr.symm,gt⟩⟩)

theorem restore_loser (G : Graph m) (r : Vector α m) {S M : Finset (Edge m)} {q : Edge m}
    (hq : q ∈ losers G r (proposals G r S)) (hm : M ⊆ S.erase q)
    (h : absorbs G r (S.erase q) M) : absorbs G r S M := by
  obtain ⟨_,p,hp,hr,hlt⟩ := Finset.mem_filter.mp hq
  obtain ⟨ps,pleast⟩ := Finset.mem_filter.mp hp
  have hne : p ≠ q := fun eq => (ne_of_lt hlt) (congrArg r.get eq.symm)
  intro e he
  by_cases eq : e = q
  · subst e
    right
    rcases h p (Finset.mem_erase.mpr ⟨hne,ps⟩) with pm | ⟨f,hf,hl | hw⟩
    · exact ⟨p,pm,Or.inr ⟨hr,hlt⟩⟩
    · exact False.elim ((not_lt_of_ge (pleast f (Finset.mem_of_mem_erase (hm hf)) hl.1.symm)) hl.2)
    · exact ⟨f,hf,Or.inr ⟨hr.trans hw.1,hlt.trans hw.2⟩⟩
  · exact h e (Finset.mem_erase.mpr ⟨eq,he⟩)

theorem kernel_spec (G : Graph m) (r : Vector α m) (hp : proper G Finset.univ r.get)
    (n : ℕ) (S : Finset (Edge m)) (hn : S.card ≤ n) :
    let M := kernel G r n S
    M ⊆ S ∧ matching G M ∧ absorbs G r S M := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this,kernel,matching,absorbs]
  | succ n ih =>
    rw [kernel]
    dsimp only
    split
    next hd =>
      let q := (losers G r (proposals G r S)).min' hd
      have hq : q ∈ losers G r (proposals G r S) := Finset.min'_mem _ _
      have qs : q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hn' : (S.erase q).card ≤ n := by rw [Finset.card_erase_of_mem qs]; omega
      obtain ⟨sub,hm,ha⟩ := ih (S.erase q) hn'
      exact ⟨sub.trans (Finset.erase_subset _ _),hm,restore_loser G r hq sub ha⟩
    next hd => exact ⟨Finset.filter_subset _ _,proposals_matching G r S hp hd,proposals_absorb G r S hp⟩

def outgoing (G : Graph m) (r : Vector α m) (S : Finset (Edge m)) (e : Edge m) :=
  S.filter (sees G r e)

theorem outgoing_card (G : Graph m) (r : Table m) (hp : proper G Finset.univ r.get)
    (S : Finset (Edge m)) (e : Edge m) : (outgoing G r S e).card ≤ 2 := by
  let N := outgoing G r S e
  have inj : Set.InjOn r.get (N : Set (Edge m)) := by
    intro f hf g hg eq
    apply hp f (by simp) g (by simp) _ eq
    rcases (Finset.mem_filter.mp hf).2 with h | h <;> rcases (Finset.mem_filter.mp hg).2 with k | k
    · exact Or.inl (h.1.symm.trans k.1)
    · exact False.elim ((not_lt_of_ge (le_of_lt (eq ▸ h.2))) k.2)
    · exact False.elim ((not_lt_of_ge (le_of_lt (eq ▸ h.2))) k.2)
    · exact Or.inr (h.1.symm.trans k.1)
  have sub : N.image r.get ⊆ (Finset.univ : Finset Rank).erase (r.get e) := by
    intro c hc
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_erase.mpr
    exact ⟨((Finset.mem_filter.mp hf).2).elim (fun h => ne_of_lt h.2) (fun h => ne_of_gt h.2),
      Finset.mem_univ _⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem (Finset.mem_univ _)] at bound
  simpa [N] using bound

end MathPapers.Combinatorics.BKWKernel
