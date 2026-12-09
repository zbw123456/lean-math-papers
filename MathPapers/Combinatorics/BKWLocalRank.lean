import MathPapers.Combinatorics.BKWHallBlock

/-! BKW Theorem 3, pp. 188–189: remove a closed matching and give it an
extreme rank. Reversing both shores and the sign realises the lower extreme. -/
namespace MathPapers.Combinatorics.BKWLocalRank

open BKWReference BKWKernel BKWTightMatching BKWHallBlock
variable {m : ℕ}

def demand (G : Graph m) (S : Finset (Edge m)) (e : Edge m) :=
  max (fibre G.left S e).card (fibre G.right S e).card

def good (G : Graph m) (S : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ) :=
  (∀ e, -(n : ℤ) ≤ r.get e ∧ r.get e ≤ n) ∧ proper G S r.get ∧
  ∀ e ∈ S, (outgoing G r S e).card < demand G S e

def transpose (G : Graph m) : Graph m := ⟨G.right,G.left⟩

def negate (r : Vector ℤ m) := Vector.ofFn fun e => -r.get e

theorem negate_get (r : Vector ℤ m) (e : Edge m) : (negate r).get e = -r.get e := by
  simp [negate,Vector.get]

theorem untranspose (G : Graph m) (S : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ)
    (h : good (transpose G) S r n) : good G S (negate r) n := by
  obtain ⟨hb,hp,hc⟩ := h
  refine ⟨fun e => ?_,?_,?_⟩
  · rw [negate_get]; obtain ⟨_,_⟩ := hb e; omega
  · intro e he f hf ha eq
    rw [negate_get,negate_get,neg_inj] at eq
    exact hp e he f hf ha.symm eq
  · intro e he
    have eq : outgoing G (negate r) S e = outgoing (transpose G) r S e := by
      ext f; simp [outgoing,sees,transpose,negate_get,or_comm]
    rw [eq]
    simpa [demand,transpose,max_comm] using hc e he

def highest (M : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ) :=
  Vector.ofFn fun e => if e ∈ M then (n : ℤ)+1 else r.get e

theorem highest_get (M : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ) (e : Edge m) :
    (highest M r n).get e = if e ∈ M then (n : ℤ)+1 else r.get e := by
  simp [highest,Vector.get]

theorem fibre_reduces (side : Vector ℕ m) (S M : Finset (Edge m)) (e : Edge m)
    (sub : M ⊆ S) (hit : covers side M e) :
    (fibre side (S \ M) e).card < (fibre side S e).card := by
  obtain ⟨g,gm,eq⟩ := (cover_iff _ _ _).mp hit
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset_filter _ Finset.sdiff_subset,fun h => ?_⟩
  have hh : g ∈ fibre side S e := Finset.mem_filter.mpr ⟨sub gm,eq⟩
  rw [← h] at hh
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).2 gm

theorem demand_mono (G : Graph m) {T S : Finset (Edge m)} (h : T ⊆ S) (e : Edge m) :
    demand G T e ≤ demand G S e :=
  max_le_max (Finset.card_le_card (Finset.filter_subset_filter _ h))
    (Finset.card_le_card (Finset.filter_subset_filter _ h))

theorem highest_good (G : Graph m) (S M : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ)
    (mc : closed G S M) (h : good G (S \ M) r n) : good G S (highest M r n) (n+1) := by
  obtain ⟨_,sub,hm,hclosed⟩ := mc
  obtain ⟨hb,hp,hc⟩ := h
  let v := highest M r n
  have atM (e) (he : e ∈ M) : v.get e = (n : ℤ)+1 := by simp [v,highest_get,he]
  have atRest (e) (he : e ∉ M) : v.get e = r.get e := by simp [v,highest_get,he]
  refine ⟨fun e => ?_,?_,?_⟩
  · obtain ⟨_,_⟩ := hb e; rw [highest_get]; split <;> omega
  · intro e he f hf adj eq
    change v.get e = v.get f at eq
    by_cases em : e ∈ M <;> by_cases fm : f ∈ M
    · exact hm e em f fm adj
    · rw [atM _ em,atRest _ fm] at eq; have := (hb f).2; omega
    · rw [atRest _ em,atM _ fm] at eq; have := (hb e).2; omega
    · exact hp e (Finset.mem_sdiff.mpr ⟨he,em⟩) f (Finset.mem_sdiff.mpr ⟨hf,fm⟩)
        adj ((atRest e em).symm.trans (eq.trans (atRest f fm)))
  · intro e he
    change (outgoing G v S e).card < _
    by_cases em : e ∈ M
    · have hsub : outgoing G v S e ⊆ (fibre G.left S e).erase e := by
        intro f hf
        obtain ⟨fs,hl | hr⟩ := Finset.mem_filter.mp hf
        · exact Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt hl.2) (congrArg v.get eq),
            Finset.mem_filter.mpr ⟨fs,hl.1.symm⟩⟩
        · have lt := hr.2
          rw [atM _ em] at lt
          by_cases fm : f ∈ M
          · rw [atM _ fm] at lt; omega
          · rw [atRest _ fm] at lt; have := (hb f).2; omega
      exact lt_of_lt_of_le ((Finset.card_le_card hsub).trans_lt
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨he,rfl⟩))) (le_max_left _ _)
    · let A := outgoing G v S e
      let B := outgoing G r (S \ M) e
      have old := hc e (Finset.mem_sdiff.mpr ⟨he,em⟩)
      change B.card < _ at old
      have rest : A \ M ⊆ B := by
        intro f hf
        obtain ⟨ha,fm⟩ := Finset.mem_sdiff.mp hf
        obtain ⟨fs,hs⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_sdiff.mpr ⟨fs,fm⟩,by
          change sees G v e f at hs
          simpa only [sees,atRest _ em,atRest _ fm] using hs⟩
      have rightSide (f) (hf : f ∈ A ∩ M) : G.right.get e = G.right.get f := by
        obtain ⟨ha,fm⟩ := Finset.mem_inter.mp hf
        have hs : sees G v e f := (Finset.mem_filter.mp ha).2
        rcases hs with hl | hr
        · have lt := hl.2; rw [atM _ fm,atRest _ em] at lt; have := (hb e).2; omega
        · exact hr.1
      have one : (A ∩ M).card ≤ 1 := Finset.card_le_one.mpr (fun f hf g hg =>
        hm f (Finset.mem_inter.mp hf).2 g (Finset.mem_inter.mp hg).2
          (Or.inr ((rightSide f hf).symm.trans (rightSide g hg))))
      have decomp := Finset.card_sdiff_add_card_inter A M
      have count := Finset.card_le_card rest
      change A.card < _
      by_cases hits : (A ∩ M).Nonempty
      · obtain ⟨f,hf⟩ := hits
        have hr : covers G.right M e := (cover_iff _ _ _).mpr
          ⟨f,(Finset.mem_inter.mp hf).2,(rightSide _ hf).symm⟩
        have l := fibre_reduces G.left S M e sub (hclosed e he hr)
        have w := fibre_reduces G.right S M e sub hr
        unfold demand at old ⊢
        omega
      · have z := Finset.not_nonempty_iff_eq_empty.mp hits
        rw [z,Finset.card_empty,Nat.add_zero] at decomp
        exact lt_of_lt_of_le (by omega : A.card < demand G (S \ M) e)
          (demand_mono _ Finset.sdiff_subset _)

def balanced (G : Graph m) (S : Finset (Edge m)) : Bool :=
  decide ((shore G.left S).card ≤ (shore G.right S).card)

def orient (G : Graph m) (S : Finset (Edge m)) := if balanced G S then G else transpose G

theorem orient_balance (G : Graph m) (S : Finset (Edge m)) :
    (shore (orient G S).left S).card ≤ (shore (orient G S).right S).card := by
  unfold orient balanced
  split <;> simp_all [transpose]
  omega

def restore (G : Graph m) (S : Finset (Edge m)) (r : Vector ℤ m) :=
  if balanced G S then r else negate r

theorem restore_good (G : Graph m) (S : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ)
    (h : good (orient G S) S r n) : good G S (restore G S r) n := by
  by_cases b : balanced G S = true
  · simpa only [restore,orient,if_pos b] using h
  · simp only [restore,orient,if_neg b] at h ⊢
    exact untranspose G S r n h

def ranks : (n : ℕ) → Graph m → Finset (Edge m) → Vector ℤ m
  | 0, _, _ => Vector.replicate m 0
  | n+1, G, S =>
    if S.Nonempty then
      let H := orient G S
      let M := hallMatching H S
      restore G S (highest M (ranks n H (S \ M)) n)
    else Vector.replicate m 0

theorem good_empty (G : Graph m) (n : ℕ) : good G ∅ (Vector.replicate m 0) n := by
  simp [good,proper,Vector.get]

theorem ranks_good (n : ℕ) (G : Graph m) (S : Finset (Edge m)) (fuel : S.card ≤ n) :
    good G S (ranks n G S) n := by
  induction n generalizing G S with
  | zero =>
    have eq : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [eq,ranks] using good_empty G 0
  | succ n ih =>
    rw [ranks]
    split
    next ns =>
      let H := orient G S
      let M := hallMatching H S
      have matchSpec : closed H S M := (lemma_3_1_minimal H S ns (orient_balance G S)).1
      have card := Finset.card_sdiff_add_card_eq_card matchSpec.2.1
      have pos := Finset.card_pos.mpr matchSpec.1
      exact restore_good G S _ _ (highest_good H S M _ _ matchSpec (ih _ _ (by omega)))
    next empty =>
      rw [Finset.not_nonempty_iff_eq_empty.mp empty]
      exact good_empty _ _

end MathPapers.Combinatorics.BKWLocalRank
