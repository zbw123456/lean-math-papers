import MathPapers.Combinatorics.BKWKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A constructive tight neighbourhood for BKW Lemma 3.1. An unmatched right
vertex bids on a least-priced left neighbour. Each bid raises its price by one.
A gap in the prices isolates equal-sized matched shores closed under neighbours. -/
namespace MathPapers.Combinatorics.BKWTightMatching

open BKWReference BKWKernel
variable {m : ℕ}

def shore (v : Vector ℕ m) (S : Finset (Edge m)) := S.image v.get

def covers (v : Vector ℕ m) (M : Finset (Edge m)) (e : Edge m) : Prop :=
  v.get e ∈ shore v M

instance (v : Vector ℕ m) (M : Finset (Edge m)) (e : Edge m) : Decidable (covers v M e) :=
  inferInstanceAs (Decidable (_ ∈ _))

theorem cover_iff (v : Vector ℕ m) (M : Finset (Edge m)) (e : Edge m) :
    covers v M e ↔ ∃ f ∈ M, v.get f = v.get e := Finset.mem_image

def closed (G : Graph m) (S M : Finset (Edge m)) :=
  M.Nonempty ∧ M ⊆ S ∧ matching G M ∧ ∀ e ∈ S, covers G.right M e → covers G.left M e

theorem shore_card (G : Graph m) (M : Finset (Edge m)) (hm : matching G M) :
    (shore G.left M).card = M.card ∧ (shore G.right M).card = M.card :=
  ⟨Finset.card_image_of_injOn (fun e he f hf h => hm e he f hf (Or.inl h)),
   Finset.card_image_of_injOn (fun e he f hf h => hm e he f hf (Or.inr h))⟩

structure State (m : ℕ) where
  edges : Finset (Edge m)
  price : Vector ℕ m

def valid (G : Graph m) (S : Finset (Edge m)) (a : State m) : Prop :=
  a.edges ⊆ S ∧ matching G a.edges ∧
  (∀ e ∈ S, ∀ f ∈ S, G.left.get e = G.left.get f → a.price.get e = a.price.get f) ∧
  (∀ e ∈ S, 0 < a.price.get e → covers G.left a.edges e) ∧
  (∀ e ∈ a.edges, ∀ f ∈ S, G.right.get e = G.right.get f → a.price.get e ≤ a.price.get f + 1)

def initial (m : ℕ) : State m := ⟨∅, Vector.replicate m 0⟩

theorem initial_valid (G : Graph m) (S : Finset (Edge m)) : valid G S (initial m) := by
  simp [valid,initial,matching,Vector.get]

def free (G : Graph m) (S : Finset (Edge m)) (a : State m) :=
  S.filter fun e => ¬ covers G.right a.edges e

/-- Sorting by price and edge number gives an executable deterministic tie-break. -/
def leastEdge (A : Finset (Edge m)) (score : Edge m → ℕ) : Option (Edge m) :=
  let keys := A.image (fun e => score e * (m+1) + e.val)
  if h : keys.Nonempty then
    let k := keys.min' h % (m+1)
    if hk : k < m then some ⟨k,hk⟩ else none
  else none

theorem key_remainder (t : ℕ) (e : Edge m) : (t*(m+1)+e.val) % (m+1) = e.val := by
  rw [Nat.mul_comm t, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : e.val < m+1)]

theorem leastEdge_spec (A : Finset (Edge m)) (score : Edge m → ℕ) :
    match leastEdge A score with
    | none => A = ∅
    | some e => e ∈ A ∧ ∀ f ∈ A, score e ≤ score f := by
  let keys := A.image (fun e => score e * (m+1) + e.val)
  by_cases h : keys.Nonempty
  · obtain ⟨e,he,hkey⟩ := Finset.mem_image.mp (Finset.min'_mem keys h)
    have val : keys.min' h % (m+1) = e.val := by rw [← hkey,key_remainder]
    have eq : leastEdge A score = some e := by
      unfold leastEdge
      change (if h : keys.Nonempty then _ else _) = _
      rw [dif_pos h]
      change (if hk : keys.min' h % (m+1) < m then some ⟨_,hk⟩ else none) = some e
      simp only [val,dif_pos e.isLt]
    rw [eq]
    refine ⟨he,fun f hf => ?_⟩
    have le := Finset.min'_le keys _ (Finset.mem_image_of_mem (fun j => score j*(m+1)+j.val) hf)
    rw [← hkey] at le
    change score e * (m+1) + e.val ≤ score f * (m+1) + f.val at le
    have flt := f.isLt
    apply le_of_not_gt
    intro hlt
    have hh := Nat.mul_le_mul_right (m+1) hlt
    rw [Nat.succ_mul] at hh
    omega
  · have eq : leastEdge A score = none := by unfold leastEdge; exact dif_neg h
    rw [eq]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    exact h ⟨_,Finset.mem_image_of_mem _ he⟩

def candidate (G : Graph m) (S : Finset (Edge m)) (a : State m) := leastEdge (free G S a) a.price.get

theorem candidate_spec (G : Graph m) (S : Finset (Edge m)) (a : State m) :
    match candidate G S a with
    | none => ∀ e ∈ S, covers G.right a.edges e
    | some e => e ∈ free G S a ∧ ∀ f ∈ free G S a, a.price.get e ≤ a.price.get f := by
  have spec := leastEdge_spec (free G S a) a.price.get
  unfold candidate
  cases h : leastEdge (free G S a) a.price.get with
  | none =>
    rw [h] at spec
    intro e he
    by_cases hc : covers G.right a.edges e
    · exact hc
    · have hh : e ∈ free G S a := Finset.mem_filter.mpr ⟨he,hc⟩
      simp [spec] at hh
  | some e => simpa only [h] using spec

def bid (G : Graph m) (a : State m) (e : Edge m) : State m :=
  ⟨insert e (a.edges.filter fun f => G.left.get f ≠ G.left.get e),
   Vector.ofFn fun f => a.price.get f + if G.left.get f = G.left.get e then 1 else 0⟩

theorem price_bid (G : Graph m) (a : State m) (e f : Edge m) :
    (bid G a e).price.get f = a.price.get f + if G.left.get f = G.left.get e then 1 else 0 := by
  simp [bid,Vector.get]

theorem bid_valid (G : Graph m) (S : Finset (Edge m)) (a : State m) (v : valid G S a)
    (e : Edge m) (he : e ∈ free G S a) (least : ∀ f ∈ free G S a, a.price.get e ≤ a.price.get f) :
    valid G S (bid G a e) := by
  obtain ⟨sub,hm,same,covered,near⟩ := v
  obtain ⟨es,unmatched⟩ := Finset.mem_filter.mp he
  have far (g) (hg : g ∈ a.edges) : G.right.get g ≠ G.right.get e :=
    fun h => unmatched ((cover_iff _ _ _).mpr ⟨g,hg,h⟩)
  have shape (f) : f ∈ (bid G a e).edges ↔ f = e ∨ f ∈ a.edges ∧ G.left.get f ≠ G.left.get e := by
    simp [bid]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f hf
    rcases (shape f).mp hf with rfl | ⟨hf,_⟩
    exact es
    exact sub hf
  · intro f hf g hg adj
    rcases (shape f).mp hf with hfe | ⟨fm,hf'⟩ <;> rcases (shape g).mp hg with hge | ⟨gm,hg'⟩
    · exact hfe.trans hge.symm
    · subst f; exact False.elim (adj.elim (fun h => hg' h.symm) (fun h => far g gm h.symm))
    · subst g; exact False.elim (adj.elim hf' (far f fm))
    · exact hm f fm g gm adj
  · intro f hf g hg eq
    simp only [price_bid,same f hf g hg eq,eq]
  · intro f hf pos
    apply (cover_iff _ _ _).mpr
    by_cases h : G.left.get f = G.left.get e
    · exact ⟨e,(shape _).mpr (Or.inl rfl),h.symm⟩
    · rw [price_bid,if_neg h,Nat.add_zero] at pos
      obtain ⟨g,hg,eq⟩ := (cover_iff _ _ _).mp (covered f hf pos)
      exact ⟨g,(shape _).mpr (Or.inr ⟨hg,eq ▸ h⟩),eq⟩
  · intro g hg f hf eq
    rw [price_bid,price_bid]
    rcases (shape g).mp hg with hge | ⟨hg,diff⟩
    · subst g
      have hfree : f ∈ free G S a := Finset.mem_filter.mpr ⟨hf,by
        intro h; apply unmatched; unfold covers at *; rwa [eq]⟩
      have := least f hfree
      split_ifs <;> omega
    · rw [if_neg diff]
      have := near g hg f hf eq
      split_ifs <;> omega

def potential (S : Finset (Edge m)) (a : State m) := ∑ e ∈ S, a.price.get e

theorem bid_progress (G : Graph m) (S : Finset (Edge m)) (a : State m) (e : Edge m) (he : e ∈ S) :
    potential S a < potential S (bid G a e) := by
  apply Finset.sum_lt_sum
  · intro f _; rw [price_bid]; omega
  · exact ⟨e,he,by simp [price_bid]⟩

def gap (S : Finset (Edge m)) (a : State m) :=
  ((Finset.range (m+1)).erase 0) \ S.image a.price.get

theorem gap_exists (S : Finset (Edge m)) (a : State m) (e : Edge m) (he : e ∈ S)
    (hi : m < a.price.get e) : (gap S a).Nonempty := by
  let I := (Finset.range (m+1)).erase 0
  let P := S.image a.price.get
  have ci : I.card = m := by simp [I]
  have cp : P.card ≤ m := (Finset.card_image_le).trans (by simpa using S.card_le_univ)
  have outside : a.price.get e ∈ P := Finset.mem_image_of_mem _ he
  have hnot : a.price.get e ∉ I := by simp [I]; omega
  by_contra h
  have sub : I ⊆ P := by
    intro x hx
    by_contra hn
    have hh : x ∈ gap S a := Finset.mem_sdiff.mpr ⟨hx,hn⟩
    exact h ⟨x,hh⟩
  have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => hnot (eq ▸ outside)⟩
  have := Finset.card_lt_card strict
  omega

def above (a : State m) (t : ℕ) := a.edges.filter fun f => t < a.price.get f

theorem above_closed (G : Graph m) (S : Finset (Edge m)) (a : State m) (v : valid G S a)
    (e : Edge m) (he : e ∈ S) (hi : m < a.price.get e) (t : ℕ) (ht : t ∈ gap S a) :
    closed G S (above a t) := by
  obtain ⟨sub,hm,same,covered,near⟩ := v
  obtain ⟨hr,absent⟩ := Finset.mem_sdiff.mp ht
  have bound : t ≤ m := by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hr); omega
  have keep (f) (hf : f ∈ S) (h : t < a.price.get f) : covers G.left (above a t) f := by
    obtain ⟨g,hg,eq⟩ := (cover_iff _ _ _).mp (covered f hf (by omega))
    exact (cover_iff _ _ _).mpr ⟨g,Finset.mem_filter.mpr ⟨hg,by rw [same g (sub hg) f hf eq]; exact h⟩,eq⟩
  obtain ⟨g,hg,_⟩ := (cover_iff _ _ _).mp (keep e he (by omega))
  refine ⟨⟨g,hg⟩,(Finset.filter_subset _ _).trans sub,fun f hf k hk => hm f (Finset.mem_filter.mp hf).1 k (Finset.mem_filter.mp hk).1,?_⟩
  intro f hf hc
  obtain ⟨k,hk,eq⟩ := (cover_iff _ _ _).mp hc
  obtain ⟨km,kh⟩ := Finset.mem_filter.mp hk
  have hn := near k km f hf eq
  have ne : a.price.get f ≠ t := fun h => absent (h ▸ Finset.mem_image_of_mem _ hf)
  exact keep f hf (by omega)

theorem all_closed (G : Graph m) (S : Finset (Edge m)) (a : State m) (v : valid G S a)
    (ns : S.Nonempty) (bal : (shore G.left S).card ≤ (shore G.right S).card)
    (ha : ∀ e ∈ S, covers G.right a.edges e) : closed G S a.edges := by
  have sub := v.1
  have hm := v.2.1
  have eq : shore G.right a.edges = shore G.right S := by
    apply Finset.Subset.antisymm (Finset.image_subset_image sub)
    intro w hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    exact ha e he
  obtain ⟨cl,cr⟩ := shore_card G a.edges hm
  rw [← eq,cr] at bal
  have lsub : shore G.left a.edges ⊆ shore G.left S := Finset.image_subset_image sub
  have leq := Finset.eq_of_subset_of_card_le lsub (by omega)
  obtain ⟨e,he⟩ := ns
  obtain ⟨f,hf,_⟩ := (cover_iff _ _ _).mp (ha e he)
  exact ⟨⟨f,hf⟩,sub,hm,fun g hg _ => by unfold covers; rw [leq]; exact Finset.mem_image_of_mem _ hg⟩

/-- Iterate bids until all bidders are matched or some price exceeds the edge count. -/
def auction (G : Graph m) (S : Finset (Edge m)) : ℕ → State m → State m
  | 0, a => a
  | n+1, a => if (S.filter (fun e => m < a.price.get e)).Nonempty then a else
    match candidate G S a with
    | none => a
    | some e => auction G S n (bid G a e)

def extract (S : Finset (Edge m)) (a : State m) :=
  if (S.filter (fun e => m < a.price.get e)).Nonempty then
    if h : (gap S a).Nonempty then above a ((gap S a).min' h) else ∅
  else a.edges

theorem auction_spec (G : Graph m) (S : Finset (Edge m)) (ns : S.Nonempty)
    (bal : (shore G.left S).card ≤ (shore G.right S).card) (n) (a : State m)
    (v : valid G S a) (fuel : m*m < n + potential S a) : closed G S (extract S (auction G S n a)) := by
  have endHigh (h : (S.filter (fun e => m < a.price.get e)).Nonempty) : closed G S (extract S a) := by
    obtain ⟨e,he⟩ := h
    obtain ⟨heS,hi⟩ := Finset.mem_filter.mp he
    have gapN := gap_exists S a e heS hi
    simpa only [extract,if_pos (show (S.filter (fun e => m < a.price.get e)).Nonempty from ⟨e,he⟩),dif_pos gapN]
      using above_closed G S a v e heS hi _ (Finset.min'_mem _ gapN)
  induction n generalizing a with
  | zero =>
    apply endHigh
    by_contra h
    have le (e) (he : e ∈ S) : a.price.get e ≤ m := by
      by_contra! hh; exact h ⟨e,Finset.mem_filter.mpr ⟨he,hh⟩⟩
    have ub := Finset.sum_le_sum le
    have card : S.card ≤ m := by simpa using S.card_le_univ
    have prod := Nat.mul_le_mul_right m card
    simp only [Finset.sum_const, Nat.nsmul_eq_mul] at ub
    unfold potential at fuel
    omega
  | succ n ih =>
    rw [auction]
    split
    next h => exact endHigh h
    next h =>
      have spec := candidate_spec G S a
      cases eq : candidate G S a with
      | none =>
        rw [eq] at spec
        simpa [extract,h] using all_closed G S a v ns bal spec
      | some e =>
        rw [eq] at spec
        have v' := bid_valid G S a v e spec.1 spec.2
        have prog := bid_progress G S a e (Finset.mem_filter.mp spec.1).1
        exact ih _ v' (by omega) (fun hhigh => by
          obtain ⟨f,hf⟩ := hhigh
          obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hf
          have hg := gap_exists S (bid G a e) f hs hi
          simp only [extract,if_pos (show (S.filter _).Nonempty from ⟨f,hf⟩),dif_pos hg]
          exact above_closed G S _ v' f hs hi _ (Finset.min'_mem _ hg))

def tightMatching (G : Graph m) (S : Finset (Edge m)) :=
  extract S (auction G S (m*m+1) (initial m))

theorem lemma_3_1 (G : Graph m) (S : Finset (Edge m)) (ns : S.Nonempty)
    (bal : (shore G.left S).card ≤ (shore G.right S).card) : closed G S (tightMatching G S) :=
  auction_spec G S ns bal _ _ (initial_valid _ _) (by omega)

end MathPapers.Combinatorics.BKWTightMatching
