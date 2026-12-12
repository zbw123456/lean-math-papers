import MathPapers.Combinatorics.BKWMixedTightBlock

namespace MathPapers.Combinatorics.BKWMixedTightRoom
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedChainRoom BKWMixedCornerLocal

def Room (h : Setting G b) (P : Item n m → Finset ℕ) :=
  ∀ i : Idx G b, 5 ≤ (P (.inl (x i))).card ∧ 5 ≤ (P (.inl (y i))).card ∧
    3 ≤ (P (.inl (z h i))).card ∧ 3 ≤ (P (.inl (w h i))).card ∧
    2 ≤ (P (.inr (e h i))).card ∧ 2 ≤ (P (.inr (f h i))).card ∧
    ∀ t ∈ cluster G (x i) (y i), 4 ≤ (P t).card

noncomputable def base (h : Setting G b) : Active n m :=
  (∅ : Nodes n).disjSum (edges (region h)ᶜ)

theorem old (h : Setting G b) {t}
    (ht : t ∈ (base h)) : ∃ k, t = .inr k ∧ ∀ i : Idx G b,
      ¬ incident G (x i) k ∧ ¬ incident G (y i) k := by
  rcases t with a|k
  · simp [base] at ht
  have outside : Sum.inr k ∉ region h := by simpa [base,edges] using ht
  refine ⟨k,rfl,?_⟩
  intro i
  have q : ¬ (incident G (x i) k ∨ incident G (y i) k) := fun r =>
    outside (mem_biUnion.mpr ⟨i,mem_univ _,inr_mem_disjSum.mpr (spoke_or_pair h i r)⟩)
  exact not_or.mp q

theorem clear (h : Setting G b) (i : Idx G b)
    {t} (ht : t ∈ cluster G (x i) (y i)) : neighbors G (base h) t = ∅ := by
  apply eq_bot_iff.mpr
  intro a ha
  exfalso
  obtain ⟨p,q⟩ := mem_filter.mp ha
  obtain ⟨k,rfl,no⟩ := old h p
  rcases t with v|r
  · have u : v = x i ∨ v = y i := by simpa [cluster] using ht
    rcases u with rfl|rfl
    · exact (no i).1 q
    · exact (no i).2 q
  obtain ⟨a,c⟩ := (mem_bundle G).mp (inr_mem_disjSum.mp ht)
  have miss {v} (l : incident G v r) (s : incident G v k) : False := by
    rcases endpoints G (ne i) a c l with rfl|rfl
    · exact (no i).1 s
    · exact (no i).2 s
  exact q.2.elim (miss (.inl rfl)) (miss (.inr rfl))

theorem outside_count (h : Setting G b) {a v r}
    (hit : incident G a r) (hv : incident G v r) (ne : a ≠ v)
    (away : ∀ k, Sum.inr k ∈ (base h) → ¬ incident G a k) :
    (neighbors G (base h) (.inl v)).card ≤ 2 ∧
    (neighbors G (base h) (.inr r)).card ≤ 2 := by
  let A := (BKWCut.star G v).erase r
  let S : Active n m := (∅ : Nodes n).disjSum A
  have sz : S.card ≤ 2 := by
    have mem : r ∈ BKWCut.star G v := mem_filter.mpr ⟨mem_univ _,hv⟩
    simp only [S,card_disjSum,card_empty,zero_add,A,card_erase_of_mem mem]
    have := (star_le G v).trans h.cap
    omega
  have sub {k} (p : Sum.inr k ∈ (base h)) (q : incident G v k) : Sum.inr k ∈ S :=
    inr_mem_disjSum.mpr (mem_erase.mpr ⟨by rintro rfl; exact away _ p hit,
      mem_filter.mpr ⟨mem_univ _,q⟩⟩)
  constructor
  · apply le_trans (card_le_card _) sz
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨k,rfl,_⟩ := old h p
    exact sub p q
  · apply le_trans (card_le_card _) sz
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨k,rfl,_⟩ := old h p
    have go {c} (i : incident G c r) (j : incident G c k) : Sum.inr k ∈ S := by
      rcases endpoints G ne hit hv i with rfl|rfl
      · exact (away _ p j).elim
      exact sub p j
    exact q.2.elim (go (.inl rfl)) (go (.inr rfl))

theorem room (h : Setting G b)
    (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ) :
    Room h (fun i => (free G L (base h) v i).toFinset) := by
  intro i
  let P := fun i => (free G L (base h) v i).toFinset
  have all (t) (ht : t ∈ cluster G (x i) (y i)) : (L t).toFinset.card ≤ (P t).card := by
    have r := free_card G L (base h) v t
    rw [clear h i ht,card_empty,add_zero] at r
    exact r
  have old' (k) (p : Sum.inr k ∈ (base h)) : ¬ incident G (x i) k ∧ ¬ incident G (y i) k := by
    obtain ⟨k',a,r⟩ := old h p
    obtain rfl := Sum.inr.inj a
    exact r i
  have side {a c u r} (t : Corner G c a u r)
      (away : ∀ k, Sum.inr k ∈ (base h) → ¬ incident G a k) :
      3 ≤ (P (.inl u)).card ∧ 2 ≤ (P (.inr r)).card := by
    have q := outside_count h t.2.2.2.2.1 t.2.2.2.2.2 t.2.2.2.1 away
    have l := (s.1 u).trans (free_card G L (base h) v (.inl u))
    have k := (s.2 r).trans (free_card G L (base h) v (.inr r))
    unfold P
    omega
  have l := side (first h i) (fun k a => (old' k a).1)
  have r := side (second h i) (fun k a => (old' k a).2)
  refine ⟨(s.1 _).trans (all _ (by simp [cluster])),(s.1 _).trans (all _ (by simp [cluster])),
    l.1,r.1,l.2,r.2,?_⟩
  intro t ht
  apply le_trans _ (all t ht)
  rcases t with a|k
  · exact le_trans (by decide : 4 ≤ 5) (s.1 a)
  exact s.2 k

end MathPapers.Combinatorics.BKWMixedTightRoom
