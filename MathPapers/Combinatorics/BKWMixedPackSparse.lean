import MathPapers.Combinatorics.BKWMixedPackLight

namespace MathPapers.Combinatorics.BKWMixedPackSparse
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWBalancedOrder BKWMixedPackShore BKWMixedPackLight

def lows (G : Multi n m) := univ.filter fun a => d G a = 2

def xs (G : Multi n m) (b : Fin n → Bool) := univ.image (x (G := G) (b := b))

theorem num_low (h : Setting G b) : 2*m + (lows G).card = 3*n := by
  have total : ∑ a : Fin n, d G a = 2*m := by
    have eq := BKWSevenDensity.handshake G univ
    rw [sum_subset (subset_univ _) (fun x _ hx => ?_)] at eq
    · simpa using eq
    · simp [BKWSevenState.support] at hx
      omega
  have q (a) : d G a + (if d G a = 2 then 1 else 0) = 3 := by
    have := minimum h a
    have u : d G a ≤ 3 := (star_le G a).trans h.cap
    split <;> omega
  rw [←total,lows,card_filter,←sum_add_distrib]
  simp [q,mul_comm]

theorem low_x (h : Setting G b) {a} (p : a ∈ lows G) (i : Idx G b) : ¬ linked G (x i) a := by
  intro l
  have q := (mem_filter.mp p).2
  rcases saturated G h.cap (first h i) l with rfl|rfl
  · have := (degrees h i).2.1; omega
  · have := (degrees h i).2.2.1; omega

theorem independent (h : Setting G b) (stop : BKWThresholdDense.IrreducibleCut G 3)
    {a c} (p : a ∈ lows G ∪ xs G b) (q : c ∈ lows G ∪ xs G b) : ¬ linked G a c := by
  intro k
  rcases mem_union.mp p with p|p <;> rcases mem_union.mp q with q|q
  · exact light G h.cap stop k (mem_filter.mp p).2.le (mem_filter.mp q).2.le
  · obtain ⟨i,_,rfl⟩ := mem_image.mp q
    exact low_x h p i (swap G k)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp p
    exact low_x h q i k
  · obtain ⟨i,_,rfl⟩ := mem_image.mp p
    obtain ⟨j,_,rfl⟩ := mem_image.mp q
    exact h.side _ (mem_univ _) _ (mem_univ _) k ((mem i).1.trans (mem j).1.symm)

theorem excluded (h : Setting G b) {a} (p : a ∈ lows G ∪ xs G b) (i : Idx G b) :
    ¬ incident G a (f h i) := by
  intro hit
  have c := second h i
  rcases endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 hit with rfl|rfl <;>
    rcases mem_union.mp p with p|p
  · have := (mem_filter.mp p).2; have := (degrees h i).2.1; omega
  · obtain ⟨j,_,eq⟩ := mem_image.mp p
    have t := (mem j).1
    rw [eq,(mem i).2.1] at t
    contradiction
  · have := (mem_filter.mp p).2; have := (degrees h i).2.2.2; omega
  · obtain ⟨j,_,eq⟩ := mem_image.mp p
    exact disjoint_xw h j i eq

theorem inject_f (h : Setting G b) : Function.Injective (f h) := by
  intro i j eq
  have hit := (second h j).2.2.2.2.1
  rw [←eq] at hit
  have c := second h i
  rcases endpoints G c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 hit with p|p
  · exact inject_y h p.symm
  have q := (mem j).2.1
  rw [p,(colors h i).2.2.2] at q
  contradiction

theorem independent_count (G : Multi n m) (S : Nodes n) (R : Nodes m)
    (ind : ∀ a ∈ S, ∀ c ∈ S, ¬ linked G a c)
    (out : ∀ a ∈ S, ∀ i ∈ R, ¬ incident G a i) :
    ∑ a ∈ S, d G a ≤ Rᶜ.card := by
  have eq (a) (ha : a ∈ S) : BKWCut.star G a = Rᶜ.filter (incident G a) := by
    ext i
    simp [BKWCut.star]
    exact fun k t => out a ha i t k
  have small (i : Fin m) : (S.filter fun a => incident G a i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    by_contra ne
    exact ind a (mem_filter.mp ha).1 c (mem_filter.mp hc).1
      (shared_link G ne (mem_filter.mp ha).2 (mem_filter.mp hc).2)
  calc
    _ = ∑ a ∈ S, (Rᶜ.filter (incident G a)).card :=
      sum_congr rfl fun a ha => congrArg Finset.card (eq a ha)
    _ = ∑ i ∈ Rᶜ, (S.filter fun a => incident G a i).card := by simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _ ∈ Rᶜ, 1 := sum_le_sum (fun i _ => small i)
    _ = _ := by simp

theorem density (h : Setting G b) (stop : BKWThresholdDense.IrreducibleCut G 3) :
    6*n + 4*(pairs G b).card ≤ 5*m := by
  let R := univ.image (f h)
  have size : R.card = (pairs G b).card := by
    unfold R
    rw [card_image_of_injective _ (inject_f h)]
    simp [Idx]
  have count : (xs G b).card = (pairs G b).card := by
    unfold xs
    rw [card_image_of_injective _ (inject_x h)]
    simp [Idx]
  have high (a) (ha : a ∈ xs G b) : d G a = 3 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (degrees h i).1
  have dis : Disjoint (lows G) (xs G b) := by
    apply disjoint_left.mpr
    intro a ha ka
    have := high a ka
    have := (mem_filter.mp ha).2
    omega
  have le := independent_count G (lows G ∪ xs G b) R
    (fun _ p _ q => independent h stop p q) (by
      intro a p i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact excluded h p j)
  have low (a) (ha : a ∈ lows G) : d G a = 2 := (mem_filter.mp ha).2
  rw [sum_union dis,sum_congr rfl low,sum_congr rfl high,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,count] at le
  have t := card_add_card_compl R
  rw [Fintype.card_fin,size] at t
  have := num_low h
  omega

end MathPapers.Combinatorics.BKWMixedPackSparse
