import MathPapers.Combinatorics.CompleteTotalLists

/-! CGMN (2026), Section 3, Lemma 4 and Corollary 5, printed p. 4.
A block has the same palette on every vertex and internal edge. -/
namespace MathPapers.Combinatorics.CGMNBlockPalette

open Finset CompleteTotalLists
variable {t : ℕ} {L : Finset ℕ}

abbrev Common (t : ℕ) (L : Finset ℕ) :=
  Coloring (fun _ : Fin (t-1) => L) (fun _ : Fin t => L) (fun _ _ => L)

def terminalColors (w : Common t L) (j : Fin t) :=
  insert (w.b j) (univ.image (fun i => w.e i j))

/-- The private vertex and its incident edges together exhaust the common palette. -/
theorem row_saturation (w : Common t L) (size : L.card = t+1) (i : Fin (t-1)) :
    univ.image (w.e i) = L.erase (w.l i) := by
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact mem_erase.mpr ⟨w.atLeft i j,w.em i j⟩
  · rw [card_erase_of_mem (w.lm i),size,card_image_of_injective _ (w.inRow i)]
    simp

/-- Each row hits the colour of the chosen terminal exactly once. Two terminals
bearing this colour would leave fewer available columns than there are rows. -/
theorem terminal_injective (w : Common t L) (size : L.card = t+1) :
    Function.Injective w.b := by
  classical
  intro j k same
  by_contra ne
  have hits (i : Fin (t-1)) : ∃ s, w.e i s = w.b j := by
    have mem : w.b j ∈ L.erase (w.l i) := mem_erase.mpr ⟨(w.across i j).symm,w.bm j⟩
    rw [← row_saturation w size i] at mem
    obtain ⟨s,_,hs⟩ := mem_image.mp mem
    exact ⟨s,hs⟩
  choose f hf using hits
  have inj : Function.Injective f := by
    intro i i' eq
    apply w.inColumn (f i')
    exact (eq ▸ hf i).trans (hf i').symm
  have sub : univ.image f ⊆ ((univ : Finset (Fin t)).erase j).erase k := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    have avoid (q : Fin t) (h : w.b j = w.b q) : f i ≠ q := by
      rintro rfl
      exact w.atRight i (f i) ((hf i).trans h)
    exact mem_erase.mpr ⟨avoid k same,mem_erase.mpr ⟨avoid j rfl,mem_univ _⟩⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,mem_univ k⟩),
    card_erase_of_mem (mem_univ j)] at bound
  simp only [card_univ,Fintype.card_fin] at bound
  have two : 1 < t := by
    by_contra small
    have := j.isLt
    have := k.isLt
    apply ne
    apply Fin.ext
    omega
  omega

theorem private_color (w : Common t L) (size : L.card = t+1) (ht : 2 ≤ t) :
    ∃ ℓ ∈ L, (∀ i, w.l i = ℓ) ∧ univ.image w.b = L.erase ℓ := by
  let i₀ : Fin (t-1) := ⟨0,by omega⟩
  have all : univ.image w.b = L.erase (w.l i₀) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact mem_erase.mpr ⟨(w.across i₀ j).symm,w.bm j⟩
    · rw [card_erase_of_mem (w.lm i₀),size,card_image_of_injective _ (terminal_injective w size)]
      simp
  refine ⟨w.l i₀,w.lm i₀,fun i => ?_,all⟩
  by_contra diff
  have mem : w.l i ∈ L.erase (w.l i₀) := mem_erase.mpr ⟨diff,w.lm i⟩
  rw [← all] at mem
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  exact w.across i j eq.symm

theorem terminal_palette (w : Common t L) (size : L.card = t+1) (ht : 2 ≤ t) {ℓ : ℕ}
    (used : ∀ i, w.l i = ℓ) (j : Fin t) : terminalColors w j = L.erase ℓ := by
  let i₀ : Fin (t-1) := ⟨0,by omega⟩
  have memℓ : ℓ ∈ L := used i₀ ▸ w.lm i₀
  have fresh : w.b j ∉ univ.image (fun i => w.e i j) := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact w.atRight i j he
  apply eq_of_subset_of_card_le
  · intro c hc
    rcases mem_insert.mp hc with rfl | edge
    · exact mem_erase.mpr ⟨used i₀ ▸ (w.across i₀ j).symm,w.bm j⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp edge
      exact mem_erase.mpr ⟨used i ▸ w.atLeft i j,w.em i j⟩
  · rw [terminalColors,card_insert_of_not_mem fresh,card_erase_of_mem memℓ,size,
      card_image_of_injective _ (w.inColumn j)]
    simp only [card_univ,Fintype.card_fin]
    omega

theorem lemma_4 (t : ℕ) (ht : 3 ≤ t) (L : Finset ℕ) (size : L.card = t+1) (w : Common t L) :
    Function.Injective w.b ∧ ∃ ℓ ∈ L, (∀ i, w.l i = ℓ) ∧ ∀ j, terminalColors w j = L.erase ℓ := by
  obtain ⟨ℓ,mem,used,_⟩ := private_color w size (by omega)
  exact ⟨terminal_injective w size,ℓ,mem,used,terminal_palette w size (by omega) used⟩

/-- A connector cannot reuse the colour of its terminal or any incident internal edge. -/
def compatible (w : Common t L) (j : Fin t) (c : ℕ) :=
  c ≠ w.b j ∧ ∀ i, c ≠ w.e i j

theorem corollary_5 (t : ℕ) (ht : 3 ≤ t) (L : Finset ℕ) (size : L.card = t+1)
    (w : Common t L) {ℓ : ℕ} (used : ∀ i, w.l i = ℓ) (j : Fin t) (c : ℕ) (ok : compatible w j c) :
    c ∉ L.erase ℓ ∧ (c ∈ L → c = ℓ) := by
  have outside : c ∉ terminalColors w j := by
    intro h
    rcases mem_insert.mp h with eq | edge
    · exact ok.1 eq
    · obtain ⟨i,_,eq⟩ := mem_image.mp edge
      exact ok.2 i eq.symm
  rw [terminal_palette w size (by omega) used] at outside
  exact ⟨outside,fun hc => by_contra fun diff => outside (mem_erase.mpr ⟨diff,hc⟩)⟩

/-- Cyclic shifts realise the common-list hypotheses at every block size.
The private vertices use the extra colour r+1. -/
def cyclic_common (r : ℕ) : Common (r+1) (range (r+2)) := by
  change Coloring (fun _ : Fin r => range (r+2)) (fun _ : Fin (r+1) => range (r+2))
    (fun _ _ => range (r+2))
  exact {
    l := fun _ => r+1
    b := Fin.val
    e := fun i j => (j + i.succ).val
    lm := fun _ => mem_range.mpr (Nat.lt_succ_self _)
    bm := fun j => mem_range.mpr (Nat.lt_trans j.isLt (Nat.lt_succ_self _))
    em := fun i j => mem_range.mpr (Nat.lt_trans (j+i.succ).isLt (Nat.lt_succ_self _))
    across := fun _ j => Nat.ne_of_gt j.isLt
    atLeft := fun i j => Nat.ne_of_lt (j+i.succ).isLt
    atRight := by
      intro i j h
      have hz : j + i.succ = j + 0 := (Fin.ext h).trans (add_zero j).symm
      exact Fin.succ_ne_zero i (add_left_cancel hz)
    inRow := fun _ _ _ h => add_right_cancel (Fin.ext h)
    inColumn := fun _ _ _ h => Fin.succ_injective _ (add_left_cancel (Fin.ext h))
  }

-- At a terminal of the cubic block, both the private colour and a colour
-- outside the entire palette can be used by a connector.
example : compatible (cyclic_common 2) 0 3 ∧ compatible (cyclic_common 2) 0 4 := by
  unfold compatible
  decide

#guard terminalColors (cyclic_common 2) 2 == range 3


end MathPapers.Combinatorics.CGMNBlockPalette
