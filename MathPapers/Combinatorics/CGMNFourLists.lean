import MathPapers.Combinatorics.CGMNBlockPalette

/-! CGMN, Proposition 6, printed pp. 4–5. The three outer branch blocks
omit one of three disjoint colour intervals. The centre uses t+1 colours
from their union. The six paths supply their common connector colours. -/
namespace MathPapers.Combinatorics.CGMNFourLists

open Finset CGMNBlockPalette

def width (t : ℕ) := (t+1)/2

def extra (t : ℕ) := (t+1)%2

def group (t : ℕ) (i : Fin 3) : Finset ℕ :=
  Ico (i.val * width t) ((i.val+1) * width t)

def allColors (t : ℕ) := range (3 * width t + extra t)

def outerPalette (t : ℕ) (i : Fin 3) := allColors t \ group t i

def centerPalette (t : ℕ) := range (t+1)

def next (i : Fin 3) : Fin 3 := i+1

def other (i : Fin 3) : Fin 3 := i+2

theorem group_subset (t : ℕ) (i : Fin 3) : group t i ⊆ allColors t := by
  intro x hx
  have top := (mem_Ico.mp hx).2
  have bound := Nat.mul_le_mul_right (width t) (show i.val+1 ≤ 3 from i.isLt)
  apply mem_range.mpr
  omega

theorem group_unique (t : ℕ) {i j : Fin 3} {c : ℕ}
    (hi : c ∈ group t i) (hj : c ∈ group t j) : i = j := by
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  apply Fin.ext
  apply le_antisymm
  · by_contra ng
    have := Nat.mul_le_mul_right (width t) (show j.val+1 ≤ i.val by omega)
    omega
  · by_contra ng
    have := Nat.mul_le_mul_right (width t) (show i.val+1 ≤ j.val by omega)
    omega

theorem outer_size (t : ℕ) (i : Fin 3) : (outerPalette t i).card = t+1 := by
  rw [outerPalette,card_sdiff (group_subset t i)]
  simp only [allColors,card_range,group,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  unfold width extra
  omega

theorem center_size (t : ℕ) : (centerPalette t).card = t+1 := card_range _

theorem center_group (t : ℕ) (ht : 3 ≤ t) {c : ℕ} (hc : c ∈ centerPalette t) :
    ∃ i : Fin 3, c ∈ group t i := by
  have h := mem_range.mp hc
  change c < t+1 at h
  by_cases small : c < width t
  · exact ⟨0,mem_Ico.mpr (by simpa using small)⟩
  by_cases mid : c < 2 * width t
  · refine ⟨1,mem_Ico.mpr ?_⟩
    change 1 * width t ≤ c ∧ c < 2 * width t
    omega
  · refine ⟨2,mem_Ico.mpr ?_⟩
    change 2 * width t ≤ c ∧ c < 3 * width t
    unfold width at *
    omega

theorem other_contains (t : ℕ) {i j : Fin 3} (ne : i ≠ j) {c : ℕ}
    (hc : c ∈ group t i) : c ∈ outerPalette t j :=
  mem_sdiff.mpr ⟨group_subset t i hc,fun hj => ne (group_unique t hc hj)⟩

theorem rim_covered (t : ℕ) (i : Fin 3) :
    outerPalette t i ⊆ outerPalette t (next i) ∪ outerPalette t (other i) := by
  intro c hc
  have h := (mem_sdiff.mp hc).1
  by_cases member : c ∈ group t (next i)
  · apply mem_union_right
    exact other_contains t (show next i ≠ other i from (by decide : ∀ i : Fin 3, next i ≠ other i) i) member
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,member⟩)

/-- The three spokes are the paths to the centre. Rim i joins the other
two outer branch blocks and uses the palette omitted at branch i's own group. -/
structure Trace (t : ℕ) where
  center : Common t (centerPalette t)
  outer : ∀ i, Common t (outerPalette t i)
  spoke : Fin 3 → ℕ
  rim : Fin 3 → ℕ
  spokeMem : ∀ i, spoke i ∈ centerPalette t
  rimMem : ∀ i, rim i ∈ outerPalette t i
  atCenter : ∀ i, ∃ j, compatible center j (spoke i)
  atOuter : ∀ i, ∃ j, compatible (outer i) j (spoke i)
  atNext : ∀ i, ∃ j, compatible (outer (next i)) j (rim i)
  atOther : ∀ i, ∃ j, compatible (outer (other i)) j (rim i)

theorem trace_impossible (t : ℕ) (ht : 3 ≤ t) : ¬Nonempty (Trace t) := by
  rintro ⟨w⟩
  obtain ⟨_,c,hc,centerPrivate,_⟩ := lemma_4 t ht _ (center_size t) w.center
  have spoke (i) : w.spoke i = c := by
    obtain ⟨j,hj⟩ := w.atCenter i
    exact (corollary_5 t ht _ (center_size t) w.center centerPrivate j _ hj).2 (w.spokeMem i)
  obtain ⟨i,ci⟩ := center_group t ht hc
  have inherited (k : Fin 3) (diff : i ≠ k) : ∀ l, (w.outer k).l l = c := by
    obtain ⟨_,d,_,privateK,_⟩ := lemma_4 t ht _ (outer_size t k) (w.outer k)
    obtain ⟨j,hj⟩ := w.atOuter k
    rw [spoke k] at hj
    have same := (corollary_5 t ht _ (outer_size t k) (w.outer k) privateK j _ hj).2
      (other_contains t diff ci)
    exact fun l => (privateK l).trans same.symm
  have outerConflict (k : Fin 3) (diff : i ≠ k) (mem : w.rim i ∈ outerPalette t k)
      (port : ∃ j, compatible (w.outer k) j (w.rim i)) : False := by
    obtain ⟨j,hj⟩ := port
    have eq := (corollary_5 t ht _ (outer_size t k) (w.outer k) (inherited k diff) j _ hj).2 mem
    exact (mem_sdiff.mp (w.rimMem i)).2 (eq ▸ ci)
  rcases mem_union.mp (rim_covered t i (w.rimMem i)) with h | h
  · exact outerConflict (next i) ((by decide : ∀ i : Fin 3, i ≠ next i) i) h (w.atNext i)
  · exact outerConflict (other i) ((by decide : ∀ i : Fin 3, i ≠ other i) i) h (w.atOther i)

-- Both parities have exactly t+1 entries, and only even t needs the extra colour.
#guard (extra 3, extra 4) == (0,1)
#guard centerPalette 4 == {0,1,2,3,4}
#guard outerPalette 4 0 == {2,3,4,5,6}
#guard outerPalette 4 2 == {0,1,2,3,6}

end MathPapers.Combinatorics.CGMNFourLists
