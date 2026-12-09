import MathPapers.Combinatorics.BKWSixCutsInduction

/-! A finite palette search for the two transpositions used at a bridge.
There are exactly four colour indices to scan, independent of graph size. -/
namespace MathPapers.Combinatorics.BKWPaletteJoin
open BKWCut BKWSixRemainder BKWInducedTotal BKWBridgeGlue BKWSixCutsInduction
variable {n m k : ℕ}

instance (G : Multi n m) (w : Colors n m k) : Decidable (ordinary G w) := by unfold ordinary; infer_instance

def perm (d c u z : Fin k) := (Equiv.swap d c).trans (Equiv.swap u z)

def recolor (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k) (c d u z : Fin k) :=
  paste G s (fun b => if b then rename (w true) (perm d c u z) else w false) c

def colors (k : ℕ) := List.finRange k

def join (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k) :=
  ((colors k).flatMap (fun c => (colors k).flatMap fun d => (colors k).flatMap fun u =>
    (colors k).map (fun z => recolor G s w c d u z))).find? (fun p => decide (ordinary G p))

theorem join_correct (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k)
    (ok : ∀ b, locally G (shore s b) (w b)) (three : 3 ≤ k) (room : ∀ x, (star G x).card+1 < k)
    (both : ∀ b, ∃ x, s x = b) (one : (BKWTutteGadget.cutEdges G s).card ≤ 1) :
    ∃ p, join G s w = some p ∧ ordinary G p := by
  obtain ⟨a,cross,uniq⟩ := anchors G s both one
  obtain ⟨c,cu,ce⟩ := free_at G (w false) (a false) (room _)
  obtain ⟨d,dv,de⟩ := free_at G (w true) (a true) (room _)
  let u := Equiv.swap d c ((w true).1.get (a true))
  have uc : u ≠ c := fun eq => dv ((Equiv.swap d c).injective ((Equiv.swap_apply_left d c).trans eq.symm))
  let t := (w false).1.get (a false)
  let used : Finset (Fin k) := {t,c}
  have lt : used.card < (Finset.univ : Finset (Fin k)).card := by
    have := (show used.card ≤ 2 from Finset.card_le_two); simp; omega
  obtain ⟨z,hz⟩ := Finset.sdiff_nonempty_of_card_lt_card lt
  have away : z ≠ t ∧ z ≠ c := by simpa [used] using (Finset.mem_sdiff.mp hz).2
  let π := perm d c u z
  have dc : π d = c := by
    change Equiv.swap u z (Equiv.swap d c d) = c
    rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne uc.symm away.2.symm
  have vu : π ((w true).1.get (a true)) ≠ t := fun eq => away.1 ((Equiv.swap_apply_left u z).symm.trans eq)
  let W : Bool → Colors n m k := fun b => if b then rename (w true) π else w false
  have good (b) : locally G (shore s b) (W b) := by cases b; exact ok false; exact rename_correct G _ (ok true) π
  have witness : ordinary G (recolor G s w c d u z) := by
    apply paste_correct G s W good a c _ _ cross uniq
    · intro b; cases b
      · exact ⟨cu,ce⟩
      · simp only [W,if_true,rename,BKWRegularize.row_get,Function.comp_apply,← dc,ne_eq,π.injective.eq_iff]
        exact ⟨dv,de⟩
    · simpa only [W,if_true,if_false,rename,BKWRegularize.row_get,Function.comp_apply] using vu.symm
  cases eq : join G s w with
  | none =>
    have no := List.find?_eq_none.mp eq (recolor G s w c d u z)
      (List.mem_flatMap.mpr ⟨c,by simp [colors],List.mem_flatMap.mpr ⟨d,by simp [colors],
        List.mem_flatMap.mpr ⟨u,by simp [colors],List.mem_map.mpr ⟨z,by simp [colors],rfl⟩⟩⟩⟩)
    exact (no (decide_eq_true witness)).elim
  | some p => exact ⟨p,rfl,of_decide_eq_true (List.find?_some (p := fun t => decide (ordinary G t)) eq)⟩

end MathPapers.Combinatorics.BKWPaletteJoin
