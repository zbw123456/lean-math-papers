import MathPapers.Combinatorics.BKWEightAlternating
import MathPapers.Combinatorics.BKWEightDischarge

namespace MathPapers.Combinatorics.BKWTheoremEight
open Finset BKWCut BKWSevenSurface BKWEightConfigurations BKWEightAlternating BKWEightMasters BKWEightDischarge
variable {n m : ℕ}

inductive Witness (n m : ℕ)
  | edge (row : Fin m)
  | cycle (rows : Finset (Fin m))
  | alternator (vertices : Finset (Fin n))
  deriving DecidableEq

def valid (G : Multi n m) : Witness n m → Prop
  | .edge e => light G e
  | .cycle C => twoAlternating G C
  | .alternator U => threeAlternator G U

def firstLight (G : Multi n m) := (List.finRange m).find? fun e => decide (light G e)

def core (G : Multi n m) := peel G n (low G)

def search (G : Multi n m) : Option (Witness n m) :=
  match firstLight G with
  | some e => some (.edge e)
  | none => match findCycle G (BKWEightEuler.twos G) with
    | some C => some (.cycle C)
    | none => let U := core G
              if U.Nonempty then some (.alternator U) else none

theorem no_light {G : Multi n m} (h : firstLight G=none) : heavy G := fun e yes =>
  List.find?_eq_none.mp h e (List.mem_finRange e) (decide_eq_true yes)

theorem search_sound {G : Multi n m} (sg : simple G) {w} (h : search G=some w) : valid G w := by
  cases e : firstLight G with
  | some i =>
    simp [search,e] at h
    subst w
    change light G i
    exact of_decide_eq_true (List.find?_some (p := fun i => decide (light G i)) e)
  | none =>
    cases c : findCycle G (BKWEightEuler.twos G) with
    | some C =>
      simp [search,e,c] at h
      subst w
      exact find_sound (fun _ hx => (mem_filter.mp hx).2) c
    | none =>
      by_cases ne : (core G).Nonempty
      · simp [search,e,c,ne] at h
        subst w
        obtain yes|⟨empty,_⟩ := peel_result G (no_light e) sg n (low G) (fun _ x => x)
          ((low G).card_le_univ.trans_eq (Fintype.card_fin n))
        · exact yes
        · exact (ne.ne_empty empty).elim
      · simp [search,e,c,ne] at h

theorem search_finds {G : Multi n m} {w} (hw : valid G w) : (search G).isSome=true := by
  cases e : firstLight G with
  | some i => simp [search,e]
  | none =>
    cases c : findCycle G (BKWEightEuler.twos G) with
    | some C => simp [search,e,c]
    | none =>
      cases w with
      | edge i => exact (no_light e i hw).elim
      | cycle C => have found := complete_without_light (no_light e) hw; simp [c] at found
      | alternator V =>
        change threeAlternator G V at hw
        have sub := peel_preserves hw n (low G) hw.2.1
        have ne : (core G).Nonempty := hw.1.mono sub
        simp [search,e,c,ne]

theorem search_complete {G : Multi n m} {χ} (d : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (pos : 0<n) (minDeg : ∀ x, 2≤deg G x) : ∃ w, search G=some w ∧ valid G w := by
  have yes : (search G).isSome=true := by
    cases e : firstLight G with
    | some i => simp [search,e]
    | none => exact search_finds (w := .alternator _) (discharge d sign sg pos minDeg (no_light e))
  obtain ⟨w,eq⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨w,eq,search_sound sg eq⟩

theorem theorem_8 {G : Multi n m} {χ} (d : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (pos : 0<n) (minDeg : ∀ x, 2≤deg G x)
    (noTwo : ∀ C, ¬twoAlternating G C) (noThree : ∀ U, ¬threeAlternator G U) :
    ∃ e : Fin m, deg G (G.first.get e)+deg G (G.second.get e)≤13 := by
  obtain ⟨w,_,v⟩ := search_complete d sign sg pos minDeg
  cases w with
  | edge e => exact ⟨e,v⟩
  | cycle C => exact (noTwo C v).elim
  | alternator U => exact (noThree U v).elim

theorem paper_theorem_8 {G : Multi n m} {χ} (d : Drawing G χ) (sign : 0≤χ) (sg : simple G)
    (pos : 0<n) (minDeg : ∀ x, 2≤deg G x)
    (noTwo : ∀ C, ¬twoAlternating G C) (noThree : ∀ F U W, ¬paperAlternator G F U W) :
    ∃ e : Fin m, deg G (G.first.get e)+deg G (G.second.get e)≤13 := by
  apply theorem_8 d sign sg pos minDeg noTwo
  intro U yes
  obtain ⟨F,W,ok⟩ := (paper_iff sg U).mp yes
  exact noThree F U W ok

end MathPapers.Combinatorics.BKWTheoremEight
