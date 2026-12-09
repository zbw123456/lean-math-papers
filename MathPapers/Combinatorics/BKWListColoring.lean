import MathPapers.Combinatorics.BKWKernel
import Mathlib.Data.List.Dedup

/-! BKW, Theorem 1 and Corollary 1.1, specialised to unit demands.
A separate finite vector stores each input edge's three labels. -/
namespace MathPapers.Combinatorics.BKWListColoring

open BKWReference BKWKernel

variable {m : ℕ} {C : Type*}

abbrev Lists (m : ℕ) (C : Type*) := Vector (Vector C 3) m
abbrev Phases (m : ℕ) (C : Type*) := List (C × Finset (Edge m))

/-- The same colour rounds accept fixed-width vectors and variable-length input lists. -/
class RowEntries (Row : Type*) (C : outParam (Type*)) where
  entries : Row → List C

export RowEntries (entries)

instance {k : ℕ} : RowEntries (Vector C k) C := ⟨fun v => v.toList⟩
instance : RowEntries (List C) C := ⟨id⟩

@[simp]
theorem vector_entries {k : ℕ} (v : Vector C k) : entries v = v.toList := rfl

@[simp]
theorem list_entries (xs : List C) : entries xs = xs := rfl

variable [DecidableEq C] {Row α : Type*} [RowEntries Row C] [LinearOrder α]

def palette (L : Vector Row m) (e : Edge m) : Finset C := (entries (L.get e)).toFinset

def schedule (L : Vector Row m) : List C :=
  ((List.finRange m).flatMap (fun e => (entries (L.get e)))).dedup

theorem schedule_mem (L : Vector Row m) (e : Edge m) {c : C} (h : c ∈ palette L e) :
    c ∈ schedule L := by
  simp only [schedule,List.mem_dedup,List.mem_flatMap]
  exact ⟨e,by simp,List.mem_toFinset.mp h⟩

def offered (L : Vector Row m) (S : Finset (Edge m)) (c : C) := S.filter fun e => c ∈ palette L e

def choose (G : Graph m) (r : Vector α m) (L : Vector Row m) (S : Finset (Edge m)) (c : C) :=
  let T := offered L S c
  kernel G r m T

def rounds (G : Graph m) (r : Vector α m) (L : Vector Row m) :
    List C → Finset (Edge m) → Phases m C
  | [], _ => []
  | c :: cs, S =>
    let M := choose G r L S c
    (c,M) :: rounds G r L cs (S \ M)

def lookup (e : Edge m) : Phases m C → Option C
  | [] => none
  | (c,M) :: ps => if e ∈ M then some c else lookup e ps

def available (L : Vector Row m) (e : Edge m) (cs : List C) := (palette L e) ∩ cs.toFinset

def budget (G : Graph m) (r : Vector α m) (L : Vector Row m) (S : Finset (Edge m)) (cs : List C) :=
  ∀ e ∈ S, (outgoing G r S e).card < (available L e cs).card

theorem budget_after (G : Graph m) (r : Vector α m) (L : Vector Row m)
    (S M : Finset (Edge m)) (c : C) (cs : List C)
    (subM : M ⊆ S) (ha : absorbs G r (offered L S c) M) (h : budget G r L S (c :: cs)) :
    budget G r L (S \ M) cs := by
  intro e he
  obtain ⟨hes,hem⟩ := Finset.mem_sdiff.mp he
  have hold := h e hes
  have sub : outgoing G r (S \ M) e ⊆ outgoing G r S e := by
    intro f hf
    obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,hw⟩
  by_cases hc : c ∈ palette L e
  · obtain hm | ⟨f,hf,hw⟩ := ha e (Finset.mem_filter.mpr ⟨hes,hc⟩)
    · contradiction
    have hs : f ∈ S := subM hf
    have hlt : outgoing G r (S \ M) e ⊂ outgoing G r S e := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro eq
      have hh := (Finset.mem_filter.mpr ⟨hs,hw⟩ : f ∈ outgoing G r S e)
      have hh' : f ∈ outgoing G r (S \ M) e := eq.symm ▸ (show f ∈ outgoing G r S e from hh)
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh').1).2 hf
    have eq : available L e (c :: cs) = insert c (available L e cs) := by
      ext k
      by_cases hk : k = c <;> simp [available,hk,hc]
    rw [eq] at hold
    have := Finset.card_insert_le c (available L e cs)
    have := Finset.card_lt_card hlt
    omega
  · have eq : available L e (c :: cs) = available L e cs := by
      ext k
      by_cases hk : k = c <;> simp [available,hk,hc]
    rw [eq] at hold
    exact lt_of_le_of_lt (Finset.card_le_card sub) hold

theorem rounds_spec (G : Graph m) (r : Vector α m) (hp : proper G Finset.univ r.get)
    (L : Vector Row m) (cs : List C) (S : Finset (Edge m)) (hn : cs.Nodup)
    (h : budget G r L S cs) :
    (∀ e ∈ S, ∃ c ∈ palette L e, c ∈ cs ∧ lookup e (rounds G r L cs S) = some c) ∧
      proper G S (fun e => lookup e (rounds G r L cs S)) := by
  induction cs generalizing S with
  | nil =>
    have empty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      simpa [available] using h e he
    simp [empty,proper]
  | cons c cs ih =>
    let M := choose G r L S c
    obtain ⟨sub,hm,ha⟩ := kernel_spec G r hp m (offered L S c) (by simpa using (offered L S c).card_le_univ)
    have hsub : M ⊆ offered L S c := sub
    have hmatching : matching G M := hm
    have hnext := budget_after G r L S M c cs (fun _ he => (Finset.mem_filter.mp (hsub he)).1) ha h
    obtain ⟨hnew,hpr⟩ := ih (S \ M) (List.nodup_cons.mp hn).2 hnext
    have atM (e) (he : e ∈ M) : lookup e (rounds G r L (c :: cs) S) = some c := by
      simp [rounds,lookup,show e ∈ choose G r L S c from he]
    have atRest (e) (he : e ∉ M) : lookup e (rounds G r L (c :: cs) S) =
        lookup e (rounds G r L cs (S \ M)) := by
      simp [rounds,lookup,show e ∉ choose G r L S c from he,M]
    have diff (e) (he : e ∈ S) (hx : e ∉ M) : lookup e (rounds G r L (c :: cs) S) ≠ some c := by
      obtain ⟨k,_,hk,eq⟩ := hnew e (Finset.mem_sdiff.mpr ⟨he,hx⟩)
      rw [atRest e hx,eq]
      intro hh
      exact (List.nodup_cons.mp hn).1 (Option.some.inj hh ▸ hk)
    constructor
    · intro e he
      by_cases hx : e ∈ M
      · exact ⟨c,(Finset.mem_filter.mp (hsub hx)).2,List.mem_cons_self,atM e hx⟩
      · obtain ⟨k,hk,hcs,eq⟩ := hnew e (Finset.mem_sdiff.mpr ⟨he,hx⟩)
        exact ⟨k,hk,List.mem_cons_of_mem _ hcs,(atRest e hx).trans eq⟩
    · intro e he f hf adj eq
      by_cases hx : e ∈ M <;> by_cases hy : f ∈ M
      · exact hmatching e hx f hy adj
      · exact False.elim (diff f hf hy (eq.symm.trans (atM e hx)))
      · exact False.elim (diff e he hx (eq.trans (atM f hy)))
      · exact hpr e (Finset.mem_sdiff.mpr ⟨he,hx⟩) f (Finset.mem_sdiff.mpr ⟨hf,hy⟩) adj
          ((atRest e hx).symm.trans (eq.trans (atRest f hy)))

def color (G : Graph m) (L : Lists m C) : Vector C m :=
  let ps := rounds G (reference G) L (schedule L) Finset.univ
  Vector.ofFn fun e => (lookup e ps).getD ((L.get e).get 0)

theorem color_correct (G : Graph m) (hd : subcubic G) (L : Lists m C)
    (hL : ∀ e, (palette L e).card = 3) :
    (∀ e, (color G L).get e ∈ palette L e) ∧ proper G Finset.univ (color G L).get := by
  let r := reference G
  let cs := schedule L
  let ps := rounds G r L cs Finset.univ
  have hp := reference_proper G hd
  have hb : budget G r L Finset.univ cs := by
    intro e _
    have eq : available L e cs = palette L e := Finset.inter_eq_left.mpr
      (fun c hc => List.mem_toFinset.mpr (schedule_mem L e hc))
    rw [eq,hL]
    exact Nat.lt_succ_of_le (outgoing_card G r hp _ _)
  obtain ⟨total,hproper⟩ := rounds_spec G r hp L cs Finset.univ (List.nodup_dedup _) hb
  have spec (e : Edge m) : (color G L).get e ∈ palette L e ∧
      lookup e ps = some ((color G L).get e) := by
    obtain ⟨c,hc,_,eq⟩ := total e (Finset.mem_univ _)
    change lookup e ps = some c at eq
    have get : (color G L).get e = c := by
      change (Vector.ofFn _)[e.val] = c
      simp only [Vector.getElem_ofFn]
      exact congrArg (fun o => Option.getD o ((L.get e).get 0)) eq
    exact ⟨get.symm ▸ hc,eq.trans (congrArg some get.symm)⟩
  refine ⟨fun e => (spec e).1, ?_⟩
  intro e he f hf adj eq
  exact hproper e he f hf adj ((spec e).2.trans ((congrArg some eq).trans (spec f).2.symm))

end MathPapers.Combinatorics.BKWListColoring
