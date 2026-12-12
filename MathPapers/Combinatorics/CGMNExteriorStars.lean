import MathPapers.Combinatorics.CGMNPartialReplacement
import Mathlib.Combinatorics.Hall.Finite

/-! When unreplaced vertices are independent, their connector stars are
disjoint. Each can choose a private vertex colour and t distinct edge
colours from its own lists. Parallel connectors are distinct rows. -/
namespace MathPapers.Combinatorics.CGMNExteriorStars
open Finset BKWCut
variable {b m t : ℕ}

def independent (G : Multi b m) (R : Finset (Fin b)) :=
  ∀ e,G.first.get e ∈ R ∨ G.second.get e ∈ R

theorem star_choices (t : ℕ) (Q : Fin t → Finset ℕ) (z : ℕ) (enough : ∀ j,t+1≤(Q j).card) :
    ∃ f : Fin t → ℕ,Function.Injective f ∧ ∀ j,f j ∈ Q j ∧ f j≠z := by
  let rows := fun j => (Q j).erase z
  have H (s : Finset (Fin t)) : s.card ≤ (s.biUnion rows).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    · have low := pred_card_le_card_erase (s := Q j) (a := z)
      have := enough j
      have count : s.card ≤ t := (card_le_card (subset_univ s)).trans (by simp)
      have le : s.card≤(rows j).card := by dsimp [rows]; omega
      exact le.trans (card_le_card (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' rows).1 H
  exact ⟨f,inj,fun j => ⟨(mem_erase.mp (mem j)).2,(mem_erase.mp (mem j)).1⟩⟩

variable (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def edgeColor (q : ↥(Rᶜ) → Fin t → ℕ) (base : Fin m → ℕ) (e : Fin m) :=
  if h : G.first.get e ∉ R then q ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.firstPort G s e).2
  else if h : G.second.get e ∉ R then q ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.secondPort G s e).2
  else base e

theorem on_first (localColors : ↥(Rᶜ) → Fin t → ℕ) (base) (e : Fin m) (h : G.first.get e∉R) :
    edgeColor G s R localColors base e =
    localColors ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.firstPort G s e).2 := by simp [edgeColor,h]

theorem on_second (ind : independent G R) (localColors : ↥(Rᶜ) → Fin t → ℕ) (base) (e : Fin m) (h : G.second.get e∉R) :
    edgeColor G s R localColors base e =
    localColors ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.secondPort G s e).2 := by
  simp [edgeColor,h,(ind e).resolve_right h]

theorem port_value (ind : independent G R) (localColors : ↥(Rᶜ) → Fin t → ℕ) (base)
    (x : ↥(Rᶜ)) (j : Fin t) :
    edgeColor G s R localColors base (CGMNReplacement.portEdge G s (x.val,j))=localColors x j := by
  let p : CGMNReplacement.Port b t := (x.val,j)
  let e := CGMNReplacement.portEdge G s p
  let emit (p : CGMNReplacement.Port b t) (h : p.1∉R) := localColors ⟨p.1,mem_compl.mpr h⟩ p.2
  have congr {u v : CGMNReplacement.Port b t} (eq : u=v) (hu : u.1∉R) (hv : v.1∉R) :
      emit u hu=emit v hv := by subst v; rfl
  change edgeColor G s R localColors base e=emit p (mem_compl.mp x.property)
  rcases CGMNReplacement.port_cases G s p with h|h
  · have eq : p=CGMNReplacement.firstPort G s e := h
    have ext : (CGMNReplacement.firstPort G s e).1∉R := eq ▸ mem_compl.mp x.property
    exact (on_first G s R localColors base e ext).trans (congr eq.symm ext (mem_compl.mp x.property))
  · have eq : p=CGMNReplacement.secondPort G s e := h
    have ext : (CGMNReplacement.secondPort G s e).1∉R := eq ▸ mem_compl.mp x.property
    exact (on_second G s R ind localColors base e ext).trans (congr eq.symm ext (mem_compl.mp x.property))

theorem prepare (ind : independent G R) (V : ↥(Rᶜ) → Finset ℕ) (H : Fin m → Finset ℕ)
    (hv : ∀ x,(V x).Nonempty) (any : ∀ e,(H e).Nonempty)
    (room : ∀ (x : ↥(Rᶜ)) j,t+1≤(H (CGMNReplacement.portEdge G s (x.val,j))).card) :
    ∃ (q : ↥(Rᶜ) → ℕ) (c : Fin m → ℕ), (∀ x,q x∈V x) ∧ (∀ e,c e∈H e) ∧
      (∀ (x : ↥(Rᶜ)) e,incident G x.val e → c e ≠ q x) ∧
      (∀ (x : ↥(Rᶜ)) e f,incident G x.val e → incident G x.val f → c e=c f → e=f) := by
  classical
  choose q vmem using hv
  choose base bmem using any
  choose f inj good using fun x : ↥(Rᶜ) => star_choices t (fun j => H (CGMNReplacement.portEdge G s (x.val,j))) (q x) (room x)
  let c := edgeColor G s R f base
  have atPort (x : ↥(Rᶜ)) (j : Fin t) : c (CGMNReplacement.portEdge G s (x.val,j))=f x j :=
    port_value G s R ind f base x j
  refine ⟨q,c,vmem,?_,?_,?_⟩
  · intro e
    by_cases h : G.first.get e∉R
    · rw [show c e=_ from on_first G s R f base e h]
      have mem : f ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.firstPort G s e).2 ∈
          H (CGMNReplacement.portEdge G s (CGMNReplacement.firstPort G s e)) :=
        (good ⟨_,mem_compl.mpr h⟩ (CGMNReplacement.firstPort G s e).2).1
      rwa [CGMNReplacement.port_first] at mem
    by_cases h' : G.second.get e∉R
    · rw [show c e=_ from on_second G s R ind f base e h']
      have mem : f ⟨_,mem_compl.mpr h'⟩ (CGMNReplacement.secondPort G s e).2 ∈
          H (CGMNReplacement.portEdge G s (CGMNReplacement.secondPort G s e)) :=
        (good ⟨_,mem_compl.mpr h'⟩ (CGMNReplacement.secondPort G s e).2).1
      rwa [CGMNReplacement.port_second] at mem
    · simpa only [c,edgeColor,dif_neg h,dif_neg h'] using bmem e
  · intro x e inc
    obtain ⟨j,rfl⟩ := CGMNPartialReplacement.port_of_incident G s x.val e inc
    rw [atPort]
    exact (good x j).2
  · intro x e d eInc dInc same
    obtain ⟨j,rfl⟩ := CGMNPartialReplacement.port_of_incident G s x.val e eInc
    obtain ⟨k,rfl⟩ := CGMNPartialReplacement.port_of_incident G s x.val d dInc
    rw [atPort,atPort] at same
    exact congrArg (fun z => CGMNReplacement.portEdge G s (x.val,z)) (inj x same)

end MathPapers.Combinatorics.CGMNExteriorStars
