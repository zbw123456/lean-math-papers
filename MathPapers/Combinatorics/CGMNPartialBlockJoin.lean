import MathPapers.Combinatorics.CGMNPartialGlue
import MathPapers.Combinatorics.CGMNBlockUpper

/-! Extend already coloured exterior vertices and connectors over the
replaced blocks, processing each inside endpoint after the earlier
one of its two terminal blocks. -/
namespace MathPapers.Combinatorics.CGMNPartialBlockJoin
open Finset BKWCut CGMNPartialGlue CGMNPartialReplacement
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def other (x : ↥R) (j : Fin t) := CGMNReplacement.mate G s (x.val,j)

theorem port_inside (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ) (w : ∀ x,Block R L H x)
    (q : ↥(Rᶜ) → ℕ) (p : CGMNReplacement.Port b t) (h : p.1∈R) :
    vertex R L H w q (CGMNPartialReplacement.attach R p) = (w ⟨p.1,h⟩).b p.2 := by
  simp [CGMNPartialReplacement.attach,h,term,vertex]

theorem port_outside (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ) (w : ∀ x,Block R L H x)
    (q : ↥(Rᶜ) → ℕ) (p : CGMNReplacement.Port b t) (h : p.1∉R) :
    vertex R L H w q (CGMNPartialReplacement.attach R p) = q ⟨p.1,mem_compl.mpr h⟩ := by
  simp [CGMNPartialReplacement.attach,h,vertex]

theorem join (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (q : ↥(Rᶜ) → ℕ) (c : Fin m → ℕ)
    (step : ∀ (x : ↥R) (prev : Fin t → ℕ), ∃ w : Block R L H x,
       (∀ j,w.b j ≠ c (CGMNReplacement.portEdge G s (x.val,j)) ∧ w.b j ≠ prev j) ∧
       (∀ i j,w.e i j ≠ c (CGMNReplacement.portEdge G s (x.val,j)))) :
    ∃ w : ∀ x,Block R L H x,
      (∀ (x : ↥R) j,(w x).b j ≠ c (CGMNReplacement.portEdge G s (x.val,j))) ∧
      (∀ (x : ↥R) i j,(w x).e i j ≠ c (CGMNReplacement.portEdge G s (x.val,j))) ∧
      (∀ (x : ↥R) j,(other G s R x j).1∉R ∨ (other G s R x j).1<x.val →
        (w x).b j≠vertex R L H w q (CGMNPartialReplacement.attach R (other G s R x j))) := by
  classical
  let W := Block R L H
  let previous (x : ↥R) (prior : ∀ y : ↥R,y<x → W y) (j : Fin t) :=
    let p := other G s R x j
    if h : p.1∈R then
      if lt : p.1<x.val then (prior ⟨p.1,h⟩ lt).b p.2 else c (CGMNReplacement.portEdge G s (x.val,j))
    else q ⟨p.1,mem_compl.mpr h⟩
  let choose (x : ↥R) (prior : ∀ y : ↥R,y<x → W y) := (step x (previous x prior)).choose
  let wf : WellFounded ((·<·) : ↥R → ↥R → Prop) := wellFounded_lt
  let w := wf.fix choose
  have fix (x) : w x=choose x (fun y _ => w y) := WellFounded.fix_eq ..
  have good (x) : (∀ j,(w x).b j ≠ c (CGMNReplacement.portEdge G s (x.val,j)) ∧
      (w x).b j ≠ previous x (fun y _ => w y) j) ∧
      (∀ i j,(w x).e i j ≠ c (CGMNReplacement.portEdge G s (x.val,j))) := by
    have h := (step x (previous x (fun y _ => w y))).choose_spec
    change (∀ j,(choose x (fun y _ => w y)).b j ≠ _ ∧ (choose x (fun y _ => w y)).b j ≠ _) ∧
      (∀ i j,(choose x (fun y _ => w y)).e i j ≠ _) at h
    simpa only [←fix] using h
  refine ⟨w,fun x j => ((good x).1 j).1,fun x => (good x).2,?_⟩
  intro x j bound
  let p := other G s R x j
  change _ ≠ vertex R L H w q (CGMNPartialReplacement.attach R p)
  by_cases h : p.1∈R
  · have lt := bound.resolve_left (not_not_intro h)
    rw [port_inside _ _ _ _ _ _ h]
    simpa only [previous,show (other G s R x j).1∈R from h,dif_pos,lt] using ((good x).1 j).2
  · rw [port_outside _ _ _ _ _ _ h]
    simpa only [previous,show (other G s R x j).1∉R from h,dif_neg] using ((good x).1 j).2

end MathPapers.Combinatorics.CGMNPartialBlockJoin
