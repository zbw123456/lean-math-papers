import MathPapers.Combinatorics.CGMNConnectorBudget

/-! A two-ended counting test on a connector's actual palette. A colour
lost by more than one short list costs at least two incidences. -/
namespace MathPapers.Combinatorics.CGMNConnectorMass
open Finset CGMNConnectorLoss
variable {a t : ℕ}

def mass (P : Finset ℕ) (f : ℕ → ℕ) := ∑ c∈P,f c

theorem heavy_bound (P : Finset ℕ) (f : ℕ → ℕ) (k) :
    k*(P.filter (fun c => k≤f c)).card≤mass P f := by
  let S := P.filter (fun c => k≤f c)
  calc k*S.card = ∑ _∈S,k := by simp [Nat.mul_comm]
       _ ≤ ∑ c∈S,f c := sum_le_sum (fun c hc => (mem_filter.mp hc).2)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)

theorem choose (P : Finset ℕ) (f g : ℕ → ℕ) (room : mass P f+mass P g/2<P.card) :
    ∃ c∈P,f c=0 ∧ g c≤1 := by
  let A := P.filter (fun c => 1≤f c)
  let B := P.filter (fun c => 2≤g c)
  have fbound := heavy_bound P f 1
  have gbound := heavy_bound P g 2
  change 1*A.card≤mass P f at fbound
  change 2*B.card≤mass P g at gbound
  by_contra! no
  have sub : P⊆A∪B := by
    intro c hc
    by_cases zero : f c=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,by have := no c hc zero; omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,by omega⟩)
  have count := (card_le_card sub).trans (card_union_le A B)
  omega

theorem local_mass (P : Finset ℕ) (N : Fin a → Fin t → Finset ℕ) (j : Fin t) :
    mass P (fun c => (hits N j c).card)≤a*(t+1) := by
  have per (i : Fin a) : (∑ c∈P,if (N i j).card=t+1 ∧ c∈N i j then 1 else 0)≤t+1 := by
    rw [←card_filter]
    by_cases eq : (N i j).card=t+1
    · apply (card_le_card (t:=N i j) (fun c h => (mem_filter.mp h).2.2)).trans_eq eq
    · simp [eq]
  calc mass P (fun c => (hits N j c).card) =
          ∑ c∈P,∑ i : Fin a,if (N i j).card=t+1 ∧ c∈N i j then 1 else 0 := by
          simp only [mass,hits,card_filter]
       _ = ∑ i : Fin a,∑ c∈P,if (N i j).card=t+1 ∧ c∈N i j then 1 else 0 := sum_comm
       _ ≤ ∑ _ : Fin a,(t+1) := sum_le_sum (fun i _ => per i)
       _ = _ := by simp

open BKWCut CGMNBlockTransfer CGMNReplacement CGMNConnectorBudget
variable {b m : ℕ} (G : Multi b m) (s : Numbering G t)

theorem charged_palette (ht : 3≤t) (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (hl : ∀ x,t+2≤(L x).card) (hn : ∀ x i j,t+1≤(H (.inl (x,i,j))).card)
    (hq : ∀ p : Port b t, let P := H (.inr (portEdge G s p)); mass P (loss H p)+mass P (loss H (mate G s p))/2<P.card) :
    Nonempty (Colors G s L H) :=
  oriented G s ht L H hl hn (fun p => choose _ _ _ (hq p))

theorem large_connectors (ht : 3≤t) (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (hl : ∀ x,t+2≤(L x).card) (hn : ∀ x i j,t+1≤(H (.inl (x,i,j))).card)
    (hq : ∀ e, (t-1)*(t+1)+((t-1)*(t+1))/2<(H (.inr e)).card) :
    Nonempty (Colors G s L H) := by
  apply charged_palette G s ht L H hl hn
  intro p
  let P := H (.inr (portEdge G s p))
  have loc (v : Port b t) : mass P (loss H v)≤(t-1)*(t+1) :=
    local_mass P (fun i j => H (.inl (v.1,i,j))) v.2
  apply lt_of_le_of_lt _ (hq (portEdge G s p))
  exact Nat.add_le_add (loc p) (Nat.div_le_div_right (loc (mate G s p)))

end MathPapers.Combinatorics.CGMNConnectorMass
