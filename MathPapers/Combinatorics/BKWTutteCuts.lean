import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! An integer, weighted cut test implying Tutte's condition. Two marked
vertices may each account for a shortfall of two, covering the single
possible bridge in the BKW construction. -/
namespace MathPapers.Combinatorics.BKWTutteCuts
open SimpleGraph Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def cut (l r : E → V) (w : E → ℕ) (A : Finset V) :=
  ∑ e, if (l e ∈ A ↔ r e ∈ A) then 0 else w e

def deg (l r : E → V) (w : E → ℕ) (x : V) :=
  ∑ e, ((if l e = x then w e else 0) + (if r e = x then w e else 0))

theorem oneLabel {J : Type*} [DecidableEq J] (cs : Finset J) (o : Option J) :
    (∑ j ∈ cs, if o = some j then 1 else 0) ≤ 1 := by
  cases o with
  | none => simp
  | some a => simp; split <;> omega

theorem crossingLabel {J : Type*} [DecidableEq J] (cs : Finset J) (a b : Option J) (t : ℕ)
    (ad : a = none ∨ b = none ∨ a = b) :
    (∑ j ∈ cs, if (a = some j ↔ b = some j) then 0 else t) ≤
      (if a = none then t else 0)+(if b = none then t else 0) := by
  cases a <;> cases b <;> simp_all <;> split <;> omega

theorem budget_labels {J : Type*} [DecidableEq J] (cs : Finset J) (tag : V → Option J)
    (l r : E → V) (w : E → ℕ) (D : ℕ) (reg : ∀ x, deg l r w x = D)
    (ad : ∀ e, tag (l e) = none ∨ tag (r e) = none ∨ tag (l e) = tag (r e)) (bad : Finset V)
    (ok : ∀ j ∈ cs, D ≤ cut l r w (univ.filter (fun x => tag x = some j)) +
      2*((univ.filter (fun x => tag x = some j)) ∩ bad).card) :
    cs.card*D ≤ (univ.filter (fun x => tag x = none)).card*D + 2*bad.card := by
  classical
  let U := univ.filter (fun x => tag x = none)
  have spent : (∑ e, ((if tag (l e) = none then w e else 0)+(if tag (r e) = none then w e else 0))) = U.card*D := by
    calc _ = ∑ e, ∑ x ∈ U, ((if l e = x then w e else 0)+(if r e = x then w e else 0)) := by
              apply sum_congr rfl; intro e _; simp [sum_add_distrib,U]
         _ = ∑ x ∈ U, deg l r w x := sum_comm
         _ = _ := by simp [reg]
  have cost : (∑ j ∈ cs, cut l r w (univ.filter (fun x => tag x = some j))) ≤ U.card*D := by
    simp only [cut,mem_filter,mem_univ,true_and]
    rw [sum_comm,← spent]
    exact sum_le_sum (fun e _ => crossingLabel cs _ _ _ (ad e))
  have credits : (∑ j ∈ cs, ((univ.filter (fun x => tag x = some j)) ∩ bad).card) ≤ bad.card := by
    have row (j : J) : ((univ.filter (fun x => tag x = some j)) ∩ bad).card =
        ∑ x ∈ bad, if tag x = some j then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext; simp [and_comm]
    simp_rw [row]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ => oneLabel cs (tag x))).trans_eq (by simp)
  have sumh := sum_le_sum ok
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at sumh
  change _ ≤ U.card*D + _
  exact sumh.trans (Nat.add_le_add cost (Nat.mul_le_mul_left 2 credits))

theorem no_violator (G : SimpleGraph V) (l r : E → V) (w : E → ℕ)
    (edges : ∀ e, G.Adj (l e) (r e)) (D : ℕ) (three : 3 ≤ D)
    (reg : ∀ x, deg l r w x = D) (even : Even (Fintype.card V)) (bad : Finset V) (few : bad.card ≤ 2)
    (oddCut : ∀ A : Finset V, Odd A.card → D ≤ cut l r w A+2*(A ∩ bad).card) (U : Set V) :
    ¬G.IsTutteViolator U := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  let vertex (x : V) (h : x ∉ U) : ((⊤ : G.Subgraph).deleteVerts U).verts :=
    ⟨x,by simpa only [Subgraph.deleteVerts_verts,Subgraph.verts_top,Set.mem_diff,Set.mem_univ,true_and] using h⟩
  let tag (x : V) : Option H.ConnectedComponent := if h : x ∈ U then none else some (H.connectedComponentMk (vertex x h))
  have outside (x) : tag x = none ↔ x ∈ U := by by_cases h : x ∈ U <;> simp [tag,h]
  have tagged (x y) (xy : G.Adj x y) : tag x = none ∨ tag y = none ∨ tag x = tag y := by
    by_cases hx : x ∈ U
    · exact Or.inl ((outside x).mpr hx)
    by_cases hy : y ∈ U
    · exact Or.inr (Or.inl ((outside y).mpr hy))
    right; right
    simp only [tag,dif_neg hx,dif_neg hy,Option.some.injEq]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _,hx,Set.mem_univ _,hy,xy⟩
  let cs := H.oddComponents.toFinset
  have count (j : H.ConnectedComponent) :
      (univ.filter (fun x => tag x = some j)).card = j.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    apply Finset.card_bij (fun x hx => vertex x (fun xu => by
      have := (mem_filter.mp hx).2; simp [tag,xu] at this))
    · intro x hx; have eq := (mem_filter.mp hx).2
      by_cases h : x ∈ U
      · simp [tag,h] at eq
      · simpa only [Set.mem_toFinset,ConnectedComponent.mem_supp_iff,tag,dif_neg h,Option.some.injEq] using eq
    · intro a _ b _ eq; exact congrArg Subtype.val eq
    · intro v hv
      have out : v.val ∉ U := v.property.2
      have eq := (j.mem_supp_iff v).mp (Set.mem_toFinset.mp hv)
      refine ⟨v.val,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext rfl⟩
      simpa only [tag,dif_neg out,Option.some.injEq] using eq
  have cover := budget_labels cs tag l r w D reg (fun e => tagged _ _ (edges e)) bad (fun j hj => oddCut _ (by
    rw [count]; exact (Set.mem_toFinset (s := H.oddComponents)).mp hj))
  have same : univ.filter (fun x => tag x = none) = U.toFinset := by ext; simp [outside]
  rw [same] at cover
  have total : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.toFinset.card = Fintype.card V := by
    simp only [Subgraph.deleteVerts_verts,Subgraph.verts_top,← Set.compl_eq_univ_diff,Set.toFinset_card,Nat.card_eq_fintype_card,
      Fintype.card_compl_set,Fintype.card_ofFinset]
    simpa [add_comm] using Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset V)) (fun x => x ∈ U)
  have par := odd_ncard_oddComponents H
  rw [← Set.ncard_eq_toFinset_card'] at total
  change ¬U.ncard < H.oddComponents.ncard
  intro violation
  have p : H.oddComponents.ncard ≡ U.ncard [MOD 2] := by
    unfold Nat.ModEq
    have ev := Nat.even_iff.mp even
    change Odd H.oddComponents.ncard ↔ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) at par
    simp only [Nat.odd_iff] at par
    omega
  have gap : U.toFinset.card+2 ≤ cs.card := by
    have := p
    unfold Nat.ModEq at this
    dsimp [cs]
    rw [← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card']
    omega
  have strict := Nat.mul_le_mul_right D gap
  rw [Nat.add_mul] at strict
  omega

end MathPapers.Combinatorics.BKWTutteCuts
