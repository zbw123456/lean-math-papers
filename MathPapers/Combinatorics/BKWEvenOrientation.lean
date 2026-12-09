import MathPapers.Combinatorics.BKWSixFactorColor
import Mathlib.Data.Nat.Pairing

/-! Pair consecutive incidences at each vertex. The two endpoints of an
edge and each pair of incidences must receive opposite bits. This is a
bipartite edge-colouring problem of maximum degree two. -/
namespace MathPapers.Combinatorics.BKWEvenOrientation
open BKWCut BKWRegularize BKWReference
variable {n m : ℕ}

def rowsAt (G : Multi n m) (x) := (List.finRange m).filter fun e => decide (incident G x e)

theorem rows_mem (G : Multi n m) (x e) : e ∈ rowsAt G x ↔ incident G x e := by simp [rowsAt]

theorem rows_length (G : Multi n m) (x) : (rowsAt G x).length = (star G x).card := by
  have eq : (rowsAt G x).toFinset = star G x := by ext; simp [rows_mem,star]
  rw [← eq]
  exact (List.toFinset_card_of_nodup (show (rowsAt G x).Nodup from (List.nodup_finRange m).filter _)).symm

def edge (p : Fin (m+m)) : Fin m := Fin.addCases id id p

def owner (G : Multi n m) (p : Fin (m+m)) : Fin n := Fin.addCases G.first.get G.second.get p

theorem at_owner (G : Multi n m) (p) : incident G (owner G p) (edge p) := by
  refine Fin.addCases (fun e => ?_) (fun e => ?_) p <;> simp only [incident,owner,edge,Fin.addCases_left,Fin.addCases_right,id_eq,true_or,or_true]

theorem same_port (G : Multi n m) {p q} (ed : edge p = edge q) (ow : owner G p = owner G q) : p = q := by
  revert ed ow
  refine Fin.addCases (fun e => ?_) (fun e => ?_) p <;> refine Fin.addCases (fun f => ?_) (fun f => ?_) q <;>
    simp only [edge,owner,Fin.addCases_left,Fin.addCases_right,id_eq] <;> rintro rfl eq <;>
    first | rfl | exact False.elim (G.distinct _ eq) | exact False.elim (G.distinct _ eq.symm)

def rank (G : Multi n m) (p) := (rowsAt G (owner G p)).idxOf (edge p)

theorem rank_inj (G : Multi n m) {p q} (ow : owner G p = owner G q) (same : rank G p = rank G q) : p = q := by
  apply same_port G _ ow
  have mem := (rows_mem G _ _).mpr (at_owner G p)
  rw [ow] at mem
  have mem' := (rows_mem G _ _).mpr (at_owner G q)
  unfold rank at same
  rw [ow] at same
  let a := rowsAt G (owner G q)
  have ij : (⟨a.idxOf (edge p),List.idxOf_lt_length mem⟩ : Fin a.length) =
      ⟨a.idxOf (edge q),List.idxOf_lt_length mem'⟩ := Fin.ext same
  simpa only [a,List.idxOf_get] using congrArg a.get ij

def address (G : Multi n m) (p) := Nat.pair (owner G p).val (rank G p/2)

def pairs (G : Multi n m) : Graph (m+m) :=
  ⟨Vector.ofFn (fun p => (edge p).val),Vector.ofFn (address G)⟩

theorem two_left (G : Multi n m) (p) : (fibre (pairs G).left Finset.univ p).card ≤ 2 := by
  let f := edge p
  apply (Finset.card_le_card (t := {Fin.castAdd m f,Fin.natAdd m f}) ?_).trans Finset.card_le_two
  intro i
  refine Fin.addCases (fun e => ?_) (fun e => ?_) i <;> intro hi <;>
    have h := (Finset.mem_filter.mp hi).2 <;> change _ = _ at h <;>
    simp only [pairs,row_get,edge,Fin.addCases_left,Fin.addCases_right,id_eq] at h <;>
    have eq : e = f := Fin.ext h <;> simp [eq]

theorem two_right (G : Multi n m) (p) : (fibre (pairs G).right Finset.univ p).card ≤ 2 := by
  rw [← Finset.card_range 2]
  apply Finset.card_le_card_of_injOn (fun i => rank G i % 2) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  intro i hi j hj eq
  have h (z) (hz : z ∈ fibre (pairs G).right Finset.univ p) : owner G z = owner G p ∧ rank G z/2 = rank G p/2 := by
    have := (Finset.mem_filter.mp hz).2
    simpa only [pairs,row_get,address,Nat.pair_eq_pair,Fin.val_inj] using this
  obtain ⟨a,b⟩ := h i hi
  obtain ⟨c,d⟩ := h j hj
  apply rank_inj G (a.trans c.symm)
  change rank G i % 2 = rank G j % 2 at eq
  omega

def orientation (G : Multi n m) := BKWTheoremThree.solve (pairs G) (Vector.replicate _ [false,true])

theorem orientation_correct (G : Multi n m) :
    ∃ q, orientation G = some q ∧ proper (pairs G) Finset.univ q.get := by
  obtain ⟨q,hq,_,pr⟩ := BKWTheoremThree.theorem_3 (pairs G) (Vector.replicate _ [false,true]) (by
    intro e; simpa [Vector.get] using max_le (two_left G e) (two_right G e))
  exact ⟨q,hq,pr⟩

def endpoint (G : Multi n m) (q : Vector Bool (m+m)) (c : Bool) (e) :=
  if q.get (Fin.castAdd m e) = c then G.first.get e else G.second.get e

def incidencePort (q : Vector Bool (m+m)) (c : Bool) (e) :=
  if q.get (Fin.castAdd m e) = c then Fin.castAdd m e else Fin.natAdd m e

theorem port_data (G : Multi n m) {q : Vector Bool (m+m)} (pr : proper (pairs G) Finset.univ q.get) (c e) :
    let p := incidencePort q c e
    edge p = e ∧ owner G p = endpoint G q c e ∧ q.get p = c := by
  have both : q.get (Fin.castAdd m e) ≠ q.get (Fin.natAdd m e) := by
    intro eq
    apply sides_ne e e
    apply pr _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ eq
    left; simp only [pairs,row_get,edge,Fin.addCases_left,Fin.addCases_right,id_eq]
  dsimp only
  by_cases h : q.get (Fin.castAdd m e) = c
  · simp only [incidencePort,edge,owner,endpoint,if_pos h,Fin.addCases_left,id_eq,h,if_true,and_self]
  · have other : q.get (Fin.natAdd m e) = c := by
      cases c <;> cases a : q.get (Fin.castAdd m e) <;> cases b : q.get (Fin.natAdd m e) <;> simp_all
    simp only [incidencePort,edge,owner,endpoint,if_neg h,Fin.addCases_right,id_eq,other,and_self]

def shore (G : Multi n m) (q : Vector Bool (m+m)) (c : Bool) (x : Fin n) :=
  Finset.univ.filter fun e => endpoint G q c e = x

theorem shore_bound (G : Multi n m) {q : Vector Bool (m+m)} (pr : proper (pairs G) Finset.univ q.get)
    (k) (reg : ∀ x, (star G x).card = 2*k) (c x) : (shore G q c x).card ≤ k := by
  rw [← Finset.card_range k]
  have info {e} (he : e ∈ shore G q c x) : owner G (incidencePort q c e) = x :=
    (port_data G pr c e).2.1.trans (Finset.mem_filter.mp he).2
  apply Finset.card_le_card_of_injOn (fun e => rank G (incidencePort q c e)/2) ?_ ?_
  · intro e he
    let p := incidencePort q c e
    have lt := List.idxOf_lt_length ((rows_mem ..).mpr (at_owner G p))
    change rank G p < _ at lt
    rw [rows_length,reg] at lt
    exact Finset.mem_range.mpr (by change rank G p / 2 < k; omega)
  · intro i hi j hj eq
    have same := pr (incidencePort q c i) (Finset.mem_univ _) (incidencePort q c j) (Finset.mem_univ _) (Or.inr (by
      simp only [pairs,row_get,address,info hi,info hj,eq])) ((port_data G pr c i).2.2.trans (port_data G pr c j).2.2.symm)
    exact ((port_data G pr c i).1.symm.trans (congrArg edge same)).trans (port_data G pr c j).1

theorem shore_sum (G : Multi n m) (q : Vector Bool (m+m)) (x) :
    (shore G q false x).card + (shore G q true x).card = (star G x).card := by
  have un : shore G q false x ∪ shore G q true x = star G x := by
    ext e
    cases h : q.get (Fin.castAdd m e) <;> simp only [shore,endpoint,star,incident,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,h,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] <;> tauto
  have dis : Disjoint (shore G q false x) (shore G q true x) := by
    apply Finset.disjoint_left.mpr
    intro e he ht
    have a := (Finset.mem_filter.mp he).2
    have b := (Finset.mem_filter.mp ht).2
    cases h : q.get (Fin.castAdd m e) <;> simp [endpoint,h] at a b <;> first | exact G.distinct e (a.trans b.symm) | exact G.distinct e (b.trans a.symm)
  rw [← Finset.card_union_of_disjoint dis,un]

theorem shore_degree (G : Multi n m) {q : Vector Bool (m+m)} (pr : proper (pairs G) Finset.univ q.get)
    (k) (reg : ∀ x, (star G x).card = 2*k) (c x) : (shore G q c x).card = k := by
  have := shore_bound G pr k reg true x
  have := shore_bound G pr k reg false x
  have sum := shore_sum G q x
  rw [reg] at sum
  cases c <;> omega

end MathPapers.Combinatorics.BKWEvenOrientation
