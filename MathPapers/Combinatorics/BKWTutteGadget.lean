import MathPapers.Combinatorics.BKWTuttePorts
import MathPapers.Combinatorics.BKWTutteCuts
import MathPapers.Combinatorics.BKWTutteMatching

/-! Tutte's port graph has integer weighted degree D. If an odd cut is
lighter than D then it is precisely the lift of a one-edge cut. -/
namespace MathPapers.Combinatorics.BKWTutteGadget
open Finset SimpleGraph BKWCut BKWTuttePorts
variable {n m : ℕ}

abbrev Link (m : ℕ) := Fin m ⊕ (Port m × Bool)

def start : Link m → Node n m
  | .inl e => .inl (e,false)
  | .inr p => .inl p.1

def stop (G : Multi n m) : Link m → Node n m
  | .inl e => .inl (e,true)
  | .inr p => .inr (atVertex G p.1,p.2)

def mass (D : ℕ) : Link m → ℕ
  | .inl _ => D-2
  | .inr _ => 1

def graph (G : Multi n m) : SimpleGraph (Node n m) where
  Adj := allowed G
  symm := by
    rintro (⟨e,b⟩ | u) (⟨f,c⟩ | v) h
    · change (f,c) = (e,!b) at h
      cases h; simp [allowed,opp]
    · exact h
    · exact h
    · exact h.elim
  loopless := by
    rintro (⟨e,b⟩ | u)
    · cases b <;> simp [allowed,opp]
    · exact id

theorem link_adj (G : Multi n m) (i : Link m) : (graph G).Adj (start i) (stop G i) := by
  cases i <;> rfl

theorem owner_count (G : Multi n m) (v) : (∑ p : Port m, if atVertex G p = v then 1 else 0) = (star G v).card := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,star,card_filter]
  apply sum_congr rfl
  intro e _
  have := G.distinct e
  simp only [atVertex,if_true,if_false,incident,Bool.false_eq_true]
  by_cases a : G.first.get e = v <;> by_cases b : G.second.get e = v <;>
    simp_all [eq_comm]

theorem weighted_degree (G : Multi n m) (D) (two : 2 ≤ D) (reg : ∀ x, (star G x).card = D) (u) :
    BKWTutteCuts.deg start (stop G) (mass D) u = D := by
  classical
  rcases u with ⟨e,b⟩ | ⟨v,b⟩
  · cases b <;> simp [-Finset.sum_boole,BKWTutteCuts.deg,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      start,stop,mass,Prod.mk.injEq,Finset.sum_add_distrib] <;> omega
  · have eq := owner_count G v
    rw [reg] at eq
    cases b <;> simp only [BKWTutteCuts.deg,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      start,stop,mass,Sum.inl_ne_inr,Sum.inr.injEq,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_true,and_false,if_true,if_false,zero_add,add_zero,Finset.sum_const_zero] <;>
      simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using eq

def gap {V} [DecidableEq V] (A : Finset V) (x y : V) : ℕ := if (x ∈ A ↔ y ∈ A) then 0 else 1

def paired (A : Finset (Node n m)) := ∑ e : Fin m, gap A (.inl (e,false)) (.inl (e,true))

def slots (G : Multi n m) (A : Finset (Node n m)) (p : Port m) :=
  gap A (.inl p) (.inr (atVertex G p,false)) + gap A (.inl p) (.inr (atVertex G p,true))

theorem cut_formula (G : Multi n m) (D) (A : Finset (Node n m)) :
    BKWTutteCuts.cut start (stop G) (mass D) A = paired A*(D-2) + ∑ p, slots G A p := by
  classical
  rw [BKWTutteCuts.cut,Fintype.sum_sum_type,paired,Finset.sum_mul,Fintype.sum_prod_type]
  congr 1
  · apply sum_congr rfl
    intro e _; simp only [start,stop,mass,gap]; split <;> simp
  · apply sum_congr rfl
    intro p _; rw [Fintype.sum_bool]; simp [start,stop,mass,slots,gap,Nat.add_comm]

theorem no_split (G : Multi n m) (D) (reg : ∀ x, (star G x).card = D) {A : Finset (Node n m)}
    (small : BKWTutteCuts.cut start (stop G) (mass D) A < D) (v : Fin n) :
    Sum.inr (v,false) ∈ A ↔ Sum.inr (v,true) ∈ A := by
  classical
  by_contra split
  have le : (∑ p : Port m, if atVertex G p = v then 1 else 0) ≤ ∑ p, slots G A p := by
    apply sum_le_sum; intro p _
    by_cases h : atVertex G p = v
    · by_cases a : Sum.inl p ∈ A <;> by_cases b : Sum.inr (v,false) ∈ A <;> by_cases c : Sum.inr (v,true) ∈ A <;>
        simp_all [slots,gap]
    · simp [h]
  rw [owner_count,reg] at le
  rw [cut_formula] at small
  omega

theorem odd_pairs {A : Finset (Node n m)} (odd : Odd A.card)
    (same : ∀ v, Sum.inr (v,false) ∈ A ↔ Sum.inr (v,true) ∈ A) : Odd (paired A) := by
  classical
  let bit := fun x : Node n m => if x ∈ A then 1 else 0
  have count : (∑ x, bit x) = A.card := by simp [bit]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at count
  let both := fun e : Fin m => if Sum.inl (e,false) ∈ A ∧ Sum.inl (e,true) ∈ A then 1 else 0
  have pair (e : Fin m) : (∑ b : Bool, bit (.inl (e,b))) =
      gap A (.inl (e,false)) (.inl (e,true))+2*both e := by
    rw [Fintype.sum_bool]
    by_cases a : Sum.inl (e,false) ∈ A <;> by_cases b : Sum.inl (e,true) ∈ A <;> simp [Fintype.sum_bool,bit,gap,both,a,b]
  have site (v : Fin n) : (∑ b : Bool, bit (.inr (v,b))) = 2*bit (.inr (v,true)) := by
    rw [Fintype.sum_bool]
    by_cases h : Sum.inr (v,true) ∈ A <;> simp [bit,same,h]
  simp_rw [pair,site] at count
  rw [sum_add_distrib,← mul_sum,← mul_sum] at count
  change paired A + 2*_ + 2*_ = _ at count
  rw [Nat.odd_iff] at odd ⊢
  omega

theorem aligned (G : Multi n m) (D) (three : 3 ≤ D) (reg : ∀ x, (star G x).card = D)
    {A : Finset (Node n m)} (odd : Odd A.card) (small : BKWTutteCuts.cut start (stop G) (mass D) A < D) :
    paired A = 1 ∧ ∀ p : Port m, Sum.inl p ∈ A ↔ Sum.inr (atVertex G p,false) ∈ A := by
  classical
  have same := no_split G D reg small
  obtain ⟨k,hk⟩ := odd_pairs odd same
  rw [cut_formula] at small
  have one : paired A = 1 := by
    by_contra ne
    have le := Nat.mul_le_mul_right (D-2) (by omega : 3 ≤ paired A)
    omega
  rw [one,one_mul] at small
  refine ⟨one,?_⟩
  intro p
  have le := Finset.single_le_sum (f := slots G A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  by_contra fail
  have twice : slots G A p = 2 := by simp [slots,gap,← same,fail]
  rw [twice] at le
  omega


def cutEdges (G : Multi n m) (b : Fin n → Bool) :=
  Finset.univ.filter fun e => b (G.first.get e) ≠ b (G.second.get e)

def oneBridge (G : Multi n m) := ∃ B : Finset (Fin m), B.card ≤ 1 ∧
  ∀ c : Fin n → Bool, (cutEdges G c).card = 1 → cutEdges G c ⊆ B

theorem has_matching (G : Multi n m) (D) (three : 3 ≤ D) (reg : ∀ x, (star G x).card = D) (bridges : oneBridge G) :
    ∃ mate, BKWTuttePorts.perfect G mate := by
  classical
  obtain ⟨B,hB,bridge⟩ := bridges
  let ends := fun e : Fin m => ({Sum.inl (e,false),Sum.inl (e,true)} : Finset (Node n m))
  let bad := B.biUnion ends
  have few : bad.card ≤ 2 := by
    have le := Finset.card_biUnion_le (s := B) (t := ends)
    have lim := sum_le_sum (s := B) (g := fun _ => 2) (fun e _ => (Finset.card_le_two : (ends e).card ≤ 2))
    simp only [sum_const,nsmul_eq_mul] at lim
    exact (le.trans lim).trans (show B.card*2 ≤ 2 by omega)
  have cutOk (A : Finset (Node n m)) (odd : Odd A.card) :
      D ≤ BKWTutteCuts.cut start (stop G) (mass D) A + 2*(A ∩ bad).card := by
    by_cases small : BKWTutteCuts.cut start (stop G) (mass D) A < D
    · obtain ⟨one,agree⟩ := aligned G D three reg odd small
      let c := fun x : Fin n => decide (Sum.inr (x,false) ∈ A)
      have equiv (e) : c (G.first.get e) ≠ c (G.second.get e) ↔ ¬(Sum.inl (e,false) ∈ A ↔ Sum.inl (e,true) ∈ A) := by
        have a := agree (e,false)
        have b := agree (e,true)
        simp only [atVertex,Bool.false_eq_true,if_false,if_true] at a b
        simp [c,a,b,decide_eq_decide]
      have size : (cutEdges G c).card = 1 := by
        rw [← one,cutEdges,card_filter,paired]
        apply sum_congr rfl
        intro e _
        simp [equiv,gap,ite_not]
      obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (cutEdges G c).card)
      have eb := bridge c size he
      have ne := (equiv e).mp (Finset.mem_filter.mp he).2
      have meet : (A ∩ bad).Nonempty := by
        by_cases a : Sum.inl (e,false) ∈ A
        · exact ⟨_,mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨e,eb,by simp [ends]⟩⟩⟩
        · have b : Sum.inl (e,true) ∈ A := Classical.byContradiction fun h => ne (by simp [a,h])
          exact ⟨_,mem_inter.mpr ⟨b,mem_biUnion.mpr ⟨e,eb,by simp [ends]⟩⟩⟩
      have := Finset.card_pos.mpr meet
      rw [cut_formula,one,one_mul]
      omega
    · omega
  have even : Even (Fintype.card (Node n m)) := by simp [Node,Port,Slot,Fintype.card_sum,Fintype.card_prod]; exact ⟨m+n,by omega⟩
  obtain ⟨M,pm⟩ := (BKWTutteMatching.tutte (G := graph G)).mpr
    (BKWTutteCuts.no_violator (graph G) start (stop G) (mass D) (link_adj G) D three
      (weighted_degree G D (by omega) reg) even bad few cutOk)
  choose mate hm using (fun x => (pm.1 (pm.2 x)).exists)
  exact ⟨mate,fun x => (hm x).adj_sub,fun x => pm.1.eq_of_adj_right (hm (mate x)).symm (hm x)⟩

theorem regular_factor (G : Multi n m) (D) (three : 3 ≤ D) (reg : ∀ x, (star G x).card = D) (bridges : oneBridge G) :
    ∃ T, BKWTuttePorts.factor G T := by
  obtain ⟨mate,h⟩ := has_matching G D three reg bridges
  exact ⟨extract mate,extract_correct G h⟩

end MathPapers.Combinatorics.BKWTutteGadget
