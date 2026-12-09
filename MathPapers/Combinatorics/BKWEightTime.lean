import MathPapers.Combinatorics.BKWTheoremEight
import MathPapers.Combinatorics.BKWSevenSearchTime

/-! Sequential clock on the finite endpoint tables. A rectangular pass
covers only local finite-set operations. Floods, bridge tests, edge deletion,
and master peeling each receive their own loop. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWEightTime
open Finset BKWCut BKWVertexGraph BKWVertexClock BKWSixClock BKWSevenSearchTime
open BKWEightReach BKWEightCycles BKWEightConfigurations BKWEightMasters BKWEightAlternating BKWTheoremEight
variable {n m q : ℕ}

def fillM (G : Multi n m) (A : Finset (Fin m)) (e) (q : ℕ) :
    (j : ℕ) → (S : Nodes n) → Meter (iterCap j (phase q)) (fill (broken G A e) j S)
  | 0,S => up (charge 1 S) (by simp [iterCap])
  | j+1,S => up (bindM (scan q (BKWEightReach.grow (broken G A e) S)) (fillM G A e q j))
      (by simp only [iterCap,Nat.succ_mul]; omega)

def bridgeCap (q : ℕ) := iterCap q (phase q)+phase q+1

def loopM (G : Multi n m) (A : Finset (Fin m)) (e) (hn : n≤q) : Meter (bridgeCap q) (loopAt G A e) := by
  let run := up (fillM G A e q n {G.first.get e}) (show iterCap n (phase q) ≤ iterCap q (phase q)
    from Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
  exact bindM run fun S => scan q (decide (e∈A ∧ G.second.get e∈S))

def anyM (p : α → Bool) (work : ∀ a, Meter c (p a)) : (xs : List α) → Meter (passes xs.length c) (xs.any p)
  | [] => up (charge 1 false) (by simp [passes])
  | a::xs => by
    let cont (v : Bool) : Meter (passes xs.length c) (v || xs.any p) := by
      cases v with
      | false => exact anyM p work xs
      | true => exact up (charge 1 true) (by simp [passes,Nat.succ_mul]; omega)
    exact up (bindM (work a) cont) (by simp only [List.length_cons,passes,Nat.succ_mul]; omega)

def testCap (q : ℕ) := phase q+passes q (bridgeCap q)+1

def testM (G : Multi n m) (A : Finset (Fin m)) (hn : n≤q) (hm : m≤q) : Meter (testCap q) (test G A) := by
  let xs : {xs : List (Fin m) // xs.length≤q} := ⟨List.finRange m,by simpa using hm⟩
  exact bindM (scan q xs) fun ys => up (anyM _ (fun e => loopM G A e hn) ys.val)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ys.property 1))

def shrinkStep (q : ℕ) := phase q+testCap q+phase q+4

def shrinkM (G : Multi n m) (hn : n≤q) (hm : m≤q) (xs : List (Fin m)) (A : Finset (Fin m)) :
    Meter (iterCap xs.length (shrinkStep q)) (shrink G xs A) := by
  induction xs generalizing A with
  | nil => exact up (charge 1 A) (by simp [iterCap])
  | cons e xs ih =>
    let drop := A.erase e
    let step := bindM (scan q drop) fun B => bindM (testM G B hn hm) fun ok => scan q (if ok then B else A)
    exact up (bindM step ih) (by simp only [List.length_cons,iterCap,Nat.succ_mul,shrinkStep]; omega)

def cycleCap (q : ℕ) := phase q+testCap q+phase q+iterCap q (shrinkStep q)+phase q+5

def cycleM (G : Multi n m) (U) (hn : n≤q) (hm : m≤q) : Meter (cycleCap q) (findCycle G U) := by
  let xs : {xs : List (Fin m) // xs.length≤q} := ⟨List.finRange m,by simpa using hm⟩
  let body (A : Finset (Fin m)) (b : Bool) : Meter (phase q+iterCap q (shrinkStep q)+1+phase q+1)
      (if b then some (shrink G (List.finRange m) A) else none) := by
    cases b with
    | false => exact up (charge 1 none) (by omega)
    | true =>
      let s := bindM (scan q xs) fun ys => up (shrinkM G hn hm ys.val A)
        (show iterCap ys.val.length (shrinkStep q) ≤ iterCap q (shrinkStep q) from
          Nat.mul_le_mul_right _ (Nat.add_le_add_right ys.property 1))
      exact bindM s fun C => scan q (some C)
  exact up (bindM (scan q (cut G U)) fun A => bindM (testM G A hn hm) (body A)) (by unfold cycleCap; omega)

def masterStep (q : ℕ) := phase q+passes q (phase q)+phase q+4

def peelM (G : Multi n m) (hn : n≤q) : (j : ℕ) → (U : Nodes n) → Meter (iterCap j (masterStep q)) (peel G j U)
  | 0,U => up (charge 1 U) (by simp [iterCap])
  | j+1,U => by
    let xs : {xs : List (Fin n) // xs.length≤q} := ⟨List.finRange n,by simpa using hn⟩
    let pred := fun w => decide ((nbr G U w).Nonempty ∧ ¬accepts G U w)
    let query := bindM (scan q xs) fun ys => findM ys.val pred (fun w => scan q (pred w)) ys.property
    let cont (o : Option (Fin n)) : Meter (phase q+iterCap j (masterStep q)+1)
        (match o with | none => U | some w => peel G j (U \ nbr G U w)) := by
      cases o with
      | none => exact up (charge 1 U) (by omega)
      | some w => exact bindM (scan q (U \ nbr G U w)) (peelM G hn j)
    exact up (bindM query cont) (by simp only [iterCap,Nat.succ_mul,masterStep]; omega)

def coreCap (q : ℕ) := phase q+iterCap q (masterStep q)+1+phase q+1
def fullCap (q : ℕ) := phase q+passes q (phase q)+1+phase q+cycleCap q+1+coreCap q+4

def run (G : Multi n m) : Meter (fullCap (n+m)) (search G) := by
  let q := n+m
  have hn : n≤q := by dsimp [q]; omega
  have hm : m≤q := by dsimp [q]; omega
  let xs : {xs : List (Fin m) // xs.length≤q} := ⟨List.finRange m,by simpa using hm⟩
  let lightRun := bindM (scan q xs) fun ys => findM ys.val (fun e => decide (light G e))
    (fun e => scan q (decide (light G e))) ys.property
  let endRun := bindM (scan q (low G)) fun U => up (peelM G hn n U) (show iterCap n (masterStep q) ≤ iterCap q (masterStep q)
    from Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
  let alt : Meter (coreCap q) (if (core G).Nonempty then some (Witness.alternator (core G) : Witness n m) else none) :=
    bindM endRun fun U => scan q (if U.Nonempty then some (Witness.alternator U : Witness n m) else none)
  let c (o : Option (Finset (Fin m))) : Meter (coreCap q) (match o with
    | some C => some (Witness.cycle C : Witness n m) | none => if (core G).Nonempty then some (.alternator (core G)) else none) := by
    cases o with
    | none => exact alt
    | some C => exact up (charge 1 _) (by unfold coreCap; omega)
  let branch (o : Option (Fin m)) : Meter (phase q+cycleCap q+1+coreCap q+1)
      (match o with | some e => some (Witness.edge e) | none => match findCycle G (BKWEightEuler.twos G) with
      | some C => some (.cycle C) | none => if (core G).Nonempty then some (.alternator (core G)) else none) := by
    cases o with
    | some e => exact up (charge 1 _) (by omega)
    | none => exact bindM (bindM (scan q (BKWEightEuler.twos G)) fun U => cycleM G U hn hm) c
  exact up (bindM lightRun branch) (by change _ ≤ fullCap q; unfold fullCap; omega)

theorem agrees (G : Multi n m) : (run G).value=search G := (run G).agrees

theorem polynomial (q : ℕ) : fullCap q ≤ 10^7*(q+1)^11 := by
  unfold fullCap coreCap masterStep cycleCap shrinkStep testCap bridgeCap passes phase iterCap
  ring_nf
  omega

theorem time_bound (G : Multi n m) : (run G).clock () ≤ 10^7*(n+m+1)^11 :=
  (run G).bounded.trans (polynomial _)

end MathPapers.Combinatorics.BKWEightTime
