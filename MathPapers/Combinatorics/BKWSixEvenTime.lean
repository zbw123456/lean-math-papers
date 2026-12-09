import MathPapers.Combinatorics.BKWSixClock

/-! Clocks for producing the two-factor, colouring its two-pass maximal
extension, colouring the complementary edges and restricting the result. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace MathPapers.Combinatorics.BKWSixEvenTime
open BKWCut BKWMachine BKWVariableLists BKWVertexClock BKWTotalTime BKWSixClock
open BKWSixSubgraph BKWSixRemainder BKWSixFactorColor BKWSixEvenColor BKWEvenFactor
open BKWEvenOrientation BKWSixCompletion
variable {n m q : ℕ}

def factorRun (G : Multi n m) (k) (pos : 0 < k) (hm : 6*m ≤ q) (hk : m+m*k ≤ q) :
    Meter (6*phase q+5) (twoFactor G k pos) := by
  let L : Input (m+m) Bool := Vector.replicate _ [false,true]
  have en := entry_bound L 2 (by simp [L,Vector.get])
  let start := bindM (scan q (pairs G)) (fun B => up (bipM B L (q := q) (by omega)) (phase_caps (le_refl q)).2.2.1)
  let cont (o : Option (Vector Bool (m+m))) : Meter (4*phase q+3)
      (o.bind (fun c => (paint G c k).map (fun w => selectColor w ⟨0,pos⟩))) := by
    cases o with
    | none => exact up (charge 1 none) (by omega)
    | some c =>
      let K : Input m (Fin k) := Vector.replicate _ (List.finRange k)
      have ent := entry_bound K k (by simp [K,Vector.get])
      let lists := scan q (show {T : Input m (Fin k) // m+entryCount T ≤ q} from ⟨K,by omega⟩)
      let paintRun := bindM (scan q (directed G c)) fun B => bindM lists
        (fun T => up (bipM B T.val T.property) (phase_caps (le_refl q)).2.2.1)
      exact up (bindM paintRun (fun w => scan q (w.map (fun v => selectColor v ⟨0,pos⟩)))) (by omega)
  exact up (bindM start cont) (by omega)

def greedyM (G : Multi n m) {D} (h : 4 ≤ D) (hn : n ≤ q) :
    Meter (3*phase q+2) (highColors G D h).get := by
  let L := upperLists n D
  let p := bindM (scan q L) (fun T => up (drainM G q T n Finset.univ) (phase_caps hn).2.2.2)
  exact up (bindM p fun a => scan q (Vector.ofFn (fun x => (a.get x).getD ⟨0,by unfold budget; omega⟩)).get) (by omega)

def sideM (G : Multi n m) (S : Edges m) (hn : n ≤ q) : Meter (3*phase q+2) (highSide G S) := by
  let a := bindM (scan q (remaining G (exclude S))) (fun H => partitionRun H q hn)
  exact up (bindM a fun s => scan q (fun x => (⟨(s.get x).toNat,by cases s.get x <;> decide⟩ : Fin (budget 2-2)))) (by omega)

/-- Bounds every expanded graph table and colour-list input used by either solver. -/
def size (n m D : ℕ) := 32*(n+m+D+1)^3

theorem limits (G : Multi n m) (D : ℕ) :
    let M := m+m+(joins (deficit G D)).length
    let q := size n m D
    n+n+M+M*budget D ≤ q ∧ 6*M ≤ q ∧ M+M*D ≤ q := by
  intro M q
  have sm : M ≤ m+m+n*D := Nat.add_le_add_left (join_length _ D (fun _ => Nat.sub_le ..)) _
  have pal : budget D ≤ 2*D+1 := by unfold budget; omega
  have big := Nat.mul_le_mul sm pal
  have triple := Nat.mul_le_mul_left 6 sm
  have small := Nat.mul_le_mul_right D sm
  dsimp only [q,size]
  ring_nf at big small triple sm ⊢
  omega

def full (q : ℕ) := 40*phase q+2*growCap q+40

def evenRun (G : Multi n m) (k) (h : 2 ≤ k) : Meter (full (size n m (2*k))) (evenColor G k h) := by
  let D := 2*k
  let q := size n m D
  let d := deficit G D
  let M := m+m+(joins d).length
  let H := complete G d
  obtain ⟨lim,six,km⟩ := limits G D
  change n+n+M+M*budget D ≤ q at lim
  change 6*M ≤ q at six
  change M+M*D ≤ q at km
  have hk : M+M*k ≤ q := (Nat.add_le_add_left (Nat.mul_le_mul_left M (by dsimp [D]; omega : k ≤ D)) M).trans km
  let run (H' : Multi (n+n) M) :=
    bindM (factorRun H' k (by omega) six hk) (fun (t : Option (Vector Bool M)) =>
      (show Meter (factorCap q) (t.bind (colorFactor H' D (by dsimp [D]; omega))) from by
        cases t with
        | none => exact up (charge 1 none) (by unfold factorCap; omega)
        | some T => exact factorM H' (D := D) (by dsimp [D]; omega) T (fun _ => (highColors H' D (by dsimp [D]; omega)).get) (fun _ => greedyM H' (by dsimp [D]; omega) (by omega)) lim))
  change Meter (full q) _
  let paintRun := bindM (scan q H) run
  exact up (bindM paintRun fun w => scan q (w.map (restrictColor d))) (by unfold full factorCap; omega)

def twoRun (G : Multi n m) : Meter (full (size n m 2)) (degreeTwo G) := by
  let q := size n m 2
  let d := deficit G 2
  let H := complete G d
  have lim := (limits G 2).1
  change n+n+_+_*budget 2 ≤ q at lim
  change Meter (full q) _
  let run (H' : Multi (n+n) (m+m+(joins d).length)) :=
    factorM H' (D := 2) (by decide) (Vector.replicate _ true) (highSide H') (fun S => sideM H' S (by omega)) lim
  exact up (bindM (bindM (scan q H) run) fun w => scan q (w.map (restrictColor d))) (by unfold full factorCap; omega)

theorem full_polynomial (n m D : ℕ) : full (size n m D) ≤ 10^23*(n+m+D+2)^27 := by
  let a := n+m+D+1
  have pos : 1 ≤ a := by dsimp [a]; omega
  have one : 1 ≤ a^3 := Nat.one_le_pow _ _ pos
  have h : size n m D+1 ≤ 33*a^3 := by change 32*a^3+1 ≤ _; omega
  have le : full (size n m D) ≤ 5000000*(size n m D+1)^9 := by
    unfold full growCap iterCap phase
    generalize size n m D = z
    ring_nf
    omega
  apply le.trans
  calc 5000000*(size n m D+1)^9 ≤ 5000000*(33*a^3)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 9)
       _ ≤ 10^23*a^27 := by ring_nf; omega
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [a]; omega) 27)

theorem even_time (G : Multi n m) (k) (h : 2 ≤ k) :
    (evenRun G k h).clock () ≤ 10^23*(n+m+2*k+2)^27 := (evenRun G k h).bounded.trans (full_polynomial ..)

theorem two_time (G : Multi n m) :
    (twoRun G).clock () ≤ 10^23*(n+m+2+2)^27 := (twoRun G).bounded.trans (full_polynomial ..)

end MathPapers.Combinatorics.BKWSixEvenTime
