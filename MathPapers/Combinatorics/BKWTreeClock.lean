import MathPapers.Combinatorics.BKWCoreClock
import MathPapers.Combinatorics.BKWFullAlgorithm

/-! The two nonempty shores partition the input vertex table. Consequently
a recursive computation uses at most 2n−1 pieces for n positive. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace MathPapers.Combinatorics.BKWTreeClock
open BKWMatchingInterface BKWFullAlgorithm BKWInducedTotal BKWCutSearch BKWSixRemainder BKWCut
open BKWBridgeGlue BKWPieceClock BKWCoreClock BKWSixClock BKWVertexClock BKWMachine
variable {n m q : ℕ}

def mass (n : ℕ) := if n = 0 then 1 else 2*n-1

theorem positive_mass (n : ℕ) : 1 ≤ mass n := by unfold mass; split <;> omega

theorem partition_size (s : Fin n → Bool) : (vertices (shore s false)).length+(vertices (shore s true)).length = n := by
  have a : shore s false = fun x => !(s x) := funext (fun z => by cases h : s z <;> simp [shore,h])
  have b : shore s true = s := funext (fun z => by cases h : s z <;> simp [shore,h])
  rw [a,b]
  unfold vertices
  have len := List.length_eq_length_filter_add (l := List.finRange n) s
  rw [List.length_finRange] at len; omega

theorem mass_split (s : Fin n → Bool) (both : ∀ b, ∃ x, s x = b) :
    mass n = mass (vertices (shore s false)).length + mass (vertices (shore s true)).length + 1 := by
  have pos (b) : 0 < (vertices (shore s b)).length := by
    obtain ⟨x,hx⟩ := both b
    have mem := (member (shore s b) x).mpr (by simp [shore,hx])
    exact List.length_pos_of_mem mem
  have := pos false; have := pos true; have := partition_size s
  simp only [mass,if_neg (by omega : n ≠ 0),if_neg (by omega : (vertices (shore s false)).length ≠ 0),
    if_neg (by omega : (vertices (shore s true)).length ≠ 0)]; omega

def assembly (q : ℕ) := joinCap q+4*phase q+5

def combineM (G : Multi n m) (D : ℕ) (s : Fin n → Bool) (l r) (q : ℕ) (hk : budget D ≤ q) :
    Meter (assembly q) (combine G D s l r) := by
  cases l with
  | none => exact up (charge 1 none) (by unfold assembly; omega)
  | some l =>
    cases r with
    | none => exact up (charge 1 none) (by unfold assembly; omega)
    | some r =>
      let base : Fin (budget D) := ⟨0,by unfold budget; omega⟩
      let run := bindM (scan q (liftRows G (shore s false) base l)) fun w₀ =>
        bindM (scan q (liftRows G (shore s true) base r)) fun w₁ =>
          joinM G s (fun b => if b then w₁ else w₀) q hk
      exact up run (by unfold assembly; omega)

def localCap (q t : ℕ) := cutCap q + coreCap q t + assembly q + 4*phase q + 10

def certify (w : Meter k x) : Meter k (⟨x,rfl⟩ : {v // v = x}) :=
  ⟨⟨⟨w.value,w.agrees⟩,w.clock,w.bounded⟩,Subtype.ext w.agrees⟩

def runM (d : Decision) (D) (two : 2 ≤ D) (q t) :
    (fuel : ℕ) → {i j : ℕ} → (G : Multi i j) → width (i+j+D) ≤ q →
    Meter (mass i*localCap q t) (run d D two fuel G)
  | 0,i,_,_,_ => up (charge 1 none) (by
      have := positive_mass i; have : 1 ≤ localCap q t := by unfold localCap; omega
      simpa only [one_mul] using Nat.mul_le_mul ‹1 ≤ mass i› this)
  | fuel+1,i,j,G,lim => by
    have raw := (sizes G D lim).2.2
    have pal : budget D ≤ q := by
      have size := lim
      have lw : 2*D+2 ≤ width (i+j+D) := by unfold width; ring_nf; omega
      unfold budget; omega
    let overhead := cutCap q+1
    have seg : localCap q t ≤ mass i*localCap q t := by simpa using Nat.mul_le_mul_right (localCap q t) (positive_mass i)
    have enough : cutCap q+1 + coreCap q t ≤ mass i*localCap q t := le_trans (by unfold localCap; omega) seg
    let room := mass i*localCap q t-overhead
    let pick (ch : {x // x = cuts G}) : Meter room (match ch.val with
        | none => BKWCoreAlgorithm.solve d G D two
        | some T => let s := side T
                    combine G D s (run d D two fuel (induced G (shore s false))) (run d D two fuel (induced G (shore s true)))) := by
      rcases ch with ⟨ch,hc⟩
      cases ch with
      | none =>
        apply up (BKWCoreClock.runM d G D two q t lim)
        dsimp only [room,overhead]; omega
      | some T =>
        let s := side T
        have both := (found G hc.symm).1
        have len := partition_size s
        have child (b : Bool) : width ((vertices (shore s b)).length + (ids (delete G (shore s b))).length + D) ≤ q := by
          have h : (vertices (shore s b)).length ≤ i := by cases b <;> omega
          have r := BKWSixClock.remaining_le (delete G (shore s b))
          exact (width_mono (by omega)).trans lim
        let childM (b : Bool) := bindM (scan q (induced G (shore s b))) (fun H => runM d D two q t fuel H (child b))
        let go := bindM (childM false) (fun l => bindM (childM true) (fun r => combineM G D s l r q pal))
        apply up go
        dsimp only [room,overhead]
        rw [mass_split s both,Nat.add_mul,Nat.add_mul,one_mul]
        unfold localCap
        omega
    let start := certify (cutM G q (by omega) (by omega))
    refine up (retag (bindM start pick) ?_) ?_
    · cases h : cuts G <;> simp [h,run]
    · dsimp only [room,overhead]; omega

end MathPapers.Combinatorics.BKWTreeClock
