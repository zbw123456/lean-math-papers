import MathPapers.Combinatorics.BKWThreeFullResidual

namespace MathPapers.Combinatorics.BKWThreeFullForce
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed

open BKWThreeFullResidual

def leaks (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (x y : Fin n) :=
  ∃ e, incident G x e ∧ incident G y e ∧ ∃ c∈E.get e, c∉(V.get x).toFinset ∩ (V.get y).toFinset

theorem extra_four (G : Multi n m) (V : Input n ℕ) (w : Vector ℕ m) (y) (e)
    (hy : incident G y e) (out : w.get e∉(V.get y).toFinset)
    (room : (star G y).card+3≤(V.get y).toFinset.card) :
    4≤((residual G V w).get y).toFinset.card := by
  let P := (V.get y).toFinset
  let Q := used G w y
  have eq : ((residual G V w).get y).toFinset=P \ Q := by
    ext c
    simp [P,Q,residual_mem]
  rw [eq]
  have sum := card_sdiff_add_card_inter P Q
  have deg : Q.card≤(star G y).card := card_image_le
  have strict : (P ∩ Q).card<Q.card := card_lt_card ⟨inter_subset_right,fun sub =>
    out (mem_inter.mp (sub (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩))).1⟩
  change _≤P.card at room
  omega


theorem duo (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (E : Input m ℕ) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (x u y v : Fin n) (sx : s x=false) (su : s u=false) (sy : s y=true) (sv : s v=true)
    (ux : u≠x) (vy : v≠y)
    (e f) (xe : incident G x e) (ye : incident G y e) (uf : incident G u f) (vf : incident G v f)
    (c d : ℕ) (ce : c∈E.get e) (df : d∈E.get f) :
    ∃ w, coloring G E w ∧ w.get e=c ∧ w.get f=d := by
  have neq (i) (a : incident G i e) (b : incident G i f) : False := by
    have ax : i=x ∨ i=y := by
      rcases ends G x y e (by intro h; rw [h,sy] at sx; contradiction) xe ye with ⟨p,q⟩|⟨p,q⟩ <;>
        simp only [incident,p,q] at a <;> tauto
    have bu : i=u ∨ i=v := by
      rcases ends G u v f (by intro h; rw [h,sv] at su; contradiction) uf vf with ⟨p,q⟩|⟨p,q⟩ <;>
        simp only [incident,p,q] at b <;> tauto
    rcases ax with rfl|rfl <;> rcases bu with rfl|rfl <;> simp_all
  let row : Bool → Fin m := fun i => if i then e else f
  have ind : BKWFourBankMatch.independent G row := by
    intro i j k p q
    cases i <;> cases j
    · rfl
    · exact (neq k q p).elim
    · exact (neq k p q).elim
    · rfl
  obtain ⟨w,ok,eq⟩ := BKWFourBankMatch.force G s bp E he row ind (fun i => if i then c else d)
    (by intro i; cases i; exact df; exact ce)
  exact ⟨w,ok,eq true,eq false⟩

end MathPapers.Combinatorics.BKWThreeFullForce
