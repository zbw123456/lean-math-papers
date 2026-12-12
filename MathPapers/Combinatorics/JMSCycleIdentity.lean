import MathPapers.Combinatorics.JMSCycleTerm

/-! Local expansion over an arbitrary commutative ring. -/
namespace MathPapers.Combinatorics.JMSCycleIdentity
open Finset JMSCycleTerm
variable {R : Type*} [CommRing R]

def block (a u v b t : R) :=
  (a-v)*(u-v)*(u-b)*(v-b)*(t-u)*(t-v)*(t-b)

def mon (a u v b t : R) (r : Term) :=
  ((row r).sign : R)*a^(row r).a*u^(row r).u*v^(row r).v*b^(row r).b*t^(row r).t

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem expansion (a u v b t : R) :
    block a u v b t = ∑ r : Term, mon a u v b t r := by
  unfold Term
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [block,mon,row,Fin.succ]
  ring

end MathPapers.Combinatorics.JMSCycleIdentity
