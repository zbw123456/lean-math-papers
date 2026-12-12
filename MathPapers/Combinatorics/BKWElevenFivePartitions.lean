import MathPapers.Combinatorics.BKWTenFiveTransfer
import Mathlib.Data.Fin.Tuple.Sort

/-! Completing a five-by-six table to row sum five. Order the columns by
the multiplicity of the missing cell and match rows by their fibres. -/
namespace MathPapers.Combinatorics.BKWElevenFivePartitions
open Finset BKWTenFourMaximal
abbrev I := Fin 5
abbrev J := Fin 6
abbrev Kind := Fin 7

def missing : Kind → I → J :=
  ![![0,0,0,0,0],![0,0,0,0,1],![0,0,0,1,1],![0,0,0,1,2],![0,0,1,1,2],![0,0,1,2,3],![0,1,2,3,4]]

def frequency (f : I → J) (j : J) := (univ.filter (fun i => f i=j)).card

set_option maxHeartbeats 600000 in
theorem seven (a b c d e f : ℕ) (ab : b≤a) (bc : c≤b) (cd : d≤c) (de : e≤d) (ef : f≤e)
    (s : a+b+c+d+e+f=5) : ∃ h : Kind, frequency (missing h) = ![a,b,c,d,e,f] := by
  have choices : a=5 ∨ a=4 ∨ a=3 ∧ b=2 ∨ a=3 ∧ b=1 ∨ a=2 ∧ b=2 ∨ a=2 ∧ b=1 ∨ a=1 := by omega
  rcases choices with h|h|h|h|h|h|h
  · have eq : a=5 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨0,by funext j; fin_cases j <;> decide⟩
  · have eq : a=4 ∧ b=1 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨1,by funext j; fin_cases j <;> decide⟩
  · have eq : a=3 ∧ b=2 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨2,by funext j; fin_cases j <;> decide⟩
  · have eq : a=3 ∧ b=1 ∧ c=1 ∧ d=0 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨3,by funext j; fin_cases j <;> decide⟩
  · have eq : a=2 ∧ b=2 ∧ c=1 ∧ d=0 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨4,by funext j; fin_cases j <;> decide⟩
  · have eq : a=2 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=0 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨5,by funext j; fin_cases j <;> decide⟩
  · have eq : a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=0 := by omega
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨6,by funext j; fin_cases j <;> decide⟩

theorem classify (f : I → J) :
    ∃ (h : Kind) (r : I ≃ I) (c : J ≃ J), ∀ i, f (r i)=c (missing h i) := by
  let c := Tuple.sort (fun j => OrderDual.toDual (frequency f j))
  let v := frequency f ∘ c
  have mono : Antitone v := Tuple.monotone_sort (fun j => OrderDual.toDual (frequency f j))
  have s : ∑ i, v i=5 := by
    simp only [v,Function.comp_apply]
    rw [Equiv.sum_comp]
    exact (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm.trans
      (by simp [I])
  have total : v 0+v 1+v 2+v 3+v 4+v 5=5 := by
    simp [J,Fin.sum_univ_succ] at s
    simpa [Nat.add_assoc] using s
  obtain ⟨h,hh⟩ := seven _ _ _ _ _ _ (mono (by decide)) (mono (by decide)) (mono (by decide))
    (mono (by decide)) (mono (by decide)) total
  have freq : frequency (missing h)=v := by rw [hh]; funext j; fin_cases j <;> rfl
  let g := c ∘ missing h
  have card (j : J) : Fintype.card {i // g i=j}=Fintype.card {i // f i=j} := by
    obtain ⟨k,rfl⟩ := c.surjective j
    simp only [Fintype.card_subtype,g,Function.comp_apply,EmbeddingLike.apply_eq_iff_eq]
    exact congrFun freq k
  let e (j) := Fintype.equivOfCardEq (card j)
  exact ⟨h,Equiv.ofFiberEquiv e,c,Equiv.ofFiberEquiv_map e⟩

theorem cover (X : Board 5 6) (ok : bounded 5 X) :
    ∃ (h : Kind) (r : I ≃ I) (c : J ≃ J), ∀ i j, (r i,c j)∈X → j≠missing h i := by
  have absent (i : I) : ∃ j : J, (i,j)∉X := by
    have low := ok.1 i
    by_contra! h
    have full : row X i=univ := by ext j; simp [row,h]
    rw [full] at low
    simp at low
  choose f hf using absent
  obtain ⟨h,r,c,eq⟩ := classify f
  refine ⟨h,r,c,fun i j hit e => hf (r i) ?_⟩
  rwa [eq,←e]

end MathPapers.Combinatorics.BKWElevenFivePartitions
