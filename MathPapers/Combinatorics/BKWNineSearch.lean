import MathPapers.Combinatorics.BKWNineExtension

namespace MathPapers.Combinatorics.BKWNineSearch
open Finset BKWCut BKWNineRestriction BKWNineBlocks BKWSevenPaint BKWSevenState
open BKWSevenPeel BKWNineExtension BKWSevenSurface BKWEightConfigurations
variable {n m : ℕ} {C : Type*} [DecidableEq C]

inductive Step (n m : ℕ)
  | done
  | one (t : Item n m)
  | group (B : Finset (Fin m)) (U : Finset (Fin n))
  deriving DecidableEq

def leaf (G : Multi n m) (A : Finset (Fin m)) := (List.finRange m).find? fun e =>
  decide (e∈A ∧ min (degree G A (G.first.get e)) (degree G A (G.second.get e))≤1)

def unpack (G : Multi n m) (A : Finset (Fin m)) :
    Option (BKWTheoremEight.Witness (size (support G A)) (size A)) → Step n m
  | some (.edge i) => .one (.inr (embed A i))
  | some (.cycle B) => .group (B.map (embed A)) ((BKWEightEuler.twos (compact G A)).map (embed (support G A)))
  | some (.alternator U) => .group ((rows (compact G A) U).map (embed A)) (U.map (embed (support G A)))
  | none => .done

def choose (G : Multi n m) (S : Active n m) : Step n m :=
  if S=∅ then .done else
  match smallVertex G S with
  | some v => .one (.inl v)
  | none => let A := edges S
            match leaf G A with
            | some e => .one (.inr e)
            | none => unpack G A (BKWTheoremEight.search (compact G A))

def ready (G : Multi n m) (L : Item n m → List C) (S : Active n m) (D : ℕ) : Step n m → Prop
  | .done => S=∅
  | .one t => safe G L S t
  | .group B U => block G (edges S) B U D ∧ smallVertex G S=none

theorem leaf_safe {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D}
    (pres : held G S) (md : mode S eps) (gone : smallVertex G S=none)
    (cap : BKWShannon.maxDegree G≤D) (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card)
    {e} (hit : leaf G (edges S)=some e) : safe G L S (.inr e) := by
  obtain ⟨he,small⟩ := of_decide_eq_true (List.find?_some (p := fun e => decide (e∈edges S ∧
    min (degree G (edges S) (G.first.get e)) (degree G (edges S) (G.second.get e))≤1)) hit)
  rcases min_le_iff.mp small with a|b
  · have := (degree_le G (edges S) (G.second.get e)).trans cap
    exact single_edge pres md gone supply he (Or.inl ⟨rfl,rfl⟩) (by omega) (by omega)
  · have := (degree_le G (edges S) (G.first.get e)).trans cap
    exact single_edge pres md gone supply he (Or.inr ⟨rfl,rfl⟩) (by omega) (by omega)

theorem compact_minimum {G : Multi n m} {A : Finset (Fin m)} (no : leaf G A=none) :
    ∀ x, 2≤deg (compact G A) x := by
  intro x
  rw [compact_degree]
  obtain ⟨e,he,inc⟩ := (support_iff ..).mp (member (support G A) x)
  by_contra! h
  apply List.find?_eq_none.mp no e (List.mem_finRange e)
  apply decide_eq_true
  refine ⟨he,?_⟩
  rcases inc with inc|inc <;> rw [inc] at h <;> omega

theorem cycle_heavy {G : Multi n m} {B} (hit : BKWTheoremEight.search G=some (.cycle B)) : heavy G := by
  cases h : BKWTheoremEight.firstLight G with
  | none => exact BKWTheoremEight.no_light h
  | some e => simp [BKWTheoremEight.search,h] at hit

theorem structural_step {G : Multi n m} {L : Item n m → List C} {S : Active n m} {χ eps D}
    (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G) (big : 12≤D) (cap : BKWShannon.maxDegree G≤D)
    (pres : held G S) (md : mode S eps) (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card)
    (ne : S≠∅) (gone : smallVertex G S=none) (no : leaf G (edges S)=none) :
    ready G L S D (unpack G (edges S) (BKWTheoremEight.search (compact G (edges S)))) := by
  let A := edges S
  let H := compact G A
  have someRows : A.Nonempty := by
    by_contra empty
    have eq := not_nonempty_iff_eq_empty.mp empty
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr ne
    cases t with
    | inl x =>
      exact vertex_gone gone (by change degree G A x≤6; simp [eq,degree,incidentRows]) ht
    | inr e => exact empty ⟨e,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨e,he⟩ := someRows
  have v := index _ _ (BKWSevenEuler.ends_support G he (Or.inl rfl))
  have pos : 0<size (support G A) := Nat.zero_lt_of_lt v.isLt
  have simpleH := compact_simple sg A
  have capH (x) : deg H x≤D := (compact_degree G A x).le.trans ((degree_le G A _).trans cap)
  obtain ⟨w,hit,ok⟩ := BKWTheoremEight.search_complete (compact_drawing draw A) sign simpleH pos (compact_minimum no)
  change ready G L S D (unpack G A (BKWTheoremEight.search H))
  rw [hit]
  cases w with
  | edge i =>
    change BKWEightConfigurations.light H i at ok
    unfold BKWEightConfigurations.light at ok
    change deg (compact G A) _ + deg (compact G A) _ ≤ 13 at ok
    rw [compact_degree,compact_degree,BKWNineRestriction.first,BKWNineRestriction.second] at ok
    have small : degree G A (G.first.get (embed A i))≤6 ∨ degree G A (G.second.get (embed A i))≤6 := by omega
    rcases small with a|b
    · exact single_edge pres md gone supply (member A i) (Or.inl ⟨rfl,rfl⟩) a (by dsimp only [A] at ok ⊢; omega)
    · exact single_edge pres md gone supply (member A i) (Or.inr ⟨rfl,rfl⟩) b (by dsimp only [A] at ok ⊢; omega)
  | cycle B => exact ⟨lift_block G A (cycle_block simpleH capH (cycle_heavy hit) ok),gone⟩
  | alternator U => exact ⟨lift_block G A (alternator_block simpleH big capH ok),gone⟩

theorem choose_correct {G : Multi n m} {L : Item n m → List C} {S : Active n m} {χ eps D}
    (draw : Drawing G χ) (sign : 0≤χ) (sg : simple G) (big : 12≤D) (cap : BKWShannon.maxDegree G≤D)
    (pres : held G S) (md : mode S eps) (supply : ∀ t, eligible eps t → D+eps≤(L t).toFinset.card) :
    ready G L S D (choose G S) := by
  by_cases em : S=∅
  · simpa only [choose,if_pos em,ready] using em
  simp only [choose,if_neg em]
  cases x : smallVertex G S with
  | some v => exact small_safe pres md big supply x
  | none =>
    cases e : leaf G (edges S) with
    | some i => exact leaf_safe pres md x cap supply e
    | none => exact structural_step draw sign sg big cap pres md supply em x e

end MathPapers.Combinatorics.BKWNineSearch
