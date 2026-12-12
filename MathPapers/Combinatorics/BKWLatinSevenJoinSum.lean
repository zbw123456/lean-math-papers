import MathPapers.Combinatorics.BKWLatinSevenWeight

/-! Expand the sparse histogram to a sum over all five finite row catalogues. -/
namespace MathPapers.Combinatorics.BKWLatinSevenJoinSum

open BKWLatinSevenFiber BKWLatinSevenRows BKWLatinSevenCatalogue BKWLatinSevenMasks
  BKWLatinSevenCover BKWLatinSevenXor BKWLatinSevenJoin BKWLatinSevenFactors
  BKWLatinSevenMatch BKWLatinSevenWeight

def total {α β : Type} [AddMonoid β] (xs : List α) (f : α → β) : β := (xs.map f).sum

theorem total_congr {α β : Type} [AddMonoid β] (xs : List α) (f g : α → β) (h : ∀ a, f a = g a) :
    total xs f = total xs g := congrArg (total xs) (funext h)

theorem total_ite {α β : Type} [AddMonoid β] (xs : List α) (f : α → β) (p : Prop) [Decidable p] :
    (if p then total xs f else 0) = total xs (fun x => if p then f x else 0) := by
  by_cases h : p <;> simp [h,total]

theorem total_map {α β γ : Type} [AddMonoid γ] (xs : List α) (f : α → β) (g : β → γ) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by simp [total,List.map_map,Function.comp_def]

theorem total_pairs {β : Type} [AddMonoid β] (xs ys : List Term) (f : Term → β) :
    total (pairs xs ys) f = total xs (fun a =>
      total ys (fun b => if a.used &&& b.used = 0 then f (pairTerm a b) else 0)) := by
  have inner (a : Term) (zs : List Term) :
      total (zs.filterMap (fun b => if a.used &&& b.used = 0 then some (pairTerm a b) else none)) f =
      total zs (fun b => if a.used &&& b.used = 0 then f (pairTerm a b) else 0) := by
    induction zs with
    | nil => rfl
    | cons b zs ih =>
      by_cases h : a.used &&& b.used = 0 <;> simp [total,h,List.filterMap_cons] at ih ⊢ <;> rw [ih]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total ((ys.filterMap _) ++ pairs xs ys) f = _
    rw [show ∀ us vs, total (us ++ vs) f = total us f + total vs f from fun us vs => by simp [total],
        inner,ih]
    rfl

theorem twist_total {α : Type} (b : Bool) (xs : List α) (f : α → Tally) :
    twist b (total xs f) = total xs (fun x => twist b (f x)) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => exact (twist_add b (f x) (total xs f)).trans (congrArg (twist b (f x) + ·) ih)

theorem lookup_raw (qs : List Term) (m u : Term) :
    lookupJoin (histogram qs) m u = total qs (fun q =>
      if u.used &&& m.used = 0 ∧ q.used = available ^^^ m.used ^^^ u.used then
        singleton (true ^^ m.neg ^^ u.neg ^^ parity (u.used &&& m.greater) ^^ lateSign q) else 0) := by
  unfold lookupJoin
  by_cases h : u.used &&& m.used = 0
  · rw [if_pos h,histogram_spec]
    change twist _ (total qs _) = _
    rw [twist_total]
    apply total_congr
    intro q
    by_cases key : q.used = available ^^^ m.used ^^^ u.used
    · simp [h,key,twist_singleton]
    · simp [h,key,twist]
  · simp [h,total]

def contribution (a b m d e : Term) : Tally :=
  if Hit a b m d e then singleton (joined a b m d e) else 0

theorem counts_expanded : counts =
    total (rowTerms 2) (fun m => total (rowTerms 0) (fun a => total (rowTerms 1) (fun b =>
      total (rowTerms 3) (fun d => total (rowTerms 4) (fun e => contribution a b m d e))))) := by
  change total (rowTerms 2) _ = _
  apply total_congr
  intro m
  change total (pairs _ _) _ = _
  rw [total_pairs]
  apply total_congr
  intro a
  apply total_congr
  intro b
  rw [lastTable,lookup_raw,lastPairs,total_pairs,total_ite]
  apply total_congr
  intro d
  rw [total_ite]
  apply total_congr
  intro e
  unfold contribution Hit joined pairTerm
  split_ifs <;> simp_all

end MathPapers.Combinatorics.BKWLatinSevenJoinSum
