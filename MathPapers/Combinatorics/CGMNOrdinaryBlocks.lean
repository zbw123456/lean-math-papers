import MathPapers.Combinatorics.CompleteTotalLists
import MathPapers.Combinatorics.BKWTheoremThree

/-! Proposition 3 of arXiv:2611.37707v1. The terminal graph in the
paper is the line graph of a bipartite incidence graph. Its left
vertices are blocks, its right vertices are connectors, and its edges
are terminal ports. The verified BKW theorem supplies a terminal
colouring; the cyclic formula for the internal edges is the paper's. -/
namespace MathPapers.Combinatorics.CGMNOrdinaryBlocks

open Finset BKWReference CompleteTotalLists
variable {b t : ℕ}

abbrev Port (b t : ℕ) := Fin b × Fin t

def representative (mate : Port b t → Port b t) (p : Port b t) : Fin (b*t) :=
  min (finProdFinEquiv p) (finProdFinEquiv (mate p))

theorem representative_pair (mate : Port b t → Port b t) (inv : Function.Involutive mate)
    (p : Port b t) : representative mate (mate p) = representative mate p := by
  simp [representative,inv p,min_comm]

theorem same_connector (mate : Port b t → Port b t) (inv : Function.Involutive mate)
    {q p : Port b t} (eq : representative mate q = representative mate p) :
    q = p ∨ q = mate p := by
  unfold representative at eq
  rcases min_choice (finProdFinEquiv q) (finProdFinEquiv (mate q)) with h | h <;>
    rcases min_choice (finProdFinEquiv p) (finProdFinEquiv (mate p)) with g | g <;> rw [h,g] at eq
  · exact Or.inl (finProdFinEquiv.injective eq)
  · exact Or.inr (finProdFinEquiv.injective eq)
  · exact Or.inr ((inv q).symm.trans (congrArg mate (finProdFinEquiv.injective eq)))
  · exact Or.inl (inv.injective (finProdFinEquiv.injective eq))

def incidence (mate : Port b t → Port b t) : Graph (b*t) where
  left := Vector.ofFn fun e => (finProdFinEquiv.symm e : Port b t).1.val
  right := Vector.ofFn fun e => (representative mate (finProdFinEquiv.symm e)).val

theorem block_label (mate : Port b t → Port b t) (p : Port b t) :
    (incidence mate).left.get (finProdFinEquiv p) = p.1.val := by
  simp only [incidence,BKWRegularize.row_get,Equiv.symm_apply_apply]

theorem connector_label (mate : Port b t → Port b t) (p : Port b t) :
    (incidence mate).right.get (finProdFinEquiv p) = (representative mate p).val := by
  simp only [incidence,BKWRegularize.row_get,Equiv.symm_apply_apply]

theorem block_degree (mate : Port b t → Port b t) (p : Port b t) :
    (fibre (incidence mate).left univ (finProdFinEquiv p)).card ≤ t := by
  apply (card_le_card_of_injOn (t := (univ : Finset (Fin t)))
    (fun e => (finProdFinEquiv.symm e : Port b t).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro k hk s hs eq
  obtain ⟨q,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨v,rfl⟩ := finProdFinEquiv.surjective s
  have hq := (mem_filter.mp hk).2
  have hv := (mem_filter.mp hs).2
  simp only [block_label] at hq hv
  simp only [Equiv.symm_apply_apply] at eq
  exact congrArg finProdFinEquiv (Prod.ext (Fin.ext (hq.trans hv.symm)) eq)

theorem connector_degree (mate : Port b t → Port b t) (inv : Function.Involutive mate)
    (p : Port b t) : (fibre (incidence mate).right univ (finProdFinEquiv p)).card ≤ 2 := by
  refine (card_le_card (t := {finProdFinEquiv p,finProdFinEquiv (mate p)}) ?_).trans card_le_two
  intro k hk
  obtain ⟨q,rfl⟩ := finProdFinEquiv.surjective k
  have h := (mem_filter.mp hk).2
  simp only [connector_label] at h
  rcases same_connector mate inv (Fin.ext h) with rfl | rfl <;> simp

/-- Each block sees all t colours, with no conflict across a connector. -/
theorem terminal_coloring (ht : 2 ≤ t) (mate : Port b t → Port b t)
    (inv : Function.Involutive mate) (cross : ∀ p, (mate p).1 ≠ p.1) :
    ∃ α : Port b t → Fin t, (∀ x, Function.Bijective (fun j => α (x,j))) ∧
      ∀ p, α p ≠ α (mate p) := by
  let G := incidence mate
  let L := Vector.replicate (b*t) (List.finRange t)
  obtain ⟨w,_,_,proper⟩ := BKWTheoremThree.theorem_3 G L (by
    intro e
    obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective e
    have card : (L.get (finProdFinEquiv p)).toFinset.card = t := by
      have all : (L.get (finProdFinEquiv p)).toFinset = univ := by ext; simp [L,Vector.get]
      rw [all]; simp
    rw [card]
    exact max_le (block_degree mate p) ((connector_degree mate inv p).trans ht))
  refine ⟨fun p => w.get (finProdFinEquiv p),fun x => ?_,fun p eq => ?_⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro i j h
    have eq := proper _ (mem_univ _) _ (mem_univ _)
      (Or.inl ((block_label mate (x,i)).trans (block_label mate (x,j)).symm)) h
    exact congrArg Prod.snd (finProdFinEquiv.injective eq)
  · have key := representative_pair mate inv p
    have eq' := proper _ (mem_univ _) _ (mem_univ _)
      (Or.inr (by simp only [G,connector_label,key])) eq
    exact cross p (congrArg Prod.fst (finProdFinEquiv.injective eq').symm)

/-- The nonzero cyclic shift attached to the i-th private vertex. -/
def shift (i : Fin (t-1)) : Fin t := ⟨i.val+1,by omega⟩

theorem shift_injective : Function.Injective (@shift t) := by
  intro i j eq
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))

abbrev Block (t k : ℕ) := Coloring (fun _ : Fin (t-1) => range k)
  (fun _ : Fin t => range k) (fun _ _ => range k)

def latin_block (t : ℕ) (ht : 2 ≤ t) (α : Fin t → Fin t) (inj : Function.Injective α) :
    Block t (t+1) := by
  letI : NeZero t := ⟨by omega⟩
  refine ⟨fun _ => t,fun j => (α j).val,fun i j => (α j + shift i).val,
    fun _ => mem_range.mpr (Nat.lt_succ_self t),fun j => mem_range.mpr ((α j).isLt.trans (Nat.lt_succ_self t)),
    fun i j => mem_range.mpr ((α j + shift i).isLt.trans (Nat.lt_succ_self t)),
    fun _ j => (α j).isLt.ne',fun i j => (α j + shift i).isLt.ne,?_,?_,?_⟩
  · intro i j eq
    have h : α j + shift i = α j + 0 := (Fin.ext eq).trans (add_zero _).symm
    have z := congrArg Fin.val (add_left_cancel h)
    change i.val + 1 = (0 : Fin t).val at z
    simp at z
  · intro i j k eq
    exact inj (add_right_cancel (Fin.ext eq))
  · intro j i k eq
    exact shift_injective (add_left_cancel (Fin.ext eq))

theorem proposition_3_upper (ht : 2 ≤ t) (mate : Port b t → Port b t)
    (inv : Function.Involutive mate) (cross : ∀ p, (mate p).1 ≠ p.1) :
    ∃ w : Fin b → Block t (t+1),
      (∀ p : Port b t, (w p.1).b p.2 ≠ (w (mate p).1).b (mate p).2) ∧
      (∀ p : Port b t, (w p.1).b p.2 ≠ t) ∧ ∀ x i j, (w x).e i j ≠ t := by
  obtain ⟨α,perms,opposite⟩ := terminal_coloring ht mate inv cross
  refine ⟨fun x => latin_block t ht (fun j => α (x,j)) (perms x).1,fun p eq => ?_,
    fun p => (α p).isLt.ne,fun x i j => (α (x,j) + shift i).isLt.ne⟩
  exact opposite p (Fin.ext eq)

theorem private_star_lower (ht : 2 ≤ t) {k : ℕ} (w : Block t k) : t+1 ≤ k := by
  let i : Fin (t-1) := ⟨0,by omega⟩
  have small := card_le_card_of_injOn (s := (univ : Finset (Fin t))) (t := (range k).erase (w.l i))
    (w.e i) (fun j _ => mem_erase.mpr ⟨w.atLeft i j,w.em i j⟩) (w.inRow i).injOn
  rw [card_univ,Fintype.card_fin,card_erase_of_mem (w.lm i),card_range] at small
  have pos := mem_range.mp (w.lm i)
  omega

end MathPapers.Combinatorics.CGMNOrdinaryBlocks
