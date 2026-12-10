import MathPapers.Combinatorics.CGMNBadAssignment

/-! CGMN, §5, first two paragraphs. The lower-bound proof needs only the
blocks at vertices of the chosen K₄ subdivision and a connector along
each of its six paths. No colour data at any other vertex are used. -/
namespace MathPapers.Combinatorics.CGMNPartialTrace

open Finset CGMNFourLists CGMNSubdivision CGMNBlockPalette CGMNBadAssignment
variable {b t : ℕ} {H : SimpleGraph (Fin b)}

def OnModel (M : Model H) (x : Fin b) : Prop := ∃ p, x ∈ nodes M p

theorem on_left {M : Model H} {p x y pre suf}
    (eq : nodes M p = pre ++ x :: y :: suf) : OnModel M x :=
  ⟨p,eq ▸ List.mem_append_right _ (List.mem_cons_self ..)⟩

theorem on_right {M : Model H} {p x y pre suf}
    (eq : nodes M p = pre ++ x :: y :: suf) : OnModel M y :=
  ⟨p,eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem branch_on (M : Model H) (i : Fin 4) : OnModel M (M.branch i) := by
  by_cases eq : i = 3
  · subst i
    refine ⟨⟨(0,3),by decide⟩,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · have lt : i < 3 := lt_of_le_of_ne (Fin.le_last i) eq
    exact ⟨⟨(i,3),lt⟩,List.mem_cons_self ..⟩

def Allows (M : Model H) (B : ∀ x, OnModel M x → Common t (blockP t M x))
    (x : Fin b) (c : ℕ) := ∃ (h : OnModel M x) (j : Fin t), compatible (B x h) j c

def Step (M : Model H) (B : ∀ x, OnModel M x → Common t (blockP t M x))
    (L : Finset ℕ) (x y : Fin b) := ∃ c ∈ L, Allows M B x c ∧ Allows M B y c

structure Trace (t : ℕ) (M : Model H) where
  block : ∀ x, OnModel M x → Common t (blockP t M x)
  connector : ∀ (p : Pair) (x y : Fin b) (pre suf : List (Fin b)),
    nodes M p = pre ++ x :: y :: suf → Step M block (pathPalette t p.val.1 p.val.2) x y

theorem agreement {M : Model H} (T : Trace t M) (ht : 3 ≤ t)
    {x : Fin b} {c d : ℕ} (cx : Allows M T.block x c) (dx : Allows M T.block x d)
    (mc : c ∈ blockP t M x) (md : d ∈ blockP t M x) : c = d := by
  obtain ⟨hx,j,f⟩ := cx
  obtain ⟨_,k,g⟩ := dx
  have size := block_size t M x
  obtain ⟨_,ℓ,_,used,_⟩ := lemma_4 t ht _ size (T.block x hx)
  exact ((corollary_5 t ht _ size _ used j c f).2 mc).trans
    ((corollary_5 t ht _ size _ used k d g).2 md).symm

theorem chain_ends {M : Model H} (T : Trace t M) (ht : 3 ≤ t) (L : Finset ℕ)
    (x y : Fin b) (inside : List (Fin b))
    (chain : List.Chain' (Step M T.block L) (x :: (inside ++ [y])))
    (common : ∀ z ∈ inside, blockP t M z = L) : Step M T.block L x y := by
  induction inside generalizing x with
  | nil => exact List.chain'_pair.mp chain
  | cons z rest ih =>
    obtain ⟨c,mc,fx,fz⟩ := (List.chain'_cons.mp chain).1
    obtain ⟨d,md,gz,gy⟩ := ih z (List.chain'_cons.mp chain).2
      (fun a ha => common a (List.mem_cons_of_mem _ ha))
    have same := common z (List.mem_cons_self ..)
    have eq := agreement T ht fz gz (same ▸ mc) (same ▸ md)
    exact ⟨c,mc,fx,eq ▸ gy⟩

theorem ends {M : Model H} (T : Trace t M) (ht : 3 ≤ t) (u v : Fin 4) (ne : u ≠ v) :
    Step M T.block (pathPalette t u v) (M.branch u) (M.branch v) := by
  have finish (p : Pair) := chain_ends T ht _ _ _ (M.inside p)
    (List.chain'_iff_forall_rel_of_append_cons_cons.mpr (fun {_ _ _ _} eq => T.connector p _ _ _ _ eq))
    (fun _ hx => block_inside t M p hx)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact finish ⟨(u,v),lt⟩
  · obtain ⟨c,mc,fv,fu⟩ := finish ⟨(v,u),gt⟩
    exact ⟨c,path_swap t u v ▸ mc,fu,fv⟩

theorem impossible {M : Model H} (ht : 3 ≤ t) (T : Trace t M) : False := by
  have spokes (i : Fin 3) := ends T ht i.castSucc 3 (Fin.ne_of_lt i.castSucc_lt_last)
  simp_rw [path_spoke] at spokes
  have rims (i : Fin 3) := ends T ht (next i).castSucc (other i).castSucc
    ((by decide : ∀ i : Fin 3, (next i).castSucc ≠ (other i).castSucc) i)
  simp_rw [path_rim] at rims
  choose spoke sm so sc using spokes
  choose rim rm rn ro using rims
  have c : blockP t M (M.branch 3) = centerPalette t :=
    (block_branch t M 3).trans (Fin.lastCases_last (n := 3) ..)
  have o (i : Fin 3) : blockP t M (M.branch i.castSucc) = outerPalette t i :=
    (block_branch t M i.castSucc).trans (Fin.lastCases_castSucc ..)
  apply trace_impossible t ht
  exact ⟨⟨retag c (T.block _ (branch_on M 3)),fun i => retag (o i) (T.block _ (branch_on M _)),
    spoke,rim,sm,rm,fun i => (sc i).choose_spec,fun i => (so i).choose_spec,
    fun i => (rn i).choose_spec,fun i => (ro i).choose_spec⟩⟩

end MathPapers.Combinatorics.CGMNPartialTrace
