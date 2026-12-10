import MathPapers.Combinatorics.CGMNChainPropagation
import MathPapers.Combinatorics.CGMNFourLists
import MathPapers.Combinatorics.CGMNSubdivision

/-! CGMN, Proposition 6, pp. 4–5. Assign palettes to actual replacement
vertices and edges along an arbitrary subdivision of K₄ in the base graph.
The three paths to branch 3 have the centre palette. Each outer path
uses the palette of the remaining outer branch. -/
namespace MathPapers.Combinatorics.CGMNBadAssignment

open Finset CGMNFourLists CGMNSubdivision CGMNBlockPalette CGMNChainPropagation
open BKWCut BKWTotalColoring BKWVariableLists CGMNReplacement
variable {b m t : ℕ} {H : SimpleGraph (Fin b)}

def branchPalette (t : ℕ) (u : Fin 4) : Finset ℕ :=
  Fin.lastCases (centerPalette t) (outerPalette t) u

def pathPalette (t : ℕ) (u v : Fin 4) : Finset ℕ :=
  if u = 3 ∨ v = 3 then centerPalette t
  else if u ≠ 0 ∧ v ≠ 0 then outerPalette t 0
  else if u ≠ 1 ∧ v ≠ 1 then outerPalette t 1 else outerPalette t 2

theorem path_swap (t : ℕ) (u v : Fin 4) : pathPalette t u v = pathPalette t v u := by
  simp only [pathPalette,or_comm,and_comm]

theorem branch_size (t : ℕ) (u : Fin 4) : (branchPalette t u).card = t+1 := by
  refine Fin.lastCases ?_ (fun i => ?_) u
  · simpa only [branchPalette,Fin.lastCases_last] using center_size t
  · simpa only [branchPalette,Fin.lastCases_castSucc] using outer_size t i

theorem path_size (t : ℕ) (u v : Fin 4) : (pathPalette t u v).card = t+1 := by
  unfold pathPalette
  split_ifs <;> first | apply center_size | apply outer_size

theorem path_spoke (t : ℕ) (i : Fin 3) : pathPalette t i.castSucc 3 = centerPalette t := by
  simp [pathPalette]

theorem path_rim (t : ℕ) (i : Fin 3) :
    pathPalette t (next i).castSucc (other i).castSucc = outerPalette t i := by
  fin_cases i <;> rfl

noncomputable def blockP (t : ℕ) (M : Model H) (x : Fin b) : Finset ℕ := by
  classical
  exact if h : ∃ i, M.branch i = x then branchPalette t h.choose
    else if h : ∃ p, x ∈ M.inside p then pathPalette t h.choose.val.1 h.choose.val.2
    else centerPalette t

noncomputable def edgeP (t : ℕ) (G : Multi b m) (M : Model H) (e : Fin m) : Finset ℕ := by
  classical
  exact if h : ∃ p, s(G.first.get e,G.second.get e) ∈ edgeSet M p
    then pathPalette t h.choose.val.1 h.choose.val.2 else centerPalette t

theorem block_branch (t : ℕ) (M : Model H) (i : Fin 4) :
    blockP t M (M.branch i) = branchPalette t i := by
  classical
  have h : ∃ u, M.branch u = M.branch i := ⟨i,rfl⟩
  rw [blockP,dif_pos h,M.branch.injective h.choose_spec]

theorem block_inside (t : ℕ) (M : Model H) (p : Pair) {x : Fin b} (hx : x ∈ M.inside p) :
    blockP t M x = pathPalette t p.val.1 p.val.2 := by
  classical
  have nb : ¬∃ i, M.branch i = x := by rintro ⟨i,rfl⟩; exact M.avoids p i hx
  have h : ∃ q, x ∈ M.inside q := ⟨p,hx⟩
  have eq : h.choose = p := by
    by_contra ne
    exact M.disjoint _ _ ne h.choose_spec hx
  rw [blockP,dif_neg nb,dif_pos h,eq]

theorem edge_on (t : ℕ) (G : Multi b m) (M : Model H) (p : Pair) (e : Fin m)
    (he : s(G.first.get e,G.second.get e) ∈ edgeSet M p) :
    edgeP t G M e = pathPalette t p.val.1 p.val.2 := by
  classical
  have h : ∃ q, s(G.first.get e,G.second.get e) ∈ edgeSet M q := ⟨p,he⟩
  have eq : h.choose = p := by
    by_contra ne
    exact disjoint_left.mp (edgeSet_disjoint M _ _ ne) h.choose_spec he
  rw [edgeP,dif_pos h,eq]

theorem block_size (t : ℕ) (M : Model H) (x : Fin b) : (blockP t M x).card = t+1 := by
  classical
  unfold blockP
  split_ifs <;> first | apply branch_size | apply path_size | apply center_size

theorem edge_size (t : ℕ) (G : Multi b m) (M : Model H) (e : Fin m) :
    (edgeP t G M e).card = t+1 := by
  classical
  unfold edgeP
  split_ifs <;> first | apply path_size | apply center_size

variable {G : Multi b m} {s : Numbering G t} {M : Model H}

theorem step_swap {P Q} (T : BlockTrace G s P Q) {L x y} (h : step T L x y) : step T L y x := by
  obtain ⟨c,hc,hx,hy⟩ := h
  exact ⟨c,hc,hy,hx⟩

theorem path_ends (T : BlockTrace G s (blockP t M) (edgeP t G M)) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) (p : Pair) :
    step T (pathPalette t p.val.1 p.val.2) (M.branch p.val.1) (M.branch p.val.2) := by
  apply chain_ends T ht _ (path_size ..) _ _ (M.inside p) _ (fun _ hx => block_inside t M p hx)
  apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
  intro x y pre suf eq
  have he := mem_edgeSet_of_split M p pre suf x y eq
  have adj := List.chain'_iff_forall_rel_of_append_cons_cons.mp (M.chain p) eq
  obtain ⟨e,⟨ex,ey⟩ | ⟨ey,ex⟩⟩ := lift adj
  · have c := edge_step T e
    rw [edge_on t G M p e (by simpa only [ex,ey] using he),ex,ey] at c
    exact c
  · have c := step_swap T (edge_step T e)
    have mem : s(G.first.get e,G.second.get e) ∈ edgeSet M p := by
      rwa [ey,ex,Sym2.eq_swap]
    rwa [edge_on t G M p e mem,ex,ey] at c

theorem ends (T : BlockTrace G s (blockP t M) (edgeP t G M)) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) (u v : Fin 4) (ne : u ≠ v) :
    step T (pathPalette t u v) (M.branch u) (M.branch v) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact path_ends T ht lift ⟨(u,v),lt⟩
  · rw [path_swap]
    exact step_swap T (path_ends T ht lift ⟨(v,u),gt⟩)

/-- Changing the palette by equality preserves all three colour functions definitionally. -/
def retag {L K : Finset ℕ} (h : L = K) (w : Common t L) : Common t K :=
  ⟨w.l,w.b,w.e,fun i => h ▸ w.lm i,fun j => h ▸ w.bm j,fun i j => h ▸ w.em i j,
   w.across,w.atLeft,w.atRight,w.inRow,w.inColumn⟩

theorem incompatible (T : BlockTrace G s (blockP t M) (edgeP t G M)) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) : False := by
  have spokes (i : Fin 3) := ends T ht lift i.castSucc 3 (Fin.ne_of_lt i.castSucc_lt_last)
  simp_rw [path_spoke] at spokes
  have rims (i : Fin 3) := ends T ht lift (next i).castSucc (other i).castSucc
    ((by decide : ∀ i : Fin 3, (next i).castSucc ≠ (other i).castSucc) i)
  simp_rw [path_rim] at rims
  choose spoke sm so sc using spokes
  choose rim rm rn ro using rims
  have c : blockP t M (M.branch 3) = centerPalette t := by
    calc
      _ = branchPalette t (Fin.last 3) := block_branch t M 3
      _ = _ := Fin.lastCases_last ..
  have o (i : Fin 3) : blockP t M (M.branch i.castSucc) = outerPalette t i :=
    (block_branch t M i.castSucc).trans (Fin.lastCases_castSucc ..)
  apply trace_impossible t ht
  exact ⟨⟨retag c (T.blocks _),fun i => retag (o i) (T.blocks _),spoke,rim,sm,rm,sc,so,rn,ro⟩⟩

/-- All entries have exactly t+1 different colours, but no total colouring of
the actual replacement graph belongs to these lists. -/
theorem bad_lists (G : Multi b m) (s : Numbering G t) (M : Model H) (ht : 3 ≤ t)
    (lift : ∀ {x y}, H.Adj x y → BKWVertexGraph.linked G x y) :
    ∃ (V : Input (Fintype.card (Vertex b t)) ℕ) (E : Input (Fintype.card (Edge b m t)) ℕ),
      (∀ v, ((V.get v).toFinset).card = t+1) ∧ (∀ e, ((E.get e).toFinset).card = t+1) ∧
      ¬∃ w, totalLegal (graph G s) V E w := by
  let P := blockP t M
  let Q := edgeP t G M
  obtain ⟨vs,es⟩ := sizes (t := t) P Q _ (block_size t M) (edge_size t G M)
  refine ⟨vertexLists P,edgeLists P Q,vs,es,?_⟩
  rintro ⟨w,ok⟩
  obtain ⟨T⟩ := read_total G s P Q w ok
  exact incompatible T ht lift

end MathPapers.Combinatorics.CGMNBadAssignment
