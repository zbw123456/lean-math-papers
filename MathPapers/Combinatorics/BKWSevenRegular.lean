import MathPapers.Combinatorics.BKWSevenPeel
import MathPapers.Combinatorics.BKWSevenThreshold
import MathPapers.Combinatorics.BKWSixSubgraph

/-! Regular equality in (9) is coloured by Theorem 4 / Corollary 5.2 on the
current rows. Vertex conflicts in the original problem are preserved by held. -/
namespace MathPapers.Combinatorics.BKWSevenRegular
open Finset BKWCut BKWVariableLists BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenThreshold
open BKWSixRemainder BKWSixSubgraph BKWRegularize BKWTotalColoring BKWDecomposition
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def liftEdge (F : Vector Bool m) (w : Vector C (ids F).length) :=
  Vector.ofFn fun e => if h : F.get e=false then some (w.get (index F e h)) else none

def originalLists (L : Item n m → List C) (F : Vector Bool m) : Input (ids F).length C := Vector.ofFn fun i => L (.inr (row F i))

def fallback (G : Multi n m) (L : Item n m → List C) (S : Active n m) (eps : ℕ) : Table n m C :=
  let F := exclude (edges S)
  let H := remaining G F
  let V := Vector.ofFn fun x => L (.inl x)
  let E := originalLists L F
  if eps=0 then
    match BKWShannon.solve H E with
    | none => table fun _ => none
    | some w => (Vector.replicate n none,liftEdge F w)
  else
    match BKWTotalColoring.solve false H V E with
    | none => table fun _ => none
    | some (v,w) => (v.map some,liftEdge F w)

theorem compact_degree (G : Multi n m) (S : Active n m) (x) :
    (star (remaining G (exclude (edges S))) x).card = BKWSevenState.degree G (edges S) x := by
  rw [remainder_degree]
  congr 1; ext e; simp [part,exclude,row_get,incidentRows,star,and_comm,BKWSevenState.degree]

omit [DecidableEq C] in
theorem paste (G : Multi n m) (L : Item n m → List C) (S : Active n m) (pres : held G S)
    (v : Vector (Option C) n) (w : Vector C (ids (exclude (edges S))).length)
    (edgeOk : coloring (remaining G (exclude (edges S))) (originalLists L (exclude (edges S))) w)
    (vert : ∀ x, Sum.inl x ∈ S → ∃ c ∈ L (.inl x), v.get x=some c)
    (vv : ∀ x y, Sum.inl x ∈ S → Sum.inl y ∈ S → BKWVertexGraph.linked (remaining G (exclude (edges S))) x y → v.get x ≠ v.get y)
    (ve : ∀ x i, Sum.inl x ∈ S → incident (remaining G (exclude (edges S))) x i → v.get x ≠ some (w.get i)) :
    valid G L S (v,liftEdge (exclude (edges S)) w) := by
  let F := exclude (edges S)
  let H := remaining G F
  have flag {e : Fin m} (he : Sum.inr e ∈ S) : F.get e=false := (included ..).mpr (by simpa [edges] using he)
  have get {e : Fin m} (he : Sum.inr e ∈ S) :
      entry (v,liftEdge F w) (.inr e) = some (w.get (index F e (flag he))) := by simp only [entry,Sum.elim_inr,liftEdge,row_get,dif_pos (flag he)]
  have transfer {e : Fin m} (he : Sum.inr e ∈ S) (x) : incident H x (index F e (flag he)) ↔ incident G x e := by
    simp [H,remaining,incident,row_get,row_index]
  have mixed {x e} (vx : Sum.inl x ∈ S) (ee : Sum.inr e ∈ S) (i : incident G x e) : entry (v,liftEdge F w) (.inl x) ≠ entry (v,liftEdge F w) (.inr e) := by
    rw [get ee]; exact ve x _ vx ((transfer ee x).mpr i)
  constructor
  · intro t ht
    cases t with
    | inl x => exact vert x ht
    | inr e =>
      rw [get ht]
      refine ⟨_,?_,rfl⟩
      have := edgeOk.1 (index F e (flag ht))
      simpa [F,originalLists,row_get,row_index] using this
  · intro x hx y hy rel
    cases x with
    | inl a =>
      cases y with
      | inr e => exact mixed hx hy rel
      | inl b =>
        apply vv _ _ hx hy
        obtain ⟨e,⟨a',b'⟩|⟨b',a'⟩⟩ := rel
        · have e' := pres e (a' ▸ hx) (b' ▸ hy)
          exact ⟨index F e (flag e'),Or.inl (by simpa [F,remaining,row_get,row_index] using And.intro a' b')⟩
        · have e' := pres e (b' ▸ hy) (a' ▸ hx)
          exact ⟨index F e (flag e'),Or.inr (by simpa [F,remaining,row_get,row_index] using And.intro b' a')⟩
    | inr e =>
      cases y with
      | inl a => exact (mixed hy hx rel).symm
      | inr f =>
        rw [get hx,get hy]
        intro same
        have touch' : touch H (index F e (flag hx)) (index F f (flag hy)) := by
          simpa [H,remaining,touch,incident,row_get,row_index] using rel.2
        have eq := congrArg (row F) (edgeOk.2 _ _ touch' (Option.some.inj same))
        exact rel.1 (by simpa [row_index] using eq)

theorem fallback_correct (G : Multi n m) (L : Item n m → List C) (S : Active n m) {eps M : ℕ}
    (bit : eps ≤ 1) (md : mode S eps) (pres : held G S) (cap : ∀ x, BKWSevenState.degree G (edges S) x ≤ M)
    (size : ∀ t, eligible eps t → 3*M/2+2*eps ≤ (L t).toFinset.card) :
    valid G L S (fallback G L S eps) := by
  let F := exclude (edges S)
  let H := remaining G F
  let E := originalLists L F
  let V := Vector.ofFn fun x => L (.inl x)
  have hD : BKWShannon.maxDegree H ≤ M := Finset.sup_le fun x _ => (compact_degree G S x).le.trans (cap x)
  have he (i) : 3*BKWShannon.maxDegree H/2+2*eps ≤ (E.get i).toFinset.card := by
    have := size (.inr (row F i)) trivial
    simp only [E,originalLists,row_get]; omega
  by_cases zero : eps=0
  · subst eps
    obtain ⟨w,out,ok⟩ := BKWShannon.shannon_list_bound H E (fun i => (by simpa using he i))
    have no (x : Fin n) (v : Sum.inl x ∈ S) : False := by have := md x v; omega
    unfold fallback
    simp only [if_pos rfl]
    rw [show BKWShannon.solve (remaining G (exclude (edges S))) (originalLists L (exclude (edges S))) = some w from out]
    exact paste G L S pres (Vector.replicate n none) w ok
      (fun x hx => (no x hx).elim) (fun x _ hx => (no x hx).elim) (fun x _ hx => (no x hx).elim)
  · have one : eps=1 := by omega
    have hv (x) : 3*BKWShannon.maxDegree H/2+2 ≤ (BKWVertexPaint.pal V x).card := by
      have := size (.inl x) one
      simp only [V,BKWVertexPaint.pal,row_get]; omega
    obtain ⟨⟨v,w⟩,out,ok⟩ := BKWTotalColoring.shannon_uniform H V E hv (fun i => by have := he i; omega)
    have proof := paste G L S pres (v.map some) w ok.2.1 (fun x _ => ⟨v.get x,by simpa [V,row_get] using ok.1.1 x, by simp [Vector.getElem_map,Vector.get]⟩)
      (fun x y _ _ xy => by simpa [Vector.getElem_map,Vector.get] using ok.1.2 x y xy)
      (fun x i _ inc => by
        rcases inc with rfl|rfl
        · simpa [Vector.getElem_map,Vector.get] using (ok.2.2 i).1.symm
        · simpa [Vector.getElem_map,Vector.get] using (ok.2.2 i).2.symm)
    unfold fallback
    simp only [if_neg zero]
    change valid G L S (match BKWTotalColoring.solve false H V E with | none => _ | some (v,w) => _)
    rw [out]; exact proof

end MathPapers.Combinatorics.BKWSevenRegular
