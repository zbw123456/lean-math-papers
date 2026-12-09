import MathPapers.Combinatorics.BKWSevenIncidence

/-! A connected cellular map supplies two faces of every edge, closed face
boundaries modulo two, and one Euler inequality. The inequality for arbitrary
edge restrictions is derived here, including when several old faces merge. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenEuler
open Finset Matrix Module BKWCut BKWSevenState BKWSevenIncidence
variable {n m f : ℕ}

structure CellMap (G : Multi n m) (f : ℕ) (χ : ℤ) where
  left : Fin m → Fin f
  right : Fin m → Fin f
  connected : Subsingleton (Region G.first.get G.second.get)
  dualConnected : Subsingleton (Region left right)
  closed : inc left right * (inc G.first.get G.second.get).transpose = 0
  euler : χ + m ≤ (n : ℤ) + f

abbrev faces {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) :=
  Region (fun e : ↥(Aᶜ) => M.left e) (fun e : ↥(Aᶜ) => M.right e)

def face {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) (x : Fin f) : faces M A :=
  Quot.mk _ x

def injectZero (S : Finset (Fin n)) (v : ↥(Sᶜ) → K) (x : Fin n) : K :=
  if h : x ∈ Sᶜ then v ⟨x,h⟩ else 0

def deletedGradient (G : Multi n m) (A : Finset (Fin m)) :
    (↥((support G A)ᶜ) → K) →ₗ[K] (↥(Aᶜ) → K) where
  toFun z e := grad G.first.get G.second.get (injectZero (support G A) z) e.val
  map_add' x y := by ext e; simp only [grad,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,injectZero]; split <;> split <;> (try simp_all) <;> ring
  map_smul' k x := by ext e; simp only [grad,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,injectZero]; split <;> split <;> (try simp_all); ring

theorem ends_support (G : Multi n m) {A : Finset (Fin m)} {e} (he : e ∈ A) {v} (h : incident G v e) :
    v ∈ support G A := mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,h⟩⟩⟩

theorem vanishes (G : Multi n m) (A : Finset (Fin m)) (v : ↥((support G A)ᶜ) → K) {e} (he : e ∈ A) :
    grad G.first.get G.second.get (injectZero (support G A) v) e = 0 := by
  have a := ends_support G he (Or.inl rfl : incident G (G.first.get e) e)
  have b := ends_support G he (Or.inr rfl : incident G (G.second.get e) e)
  simp [grad,injectZero,a,b]

theorem deleted_injective {G : Multi n m} {χ} (M : CellMap G f χ) {A : Finset (Fin m)} (ne : A.Nonempty) :
    Function.Injective (deletedGradient G A) := by
  letI := M.connected
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨e,he⟩ := ne
  have total : grad G.first.get G.second.get (injectZero (support G A) z) = 0 := by
    funext j
    by_cases inA : j ∈ A
    · exact vanishes G A z inA
    · exact congrFun hz ⟨j,mem_compl.mpr inA⟩
  funext v
  have eq := const_of_grad _ total v.val (G.first.get e)
  have base := ends_support G he (Or.inl rfl : incident G (G.first.get e) e)
  simpa [injectZero,v.property,base] using eq

theorem deleted_cycle {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) (z : ↥((support G A)ᶜ) → K) :
    (inc (fun e : ↥(Aᶜ) => M.left e) (fun e : ↥(Aᶜ) => M.right e)).mulVecLin (deletedGradient G A z) = 0 := by
  let h := grad G.first.get G.second.get (injectZero (support G A) z)
  have full : (inc M.left M.right).mulVec h = 0 := by
    dsimp only [h]; rw [←trans_gradient,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,M.closed,Matrix.zero_mulVec]
  funext i
  have sum : (∑ e ∈ Aᶜ, (inc M.left M.right i e)*h e) = ∑ e, (inc M.left M.right i e)*h e := by
    apply sum_subset (subset_univ _)
    intro e _ no
    have ea : e ∈ A := by simpa using no
    simp [h,vanishes G A z ea]
  change (∑ e : ↥(Aᶜ), inc M.left M.right i e.val * h e.val)=0
  rw [Finset.sum_coe_sort (f := fun e => inc M.left M.right i e * h e), sum]
  exact congrFun full i

theorem restricted_euler {G : Multi n m} {χ} (M : CellMap G f χ) (A : Finset (Fin m)) (ne : A.Nonempty) :
    χ + A.card ≤ ((support G A).card : ℤ) + Nat.card (faces M A) := by
  classical
  let J := inc (fun e : ↥(Aᶜ) => M.left e) (fun e : ↥(Aᶜ) => M.right e)
  let map := (deletedGradient G A).codRestrict (LinearMap.ker J.mulVecLin) (deleted_cycle M A)
  have inj : Function.Injective map := fun _ _ h => deleted_injective M ne (congrArg Subtype.val h)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have rank := rank_formula (fun e : ↥(Aᶜ) => M.left e) (fun e : ↥(Aᶜ) => M.right e)
  change J.rank + Nat.card (faces M A) = Fintype.card (Fin f) at rank
  have nullity := J.mulVecLin.finrank_range_add_finrank_ker
  change J.rank + _ = _ at nullity
  simp only [Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at le rank nullity
  have a := card_compl_add_card A
  have v := card_compl_add_card (support G A)
  simp only [Fintype.card_fin] at a v
  have := M.euler
  omega

end MathPapers.Combinatorics.BKWSevenEuler
