import MathPapers.Combinatorics.BKWCubicPatterns

/-! A Hall obstruction with two equal one-column rows yields the subdivided host. -/
namespace MathPapers.Combinatorics.BKWCubicTwins
open Finset BKWCubicPatterns

def late (swap : Bool) : Four → Four := if swap then ![0,1,3,2] else id

def earlier (g : Fin 3 → Fin 3) : Four → Four := ![(g 0).castSucc,(g 1).castSucc,(g 2).castSucc,3]

def normalized (X Y : Finset (Fin 3)) (i j : Four) : Prop :=
  if i=0 ∨ i=1 then j=3 else ∃ d : Fin 3, d.castSucc=j ∧ d ∈ (if i=2 then X else Y)

instance (X Y : Finset (Fin 3)) (i j) : Decidable (normalized X Y i j) := by
  unfold normalized
  infer_instance

def perms : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

set_option maxRecDepth 8192 in
theorem three_columns : ∀ X Y : Finset (Fin 3), X.card≤2 → Y.card≤2 → X∪Y=univ →
    ∃ (swap : Bool) (p : Fin 6), Function.Injective (late swap) ∧ Function.Injective (earlier (perms p)) ∧
      ∀ i j, missing false i j=true → normalized X Y (late swap i) (earlier (perms p) j) := by
  unfold Function.Injective
  decide

theorem number_pair : ∀ i j : Four, i≠j → ∃ a : Four → Four, Function.Injective a ∧ a 0=i ∧ a 1=j := by
  intro i j ne
  let b := Equiv.swap (0 : Four) i
  let t := b.symm j
  have bi : b 0 = i := Equiv.swap_apply_left ..
  have nz : 0 ≠ t := fun eq => ne (bi.symm.trans ((congrArg b eq).trans (b.apply_symm_apply j)))
  let e := (Equiv.swap (1 : Four) t).trans b
  refine ⟨e,e.injective,?_,?_⟩
  · simpa only [e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Four)≠1) nz] using bi
  · simp [e,t]

theorem twin_model (F : Family) (tw : twins F) (cap : ∀ i, (F i).card ≤ 2) (col : ∀ j, (trans F j).Nonempty) : model F := by
  obtain ⟨i,j,c,ne,hi,hj⟩ := tw
  obtain ⟨a,inj,ai,aj⟩ := number_pair i j ne
  let b := Equiv.swap (3 : Four) c
  have bc : b 3 = c := Equiv.swap_apply_left ..
  let B (t : Four) := univ.filter (fun k : Fin 3 => b k.castSucc ∈ F (a t))
  have small (t) : (B t).card ≤ 2 := by
    let f (k : Fin 3) := b k.castSucc
    have injf : Function.Injective f := b.injective.comp (Fin.castSucc_injective _)
    have sub : (B t).image f ⊆ F (a t) := by
      rintro u hu
      obtain ⟨k,h,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp h).2
    exact (card_image_of_injective (B t) injf).symm.le.trans ((card_le_card sub).trans (cap _))
  have union : B 2 ∪ B 3 = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨x,hx⟩ := col (b k.castSucc)
    obtain ⟨t,rfl⟩ := Finite.surjective_of_injective inj x
    have mem := (trans_mem ..).mp hx
    have sep : b k.castSucc ≠ c := fun eq => (Fin.castSucc_ne_last k) (b.injective (eq.trans bc.symm))
    fin_cases t
    · simp [ai,hi,sep] at mem
    · simp [aj,hj,sep] at mem
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem⟩)
  obtain ⟨swap,p,sinj,ginj,cover⟩ := three_columns (B 2) (B 3) (small 2) (small 3) union
  have translate (u z : Four) (ok : normalized (B 2) (B 3) u z) : b z ∈ F (a u) := by
    fin_cases u
    · have eq : z=3 := by simpa [normalized] using ok
      simp [eq,bc,ai,hi]
    · have eq : z=3 := by simpa [normalized] using ok
      simp [eq,bc,aj,hj]
    · obtain ⟨d,hd,mem⟩ := (by simpa [normalized] using ok : ∃ d : Fin 3, d.castSucc=z ∧ d∈B 2)
      exact hd ▸ (mem_filter.mp mem).2
    · obtain ⟨d,hd,mem⟩ := (by simpa [normalized] using ok : ∃ d : Fin 3, d.castSucc=z ∧ d∈B 3)
      exact hd ▸ (mem_filter.mp mem).2
  exact ⟨false,a ∘ late swap,b ∘ earlier (perms p),inj.comp sinj,b.injective.comp ginj,
    fun v w bad => translate _ _ (cover v w bad)⟩

theorem classify (F : Family) (row : ∀ i, (F i).Nonempty) (col : ∀ j, (trans F j).Nonempty)
    (left : ∀ i, (F i).card≤2) (right : ∀ j, (trans F j).card≤2) : model F := by
  by_cases hall : ∀ S : Finset Four, S.card ≤ (S.biUnion F).card
  · exact matching F hall
  · push_neg at hall
    obtain ⟨S,hs⟩ := hall
    rcases hall_failure F row col hs with tw|tw
    · exact twin_model F tw left col
    · apply flip F
      apply twin_model (trans F) tw right
      intro c
      obtain ⟨i,hi⟩ := row c
      exact ⟨i,by simpa using hi⟩

end MathPapers.Combinatorics.BKWCubicTwins
