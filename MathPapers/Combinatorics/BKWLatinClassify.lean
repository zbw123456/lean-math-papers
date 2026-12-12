import MathPapers.Combinatorics.BKWLatinRowCert0
import MathPapers.Combinatorics.BKWLatinRowCert1
import MathPapers.Combinatorics.BKWLatinRowCert2
import MathPapers.Combinatorics.BKWLatinRowCert3
import MathPapers.Combinatorics.BKWLatinRowCert4
import MathPapers.Combinatorics.BKWLatinRowCert5
import Mathlib.Tactic.FinCases

/-! The seven classes and the multiplicity of the long cycle, obtained from
twenty-four independently checked blocks. -/
namespace MathPapers.Combinatorics.BKWLatinClassify

open Finset BKWLatinIndex BKWLatinRowBlocks
open scoped BigOperators

theorem block (a : Fin 24) : Good a := by
  fin_cases a
  · exact BKWLatinRowCert0.block_0
  · exact BKWLatinRowCert0.block_1
  · exact BKWLatinRowCert0.block_2
  · exact BKWLatinRowCert0.block_3
  · exact BKWLatinRowCert1.block_4
  · exact BKWLatinRowCert1.block_5
  · exact BKWLatinRowCert1.block_6
  · exact BKWLatinRowCert1.block_7
  · exact BKWLatinRowCert2.block_8
  · exact BKWLatinRowCert2.block_9
  · exact BKWLatinRowCert2.block_10
  · exact BKWLatinRowCert2.block_11
  · exact BKWLatinRowCert3.block_12
  · exact BKWLatinRowCert3.block_13
  · exact BKWLatinRowCert3.block_14
  · exact BKWLatinRowCert3.block_15
  · exact BKWLatinRowCert4.block_16
  · exact BKWLatinRowCert4.block_17
  · exact BKWLatinRowCert4.block_18
  · exact BKWLatinRowCert4.block_19
  · exact BKWLatinRowCert5.block_20
  · exact BKWLatinRowCert5.block_21
  · exact BKWLatinRowCert5.block_22
  · exact BKWLatinRowCert5.block_23

theorem classified (k : Fin 720) : Verified k := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin 24 × Fin 30 ≃ Fin 720).surjective k
  exact (block a).1 b

theorem long_count : (∑ k : Fin 720, if long k then (1:ℕ) else 0) = 120 := by
  rw [←(finProdFinEquiv : Fin 24 × Fin 30 ≃ Fin 720).sum_comp (fun k => if long k then (1:ℕ) else 0),Fintype.sum_prod_type]
  change (∑ a, ∑ b, if long (combine a b) then 1 else 0) = _
  rw [Finset.sum_congr rfl (fun a _ => (block a).2)]
  decide

end MathPapers.Combinatorics.BKWLatinClassify
