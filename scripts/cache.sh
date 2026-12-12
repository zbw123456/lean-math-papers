#!/usr/bin/env bash
set -euo pipefail
PROJECT_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$PROJECT_ROOT"
export MATHLIB_CACHE_DIR="$PROJECT_ROOT/.tools/mathlib-cache"
bash scripts/lake.sh build Cache.Main
# Run the Lean program directly: no native compiler/static libraries required.
bash scripts/lake.sh env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.List.Basic Mathlib.Data.List.ProdSigma Mathlib.Algebra.Group.Fin.Basic Mathlib.GroupTheory.Perm.Option Mathlib.Tactic.Push Mathlib.Data.Nat.Prime.Factorial Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.GroupTheory.Perm.Sign Mathlib.NumberTheory.MulChar.Basic Mathlib.Data.Nat.Choose.Sum Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Factorial.BigOperators Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.Polynomial.Eval.Degree Mathlib.Data.Fintype.BigOperators Mathlib.Data.List.FinRange Mathlib.Data.List.Perm.Subperm Mathlib.Data.List.Permutation Mathlib.Data.Finset.Prod Mathlib.Data.List.Nodup Mathlib.GroupTheory.PGroup Mathlib.Order.Interval.Finset.Fin Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.MvPolynomial.Rename Mathlib.Data.Fin.Rev Mathlib.Data.ZMod.Basic Mathlib.NumberTheory.Wilson Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Prod Mathlib.Data.List.Dedup Mathlib.Data.List.Sublists \
  Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
  Mathlib.Combinatorics.Nullstellensatz Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Data.Nat.Choose.Dvd Mathlib.Data.Nat.Choose.Lucas \
  Mathlib.Algebra.Field.ZMod Mathlib.Algebra.Group.Pointwise.Finset.Basic \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fin.Tuple.Sort Mathlib.LinearAlgebra.Vandermonde Mathlib.FieldTheory.Finite.GaloisField Mathlib.FieldTheory.Finite.Basic \
  Mathlib.RingTheory.Polynomial.Pochhammer Mathlib.Data.Nat.Choose.Multinomial \
  Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.Data.Fintype.Units Mathlib.FieldTheory.IsAlgClosed.Basic \
  Mathlib.Data.Int.Interval Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph \
  Mathlib.Data.Set.Card Mathlib.Data.Nat.Pairing Mathlib.Data.Nat.Size Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Algebra.BigOperators.Fin Mathlib.LinearAlgebra.Matrix.Determinant.Basic \
  Mathlib.Tactic.FinCases Mathlib.Logic.Equiv.Fin.Basic Mathlib.Logic.Equiv.Fin.Rotate Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
  Mathlib.Data.Nat.Factorization.Induction Mathlib.Algebra.CharP.Two Mathlib.LinearAlgebra.Matrix.Basis \
  Mathlib.GroupTheory.Perm.Cycle.Basic Mathlib.Logic.Equiv.Basic Mathlib.GroupTheory.Perm.Fin Mathlib.Combinatorics.SimpleGraph.Path Mathlib.Combinatorics.SimpleGraph.Tutte Mathlib.Combinatorics.SimpleGraph.Metric \
  Mathlib.Data.Fintype.Perm Mathlib.Data.Matrix.Rank Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure \
  Mathlib.RingTheory.Localization.FractionRing Mathlib.LinearAlgebra.Dimension.Constructions \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Piecewise Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Sum Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Sqrt Mathlib.Tactic.NormNum \
  Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Data.List.Chain Mathlib.Data.Fin.VecNotation \
  Mathlib.Data.Finset.Sort \
  Mathlib.Combinatorics.Additive.CauchyDavenport
# The last module is only for the audit's deliberate forbidden-import negative control.
# No accepted MathPapers proof imports it; the control must fail with the audit diagnostic.

