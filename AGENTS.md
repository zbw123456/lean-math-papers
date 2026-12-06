# Project instructions

This repository formalizes selected mathematical results from research papers.
Use Chinese for user-facing project explanations unless requested otherwise.
The user explicitly selected inequalities, combinatorics, and algebra as the initial priorities.
Keep those as the main research tracks; broader analysis or arithmetic geometry is secondary unless requested.

## Proof integrity

- Preserve `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pins unless an upgrade is an explicit task.
- Do not add `sorry`, `admit`, new axioms, `native_decide`, unsafe proof shortcuts or unreviewed external proof oracles to accepted Lean modules.
- Reuse mathlib with attribution. Distinguish a new local proof from a new mathematical theorem and from the first formalization of a result.
- Keep one explicit `MathPapers.*` namespace per source, with named definitions and theorems on their own lines, so `scripts/verify.py` can enumerate them.
- Add new modules to `MathPapers.lean`; retain examples demonstrating meaningful boundary conditions.
- Run `python3 scripts/verify.py` after proof changes and inspect the axiom report. Only claim results for the exact successful source hashes.
- Cauchy–Davenport must follow Alon's polynomial route. Do not import `Mathlib.Combinatorics.Additive.*` into that proof or call an existing sumset bound. The verification command runs `scripts/CheckAlonDependencies.lean` to enforce the import boundary and inspect the transitive proof dependencies, requiring the Combinatorial Nullstellensatz.
- Alon Theorem 4.1 must likewise use its polynomial proof independently of Cauchy–Davenport. Preserve the explicit nonnegative-exponent condition, allow repeated padding roots without assuming `m < p`, and derive the characteristic bound as a conclusion. Its dependency audit also requires the padding, top-coefficient and grid-vanishing helpers.
- Alon Proposition 4.2 must use the local Theorem 4.1 and the proved Lemma 4.4 Vandermonde coefficient formula. Preserve distinct cardinalities, nonempty sets and the total-size ceiling; derive nonnegative `m` and nonzero factorial denominators. Audit the coefficient derivation through multinomial extraction and the falling-factorial determinant. The verification command also runs rejection controls in temporary files; only that deliberate negative control may import the forbidden additive module.
- Alon Theorem 4.3 must derive from the local Proposition 4.2, including erased-point reduction, subset monotonicity and critical-size shrinking in the saturated case. Preserve the prime-two and small-cardinality boundaries, and distinguish natural truncated subtraction from the paper's integer statement. Its audit requires the binary reduction and saturation helpers, with rejection controls for omissions.
- Alon Theorem 4.5's lower bound must derive from the local Proposition 4.2 via equation (7)'s greedy size profile, independent subset selection, and restricted-sum monotonicity. Preserve last-term positivity, strict decrease, the staircase minimum and exact-total shrinking in the saturated case. Keep the paper-facing integer interface and distinguish infeasible size profiles from nonexistence of distinct representatives. Audit the family reduction, one-unit/exact-total shrinking and greedy-profile helpers, with rejection controls for omissions. The sharpness proof uses nested initial intervals, sorted integer representatives and the verified lower bound. Keep the interval upper bound independent of the polynomial argument.
- Alon Theorem 4.6 must specialize the local integer Theorem 4.5 to a constant family. Prove the greedy formula, its sum and the adjacent-triangular-number identity. Preserve the exact-cardinality subset interpretation, the zero selection, and the empty sumset/nonpositive integer bound when `s > A.card`. The global natural-number interface must use `s * A.card + 1 - s^2`, adding one before truncated subtraction. Audit the specialization and selection-size boundary helpers, with rejection controls for omissions.
- Alon Proposition 4.7 must use `h = X₀X₁ - 1` in the local Theorem 4.1 directly. Prove degree two, extraction of the binomial coefficient, and its nonvanishing for `m < p`. Treat singleton sides separately by removing at most one inverse; preserve both nonempty assumptions. For saturation, shrink the right side to total cardinality `p + 3`. Audit coefficient extraction, direct independence from the other local sumset bounds, saturation and small-side boundaries, with rejection controls. Keep natural and integer subtraction interfaces distinct, and preserve the proved attainment classification, including the three small-prime exceptions at total size p+2.

## Paper correspondence

- Consult primary sources. Record preprint and publication years separately.
- For each accepted result, record the paper version/page/equation/theorem, all hypotheses, encoding choices, and differences in scope in `papers/`.
- Explicitly label metadata-only or abstract-only reads. Never imply that an unavailable full text was checked.
- A proof of a special case or lemma does not verify the whole paper.
- Do not classify an existing formalization as absent merely because a search failed.

## Project upkeep

- Maintain `papers/catalog.json`, its human-readable index, the theorem mapping, and verification reports together.
- Keep experiments outside the accepted default build and do not count incomplete work as verified.
- Prefer focused mathlib imports. Update `scripts/cache.sh` when adding new imports.
- The initial machine had very little disk space. Check free space before large downloads; remove only this task's reproducible caches if needed.
- `.tools/` contains the local Lean toolchain. Its `.olean` files and dependency objects are transparently compressed with byte-for-byte verification; native static libraries and editor metadata were restored from the official release. Prefer the focused interpreted cache script to avoid unnecessary downloads.

