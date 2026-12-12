# ![Lean for Math Papers](docs/assets/lean-math-papers.webp)

<p align="center">
  <a href="MathPapers.lean"><strong>Lean sources</strong></a> &nbsp;·&nbsp;
  <a href="papers/CATALOG.md"><strong>Paper catalog</strong></a> &nbsp;·&nbsp;
  <a href="reports/VERIFICATION.md"><strong>Verification report</strong></a> &nbsp;·&nbsp;
  <a href="#reproduce-the-checks"><strong>Run the checks</strong></a>
</p>

**Lean for Math Papers** reconstructs selected proofs from research papers in Lean 4. Each entry connects a statement in the paper to its Lean definitions, hypotheses, proof and verification record.

| Explore | Start with | What to look for |
| --- | --- | --- |
| [Inequalities](#a-first-proof) | [Bhatia–Davis variance bound](MathPapers/Probability/BhatiaDavis.lean) | A finite-sum identity and its equality cases |
| [Combinatorics and algebra](#the-polynomial-method) | [Alon's proof of Cauchy–Davenport](MathPapers/Combinatorics/CauchyDavenportPolynomial.lean) | How one nonzero coefficient forces a sumset bound |
| [Graph algorithms](#graph-coloring-algorithms) | [List edge coloring](MathPapers/Combinatorics/BKWTheoremThree.lean) | A constructive proof with a verified running-time bound |
| [Research notes](#research-notes) | [Total coloring of complete bipartite graphs](papers/cgmn-2026-lemma-8.md) | Special cases, sharp bounds and open questions |

The main research areas are **inequalities, combinatorics and algebra**. The project also applies inequalities to probability and develops shared tools for finite sets, finite fields and polynomials. Many linked research notes are in Chinese.

<details>
<summary>How papers are selected</summary>

The initial search spanned roughly 1990–2026. The first 11 candidates appeared in 1999–2024. The [catalog](papers/CATALOG.md) also includes earlier work needed for the proofs. Papers by Croot–Lev–Pach, Ellenberg–Gijswijt and Huang remain research candidates. The [roadmap](docs/ROADMAP.md) explains the selection process and what each status means.

</details>

## A first proof

Take a finite family of real numbers $m\le x_i\le M$ with nonnegative weights $w_i$ summing to one. Write $\mu=\sum_i w_i x_i$ and $V=\sum_i w_i(x_i-\mu)^2$. The Bhatia–Davis bound gives

$$
V\le (M-\mu)(\mu-m)\le \frac{(M-m)^2}{4}.
$$

The [Lean proof](MathPapers/Probability/BhatiaDavis.lean) identifies the gap in the first inequality as the weighted sum of $(M-x_i)(x_i-m)$. Each term is nonnegative, so equality holds precisely when every observation with positive weight is an endpoint. Zero-weight observations may lie anywhere in the interval.

The [paper notes](papers/bhatia-davis-2000.md) trace the bound to Bhatia and Davis (2000). The scalar argument was checked against Murty's 2003 proof. Only publication metadata was available for the original paper. The Lean files also provide an equal-weight formulation. The eight main theorems, four [boundary examples](MathPapers/Examples/BhatiaDavis.lean) and two definitions all belong to this one finite scalar result. The matrix and operator results lie outside this formalization. Mathlib already has a general probability-space version.

## Reproduce the checks

From the repository root, run

```bash
python3 scripts/verify.py
```

The main Lean 4.19 build runs `lake build` and `#print axioms`. The [machine-readable report](reports/verification.json) records the build status, dependencies of individual declarations and SHA-256 hashes. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The verifier rejects placeholders and extra axioms. A failed run sets the report status to `failed`.

The verification suite includes **2,917 negative controls**. These temporary tests check that the audit rejects forbidden imports and missing proof steps. A successful report applies only to the source hashes it records. The paper notes document the separate human check that the Lean statements capture the intended mathematics.

<details>
<summary><strong>Set up a fresh checkout</strong></summary>

Install elan with the [official Lean instructions](https://lean-lang.org/install/). The wrapper uses the project-local toolchain when available and otherwise finds Lake on `PATH`.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 bash scripts/lake.sh update
bash scripts/cache.sh
python3 scripts/verify.py
```

For a build alone or a single-file check, use

```bash
bash scripts/lake.sh build
bash scripts/lake.sh env lean MathPapers/Probability/BhatiaDavis.lean
```

The reproducible baseline pins [Lean](lean-toolchain) to `leanprover/lean4:v4.19.0` and mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). Keep [the dependency lockfile](lake-manifest.json) in place.

The first build of Theorem 7.3 fetches 12 parity-proof files from a pinned commit. It checks each upstream and ported SHA-256 hash before compiling locally. The [port manifest](papers/alon-1999-parity-port.json) identifies the sources. The originals remain in `.tools/alon-parity-sources/` for offline rebuilds.

The initial setup needs network access and free disk space. The cache script runs the cache tool through the Lean interpreter and fetches dependencies for the current results and rejection tests. The existing Cauchy–Davenport module is fetched solely for a forbidden-import test. Keep the cache script in sync with new imports to avoid downloading all of mathlib. Paper PDFs, downloaded toolchains and dependency caches stay outside Git. The catalog links to the originals.

</details>

<details>
<summary><strong>Separate builds and cache recovery</strong></summary>

The [Four Color Theorem integration](integrations/fourcolor/README.md) runs separately on Lean 4.34.0-rc2. It checks 633 configurations, Alon's Corollary 7.5 and completeness of the plane graph search in Section 10. The main verifier compares the current original and ported sources against the hashes from the [joint run](reports/alon-7-5-joint.json). The matching routine for BKW Theorem 6 also has its own toolchain, Lean 4.34.1.

On the original Mac, Lean lives in `.tools/` without any global shell changes. The Lean and dependency `.olean` files use transparent macOS compression with SHA-256 checks before and after compression. Native static libraries and editor metadata temporarily removed during setup were restored from the official release.

The [private cache release](https://github.com/zbw123456/lean-math-papers-cache/releases/tag/cache-2026-11-22) archives the build and download caches from November 22, 2026. On a matching platform, checkout and dependency set, authorized users can run `python3 scripts/restore-cache.py`. The script checks the archive and each file against SHA-256 hashes and refuses to overwrite existing cache directories. See the [backup summary](reports/cache-backup.json). Cleanup retained the toolchain, dependency sources and original parity proofs. Restore the cache or run `bash scripts/cache.sh` before verifying again.

</details>

## The polynomial method

The [coverage map](papers/alon-1999-coverage.json) follows the numbering in the author manuscript of Noga Alon’s 1999 paper *Combinatorial Nullstellensatz*. Lean has checked **29 of the 31 numbered entries** under the models documented in the notes. Entries 7.1 and 8.4 are conjectures in the paper. The [section guide](papers/alon-1999-final-sections.md) covers the foundations, results 7.3–7.5, permanents, the five ideal criteria in Section 9 and the algorithmic questions in Section 10.

### Cauchy–Davenport

For nonempty subsets $A,B$ of the prime field $\mathbb F_p$, [Theorem 3.2](papers/alon-1999.md) states

$$
|A+B|\ge \min\bigl(p, |A|+|B|-1\bigr).
$$

The [polynomial proof](MathPapers/Combinatorics/CauchyDavenportPolynomial.lean) handles the dense case by the pigeonhole principle. Otherwise, a putative small sumset can be enlarged to build a polynomial that vanishes on the grid. Its leading coefficient is nonzero modulo $p$, contradicting mathlib's Combinatorial Nullstellensatz. The [public theorem and both corollaries](MathPapers/Combinatorics/CauchyDavenport.lean) use this derivation directly. [Six examples](MathPapers/Examples/CauchyDavenport.lean) test equality, necessary assumptions, the smallest prime, the dense case and the empty product in degree zero.

<details>
<summary><strong>Section 4 · Restricted sums and equality cases</strong></summary>

**[Theorem 4.1](papers/alon-1999-restricted-sums.md).** Take nonempty sets $A_i\subseteq\mathbb F_p$ of sizes $c_i+1$ and a polynomial $h$. Suppose $m=\sum_i c_i-\deg h\ge 0$. If the coefficient of $\prod_i X_i^{c_i}$ in $(\sum_i X_i)^m h$ is nonzero, the grid points where $h$ is nonzero yield at least $m+1$ distinct sums. In particular, $m\lt p$ follows from the bound. The [proof](MathPapers/Combinatorics/RestrictedSums.lean) allows repeated padding roots and proves preservation of the top coefficient and vanishing on the grid. Its core works over any integral domain. [Seven checks](MathPapers/Examples/RestrictedSums.lean) cover degree zero, equality with a nonconstant restriction, repeated roots and necessity of the coefficient hypothesis.

**[Proposition 4.2 and Lemma 4.4](papers/alon-1999-distinct-sums.md).** For $n$ nonempty sets of pairwise distinct sizes with $\sum_i |A_i|\le p+\binom{n+1}{2}-1$, sums of distinct representatives take at least $\sum_i |A_i|-\binom{n+1}{2}+1$ values. The proof derives the Vandermonde coefficient formula and applies Theorem 4.1. Nine checks cover coefficients, boundaries and equality.

**[Theorem 4.3 · Erdős–Heilbronn](papers/alon-1999-erdos-heilbronn.md).** Sums of two different elements of $A$ take at least $\min(p,2|A|-3)$ values. The reduction to Proposition 4.2 deletes one point and shrinks to a critical subset in the saturated case. Nine checks include the empty set, sizes one and two, $p=2$, equality and counterexamples. The interfaces distinguish truncated natural subtraction from integer subtraction.

**[Theorem 4.5 · Families of sets](papers/alon-1999-general-restricted-sums.md).** For nonempty subsets of $\mathbb F_p$ with sizes $b_0\ge\cdots\ge b_k$, equation (7) sets $b_0^{\prime}=b_0$ and $b_i^{\prime}=\min(b_{i-1}^{\prime}-1,b_i)$. If $b_k^{\prime}\gt 0$, sums of distinct representatives take at least $\min(p,\sum_i b_i^{\prime}-\binom{k+2}{2}+1)$ values. The reduction to Proposition 4.2 proves the staircase minimum, lowers the total one unit at a time and selects subsets independently at the target total. It includes 13 checks. The [sharpness proof](MathPapers/Combinatorics/GreedySharpness.lean) uses nested initial intervals modulo $p$ and sorted representatives to attain the bound for every admissible size profile.

**[Theorem 4.6 · A single set](papers/alon-1999-fixed-cardinality-sums.md).** Sums of $s$ distinct elements of $A$ take at least $\min(p,s|A|-s^2+1)$ values. The proof specializes Theorem 4.5 using the constant-family greedy formula and an identity for consecutive triangular numbers. If $s\gt |A|$, the sumset is empty and the integer bound is nonpositive. The natural-number expression $s|A|+1-s^2$ adds one before truncating. Fourteen checks include zero, one, full-size selection and saturation.

**[Proposition 4.7 · Product restriction](papers/alon-1999-product-restricted-sums.md).** For nonempty $A,B$, sums $a+b$ with $ab\ne1$ take at least $\min(p,|A|+|B|-3)$ values. Apply Theorem 4.1 directly with $h=X_0X_1-1$, extract the binomial coefficient and prove it is nonzero. The saturated case shrinks the combined size to $p+3$. A singleton side excludes at most one inverse. The proof includes 17 checks. The [classification of equality](MathPapers/Combinatorics/ProductSharpness.lean) covers all nonempty sizes. For sizes at least two, the only exceptions are $(2,2)$ modulo 2 and $(2,3),(3,2)$ modulo 3. With a singleton opposite a set of size $r$, the minimum is $r-1$.

</details>

<details>
<summary><strong>Sections 5–7 · Vector spaces, Boolean grids and list coloring</strong></summary>

**[Theorem 5.1 · Hopf–Stiefel](papers/alon-1999-vector-space-sums.md).** For nonempty finite subsets of a vector space of any dimension over $\mathbb F_p$, the bound is $|A+B|\ge\beta_p(|A|,|B|)$. The program computes the least degree in equation (8). The proof identifies the key grid coefficient as a binomial coefficient and transfers the finite-field argument through the finite span. For every pair of sizes that fits in the space, the sum of two coordinate initial segments in base $p$ is exactly the initial segment of the predicted length.

**[Theorem 6.1 · Regular subgraphs](papers/alon-1999-regular-subgraph.md).** A finite loopless multigraph of maximum degree at most $2p-1$ and average degree greater than $2p-2$ has a nonempty $p$-regular subgraph for prime $p$. A nonvanishing point on the Boolean grid selects edges, and each incident vertex has selected degree exactly $p$. A doubled triangle at $p=3$ shows why the average-degree inequality is strict.

**[Proposition 6.2 · Clique divisibility](papers/alon-1999-clique-divisibility.md).** In a finite simple graph with $|V|\gt d(p-1)$, some nonempty vertex set meets a multiple of $p$ cliques of order $d$. Reordering the inclusion–exclusion sum counts each such clique once. For every prime $p$ and positive $d$, a counterexample exists at equality.

**[Theorem 6.3 · Covering a cube](papers/alon-1999-hypercube-cover.md).** If real affine hyperplanes cover every vertex of the $n$-cube except one and miss that vertex, at least $n$ hyperplanes are necessary. Flipping coordinates moves any specified missing vertex to the origin. The opposite coordinate faces attain the bound. The notes explain a sign correction in the manuscript.

**[Theorem 7.2 · Alon–Tarsi](papers/alon-1999-list-coloring.md).** Fix an orientation. If the counts of even and odd Eulerian edge sets differ, lists of size at least one more than each vertex's outdegree admit a proper vertex coloring. The proof uses the corresponding integer coefficient of the graph polynomial.

**[Corollary 7.5](reports/alon-7-5-joint.json).** The joint build supplies the formal Four Color Theorem. Callers provide the graph and embedding hypotheses. The [integration guide](integrations/fourcolor/README.md) explains how to reproduce this build.

</details>

<details>
<summary><strong>What the dependency audits check</strong></summary>

The audits follow transitive proof dependencies. For 3.2 and 4.1, including their public interfaces, they require the Combinatorial Nullstellensatz and reject existing sumset bounds and their modules.

| Result | Required proof steps |
| --- | --- |
| 4.1 | Padding, preservation of the top coefficient and grid vanishing, independently of the local Cauchy–Davenport proof |
| 4.2 and 4.4 | Theorem 4.1 and the Vandermonde formula, with a separate check of its coefficient derivation |
| 4.3 | Proposition 4.2, deletion of a point, subset reduction, saturation and small sets |
| 4.5 | Proposition 4.2, independent subsets, exact-total shrinking of a strictly decreasing sequence and the greedy recurrence |
| 4.5 equality | Interval cardinalities, the sorted upper bound and the verified integer lower bound |
| 4.6 | The integer form of 4.5, the constant-family formula, its sum and the zero and oversized selections |
| 4.7 | A direct use of 4.1, the restriction polynomial, binomial coefficient, saturation and singleton cases, independent of other local sumset bounds |
| 5.1 | The finite span, finite-field model and grid polynomial. The initial-segment equality requires both inclusions and carry-free addition. The minimum uses both the construction and the lower bound. |
| 6.1 | The squarefree coefficient, Combinatorial Nullstellensatz, nonempty edge set and endpoint degrees. The audit checks for external regular-subgraph existence theorems. |
| 6.3 | Coordinate flips, cancellation at the origin, the key coefficient and Combinatorial Nullstellensatz. The coordinate-face construction is checked independently. |
| 7.2 | Expansion over edge sets, vertexwise degree balance, the signed integer count, vertex numbering and a proper coloring from the integer grid |

</details>

## Graph coloring algorithms

[Section 10 of Alon's manuscript](papers/alon-1999-final-sections.md) asks how efficiently one can find the objects that the proofs guarantee. The Boolean grid has $2^n$ candidates for exhaustive search. For a 2-connected cubic plane graph, the program reads the incidence table and edge lists with exactly three distinct colors each. With three entries per edge the search has $3^m$ candidates for $m$ edges. The [joint build](integrations/fourcolor/README.md) uses Corollary 7.5 to prove that the search returns a valid coloring. The polynomial running-time result below covers the bipartite case.

### Edge coloring

The [Borodin–Kostochka–Woodall paper notes](papers/borodin-kostochka-woodall-1997.md) (BKW, 1997) trace the matching construction in Lemma 3.1, the proofs and executable examples. The sequential scan model accounts for output. Let $n$ be the vertex count, $m$ the edge count and $L$ the total length of the input lists. List sizes count **distinct** colors. Parallel edges count separately toward degree.

| Algorithm | Sufficient list size at edge $uv$ | Verified time bound |
| --- | --- | --- |
| [Cubic bipartite graphs](MathPapers/Combinatorics/BKWAlgorithm.lean) | Three colors | $2000(m+1)^4$ |
| [Theorem 3 · Bipartite multigraphs](MathPapers/Combinatorics/BKWTheoremThree.lean) | $\max(d(u),d(v))$ | $10000(m+L+1)^5$ |
| [Theorem 3 · Multiple coloring](MathPapers/Combinatorics/BKWMultiple.lean) | $t\max(d(u),d(v))$ | $10000(m+L+1)^5$ |
| [Theorem 4 · Loopless multigraphs](MathPapers/Combinatorics/BKWShannon.lean) | $\max(d(u),d(v))+\lfloor\min(d(u),d(v))/2\rfloor$ | $21000(n+m+L+1)^5$ |

The cubic algorithm reads both endpoint arrays and returns a vector of edge colors. Its time bound includes construction of the initial ordinary edge coloring. The multiple-coloring algorithm uses Theorem 1 and Corollary 1.1 to choose exactly $t$ colors per edge, with disjoint sets on distinct adjacent edges. Theorem 4 computes a greedy cut and applies Lemma 4.1 and Theorem 3, giving the uniform Shannon bound $\lfloor 3\Delta/2\rfloor$.

<details>
<summary><strong>Theorems 5–9 · Total coloring, sparse graphs and surfaces</strong></summary>

**[Theorem 5 and Corollaries 5.1–5.2](MathPapers/Combinatorics/BKWTotalColoring.lean).** First color vertices in each component of the underlying simple graph. For lists of at least the vertex degrees, each component needs a vertex with a spare color or a block that is neither complete nor an odd cycle. Remove endpoint colors from the edge lists, then use Theorem 3 or 4. The local bounds retain both endpoint degrees. Uniform lists of size $\Delta+2$ suffice for bipartite multigraphs and $\lfloor3\Delta/2\rfloor+2$ for general loopless multigraphs. See the [time analysis](MathPapers/Combinatorics/BKWTotalTime.lean).

**[Theorem 6](papers/borodin-kostochka-woodall-1997.md).** Every finite loopless multigraph of maximum degree $\Delta\ge2$ admits an ordinary total coloring with at most $\lfloor3\Delta/2\rfloor+1$ colors. Two and three parallel edges attain four and five colors, respectively. The construction uses bridge decomposition, regular completion, a Tutte 2-factor, a maximal bipartite subgraph and Theorem 4 on the remaining edges. A shared bit encoding connects the Lean 4.19 project with the Lean 4.34.1 matching routine. The [full running time](MathPapers/Combinatorics/BKWProtocolTime.lean) is polynomial in $n+m$.

**[Theorem 7](MathPapers/Combinatorics/BKWTheoremSeven.lean).** The list edge and total coloring algorithms cover both degeneracy and maximum average degree, including the paper's threshold exceptions. [Corollaries 7.1 and 7.2](MathPapers/Combinatorics/BKWSevenCorollaries.lean) give five girth thresholds for surfaces, the negative Euler characteristic thresholds and exact list chromatic indices and list total chromatic numbers in terms of the actual maximum degree.

**[Theorem 8](MathPapers/Combinatorics/BKWTheoremEight.lean).** In a nonempty simple graph embedded on a surface of nonnegative Euler characteristic with minimum degree at least two, the algorithm finds an edge of endpoint degree sum at most 13, a 2-alternating cycle or a 3-alternating subgraph. The search reads only the endpoint table. See the [discharging argument and timing model](papers/borodin-kostochka-woodall-1997.md#%E7%AC%AC-6-%E8%8A%82%E5%AE%9A%E7%90%86-8).

**[Theorem 9](MathPapers/Combinatorics/BKWTheoremNine.lean).** For simple graphs on the same surfaces with maximum degree at most $\Delta$ and $\Delta\ge12$, Theorem 8 supplies configurations and Theorem 3 colors the bipartite parts. Lists of size $\Delta$ suffice for edge coloring and lists of size $\Delta+1$ on every vertex and edge suffice for total coloring. See the [proof and algorithm analysis](papers/borodin-kostochka-woodall-1997.md#%E7%AC%AC-6-%E8%8A%82%E5%AE%9A%E7%90%86-9).

</details>

### Theorems C and D

BKW Section 7 uses the labels C and D for both [proved theorems](MathPapers/Combinatorics/BKWSectionSeven.lean) and [separate conjectures](MathPapers/Combinatorics/BKWSectionSevenQuestions.lean). The [theorem proofs](papers/borodin-kostochka-woodall-1997.md#%E7%AC%AC-7-%E8%8A%82%E5%AE%9A%E7%90%86-cd) use Corollaries 5.1 and 5.2.

| Loopless multigraph | Colors per vertex | Colors per edge |
| --- | --- | --- |
| C · Bipartite, $\Delta\ge2$ | $\Delta$ | $\Delta+2$ |
| D · Connected, excluding simple complete graphs and odd cycles | $\Delta$ | $\lfloor3\Delta/2\rfloor+2$ |
| D · Any | $\lfloor3\Delta/2\rfloor+2$ | $\lfloor3\Delta/2\rfloor+2$ |

The [counterexamples after Theorem C](papers/borodin-kostochka-woodall-1997.md#%E5%AE%9A%E7%90%86-c-%E5%90%8E%E7%9A%84%E5%AE%8C%E5%85%A8%E4%BA%8C%E9%83%A8%E5%9B%BE%E5%8F%8D%E4%BE%8B) show why the two list sizes matter. For every fixed natural number $c$, the [Lean construction](MathPapers/Combinatorics/BKWTheoremCCounterexamples.lean) gives a complete bipartite graph with lists of exactly $\Delta+c$ colors on vertices and $\Delta$ on edges that admit no total coloring. On $K_{d,d}$ for every $d\ge1$, even a common list of $d+1$ colors for all vertices and edges fails.

## Research notes

**BKW Conjecture C** asks whether every bipartite multigraph admits a total coloring from arbitrary lists of at least $\Delta+2$ colors on vertices and $\Delta+1$ colors on edges. The general statement remains a conjecture in this project. The notes below distinguish proved special cases, reductions and counterexamples to stronger claims.

For simple complete bipartite graphs, the [first implementation](MathPapers/Combinatorics/MZNCompleteBipartite.lean) covers every $K_{2,n}$ using the [Matsuo–Zhou–Nishizeki results](papers/matsuo-zhou-nishizeki-2007.md). The [general construction](MathPapers/Combinatorics/CGMNLemmaEight.lean) for $K_{a,t}$ with $1\le a\lt t$ uses [Lemma 8 of the 2026 preprint](papers/cgmn-2026-lemma-8.md) by Cames van Batenburg, Goedgebeur, Mazzuoccolo and Negrini (CGMN). For $K_{t-1,t}$ with $t\ge3$, the smaller side needs $t+2$ colors per vertex, the larger side only $t$, and each edge $t+1$. Adding the missing vertices and restricting the coloring gives the unbalanced cases.

<details>
<summary><strong>Complete bipartite graphs · Sharp list sizes and polynomial coefficients</strong></summary>

For $K_{t,t}$, the two middle columns give sufficient list sizes for individual vertices on the two sides.

| Graph | Left | Right | Edges | Proof or refinement |
| --- | --- | --- | --- | --- |
| $K_{3,3}$ | 5 | 5 | 4 | [Sharpness](papers/bkw-three-three.md). Reducing either the vertex or the edge list size by one can make total coloring impossible. |
| $K_{4,4}$ | 4 | 6 | 5 | [Coefficient](papers/bkw-four-four.md). The total graph polynomial has the required coefficient $+576$. Two lower-bound examples test the uniform allowances. |
| $K_{5,5}$ | 6 | 7 | 6 | [Matching](papers/bkw-five-five.md). Five colors suffice on the diagonal matching. The proof checks a cyclic norm, a coefficient of 4 modulo 5 and two lower-bound examples. In particular, 7 per vertex and 6 per edge suffice. |
| $K_{6,6}$ | 6 | 8 | 7 | [Latin squares](papers/bkw-six-square.md). The signed difference 276,480 for reduced Latin squares of order 7 gives the graph coefficient 199,065,600. |
| $K_{p,p}$ for prime $p$ | $p+2$ | $p+2$ | $p+1$ | [Cyclic orbits](papers/bkw-prime-square.md). A cyclic-orbit congruence permits lists of size $p$ on matching edges. |

- [Hall extensions and cellwise bounds for balanced complete bipartite graphs](papers/cgmn-2026-square-extension.md)
- [A direct derivation of Lemma 8 from Corollary 11 and Proposition 12](papers/cgmn-2026-augmented-directions.md)
- [Residual vertex lists in regular bipartite graphs, seven triples and sharp bounds](papers/bkw-regular-residual.md)
- [Folded polynomial coefficients at prime orders](papers/bkw-prime-folded-coefficient.md)
- [List sizes on arbitrary partial matchings and a three-star counterexample](papers/bkw-arbitrary-matching-lists.md)
- [Integer folded coefficients at every positive order and the composite-modulus boundary](papers/bkw-integer-folded-coefficient.md)
- [Executable solver for prime orders, input length and restriction to components](papers/bkw-prime-solver.md)
- [Solvers for prime and unbalanced cases using the original color labels, with parameterized costs](papers/bkw-named-lists.md)
- [Triangular edge lists, short lists by row and an executable column selection](papers/cgmn-triangular-lists.md)
- [Short lists in a rectangle and a density condition for full columns](papers/cgmn-short-density.md) with any $t-1$ short lists
- [Side-specific lists in rectangles of order six, independent component orientations and bounds outside the 2-core](papers/bkw-six-core-profile.md)

</details>

<details>
<summary><strong>Replacement graphs · Ordinary versus list total coloring</strong></summary>

For every nonempty finite loopless $t$-regular base graph with $t\ge3$, the [replacement graph](papers/cgmn-2026-replacement.md) $R_t(G)$ has ordinary total chromatic number $t+1$. Lists of $t+2$ colors on each vertex and edge always suffice.

For a simple base graph, the [list total chromatic number](papers/cgmn-2026-exact-gap.md) is exactly $t+2$. The proof constructs lists of size $t+1$ on every object with no total coloring. Taking $K_{t,t}$ as the base gives a bipartite family. At $t=3$ the graph has 30 vertices, ordinary total chromatic number 4 and list total chromatic number 5. For all bipartite multigraphs the [gap is at most one](papers/cgmn-color-gap.md), so this family attains the bound.

[CGMN Section 5](papers/cgmn-2026-final-remarks.md) gives nonregular examples without isolated vertices for every maximum degree $t\ge3$. Every intermediate subgraph retaining the six paths of the specified $K_4$ subdivision and their full replacement blocks has the same two chromatic numbers $t+1$ and $t+2$.

- [Extending an external coloring through partial replacements and determining exact chromatic numbers](papers/cgmn-partial-upper.md)
- [Counting lost colors on connecting edges, assigning incidences and solving with local bounds](papers/cgmn-connector-budgets.md)
- [Parity cancellation for orientations](papers/cgmn-2026-orientation-parity.md). On a graph decomposed into edge-disjoint cliques, fix all outdegrees. Even and odd orientations that fail transitivity on some clique pair off. A unique orientation transitive on every clique leaves a difference of one in absolute value, so Alon–Tarsi gives list colorability.

</details>

<details>
<summary><strong>Structural conditions · Forests, palettes and the 2-core</strong></summary>

The **support** is the simple graph obtained by merging parallel edges. Its 2-core remains after repeated deletion of vertices with fewer than two distinct neighbors.

- [A local degree condition on one side](papers/bkw-local-shore.md) suffices for bipartite multigraphs. For simple bipartite graphs, [degree-preserving rectangular embeddings](papers/bkw-rectangle-subgraphs.md) may be chosen separately for each nontrivial component.
- [Forest supports](papers/bkw-forest.md) admit a greedy algorithm and exact ordinary and list total chromatic numbers. [Precoloring one side](papers/bkw-shore-precolor.md) and a [support-degree condition](papers/bkw-support-lists.md) give further sufficient conditions, including even multicycles with arbitrary edge multiplicities.
- [Reduction to the 2-core](papers/bkw-core-lift.md) preserves the two list bounds for any full-graph degree bound $D$. If the core is bipartite and $d_K(x)+|N_K(x)|\le D+2$ at each core vertex, a polynomial algorithm uses $D+2$ colors per vertex and $D+1$ per edge.
- [Common and vertex-specific edge palettes](papers/bkw-edge-palette.md) admit executable vertex-first algorithms. For arbitrary lists, it suffices that each vertex on one side meets at most one edge with an endpoint of maximum degree. This includes the case of a unique maximum-degree vertex with no parallel edges incident to it.
- [2-choosable supports](papers/ert-two-choosability.md) permit lists of size $d(v)+2$ on vertices and $\max(d(u),d(v))$ on edges. The proof covers the even theta family, extension from the 2-core and two complete bipartite boundary cases.
- [Solving components with small cores using the original color labels, local bounds and polynomial cost](papers/bkw-component-solver.md)
- [Bipartite multigraphs with at most one branch vertex in each component of the support 2-core](papers/bkw-bouquet.md)
- [Prescribed colors at several centers on one side and the half-degree boundary](papers/bkw-hubs.md)
- [Support degree at most two on one side and monotone projection](papers/bkw-two-bank.md)

</details>

<details>
<summary><strong>Small simple bipartite graphs · Through eleven vertices</strong></summary>

- [Up to six vertices, side-specific bounds for rectangles and restriction from balanced graphs](papers/bkw-small-bipartite.md)
- [Up to eight vertices, the cube and two coefficient certificates](papers/bkw-eight-vertices.md)
- [Up to nine vertices, five patterns of missing entries and components with small cores](papers/bkw-nine-vertices.md)
- [Ten-vertex cubic hosts and their ordinary total chromatic numbers](papers/bkw-ten-cubic-hosts.md)
- [Ten-vertex subcubic graphs, five host types and a corollary for core components](papers/bkw-ten-subcubic.md)
- [High degrees on ten vertices, a side of size four and the two-color threshold in ACK Proposition 19](papers/bkw-ten-high-degree.md)
- [A side of size four, maximum degree at most four and three configurations in a four-by-six array](papers/bkw-four-shore-degree-four.md)
- [Reduction on ten vertices to a 19-edge host and the dense cases](papers/bkw-ten-five-reduction.md)
- [A six-point finite-difference certificate for the 19-edge five-by-five host](papers/bkw-host-four.md)
- [All simple bipartite graphs on at most ten vertices and the extension to 2-core components](papers/bkw-ten-final.md)
- [Maximum degree at most three on up to eleven vertices or with one side of size five at any order](papers/bkw-eleven-cubic.md)
- [Maximum degree five on up to eleven vertices](papers/bkw-eleven-five.md)
- [Maximum degree four on up to eleven vertices, reduced to fifteen tables](papers/bkw-eleven-four.md)
- [Four tables with two degree-two columns](papers/bkw-eleven-easy.md)
- [Six tables with one degree-two column](papers/bkw-eleven-single.md)
- [The full maximum-degree-four case on up to eleven vertices](papers/bkw-eleven-high.md)
- [All simple bipartite graphs on at most eleven vertices and the extension to 2-core components](papers/bkw-eleven-final.md)

</details>

<details>
<summary><strong>Choosability · Palette sizes and asymmetric thresholds</strong></summary>

- [Minimum order of a bipartite graph that is not 3-choosable and sharp bounds for balanced graphs](papers/hmt-three-choosability.md)
- [Recurrence for the order of bipartite counterexamples and explicit lists on 40 and 304 vertices](papers/hmt-recurrence.md)
- [A product threshold for asymmetric lists and applications to total coloring on up to eight vertices](papers/ack-asymmetric-threshold.md)
- [Fixed palettes in Corollaries 1.1 and 1.2 and sharp vertex bounds for balanced graphs](papers/hmt-fixed-palette.md)
- [The exact threshold for a one-unit deficit in two-element lists and applications on 17 vertices](papers/ack-binary-deficit.md)

</details>

<details>
<summary><strong>Crown graphs · Latin squares, congruences and embeddings</strong></summary>

Deleting a perfect matching from $K_{p,p}$ gives a crown graph. For odd primes $p$, its [list total chromatic number](papers/bkw-crown-general.md) is exactly $p$.

- [Five-color lists on the ten-vertex crown graph](papers/bkw-crown-five.md)
- [Row and column signs of idempotent Latin squares of odd prime order and two translation reductions](papers/bkw-prime-crown-excess.md)
- [Exact polynomial coefficient and its valuation at odd primes](papers/bkw-crown-exact.md)
- [Idempotent Latin squares of order four and a coefficient check for the cube](papers/bkw-crown-four.md)
- [Bounds for orders one through five and the exception at order two](papers/bkw-crown-boundary.md)
- [Orders one above an odd prime and extensions of Latin squares](papers/bkw-crown-plus.md)
- [Coefficients modulo the prime square](papers/bkw-crown-residue.md) at orders $p$ and $p+1$
- [Prime divisors of crown coefficients and signed counts of idempotent squares](papers/bkw-crown-divisor.md)
- [Perfect matchings in complements and exact bounds for regular bipartite endpoint tables](papers/bkw-crown-host.md)
- [Hall obstructions to crown embeddings and a corollary for graphs without 4-cycles](papers/bkw-crown-hall.md)
- [Extending uniform lists from the support 2-core and a criterion for saturated parallel classes](papers/bkw-crown-core.md)

</details>

<details>
<summary><strong>Could the two total chromatic numbers differ by two?</strong></summary>

These reductions give necessary conditions on a smallest witness to a gap of two.

- [Exact 2-core formulas for both total chromatic numbers of loopless multigraphs](papers/bkw-crown-numbers.md)
- [The CGMN gap question, reduction to the 2-core and minimum-order witnesses](papers/bkw-crown-witness.md)
- [Partitions without crossing edges and connectivity of a smallest witness](papers/bkw-crown-split.md)
- [Extending across one edge and degree-sum restrictions](papers/bkw-crown-edge.md)
- [Connectivity after deletion in the total graph, list bounds and per-object degree lower bounds](papers/bkw-crown-brooks.md)
- [Corrections for parallel edges and the structure of an edge at equality](papers/bkw-crown-multi.md)
- [Hall extensions on local cliques and upper bounds on edge multiplicities](papers/bkw-crown-bundle.md)

</details>

<details>
<summary><strong>Juvan–Mohar–Škrekovski · Five-list total coloring of subcubic graphs</strong></summary>

- [Lemma 3.2, cycles with half-edges and an exact coefficient](papers/jms-cycle-halfedges.md)
- [Lemma 3.3 and precoloring one half-edge for any cycle length](papers/jms-thick-halfedges.md)
- [Distinct half-edge colors on triangles and two opposite pairs on 4-cycles](papers/jms-small-halfedges.md)
- [Shortest cycles in simple cubic graphs, shared external neighbors and edge indices](papers/jms-ring.md)
- [Local coloring by the number of shared external neighbors](papers/jms-pattern.md)
- [Extending five-list colorings across shortest cycles and a degree bound for minimal gap witnesses](papers/jms-paste.md)
- [Theorem 3.1 for loopless subcubic multigraphs with half-edges and sharpness](papers/jms-bound.md)
- [Corollary 3.1, dynamic programming on a shortest cycle and scan counts](papers/jms-dp.md)
- [Non-backtracking closed walks and a search for a shortest cycle in the support](papers/jms-walk.md)
- [Executable local extensions after three types of edge deletion and an enumeration bound for five objects](papers/jms-local.md)
- [Executable solver and full correctness proof for subcubic multigraphs without half-edges](papers/jms-run.md)
- [Half-edges and greedy extension one object at a time](papers/jms-half.md)
- [Corollary 3.1, whole-graph scan counts and a polynomial bound](papers/jms-time.md)
- [Arbitrary colors with decidable equality and linear preprocessing of long lists](papers/jms-codec.md)

</details>

<details>
<summary><strong>Different vertex and edge list sizes · Deletion and extension</strong></summary>

- [A vertex-deletion rule, color-preserving extensions and a criterion for subcubic remainders](papers/bkw-threshold-kernel.md)
- [The deletion algorithm, coloring the remainder and a sequential running-time bound](papers/bkw-threshold-kernel-run.md)
- [Degree reduction, equivalence for stable graphs and necessary conditions for counterexamples](papers/bkw-threshold-kernel-stable.md)
- [Extending over independent sets of low-degree vertices and excluding alternating configurations](papers/bkw-threshold-kernel-alt.md)
- [Allowing internal edges in the deleted set and a criterion on the subgraph induced by high-degree vertices](papers/bkw-threshold-kernel-general.md)
- [Extending edge precolorings, sparse support on high-degree vertices and a four-vertex bound](papers/bkw-threshold-kernel-vertex.md)
- [A five-vertex component bound on the high-degree support and a six-vertex obstruction for fixed edge colors](papers/bkw-threshold-kernel-ert.md)
- [Characterizing extension of fixed edge colors, the regular case and sharp edge lists for K₃,₃](papers/bkw-threshold-kernel-fixed.md)
- [Residual lists at maximum-degree vertices, subcubic equivalence and a degree-four component criterion](papers/bkw-threshold-kernel-valent.md)
- [Degree lists in cyclic components outside the full-degree set and a local criterion in degree four](papers/bkw-threshold-kernel-slack.md)
- [Filling all degree deficits with two copies and reducing the subcubic case of Conjecture C to cubic graphs](papers/bkw-threshold-kernel-double.md)

</details>

<details>
<summary><strong>Subcubic bipartite multigraphs · Pairs of parallel edges</strong></summary>

- [Extending colorings over adjacent pairs of parallel edges](papers/bkw-threshold-kernel-chain.md)
- [The exact obstruction for a single pair and restrictions on neighboring degrees](papers/bkw-threshold-kernel-corner.md)
- [Simultaneous extension over two pairs sharing an outside neighbor](papers/bkw-threshold-kernel-fork.md)
- [Counting vertices, a sparsity bound and the case of at most ten edges](papers/bkw-threshold-kernel-pack.md)
- [Separated pairs covering every degree-three vertex and exclusion of equality](papers/bkw-threshold-kernel-tight.md)
- [Extending by side at degree-three vertices outside the pairs and the case of at most eleven edges](papers/bkw-threshold-kernel-rest.md)
- [Preserving colors on eight-vertex cubic graphs with one pair and the bound of nine vertices or thirteen edges](papers/bkw-threshold-kernel-cube.md)
- [Reserving colors at a designated pair of parallel edges, the fourteen-edge bound and reduction to ten vertices](papers/bkw-threshold-kernel-hold.md)
- [Two local list-coloring lemmas for ten vertices with one pair of parallel edges](papers/bkw-threshold-kernel-theta.md)
- [Cubic graphs on ten vertices with parallel pairs and the mixed list bounds through eleven vertices](papers/bkw-threshold-kernel-ten.md)
- [The 2-core of the degree-three vertices, density of residual counterexamples and the fifteen-edge bound](papers/bkw-threshold-kernel-fifteen.md)

</details>

<details>
<summary><strong>Bipartite graphs with a small side · Rows, columns and Hall's condition</strong></summary>

Write one side as rows and the other as columns. In the four-row multigraph results a column $y$ is called hard when $d(y)+|N(y)|\ge\Delta+2$. Degree counts parallel edges, while the neighborhood counts distinct vertices.

- [Simple graphs of arbitrary order with a side of size four, list deficits and sufficient conditions on degree and order](papers/bkw-four-width.md)
- [Multigraphs with at most three vertices on one side, three saturated columns and prescribed edge colors](papers/bkw-three-bank.md)
- [Precoloring matchings in four-row multigraphs and a reduction to Hall deficiency](papers/bkw-four-bank.md)
- [Three hard columns, transversals, common colors and residual lists](papers/bkw-four-disjoint.md)
- [Three hard columns and at most two saturated rows](papers/bkw-four-two.md)
- [Constraints on unsaturated rows and columns](papers/bkw-four-mixed.md)
- [Total coloring with three hard columns and an unsaturated row](papers/bkw-three-full.md)
- [Extending over a group of easy columns at once](papers/bkw-detach.md)
- [Bounds on the number and degrees of nonempty easy columns](papers/bkw-sparse-tail.md)
- [Every row must meet at least two hard columns](papers/bkw-hard-contact.md)
- [A common neighboring row for three hard columns and at least nine adjacencies](papers/bkw-contact-star.md)
- [Three common neighboring rows and at least eleven adjacencies](papers/bkw-triple-contact.md)
- [Reducing the three hard columns to twelve adjacencies](papers/bkw-full-contact.md)

</details>

---

[Back to the first proof](#a-first-proof) · [Browse the catalog](papers/CATALOG.md) · [Inspect the verification data](reports/verification.json)
