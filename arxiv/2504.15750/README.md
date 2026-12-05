# Unique Bernoulli Gibbs States and $g$-Measures (`arXiv:2504.15750v1`)

Lean 4 formalization of Paul Hulse, *Unique Bernoulli Gibbs states and $g$-measures* (`arXiv:2504.15750v1`, DOI `10.1017/etds.2026.10330`, *Ergodic Theory and Dynamical Systems*).

## Source & Attribution

- **Title**: *Unique Bernoulli Gibbs states and g -measures*
- **Author(s)**: Paul Hulse
- **Copyright**: Copyright © 2026 Paul Hulse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15750 (`arXiv:2504.15750v1`); DOI: https://doi.org/10.1017/etds.2026.10330; Ergodic Theory and Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `ProbabilityTheory.HulseGChainBernoulliHypothesis` (`PaperLib.Dynamics.Ergodic.GMeasure`) — P. Hulse, *Some comments on 'Unique Bernoulli $g$-measures'*, `arXiv:1912.03244`. Used by: `Papers.arxiv_2504_15750.thm_c`, `Papers.arxiv_2504_15750.thm_bern1`, `Papers.arxiv_2504_15750.thm_bern`, `Papers.arxiv_2504_15750.thm_bern_beta_cor`, `Papers.arxiv_2504_15750.thm_bern2_general_twoSided`, `Papers.arxiv_2504_15750.thm_bern2_repaired`, `Papers.arxiv_2504_15750.thm_bern2_of_reflection`, `Papers.arxiv_2504_15750.thm_bern2_of_pair`, `Papers.arxiv_2504_15750.thm_bern2_of_ruelle`, `Papers.arxiv_2504_15750.ising_unique_bernoulli_of_gt_two`, `Papers.arxiv_2504_15750.ising_unique_bernoulli_at_two`.
  - `ProbabilityTheory.BergerConacheJohanssonObergHypothesis` (`PaperLib.Dynamics.Ergodic.GMeasure`) — N. Berger, D. Conache, A. Johansson, and A. Öberg, *Doeblin measures: uniqueness and mixing properties*, `arXiv:2303.13891v2`. Used by: `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_potential`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_potential_of_reflection`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_potential_of_pair`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_half_over_n`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_half_over_n_of_reflection`, `Papers.arxiv_2504_15750.thm_unique_invariant_gibbs_half_over_n_of_pair`.

## Scope

All declarations compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms; the two unrefereed `arXiv`-only preprint criteria listed under `## Conditional Hypotheses` are passed explicitly as conditional `Prop` hypotheses (`ProbabilityTheory.HulseGChainBernoulliHypothesis` and `ProbabilityTheory.BergerConacheJohanssonObergHypothesis`).

All other results—including DLR kernel compatibility, Dobrushin's singleton characterization, weak-$*$ compactness existence and uniqueness criteria, Berbee-style ratio bounds, Proposition 4.1, Theorem 4.2, Lemma 4.3 (proved directly via an elementary Abelian Gamma-integral lower bound without invoking a Tauberian theorem), Keane's $g$-measure existence theorem, finite-horizon Bayes conditioning for $g$-chains, and the 1D power-law Ising model comparisons—are proved unconditionally under standard Lean axioms. Historical survey results cited only for background context in Section 1 and remarks (Dobrushin, Ruelle, Gallavotti, Ledrappier, Coelho–Quas, Berbee, Rogers–Thompson, Fröhlich–Spencer, Aizenman–Chayes–Chayes–Newman, and attractive specifications) are outside the paper's proved claims.

Several statement discrepancies identified in the source text are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2504_15750.lean`: top-level import hub exporting all modules below.
- `Papers/arxiv_2504_15750/Specification.lean`: cylinder sets, finite outside sums, ratio variations, DLR specifications, finite-volume Markov kernels, Gibbs states, Dobrushin's singleton characterization, and the line 438 cylinder-indexing counterexample.
- `Papers/arxiv_2504_15750/InteractionPotential.lean`: interaction potentials, uniform norms, variations, finite-volume Hamiltonians, potential-induced specifications, and specification sequences.
- `Papers/arxiv_2504_15750/SpecificationExistence.lean`: weak-$*$ closedness, existence, and uniqueness characterizations for Gibbs and shift-invariant Gibbs states, exhausting consistent extensions, ratio product formula, single-site determination, and cocycle/positivity counterexamples and repairs.
- `Papers/arxiv_2504_15750/SpecificationSeq.lean`: specification sequence constructions from specifications and potentials, shift-invariant ratio inequalities, converse reconstruction, and asymmetric 3-body counterexamples.
- `Papers/arxiv_2504_15750/RatioBound.lean`: transfer operators $L_{m,n}$, ratio functions $\rho_{m,k}^{(n)}$ and $\rho_k^{(n)}$, Lemmas 3.2 and 3.3, repaired Proposition 3.1, and counterexample to line 893 and the literal global-infimum Proposition 3.1.
- `Papers/arxiv_2504_15750/GChainEquivalence.lean`: Proposition 4.1 equating Gibbs states with $g_{\mathcal{V}}$-chains, Keane's existence corollary, and Theorem 4.4 with lacunary base-invariance.
- `Papers/arxiv_2504_15750/GMeasures.lean`: Theorem 4.2 (uniform convergence and variation bound for $g_{\mathcal{V}}$) and Lemma 4.3 via an elementary Abelian Gamma-integral bound.
- `Papers/arxiv_2504_15750/MainResults.lean`: Theorems 5.1, 1.1, and 1.2 (repaired two-sided and exact one-sided reflection/pair specializations), Ruelle comparison with factor-of-2 counterexample, and Theorem 6.1 (Section 6 uniqueness results without Bernoullicity, `thm_unique_invariant_gibbs`).
- `Papers/arxiv_2504_15750/IsingModel.lean`: 1D power-law Ising pair potential, symmetric expanding volumes, exact ratio formulas, and divergence/convergence comparisons at $\alpha > 2$ and $\alpha = 2$.
- `Papers/arxiv_2504_15750/IsingComparison.lean`: applications of the main theorems to the 1D power-law Ising model and a joint intended-domain non-vacuity witness at $\alpha = 2$, $\beta = 1/4$.

Reusable $g$-function, $g$-chain, and $g$-measure foundations were placed in `PaperLib.Dynamics.Ergodic.GMeasure` and `PaperLib.Dynamics.Ergodic.GMeasureExistence`.

## Formalization Notes

This file records compiled statement discrepancies encountered in Paul Hulse, *Unique Bernoulli Gibbs states and $g$-measures* (`arXiv:2504.15750v1`, `main.tex`), together with compiling counterexamples on genuine sequence-space carriers and the corresponding repaired statements formalized in Lean 4.

### 1. Cylinder Indexing in $\pi_\Lambda^{\mathcal{V}}(f \mid x)$ (Section 2, line 438)

- **Compiled statement**: Line 438 defines $\pi_\Lambda^{\mathcal{V}}(f \mid x) = \sum_{y \in [x]_\Lambda} \phi_\Lambda(y) f(y)$ (summing over $y \in [x]_\Lambda$ rather than $y \in [x]_{\Lambda^c}$; compare Eq. (1.1) on line 113).
- **Counterexample**: In `Papers.arxiv_2504_15750.line438_cyl_not_summable` (`Specification.lean`), for the uniform Bernoulli specification `uniformSpec Bool` on $\mathrm{Bool}^{\mathbb{Z}}$ and $\Lambda = \{0\}$, the cylinder $[x]_{\{0\}}$ is infinite and $\sum_{y \in [x]_{\{0\}}} \phi_{\{0\}}(y)$ diverges, whereas summing over $y \in [x]_{\{0\}^c}$ equals $1$.
- **Repair**: Formalized with the intended boundary-conditioned sum `sumOutside Λ x` over $y \in [x]_{\Lambda^c}$ in `Specification.piEval`.

### 2. Uniqueness of Exhausting Extensions without Marginal Positivity (Section 2, lines 477–487)

- **Compiled statement**: Lines 477–487 state that for a general (not necessarily positive) specification, Eq. (1.2) determines $\phi_K$ for all $K \subseteq \Lambda$ from $\phi_\Lambda$, so an exhausting consistent sequence $\{\Lambda_n, \phi_{\Lambda_n}\}$ uniquely determines a specification.
- **Counterexample**: When $\sum_{y \in [x]_{K^c}} \phi_\Lambda(y) = 0$ at some $x$, Eq. (1.2) reduces to $0 = \phi_K(x) \cdot 0$ and leaves $\phi_K(x)$ undetermined. In `Papers.arxiv_2504_15750.line477_nonpositive_exhausting_not_unique` (`SpecificationExistence.lean`), two distinct continuous specifications on $\mathrm{Bool}^{\mathbb{Z}}$ agree identically on the exhausting sequence $\Lambda_n = [-n-1, n+1]$ while differing on $\{0\}$.
- **Repair**: Formalized in `Specification.exists_unique_of_exhausting` under the sharp marginal-positivity hypothesis $\sum_{y \in [x]_{K^c}} \psi_n(y) > 0$ for all nonempty $K \subseteq \Lambda_n$ (which holds automatically for positive specifications, `Specification.exists_unique_of_exhausting_of_pos`).

### 3. Single-Site Reconstruction without Cocycle Compatibility (Section 2, lines 538–563)

- **Compiled statement**: Lines 555–563 assert that every family of positive bounded normalized single-site functions $\{\phi_{\{n\}}\}_{n \in \mathbb{Z}}$ (and in particular every positive $f \in B(X)$ via normalization) determines a unique positive specification.
- **Counterexample**: Without two-site cocycle compatibility, the product formula Eq. (2.2) depends on the enumeration order of $\Lambda$ and fails to yield consistent multi-site weights. In `Papers.arxiv_2504_15750.line555_singleSite_not_specification` (`SpecificationExistence.lean`), the positive continuous shift-invariant normalized single-site kernel $\phi_{\{0\}}(x) = 3/4$ if $x_0 = x_1$ else $1/4$ on $\mathrm{Bool}^{\mathbb{Z}}$ admits no extending specification.
- **Repair**: Formalized in `Specification.exists_unique_of_singleSite_cocycle` under the necessary and sufficient two-site cocycle compatibility condition.

### 4. Equality vs. Inequality in Eq. (2.6) (Section 2, line 600)

- **Compiled statement**: Line 600 states $r_{[-n, i+j]}(f_j) = r_{[-n-j, i]}(f_0) \le r_{[-n, i]}(f)$ for the specification sequence constructed from Eq. (2.4) with $x^* \equiv s$.
- **Counterexample**: Because $f_j(x)$ pins coordinates in $[0, j-1]$ to $s$, shifting by $j$ restricts the configurations entering $r_{[-n, i+j]}(f_j)$ to those equal to $s$ on $[-j, -1]$, which can strictly reduce the supremum ratio. In `Papers.arxiv_2504_15750.line600_fplusvar_strict_lt` (`SpecificationSeq.lean`), an explicit shift-invariant 3-body potential on $\mathrm{Bool}^{\mathbb{Z}}$ satisfies $r_{[0, 1]}(f_1) \le e < e^3 \le r_{[-1, 0]}(f_0)$.
- **Repair**: The sharp inequality $r_{[-n, i+j]}(f_j) \le r_{[-n-j, i]}(f_0) \le r_{[-n, i]}(f)$ is proved in `SpecSeq.ofShiftSpec_ratioSup_Icc_le` and `SpecSeq.ofShiftSpec_ratioSup_Icc_le_base`, which suffices for all downstream applications.

### 5. One-Sided Tail Bound Eq. (2.8) for Asymmetric Multi-Body Potentials (Section 2, lines 627–630; Section 5, lines 1240–1264)

- **Compiled statement**: Eq. (2.8) bounds both $\log r_{(-\infty, i+n]}(f_i)$ and $\log r_{[-n, \infty)}(f_i)$ by the one-sided right tail variation $\sum_{0 \in \Lambda,\, \Lambda \cap [n+1, \infty) \neq \emptyset} \mathrm{var}(\Phi_\Lambda)$, and Section 5 (lines 1240–1264) invokes Eq. (2.8) to deduce Theorem 1.2 from the one-sided condition Eq. (1.8).
- **Counterexample**: For shift-invariant potentials lacking reflection symmetry and having interactions of size $\ge 3$, the left tail variation $\sum_{0 \in \Lambda,\, \Lambda \cap (-\infty, -n-1] \neq \emptyset} \mathrm{var}(\Phi_\Lambda)$ can exceed the right tail variation. In `Papers.arxiv_2504_15750.line627_ipr_counterexample` (`SpecificationSeq.lean`), a shift-invariant finite-range 3-body potential on $\mathrm{Bool}^{\mathbb{Z}}$ supported on translates of $\{0, 2, 3\}$ satisfies $\log r_{[-1, \infty)}(f_0) = 2 > 1 = \sum_{0 \in \Lambda,\, \Lambda \cap [2, \infty) \neq \emptyset} \mathrm{var}(\Phi_\Lambda)$.
- **Repair**: Formalized unconditionally with the left tail variation controlling $\log r_{[-n, \infty)}(f_i)$ (`SpecSeq.ofPotential_log_ratioSup_Ici_le`) and the two-sided tail hypothesis in `thm_bern2_repaired` and `thm_unique_invariant_gibbs_potential`, together with the exact unmodified one-sided statements for reflection-invariant potentials (`thm_bern2_of_reflection`, `thm_unique_invariant_gibbs_potential_of_reflection`) and shift-invariant pair potentials (`thm_bern2_of_pair`, `thm_unique_invariant_gibbs_potential_of_pair`). Note that this discrepancy concerns the proof step Eq. (2.8); we do not claim that the conclusion of Theorem 1.2 itself fails for asymmetric potentials.

### 6. Global Infimum over $m \ge 0$ in Proposition 3.1 and Line 893 (Section 3, lines 646–673 and 893)

- **Compiled statement**: Lines 646–653 define $\rho_k^{(n)}(x, y)$ and $\rho_{-1}^{(n)}(x, y)$ by taking $\inf_{m \ge 0}$ before multiplying $\rho_k^{(n)}(x, y)\rho_k^{(n)}(y, x)$; line 893 asserts $\rho_{-1}^{(n)}(x, y)\rho_{-1}^{(n)}(y, x) = 1$, and Proposition 3.1 bounds $\liminf_{n \to \infty} \inf_{x_A = y_A} \rho_0^{(n)}(x, y)\rho_0^{(n)}(y, x)$ from below by $\lim_{n \to \infty} (S_n / (1 + S_n))^2$.
- **Counterexample**: Since $(\inf_m r_m)(\inf_m r_m^{-1}) = (\inf_m r_m)/(\sup_m r_m)$ can be strictly less than $1$, both line 893 and the literal global-infimum Proposition 3.1 fail for non-stationary specification sequences. In `Papers.arxiv_2504_15750.line893_and_prop_rb_counterexample` (`RatioBound.lean`), an explicit positive continuous $[0, n]$-specification sequence on $\mathrm{Bool}^{\mathbb{Z}}$ with $A = \emptyset$ has $v_k = 1/2$ (RHS limit $1/4$) while $\rho_{-1}^{(n)}(x, y)\rho_{-1}^{(n)}(y, x) \le 4^{-(n+1)} < 1$ and $\rho_0^{(n)}(x, y)\rho_0^{(n)}(y, x) \le 4^{-(n+1)} \to 0 < 1/4$.
- **Repair**: Defining site-indexed ratios $\rho_{m,k}^{(n)}(x, y)$ (`rhoAt`) restores $\rho_{m,-1}^{(n)}(x, y)\rho_{m,-1}^{(n)}(y, x) = 1$ for every $m \ge 0$ and yields the sharp repaired Proposition 3.1 (`prop_rb_repaired` and `prop_rb_repaired_zero`), with $\inf_{m \ge 0}$ taken outside the symmetric product $\rho_{m,0}^{(n)}(x, y)\rho_{m,0}^{(n)}(y, x)$. Lemma 3.2 (`lem_rb1`) and Lemma 3.3 (`lem_rb2`) hold as stated, and the repaired $m = 0$ bound proves Theorem 4.2 (`thm_g`) without change.

### 7. Missing Factor of $2$ in the Ruelle Comparison Inequality (Section 5, line 1270)

- **Compiled statement**: Line 1270 states $\sum_{n=0}^\infty \sum_{\Lambda \ni 0,\, \Lambda \cap [n+1, \infty) \neq \emptyset} \mathrm{var}(\Phi_\Lambda) \le \sum_{\Lambda \ni 0} \mathrm{diam}(\Lambda) \|\Phi_\Lambda\|$.
- **Counterexample**: Because $\mathrm{var}(\Phi_\Lambda) \le 2\|\Phi_\Lambda\|$, asymmetric multi-body potentials can exceed the right-hand side by up to a factor approaching $2$. In `Papers.arxiv_2504_15750.line1270_ruelle_bound_counterexample` (`MainResults.lean`), the shift-invariant finite-range 3-body potential on $\mathrm{Bool}^{\mathbb{Z}}$ supported on translates of $\{0, 1, 3\}$ with $\Phi_{\{0,1,3\}+k}(x) = \pm 1$ has left-hand side $10$ and right-hand side $9$.
- **Repair**: The sharp general inequality with factor $2$ (`tsum_rightTailVar_le_two_mul_ruelle`, `tsum_leftTailVar_le_two_mul_ruelle`) holds for all shift-invariant potentials, and the factor-$1$ inequality holds for reflection-invariant and pair potentials (`tsum_rightTailVar_le_ruelle_of_reflection`, `tsum_rightTailVar_le_ruelle_of_pair`). In all cases, Ruelle's condition Eq. (1.4) still implies uniqueness and Bernoullicity (`thm_bern2_of_ruelle`).

### Minor Typographical Notes (Formalized with Intended Meaning)

- Line 1193 (Eq. (4.5) in Theorem 4.4): writes $g_{\mathcal{V}}$ instead of $g$.
- Line 1322: writes "whereas for $\alpha > 2$, no conclusion can be drawn" where $1 < \alpha < 2$ is intended.
- Line 1365 (Eq. (6.3) in Theorem 6.1, Section 6): writes $r_{[-i, \infty)}(f_j)$ with unbound index $i$ instead of $r_{[-n, \infty)}(f_j)$.
