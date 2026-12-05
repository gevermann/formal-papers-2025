# Stochastic Languages at Sub-stochastic Cost (`arXiv:2510.19276`)

Lean 4 (`v4.36.0`) formalization of *Stochastic Languages at Sub-stochastic Cost* by Smayan Agarwal and Aalok Thakkar (`arXiv:2510.19276`, 2025). Every theorem, counterexample, and sharp repair is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms.

Where the source paper's literal statements require sharpened hypotheses or boundary conditions (specifically the literal biconditional in `thm:local-substochastic`, the empty-word Dirac language $\delta_\varepsilon$ in `lemma: automata-to-SRE` and `thm:kleene-characterisation`, the irreducibility step in the proof of `thm:affine-decidable`, the diagonal-similarity exponent in `thm:diag-similarity`, and the discrete-time simulation in `thm:poly-cra-undecidability`), we formalize both compiling counterexamples under standard Lean axioms and sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Stochastic Languages at Sub-stochastic Cost*
- **Author(s)**: Smayan Agarwal, Aalok Thakkar
- **Copyright**: Copyright © 2025 Smayan Agarwal, Aalok Thakkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19276 (`arXiv:2510.19276`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than re-defining shared carriers:

- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Automata.Weighted.Series`, `Cslib.Automata.Weighted.Series.mul`, and `Cslib.Automata.Weighted.Rep` (via `CslibFrontier.Computability.Automata.Weighted.Rep`) for quantitative languages (`QuantLang`), Cauchy product (`cauchyProd`), and weighted finite automata (`WFA`).
  - `Cslib.PostCorrespondence` and `CslibFrontier.Computability.PostCorrespondence.Undecidable` for the Post Correspondence Problem reduction in `thm:cra-undecidability`.
  - `CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal` for the universal Turing machine simulation in `Undecidability.lean`.
- **`TauCeti`**:
  - `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Positive,Nonnegative,Irreducible}` for nonnegative and irreducible Perron–Frobenius spectral theory.
  - `TauCeti.Computability.Primrec.{Bitwise,List}` for primitive-recursive encoding lemmas.
- **`Mathlib`**:
  - `Mathlib.Computability.{Partrec,PartrecCode,RE,Halting,Reduce}`, `Mathlib.Analysis.Normed.Algebra.Spectrum`, `Mathlib.LinearAlgebra.Matrix.{NonsingularInverse,Irreducible.Defs}`, `Mathlib.Topology.Algebra.InfiniteSum.*`, and `Mathlib.NumberTheory.ZetaValues` (`hasSum_zeta_two`).

## Module Structure

All declarations live inside `namespace Papers.arxiv_2510_19276` and are exported via `Papers/arxiv_2510_19276.lean`:

- `Papers/arxiv_2510_19276/Defs.lean`: Quantitative languages, mass, stochastic languages, Dirac distributions, normalization, convex combination, Cauchy product, discounted Kleene star, WFAs, CRAs, SREs, and Section 3 closure properties and examples.
- `Papers/arxiv_2510_19276/Spectral.lean`: Nonnegative matrix spectral radius (`matrixSpectralRadius`), Perron–Frobenius spectral bounds, M-matrix characterization `(1 - A)⁻¹ ≥ 0`, and entrywise Neumann series convergence.
- `Papers/arxiv_2510_19276/Undecidability.lean`: Section 4.1 undecidability of convergence and stochasticity for affine-equality CRAs via PCP (`cra_convergence_undecidable`, `cra_stochasticity_undecidable`), squared-distance halting reduction (`summable_sq_dist_iff_eventually_eq`), computable-real polynomial series undecidability (`polySeries_undecidable_computableReal`), and 4-dimensional rational piecewise-affine TM0 simulation (`piecewiseAffineSeries_undecidable_rat`).
- `Papers/arxiv_2510_19276/LinearCRA.lean`: Section 4.2 affine-to-linear CRA equivalence, linear CRA-to-WFA equivalence, WFA trimming (`WFA.trim`), spectral convergence characterization for trimmed WFAs (`WFA.summable_iff_spectralRadius_lt_one_of_isTrim`), counterexample to trimmed irreducibility (`exists_trim_not_irreducible`), and the Section 4.2 running example (`runningExampleWFA`).
- `Papers/arxiv_2510_19276/DecidabilityEnc.lean`: `Primcodable` encodings of nonnegative rational fractions (`NNRatFrac`) and rational nonnegative affine CRAs (`RatNonnegAffineCRA`), list-based linearization and trimming, and primitive-recursive builders.
- `Papers/arxiv_2510_19276/Decidability.lean`: Certificate-search computability of total mass (`computeMass`, `computable_computeMass`) and decidability of finite mass and stochasticity for rational nonnegative affine CRAs (`nonnegAffineCRA_finiteMass_computable`, `nonnegAffineCRA_stochastic_computable`).
- `Papers/arxiv_2510_19276/SubStochastic.lean`: Section 5.1 Perron–Frobenius diagonal similarity (`perron_frobenius_diag_similarity`), general reducible diagonal similarity (`diag_similarity_of_spectralRadius_lt_one`), harmonic normalization (`WFA.exists_harmonicNorm`), counterexamples to literal `thm:local-substochastic`, and sharp characterizations.
- `Papers/arxiv_2510_19276/SREToAutomata.lean`: Section 5.2 inductive translation from SREs to normalized locally stochastic WFAs with spectral radius `< 1` (`sre_to_automaton`).
- `Papers/arxiv_2510_19276/SRE.lean`: Section 5.2 constructive state elimination (`automata_to_sre_of_nil_zero`), SRE closure (`SREClosure`), empty-word Dirac counterexamples (`not_exists_sre_dirac_nil`, `not_automata_to_sre_literal`, `not_kleene_characterisation_literal`), and sharp Kleene–Schützenberger characterizations (`kleene_characterisation_nil_zero`, `kleene_characterisation_with_dirac_nil`).
- `Papers/arxiv_2510_19276/Approximation.lean`: Section 6 universal `L¹` and `L∞` approximation by stochastic rational languages (`universal_l1_approx`) and SREs (`universal_l1_approx_sre`), plus non-degenerate joint-hypothesis witnesses.

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2510_19276.*`) | Status |
| :--- | :--- | :--- |
| Def. Mass (`main.tex:139-145`) | `QuantLang`, `massOn`, `totalMass`, `IsFiniteMass` | Faithful |
| Ex. `example-algebraic` (`main.tex:150-157`) | `exampleAlgebraicLang`, `example_algebraic_hasSum` | Faithful |
| Def. Stochastic Language (`main.tex:159-160`) | `IsStochastic`, `isStochastic_iff` | Faithful |
| Ex. `ex:dirac` (`main.tex:162-172`) | `dirac`, `dirac_isStochastic` | Faithful |
| Ex. Normalization (`main.tex:174-177`) | `normalize`, `normalize_isStochastic`, `example_algebraic_normalized_isStochastic` | Faithful |
| Def. `def:operators` (`main.tex:179-196`) | `convexComb`, `cauchyProd`, `nonemptyPow`, `discountedStar`, `convexComb_isStochastic`, `cauchyProd_isStochastic`, `discountedStar_isStochastic` | Faithful |
| Def. WFA (`main.tex:206-221`) | `WFA`, `WFA.IsNonneg`, `IsRationalNonneg`, `IsStochasticRational` | Faithful |
| Def. CRA (`main.tex:229-246`) | `CRA`, `CRA.runFrom`, `CRA.run`, `CRA.semantics`, `CRA.IsAffine`, `CRA.IsLinear`, `CRA.IsNonnegAffine`, `CRA.IsNonnegLinear` | Faithful |
| Sec. 3.3 Matrix Properties (`main.tex:272-290`) | `IsRowSubStochastic`, `IsStrictlyRowSubStochastic`, `matrixSpectralRadius`, `matrixSpectralRadius_lt_one_iff_inv_nonneg`, `hasSum_pow_apply_of_matrixSpectralRadius_lt_one` | Faithful |
| Prob. `prob:stochasticity` (`main.tex:305-317`) | `cra_convergence_undecidable`, `cra_stochasticity_undecidable`, `nonnegAffineCRA_finiteMass_computable`, `nonnegAffineCRA_stochastic_computable` | Solved by Sec. 4.1–4.2 |
| Thm. `thm:cra-undecidability` (`main.tex:327-330`) | `AffineEqCRA`, `pcpToAffineEqCRA`, `isFiniteMass_pcpToAffineEqCRA_iff`, `isStochastic_pcpToAffineEqCRA_iff`, `cra_convergence_undecidable`, `cra_stochasticity_undecidable` | Faithful |
| Thm. `thm:poly-cra-undecidability` (`main.tex:387-395`) | `summable_sq_dist_iff_eventually_eq`, `polySeries_undecidable_computableReal`, `piecewiseAffineSeries_undecidable_rat` | See Note 1 |
| Lem. `lemma:problem:linear` (`main.tex:431-434`) | `exists_linearCRA_of_affineCRA`, `exists_nonnegLinearCRA_of_nonnegAffineCRA`, `affineCRA_class_eq_linearCRA_class`, `nonnegAffineCRA_class_eq_nonnegLinearCRA_class` | Faithful |
| Thm. `thm:linear-wa-equivalence` (`main.tex:455-459`) | `exists_wfa_of_linearCRA`, `exists_linearCRA_of_wfa`, `linearCRA_class_eq_wfa_class`, `nonnegLinearCRA_class_eq_nonnegWFA_class` | Faithful |
| Thm. `thm:affine-decidable` (`main.tex:464-467`) | `WFA.trim`, `WFA.summable_iff_spectralRadius_lt_one_of_isTrim`, `computeMass`, `computable_computeMass`, `computeMass_sound_some`, `computeMass_sound_none`, `nonnegAffineCRA_finiteMass_computable`, `nonnegAffineCRA_stochastic_computable` | Faithful (proof repaired; Note 2) |
| Ex. Running WFA (`main.tex:503-516`) | `runningExampleWFA`, `runningExampleWFA_totalMatrix`, `runningExampleWFA_rowSums`, `runningExampleWFA_spectralRadius`, `runningExampleWFA_isStochastic` | Faithful (figure note; Note 3) |
| Prop. `thm:diag-similarity` (`main.tex:553-559`) | `perron_frobenius_diag_similarity`, `diag_similarity_of_spectralRadius_lt_one`, `WFA.diagSim`, `WFA.exists_harmonicNorm` | Faithful & generalized (Note 4) |
| Thm. `thm:local-substochastic` (`main.tex:612-617`) | Counterexamples `exists_locallySubStochastic_not_stochastic_zero`, `exists_locallySubStochastic_not_finiteMass`, `not_iff_locallySubStochastic_literal`; sharp repairs `isStochasticRational_iff_exists_strictlyLocallySubStochastic_of_isStochastic`, `isStochasticRational_iff_exists_normalizedLocallyStochastic`, `isStochasticRational_iff_exists_trim_normalizedLocallyStochastic` | Repaired (Note 5) |
| Def. `def:sre` (`main.tex:636-646`) | `SRE`, `SRE.semantics`, `SRE.semantics_nil`, `SRE.semantics_isStochastic` | Faithful |
| Lem. `lemma: SRE-to-automata` (`main.tex:690-694`) | `convexWFA`, `convexWFA_spec`, `sre_to_automaton` | Faithful |
| Lem. `lemma: automata-to-SRE` (`main.tex:662-666`) | Counterexample `not_automata_to_sre_literal`; sharp repair `automata_to_sre_of_nil_zero` | Repaired (Note 6) |
| Thm. `thm:kleene-characterisation` (`main.tex:653-658`) | `SREClosure`, `mem_sreClosure_iff_exists_sre`, counterexamples `not_exists_sre_dirac_nil`, `not_kleene_characterisation_literal`; sharp repairs `kleene_characterisation_nil_zero`, `kleene_characterisation_with_dirac_nil` | Repaired (Note 6) |
| Thm. `thm:universal-sup-approx` (`main.tex:752-756`) | `l1Dist`, `linftyDist`, `isRationalNonneg_of_finite_support`, `universal_l1_approx`, `universal_l1_approx_sre` | Faithful |
| Open Probs. `prob:min-k`, `prob:identity` (`main.tex:780-847`) | Open research problem statements in Section 6 (no theorem claimed) | N/A |

## Formalization Notes

All line numbers below refer to `main.tex` (`arXiv:2510.19276`).

1. **Discrete-time polynomial simulation in `thm:poly-cra-undecidability` (`main.tex:387-412`)**:
   The proof sketch cites Bournez et al. (2007) and Hainry (2006) for a discrete-time polynomial map $p : \mathbb{R}^d \to \mathbb{R}^d$ simulating arbitrary Turing machines from rational initial points $x_0 \in \mathbb{Q}^d$ with a uniform separation $\|x_n - q\| \ge 1$ on non-halting runs. In the cited literature, polynomial universality is established for continuous-time polynomial ODEs (GPAC), while discrete-time Turing machine simulation on $\mathbb{Q}^d$ uses piecewise-affine or real-analytic maps (a global real polynomial map $p$ cannot directly branch on tape symbols at arbitrary precision without additional non-polynomial structure or computable real initial data). We formalize the three core verified components unconditionally:
   - `Papers.arxiv_2510_19276.summable_sq_dist_iff_eventually_eq`: the exact squared-distance convergence equivalence $\sum_n \|p^{(n)}(x_0) - q\|^2 < \infty \iff \exists N, \forall n \ge N, p^{(n)}(x_0) = q$ under the separation hypothesis.
   - `Papers.arxiv_2510_19276.polySeries_undecidable_computableReal`: undecidability of convergence of $\sum_{n=0}^{\infty} g(p^{(n)}(x_0))$ for the explicit polynomial pair $p(x) = x^2$, $g(x) = x^2$ on Cauchy-encoded computable real initial values $x_0 \in \mathbb{R}$ (`IsCauchyCode`).
   - `Papers.arxiv_2510_19276.piecewiseAffineSeries_undecidable_rat`: undecidability of convergence of $\sum_{n=0}^{\infty} \|p^{(n)}(x_0) - q\|^2$ on rational initial vectors $x_0 \in \mathbb{Q}^4$ (`RatVec4`) via an explicit 4-dimensional piecewise-affine map (`tm0PiecewiseAffine`) simulating the universal Turing machine `Turing.TM0.Universal.M₀'`.

2. **Trimmed WFAs need not be irreducible (`thm:affine-decidable`, `main.tex:474`)**:
   The proof of `thm:affine-decidable` states that trimming a nonnegative WFA to reachable and co-reachable states makes it strongly connected and hence makes $M = \sum_{\sigma} M_\sigma$ irreducible. A trimmed acyclic WFA provides a counterexample: `Papers.arxiv_2510_19276.exists_trim_not_irreducible` constructs a 2-state nonnegative trimmed WFA (`acyclicTrimWFA`) whose total matrix $M$ is reducible. The theorem itself (`thm:affine-decidable`) remains completely true without irreducibility: we prove `WFA.summable_iff_spectralRadius_lt_one_of_isTrim` for arbitrary (possibly reducible) trimmed nonnegative WFAs via M-matrix theory (`matrixSpectralRadius_lt_one_iff_inv_nonneg`) and establish full computability via rational certificate search (`computable_computeMass`, `nonnegAffineCRA_finiteMass_computable`, `nonnegAffineCRA_stochastic_computable`).

3. **Running-example TikZ figures vs. printed matrix (`main.tex:251-271, 488-516, 596-606`)**:
   The combined transition matrix $M = M_a + M_b + M_c$ printed in the Example at `main.tex:506-511` has exact row sums $(7/6, 1, 7/12)$, spectral radius $\rho(M) = 3/4$, and total mass $1$; all of these are verified in `runningExampleWFA_totalMatrix`, `runningExampleWFA_rowSums`, `runningExampleWFA_spectralRadius`, and `runningExampleWFA_isStochastic`. In the accompanying TikZ diagrams, the edge $q_2 \to q_1$ in Figures `fig:running-example-wa` and `fig:running-example-wa2` is labeled $1a$ rather than $\frac{3}{4}a$ (corresponding to entry $M_{2,1} = \frac{3}{4}$), and the accepting output in `fig:running-example` is labeled $X$ rather than $\frac{1}{3}X$ (matching final weight $\frac{1}{3}$ in `fig:running-example-wa`).

4. **Diagonal similarity scaling direction in `thm:diag-similarity` (`main.tex:564-568`)**:
   For an irreducible nonnegative matrix $A$ with positive right Perron–Frobenius eigenvector $Av = \rho(A) v$, the proof sketch sets $D = \mathrm{diag}(v_1, \dots, v_n)$ and $B = D A D^{-1}$, which gives $(B)_{ij} = (v_i / v_j) A_{ij}$ rather than $(v_j / v_i) A_{ij}$. Using $D = \mathrm{diag}(v_1^{-1}, \dots, v_n^{-1})$ yields $(D A D^{-1})_{ij} = v_i^{-1} A_{ij} v_j$, so every row sum is exactly $(Av)_i / v_i = \rho(A) < 1$. We prove `perron_frobenius_diag_similarity` with $d_i = v_i^{-1}$ and additionally generalize it to arbitrary (possibly reducible) nonnegative matrices with $\rho(A) < 1$ in `diag_similarity_of_spectralRadius_lt_one` (via $v = (I - A)^{-1} \mathbf{1}$).

5. **Literal biconditional in `thm:local-substochastic` (`main.tex:612-617`)**:
   Under the paper's definition of *locally sub-stochastic* WFA (`W.IsLocallySubStochastic`: nonnegative weights and every row sum of $M = \sum_\sigma M_\sigma$ at most $1$), the converse direction of `thm:local-substochastic` does not hold as literally stated because row sub-stochasticity constrains neither the total mass nor convergence when a row sum equals $1$:
   - `Papers.arxiv_2510_19276.exists_locallySubStochastic_not_stochastic_zero`: the zero 1-state WFA (`zeroSubStochasticWFA`) is strictly locally sub-stochastic yet defines the zero language (total mass $0 \neq 1$, not stochastic).
   - `Papers.arxiv_2510_19276.exists_locallySubStochastic_not_finiteMass`: the 1-state self-loop WFA with weight $1$ (`unitLoopSubStochasticWFA`) is locally sub-stochastic yet assigns weight $1$ to every word (infinite total mass).
   - `Papers.arxiv_2510_19276.not_iff_locallySubStochastic_literal`: refutes the literal biconditional over `Unit`.
   We prove three sharp characterizations:
   - `isStochasticRational_iff_exists_strictlyLocallySubStochastic_of_isStochastic`: assuming $f$ is stochastic, $f \in \mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$ iff $f$ is realized by a strictly locally sub-stochastic WFA.
   - `isStochasticRational_iff_exists_normalizedLocallyStochastic`: unconditionally, $f \in \mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$ iff $f$ is realized by a normalized locally stochastic WFA (`W.IsNormalizedLocallyStochastic`: $\sum_q \lambda_q = 1$ and $\sum_{\sigma,q'} M_\sigma(q,q') + \mu_q = 1$ for all $q$) with $\rho(M) < 1$.
   - `isStochasticRational_iff_exists_trim_normalizedLocallyStochastic`: unconditionally, $f \in \mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$ iff $f$ is realized by a trim normalized locally stochastic WFA.

6. **Empty-word Dirac mass $\delta_\varepsilon$ in `lemma: automata-to-SRE` and `thm:kleene-characterisation` (`main.tex:653-686`)**:
   By the SRE grammar (`def:sre`, `main.tex:636-646`) and Definition `def:operators` (`main.tex:193-198`), atomic expressions $\delta_\sigma$ ($\sigma \in \Sigma$) assign weight $0$ to the empty word $\varepsilon$, and convex combination, Cauchy product, and discounted Kleene star all preserve $f(\varepsilon) = 0$ (`SRE.semantics_nil`). However, the empty-word Dirac distribution $\delta_\varepsilon$ is realized by a 1-state normalized locally stochastic, strictly locally sub-stochastic WFA with $\rho(M) = 0$ (`diracNilWFA`, `diracNilWFA_spec`), so $\delta_\varepsilon \in \mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$. Accordingly:
   - `Papers.arxiv_2510_19276.not_exists_sre_dirac_nil`, `not_automata_to_sre_literal`, and `not_kleene_characterisation_literal` refute the literal statements for $\delta_\varepsilon$.
   - `Papers.arxiv_2510_19276.automata_to_sre_of_nil_zero` and `kleene_characterisation_nil_zero` prove the exact Kleene–Schützenberger equivalence on $\varepsilon$-free stochastic rational languages: `SREClosure α f ↔ IsStochasticRational f ∧ f [] = 0`.
   - `Papers.arxiv_2510_19276.kleene_characterisation_with_dirac_nil` proves the complete characterization of all of $\mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$ by adjoining $\delta_\varepsilon$: $f \in \mathcal{S}_{\mathbb{R}_{\ge 0}}^{\mathrm{rat}}(\Sigma^*)$ iff $f = \delta_\varepsilon$, $f = \llbracket r \rrbracket$ for an SRE $r$, or $f = p\,\delta_\varepsilon + (1-p)\,\llbracket r \rrbracket$ for $p \in (0,1)$ and an SRE $r$.
   - Likewise, in Section 6, `universal_l1_approx` holds for all $f \in \mathcal{S}(\Sigma^*)$ (via finite-support rational languages), while `universal_l1_approx_sre` holds for all $\varepsilon$-free stochastic languages ($f(\varepsilon) = 0$).

## Verification

Verified inside the repository worktree using:

- `lake build`
- `lake exe module-system Papers.arxiv_2510_19276`
- `lake exe axioms --module Papers.arxiv_2510_19276`
- `lake exe runLinter --no-build`
