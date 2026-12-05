# Games in the matrix: Director's cut (`arXiv:2511.07456v1`)

Lean 4 formalization of Ilijas Farah, *"Games in the matrix: Director's cut"* (`arXiv:2511.07456v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled statements in `games-in-the-matrix.tex` (`arXiv:2511.07456v1`) and are paired with compiling counterexamples and amended statements in `Papers/arxiv_2511_07456/Errata.lean`.

### 1. Normalized Hilbert–Schmidt Norm of a Single-Entry Matrix (Section 2.1, line 315)

- **Source statement (`arXiv:2511.07456v1`, line 315)**: *"On the other hand, any $m \times m$ matrix $a$ that has $m$ in one entry and $0$ in all other entries satisfies $\|a\|_{\mathrm{HS}} = 1$ and $\|a\|_{\mathrm{OP}} = m$."*
- **Note**: Because $\|a\|_{\mathrm{HS}} = \sqrt{\frac{1}{m}\sum_{i,j=1}^m |a_{ij}|^2}$, placing $m$ in a single entry yields $\|a\|_{\mathrm{OP}} = m$ and $\|a\|_{\mathrm{HS}} = \sqrt{m^2 / m} = \sqrt{m} \ne 1$ for every $m \ge 2$.
- **Lean counterexample & repair (`Papers/arxiv_2511_07456/Errata.lean`)**: `Papers.arxiv_2511_07456.singleEntry_m_counterexample` and `singleEntry_two_counterexample` verify that placing $m$ in entry $(i_0, j_0)$ gives $\|a\|_{\mathrm{OP}} = m$ and $\|a\|_{\mathrm{HS}} = \sqrt{m} > 1$ for all $m \ge 2$, whereas placing $\sqrt{m}$ in entry $(i_0, j_0)$ satisfies $\|b\|_{\mathrm{HS}} = 1$ and $\|b\|_{\mathrm{OP}} = \sqrt{m}$.

### 2. Approximate Partial-Isometry Stability Threshold in Theorem 2.2 (Section 2.2, line 348)

- **Source statement (`arXiv:2511.07456v1`, line 348)**: In the proof of Theorem `\ref{T.evenodd}`, the text states: *"If some $b \in \mathbb{M}_m$ satisfies $\|b^* b - (b^* b)^2\|_{\mathrm{OP}} < 1/4$ and $\|b b^* + b^* b - 1_m\|_{\mathrm{OP}} < 1/4$, then some $v \in \mathbb{M}_m$ satisfies $v^* v = (v^* v)^2$, and $v^* v + v v^* = 1_m$."*
- **Note**: The constant $1/4$ is slightly larger than the sharp spectral threshold $\sqrt{5} - 2 \approx 0.236067977$. In odd dimension $m = 3$, the scalar matrix $b = \frac{7}{10} 1_3 \in \mathbb{M}_3(\mathbb{C})$ has $\|b\|_{\mathrm{OP}} = \frac{7}{10} \le 1$, $\|b^* b - (b^* b)^2\|_{\mathrm{OP}} = \frac{2499}{10000} < \frac{1}{4}$, and $\|b b^* + b^* b - 1_3\|_{\mathrm{OP}} = \frac{1}{50} < \frac{1}{4}$, yet no $v \in \mathbb{M}_3(\mathbb{C})$ satisfies $v^* v + v v^* = 1_3$ (as $\operatorname{tr}(v^* v + v v^*) = 2 \operatorname{tr}(v^* v) \in 2\mathbb{Z}$ while $\operatorname{tr}(1_3) = 3$).
- **Lean counterexample & repair (`Papers/arxiv_2511_07456/Errata.lean`)**: `Papers.arxiv_2511_07456.quarter_threshold_counterexample` verifies both `< 1/4` inequalities for $b = (7/10) \cdot 1_3$ in $\mathbb{M}_3(\mathbb{C})$ alongside the nonexistence of any $v \in \mathbb{M}_3(\mathbb{C})$ with $v^* v + v v^* = 1_3$. `quarter_threshold_repaired_fifth` (and `odd_dim_partialIsometry_obstruction` in `MatrixNorms.lean`) proves that replacing $1/4$ by $1/5$ (or any $\delta < \sqrt{5} - 2$) excludes all odd dimensions.

### 3. Ambient Algebra in the Definition of the Trace Ideal $c_{\mathcal{U}}(\mathbb{M})$ (Section 4.1, line 474)

- **Source statement (`arXiv:2511.07456v1`, line 474)**: Following the definition $\mathbb{M} = \{(a_m) : a_m \in \mathbb{M}_m \text{ and } \sup_m \|a_m\|_{\mathrm{OP}} < \infty\}$, the displayed equation defines
  $$c_{\mathcal{U}}(\mathbb{M}) = \Bigl\{(a_m) \in \prod_m \mathbb{M}_m : \lim_{m \to \mathcal{U}} \|a\|_{\mathrm{HS}} = 0\Bigr\}$$
  and states that $c_{\mathcal{U}}(\mathbb{M})$ is an ideal in $\mathbb{M}$.
- **Note**: Intersecting with the operator-norm-bounded sequence algebra $\mathbb{M}$ is required so that $c_{\mathcal{U}}(\mathbb{M}) \subseteq \mathbb{M}$. Over the unrestricted product $\prod_m \mathbb{M}_{m+1}(\mathbb{C})$, the sequence $a_m = (m+1)^{1/4} e_{0,0}$ satisfies $\|a_m\|_{\mathrm{HS}} = (m+1)^{-1/4} \to 0$ along every nonprincipal ultrafilter $\mathcal{U}$, whereas $\|a_m\|_{\mathrm{OP}} = (m+1)^{1/4} \to \infty$ (so $a \notin \mathbb{M}$) and $\|a_m^2\|_{\mathrm{HS}} = 1 \not\to 0$.
- **Lean counterexample & repair (`Papers/arxiv_2511_07456/Errata.lean` & `TracialUltraproduct.lean`)**: `Papers.arxiv_2511_07456.unbounded_hs_vanishing_not_ideal` proves all properties of $a_m = (m+1)^{1/4} e_{0,0}$ over $\prod_m \mathbb{M}_{m+1}(\mathbb{C})$, and `tracialVanishingIdeal` in `TracialUltraproduct.lean` defines $c_{\mathcal{U}}(\mathbb{M})$ as a closed two-sided $*$-ideal inside $\mathbb{M}$ (`MatrixSeqAlg`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Cardinal.ContinuumHypothesis` (`Mathlib`) — explicit Continuum Hypothesis assumption in `Papers.arxiv_2511_07456.continuumHypothesis_imp_forall_tracialElemEquiv_iff_question41` and `Papers.arxiv_2511_07456.continuumHypothesis_imp_question24_iff_question41` (Section 4.1, matching the paper's explicit CH assumption).
  - `Papers.arxiv_2511_07456.AlekseevThomTheorem55Hypothesis` (`Papers/arxiv_2511_07456/Normalizers.lean`, equivalent to `UniversalSoficGroup.HasNonElemEquivUltraproducts`) — explicit unrefereed preprint hypothesis in `Papers.arxiv_2511_07456.challengerWins_permGame_unbounded` (Theorem 3.1, citing V. Alekseev and A. Thom, *On non-isomorphic universal sofic groups*, preprint, `arXiv:2406.06741` [math.GR] (2024), Theorem 5.5).

## Source & Attribution

- **Title**: *Games in the matrix: Director's cut*
- **Author(s)**: Ilijas Farah
- **Copyright**: Copyright © 2026 Ilijas Farah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07456 (`arXiv:2511.07456v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## External Preprint & Literature Scope

All formalized theorems and counterexamples compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two statements in the paper explicitly rely on external literature or set-theoretic hypotheses:

1. **Alekseev–Thom separation in Section 3 (`Theorem 3.1`)**: Following `games-in-the-matrix.tex` (lines 428–433), Theorem 3.1 deduces the unbounded Challenger win in $\Gamma(\mathcal{S}_m, \mathcal{S}_l, n, \varepsilon)$ from Theorem 5.5 of the unrefereed preprint V. Alekseev and A. Thom (*On non-isomorphic universal sofic groups*, preprint, `arXiv:2406.06741` [math.GR] (2024)). In accordance with repository policy for unrefereed `arXiv`-only preprints, Theorem 5.5 is passed explicitly via the named hypothesis `Papers.arxiv_2511_07456.AlekseevThomTheorem55Hypothesis` (`challengerWins_permGame_unbounded`), while the bridge from continuous metric-group sentence oscillation (`challengerWins_permGame_of_sentence_gap`) and concrete non-degenerate game witnesses (`permGameChallengerWins_four_three_witness`, `permGameDuplicatorWins_three_witness`, `permGame_iff_permGameHS_four_three_witness`) are proved unconditionally.
2. **Continuum Hypothesis and Question 4.1 in Section 4.1**: The equivalence between `Question24` (`Q1`), Cauchy convergence of continuous tracial matrix sentences, and ultrafilter-independence of the tracial theory (`question24_iff_cauchySeq_evalMatrix`, `question24_iff_forall_tracialElemEquiv`), the unconditional implication $\neg Q_1 \implies \neg Q_{\mathrm{II}_1}$ (`not_question41_of_not_question24`, `not_question41_of_not_forall_tracialElemEquiv`), and the conditional equivalence $\mathrm{CH} \implies (Q_1 \leftrightarrow Q_{\mathrm{II}_1})$ (`continuumHypothesis_imp_question24_iff_question41`, `continuumHypothesis_imp_forall_tracialElemEquiv_iff_question41`) are proved in `Question24Equiv.lean` and `UltraproductFactors.lean` via countable saturation and transfinite back-and-forth of length $\omega_1 = \mathfrak{c}$ assuming `Cardinal.ContinuumHypothesis`. For the brief literature remark in Section 4.1 noting $\neg\mathrm{CH} \implies \neg Q_{\mathrm{II}_1}$ (`\cite{FaHaSh:Model2}`), the source paper explicitly omits the proof (*"Instead of offering a detour on CH this late in the paper..."*).

## Module Structure

| Source Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 1 & Appendices A–B | `Papers/arxiv_2511_07456/Games.lean` | Graph Ehrenfeucht–Fraïssé games $\Gamma(G_1, G_2, n)$ (standard and non-repeating), determinacy, isomorphism extraction, quantifier-rank characterization, Appendix A ($C_6$ vs. $K_{3,3}$ in 3 innings), Appendix B ($M_8$ vs. $GP(5,2)$: 3-inning Duplicator vs. 4-inning Challenger), and the first-order zero–one law for $G(m, 1/2)$. |
| Section 1 (`T.EF-graph`, `T.graphs-convergence`) | `Papers/arxiv_2511_07456/CycleGame.lean` | Cycle graph distance, inductive invariant `(IH_k)` proving Duplicator wins $\Gamma(C_m, C_k, n)$ for $\min(m, k) > 2^{n+1}$, and diagonal subsequence convergence for arbitrary graph sequences. |
| Section 2 & Section 4 prerequisites | `Papers/arxiv_2511_07456/MatrixNorms.lean` | Linear maps vs. matrices, operator and normalized Hilbert–Schmidt norms, partial isometries ($v^* v + v v^* = 1_m \iff \text{Even}(m)$), spectral projection stability ($\sqrt{5} - 2$ and $k$-divisibility), and traceless two-commutator decomposition. |
| Sections 2.1–2.2 (`T.evenodd`, `eq.psi`, `L.HS.m+1`, `Q1`) | `Papers/arxiv_2511_07456/MatrixGames.lean` | Strict game $\Gamma_{\mathrm{ts}}$, approximate matrix games $\Gamma_{\mathrm{HS}}$ and $\Gamma_{\mathrm{OP}}$, 6-inning even/odd obstruction for $\Gamma_{\mathrm{OP}}$, continuous sentence $\psi$, $k$-divisibility obstructions, consecutive-dimension $\Gamma_{\mathrm{HS}}$ equivalence, and Question 2.4 (`Q1`). |
| Section 3 (Theorem 3.1) | `Papers/arxiv_2511_07456/Normalizers.lean` | Permutation matrices, exact identity $\|P_\pi - P_\sigma\|_{\mathrm{HS}} = \sqrt{2 d_H(\pi, \sigma)}$, symmetric group game $\Gamma(\mathcal{S}_m, \mathcal{S}_l, n, \varepsilon)$, equivalence of `(N2)` and `(N3)`, unconditional witnesses, and Theorem 3.1 conditioned on `AlekseevThomTheorem55Hypothesis`. |
| Section 4.1 (Graph ultraproducts) | `Papers/arxiv_2511_07456/GraphUltraproducts.lean` | Nonprincipal ultrafilters on $\mathbb{N}$, ultralimits in compact Hausdorff spaces and $\mathbb{M}_m$, discrete graph ultraproducts $\prod_{\mathcal{U}} G_n$, Łoś's theorem for graphs, and Section 4.1 corollaries. |
| Section 4.1 (Tracial ultraproducts) | `Papers/arxiv_2511_07456/TracialUltraproduct.lean` | Bounded sequence algebra $\mathbb{M}$, tracial vanishing ideal $c_{\mathcal{U}}(\mathbb{M})$, quotient C*-algebra $\prod^{\mathcal{U}} \mathbb{M}_{m+1}$, trace uniqueness, unit-ball lifting, and continuous Łoś's theorem. |
| Section 4.1 (Operator-norm ultraproducts) | `Papers/arxiv_2511_07456/OperatorNormUltraproducts.lean` | Continuous C*-sentences detecting $k$-divisibility of dimensions in $\prod_{\mathcal{U}} \mathbb{M}_{m+1}$ and unconditional non-isomorphism of operator-norm matrix ultraproducts under standard Lean axioms. |
| Section 4.1 (`QII1` and CH) | `Papers/arxiv_2511_07456/UltraproductFactors.lean` | Question 4.1 (`QII1`), equivalence between Cauchy convergence of tracial sentences and ultrafilter-independence of the tracial theory, $\neg \text{elem.\ equiv.} \implies \neg Q_{\mathrm{II}_1}$, and $\mathrm{CH} \implies (\text{elem.\ equiv.} \leftrightarrow Q_{\mathrm{II}_1})$ via countable saturation and transfinite back-and-forth. |
| Sections 2.2 & 4.1 (`Q1` and `QII1`) | `Papers/arxiv_2511_07456/Question24Equiv.lean` | Equivalence between Question 2.4 (`Q1`), Cauchy convergence of continuous tracial matrix sentences, and ultrafilter-independence of the tracial theory, $\neg Q_1 \implies \neg Q_{\mathrm{II}_1}$, and $\mathrm{CH} \implies (Q_1 \leftrightarrow Q_{\mathrm{II}_1})$. |
| Discrepancies & counterexamples | `Papers/arxiv_2511_07456/Errata.lean` | Compiling counterexamples and adjusted formulations for three local numerical/domain discrepancies in `arXiv:2511.07456v1`. |
| Umbrella export | `Papers/arxiv_2511_07456.lean` | Top-level module re-exporting all formalization submodules. |
