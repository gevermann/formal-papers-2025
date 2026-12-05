# Arithmetic Properties and Zeros of the Bergman Kernel on a Class of Quotient Domains

Lean 4 formalization of Luke D. Edholm and Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains* (`arXiv:2505.20489`).

## Source & Attribution

- **Title**: *Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains*
- **Author(s)**: Luke D. Edholm, Vikram T. Mathew
- **Copyright**: Copyright © 2025 Luke D. Edholm, Vikram T. Mathew (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20489 (`arXiv:2505.20489`); DOI: https://doi.org/10.1007/s00209-026-04059-8; *Mathematische Zeitschrift*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2505_20489.NonvanishingUnitCircleConjecture` (`Conj:non-vanishing`, `main.tex:1328-1332`), passed explicitly as `(hConj : NonvanishingUnitCircleConjecture)` to `card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture` and `exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture`.

## Module Structure

### Paper Modules (`Papers/arxiv_2505_20489/`)

| Module | Contents |
|---|---|
| `Papers/arxiv_2505_20489.lean` | Top-level export of all eight paper modules. |
| `Papers/arxiv_2505_20489/ModularCeiling.lean` | Tent function $D_m$ and generating function, paired exponent $\kappa(\beta_1, \beta_2)$, ceiling/modular functions $L(j), \kappa(j), \tilde{\kappa}(j), E(j)$, Lemma `L:props-of-L-and-kappa`, Proposition `P:Finding-effective-coefficients`, and exact $4m - 3$ support count. |
| `Papers/arxiv_2505_20489/NumeratorPolynomial.lean` | Bivariate numerator polynomial $P_{m,n}(s, t)$, five-term formula $p_0 + \dots + p_4$, degree $2m - 1$ and $4m - 3$ support size, diagonal specialization $Q_{m,n}(s) = s^{1-2n} P_{m,n}(s, s)$, and palindromic symmetry (`P:Qmn-palindromic`, `T:Q-palindromic-intro`). |
| `Papers/arxiv_2505_20489/ZerosCaseOne.lean` | Case $m - n = 1$ ($(m, n) = (\ell + 1, \ell)$): explicit quadratic form (`P:k=1-form-of-poly`), unique root in $\mathbb{D}^*$ (`P:k=1-unique-root`), and root limit $-2 + \sqrt{3}$ (`R:k=1_Limits-of-roots`). |
| `Papers/arxiv_2505_20489/ZerosCaseTwo.lean` | Case $m - n = 2$ ($(m, n) = (2\ell + 1, 2\ell - 1)$): explicit quartic form (`P:k=2-form-of-poly`), unit-circle nonvanishing and exact two-root count in $\mathbb{D}^*$, and root limits $-1$ and $-2 + \sqrt{3}$ (`R:k=2_Limits-of-roots`). |
| `Papers/arxiv_2505_20489/HartogsTriangle.lean` | Generalized Hartogs triangles $\mathbb{H}_\gamma$, oblique punctured disc $\Delta^*$ (`Fig:punctured-disc-Delta*`), punctured bidisc $\mathbb{D} \times \mathbb{D}^*$, $m$-sheeted monomial covering map $\Phi_{m,n}$ with cyclic deck group $\mathbb{Z}/m\mathbb{Z}$, and biholomorphisms $\mathbb{H}_1 \cong \mathbb{D} \times \mathbb{D}^*$, $\mathbb{H}_{1/n} \cong \mathbb{H}_1$, and $\mathbb{H}_\gamma \cong \mathbb{H}_{\gamma/(1-k\gamma)}$. |
| `Papers/arxiv_2505_20489/HartogsPolarNorm.lean` | Exact $L^2$-allowability and polar $L^2$ norms of monomials on $\mathbb{H}_\gamma$, exact $\{s = 0\}$ Bergman kernel formula for all $\gamma > 0$, zeros for $\gamma > 2$, nonvanishing on $\{s = 0\}$ for $1 \le \gamma \le 2$, and $0 < \gamma < 1$ counterexamples at $\gamma = 1/2$ and $\gamma = 3/4$. |
| `Papers/arxiv_2505_20489/EffectiveKernel.lean` | Pseudoconvexity and Reinhardt powers $\mathbb{H}_\gamma^{(m)} = \mathbb{H}_\gamma$ (`P:gen-Hartogs-are-their-own-Reinhardt-powers`), direct polar-series proof of Theorem `T:Bergman-kernel-formula`, Almughrabi's double-sum formula (`T:Almugh-formula`), and reduction of Bergman kernel zeros to roots of $P_{m,n}$ and $Q_{m,n}$. |
| `Papers/arxiv_2505_20489/LuQiKengZeros.lean` | Corollaries `C:LQK-k=1` and `C:LQK-k=2`, Theorem `T:half-zeros-inside-intro`, zeros for all $\gamma \ge 2$, progress on `(Q1)` and negative resolution of `(Q2)`, `NonvanishingUnitCircleConjecture` (`Conj:non-vanishing`) with conditional root count, and the $\gamma = 1/2$ counterexample and sharp $m \ge 2$ repair for `main.tex:1337`. |

### Reusable Library Modules (`PaperLib/`)

| Module | Contents |
|---|---|
| `PaperLib/Algebra/Polynomial/PalindromicRoots.lean` | Root-multiplicity inversion symmetry, degree partition, and unit-circle versus punctured-disc dichotomy (`P:Palindromic-roots`) for self-reciprocal polynomials. |
| `PaperLib/Geometry/BoundedSymmetricDomain/BergmanBiholomorphism.lean` | Biholomorphic transformation law for the Bergman kernel (`E:Berg-biholo-trans-law`). |
| `PaperLib/Geometry/BoundedSymmetricDomain/ReinhardtLaurent.lean` | Multivariate Laurent expansions on Reinhardt domains. |
| `PaperLib/Geometry/BoundedSymmetricDomain/ReinhardtBasis.lean` | Orthogonal $L^2$-allowable monomial basis and Bergman kernel series expansion on Reinhardt domains. |
| `PaperLib/Geometry/BoundedSymmetricDomain/ReinhardtBergman.lean` | Weak relative completeness, Jarnicki–Pflug characterization of pseudoconvex Reinhardt domains (Prop. 1.11.13), Reinhardt multiplication shadow $\widetilde{\Omega} = \Omega^{(2)}$ (`P:Omega-tilde=Omega2`), Bergman holomorphic factor $k_\Omega$ (`C:comm-diag`), and zero-set correspondence (`C:LQK-Reinhardt-shadow`). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| Definition $\mathbb{H}_\gamma$ (`E:def=gen-Hartogs`, L221–223) | `Papers.arxiv_2505_20489.hartogsTriangle`, `isOpen_hartogsTriangle`, `isBounded_hartogsTriangle`, `isConnected_hartogsTriangle`, `isReinhardt_hartogsTriangle`, `isPseudoconvex_hartogsTriangle` |
| Prior status `(a)`, `(b)`, biholomorphic reduction (L236–244) | `bergmanKernel_hartogsTriangle_one_ne_zero`, `exists_bergmanKernel_hartogsTriangle_eq_zero_of_two_le`, `exists_ge_one_isBiholomorphicEquiv_hartogsTriangle`, `exists_bergmanKernel_hartogsTriangle_iff_reduce` |
| Questions `(Q1)` and `(Q2)` (L247–259, L364) | `infinite_rat_Ioo_one_two_bergmanKernel_zeros`, `tendsto_caseOne_rat_one`, `caseOne_rat_mem_Ioc_and_exists_bergmanKernel_eq_zero`, `tendsto_caseTwo_rat_one`, `not_exists_eps_nonvanishing_Ioo_one_add` |
| Theorem `T:Bergman-kernel-formula` (L271–299) | `bergmanKernel_hartogsTriangle_rat`, `bergmanKernel_hartogsTriangle_rat_five_terms`, `totalDegree_numPolyP`, `support_numPolyP_card` |
| Monomial cover $\Phi_{m,n}$ & deck group $\Gamma_{m,n}$ (L310–316) | `monomialCoverMap`, `image_monomialCoverMap_eq_hartogsTriangle`, `deckAction`, `monomialCoverMap_deckAction`, `deckAction_free`, `deckAction_fiber_bijective` |
| Oblique punctured disc $\Delta^*$ (`Fig:punctured-disc-Delta*`, L326–330, L368–379) | `obliquePuncturedDisc`, `obliquePuncturedDisc_subset_hartogsTriangle`, `hartogsTriangle_inter_diag_eq_obliquePuncturedDisc` |
| Diagonal polynomial $Q_{m,n}$ (`E:def-of-Qmn`, L338) | `diagPolyQ`, `numPolyP_self_eq_pow_mul_diagPolyQ`, `reinhardtHolomorphicFactor_hartogsTriangle_rat_diag_eq_zero_iff` |
| Theorem `T:Q-palindromic-intro` (L343–348) | `natDegree_diagPolyQ`, `diagPolyQ_isSelfReciprocal`, `eval_diagPolyQ_complex_eq_pow_mul_eval_inv` |
| Theorem `T:half-zeros-inside-intro` (L357–361) | `half_zeros_inside_and_bergmanKernel_zeros_of_sub_eq_one_or_two` |
| Restriction to $\{s = 0\}$ (L391–395) | `bergmanKernel_hartogsTriangle_s_zero`, `bergmanKernel_hartogsTriangle_s_zero_of_one_le`, `exists_bergmanKernel_hartogsTriangle_s_zero_eq_zero`, `bergmanKernel_hartogsTriangle_s_zero_ne_zero`, `s_zero_formula_counterexample_half`, `s_zero_nonvanishing_counterexample_three_quarters` |
| Tent function $D_m$ (`E:Dbasic_def`, L407–419) | `coeffD`, `sum_range_sq_eq_sum_coeffD` |
| Proposition `T:Almugh-formula` (L423–433) | `bergmanKernel_hartogsTriangle_rat_almughrabi`, `bergmanKernel_hartogsTriangle_rat_almughrabi_tsum`, `coeffC_ne_zero_bounds` |
| Jarnicki–Pflug Prop. 1.11.13 (L491–493) | `Complex.isPseudoconvex_iff_isLogConvex_and_isWeaklyRelativelyComplete`, `Complex.isPseudoconvex_euclideanSpace_iff_isLogConvex_and_isWeaklyRelativelyComplete` |
| Biholomorphic transformation law (`E:Berg-biholo-trans-law`, L514) | `Complex.bergmanKernel_eq_of_isBiholomorphicOn` |
| Proposition `P:Omega-tilde=Omega2` (L550–585) | `Complex.reinhardtMulShadow_eq_reinhardtPower_two` |
| Corollary `C:comm-diag` & Def. $k_\Omega$ (L589–610) | `Complex.reinhardtHolomorphicFactor`, `Complex.reinhardtProdMap_surjOn`, `Complex.bergmanKernel_eq_reinhardtHolomorphicFactor`, `Complex.differentiableOn_reinhardtHolomorphicFactor` |
| Corollary `C:LQK-Reinhardt-shadow` (L612–625) | `Complex.bergmanKernel_zeroSet_eq_preimage_reinhardtHolomorphicFactor`, `Complex.exists_bergmanKernel_eq_zero_iff_exists_reinhardtHolomorphicFactor_eq_zero` |
| Proposition `P:gen-Hartogs-are-their-own-Reinhardt-powers` (L627–637) | `reinhardtPower_hartogsTriangle`, `reinhardtMulShadow_hartogsTriangle` |
| Proposition `P:Finding-effective-coefficients` (L659–822) | `coeffC_peak_left_ne_zero_iff`, `existsUnique_kappaPair_mem_Icc_left_of_left`, `existsUnique_kappaPair_mem_Icc_right_of_left`, `existsUnique_kappaPair_mem_Icc_left_of_right`, `existsUnique_kappaPair_mem_Icc_right_of_right`, `filter_coeffC_ne_zero_eq`, `card_filter_coeffC_ne_zero` |
| Lemma `L:props-of-L-and-kappa` (L837–885) | `ceilL_add_self`, `kappaIdx_add_self`, `ceilL_add_symm`, `kappaIdx_add_symm` |
| Proposition `P:Palindromic-roots` (L972–980) | `Polynomial.IsSelfReciprocal.dichotomy`, `diagPolyQ_dichotomy` |
| Proposition `P:Qmn-palindromic` (L1004–1080) | `coeff_qTerm_nonneg`, `reflect_qTerm0`, `reflect_qTerm1`, `reflect_qTerm2`, `reflect_qTerm3`, `reflect_qTerm4`, `eval₂_complex_inv_qTerm0`, `eval₂_complex_inv_qTerm1`, `eval₂_complex_inv_qTerm2`, `reflect_diagPolyQ` |
| Proposition `P:k=1-form-of-poly` (L1094–1129) | `diagPolyQ_caseOne` |
| Proposition `P:k=1-unique-root` (L1131–1152) | `diagPolyQ_caseOne_existsUnique_root_puncturedBall`, `diagPolyQ_caseOne_card_roots_puncturedBall` |
| Remark `R:k=1_Limits-of-roots` (L1154–1164) | `rootCaseOne`, `tendsto_rootCaseOne`, `neg_two_add_sqrt_three_mem_puncturedBall` |
| Corollary `C:LQK-k=1` (L1166–1178) | `exists_bergmanKernel_hartogsTriangle_caseOne_eq_zero` |
| Proposition `P:k=2-form-of-poly` (L1184–1241) | `diagPolyQ_caseTwo` |
| Proposition $m - n = 2$ two-root count (L1243–1291) | `diagPolyQ_caseTwo_no_unitCircle_roots`, `diagPolyQ_caseTwo_card_roots_puncturedBall` |
| Remark `R:k=2_Limits-of-roots` (L1293–1303) | `tendsto_eval_monicCaseTwoPoly`, `tendsto_rootCaseTwoA`, `tendsto_rootCaseTwoB` |
| Corollary `C:LQK-k=2` (L1305–1310) | `exists_bergmanKernel_hartogsTriangle_caseTwo_eq_zero` |
| Conjecture `Conj:non-vanishing` & L1337 (L1328–1337) | `NonvanishingUnitCircleConjecture`, `card_roots_puncturedBall_and_bergmanKernel_zeros_of_conjecture`, `conjecture_implication_counterexample_one_half`, `exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture` |

## Formalization Notes

All main theorems of the paper (`T:Bergman-kernel-formula`, `T:Q-palindromic-intro`, `T:half-zeros-inside-intro`, `C:LQK-k=1`, `C:LQK-k=2`, and the negative resolution of `(Q2)`) are completely sound as stated and are formalized under standard Lean axioms. Two secondary remarks concerning the range $0 < \gamma < 1$ require minor domain restrictions, each verified with an explicit counterexample and sharp repair below:

### 1. Bergman kernel on $\{s = 0\}$ for $0 < \gamma < 1$ (`main.tex:391-395`, `arXiv:2505.20489`)

- **Source remark**: Section 1.3 recalls from Edholm–McNeal that on $\{s = 0\}$,
  $$K_\gamma((0, z_2), (0, w_2)) = \frac{1 + (\gamma - 1) z_2 \overline{w}_2}{\gamma \pi^2 z_2 \overline{w}_2 (1 - z_2 \overline{w}_2)^2},$$
  notes that the formula holds for all $\gamma > 0$, and states at `main.tex:395` that $K_\gamma$ is non-vanishing on $\{s = 0\}$ for $0 < \gamma \le 2$.
- **Mathematical clarification**: For $\alpha_1 = 0$, the $L^2(\mathbb{H}_\gamma)$-allowability condition is $\alpha_2 + 1 + 1/\gamma > 0$, so the minimal allowable index is $\alpha_2 = -\lceil 1/\gamma \rceil = -(d + 1)$ with $d = \lceil 1/\gamma \rceil - 1$. For $\gamma \ge 1$, $d = 0$ and the displayed formula is exact; for $0 < \gamma < 1$, $d \ge 1$ introduces an extra factor $(z_2 \overline{w}_2)^{-d}$ and shifts the linear numerator coefficients.
- **Formalized counterexamples** (standard Lean axioms):
  - `Papers.arxiv_2505_20489.s_zero_formula_counterexample_half`: at $\gamma = 1/2$ and $z = w = (0, 1/2) \in \mathbb{H}_{1/2}$, the true kernel value is $256 / (9 \pi^2)$, whereas the $\gamma \ge 1$ formula evaluates to $112 / (9 \pi^2)$.
  - `Papers.arxiv_2505_20489.s_zero_nonvanishing_counterexample_three_quarters`: at $\gamma = 3/4 \in (0, 2]$ and $z = (0, 1/\sqrt{2}), w = (0, -1/\sqrt{2}) \in \mathbb{H}_{3/4}$, the true kernel vanishes ($K_{3/4}(z, w) = 0$), matching the biholomorphism $\mathbb{H}_{3/4} \cong \mathbb{H}_3$ under $(z_1, z_2) \mapsto (z_1/z_2, z_2)$.
- **Formalized sharp repairs**:
  - `Papers.arxiv_2505_20489.bergmanKernel_hartogsTriangle_s_zero`: exact closed-form formula for all $\gamma > 0$ with $d = \lceil 1/\gamma \rceil - 1$,
    $$K_\gamma((0, z_2), (0, w_2)) = \frac{(1 - d\gamma) + ((d + 1)\gamma - 1) z_2 \overline{w}_2}{\gamma \pi^2 (z_2 \overline{w}_2)^{d + 1} (1 - z_2 \overline{w}_2)^2}.$$
  - `Papers.arxiv_2505_20489.bergmanKernel_hartogsTriangle_s_zero_of_one_le` and `Papers.arxiv_2505_20489.bergmanKernel_hartogsTriangle_s_zero_ne_zero`: the displayed formula holds for all $\gamma \ge 1$, and non-vanishing on $\{s = 0\}$ holds for $1 \le \gamma \le 2$.

### 2. Consequence of Conjecture `Conj:non-vanishing` for $m / n \in (0, 1)$ (`main.tex:1337`, `arXiv:2505.20489`)

- **Source remark**: `main.tex:1337` states that proving Conjecture `Conj:non-vanishing` would immediately imply that the Bergman kernel of $\mathbb{H}_{m/n}$ has zeros in $\mathbb{H}_{m/n} \times \mathbb{H}_{m/n}$ for every positive rational number $m/n \ne 1$.
- **Mathematical clarification**: Every reciprocal-integer exponent $\gamma = 1/n$ ($n \in \mathbb{Z}^+$) yields a domain $\mathbb{H}_{1/n}$ biholomorphic to the classical Hartogs triangle $\mathbb{H}_1 \cong \mathbb{D} \times \mathbb{D}^*$ via $(z_1, z_2) \mapsto (z_1 / z_2^{n-1}, z_2)$, and therefore has a nowhere-vanishing Bergman kernel.
- **Formalized counterexample and non-vacuity witness** (standard Lean axioms):
  - `Papers.arxiv_2505_20489.conjecture_implication_counterexample_one_half` and `Papers.arxiv_2505_20489.nonempty_hartogsTriangle_one_half`: $\gamma = 1/2 > 0$, $1/2 \ne 1$, $\mathbb{H}_{1/2}$ is nonempty, and $K_{1/2}(z, w) \ne 0$ for all $z, w \in \mathbb{H}_{1/2}$ (generalized to all $1/n$, $n \ge 1$, in `Papers.arxiv_2505_20489.bergmanKernel_hartogsTriangle_inv_nat_ne_zero`).
- **Formalized sharp repair**:
  - `Papers.arxiv_2505_20489.exists_bergmanKernel_hartogsTriangle_pos_rat_eq_zero_iff_of_conjecture`: assuming `NonvanishingUnitCircleConjecture`, for coprime positive integers $m, n$, the Bergman kernel $K_{m/n}$ has zeros in $\mathbb{H}_{m/n} \times \mathbb{H}_{m/n}$ if and only if $m \ge 2$ (equivalently, $m/n \notin \{1/k : k \in \mathbb{Z}^+\}$).

### 3. Minor display-level typographical slips

The following display-level typos in `main.tex` do not affect any theorem statements or proofs and are handled cleanly in the formalization:

- `main.tex:418`: $\sum_{\beta=0}^{2m-2} D_k(\beta) s^k$ reads $\sum_{\beta=0}^{2m-2} D_m(\beta) s^\beta$ (`sum_range_sq_eq_sum_coeffD`).
- `main.tex:646, 892`: $m\beta_2 + n\beta_2 + m + n - 1 - 2mn$ reads $m\beta_2 + n\beta_1 + m + n - 1 - 2mn$ (as in `main.tex:427, 651`).
- `main.tex:797-798`: $nj\, m$ reads $nj + m$.
- `main.tex:929`: $L(j + m) = L(j) - n$ reads $L(j + m) = L(j) + n$ (as in Lemma `L:props-of-L-and-kappa`, `main.tex:840`).
- `main.tex:1174`: denominator factor $(1 - s^2)^2$ in the proof of Corollary `C:LQK-k=1` reads $(1 - t)^2$ (as in Theorem `T:Bergman-kernel-formula`, `main.tex:277`).
- `main.tex:1182`: example list in Subsection `SS:k=2` prints $\frac{9}{5}$ for $\frac{9}{7}$.
- `main.tex:1298`: $\lim_{\ell \to \infty} s^2 R_\ell(s) = 1 + 6s + 10s^2 + 6s^3 + 1$ has $+ 1$ for $+ s^4$ (factored immediately after as $(s + 1)^2(s^2 + 4s + 1)$).
