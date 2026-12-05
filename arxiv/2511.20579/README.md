# The Modified Novikov-Veselov Equation and the Inverse Scattering Transform

Formalization in Lean 4 of Peter A. Perry, *"The Modified Novikov-Veselov Equation and the Inverse Scattering Transform"*, `arXiv:2511.20579v1` (2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Formalization Summary

This formalization covers the definitions, operator identities, discrete scattering symmetries, time-evolution derivations, large-$|k|$ asymptotic expansions, and the derivation of the modified Novikov-Veselov (mNV) equation in Sections 1–4 and Appendix A of `arXiv:2511.20579v1`:

- **Potential and scattering spaces**: Complex-valued Schwartz functions $u \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ equipped with planar Lebesgue measure, complex and conjugate Wirtinger derivatives $\partial, \overline{\partial}$, and planar Cauchy transforms $\overline{\partial}^{-1}, \partial^{-1}$.
- **Direct, inverse, and dual $\overline{\partial}$-problems**: The classical existence, uniqueness, and Schwartz-space mapping results for the direct and inverse scattering problems (Section 2, Eqs. (2.1) and (2.4)) cited from Beals–Coifman (1984–1989) and Perry (2016) are represented via explicit solution predicates (`DirectScatteringSolution`, `InverseScatteringSolution`, `DualScatteringSolution`) rather than re-proving Fredholm solvability theory. Every algebraic, differential, integral, resolvent-intertwining, asymptotic, and residue step of the paper's derivation is proved under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level export | `Papers/arxiv_2511_20579.lean` | Re-exports all five paper modules |
| Section 2 (Eqs. (2.1)–(2.12)) and Section 3 (Lemma 3.1) | `Papers/arxiv_2511_20579/ScatteringMaps.lean`, `Papers/arxiv_2511_20579/ScatteringSymmetries.lean` | `phaseKernel`, `dbarInv`, `dInv`, `dbarInv_mul_dbarInv`, `directFourier`, `directFourier_conj`, `directFourier_wirtingerDeriv`, `directFourier_conjWirtingerDeriv`, `inverseFourier`, `DirectScatteringSolution`, `directScatteringTransform`, `directScatteringTransform_neg`, `directScatteringTransform_neg_arg`, `directScatteringConjugate_wronskian_eq`, `directScatteringConjugate_integral_eq`, `errata_lemmaRmap_conj_counterexample`, `InverseScatteringSolution`, `inverseScatteringTransform`, `varphiDS`, `varphiMNV`, `evolvedScatteringData` |
| Section 3 (Eqs. (3.2)–(3.15)) | `Papers/arxiv_2511_20579/EvolutionEquation.lean` | `DualScatteringSolution`, `dualScatteringSolution_iff_inverseScatteringSolution`, `innerProd`, `scatteringOp`, `scatteringOpAdj`, `scatteringOpSharp`, `scatteringOpAdj_intertwine_sharp`, `resolvent_intertwine_dual`, `how_ut_moves_eq_the_way_u_moves`, `etaKernel`, `evolution_innerProd_eq_integral`, `etaKernel_eq_conjWirtingerDeriv`, `conj_etaKernel_eq_conjWirtingerDeriv`, `hasDerivAt_evolvedScatteringData`, `hasDerivAt_inverseScatteringTransform_evolved`, `innerProd_scatteringOpAdj_eq`, `hasDerivAt_evolved_mNV_integral` |
| Section 4.1 (Eqs. (4.8)–(4.9)) and Appendix A (Eqs. (A.1)–(A.15)) | `Papers/arxiv_2511_20579/AsymptoticExpansions.lean` | `HasAsymptoticExpansion`, `HasAsymptoticExpansion.coeff_unique`, `asympProdCoeff`, `HasAsymptoticExpansion.mul`, `InverseSpatialEquation`, `nuCoeff_satisfies_recurrence_pde`, `inverseSpatialEquation_uniqueness_of_asymptotic_coeffs`, `nu2Schwartz`, `nu1Coeff`, `nu2Coeff`, `nu1_one_eq`, `nu2_one_eq`, `nu1_two_eq`, `nu2_two_eq`, `nu2_three_eq`, `nu2SharpSchwartz`, `nu1SharpCoeff`, `nu2SharpCoeff`, `nu1Sharp_two_eq`, `nu2Sharp_two_eq`, `nu2Sharp_three_eq` |
| Section 4 (Lemma 4.1, Eqs. (4.3)–(4.19)) and Section 1 (Eqs. (1.1)–(1.2)) | `Papers/arxiv_2511_20579/MNVEvaluation.lean` | `lemma_g_expand`, `mNVI1`, `mNVI2`, `mNV_evolution_eq_two_mul_I1_add_conj_I2`, `mNVI1_eq_neg_coeff_three`, `mNVI2_eq_coeff_three`, `I1_coeff_eq`, `I2_coeff_eq`, `mNVNonlinearity`, `mNV_nonlinearity_eq_eight_terms`, `mNV_evolution_theorem`, `mNV_evolution_from_eta`, `mNV_ist_evolution_theorem`, `nu2ThreePrinted`, `errata_nu23_counterexample` |

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source (`main.tex`) of Peter A. Perry, *"The Modified Novikov-Veselov Equation and the Inverse Scattering Transform"*, `arXiv:2511.20579v1`, together with their formal verification in Lean 4.

### 1. Conjugation typos in Appendix A.1, Eq. (A.9)

- **Source location**: `main.tex`, Appendix A.1, Eq. (A.9) (formula for $\nu_{2,3}$), lines 893–940 (`arXiv:2511.20579v1`).
- **Note**: From the recurrence relations Eq. (A.3) ($\nu_{2,\ell} = \frac{1}{2}\overline{u}\nu_{1,\ell-1} - \partial\nu_{2,\ell-1}$) and Eq. (A.4) ($\nu_{1,\ell} = \frac{1}{2}\overline{\partial}^{-1}(u\nu_{2,\ell})$) together with Eqs. (A.7) and (A.8), the third asymptotic coefficient $\nu_{2,3} = \frac{1}{2}\overline{u}\nu_{1,2} - \partial\nu_{2,2}$ has $\overline{u}$ in its first, fifth, and sixth terms:
  $$\nu_{2,3} = \frac{1}{128}\overline{u}\overline{\partial}^{-1}\!\left(|u|^2\overline{\partial}^{-1}\!\left(|u|^2\overline{\partial}^{-1}(|u|^2)\right)\right) - \frac{1}{32}\{\cdots\} + \frac{1}{8}\left\{\overline{u}\overline{\partial}^{-1}(u\partial^2\overline{u}) + \partial^2(\overline{u}\overline{\partial}^{-1}(|u|^2)) + \partial(\overline{u}\overline{\partial}^{-1}(u\partial\overline{u}))\right\} - \frac{1}{2}\partial^3\overline{u}.$$
  In Eq. (A.9) as printed (lines 894, 934, and 935), those three occurrences are printed as $u$ rather than $\overline{u}$. Note that Section 4.1.2, Eq. (4.14) (lines 733–734), already uses the corrected $\overline{u}$ expressions, so the main derivation of Eq. (4.18) and the modified Novikov-Veselov equation Eqs. (1.1)–(1.2) is unaffected.
- **Lean formalization**:
  - `nu2_three_eq` (`Papers/arxiv_2511_20579/AsymptoticExpansions.lean`) proves the exact formula for `nu2Coeff u 3` from the recurrence relations.
  - `nu2ThreePrinted` (`Papers/arxiv_2511_20579/MNVEvaluation.lean`) defines the expression as printed in Eq. (A.9), `nu2ThreePrinted_sub_nu2Coeff_three` computes their exact difference, and `errata_nu23_counterexample` constructs a non-zero smooth compactly supported Schwartz potential $u \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ (specifically $u(z) = i\varphi(z)$ for a smooth radial bump function $\varphi$) for which `nu2ThreePrinted u ≠ nu2Coeff u 3`.

### 2. Conjugation placement in Section 3, Lemma 3.1(iii)

- **Source location**: `main.tex`, Section 3, Lemma 3.1(iii), line 229 (`arXiv:2511.20579v1`).
- **Note**: For $u^\flat(z) = \overline{u(z)}$, Section 3, Lemma 3.1(iii) states that $r^\flat(k) = \overline{r(-k)}$, where $r(k) = \mathcal{R}(u)(k) = \frac{1}{\pi}\int_{\mathbb{C}} e_k(z) u(z) \mu_1(z, k)\,dA(z)$ (Eq. (2.2)). Comparing the direct scattering systems (Section 2, Eq. (2.1)) for $u$ at $-k$ and $u^\flat = \overline{u}$ at $k$ yields the differential Wronskian identity
  $$\overline{\partial}_z(\mu_2^\flat(z, k)\mu_1(z, -k)) = \partial_z(\overline{\mu_1^\flat(z, k)}\overline{\mu_2(z, -k)}),$$
  and subtracting $\overline{\partial}_z \mu_2^\flat = \frac{1}{2}e_k\overline{u}\overline{\mu_1^\flat}$ and $\partial_z\overline{\mu_2} = \frac{1}{2}e_k\overline{u}\mu_1$ followed by planar integration gives
  $$\frac{1}{\pi}\int_{\mathbb{C}} e_k(z) u^\flat(z) \overline{\mu_1^\flat(z, k)}\,dA(z) = \frac{1}{\pi}\int_{\mathbb{C}} e_k(z)\overline{u(z)}\mu_1(z, -k)\,dA(z),$$
  which carries $\overline{\mu_1^\flat(z, k)}$ on the left and $\mu_1(z, -k)$ on the right, rather than $\mu_1^\flat(z, k)$ and $\overline{\mu_1(z, -k)}$. At first Born order ($\mu_1, \mu_1^\flat \approx 1$), $\mathcal{F}(\overline{u})(k) = \overline{\mathcal{F}(u)(-k)}$ holds unconditionally, whereas for general complex potentials $u \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ the two sides differ at cubic Born order by $\frac{2}{\pi}\int_{\mathbb{C}} \overline{w}[(\partial^{-1}\overline{w})(\overline{\partial}^{-1}w) - (\overline{\partial}^{-1}\overline{w})(\partial^{-1}w)]\,dA$ ($u = 2w$, $k = 0$). Note that the subsequent remark at line 235 ($u^\sharp(z) = \overline{u(z)}$ for the dual system Eq. (3.2)) holds directly because Eq. (3.2) replaces $\overline{r}$ by $r$ in Eq. (2.4).
- **Lean formalization**:
  - `directFourier_conj` (`Papers/arxiv_2511_20579/ScatteringMaps.lean`) proves the first-order identity $\mathcal{F}(\overline{u})(k) = \overline{\mathcal{F}(u)(-k)}$.
  - `directScatteringConjugate_wronskian_eq` and `directScatteringConjugate_integral_eq` (`Papers/arxiv_2511_20579/ScatteringMaps.lean`) prove the exact differential Wronskian and the resulting integral identity $\mathcal{R}(u^\flat; \overline{\mu_1^\flat})(k) = \mathcal{R}(\overline{u}; \mu_1(\cdot, -k))(k)$.
  - `errata_lemmaRmap_conj_counterexample` (`Papers/arxiv_2511_20579/ScatteringSymmetries.lean`) constructs a complex-valued smooth compactly supported Schwartz potential $w \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ for which the cubic Born discrepancy integral $\frac{2}{\pi}\int_{\mathbb{C}} \overline{w}[(\partial^{-1}\overline{w})(\overline{\partial}^{-1}w) - (\overline{\partial}^{-1}\overline{w})(\partial^{-1}w)]\,dA$ is strictly nonzero.
  - `dualScatteringSolution_iff_inverseScatteringSolution` (`Papers/arxiv_2511_20579/EvolutionEquation.lean`) proves the exact equivalence between Eq. (3.2) for $r$ and Eq. (2.4) for $\overline{r}$.

### 3. Fourier differentiation signs in Section 2 and integration domain in Section 4, Lemma 4.1

- **Section 2, linearized Fourier differentiation identities (`main.tex`, line 159)**: With $e_k(z) = e^{\overline{k}\overline{z} - kz}$ and $(\mathcal{F}_k u)(k) = \frac{1}{\pi}\int_{\mathbb{C}} e_k(z) u(z)\,dA(z)$ (Eq. (2.3)), integration by parts yields $\mathcal{F}_k(\partial u) = +k \mathcal{F}_k(u)$ and $\mathcal{F}_k(\overline{\partial} u) = -\overline{k}\mathcal{F}_k(u)$. Line 159 of `main.tex` prints the reversed signs $\mathcal{F}_k(\partial u) = -k \mathcal{F}_k(u)$ and $\mathcal{F}_k(\overline{\partial} u) = \overline{k}\mathcal{F}_k(u)$. In `Papers/arxiv_2511_20579/ScatteringMaps.lean`, `directFourier_wirtingerDeriv` and `directFourier_conjWirtingerDeriv` prove the true signs ($+k$ and $-\overline{k}$).
- **Section 4, Lemma 4.1, Eq. (4.2) (`main.tex`, line 456)**: The displayed equation Eq. (4.2) prints $\frac{1}{\pi}\int_{|k| \le R} k^n (\overline{\partial}_k g)(k)\,dA(k) = g_n$ with a stray cutoff $|k| \le R$, whereas the proof of Lemma 4.1 evaluates the full-plane integral $\frac{1}{\pi}\int_{\mathbb{C}} k^n (\overline{\partial}_k g)(k)\,dA(k) = g_n$ as the $R \to \infty$ limit of the disk integral. In `Papers/arxiv_2511_20579/MNVEvaluation.lean`, `lemma_g_expand` formalizes the full-plane integral matching the proof of Lemma 4.1 (and generalizes $C^\infty$ to $C^1$ and $n \ge 1$ to all $n \in \mathbb{N}$).

### 4. Minor typographical omissions in intermediate displays

- **Source locations**: `main.tex`, Section 4.1.1 (line 668, missing closing parenthesis in `\dbar^{-1}(u \diff (\ubar \dbar^{-1}(|u|^2))`; line 704, `\dbar^{1}` in place of `\dbar^{-1}`) and Appendix A.1, Eq. (A.7) (line 863, missing closing parenthesis in `\dbar^{-1}(u \diff (\ubar \dbar^{-1}(|u|^2)`).
- **Impact**: Purely typographical; the intended parenthesization and inverse operator $\overline{\partial}^{-1}$ are clear from context and are used in Eq. (4.13) and Eqs. (1.1)–(1.2).

## Source & Attribution

- **Title**: *The Modified Novikov-Veselov Equation and the Inverse Scattering Transform*
- **Author**: Peter A. Perry
- **Identifier & Version**: `arXiv:2511.20579v1` (`https://arxiv.org/abs/2511.20579`)
- **Copyright**: Copyright (c) 2025 Peter A. Perry
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2511.20579v1` into Lean 4. No endorsement by the original author is implied.
