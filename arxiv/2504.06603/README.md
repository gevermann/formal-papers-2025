# Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation

Lean 4 formalization of Ajay Jasra and Abylay Zhumekenov, *Asymptotic Variance in the Central Limit
Theorem for Multilevel Markovian Stochastic Approximation* (`arXiv:2504.06603v2`, submitted
2025-04-09, updated 2025-04-10).

## Formalization Notes

Source: Ajay Jasra and Abylay Zhumekenov, *Asymptotic Variance in the Central Limit Theorem for
Multilevel Markovian Stochastic Approximation*, `arXiv:2504.06603v2` (2025-04-10),
`main.tex`.

### Item 1: $n = 0$ Summand in Lemma A.2 (`lem:pois_perturb`, `main.tex:927–950`, `1100–1153`)

#### Summary

Lemma A.2 (`lem:pois_perturb`, `main.tex:927–950`) states that under `(A1)(1)–(8)`, for each
$r \in (0, 1]$ there exists $C \in (0, \infty)$ such that for all
$(\theta, l, \varphi_{\theta, l}, \varphi_{\theta, l-1}) \in \Theta \times \mathbb{N} \times
\mathscr{L}_{V_{\theta, l-1}^r}^2$,
$$\max\left\{|\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}|_{V_{\theta, l}^r},\,
|K_{\theta, l}(\widehat{\varphi}_{\theta, l}) -
K_{\theta, l-1}(\widehat{\varphi}_{\theta, l-1})|_{V_{\theta, l}^r}\right\}
\le C\left(\left\{|\varphi_{\theta, l-1}|_{V_{\theta, l}^r} +
|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}\right\}\Delta_l^\beta +
|K_\theta(\varphi_{\theta, l} - \varphi_{\theta, l-1})|_{V_{\theta, l-1}^r}\right).$$

In the proof (`main.tex:1100–1153`), the third series
$T_3 = \sum_{n=0}^{\infty} \{K_{\theta, l-1}^n - \pi_{\theta, l-1}\}(\varphi_{\theta, l} -
\varphi_{\theta, l-1})$ is rewritten using
$\{K_{\theta, l-1}^n - \pi_{\theta, l-1}\}(\psi) =
\{K_{\theta, l-1}^{n-1} - \pi_{\theta, l-1}\}(K_{\theta, l-1}(\psi))$, which applies for $n \ge 1$.
For $n = 0$, the summand in $\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}$ is
$\{\mathrm{Id} - \pi_{\theta, l-1}\}(\varphi_{\theta, l} - \varphi_{\theta, l-1})$, which is of
order $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}$ without a
$\Delta_l^\beta$ factor unless $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}
= O(\Delta_l^\beta)$. (For the second component
$K_{\theta, l}(\widehat{\varphi}_{\theta, l}) - K_{\theta, l-1}(\widehat{\varphi}_{\theta, l-1})$,
the series begins at $n = 1$ and the bound holds as stated.)

#### Counterexample and Amended Statements

* **Compiling counterexample**: `Papers.arxiv_2504_06603.lemmaA2_counterexample` in
  `Papers/arxiv-2504.06603/Witnesses.lean` constructs a two-state model `vanishingSlopeModel`
  satisfying all assumptions `(A1)(1)–(14)` with $V_{\theta, l} \equiv 1$, $\beta = 1$, and
  $K_\theta = K_{\theta, l} = \pi_\theta = \pi_{\theta, l} = \mathrm{Uniform}(\{\mathrm{false},
  \mathrm{true}\})$. Taking $\varphi_{\theta, l}(\mathrm{false}) = 1$,
  $\varphi_{\theta, l}(\mathrm{true}) = -1$, and $\varphi_{\theta, l-1} \equiv 0$ gives
  $|\varphi_{\theta, l-1}| = 0$,
  $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}} = 1$, and
  $K_\theta(\varphi_{\theta, l} - \varphi_{\theta, l-1}) \equiv 0$, while
  $\widehat{\varphi}_{\theta, l} = \varphi_{\theta, l}$ and $\widehat{\varphi}_{\theta, l-1} = 0$,
  so $|\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}|_{V_{\theta, l}} = 1$ for
  every $l \ge 1$, exceeding $C \Delta_l^1 = C 2^{-l}$ for large $l$.
* **Amended statements**:
  1. `poissonSol_perturb_level_unconditional` (`Papers/arxiv-2504.06603/PoissonPerturbationLemmas.lean`)
     retains the explicit $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}$ term
     in the bound for $|\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}|$ while
     preserving the exact stated bound for
     $|K_{\theta, l}(\widehat{\varphi}_{\theta, l}) - K_{\theta, l-1}(\widehat{\varphi}_{\theta, l-1})|$.
  2. `poissonSol_perturb_level` (`Papers/arxiv-2504.06603/PoissonPerturbationLemmas.lean`) recovers the
     $O(((M_\varphi + \Delta_\varphi + 1)\Delta_l^\beta + K_{\mathrm{diff}})V_{\theta, l}^r)$ bound
     under the mild rate condition
     $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r} \le C_{\mathrm{diff}}
     \Delta_l^\beta$.

---

### Item 2: Uniform Derivative Non-Degeneracy and Level-Difference Rate in Theorem 4.1 (`theo:main`, `main.tex:687–792`)

#### Summary

Theorem 4.1 (`theo:main`, `main.tex:687–705`) states that under `(A1)(1)–(14)`, there exists
$C \in (0, \infty)$ independent of $(l, \theta_l^\star, \theta_{l-1}^\star)$ such that
$$\Sigma_{\boldsymbol{\theta}_l^\star, l} \le
C \left|\left(\frac{dh_l(\theta_l^\star)}{d\theta} +
\frac{dh_{l-1}(\theta_{l-1}^\star)}{d\theta}\right)^{-1}\right|
\max\{\pi_{\theta_l^\star, l}(V_{\theta_l^\star, l}),
\pi_{\theta_{l-1}^\star, l-1}(V_{\theta_{l-1}^\star, l-1})\}
\left(\Delta_l^\beta + |\theta_l^\star - \theta_{l-1}^\star|^\zeta +
\check{\pi}_{\boldsymbol{\theta}_l^\star, l}(\mathcal{D}^2)^{1/2}\right).$$

In the proof (`main.tex:749–789`):
1. For $T_3$ (`main.tex:749–780`), with $a = \frac{dh_l(\theta_l^\star)}{d\theta}$ and
   $b = \frac{dh_{l-1}(\theta_{l-1}^\star)}{d\theta}$, the algebraic difference is
   $(a + b)^{-1} - (2a)^{-1} = \frac{a - b}{(a + b)(2a)}$. Absorbing $|2a|^{-1}$ (and symmetrically
   $|2b|^{-1}$ in $T_2$) into a level-independent constant $C$ requires a uniform lower bound
   $\left|\frac{dh_l(\theta)}{d\theta}\right| \ge c_h > 0$ across levels $l$.
2. For $T_4$ (`main.tex:781–789`), Lemma A.5 (`lem:av`) applies Lemma A.2
   (`lem:pois_perturb`) to $\varphi_{\theta_l^\star, l} = H_{\theta_l^\star, l}$ and
   $\varphi_{\theta_l^\star, l-1} = H_{\theta_l^\star, l-1}$, which by Item 1 requires the
   level-difference rate
   $|H_{\theta, l} - H_{\theta, l-1}|_{V_{\theta, l-1}^{1/2}} \le C_H \Delta_l^\beta$
   (whereas `(A1)(8)` bounds $|K_\theta(H_{\theta, l} - H_{\theta, l-1})|_{V_{\theta, l-1}^r}$).

#### Counterexample and Amended Statements

* **Compiling counterexample**: `Papers.arxiv_2504_06603.theorem41_counterexample` in
  `Papers/arxiv-2504.06603/Witnesses.lean` evaluates `vanishingSlopeModel` (which satisfies all
  assumptions `(A1)(1)–(14)` with $\beta = \zeta = 1$, $H_l(\theta, x) = -2^{-l} \arctan \theta +
  s(x)$, unique roots $\theta_l^\star = 0$, negative derivatives
  $\frac{dh_l(0)}{d\theta} = -2^{-l} < 0$, and diagonal coupling
  $\check{\pi}_{(0, 0), l}(\mathcal{D}^2) = 0$) at $\theta_l^\star = \theta_{l-1}^\star = 0$.
  Here $a = -2^{-l}$, $b = -2^{1-l}$, and
  $$\Sigma_{(0, 0), l} = -\frac{1}{2a} - \frac{1}{2b} + \frac{2}{a + b} =
  2^{l-1} + 2^{l-2} - \frac{2}{3 \cdot 2^{-l}} = \frac{1}{12} \cdot 2^l \to +\infty,$$
  whereas the literal right-hand side of Theorem 4.1 evaluates to
  $C \cdot \frac{1}{3} 2^l \cdot 1 \cdot (2^{-l} + 0 + 0) = C / 3 = O(1)$.
* **Amended statements**:
  1. `asymptoticVariance_le_general` (`Papers/arxiv-2504.06603/MainTheorem.lean`) proves the
     unconditional bound under `(A1)(1)–(14)` alone, explicitly tracking
     $1 + |a|^{-1} + |b|^{-1}$ and
     $\Delta_H = |H_{\theta_l^\star, l} - H_{\theta_l^\star, l-1}|_{V_{\theta_l^\star, l-1}^{1/2}}$.
  2. `asymptoticVariance_le` (`Papers/arxiv-2504.06603/MainTheorem.lean`) proves the exact form of
     Theorem 4.1 when supplemented with uniform derivative non-degeneracy
     $\left|\frac{dh_l(\theta)}{d\theta}\right| \ge c_h > 0$ and the level-rate bound
     $|H_{\theta, l} - H_{\theta, l-1}|_{V_{\theta, l-1}^{1/2}} \le C_H \Delta_l^\beta$.

---

### Minor Typographical Note in `(A1)(10)` (`main.tex:631`)

In `(A1)(10)` (`main.tex:629–631`), the second integral is printed with an extra factor
$H(\theta', x)$ as
$\int_{\mathsf{X}} \left\{\frac{\partial H(\theta, x)}{\partial \theta}\pi_\theta(x) -
\frac{\partial H(\theta', x)}{\partial \theta'} H(\theta', x) \pi_{\theta'}(x)\right\} dx$,
whereas in the proof of Lemma A.4 (`main.tex:1199–1200`) it is used without $H(\theta', x)$ as
$T_3 = \int_{\mathsf{X}} \left\{\frac{\partial H(\theta, x)}{\partial \theta}\pi_\theta(x) -
\frac{\partial H(\theta', x)}{\partial \theta'} \pi_{\theta'}(x)\right\} dx$.
In `AssumptionsA1.dH_pi_holder` (`Papers/arxiv_2504_06603/Defs.lean`), the intended form matching
`main.tex:1199–1200` is formalized.

### Auxiliary Hypothesis and Scaling Adjustments

The Lean formalization makes explicit several regularity, boundary-level, and homogeneity
conditions that are implicit or omitted in the source text:

1. **Reverse Lyapunov bound (`hV_exact_le`)**: `(A1)(5)` states $V_{\theta, l}(x) \le C V_\theta(x)$
   (`V_level_le_V_exact`), whereas bounding $\pi_{\theta, l}(V_\theta)$ and $K_\theta(V_\theta^r)$
   in terms of $V_{\theta, l}$ (used in Lemmas A.2, A.4, A.5, A.6, Corollary A.1, and Theorem 4.1)
   also requires the reverse comparison $V_\theta(x) \le C_5 V_{\theta, l}(x)$.
2. **Parameter-uniform Lyapunov equivalence (`hV_theta`)**: Lemma A.3 (`poissonSol_holder_theta`),
   Lemmas A.5–A.6 (`coupled_Hhat_and_KHhat_bounds`), and Theorem 4.1 (`asymptoticVariance_le_general`,
   `asymptoticVariance_le`) include $V_{\theta, l}(x) \le C_V V_{\theta', l}(x)$ to compare the
   weights $V_{\theta, l}^r$ and $V_{\theta', l}^r$ across distinct parameters $\theta, \theta'$.
3. **Base-level ($l = 0$) convergence bounds (`hK0_conv`, `hpi_dH_zero`, `hdpi_H_zero`)**:
   `(A1)(6)`, `(A1)(8)`, and `(A1)(9)` are stated in `main.tex` for $l \in \mathbb{N}$ ($l \ge 1$).
   Since Lemma A.2, Lemmas A.5–A.6, and Theorem 4.1 at $l = 1$ access level $l - 1 = 0$, and Lemma A.4
   (`lem:2`) is stated for $l \in \mathbb{N}_0$ (used at $l - 1 = 0$ in Corollary A.1 for $l = 1$),
   the formalization includes the $l = 0$ cases `hK0_conv`, `hpi_dH_zero`, and `hdpi_H_zero`.
4. **Homogeneous $M_\varphi$ factor in Lemmas A.1 and A.3**: In Lemma A.1 (`main.tex:903`), the
   bound is written as $C(1 + |\varphi_{\theta, l}|_{\mathrm{Lip}})\mathcal{D}(x, y)$ (implicitly
   normalizing $|\varphi_{\theta, l}|_{V_{\theta, l}^r} \le 1$); `poissonSol_lipschitz_bound`
   proves the homogeneous bound $C(M_\varphi + L_\varphi)\mathcal{D}(x, y)$ for
   $|\varphi(u)| \le M_\varphi V_{\theta, l}(u)^r$. Similarly, Lemma A.3 (`main.tex:1165`) omits
   the $|\varphi_{\theta, l}|_{V_{\theta, l}^r}$ factor, which `poissonSol_holder_theta` restores
   as $C M_\varphi |\theta - \theta'|^\zeta V_{\theta, l}(x)^r$.
5. **Auxiliary metric, integrability, and measurability assumptions (`hD_symm`, `hD_sq_int`,
   `hmeas_dH`, `hint_dH_exact`, `hint_dpi_level`, `hint_dpi_exact`)**: Symmetry of the metric
   $\mathcal{D}$ (`hD_symm`) and $\check{\pi}$-integrability of $\mathcal{D}^2$ (`hD_sq_int`) are
   made explicit in Lemmas A.5–A.6 and Theorem 4.1. Measurability of
   $x \mapsto \partial_\theta H_l(\theta, x)$ and integrability of $\partial_\theta H(\theta, \cdot)$
   (w.r.t. $\pi_\theta$) and $\partial_\theta \pi_{\theta, l} H_l$, $\partial_\theta \pi_\theta H$
   (w.r.t. `refMeasure`), which are implicit in `main.tex`'s differentiation-under-the-integral
   remark, are made explicit in Lemma A.4, Corollary A.1, and Theorem 4.1.

## Source & Attribution

- **Title**: *Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation*
- **Author(s)**: Ajay Jasra, Abylay Zhumekenov
- **Copyright**: Copyright © 2025 Ajay Jasra, Abylay Zhumekenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06603v2 (`arXiv:2504.06603v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

All formalized definitions, lemmas, propositions, theorems, corollaries, and counterexamples are
proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero custom axioms.

- **Formalized results**:
  - **Section 2 (`sec:setting`)**: reprojected single-level and coupled multilevel
    Markovian stochastic approximation updates (`msaReprojStep`, `msaReprojTrajectory`,
    `coupledMsaReprojStep`, `coupledMsaReprojTrajectory`), telescoping root expansion
    (`thetaStar_telescoping`), Markovian kernel couplings (`IsKernelCoupling`,
    eqs. `eq:coup1`–`eq:coup2`), independent product coupling
    (`isKernelCoupling_parallelComp`), and marginal invariance (`invariant_fst_of_isKernelCoupling`,
    `invariant_snd_of_isKernelCoupling`).
  - **Section 3 (`sec:math`)**: weighted supremum and kernel norms (`weightedSupNorm`,
    `kernelWeightedNorm`), explicit Poisson equation series (`poissonSol`), coupled Central Limit
    Theorem asymptotic variance $\Sigma_{\boldsymbol{\theta}_l^\star, l}$
    (`asymptoticVariance`, eq. `eq:clt`), its algebraic decompositions
    (`asymptoticVariance_eq_T1_add_T2`, `T1_eq_T3_add_T4`), and standing assumptions
    `(A1)(1)–(14)` (`MultilevelMSAModel`, `AssumptionsA1`).
  - **Appendix A (`app:tech`)**:
    - Uniform $V^r$-geometric ergodicity (`uniform_rpow_geometric_ergodic`, eq. `eq:lem12`),
      Poisson equation series convergence (`summable_poissonSol`), Poisson equation identity
      (`poissonSol_sub_markovOpFun_eq`, eq. `eq:pois_eq`), and uniform $V_{\theta, l}^{1/2}$
      growth bounds (`abs_poissonSol_H_le`, eq. `eq:lem41`).
    - **Lemma A.1 (`lem:pois_cont`)**: `poissonSol_lipschitz_bound`.
    - **Lemma A.2 (`lem:pois_perturb`)**: `poissonSol_perturb_level_unconditional` and
      `poissonSol_perturb_level` (see `## Formalization Notes` Item 1).
    - **Lemma A.3 (`lem:pois_cont_theta`)**: `poissonSol_holder_theta`.
    - **Lemma A.4 (`lem:2`)**: `deriv_h_level_sub_deriv_h_le`.
    - **Corollary A.1 (`cor:1`)**: `deriv_h_level_sub_deriv_h_prev_le`.
    - **Lemma A.5 (`lem:av`)**: `coupled_poissonSol_sq_diff_le`.
    - **Lemma A.6 (`lem:av1`)**: `coupled_markovOpFun_poissonSol_sq_diff_le`.
  - **Section 4 (`sec:main`)**:
    - **Theorem 4.1 (`theo:main`)**: `asymptoticVariance_le_general` (unconditional) and
      `asymptoticVariance_le` (exact paper bound under uniform derivative non-degeneracy and
      level-rate conditions; see `## Formalization Notes` Item 2).
    - **Section 4.2 (MLMC complexity implications)**: `asymptoticVariance_rate_bound`
      ($\Sigma_{\boldsymbol{\theta}_l^\star, l} = O(\Delta_l^{\min\{\alpha\zeta, \beta\}})$),
      `multilevel_msa_complexity_subcritical` ($O(\varepsilon^{-2})$ cost for
      $\min\{\alpha\zeta, \beta\} > \kappa$), and `multilevel_msa_complexity_critical`
      ($O(\varepsilon^{-2} (\log \varepsilon)^2)$ cost for $\min\{\alpha\zeta, \beta\} = \kappa$).
  - **Non-vacuity and sharpness (`Witnesses.lean`)**: `uniformSlopeModel_joint_nonvacuous`
    (jointly inhabiting `(A1)(1)–(14)` and all Theorem 4.1 hypotheses) together with compiling
    counterexamples `lemmaA2_counterexample` and `theorem41_counterexample` documented in
    `## Formalization Notes`.
- **Scope boundaries**:
  - As in Section 3.2 of the paper, Fort's (2015) Central Limit Theorem convergence in distribution
    (eq. `eq:clt`) is taken as the defining expression `asymptoticVariance` analyzed in Section 4.
  - In Section 4.2, the bias and coupling decay rates
    $|\theta_l^\star - \theta_{l-1}^\star|^\zeta = O(\Delta_l^{\alpha\zeta})$ and
    $\check{\pi}_{\boldsymbol{\theta}_l^\star, l}(\mathcal{D}^2) = O(\Delta_l^{2\beta})$ are
    modeled as explicit hypotheses on the asymptotic variance rate theorem
    `asymptoticVariance_rate_bound`, matching the paper's discussion.

## Module Architecture

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2504.06603.lean` | Umbrella export | Public re-exports of all modules below |
| `Papers/arxiv_2504_06603/Defs.lean` | Sections 2–3 (`sec:setting`, `sec:math`, `ass:1`) | `IsStepSizeSeq`, `msaReprojTrajectory`, `IsKernelCoupling`, `weightedSupNorm`, `kernelWeightedNorm`, `poissonSol`, `asymptoticVariance`, `MultilevelMSAModel`, `AssumptionsA1` |
| `Papers/arxiv_2504_06603/PoissonStability.lean` | Appendix A (eqs. `eq:pois_eq`, `eq:lem12`, `eq:lem41`, Lemma A.1) | `uniform_rpow_geometric_ergodic`, `poissonSol_sub_markovOpFun_eq`, `abs_poissonSol_H_le`, `poissonSol_lipschitz_bound` |
| `Papers/arxiv_2504_06603/PoissonPerturbation.lean` | Appendix A (eqs. `eq:lem11`–`eq:lem15`) | `perturbConst`, `poissonSol_perturb_general` |
| `Papers/arxiv-2504.06603/PoissonPerturbationLemmas.lean` | Appendix A, Lemmas A.2 & A.3 | `poissonSol_perturb_level_unconditional`, `poissonSol_perturb_level`, `poissonSol_holder_theta` |
| `Papers/arxiv-2504.06603/CoupledCrossBound.lean` | Section 3.1 & Appendix A | `piCoupled_fst_eq`, `piCoupled_snd_eq`, `coupled_cross_sq_diff_bound` |
| `Papers/arxiv-2504.06603/CoupledVariance.lean` | Appendix A, Lemmas A.5 & A.6 | `coupled_Hhat_and_KHhat_bounds`, `coupled_poissonSol_sq_diff_le`, `coupled_markovOpFun_poissonSol_sq_diff_le` |
| `Papers/arxiv-2504.06603/MainTheorem.lean` | Appendix A (Lemma A.4, Corollary A.1) & Section 4 (Theorem 4.1, Section 4.2) | `deriv_h_level_sub_deriv_h_le`, `deriv_h_level_sub_deriv_h_prev_le`, `asymptoticVariance_le_general`, `asymptoticVariance_le`, `asymptoticVariance_rate_bound`, `multilevel_msa_complexity_subcritical`, `multilevel_msa_complexity_critical` |
| `Papers/arxiv-2504.06603/Witnesses.lean` | Section 3.3, Section 4.1, Appendix A | `uniformSlopeModel`, `uniformSlopeModel_assumptionsA1`, `uniformSlopeModel_joint_nonvacuous`, `vanishingSlopeModel`, `lemmaA2_counterexample`, `theorem41_counterexample` |
