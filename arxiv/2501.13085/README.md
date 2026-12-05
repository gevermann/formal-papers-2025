# Modified Patankar Semi-Lagrangian Scheme for Optimal Control of PDS (`arXiv:2501.13085v1`)

Lean 4 formalization of every analytical definition, dynamical systems theorem, Modified Patankar–Euler
integrator property, Modified Patankar Semi-Lagrangian (MPSL) discretization and convergence estimate,
and enzyme-reaction / epidemic case-study result in `Pezzella_Cacace_Oliviero.tex`
(`arXiv:2501.13085v1`, DOI [`10.1007/s10915-025-03167-7`](https://doi.org/10.1007/s10915-025-03167-7)).

## Formalization Notes

The notes below record mathematical adjustments and clarifications identified against the compiled
source preprint `Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`, 2025; published in *Journal of
Scientific Computing*, DOI
[`10.1007/s10915-025-03167-7`](https://doi.org/10.1007/s10915-025-03167-7), 2026), together with
compiling counterexamples on the underlying mathematical objects and repaired Lean 4 statements inside
`namespace Papers.arxiv_2501_13085`. All equation numbers below follow the compiled numbering of
`Pezzella_Cacace_Oliviero.tex` (`\thesection.\arabic{equation}` without per-section reset:
Eqs. (1.1)–(1.3), (2.4)–(2.17), (3.18)–(3.20), and (4.21)–(4.30)).

---

### 1. Theorem 2 (Positivity of CPDS) Omits Nonnegativity of Control Modulation $\mathcal{P}(\bm{a})$

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 2, Theorem 2, lines 270–292 (`arXiv:2501.13085v1`).
- **Note**: Theorem 2 assumes only $(A_1)$–$(A_4)$ on $P, D$, Lipschitz continuity of $P, D$,
  and $\mathcal{P}, \mathcal{D} \in C^0(A)$, without requiring nonnegativity of the off-diagonal
  production modulation entries $\mathcal{P}_{ij}(\bm{a}) \ge 0$ ($i \neq j$, $\bm{a} \in A$). The
  proof asserts at line 290 that when $y^{\varepsilon^*}_{i^*}(\tilde t) = 0$ and all components
  are nonnegative,
  $$F_{i^*}(\bm{y}^{\varepsilon^*}(\tilde t), \bm{\alpha}(\tilde t)) + \varepsilon^* = \varepsilon^* > 0.$$
  Using $(A_2)$ and $(A_4)$, the destruction term at $y_{i^*} = 0$ vanishes ($D_{i^* j} = P_{j i^*} = 0$),
  leaving $\sum_{j \neq i^*} P_{i^* j}(\bm{y}^{\varepsilon^*}(\tilde t)) \mathcal{P}_{i^* j}(\bm{\alpha}(\tilde t)) + \varepsilon^*$.
  When $\mathcal{P}_{i^* j}(\bm{a}) < 0$ is allowed, the production inflow term can be strictly
  negative and overcome $\varepsilon^* > 0$, violating positivity even for conservative transpose-balanced
  controls $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$.
- **Formal counterexample**: `PositivityConservativity.erratum_thm2_positivity_counterexample`
  (`Papers/arxiv_2501_13085/PositivityConservativity.lean`), with $N = 2$, $M = 1$, $A = \{0\}$,
  $P_{01}(x) = \min(\max(x_1, 0), 2)$, $D(x) = P(x)^\top$, and $\mathcal{P}(0) = \mathcal{D}(0) = -1_{2 \times 2}$:
  all hypotheses of Theorem 2 (including $1$-Lipschitz $P, D$, $(A_1)$–$(A_4)$, and trace balance)
  hold, yet starting from $\bm{y}^0 = (1, 2) > 0$ gives $\bm{y}(1) = (-1, 4)$ with $y_0(1) = -1 < 0$.
- **Formalized statement**: `PositivityConservativity.isPositiveCPDS_of_nonneg_modulation`, which
  adds the off-diagonal control-modulation nonnegativity hypothesis
  $\forall \bm{a} \in A, \forall i \neq j,\, 0 \le \mathcal{P}_{ij}(\bm{a})$ and proves positivity
  under `(A₁)–(A₄)`, Lipschitz $P, D$, compact $A$, and continuous $\mathcal{P}, \mathcal{D}$.

---

### 2. Theorem 3 (Conservativity of CPDS) and Eq. (1.2): The Hypercube $\Omega_0$ Is Not Positively Invariant When $N > 1$

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 1 Eq. (1.2) (lines 186–190) and Section 2, Theorem 3, lines 304–327
  (`arXiv:2501.13085v1`).
- **Note**: Eq. (1.2) defines the hypercube
  $$\Omega_0 = \{\bm{x} \in \mathbb{R}^N : \bm{0} \le \bm{x} \le \bm{e}^\top \bm{y}^0\},$$
  and Theorem 3 claims that $\Omega_0$ is a positively invariant set for the conservative CPDS.
  For $N > 1$, $\Omega_0 = [0, \bm{e}^\top \bm{y}^0]^N$ strictly contains the mass subsimplex
  $\Delta(\bm{y}^0) = \{\bm{x} \ge 0 : \bm{e}^\top \bm{x} \le \bm{e}^\top \bm{y}^0\}$, so a state
  $\bm{x}^0 \in \Omega_0 \setminus \Delta(\bm{y}^0)$ can have total mass $\bm{e}^\top \bm{x}^0 > \bm{e}^\top \bm{y}^0$
  up to $N (\bm{e}^\top \bm{y}^0)$. Conservativity preserves $\bm{e}^\top \bm{x}^0$, allowing mass
  to concentrate into one coordinate above $\bm{e}^\top \bm{y}^0$ and exit $\Omega_0$.
- **Formal counterexample**: `PositivityConservativity.erratum_thm3_omegaZeroBox_not_positivelyInvariant`
  (`Papers/arxiv_2501_13085/PositivityConservativity.lean`), with $N = 2$, $M = 1$,
  $\bm{y}^0 = (1, 0)$ ($\bm{e}^\top \bm{y}^0 = 1$), $P_{10}(x) = \min(\max(x_0, 0), 2)$,
  $D(x) = P(x)^\top$, $\mathcal{P} = \mathcal{D} \equiv 1_{2\times 2}$, and initial state
  $\bm{x}^0 = (1, 1) \in \Omega_0$: the unique trajectory $\bm{x}(t) = (e^{-t}, 2 - e^{-t})$ exits
  $\Omega_0$ at $x_1(t) = 2 - e^{-t} > 1$ for every $t > 0$.
- **Amended statements**:
  - `PositivityConservativity.cpds_mem_omegaZeroBox_of_trace_eq_zero`: trajectories starting at
    $\bm{y}^0 \ge \bm{0}$ remain in $\Omega_0$.
  - `PositivityConservativity.cpds_mem_invariantSubsimplex_of_trace_eq_zero` and
    `PositivityConservativity.cpds_mem_massSimplex_of_trace_eq_zero`: both the subsimplex
    $\{\bm{x} \ge \bm{0} : \bm{e}^\top \bm{x} \le \bm{e}^\top \bm{y}^0\}$ and the constant-mass
    simplex $\{\bm{x} \ge \bm{0} : \bm{e}^\top \bm{x} = \bm{e}^\top \bm{y}^0\}$ are genuinely
    positively invariant subsets of $\Omega_0$.

---

### 3. Section 3, Eq. (3.18): MPE Corner Exit on $\Omega_0$, Matrix Singularity Under Negative Modulation, and Transpose-Balance Hypothesis $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 3, Eq. (3.18) and accompanying domain discussion, lines 402–421 (`arXiv:2501.13085v1`).
- **Note**:
  1. Consistent with Section 2 above, taking the computational grid on the full hypercube
     $\Omega_0 = [0, \bm{e}^\top \bm{y}^0]^N$ does not keep the Modified Patankar–Euler (MPE)
     characteristic foot $(I - \Delta t\, M(\bm{x}_i, \bm{a}))^{-1} \bm{x}_i$ inside $\Omega_0$
     from corner/super-unit-mass nodes $\bm{x}_i \in \Omega_0$.
  2. Just as Theorem 2 requires $\mathcal{P}(\bm{a}) \ge 0$, invertibility and positive inverse
     of $I - \Delta t\, M(\bm{x}, \bm{a})$ require nonnegativity of the control-modulation matrices;
     under negative $\mathcal{P}(\bm{a})$, $I - \Delta t\, M(\bm{x}, \bm{a})$ need not be an
     M-matrix and can become singular.
  3. **Transpose-balance strengthening**: The MPE M-matrix column-balance identity
     $\sum_i (P(\bm{x}) \odot \mathcal{P}(\bm{a}))_{ij} = ((D(\bm{x}) \odot \mathcal{D}(\bm{a})) \bm{e})_j$
     used in `PatankarIntegrator.lean` is proved under the pointwise transpose-balance condition
     $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$ (noted at line 328 after Theorem 3 and
     satisfied by both Section 4 case studies), which is stronger than the trace-zero condition
     Eq. (2.10) of Theorem 3.
- **Formal counterexamples**:
  - `PatankarIntegrator.erratum_sec3_mpeFoot_omegaZeroBox_corner_exit`
    (`Papers/arxiv_2501_13085/PatankarIntegrator.lean`): with $N = 2$, $\bm{y}^0 = (1, 0)$, and
    corner box node $\bm{x}_i = (1, 1) \in \Omega_0$, every $\Delta t > 0$ produces
    $x_0^{\text{foot}} = 1 + \Delta t / (1 + \Delta t) > 1 = \bm{e}^\top \bm{y}^0$, exiting $\Omega_0$.
  - `PatankarIntegrator.erratum_sec3_mpeMatrix_singular_of_neg_modulation`
    (`Papers/arxiv_2501_13085/PatankarIntegrator.lean`): with $\mathcal{P} = \mathcal{D} \equiv -1_{2\times 2}$,
    $\bm{x} = (1, 1) > 0$, and $\Delta t = 1$, $\det(I - M(\bm{x}, 0)) = 0$.
- **Amended statements**: `PatankarIntegrator.isNonsingularMMatrix_one_sub_smul_cpdsPatankarMatrix`,
  `PatankarIntegrator.isUnit_one_sub_smul_cpdsPatankarMatrix`, and
  `PatankarIntegrator.cpdsMpeFoot_mem_invariantSubsimplex`, proving unconditional M-matrix
  nonsingularity, positivity, mass conservation, and positive invariance on the subsimplex
  $\{\bm{x} \ge \bm{0} : \bm{e}^\top \bm{x} \le \bm{e}^\top \bm{y}^0\} \subseteq \Omega_0$ under
  $\mathcal{P}(\bm{a}) \ge 0$ and $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$.

---

### 4. Theorem 5 and Eq. (3.19): Lipschitz Regularity on Costs $\ell, \varphi$, Transpose Balance $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$, and Invariant Subsimplex Domain

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 3, Theorem 5 and Eq. (3.19), lines 422–429 (`arXiv:2501.13085v1`).
- **Note**: Theorem 5 states the $O(\Delta t^{1/2} + \Delta x / \Delta t^{1/2})$
  convergence estimate assuming only the Section 2.1 standing hypothesis that $\ell$ and $\varphi$
  are bounded and uniformly continuous (and without assuming $\mathcal{P}(\bm{a}) \ge 0$). While
  boundedness and uniform continuity suffice for backward HJB viscosity well-posedness, the
  $O(\Delta t^{1/2} + \Delta x / \Delta t^{1/2})$ semi-Lagrangian error estimate adapted from
  Falcone and Giorgi requires global Lipschitz regularity on $\ell, \varphi$ over the computational
  domain. Furthermore, consistent with Notes 2 and 3 above, the unconditional convergence theorems in
  `PatankarConvergence.lean` strengthen the trace-zero condition Eq. (2.10) to entrywise
  nonnegativity $\mathcal{P}(\bm{a}) \ge 0$ and transpose balance
  $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$ on $A$, and work unconditionally on the
  positively invariant subsimplex `invariantSubsimplex y₀` (while
  `cpdsMPSL_multilinearBox_error_estimate` covers the full hypercube `omegaBox` under explicit
  box-invariance hypotheses).
- **Formal counterexample**: `PatankarConvergence.erratum_thm5_holder_terminal_breaks_sqrt_rate`
  (`Papers/arxiv_2501_13085/PatankarConvergence.lean`), exhibiting a Lipschitz CPDS on
  $N = 2$, $M = 1$, $A = \{0\}$ with $\mathcal{P} = \mathcal{D} \equiv 1$, $\ell \equiv 0$, and
  the bounded uniformly continuous $1/4$-Hölder terminal cost $\varphi(x) = \min(|x_0 - 1/2|, 1)^{1/4}$,
  for which every $C > 0$ fails the error bound along $\Delta t = 1/(4k)$ and $\Delta x = 1/(2k)$
  at the midpoint node $\bm{x}_{\mathrm{mid}} = (1/2, 1/2)$ with error $\ge \frac{2}{5} \Delta t^{1/4}$.
- **Amended statements**: `PatankarConvergence.cpdsMPSL_error_le_valueFunction`,
  `PatankarConvergence.cpdsMPSL_error_estimate`,
  `PatankarConvergence.cpdsMPSL_kuhnSimplex_error_estimate`, and
  `PatankarConvergence.cpdsMPSL_multilinearBox_error_estimate`, which explicitly include
  boundedness and Lipschitz bounds for $\ell$ and $\varphi$, $\mathcal{P}(\bm{a}) \ge 0$, and
  $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$ on $A$ over `invariantSubsimplex y₀` (or explicit
  box invariance on `omegaBox`).

---

### 5. Section 4.1, Eq. (4.23) and Eq. (4.26): Sign of $P_{2,1}(\bm{y}) = k_1 s (e_{\mathrm{tot}} - c)$ Outside $c \le e_{\mathrm{tot}}$ and Terminal-Cost Clamping

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 4.1, Eq. (4.23) (lines 548–555) and Eq. (4.26) (lines 639–650) (`arXiv:2501.13085v1`).
- **Note**:
  1. Section 4.1 states that the 3-species matrix
     $$P(\bm{y}) = \begin{pmatrix} 0 & k_{-1} c & 0 \\ k_1 s (e_{\mathrm{tot}} - c) & 0 & 0 \\ 0 & k_2 c & 0 \end{pmatrix} = D^\top(\bm{y})$$
     satisfies $(A_1)$–$(A_4)$ on $\mathbb{R}_{0^+}^3$. Because the free enzyme concentration
     satisfies $e = e_{\mathrm{tot}} - c$, $P_{2,1}(\bm{y})$ is nonnegative on the physical strip
     $\{\bm{y} \in \mathbb{R}_{0^+}^3 : c \le e_{\mathrm{tot}}\}$, not on the full nonnegative
     orthant $\mathbb{R}_{0^+}^3$ when $c > e_{\mathrm{tot}}$ (and $P$ is quadratic rather than
     globally Lipschitz on $\mathbb{R}^3$).
  2. **Cost clamping**: The quadratic terminal cost $w_2 (1 - p)^2$ in Eq. (4.26) is unbounded on
     $\mathbb{R}^3$. To satisfy Section 2.1's global boundedness and uniform continuity hypotheses
     and Theorem 5's global Lipschitz hypothesis, `EnzymeReaction.enzymeTerminalCost` clamps $p$ to
     $[0, 1]$, i.e., $w_2 (1 - \operatorname{clamp}_{[0,1]}(p))^2$. On every physical trajectory
     with $\bm{e}^\top \bm{y}^0 \le 1$ (including Table 1's $\bm{y}^0 = (0.7, 0, 0)^\top$),
     `enzymeTerminalCost_of_mem_invariantSubsimplex` and `enzymeBolzaObjective_eq_unclamped` prove
     exact identity with the unclamped cost $w_2 (1 - p(t_f))^2$.
- **Formal counterexample**: `EnzymeReaction.erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant`
  (`Papers/arxiv_2501_13085/EnzymeReaction.lean`): for any $k_1 > 0$ and $e_{\mathrm{tot}} \ge 0$
  (including Table 1's $k_1 = 0.04$, $e_{\mathrm{tot}} = 0.3$), $\bm{y} = (1, e_{\mathrm{tot}} + 1, 0) \in \mathbb{R}_{0^+}^3$
  gives $P_{2,1}(\bm{y}) = -k_1 < 0$.
- **Amended statements**: `EnzymeReaction.isPDSRateSystem_michaelisMentenP`,
  `EnzymeReaction.lipschitzWith_michaelisMentenP`,
  `EnzymeReaction.michaelisMenten_complex_mem_Icc_and_solves_raw`, and
  `EnzymeReaction.enzymeBolzaObjective_eq_unclamped`, clamping $s$ to $[0, M]$ and $c$ to
  $[0, e_{\mathrm{tot}}]$ to obtain a globally Lipschitz `IsPDSRateSystem` whose controlled
  trajectories and Bolza objective agree identically with the unclamped raw equations whenever
  $c_0 \le e_{\mathrm{tot}}$ and $s_0 + c_0 + p_0 \le 1 \le M$.

---

### 6. Section 4.2, Eq. (4.29), Eq. (4.30), and Table 3: Control-Modulation Entries, Non-Lipschitz $\sigma = 0.5$ Incidence, and Cost Clamping

- **Source location**: `Pezzella_Cacace_Oliviero.tex`,
  Section 4.2, lines 806–809, Eq. (4.29) (lines 799–805), Eq. (4.30) (lines 822–827), and
  Table 3 (lines 832–845) (`arXiv:2501.13085v1`).
- **Discrepancies and modeling adjustments**:
  1. **Control-modulation sparsity prose (lines 806–809)**: The prose asserts that
     $\mathcal{P}(u) = \mathcal{D}^\top(u) \in \mathbb{R}^{4 \times 4}$ has "all zero components
     except for $\mathcal{P}_{21}(u) = 1 - u = \mathcal{D}_{12}(u)$". Literally zeroing the remaining
     entries $\mathcal{P}_{13}, \mathcal{P}_{32}, \mathcal{P}_{42}$ deletes the immunity-loss
     ($\varepsilon r$), recovery ($\gamma i$), and mortality ($\delta i$) terms from
     `(P ⊙ P_c - D ⊙ D_c) e`, giving $r'(t) = 0$ and $d'(t) = 0$ rather than Eq. (4.29); the true
     modulation matrices matching Eq. (4.29) have $1$ in entries $(1,3)$, $(3,2)$, and $(4,2)$
     (1-based).
  2. **Non-Lipschitz psychological incidence for $\sigma = 0.5$ (Table 3)**: Table 3 sets
     $\kappa = 0.32$, $\varrho = 1$, $\sigma = 0.5$ in $g(i) = \kappa i^\varrho (1 - i)^\sigma$.
     Because $(1 - i)^{1/2}$ has vertical tangent at $i = 1$, $g$ is $1/2$-Hölder continuous on
     $[0, 1]$ rather than Lipschitz on $[0, 1]$ (or $\mathbb{R}$), so the global Lipschitz hypothesis
     of Theorems 1 and 5 only applies along physical trajectories bounded away from $i = 1$ (e.g.
     $d(t) \ge d_0 > 0 \implies i(t) \le 1 - d_0$, since $d'(t) = \delta i(t) \ge 0$).
  3. **Cost clamping**: The linear state terms $w_2 i$ and $w_3 d$ in Eq. (4.30) are unbounded on
     $\mathbb{R}^4$. To satisfy Section 2.1's global boundedness hypothesis, `sirdRunningCost` and
     `sirdTerminalCost` clamp $i$ and $d$ to $[0, 1]$. Along every physical trajectory on the unit
     mass simplex (including Table 3's $\bm{y}^0 = (0.985, 0.007, 0.006, 0.002)^\top$),
     `sirdRunningCost_of_mem_Icc`, `sirdTerminalCost_of_mem_Icc`, and
     `sirdBolzaObjective_eq_unclamped` prove exact identity with the unclamped objective Eq. (4.30).
- **Formal counterexamples**:
  - `EpidemicSIRD.erratum_sec4_sird_literal_zero_Pc_drops_recovery_death`
    (`Papers/arxiv_2501_13085/EpidemicSIRD.lean`): proves literally zeroing off-$(2,1)$ entries gives
    $F_2 = 0$ and $F_3 = 0$, disagreeing with Eq. (4.29) whenever $\delta i \neq 0$.
  - `EpidemicSIRD.erratum_sec4_sird_sqrt_not_lipschitz_at_one`
    (`Papers/arxiv_2501_13085/EpidemicSIRD.lean`): proves `sirdIncidence κ ϱ (1 / 2)` is not
    Lipschitz on $[0, 1]$ for any $\kappa \neq 0$ and $\varrho \ge 1$.
- **Amended statements**: `EpidemicSIRD.sirdPc` and `EpidemicSIRD.cpdsField_sirdRaw_eq` establish the
  exact match with Eq. (4.29); `EpidemicSIRD.holderWith_half_sirdIncidence_sqrt` establishes
  $1/2$-Hölder continuity; and `EpidemicSIRD.lipschitzWith_sirdP_of_dMin_pos`,
  `EpidemicSIRD.sird_deceased_ge_and_solves_raw`, `EpidemicSIRD.sirdBolzaObjective_eq_unclamped`,
  `EpidemicSIRD.table3_sird_joint_satisfaction`, and `PatankarConvergence.table3_sird_mpsl_convergence`
  prove global Lipschitz well-posedness and exact equivalence with the raw SIRD ODE and objective for
  Table 3's initial state ($d_0 = 0.002 > 0$).

---

### Minor Source Formula Typos Handled Directly

The following typographical slips in `Pezzella_Cacace_Oliviero.tex` have unambiguous mathematical
definitions established nearby in the same section and are formalized cleanly without separate
counterexamples:
- **Algorithm 2 (lines 493–495)**: writes $M(\bm{x}_i, \bm{a}_k)$ and $\bm{x}_i$ in place of
  $M(\bm{y}^{*, n}, \hat{\bm{a}}_k)$ and $\bm{y}^{*, n}$ from the defining Eq. (3.20)
  (lines 445–447); formalized directly from Eq. (3.20) in
  `PatankarIntegrator.cpdsReconstructedTrajectory` and `PatankarIntegrator.cpdsReconstructedControl`.
- **Section 4.2 running cost display (line 813)**: writes $\int_{t_0}^{t_f}$ inside the definition of
  the integrand $\ell(u(t), i(t))$; formalized via the actual integrand $10^{-3} u^2 + i$ appearing in
  Eq. (4.30) (line 823) in `EpidemicSIRD.sirdRunningCost`.

## Source & Attribution

- **Title**: *Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of Production-Destruction Systems*
- **Author(s)**: Simone Cacace, Alessio Oliviero, Mario Pezzella
- **Copyright**: Copyright © 2025–2026 Simone Cacace, Alessio Oliviero, Mario Pezzella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13085v1 (`arXiv:2501.13085v1`, 2025); DOI: https://doi.org/10.1007/s10915-025-03167-7 (*Journal of Scientific Computing*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations across the seven paper modules under `namespace Papers.arxiv_2501_13085`, as well
as the supporting paper-independent modules in `PaperLib/`, are proved with zero `sorry`s and
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no
external `megatheorem`s or conjecture hypotheses. State spaces $\mathbb{R}^N$ and control spaces
$\mathbb{R}^M$ are modeled on `EuclideanSpace ℝ (Fin N)` and `EuclideanSpace ℝ (Fin M)`, using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for Carathéodory ODE well-posedness,
nonsingular M-matrices, Modified Patankar time integration, backward Hamilton–Jacobi–Bellman (HJB)
Crandall–Lions viscosity comparison and verification, and monotone quadratic semi-Lagrangian
interpolators.

Empirical `CUDA C++` / `C++` floating-point simulations, benchmark tables (Tables 2 and 4), and
simulation plots (Figures 2–5 and 7–10) in Section 4 are numerical software artifacts outside formal
proof scope; the mathematical model well-posedness, discrete MPE invariants, boundary-exit mechanism
(Section 4.2.1 / Figure 10), and MPSL convergence rates for both case studies are proved formally.
Six mathematical adjustments and clarifications for `Pezzella_Cacace_Oliviero.tex` are recorded with
compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Assumptions $(A_1)$–$(A_4)$, Eqs. (1.1)–(1.3), (2.4)–(2.9), Definitions 2.1–2.2, Theorem 1, Remark 2.1) | [`Papers/arxiv_2501_13085/ControlledPDS.lean`](Papers/arxiv_2501_13085/ControlledPDS.lean) | `IsPDSRateSystem`, `pdsField`, `cpdsField`, `IsPDSSolutionOn`, `IsCPDSSolutionOn`, `IsPositiveCPDS`, `IsConservativeCPDS`, `cpds_existsUnique_solution`, `pds_existsUnique_solution` |
| Sec. 2 (Theorem 2, Theorem 3, Eq. (2.10), invariant subsimplex) | [`Papers/arxiv_2501_13085/PositivityConservativity.lean`](Papers/arxiv_2501_13085/PositivityConservativity.lean) | `isPositiveCPDS_of_nonneg_modulation`, `isConservativeCPDS_of_transpose`, `cpds_mem_omegaZeroBox_of_trace_eq_zero`, `cpds_mem_invariantSubsimplex_of_trace_eq_zero`, `erratum_thm2_positivity_counterexample`, `erratum_thm3_omegaZeroBox_not_positivelyInvariant`, `cpds_michaelisMenten_nonvacuity_witness` |
| Sec. 2.1–2.2 (Eqs. (2.11)–(2.17), Theorem 4, HJB viscosity uniqueness & verification) | [`Papers/arxiv_2501_13085/DynamicProgramming.lean`](Papers/arxiv_2501_13085/DynamicProgramming.lean) | `cpdsCostFunctional`, `cpdsValueFunction`, `cpds_valueFunction_dpp`, `cpdsHamiltonian`, `isBackwardHJSolutionOn_cpdsValueFunction`, `eq_cpdsValueFunction_of_isBackwardHJSolutionOn`, `cpds_feedback_verification`, `cpds_nonsmooth_valueFunction_witness` |
| Sec. 3 (Eqs. (3.18), (3.20), Remark 3.2, Algorithms 1–2) | [`Papers/arxiv_2501_13085/PatankarIntegrator.lean`](Papers/arxiv_2501_13085/PatankarIntegrator.lean) | `cpdsPatankarMatrix`, `isNonsingularMMatrix_one_sub_smul_cpdsPatankarMatrix`, `cpdsMpeFoot`, `cpdsMpeFoot_mem_invariantSubsimplex`, `norm_cpdsMpeFoot_sub_euler_le`, `cpdsMPSLGrid`, `cpdsDiscreteMPSLGrid`, `cpdsReconstructedTrajectory`, `cpdsReconstructedControl`, `erratum_sec3_*`, `table1_enzyme_reconstructedTrajectory_invariants`, `table3_sird_reconstructedTrajectory_invariants` |
| Sec. 3–4 (Theorem 5, Eq. (3.19), Remark 3.1, Tables 1 & 3 convergence) | [`Papers/arxiv_2501_13085/PatankarConvergence.lean`](Papers/arxiv_2501_13085/PatankarConvergence.lean) | `cpdsMPSL_error_le_valueFunction`, `cpdsMPSL_error_estimate`, `cpdsMPSL_kuhnSimplex_error_estimate`, `cpdsMPSL_multilinearBox_error_estimate`, `erratum_thm5_holder_terminal_breaks_sqrt_rate`, `table1_enzyme_mpsl_convergence`, `table3_sird_mpsl_convergence` |
| Sec. 4.1 (Eqs. (4.21)–(4.26), Table 1) | [`Papers/arxiv_2501_13085/EnzymeReaction.lean`](Papers/arxiv_2501_13085/EnzymeReaction.lean) | `isMMFullSolutionOn_iff_isPDSSolutionOn_raw`, `michaelisMentenP`, `michaelisMenten_complex_mem_Icc_and_solves_raw`, `enzymeBolzaObjective_eq_unclamped`, `monotoneOn_enzymeValueFunction`, `table1_enzyme_joint_satisfaction`, `erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant` |
| Sec. 4.2 (Eqs. (4.27)–(4.30), Table 3, Sec. 4.2.1 / Figure 10) | [`Papers/arxiv_2501_13085/EpidemicSIRD.lean`](Papers/arxiv_2501_13085/EpidemicSIRD.lean) | `sirdIncidence`, `sirdRawP`, `sirdPc`, `sirdP`, `sird_deceased_ge_and_solves_raw`, `sirdBolzaObjective_eq_unclamped`, `table3_sird_joint_satisfaction`, `sird_mpeStep_mem_omegaZeroBox`, `sird_boundary_exit_euler_vs_mpe`, `erratum_sec4_sird_*` |
| Umbrella re-export | [`Papers/arxiv_2501_13085.lean`](Papers/arxiv_2501_13085/) | Imports and re-exports all seven submodules |

Supporting reusable library modules in `PaperLib/`:
- `PaperLib/NumericalAnalysis/TimeIntegration/Patankar.lean` — general positive/conservative PDS flux, modified Patankar matrix, nonsingular M-matrix step solver, and $O(\Delta t^2)$ consistency.
- `PaperLib/NumericalAnalysis/SemiLagrangian/MonotoneInterpolator.lean` — monotone quadratic-accurate spatial interpolators, barycentric Kuhn simplicial interpolation on `subsimplex`, and multilinear box interpolation on `omegaBox`.
- `PaperLib/NumericalAnalysis/SemiLagrangian/PatankarBellman.lean` — abstract backward semi-Lagrangian Bellman schemes, discrete DPP bounds, $O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ error estimate, and abstract MPSL grid.
- `PaperLib/Optimization/Control/BellmanHJB/{Basic,Comparison,Verification}.lean` — finite-horizon Bolza optimal control on `EuclideanSpace ℝ (Fin N)`, DPP, backward HJB Crandall–Lions viscosity solution and comparison/uniqueness, and smooth feedback verification.

## Verification

On the frozen commit, the formalization passes:
- `lake build` and the six supporting `PaperLib` modules
- `lake exe runLinter --no-build` on `Papers.arxiv_2501_13085` and the six `PaperLib` modules
- Scoped `lake exe module-system` and `lake exe axioms --module`
- Repository static option, hygiene, statement-judge, and FQN collision checks
