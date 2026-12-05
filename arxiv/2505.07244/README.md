# Formalization of *The Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property* (`arXiv:2505.07244v2`)

## Source & Attribution

- **Title**: *The Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property*
- **Author(s)**: Christian Kuehn, Sara-Viola Kuntz
- **Copyright**: Copyright © 2025 Christian Kuehn, Sara-Viola Kuntz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07244 (`arXiv:2505.07244v2`, June 6, 2025); arXiv `math.DS` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

This directory formalizes the mathematical definitions, examples, lemmas, propositions, theorems,
and corollaries across Sections 2–5 of `arXiv:2505.07244v2`. Every result in this formalization is
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms or imported megatheorems.

The paper investigates how the dimensionless **memory capacity** $K \tau$—the product of the spatial
Lipschitz constant $K$ of the delay vector field and the maximal time delay $\tau \in [0, T]$—governs
the transition between neural ODE-like topological obstructions and universal function
representation in non-augmented neural delay differential equations (neural DDEs):

1. **Large memory capacity ($K \tau \ge 2(1 + K_\Psi / (w \tilde{w}))$)**: non-augmented neural DDEs
   with hidden dimension $m = \max\{n, q\}$ enjoy the **universal embedding property** (and hence
   universal approximation) for globally Lipschitz maps in $C^0(\mathcal{X}, \mathbb{R}^q)$ (for
   $k = 0$) or $C^k_b(\mathcal{X}, \mathbb{R}^q)$ (for $k \ge 1$) unconditionally for every
   $\tau \in (0, T]$ and every open $\mathcal{X} \subset \mathbb{R}^n$ (`thm_universal_embedding`,
   `thm_universal_embedding_c0`, `rem_universal2`, `nddeNonAug_subset_nddeAug`), whereas augmented
   neural DDEs with $m \ge n + q$ achieve universal embedding independently of $\tau \in [0, T]$
   whenever $K T \ge K_\Psi / (w \tilde{w})$ (`thm_universal_augmented`).
2. **Small memory capacity ($\tau \in [0, \tau_0(K)]$ with $K \tau_0(K) e < 1$)**: small-delay
   neural DDEs with hidden dimension $1 \le m \le n$ cannot $\varepsilon$-approximate maps
   possessing a nondegenerate local minimum or maximum of radius $r_0 > \sqrt{2 \varepsilon}$
   (`thm_no_approximation`), and the full Definition 2.7 general and parameterized non-augmented
   classes ($1 \le m \le \max\{n, q\}$) fail the universal approximation property on nonempty open
   subsets $\mathcal{X} \subset \mathbb{R}^n$ ($n, q \ge 1$) with respect to
   $C^j(\mathcal{X}, \mathbb{R}^q)$ for all $j \ge 0$ (`cor_no_approximation`, `thm_tau0`). In
   particular, non-augmented neural ODEs ($\tau = 0$) fail universal approximation for every
   $K > 0$ (`cor_neural_ode_no_universal_approximation`), and the parameter regions
   $A_{\mathrm{UE}}$ and $A_{\mathrm{nUA}}$ are disjoint (`disjoint_paramRegionUE_paramRegionNoUA`).

Several minor statement discrepancies uncovered during formalization (such as the Grönwall factor
in the parameterized approximation transfer, bounded-derivative conditions for $k \ge 1$, the
dimension condition $m \le n$ in Theorem 5.4 when $q > n$, and $C^1$ vs. $C^2$
regularity of $\overline{I}$ under $K \tau e < 1$) are recorded together with Lean counterexamples
and repaired theorems under `## Formalization Notes` below. Graphical schematic figures in the
source manuscript are purely illustrative and require no separate formalization beyond the
analytical theorems they depict.

## Formalization Notes

This section documents minor statement discrepancies identified while formalizing
`arXiv:2505.07244v2`, together with the corresponding Lean 4 theorems and illustrative
counterexamples.

1. **Spatial Lipschitz hypothesis and Grönwall factor in parameterized neural DDE approximation (Theorem 3.4(b))**
   - *Source text*: compares $y(t)$ and $y_\theta(t)$ by writing
     $\|F(t, y_t) - f_{\mathrm{DDE}}(y_t, \theta(t))\|_\infty < \delta$ in the integral difference
     in the proof of Theorem 3.4(b), rather than $f_{\mathrm{DDE}}((y_\theta)_t, \theta(t))$,
     omitting a spatial Lipschitz bound on $F$ (or $f_{\mathrm{DDE}}$) and the resulting Grönwall
     factor $e^{L T}$.
   - *Formalization note*: without a spatial Lipschitz constant $L$, two smooth autonomous vector
     fields on $\mathbb{R}^2$ within $\delta$ of one another can produce arbitrarily large trajectory
     separation at $T = 1$ (`Papers.arxiv_2505_07244.ex_dde_general_parameterized_b_nonlipschitz_divergence`).
     Moreover, for $k \ge 1$, $C^{0,k}_b$ regularity of $F$ implies that every map in
     $\mathrm{NDDE}^k_\tau(\mathbb{R}^n, \mathbb{R}^q)$ has uniformly bounded first derivative on
     $\mathbb{R}^n$ (`Papers.arxiv_2505_07244.ndde_exists_uniform_fderiv_bound`), so universal
     approximation on $\mathcal{X} = \mathbb{R}^n$ cannot hold with respect to unrestricted
     $C^j(\mathbb{R}^n, \mathbb{R}^q)$ (`Papers.arxiv_2505_07244.not_hasUniversalApproximationOn_nddeClass_ck_univ`).
     Under an $L$-Lipschitz bound in the history variable, the quantitative Grönwall transfer with
     perturbation tolerance $\delta$ preserving $\Omega_y$ is proved in both coupled
     (`Papers.arxiv_2505_07244.thm_dde_general_parameterized_b`) and decoupled
     universal-approximation (`Papers.arxiv_2505_07244.thm_dde_general_parameterized_b_of_hasUniversalApproximationOn`)
     forms, with an explicit non-vacuity witness (`Papers.arxiv_2505_07244.exists_thm_dde_general_parameterized_b_witness`).

2. **Bounded derivatives for $k \ge 1$ in full-delay $\tau = T$ universal embedding (Theorem 3.7)**
   - *Source text*: states that basic neural DDEs with $\tau = T$ universally embed all of
     $C^k(\mathcal{X}, \mathbb{R}^n)$ for every $k \in \mathbb{N}_0 \cup \{\infty\}$.
   - *Formalization note*: for $k = 0$, the theorem holds unconditionally on any open set
     $\mathcal{X} \subset \mathbb{R}^n$ (`Papers.arxiv_2505_07244.thm_universal_zhu_c0`). For
     $k \ge 1$, Definition 2.7 requires $F \in C^{0,k}_b(\Omega_t \times \Omega_y, \mathbb{R}^n)$
     (uniformly bounded spatial derivatives up to order $k$), so targets with unbounded derivatives
     such as $\Psi(x) = x^2$ on $\mathbb{R}$ cannot be embedded
     (`Papers.arxiv_2505_07244.ex_universal_zhu_sq_counterexample`), whereas every
     $\Psi \in C^k_b(\mathcal{X}, \mathbb{R}^n)$ embeds cleanly
     (`Papers.arxiv_2505_07244.thm_universal_zhu_cb`).

3. **Trajectory invariant domain $\Omega_y$ in the proof of universal embedding (Theorem 3.9)**
   - *Source text*: chooses $\Omega_y = \{u \in \mathcal{C} : (\frac{1}{w}\mathrm{Id}_{n,m} u)(s)
     \in \mathcal{X} \text{ for all } s \in [-\tau, 0]\}$ with a ramp active on $[0, \tau]$.
   - *Formalization note*: on $[0, \tau]$, the state moves away from $\lambda(x)$ toward a scaled
     output vector and need not remain inside $\mathcal{X}$; for example, when $\mathcal{X} = (1, 2)$
     and $\Psi \equiv 0$, the trajectory reaches $0 \notin (1, 2)$ at $t = \tau$
     (`Papers.arxiv_2505_07244.ex_universal_embedding_paper_domain_counterexample`).
     Shifting the ramp prefactor to $[T - \tau, T]$ (`shiftedRampPrefactor`, `shiftedRampIntegral`)
     with the open preimage domain $\Omega_y = \{u \in \mathcal{C} :
     \frac{1}{w}\mathrm{Id}_{n,m}(u(-\tau)) \in \mathcal{X}\}$ keeps $y(t - \tau) = \lambda(x)$
     for every $t \in [0, T]$ and proves Theorem 3.9 and its accompanying remark (`rem_universal2`)
     unconditionally as stated for all $k \in \mathbb{N} \cup \{\infty\}$, all $\tau \in (0, T]$,
     and every open $\mathcal{X} \subset \mathbb{R}^n$
     (`Papers.arxiv_2505_07244.thm_universal_embedding`,
     `Papers.arxiv_2505_07244.rem_universal2`).

4. **Hidden-dimension bound $m \le n$ vs. $m \le \max\{n, q\}$ when $q > n$ (Theorem 5.4)**
   - *Source text*: Definition 2.7 defines non-augmented neural DDEs by
     $1 \le m \le \max\{n, q\}$, while the proof setup and Step 2 of the proof of Theorem 5.4
     assume $m \le n$.
   - *Formalization note*: when $q > n$, $m = \max\{n, q\} = q > n$ allows genuine state
     augmentation relative to the input dimension $n$. Specifically, for $(n, q, m) = (1, 2, 2)$,
     the smooth target $\Psi(x) = (\sin(x_1)^2, 0)$ has a nondegenerate local minimum at $0$ yet is
     embedded with zero error by a globally $(1/T)$-Lipschitz smooth neural DDE for every
     $\tau \in [0, T]$, including $\tau = 0$
     (`Papers.arxiv_2505_07244.ex_no_approximation_q_gt_n_counterexample`). Accordingly,
     `Papers.arxiv_2505_07244.thm_no_approximation` holds sharply for the class
     `NDDENonAugLipBoundedLeN` ($1 \le m \le n$, coinciding with `NDDENonAugLipBounded` whenever
     $q \le n$). In contrast, `Papers.arxiv_2505_07244.cor_no_approximation`,
     `Papers.arxiv_2505_07244.thm_tau0`, and
     `Papers.arxiv_2505_07244.cor_neural_ode_no_universal_approximation` hold for the full
     Definition 2.7 general and parameterized non-augmented classes `NDDENonAugLipBounded` and
     `NDDEParamNonAugLipBounded` ($1 \le m \le \max\{n, q\}$) for all $n, q \ge 1$ (via
     `thm_no_approximation` when $q \le n$, and via the uniform global Lipschitz constant
     $\max(\tilde{w}, 0) e^{K T} \max(w, 0)$ when $q > n$), with an unconditional joint witness in
     `Papers.arxiv_2505_07244.exists_morse_and_smallDelay_ndde_witness`.

5. **Uniformity of $\tau_0(K)$ and conditioning in Lemma 5.6(b)**
   - *Source text*: Lemma 5.6(b) claims a single radius $r_1 > 0$ such that
     $K_{r_1}(\lambda(p)) \subset \mathcal{K}_1$ for all full-rank matrices $W$ with
     $\|W\|_\infty \le w$, and Section 5.5 constructs $\tau_0$ from thresholds $\tau_1, \tau_2,
     \tau_3$ depending on $(r_1, w, \tilde{w}, b, A, \Psi, r_0, \varepsilon)$ while Theorem 5.4 and
     Theorem 3.13 state $\tau_0 \in C^0((0, \infty), [0, T])$ as a function of $K$ alone.
   - *Formalization note*: across $W_\eta = \eta I_1$ ($0 < \eta \le 1$), $\lambda_\eta([-1, 1]) =
     [-\eta, \eta]$ shrinks to $\{0\}$ as $\eta \to 0^+$, so $r_1 > 0$ is not uniform without a
     bound on $\|W^{-1}\|_\infty$
     (`Papers.arxiv_2505_07244.ex_initial_behavior_b_not_uniform_without_inv_bound`), whereas it
     is uniform under $\|W^{-1}\|_\infty \le w_{\mathrm{inv}}$
     (`Papers.arxiv_2505_07244.lem_initial_behavior_b_uniform`). Furthermore, by proving global
     injectivity of the variational Fréchet derivative $DH(y_1)$ via the constant-history attraction
     bound (`Papers.arxiv_2505_07244.fderiv_mapH_injective_of_le_noApproxDelayBound`), we obtain
     the explicit closed-form threshold $\tau_0(K) = \min(\max(T, 0), \frac{1}{4 K e})$ depending
     solely on $T$ and $K$ and valid on the closed interval $[0, \tau_0(K)]$, while also formalizing
     the full topological band-separation argument in `InitialBehavior`, `HypersurfaceSeparation`,
     `LevelSetSeparation`, and `Papers.arxiv_2505_07244.lem_step6_step7_band_contradiction`.

6. **Short-time horizon bound and norm conventions in Lemma 5.7**
   - *Source text*: bounds $e^{K t} \le e^{K T}$ for $t \in [0, t^*]$ ($t^* = \beta \tau$) without
     stating $\beta \tau \le T$, and moves between $\ell^\infty$ norm estimates and Euclidean balls
     $K_r$.
   - *Formalization note*: `Papers.arxiv_2505_07244.lem_map_G` makes $\beta \tau \le T$ explicit
     and provides both the $\ell^\infty$ closed-ball inclusions and the Euclidean ball inclusions
     with the $\sqrt{m}$ norm-comparison factor.

7. **Global $C^1$ regularity of the special-solution map $\overline{I}$ and failure of $C^2$ under $K \tau e < 1$ (Lemma 5.9)**
   - *Source text*: deduces $C^k$ regularity of $\overline{I}(y_2) = \bar{y}(t^*, y_2)(T)$ directly
     from smooth dependence of the DDE flow on initial histories under $K \tau e < 1$.
   - *Formalization note*: $\overline{I}$ composes the DDE flow with the inertial-manifold chart
     $y_2 \mapsto [\bar{y}(t^*, y_2)]_{t^*}$; under $K \tau e < 1$ alone, fiber contraction yields
     global $C^1$ regularity with everywhere-invertible Fréchet derivative
     (`Papers.arxiv_2505_07244.lem_diffeomorphisms`), which suffices for all topological separation
     steps. Higher-order $C^2$ regularity genuinely fails under $K \tau e < 1$ alone, as proven by
     the explicit 2D resonant $C^2_b$ counterexample
     `Papers.arxiv_2505_07244.ex_lem_diffeomorphisms_not_c2_under_small_delay`.

8. **Low-dimensional ($n = 1$) topology and readout row norm in Section 5.4 (Lemmas 5.12, 5.13, and 5.15)**
   - *Source text*: invokes the Jordan–Brouwer separation theorem assuming connected $\partial
     \mathcal{K}_1$ and unbounded level sets $\mathcal{H}_\gamma$ (which fail for $m = 1$:
     `Papers.arxiv_2505_07244.khypersurface_counterexample_dim_one`,
     `Papers.arxiv_2505_07244.separatingHypersurface_bounded_dim_one`), and normalizes readout
     perturbation bounds without the row sum $\sum_j |\widetilde{W}_{i,j}|$.
   - *Formalization note*: `HypersurfaceSeparation.lean` and `LevelSetSeparation.lean` prove the
     full Jordan–Brouwer separation theorem (`jordan_brouwer_orientable_hypersurface`) and establish
     connected-component and frontier-intersection separation properties uniformly for all $m \ge 1$
     while carrying the exact readout row norm $\sum_j |\widetilde{W}_{i,j}|$ throughout
     (`Papers.arxiv_2505_07244.lem_step6_step7_band_contradiction`).

## Module Overview

### Foundational Retarded DDE Library (`PaperLib/Analysis/ODE/`)

- `PaperLib.Analysis.ODE.RetardedWellPosedness`: Banach-space retarded functional differential
  equations $y'(t) = F(t, y_t)$ on $C([-\tau, 0], E)$, integral formulation, Picard–Lindelöf local
  existence and uniqueness under compact-set Lipschitz hypotheses, global solutions under linear
  growth, and Driver's delay-exponential bounds.
- `PaperLib.Analysis.ODE.RetardedSmoothDependence`: $C^{0,k}_b(\Omega, E)$ regularity class,
  parameter-dependent contraction mapping theorem, $C^k$ smooth dependence of retarded DDE
  trajectories on initial histories, variational linear DDE characterization of Fréchet
  derivatives, and smooth time-clamped vector-field extensions.
- `PaperLib.Analysis.ODE.SmallDelayInertial`: real Lambert $W$ branches $W_0$ and $W_{-1}$,
  characteristic root $\lambda_1 = W_0(-K \tau) / \tau$ in the small-delay regime $K \tau e < 1$,
  Ryabov–Driver existence and uniqueness of global special solutions, and invariant ODE generation
  on the finite-dimensional inertial manifold.
- `PaperLib.Analysis.ODE.SmallDelayAttraction`: exponential attraction of general solutions to
  special solutions at rate $O(e^{-t/\tau})$, $C^1$ smoothness and global diffeomorphism property of
  the special-solution flow, explicit linear pure-delay formulas, and constant-history variational
  contraction bounds.

### Paper Formalization (`Papers/arxiv_2505_07244/`)

| Module | Sections | Principal Contents |
| :--- | :--- | :--- |
| `Discretization.lean` | §2.1 | DenseResNet recursion, Euler discretization of differential-difference neural DDEs (`denseResNetLayer_eq_eulerDDESeq`, `denseResNetMap_eq_eulerDDESeq`, `denseResNetLayer_subparam_eq_eulerDDESeq`) |
| `DelayFunctions.lean` | §2.1 | Smooth bump transition functions, delay schedules of types A/B/C (`delayA`, `delayB`, `delayC`), and the three-delay DenseResNet example (`example23Delays`, `denseResNetLayer_example23_eq_eulerDDESeq`) |
| `Architecture.lean` | §2.2, §3.1, §4.1–4.5 | Weight spaces $\mathbb{V}, \mathbb{V}^\ast, \mathbb{V}^0$, `NDDEData`, `NDDEClass`, `NDDENonAug`, `NDDEAug`, `NDDEParamClass`, regularity lemmas, small-delay theorems, time-clamped extension (`thm_ndde_extended`), and linear pure-delay examples (`ex_linear1_*`, `ex_linear2_inertial_and_tube`, `ex_linear3_generating_ode`) |
| `ApproximationFoundations.lean` | §3.1–3.2 | Universal approximation and embedding definitions, general vs. parameterized comparison (`thm_dde_general_parameterized_a`, `thm_dde_general_parameterized_b`, `thm_dde_general_parameterized_b_of_hasUniversalApproximationOn`, `exists_thm_dde_general_parameterized_b_witness`), scalar reflection example (`ex_minus_x_not_embedded_ode`, `ex_minus_x_embedded_dde`), and full-delay $\tau = T$ embedding (`thm_universal_zhu_c0`, `thm_universal_zhu_cb`) |
| `UniversalEmbedding.lean` | §3.3–3.4 | Unconditional universal embedding for non-augmented neural DDEs (`thm_universal_embedding`, `thm_universal_embedding_c0`, `thm_universal_embedding_ck_tau_eq_T`, `rem_universal2`, `nddeNonAug_subset_nddeAug`), augmented universal embedding (`thm_universal_augmented`), and $A_{\mathrm{UE}} \subseteq \widetilde{A}_{\mathrm{UE}}$ (`paramRegionUE_subset_augUE`) |
| `HypersurfaceSeparation.lean` | §5.4 | Orientable $C^k$-hypersurfaces and Jordan–Brouwer separation theorem (`jordan_brouwer_orientable_hypersurface`) without ambient compactness assumptions |
| `LevelSetSeparation.lean` | §5.4 | Compact domain boundary separation (`khypersurface_separation`, `exists_frontier_mem_separatingHalfSpaceLe`), separating hypersurfaces $\mathcal{H}_\gamma$ (`separatingHypersurface_separation`, `separatingHypersurface_unbounded`), and target-band separation (`exists_tau3_targetBand_separation`) |
| `InitialBehavior.lean` | §5.1, §5.3 | Morse functions and Morse–Palais local normal form (`morse_palais_lemma`), radii of definition (`IsMorseChartAt`), initial affine-layer behavior (`lem_initial_behavior`, `lem_initial_behavior_b_uniform`), small-delay maps $G, H, \overline{G}, \overline{H}, \overline{I}$ (`lem_map_G`, `lem_exponential_attraction`, `lem_diffeomorphisms`), and the $C^2$ sharpness counterexample (`ex_lem_diffeomorphisms_not_c2_under_small_delay`) |
| `NoApproximation.lean` | §3.3, §5.2, §5.5 | Band-separation contradiction (`lem_step6_step7_band_contradiction`), sharp $q > n$ counterexample (`ex_no_approximation_q_gt_n_counterexample`), uniform threshold $\tau_0(K) = \min(\max(T, 0), \frac{1}{4 K e})$ (`noApproxDelayBound`), variational injectivity of $DH$, main non-approximation theorems (`thm_no_approximation`, `cor_no_approximation`, `thm_tau0`, `cor_neural_ode_no_universal_approximation`), joint witness (`exists_morse_and_smallDelay_ndde_witness`), and $A_{\mathrm{UE}} \cap A_{\mathrm{nUA}} = \emptyset$ (`disjoint_paramRegionUE_paramRegionNoUA`) |
