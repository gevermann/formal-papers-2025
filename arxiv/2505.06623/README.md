# Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a heat exchanger (`arXiv:2505.06623v1`)

## Formalization Notes

This document records statement discrepancies and proof-step clarifications encountered while
formalizing Ali Ouattara Kouma, Gossrin Jean-Marc Bomisso, Bérenger Akon Kpata, and Kidjégbo
Augustin Touré, *Analysis of the weak formulation of a coupled nonlinear parabolic system modeling
a heat exchanger* (`arXiv:2505.06623v1`, `kouma_projet2.tex`).

### 1. Boundedness of Interfacial Exchange Rates $K_1, \dots, K_6$ on $(0,1)$

- **Source location**: Section 1 (`kouma_projet2.tex:164`), together with Section 2 (`:181–205`)
  and Section 3 (`:316–322`).
- **Source statement**: Line 164 specifies that the interfacial heat-exchange coefficients
  $K_1, \dots, K_6$ are positive continuous functions on the open interval $(0,1)$, without
  assuming an upper bound near the endpoints $x \in \{0, 1\}$.
- **Discrepancy and formal counterexample**: Continuity and strict positivity on $(0,1)$ alone do
  not ensure finiteness of the reaction-weighted inner products defining $\mathcal{V}_\alpha$
  (`kouma_projet2.tex:189–205`) on $H^1(0,1)$ functions, nor $L^2(0,1)$ membership of the
  homogenized source vector $\mathbb{S}(x,t)$ (`kouma_projet2.tex:316–322`, which contains terms
  such as $-f_0 K_1(x) + S_f(t)$). The theorem
  `Papers.arxiv_2505_06623.unbounded_exchange_inv_counterexample` (in `Spaces.lean`) proves under
  standard Lean axioms that $K(x) = x^{-1}$ is continuous and strictly positive on $(0,1)$, yet for
  the constant temperature profile $u \equiv 1 \in \mathcal{V}_s = H^1(0,1)$
  (`Papers.arxiv_2505_06623.constOneSubmoduleS`) the $\mathcal{V}_s$ reaction integrand
  $(K(x) + K(x)) u(x)^2$ is not Lebesgue integrable on $(0,1)$, and for every $f_0 > 0$ and
  $s \in \mathbb{R}$ the shifted source profile $-f_0 K(x) + s$ does not belong to $L^2(0,1)$.
- **Adopted repair**: `Papers.arxiv_2505_06623.HeatExchangerCoeff` retains open-interval
  continuity (`exchange_continuousOn : ∀ j, ContinuousOn (exchange j) (Ioo 0 1)`) and open-interval
  positivity (`exchange_pos : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, 0 < exchange j x`) and adds uniform
  boundedness above on $(0,1)$ (`exchange_bddAbove : ∀ j, ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
  exchange j x ≤ M`). Coercivity of the $\mathcal{V}_\alpha$ norm over $H^1(0,1)$
  (`Papers.arxiv_2505_06623.lower_bound_weightedInner_self`) is established using the positive
  minimum of $K_j$ on $[1/4, 3/4] \subset (0,1)$ combined with 1D $H^1$ trace estimates, so $K_j$
  may vanish at $x = 0$ and $x = 1$ (instantiated by
  `Papers.arxiv_2505_06623.HeatExchangerCoeff.degenerateBoundaryCoeff` with
  $K_j(x) = (j+1)x(1-x)$ and `degenerateBoundaryCoeff_endpoints`).

### 2. Regularity of Diffusion Coefficients $E_\alpha$ in Section 5 (`Theorem 5.1`)

- **Source location**: Section 1 (`kouma_projet2.tex:157`) and Section 5, Theorem 5.1
  (`kouma_projet2.tex:680–696`, and the elliptic regularity step `(5.3)` at `:719–735`).
- **Source statement**: Line 157 assumes that each diffusion coefficient $E_\alpha$ ($\alpha \in
  \mathcal{I}$) is continuous, differentiable, strictly positive, and bounded on $[0,1]$. Theorem
  5.1 asserts that for $\hat{\mathbf{U}}_0 \in \mathcal{V}$ and $\mathbb{S} \in
  L^2(0,T;\mathbb{H}_2)$, the weak solution satisfies $\hat{\mathbf{U}} \in
  L^2(0,T;(H^2(0,1))^4) \cap L^\infty(0,T;\mathcal{V})$ and $\partial_t \hat{\mathbf{U}} \in
  L^2(0,T;\mathbb{H}_2)$ without assuming continuity or boundedness of $E_\alpha'$.
- **Discrepancy and formal counterexamples**: All results of Sections 2–4 and the
  $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ regularity bound in Section 5
  (`Papers.arxiv_2505_06623.parabolic_linfty_h1_regularity`) hold under the Section 1 assumptions
  alone. However, expanding $(E_\alpha u_\alpha')' = E_\alpha u_\alpha'' + E_\alpha' u_\alpha'$ in
  `(5.3)` (`kouma_projet2.tex:724–735`) to conclude $u_\alpha'' \in L^2(0,1)$ requires control of
  $E_\alpha'$. Setting $E_f(x) = 2 + x \sqrt{x}\,\sin(x^{-1})$ (`E_f(0) = 2`,
  `Papers.arxiv_2505_06623.efCounterexample`) yields an admissible parameter bundle
  `Papers.arxiv_2505_06623.diffCounterexampleCoeff` satisfying every Section 1 hypothesis while
  $\int_0^1 |E_f'(x)|^2\,dx = \infty$. In `DiffCounterexample.lean`:
  - `Papers.arxiv_2505_06623.elliptic_regularity_H2_counterexample` exhibits
    `diffCounterexampleState` ($u_f(x) = \int_0^x (1-y)/E_f(y)\,dy$, $u_s = u_g = u_p = 0$) in
    $\mathcal{V}$ and `diffCounterexampleSource` in $\mathbb{H}_2$ solving
    $(\mathcal{A} - \mathcal{K})u = \iota^* f$ while admitting no $(H^2(0,1))^4$ lift;
  - `Papers.arxiv_2505_06623.gain_of_regularity_counterexample` constructs for every $T > 0$ a
    weak solution on $(0,T)$ with initial state in $\mathcal{V}$ and forcing in
    $L^2(0,T;\mathbb{H}_2)$ that admits no $(H^2(0,1))^4$-valued representative almost everywhere
    on $(0,T)$.
- **Adopted repair**: `Papers.arxiv_2505_06623.HeatExchangerCoeff` keeps the Section 1 diffusion
  assumptions (`diff_continuousOn`, `diff_differentiableOn`, `diff_pos`, with boundedness on
  compact $[0,1]$ derived via `HeatExchangerCoeff.le_diffMax`), while the $H^2(0,1)$ elliptic and
  parabolic theorems `Papers.arxiv_2505_06623.elliptic_regularity_H2` and
  `Papers.arxiv_2505_06623.gain_of_regularity` take the explicit smoothness hypothesis
  `(hdiff : ∀ α : Region, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1))`, witnessed jointly on
  `HeatExchangerCoeff.exampleCoeff` by `Papers.arxiv_2505_06623.exampleCoeff_wellPosed_and_regular`.

### 3. Additional Source Clarifications and Typographical Notes

- **Homogenized gas boundary condition (`kouma_projet2.tex:309`)**: After introducing the shifted
  unknowns $U_f = T_f - f_0, \dots, U_g = T_g - g_0$, line 309 writes $T_g(1,t) = 0$ where the
  homogenized condition $U_g(1,t) = 0$ (corresponding to $T_g(1,t) = g_0$ in `(1.2)`, line 141, and
  $\mathcal{V}_g = \{w \in H^1(0,1) : w(1) = 0\}$ on line 183) is intended; `Spaces.lean` uses
  $w(1) = 0$ in `regionSubmodule .g`.
- **Construction of the joint Galerkin basis (`Lemma 4.1`, `kouma_projet2.tex:395–403`)**:
  Rather than invoking a generic Hilbert-space isomorphism between separable spaces,
  `Papers.arxiv_2505_06623.exists_joint_galerkin_basis` constructs the simultaneous orthogonal
  basis of $\mathcal{V}$ and orthonormal Hilbert basis of $\mathbb{H}_2$ via the spectral theorem
  for the coercive inner product on $\mathcal{V}_\alpha$ relative to the compact embedding
  $\mathcal{V}_\alpha \hookrightarrow L^2(0,1)$ (see H. Brezis, *Functional Analysis, Sobolev
  Spaces and Partial Differential Equations*, Section 9.8).
- **Carathéodory ODE formulation and coupling matrix in `Theorem 4.2` (`kouma_projet2.tex:421–438`)**:
  For general $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, the $4m \times 4m$ linear ODE system `(4.4)`
  has $L^2(0,T)$ forcing and is solved in the Carathéodory sense
  (`AbsolutelyContinuousOnInterval` on $[0,T]$ with a.e. derivative on $(0,T)$) in
  `Papers.arxiv_2505_06623.existsUnique_galerkinApprox`, assembling the off-diagonal coupling
  entries directly in `galerkinMatrix` without assuming finite-$m$ cross-region basis identities
  across distinct regional inner products.
- **Quantifier order and time-supremum scope in `(4.8)` and Theorem 5.1 (`kouma_projet2.tex:508–512, 693`)**:
  In Theorem 4.3 (`Papers.arxiv_2505_06623.galerkinApprox_apriori_est`), the constant $C_0 > 0$
  is quantified uniformly prior to $(m, \hat{\mathbf{U}}_0, \mathbb{S})$ (as used in Section 4.1.3
  when passing to the limit $m \to \infty$). In `(4.8)` and the unnumbered display in Theorem 5.1,
  the $\max_{0 \le t \le T}$ / $\mathrm{ess\,sup}_{0 \le t \le T}$ applies to the pointwise-in-time
  norm $\|\iota \hat{\mathbf{U}}^m(t)\|_{\mathbb{H}_2}^2$ / $\|\hat{\mathbf{U}}(t)\|_{\mathcal{V}}$,
  whereas the remaining $L^2(0,T;\cdot)$ terms are already integrated over $(0,T)$.

## Source & Attribution

- **Title**: *Analysis of the weak formulation of a coupled nonlinear parabolic system modeling a heat exchanger*
- **Author(s)**: Ali Ouattara Kouma, Gossrin Jean-Marc Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré
- **Copyright**: Copyright © 2025 Ali Ouattara Kouma, Gossrin Jean-Marc Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06623 (`arXiv:2505.06623v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the definitions, intermediate energy estimates, and main theorems in
Sections 1–5 of `kouma_projet2.tex` (`arXiv:2505.06623v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s,
together with formal counterexamples and sharp repairs for two coefficient-regularity hypotheses
documented in [`## Formalization Notes`](`## Formalization Notes`):

- **Physical system & Sobolev/Lebesgue spaces (Sections 1–2)**: models the four concentric
  heat-exchanger regions $\mathcal{I} = \{f, s, g, p\}$ (fluid, separating wall, gas, insulating
  wall) on $(0,1)$, spatially varying diffusion coefficients $E_\alpha$ continuous, differentiable,
  and strictly positive on $[0,1]$, positive convection speeds $f_f, f_g > 0$, positive bounded
  continuous interfacial exchange rates $K_1, \dots, K_6$ on $(0,1)$ (allowing boundary vanishing,
  witnessed by `HeatExchangerCoeff.degenerateBoundaryCoeff`), positive inlet temperatures
  $f_0, g_0 > 0$, the product space $\mathbb{H}_2 = (L^2(0,1))^4$, the weighted spaces
  $\mathcal{V}_f, \mathcal{V}_s, \mathcal{V}_g, \mathcal{V}_p$, their product
  $\mathcal{V} = \prod_{\alpha \in \mathcal{I}} \mathcal{V}_\alpha$, its strong dual $\mathcal{V}'$,
  and the dense continuous injective Gelfand-triple embedding $\iota : \mathcal{V} \hookrightarrow
  \mathbb{H}_2$.
- **Variational formulation & weak solution (Sections 2–3)**: formalizes the vector operators
  $\mathcal{L}$, $\mathcal{A}$, $\mathcal{K}$, $\mathcal{L}^*$, Gårding coercivity for the coupled
  operator $\mathcal{A} - \mathcal{K}$, the boundary-homogenized shifted source $\mathbb{S}(x,t)$,
  and `Definition 3.2` (`IsWeakSolution`).
- **Faedo–Galerkin existence & uniqueness (Section 4)**: constructs a simultaneous orthogonal basis
  of $\mathcal{V}$ and orthonormal Hilbert basis of $\mathbb{H}_2$ (`Lemma 4.1`,
  `exists_joint_galerkin_basis`), proves existence and uniqueness of absolutely continuous
  Carathéodory coordinate trajectories on $[0,T]$ for the $4m \times 4m$ coupled Galerkin ODE
  system under $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$ (`Theorem 4.2`,
  `existsUnique_galerkinApprox`), establishes $m$-independent energy estimates in
  $L^\infty(0,T;\mathbb{H}_2) \cap L^2(0,T;\mathcal{V}) \cap H^1(0,T;\mathcal{V}')$ for
  $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$ (`Theorem 4.3`,
  `galerkinApprox_apriori_est`), and proves existence (`Theorem 4.4`,
  `exists_weakSolution`) and uniqueness (`Theorem 4.5`, `unique_weakSolution`)
  of the weak solution.
- **Space-time gain of regularity & sharpness counterexamples (Section 5)**: proves
  $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ regularity (`parabolic_linfty_h1_regularity`)
  under the Section 1 hypotheses alone; proves stationary 1D $H^2(0,1)$ elliptic regularity
  (`elliptic_regularity_H2`) and `Theorem 5.1` (`gain_of_regularity`) under
  $E_\alpha \in C^1([0,1])$, together with a concrete physical witness
  (`exampleCoeff_wellPosed_and_regular`) and compiling counterexamples
  (`unbounded_exchange_inv_counterexample`, `elliptic_regularity_H2_counterexample`,
  `gain_of_regularity_counterexample`) showing why boundedness of $K_j$ on $(0,1)$ and $C^1([0,1])$
  regularity of $E_\alpha$ in Section 5 cannot be omitted.

## Statement Discrepancies & Formalization Notes

See [`## Formalization Notes`](`## Formalization Notes`) for details:

1. **Boundedness of $K_1, \dots, K_6$ on $(0,1)$ (`kouma_projet2.tex:164`)**: `unbounded_exchange_inv_counterexample`
   shows $K(x) = x^{-1}$ breaks $\mathcal{V}_s$ integrability on $u \equiv 1$ and $L^2(0,1)$
   integrability of $\mathbb{S}$; `HeatExchangerCoeff` adds `exchange_bddAbove` on $(0,1)$ while
   preserving open-interval positivity (`HeatExchangerCoeff.degenerateBoundaryCoeff`).
2. **$C^1([0,1])$ smoothness of $E_\alpha$ in Section 5 (`kouma_projet2.tex:157, 680–735`)**:
   `elliptic_regularity_H2_counterexample` and `gain_of_regularity_counterexample` show that
   $E_f(x) = 2 + x\sqrt{x}\sin(x^{-1})$ satisfies all Section 1 hypotheses yet fails $H^2(0,1)$
   regularity; `elliptic_regularity_H2` and `gain_of_regularity` add
   `∀ α, ContDiffOn ℝ 1 (C.diff α) (Icc 0 1)`.

## Module Overview

- [`Papers/arxiv-2505.06623.lean`](Papers/arxiv_2505_06623/): Umbrella module re-exporting all formalization modules.
- [`Papers/arxiv-2505.06623/Spaces.lean`](Papers/arxiv_2505_06623/Spaces.lean): Concentric regions `Region`, thermophysical coefficients `HeatExchangerCoeff` (`exampleCoeff`, `degenerateBoundaryCoeff`), Hilbert spaces `H2Space`, `RegionSpace`, `RegionProd`, `DualRegionProd`, Gelfand embedding `embedV`, and `unbounded_exchange_inv_counterexample` (Sections 1–2).
- [`Papers/arxiv-2505.06623/Forms.lean`](Papers/arxiv_2505_06623/Forms.lean): Componentwise order `regionVecLe`, vector integral `vecIntegral`, regional bilinear forms `formAlpha`, operators `opL`, `opA`, `opK`, `opLDual`, Gårding estimates `garding_formAlpha`, and bounds `bound_opK`, `bound_opL` (Section 2).
- [`Papers/arxiv-2505.06623/WeakSolution.lean`](Papers/arxiv_2505_06623/WeakSolution.lean): Coupled bilinear operator `coupledOp`, Gårding coercivity `garding_coupledOp`, shifted source `shiftedSource`, weak solution predicate `IsWeakSolution` (`Definition 3.2`), and scalarized variational equivalence `forall_region_eq_iff_dual_eq` (Section 3).
- [`Papers/arxiv-2505.06623/GalerkinBasis.lean`](Papers/arxiv_2505_06623/GalerkinBasis.lean): Joint Galerkin eigenbasis `JointGalerkinBasis` and `exists_joint_galerkin_basis` (`Lemma 4.1`), trial map `galerkinTrialMap`, block matrix `galerkinMatrix`, and Carathéodory Galerkin ODE well-posedness `existsUnique_galerkinApprox` (`Theorem 4.2`) (Section 4.1.1).
- [`Papers/arxiv-2505.06623/ExistenceUniqueness.lean`](Papers/arxiv_2505_06623/ExistenceUniqueness.lean): Uniform Galerkin a priori estimates `galerkinApprox_apriori_est` (`Theorem 4.3`), weak solution existence `exists_weakSolution` (`Theorem 4.4`), uniqueness `unique_weakSolution` (`Theorem 4.5`), and combined well-posedness `existsUnique_weakSolution` (Sections 4.1.2–4.2).
- [`Papers/arxiv-2505.06623/Regularity.lean`](Papers/arxiv_2505_06623/Regularity.lean): Galerkin $L^\infty(0,T;\mathcal{V}) \cap H^1(0,T;\mathbb{H}_2)$ higher-regularity energy estimate `galerkinApprox_regularity_est` (Section 5).
- [`Papers/arxiv-2505.06623/EllipticRegularity.lean`](Papers/arxiv_2505_06623/EllipticRegularity.lean): Stationary 1D elliptic $H^2(0,1)$ regularity lift and quantitative bound `elliptic_regularity_H2` under $E_\alpha \in C^1([0,1])$ (Section 5).
- [`Papers/arxiv-2505.06623/ParabolicRegularity.lean`](Papers/arxiv_2505_06623/ParabolicRegularity.lean): Weak-compactness limit passage `galerkin_limit_regularity_continuous` for continuous forcing (Section 5).
- [`Papers/arxiv-2505.06623/GainOfRegularity.lean`](Papers/arxiv_2505_06623/GainOfRegularity.lean): Density extension `parabolic_linfty_h1_regularity`, full space-time regularity theorem `gain_of_regularity` (`Theorem 5.1`), and concrete physical witness `exampleCoeff_wellPosed_and_regular` (Section 5).
- [`Papers/arxiv-2505.06623/DiffCounterexample.lean`](Papers/arxiv_2505_06623/DiffCounterexample.lean): Oscillatory non-$C^1$ differentiable coefficient `efCounterexample`, admissible bundle `diffCounterexampleCoeff`, and counterexamples `elliptic_regularity_H2_counterexample` and `gain_of_regularity_counterexample` (Section 5).
