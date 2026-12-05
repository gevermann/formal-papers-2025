# Realizability-Preserving Monolithic Convex Limiting in Continuous Galerkin Discretizations of the $M_1$ Model of Radiative Transfer (`arXiv:2509.07689`)

Formalization in Lean 4 of Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, *Realizability-preserving monolithic convex limiting in continuous Galerkin discretizations of the $M_1$ model of radiative transfer*, `arXiv:2509.07689v1` (submitted `2025-09-09`, updated `2025-09-10`; source `main.tex`).

Every theorem and lemma in this formalization is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.

## Formalization Notes

The items below document minor typographical discrepancies observed in `main.tex` (`arXiv:2509.07689v1`, submitted `2025-09-09`, updated `2025-09-10`) and how they are resolved in the Lean 4 formalization.

### 1. Triangle Inequality Notation in Section 3.2 (`main.tex`, line 586)

- **Source text**: In the unnumbered display verifying $|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}| < \psi_i^{(0),\mathrm{SSP,S}}$ for the particle-source forward Euler stage Eq. (26) (`main.tex`, lines 585–589), the first norm on the right-hand side is printed as
  $$|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}| \le |\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}| + \left|\frac{\Delta t}{m_i}\mathbf{s}_i^{(1)}\right| < \psi_i^{(0),\mathrm{SSP,H}} + \frac{\Delta t}{m_i} s_i^{(0)}.$$
- **Resolution**: Since $u_i^{\mathrm{SSP,S}} = u_i^{\mathrm{SSP,H}} + \frac{\Delta t}{m_i} s_i$ (Eq. (26), line 576), the first term on the right-hand side is the homogeneous intermediate momentum norm $|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,H}}|$ (for any state with $\mathbf{s}_i^{(1)} \ne 0$, $|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}| \le |\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}| + |\frac{\Delta t}{m_i}\mathbf{s}_i^{(1)}|$ holds trivially without bounding $|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}|$ by $\psi_i^{(0),\mathrm{SSP,H}}$). In `Papers/arxiv-2509.07689/LowOrderIDP.lean`, `sourceEulerStage_mem_realizableSet` proves the intended bound via `homoEulerStage` (`u_i^{\mathrm{SSP,H}}`).

### 2. Skew-Symmetry Index Typo in Section 4 (`main.tex`, line 717)

- **Source text**: In the enumerated list of design objectives for the limited antidiffusive flux $f_{ij}^*$ (`main.tex`, lines 714–718), item 3 reads:
  > 3. Preserve the skew symmetry property $f_{ij}^* = -f_{ij}^*$.
- **Resolution**: As written in line 688 ($f_{ji}^s = -f_{ij}^s$) and line 734 ($f_{ij}^{\phi,*} = -f_{ji}^{\phi,*}$), skew-symmetry of edge fluxes is $f_{ji}^* = -f_{ij}^*$ (whereas $f_{ij}^* = -f_{ij}^*$ would force $f_{ij}^* = 0$ identically). Both `componentLimitedFlux_skew` and `mclIDPFlux_skew` in `Papers/arxiv-2509.07689/MonolithicConvexLimiting.lean` formalize $f_{ji}^* = -f_{ij}^*$.

### 3. Bar-State Superscript in the Linear Coefficient of $P_{ij}(\alpha)$ (`main.tex`, line 804)

- **Source text**: In the definition of the quadratic realizability polynomial $P_{ij}(\alpha)$ for the synchronized IDP velocity fix (Eq. (40), `main.tex`, lines 803–805), the linear term is printed with the prelimited bar state $\bar{u}_{ij}^*$:
  $$P_{ij}(\alpha) = \left(|\mathbf{f}_{ij}^{*(1)}|^2 - (f_{ij}^{*(0)})^2\right)\alpha^2 + 4 d_{ij}\left(\bar{\boldsymbol{\psi}}_{ij}^{(1),*} \cdot \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0),*} f_{ij}^{*(0)}\right)\alpha.$$
- **Resolution**: Expanding the realizable velocity condition $\left|\bar{\boldsymbol{\psi}}_{ij}^{(1)} + \frac{\alpha}{2 d_{ij}}\mathbf{f}_{ij}^{*(1)}\right|^2 < \left(\bar{\psi}_{ij}^{(0)} + \frac{\alpha}{2 d_{ij}} f_{ij}^{*(0)}\right)^2$ (lines 793–794) after multiplying through by $(2 d_{ij})^2$ yields $P_{ij}(\alpha) < Q_{ij}$ with $Q_{ij} = (2 d_{ij})^2 \left((\bar{\psi}_{ij}^{(0)})^2 - |\bar{\boldsymbol{\psi}}_{ij}^{(1)}|^2\right)$ (lines 807–808) when the linear coefficient uses the **low-order** bar state $\bar{u}_{ij} = (\bar{\psi}_{ij}^{(0)}, \bar{\boldsymbol{\psi}}_{ij}^{(1)})$ rather than $\bar{u}_{ij}^*$:
  $$P_{ij}(\alpha) = \left(|\mathbf{f}_{ij}^{*(1)}|^2 - (f_{ij}^{*(0)})^2\right)\alpha^2 + 4 d_{ij}\left(\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot \mathbf{f}_{ij}^{*(1)} - \bar{\psi}_{ij}^{(0)} f_{ij}^{*(0)}\right)\alpha.$$
  Using $\bar{u}_{ij}^*$ instead of $\bar{u}_{ij}$ adds an extra $2 \left(|\mathbf{f}_{ij}^{*(1)}|^2 - (f_{ij}^{*(0)})^2\right)\alpha$ term (for instance, for $d_{ij} = 1$, $\bar{u}_{ij} = (1, 0)$, and $f_{ij}^* = (0, \mathbf{e}_1)$, the printed formula gives $P_{ij}(1) = 1 + 4 \cdot 1 \cdot \frac{1}{2} = 3 < 4 = Q_{ij}$ even though $\bar{u}_{ij}^{\mathrm{IDP}} = (1, \frac{1}{2}\mathbf{e}_1)$, whereas for $f_{ij}^* = (0, 2\mathbf{e}_1)$, the printed formula gives $P_{ij}(1) = 4 + 8 = 12 \not< 4 = Q_{ij}$ even though $\bar{u}_{ij}^{\mathrm{IDP}} = (1, \mathbf{e}_1)$ has $P_{\mathrm{exact}}(1) = 4 = Q_{ij}$). In `Papers/arxiv-2509.07689/MonolithicConvexLimiting.lean`, `mclQuadPoly` and `mclLinearBoundR` use the low-order bar state $\bar{u}_{ij}$ so that $(2 d_{ij})^2 (|\bar{\boldsymbol{\psi}}_{ij}^{(1),\mathrm{IDP}}|^2 - (\bar{\psi}_{ij}^{(0),\mathrm{IDP}})^2) = P_{ij}(\alpha_{ij}^{\mathrm{IDP}}) - Q_{ij} < 0$ holds identically (`mclIDPBarState_mem_realizableSet`).

## Source & Attribution

- **Title**: *Realizability-preserving monolithic convex limiting in continuous Galerkin discretizations of the $M_1$ model of radiative transfer*
- **Author(s)**: Paul Moujaes, Dmitri Kuzmin, Christian Bäumer
- **Copyright**: Copyright © 2025 Paul Moujaes, Dmitri Kuzmin, Christian Bäumer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07689 (`arXiv:2509.07689v1`, submitted `2025-09-09`, updated `2025-09-10`); arXiv `math.NA` / `cs.NA` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Root export module**: `Papers/arxiv-2509.07689.lean` (`Papers.arxiv_2509_07689`)
- **Submodules** (all declarations isolated inside `namespace Papers.arxiv_2509_07689`):
  1. `Papers/arxiv-2509.07689/Model.lean` (Section 2, lines 186–340):
     - Open realizable cone `realizableSet d` ($\mathcal{R}_1 = \{(\psi^{(0)}, \boldsymbol{\psi}^{(1)}) : \psi^{(0)} > 0,\ |\boldsymbol{\psi}^{(1)}| < \psi^{(0)}\}$) and closed cone `closedRealizableSet d` ($\overline{\mathcal{R}_1}$), with convexity, openness, closedness, closure, and frontier characterizations (`convex_realizableSet`, `closure_realizableSet`, `frontier_realizableSet`).
     - Linear Boltzmann equation collision-plus-source operator (`lbeCollisionRHS`, `reactionMatrix`, `momentState_lbeCollisionRHS`), angular moment realizability (`momentState_mem_realizableSet`, `exists_memLp_momentState_eq`), Levermore Eddington factor and tensor (`eddingtonFactor`, `eddingtonTensor`, `secondMomentClosure`, `m1Flux`), and Levermore second-moment realizability in 3D and projected dimensions $d \in \{1, 2, 3\}$ (`exists_memLp_secondMoment_eq_closure`, `exists_memLp_projected_secondMoment_eq_closure`).
  2. `Papers/arxiv-2509.07689/Hyperbolicity.lean` (Section 2, lines 320–340 & line 371):
     - Smoothness and Fréchet derivative of the directional $M_1$ flux $\mathbf{f}(u) \cdot \mathbf{n}$ (`hasFDerivAt_m1Flux`, `fderiv_m1Flux`), strict hyperbolicity (`exists_eigenbasis_fderiv_m1Flux`, `iSup_eigenspace_fderiv_m1Flux_eq_top`), wave-speed bound $|\mu| < 1$ on $\mathcal{R}_1$ (`abs_eigenvalue_fderiv_m1Flux_lt_one`, justifying $\lambda_{\max} = 1$), and breakdown of diagonalizability on the realizable boundary $|\boldsymbol{\psi}^{(1)}| = \psi^{(0)}$ (`boundary_fderiv_m1Flux_sub_id_pow_three`, `not_exists_eigenbasis_fderiv_m1Flux_on_frontier`).
  3. `Papers/arxiv-2509.07689/FEMSpace.lean` (Section 3, lines 374–434 & 560–570):
     - Computational stencils $\mathcal{N}_i$ and $\mathcal{N}_i^*$ (`stencil`, `strictStencil`), nonnegative partition of unity (`IsNonnegPartitionOfUnity`), consistent and lumped mass/reaction matrices (`consistentMass`, `lumpedMass`, `consistentScalarReaction`, `lumpedScalarReaction`), gradient coupling (`gradCoupling`), graph viscosity (`graphViscosity`), and source loads (`sourceLoadScalar`, `sourceLoadVec`), together with symmetry, sparsity, row-sum, positivity, and non-vacuity theorems (`exists_cgSpace_partitionOfUnity_witness`).
  4. `Papers/arxiv-2509.07689/LowOrderIDP.lean` (Section 3, lines 368–658):
     - Global Lax–Friedrichs flux (`m1LaxFriedrichsFlux`, instantiating `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`), boundary bar states (`boundaryBarState`, `boundaryBarState_mem_realizableSet`), low-order bar states (`lowOrderBarState`), **Lemma 1** (both in physical dimensions $1 \le d \le 3$ via moment realization `auxPlusState_mem_realizableSet_of_dim_le_three` / `auxMinusState_mem_realizableSet_of_dim_le_three` and in arbitrary dimension $d : \mathbb{N}$ via `auxPlusState_mem_realizableSet` / `auxMinusState_mem_realizableSet`), **Theorem 1** (`lowOrderBarState_mem_realizableSet`), homogeneous forward Euler stage (`homoEulerStage_mem_realizableSet`), source-driven stage (`sourceLoadState_mem_closedRealizableSet`, `sourceEulerStage_mem_realizableSet`), **Lemma 2** (`reactionScaleState_mem_realizableSet`), and full implicit-explicit low-order stage (`fullLowOrderStage_mem_realizableSet`, `fullLowOrderStage_eq_sspRewrite`).
  5. `Papers/arxiv-2509.07689/MonolithicConvexLimiting.lean` (Section 4, lines 665–836):
     - Raw antidiffusive fluxes (`rawCGAntidiffusiveFlux`, `rawAntidiffusiveFlux`, `rawAntidiffusiveFlux_skew`), Step 1 componentwise monolithic convex limiting (`localBoundMax`, `localBoundMin`, `componentLimitedFlux`, `componentLimitedFlux_skew`, `componentLimitedBarState_mem_Icc`, `vectorComponentLimitedBarState_fst_pos`), Step 2 synchronized IDP velocity fix (`mclQuadPoly`, `mclSlackQ`, `mclLinearBoundR`, `mclTightSlackQ`, `mclCorrectionFactor`, `mclCorrectionFactor_symm`, `mclIDPFlux_skew`, `mclQuadPoly_correctionFactor_lt_slackQ`, `mclIDPBarState_mem_realizableSet`), and the fully discrete flux-corrected MCL IDP theorem (`fullMCLStage_mem_realizableSet`, `endToEndMCLStage_mem_realizableSet`, `sspRK2HeunMCLStage_mem_realizableSet`).
  6. `Papers/arxiv-2509.07689/Benchmarks.lean` (Section 5, lines 841–1107):
     - Global CFL time-step formula Eq. (41) (`cflTimeStep`, `cflTimeStep_satisfies_localCFL`) and realizability verification for the four numerical benchmarks: line source (`lineSourceInitCond_mem_realizableSet`), flash test (`flashTestInitCond_mem_realizableSet`), homogeneous disk (`homogDiskInitCond_mem_realizableSet`, `homogDiskSource_mem_closedRealizableSet`), and lattice problem (`latticeInitCond_mem_realizableSet`, `latticeIsoSource_mem_closedRealizableSet`, `latticeAnisoSource_mem_closedRealizableSet`, `latticeAnisoSource_mem_frontier_of_mem_square`).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Eqs. (1)–(4) (L201–260) | `lbeCollisionRHS`, `reactionMatrix`, `momentState_lbeCollisionRHS` (`Model.lean`) |
| Section 2, Eqs. (5)–(7) (L261–305) | `eddingtonFactor`, `eddingtonTensor`, `secondMomentClosure`, `m1Flux`, `exists_memLp_secondMoment_eq_closure`, `exists_memLp_projected_secondMoment_eq_closure` (`Model.lean`) |
| Section 2, Eqs. (9)–(10) & Remark 3 (L306–340) | `realizableSet`, `closedRealizableSet`, `convex_realizableSet`, `frontier_realizableSet`, `exists_eigenbasis_fderiv_m1Flux`, `abs_eigenvalue_fderiv_m1Flux_lt_one`, `not_exists_eigenbasis_fderiv_m1Flux_on_frontier` (`Model.lean`, `Hyperbolicity.lean`) |
| Section 3, Eqs. (11)–(18) & L368–434 | `m1LaxFriedrichsFlux` (`LowOrderIDP.lean`), `stencil`, `strictStencil`, `IsNonnegPartitionOfUnity`, `consistentMass`, `lumpedMass`, `consistentScalarReaction`, `lumpedScalarReaction`, `gradCoupling`, `graphViscosity`, `sourceLoadScalar`, `sourceLoadVec` (`FEMSpace.lean`) |
| Section 3.1, Eqs. (19)–(20) (L451–460) | `lowOrderBarState`, `sum_strictStencil_lowOrderFlux_eq` (`LowOrderIDP.lean`) |
| Section 3.1, Lemma 1 (L476–498) | `auxPlusState_mem_realizableSet_of_dim_le_three`, `auxMinusState_mem_realizableSet_of_dim_le_three`, `auxPlusState_mem_realizableSet`, `auxMinusState_mem_realizableSet` (`LowOrderIDP.lean`) |
| Section 3.1, Theorem 1 (L500–516) | `lowOrderBarState_mem_realizableSet` (`LowOrderIDP.lean`) |
| Section 3.1, Eqs. (24)–(25) & Remark 6 (L536–555) | `homoEulerStage`, `homoEulerStage_eq_convexComb`, `homoEulerStage_mem_realizableSet`, `boundaryBarState`, `boundaryBarState_mem_realizableSet` (`LowOrderIDP.lean`) |
| Section 3.2, Eq. (26) & Remark 7 (L557–595) | `sourceLoadState`, `sourceLoadState_mem_closedRealizableSet`, `sourceEulerStage`, `sourceEulerStage_mem_realizableSet` (`LowOrderIDP.lean`) |
| Section 3.3, Eqs. (27)–(28), Lemma 2 & Remark 8 (L597–652) | `reactionScaleState`, `reactionScaleState_mem_realizableSet`, `fullLowOrderStage`, `fullLowOrderStage_mem_realizableSet`, `fullLowOrderStage_eq_sspRewrite` (`LowOrderIDP.lean`) |
| Section 4, Eqs. (29)–(32) (L667–705) | `rawCGAntidiffusiveFlux`, `rawAntidiffusiveFlux`, `rawAntidiffusiveFlux_skew`, `highOrderBarState`, `lowOrderFlux_add_antidiffusive_eq_highOrderBarState` (`MonolithicConvexLimiting.lean`) |
| Section 4, Eqs. (35)–(38) (L726–770) | `localBoundMax`, `localBoundMin`, `componentLimitedFlux`, `componentLimitedBarState`, `componentLimitedFlux_skew`, `componentLimitedBarState_mem_Icc`, `vectorComponentLimitedBarState_fst_pos` (`MonolithicConvexLimiting.lean`) |
| Section 4, Eq. (34) & Eqs. (39)–(40) (L720–722, 776–836) | `mclQuadPoly`, `mclSlackQ`, `mclLinearBoundR`, `mclTightSlackQ`, `mclCorrectionFactor`, `mclIDPFlux_skew`, `mclQuadPoly_correctionFactor_lt_slackQ`, `mclIDPBarState_mem_realizableSet`, `fullMCLStage_mem_realizableSet`, `endToEndMCLStage_mem_realizableSet`, `sspRK2HeunMCLStage_mem_realizableSet` (`MonolithicConvexLimiting.lean`) |
| Section 5, Eq. (41) & Sections 5.1–5.4 (L845–1046) | `cflTimeStep_satisfies_localCFL`, `lineSourceInitCond_mem_realizableSet`, `flashTestInitCond_mem_realizableSet`, `homogDiskInitCond_mem_realizableSet`, `latticeInitCond_mem_realizableSet`, `latticeAnisoSource_mem_frontier_of_mem_square` (`Benchmarks.lean`) |
