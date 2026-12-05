# Bound-Preserving WENO Schemes for Temple-class systems (`arXiv:2510.04123`)

## Source & Attribution

- **Title**: *Bound-Preserving WENO Schemes for Temple-class systems*
- **Author(s)**: Wei Chen, Shumo Cui, Kailiang Wu, Tao Xiong, Baoyue Yu
- **Copyright**: Copyright © 2025 Wei Chen, Shumo Cui, Kailiang Wu, Tao Xiong, Baoyue Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04123 (`arXiv:2510.04123`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This Lean 4 formalization (`v4.36.0`, `module` system) covers all mathematical definitions,
assumptions, lemmas, theorems, remarks, algorithmic steps (Steps 1–3 of the parametrized
bound-preserving flux limiter), and analytical road-network / invariant-domain constructions in
Wei Chen, Shumo Cui, Kailiang Wu, Tao Xiong, and Baoyue Yu, *Bound-Preserving WENO Schemes for
Temple-class systems* (`paper.tex`, `arXiv:2510.04123` v1).

All declarations live in `namespace Papers.arxiv_2510_04123` and are proved with zero
`sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
reusing canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including
`TauCeti.realPerspective` via `PaperLib.Analysis.Convex.PerspectiveRecession`,
`shuOsherRK3Tableau`/`shuOsherStages` via `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`,
and `Lagrange.interpolate` via `Mathlib.LinearAlgebra.Lagrange`).

* **Numerical experiments scope**: Examples 5.1–5.5 (`paper.tex:1007-1271`) and Examples 5.7–5.8
  (`paper.tex:1353-1435`) in Section 5 report empirical PDE convergence tables, conservation errors,
  and simulation plots without formal theorem statements; all analytical constructions in
  Section 5.2 (Haut–Bastin road network conservation, 5-point degree-4 boundary interpolation and
  clamping, and Example 5.6's local-vs-global invariant-domain overshoot analysis) are formalized in
  full in `Papers/arxiv_2510_04123/Network.lean`.

---

## Module Map

* [`Papers/arxiv_2510_04123.lean`](Papers/arxiv_2510_04123/): Umbrella module re-exporting all
  9 modules below.
* [`Defs.lean`](Papers/arxiv_2510_04123/Defs.lean): Temple-class system structure (`TempleLaw`, Assumption 1), Riemann
  invariants `kRatio`, Eulerian flux, global/local invariant domains (`I^G`, `I^L`), curvilinear
  coordinates and flux (`curvJ`, `curvPhi`, `curvY`, `curvK`, `curvV`, `curvFlux`), and curvilinear
  invariant domains (`omega`, `omega1`, `omega2`).
* [`Models.lean`](Papers/arxiv_2510_04123/Models.lean): Constitutive `TempleLaw` instances for ARZ (`γ > 0`, `γ = 0`) and
  sedimentation (`arzPosLaw`, `arzZeroLaw`, `sedimentationLaw`), `I^L ⊆ I^G`, Eulerian reduction at
  `c = 0, J = 1` (with `c = 1` counterexample), and joint non-vacuity witnesses.
* [`Feasibility.lean`](Papers/arxiv_2510_04123/Feasibility.lean): Section 2 — convexity of `Ω₁` and `Ω₂`, nonconvexity of
  `Ω` (Lemma 2.2), fixed-mesh BP impossibility under strict CFL `< 1` plus CFL `= 1`
  counterexample (Theorem 2.1), and moving-mesh `c ≠ v` impossibility (Theorem 2.3).
* [`FirstOrder.lean`](Papers/arxiv_2510_04123/FirstOrder.lean): Section 3 — first-order moving-mesh scheme (`c = v`),
  sharp `Ω₁` CFL bound `Δτ*` (Theorem 3.1), and sharp `Ω`-preservation bounds `Δτ**` for ARZ
  (`γ > 0`, `γ = 0`) and sedimentation (Theorem 3.2, Remarks 3.1–3.2).
* [`HighOrderDomain.lean`](Papers/arxiv_2510_04123/HighOrderDomain.lean): Section 4.0–4.1 — SSP RK3 flux combination
  (`rk3_flux_combo`), parametrized modified flux (`modifiedFlux`, `limitedStep`), quadratic
  Lagrange interpolation (`quadInterp`), approximate local/global domains (`approxLocalDomain`,
  `approxGlobalDomainUpdate`), ARZ concavity of `hFunARZ`, sedimentation non-concavity and
  non-quasiconcavity counterexamples (`not_concaveOn_hFunSed`, `not_quasiconcaveOn_hFunSed`), and
  superlevel convexity / `QuasiconcaveOn` repairs (`convex_superlevel_hFunSed`,
  `quasiconcaveOn_curvV_sedimentation`).
* [`FluxLimiter.lean`](Papers/arxiv_2510_04123/FluxLimiter.lean): Multi-cell global CFL remark (`global_firstOrder_cfl_omega1`,
  `global_firstOrder_cfl_arzPos`, `global_firstOrder_cfl_arzZero`,
  `global_firstOrder_cfl_sedimentation`) and Section 4.2 Steps 1–2 (`gammaStep1`, `gDagStep1`,
  `calTStep1`, `lambdaStep1`, `rectStep1`, `limitedStep_mem_omega1_of_step1`,
  `not_step1_case_d_non_strict`, `step2Polygon`, `step2Bounds`, `rectStep2`,
  `exists_step2_factor`, `limitedStep_step2_mem_omega1_and_omega2`).
* [`HighOrderBP.lean`](Papers/arxiv_2510_04123/HighOrderBP.lean): Section 4.2 Step 3 `(a)`–`(f)` — concave
  tangent-support calculus (`HasLineTangent`, `concaveOn_le_tangent`, `step3_remark_slope_eq`),
  repaired geometric branch lemmas (`step3b_mem_omegaMax`, `step3c_i_mem_omegaMax`,
  `step3c_ii_bstar_mem_omegaMax`, `step3c_ii_fallback_mem_omegaMax`, `step3d_mem_omegaMax`,
  `step3e_mem_omegaMax`, `step3f_mem_omegaMax`), constructive Step 3 box existence
  (`step3_exists_box`), and four Step 3 counterexamples.
* [`HighOrderSync.lean`](Papers/arxiv_2510_04123/HighOrderSync.lean): Smooth level-set derivatives, concave sedimentation
  surrogate (`gSed`, `concaveOn_gSed`), end-to-end high-order `approxLocalDomain` theorems for ARZ
  (`γ > 0`, `γ = 0`) and sedimentation (`highOrderStep_*`, `exists_highOrderStep_*`), and Step 3(g)
  multi-cell interface synchronization (`step3Neighbors`, `step3ActiveKStar`, `step3UpdateFaces`,
  `step3NextActiveSet`, `step3_worklist_step_mem`, `step3_sync_mem_approxLocalDomain`,
  `step3_zero_fixed_point`, `step3_exists_pos_sync`).
* [`Network.lean`](Papers/arxiv_2510_04123/Network.lean): Section 5.2 — HB proportional road-network coupling and flux
  conservation (`RoadNetwork`, `junctionFluxConservation`, `IsHBProportionalFlux`), 5-point
  degree-4 boundary Lagrange interpolation and clamping (`bdryInterp`, `bdryClamp`,
  `bdryReconstructState_mem_omega_bounds`), and Example 5.6 diverging junction local-vs-global
  overshoot analysis (`divergingNetwork`, `ex56_localVMax_eq_half`,
  `ex56_local_vs_global_overshoot`, `ex56_overshoot_witnesses`).

---

## Source Correspondence

| Source Reference (`paper.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_04123.*`) | Module |
| :--- | :--- | :--- |
| Sec. 1.1, Assumption 1 (`L284-287`) | `TempleLaw`, `TempleLaw.strictMono_yFn`, `TempleLaw.vFn_le_iff` | `Defs.lean` |
| Eq. (1.1) (`L279-282`), `k`, `F(U)` | `kRatio`, `flux` | `Defs.lean` |
| ARZ & Sedimentation laws (`L289-312`) | `arzPressure`, `sedimentationPressure`, `arzPosLaw`, `arzZeroLaw`, `sedimentationLaw`, `nonempty_omega_*` | `Models.lean` |
| Eqs. (1.2)–(1.3), `I^L ⊆ I^G` (`L314-354`) | `globalInvariantDomain`, `domainOfDetermination`, `localInvariantDomain`, `localInvariantDomain_subset_globalInvariantDomain` | `Defs.lean`, `Models.lean` |
| Theorem 2.1, Eq. (2.1) (`L394-440`) | `fixedMeshStep`, `riemannData`, `IsConsistentTwoPointFlux`, `fixedMeshStep_riemann_midpoint`, `fixed_mesh_vmax_destroyed`, `fixed_mesh_bp_impossible`, `contradiction_at_cfl_one_counterexample` | `Feasibility.lean` |
| Eq. (2.2) & Remark 2.1 (`L449-463`) | `curvJ`, `curvPhi`, `curvY`, `curvK`, `curvV`, `curvFlux`, `curvFlux_eulerian_reduction`, `not_curvFlux_eulerian_reduction_one` | `Defs.lean`, `Models.lean` |
| Eq. (2.3) & Lemma 2.2 (`L472-518`) | `omega`, `omega1`, `omega2`, `convex_omega1`, `convex_omega2`, `not_convex_omega_of_exists`, `not_convex_omega_arzPos`, `not_convex_omega_sedimentation` | `Defs.lean`, `Feasibility.lean` |
| Theorem 2.3, Eqs. (2.4)–(2.5) (`L520-563`) | `movingMeshStep`, `curvRiemannData`, `IsConsistentTwoPointCurvFlux`, `moving_mesh_bp_impossible_of_flux_ne`, `moving_mesh_bp_impossible_of_const_mesh_speed`, `exists_offdiag_flux_preserving_omega` | `Feasibility.lean` |
| Eqs. (3.1)–(3.2) (`L573-586`) | `firstOrderFlux`, `firstOrderStep` | `FirstOrder.lean` |
| Theorem 3.1 (`L588-621`) | `deltaTauStar`, `firstOrderStep_mem_omega1_iff`, `firstOrderStep_mem_omega1` | `FirstOrder.lean` |
| Theorem 3.2, Eq. (3.4) (`L624-676`, ARZ `γ > 0`) | `phiCheckARZPos`, `phiHatARZPos`, `deltaTauDoubleStarARZPos`, `firstOrderStep_arzPos_mem_omega_iff`, `firstOrderStep_arzPos_mem_omega` | `FirstOrder.lean` |
| Remark 3.1 (`L678-681`, Sedimentation) | `phiCheckSed`, `phiHatSed`, `deltaTauDoubleStarSed`, `firstOrderStep_sedimentation_mem_omega_iff`, `firstOrderStep_sedimentation_mem_omega` | `FirstOrder.lean` |
| Remark 3.2 (`L683-695`, ARZ `γ = 0`) | `phiCheckARZZero`, `phiHatARZZero`, `deltaTauDoubleStarARZZero`, `firstOrderStep_arzZero_mem_omega_iff`, `firstOrderStep_arzZero_mem_omega` | `FirstOrder.lean` |
| Sec. 4.0 RK3 & modified flux, Eqs. (4.1)–(4.6), (4.10) (`L701-734`) | `semiDiscreteFluxOp`, `rk3AvgFlux`, `rk3_stages_eq`, `rk3_flux_combo`, `rk3_tableau_flux_combo`, `modifiedFlux`, `limitedStep`, `limitedStep_eq_124`, `limitedStepAffineMap` | `HighOrderDomain.lean` |
| Sec. 4.1, Eqs. (4.7)–(4.9) (`L748-784`) | `quadInterp`, `approxLocalVMin`, `approxLocalVMax`, `approxLocalKMin`, `approxLocalKMax`, `approxLocalDomain`, `approxGlobalDomainUpdate`, `mem_approxLocalDomain_of_node`, `approxLocalDomain_subset_approxGlobalDomainUpdate` | `HighOrderDomain.lean` |
| Remark 4.2 (`L785-791`, Multi-cell global CFL) | `global_firstOrder_cfl_omega1`, `global_firstOrder_cfl_arzPos`, `global_firstOrder_cfl_arzZero`, `global_firstOrder_cfl_sedimentation` | `FluxLimiter.lean` |
| Level-set `h(U; s)` (`L801-810`) | `hFunARZ`, `hFunSed`, `concaveOn_hFunARZPos`, `concaveOn_hFunARZZero`, `not_concaveOn_hFunSed`, `not_quasiconcaveOn_hFunSed`, `convex_superlevel_hFunSed`, `quasiconcaveOn_curvV_sedimentation`, `gSed`, `concaveOn_gSed` | `HighOrderDomain.lean`, `HighOrderSync.lean` |
| Sec. 4.2 Step 1, Eqs. (4.11)–(4.12) (`L825-890`) | `gammaStep1`, `gDagStep1`, `calTStep1`, `calTStep1_eq_constraints`, `lambdaStep1Comp`, `lambdaStep1`, `rectStep1`, `limitedStep_mem_omega1_of_step1`, `not_step1_case_d_non_strict` | `FluxLimiter.lean` |
| Sec. 4.2 Step 2, Fig. 2(a) (`L892-913`) | `step2Vertices`, `step2VertexScaled`, `step2Polygon`, `step2Bounds`, `rectStep2`, `rectStep2_subset_polygon`, `exists_step2_factor`, `limitedStep_step2_mem_omega1_and_omega2` | `FluxLimiter.lean`, `HighOrderSync.lean` |
| Sec. 4.2 Step 3 `(a)`–`(f)`, Figs. 2(b)–2(e) (`L914-945`) | `HasLineTangent`, `concaveOn_le_tangent`, `step3Intersect`, `step3b_mem_omegaMax`, `step3c_i_mem_omegaMax`, `step3c_ii_bstar_mem_omegaMax`, `step3c_ii_fallback_mem_omegaMax`, `step3d_mem_omegaMax`, `step3e_mem_omegaMax`, `step3f_mem_omegaMax`, `step3_of_pos_at_corner`, `step3_exists_box`, `not_step3_*`, `step3c_*_counterexample_*` | `HighOrderBP.lean` |
| Sec. 4.2 Remark 4.3 (`L991-993`, `m(l₁) = m(Oa)`) | `step3_remark_slope_eq` | `HighOrderBP.lean` |
| Sec. 4.2 End-to-End Models & Step 3(g) (`L823-945`) | `highOrderStep_arzPos_mem_approxLocalDomain`, `exists_highOrderStep_arzPos_mem_approxLocalDomain`, `highOrderStep_arzZero_mem_approxLocalDomain`, `exists_highOrderStep_arzZero_mem_approxLocalDomain`, `highOrderStep_sedimentation_mem_approxLocalDomain`, `exists_highOrderStep_sedimentation_mem_approxLocalDomain`, `step3Neighbors`, `step3ActiveKStar`, `step3UpdateFaces`, `step3NextActiveSet`, `step3_worklist_step_mem`, `step3_sync_mem_approxLocalDomain`, `step3_zero_fixed_point`, `step3_exists_pos_sync` | `HighOrderSync.lean` |
| Sec. 5.2 HB Network & Boundary Clamping (`L1275-1317`) | `RoadNetwork`, `incomingRoadFlux`, `outgoingRoadFlux`, `junctionFluxConservation`, `IsHBProportionalFlux`, `hbProportionalFlux_eq`, `bdryInterp`, `bdryInterp_natDegree_le_four`, `bdryClamp`, `bdryReconstructState`, `bdryReconstructState_mem_omega_bounds` | `Network.lean` |
| Example 5.6 (`L1319-1351`) | `divergingNetwork`, `divergingFlux`, `divergingFlux_isHBProportional`, `divergingFlux_conservation`, `ex56InitPhi`, `ex56InitV`, `ex56InitState`, `ex56_localVMax_eq_half`, `ex56_local_vs_global_overshoot`, `ex56_overshoot_witnesses` | `Network.lean` |

---

## Formalization Notes

Nine source discrepancies (eight mathematical edge/concavity/strictness/geometry gaps paired with
explicit standard-Lean-axioms counterexample theorems and sharp repairs, plus the `\Gamma_j^{[4]}`
index typo at `paper.tex:841`) are summarized below and detailed in the numbered entries that follow:

1. `paper.tex:406`: `contradiction_at_cfl_one_counterexample` (`Feasibility.lean`).
2. `paper.tex:462`: `not_curvFlux_eulerian_reduction_one` (`Models.lean`).
3. `paper.tex:810`: `not_concaveOn_hFunSed` and `not_quasiconcaveOn_hFunSed` (`HighOrderDomain.lean`),
   repaired by `convex_superlevel_hFunSed` / `quasiconcaveOn_curvV_sedimentation` (`HighOrderDomain.lean`)
   and `concaveOn_gSed` (`HighOrderSync.lean`).
4. `paper.tex:841`: `\Gamma_j^{[4]}` typo for `\Gamma_j^{[3]}` (`gammaStep1` in `FluxLimiter.lean`).
5. `paper.tex:881`: `not_step1_case_d_non_strict` (`FluxLimiter.lean`).
6. `paper.tex:915`: `not_step3_of_corner_alone` (`HighOrderBP.lean`).
7. `paper.tex:925, 933`: `not_step3c_of_swapped_slope` (`HighOrderBP.lean`).
8. `paper.tex:927`: `step3c_i_counterexample_positive_m2` (`HighOrderBP.lean`).
9. `paper.tex:929`: `step3c_ii_counterexample_negative_y_bstar` (`HighOrderBP.lean`).

### Additional Clarifying Notes

* **Sedimentation `vDomain` vs. `vBoundDomain` (`paper.tex:284-287, 306-312`)**: For the
  sedimentation constitutive relation `y(v, φ) = φ v / (1 - φ)^2`, strict convexity in `φ ∈ (0, 1)`
  holds on `v > 0` (`vDomain = Ioi 0`), whereas at `v = 0` (`y ≡ 0`) convexity still holds
  (`vBoundDomain = Ici 0`), which is all Lemma 2.2 and Step 2 require for `vMin ≥ 0`.
* **Moving-mesh exact volume flux in Theorem 2.3 (`paper.tex:520-563`)**:
  `moving_mesh_bp_impossible_of_const_mesh_speed` (`Feasibility.lean`) assumes the consistent
  constant-speed scheme matches the exact PDE volume flux `(Ghat U V).2.2 = -c`, proved necessary
  by `exists_offdiag_flux_preserving_omega` (`Feasibility.lean`).
* **First-order CFL phrasing and `k_j^n = 0` boundary (`paper.tex:590, 625, 678-695`)**: The
  text writes `0 < Δτ_n < ... provided that U_j^{n+1} ∈ Ω` meaning sufficiency for bound
  preservation; `FirstOrder.lean` proves both the strict-inequality sufficient theorems and sharp
  necessary-and-sufficient `iff` characterizations (`< Δτ*` and `≤ Δτ**`), and covers both
  `0 < curvK U` and `curvK U = 0` (`vMin = 0`) in Remark 3.1.
* **Non-binding `vMax` in Lemma 2.2 (`paper.tex:481`)**: `convex_omega_counterexample`
  (`Feasibility.lean`) notes that when `vMax` does not actively restrict `(φ, k)` on `Ω₁`,
  `omega = omega1` is convex; `not_convex_omega_arzPos` and `not_convex_omega_sedimentation` verify
  nonconvexity in genuinely binding `vMin < vMax` regimes.
* **Boundary clamping at `ε` (`paper.tex:1309`)**: Setting `J_M^{(r)} = max {J_M^{(r),*}, ε}`
  gives `ε ≤ J_M^{(r)}`; strict `omega M ε` membership holds when `ε < J_M^{(r),*}` (or in
  `omega M ε'` for any `ε' < ε`), formalized in `bdryReconstructState_mem_omega_bounds`
  (`Network.lean`).

The entries below record verified discrepancies found in the compiled LaTeX source
(`paper.tex`, `arXiv:2510.04123` v1) during formalization in
Lean 4. All counterexamples and sharp repairs are formalized and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_04123`.

---

### 1. Fixed-Mesh Impossibility Boundary (`CFL = 1`, `paper.tex:406, 437`)

* **Source claim (`paper.tex:406`, Theorem 2.1)**: States that no
  conservative and consistent fixed-mesh scheme under `0 < Δt_n v^\dag / Δx ≤ 1` produces an
  approximate solution contained in `\mathcal{I}^{\mathrm{G}} \cap \{\phi > 0\}`, and omits the
  non-triviality condition `U_L ≠ U_R` as well as the monotonicity condition on
  `φ ↦ y(v^\dag, φ) / φ` illustrated in Figure 1 (`paper.tex:437`).
* **Counterexample**: At `Δt_0 v^\dag / Δx = 1`, the consistent conservative two-point upwind
  flux `Fhat U _ := flux M U` for the ARZ model (`γ = 1, v_ref = 1`) with distinct Riemann states
  `U_L = (1/2, 3/4)` and `U_R = (1/4, 5/16)` (`v_L = v_R = 1`) preserves
  `\mathcal{I}^{\mathrm{G}} \cap \{\phi > 0\}` across every cell (`U_{S+1}^1 = U_L`), formalized
  in `Papers.arxiv_2510_04123.contradiction_at_cfl_one_counterexample` (`Feasibility.lean`).
* **Sharp repair**: Requiring strict `0 < dt * vDag / dx < 1`, `UL.1 ≠ UR.1`, and `StrictMonoOn`
  of `φ ↦ M.yFn vDag φ / φ` on `M.phiDomain` makes `v_max^{\mathrm{G}}` destruction unconditional,
  formalized in `Papers.arxiv_2510_04123.fixed_mesh_vmax_destroyed` and
  `Papers.arxiv_2510_04123.fixed_mesh_bp_impossible` (with concrete instantiations for ARZ
  `γ > 0`, ARZ `γ = 0`, and sedimentation in `Feasibility.lean`).

### 2. Eulerian Reduction of the Curvilinear System (`paper.tex:462`)

* **Source claim (`paper.tex:462`, Remark 2.1)**: States *"If `c ≡ 1` and `J ≡ 1` are
  assumed, then the system described by (2.2) simplifies to the original system (1.1)."*
* **Counterexample**: Setting `c = 1` and `J = 1` yields a nonzero third flux component
  `G^{(3)}(U, 1) = -1 ≠ 0` (`curvFlux M (mkCurvState 1 U.1 U.2) 1 ≠ ((flux M U).1, (flux M U).2, 0)`),
  formalized at `U = (1/2, 1)` for `arzPosLaw 1 1` in
  `Papers.arxiv_2510_04123.not_curvFlux_eulerian_reduction_one` (`Models.lean`).
* **Sharp repair**: The Eulerian system is recovered at `c ≡ 0` and `J ≡ 1` (`c = ∂x/∂t = 0`),
  formalized in `Papers.arxiv_2510_04123.curvFlux_eulerian_reduction` (`Models.lean`).

### 3. Concavity Claim for `h(U; s)` (`paper.tex:810`)

* **Source claim (`paper.tex:810`, Section 4.2)**: Claims that after defining
  `h(U; s) = Jy - Jφ(s + p(Jφ/J))` (ARZ) and `h(U; s) = (Jy)p(Jφ/J) - (Jφ)s` (sedimentation),
  *"the function `h(U; s) = 0` also exhibits concavity under the conditions `J > ε` and `φ > 0`."*
* **Counterexamples**:
  - For both ARZ models (`γ > 0` and `γ = 0`), `hFunARZ` is indeed genuinely concave on
    `{U | 0 < curvJ U ∧ 0 < curvPhi U}` (`concaveOn_hFunARZPos`, `concaveOn_hFunARZZero`).
  - For the sedimentation model, `hFunSed · 0` is **not concave** on
    `{U | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1}` (`U₀ = (0.2, 1.0, 1)` and `U₁ = (0.8, 0.2, 1)`
    give midpoint value `0.15 < 0.324`, formalized in
    `Papers.arxiv_2510_04123.not_concaveOn_hFunSed` in `HighOrderDomain.lean`).
  - Moreover, `hFunSed · 0` is **not even quasiconcave** on `{U | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ curvY U}`
    (`U₀ = (1, 4, 2)` and `U₁ = (6, 16, 8)` have `hFunSed = 1` while their midpoint `(7/2, 10, 5)`
    has `hFunSed = 9/10 < 1`, formalized in `Papers.arxiv_2510_04123.not_quasiconcaveOn_hFunSed`
    in `HighOrderDomain.lean`).
* **Sharp repairs**:
  1. For Step 2 (`v ≥ vMin` when `0 ≤ s`), the zero superlevel set
     `{U | ε < curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ 0 ≤ hFunSed U s}` **is convex**
     (`convex_superlevel_hFunSed`, `hFunSed_nonneg_convex_combo`), and `curvV sedimentationLaw` is
     `QuasiconcaveOn` (`quasiconcaveOn_curvV_sedimentation` in `HighOrderDomain.lean`).
  2. For Step 3 (`v ≤ vMax`, which needs a genuinely concave signed level-set function for tangent
     hyperplanes), replacing `hFunSed` with the positive-multiple surrogate
     `gSed s U = Jy - s * (Jφ) * J^2 / (J - Jφ)^2` yields identical sign sets on
     `0 < curvJ U, curvPhi U ∈ Ioo 0 1` (`gSed_nonpos_iff`, `gSed_nonneg_iff`) and genuine
     concavity for all `s ≥ 0` (`Papers.arxiv_2510_04123.concaveOn_gSed` in `HighOrderSync.lean`).

### 4. Index Label Typo in Step 1 (`paper.tex:841`)

* **Source claim (`paper.tex:841`, Step 1)**: Prints `\Gamma_j^{[4]} := (J\phi)_j^n` immediately
  followed by `\Gamma_j^{[4]} := (Jy)_j^n - (k_{\min})_j^{n+1}(J\phi)_j^n`, omitting the label
  `\Gamma_j^{[3]}` referenced by `\widehat{\mathbf{G}}^{\dag,[3]}` in Eq. (4.12).
* **Repair**: `Papers.arxiv_2510_04123.gammaStep1` (`FluxLimiter.lean`) assigns `(Jφ)` to index `2`
  (corresponding to `i = 3` in 1-based paper indexing), matching `calTStep1_eq_constraints`.

### 5. Non-Strict Inequality in Step 1 Case `(d)` (`paper.tex:881`)

* **Source claim (`paper.tex:881`, Step 1 Case `(d)`)**: For every `i ∈ {1, ..., 5}` when
  `\widehat{\mathbf{G}}_{j-1/2}^{\dag,[i]} < 0 < \widehat{\mathbf{G}}_{j+1/2}^{\dag,[i]}`,
  accepts `(θ_{j-1/2}, θ_{j+1/2}) = (1, 1)` whenever `0 ≤ \mathcal{T}_j^{[i]}(1, 1)`. While
  `≥ 0` suffices for the closed `k`-bounds `i ∈ {4, 5}` (`kMin ≤ k ≤ kMax`), `\Omega_1`
  (`paper.tex:474`) and `\Omega_j^{n+1}` (`paper.tex:757-758`) require strict `J > \epsilon` and
  `\phi \in (0, 1)` (`i ∈ {1, 2, 3}`, zero-based indices `0, 1, 2`).
* **Counterexample**: At `U = (1/2, 1/2, 1)`, `GhatM = (-1/4, -1/4, -1/2)`,
  `GhatP = (1/4, 1/4, -1/2)`, `vCurr = vNext = 1/2`, `dτ = dξ = 1`, `ε = 1/100`, `kMin = 1/2`,
  `kMax = 2`, `eps1 = 1e-13`, the first-order update lies in `Ω₁` and literal `0 ≤ \mathcal{T}`
  selects `(1, 1)` on every `i : Fin 5` (hitting Case `(d)` equality `\mathcal{T}_j^{[3]}(1, 1) = 0`
  at index `2`), yet `limitedStep ... 1 1 = (0, 0, 1) ∉ Ω₁`, formalized in
  `Papers.arxiv_2510_04123.not_step1_case_d_non_strict` (`FluxLimiter.lean`).
* **Sharp repair**: Enforce strict `0 < \mathcal{T}_j^{[i]}(1, 1)` in Case `(d)` for open indices
  `i ∈ {0, 1, 2}` (`strict = decide (i.1 < 3)` in `Papers.arxiv_2510_04123.lambdaStep1`); when
  `\mathcal{T}_j^{[i]}(1, 1) = 0`, the fallback denominator `λ (gP - gM) + ε₁ > Γ > 0`
  unconditionally produces `q < 1` and strict `0 < \mathcal{T}_j^{[i]}`, guaranteeing `Ω₁`
  preservation without extra hypotheses (`Papers.arxiv_2510_04123.limitedStep_mem_omega1_of_step1`).

### 6. Corner-Only Step 3 Activation Check (`paper.tex:915`)

* **Source claim (`paper.tex:915`, Step 3)**: Defines the active index set `\mathbb{I}` solely by
  checking `h_j^{n+1}(\Lambda_{-1/2, I_j}^2, \Lambda_{+1/2, I_j}^2; (v_{\max})_j^{n+1}) > 0` at the
  top-right corner `a` of `S₂`.
* **Counterexample**: For `arzPosLaw 1 1` on `S₁ = S₂ = [0, 1]^2` (`U = (1/2, 1/2, 1)`,
  `vMax = 1/2`), both `(0, 0)` and the top-right corner `a = (1, 1)` satisfy `v ≤ 1/2`, yet
  `(1, 0) ∈ S₂` has `v = 9/10 > 1/2`, formalized in
  `Papers.arxiv_2510_04123.not_step3_of_corner_alone` (`HighOrderBP.lean`).
* **Sharp repair**: Trigger Step 3 whenever `∃ p ∈ rectBox aM aP, 0 < f p`, falling back to
  boundary/origin tangent or continuity shrinking when `f(a) ≤ 0`
  (`Papers.arxiv_2510_04123.step3_exists_box` in `HighOrderBP.lean`).

### 7. Swapped Tangent Slope Ranges in Step 3(c) and Step 3(d) (`paper.tex:925, 933`)

* **Source claim (`paper.tex:925, 933`, Step 3(c)–(d))**: Step 3(c) specifies
  `m(l₁) ∈ (0, m(Oa))` with horizontal shrink `(\theta_{j-1/2}(b_4), \Lambda_{+1/2}^2)`, while
  Step 3(d) specifies `m(l₁) ∈ (m(Oa), +∞)` with vertical shrink
  `(\Lambda_{-1/2}^2, \theta_{j+1/2}(b_4))`. As depicted in Figures 2(c)–2(e),
  these intervals are swapped.
* **Counterexample**: For the affine concave function `f(θ) = 2 θ.2 - θ.1 - 1/2` on `[0, 1]^2`
  (`a = (1, 1)`, `b₁ = (1/2, 1/2)`), `m(l₁) = 1/2 ∈ (0, 1) = (0, m(Oa))`, yet no horizontal-shrink
  box `[0, lM3] × [0, 1]` (`lM3 ≥ 0`) stays in `{f ≤ 0}`, formalized in
  `Papers.arxiv_2510_04123.not_step3c_of_swapped_slope` (`HighOrderBP.lean`).
* **Sharp repair**: Step 3(c) applies when `m(l₁) > m(Oa)` (`0 < n.1`, `n.2 < 0`, handled by
  `step3c_*`), and Step 3(d) applies when `m(l₁) ∈ (0, m(Oa))` (`n.1 < 0`, `0 < n.2`, handled by
  `step3d_mem_omegaMax`), formalized in `HighOrderBP.lean`.

### 8. Missing Slope Sign Condition `m(l₂) ≤ 0` in Step 3(c)(i) (`paper.tex:927`)

* **Source claim (`paper.tex:927`, Step 3(c)(i))**: When `b₂ ∉ Ω_{\max;j}^{n+1}`, sets `b₄ = l₁ ∩ l₂`
  (where `l₂` is tangent to `C` at `b₃ ∈ Ob₂ ∩ C`) and shrinks to `[0, \theta_{j-1/2}(b_4)] × [0, \Lambda_{+1/2}^2]`
  without checking the sign of `m(l₂)`.
* **Counterexample**: On the strictly concave quadratic
  `f(θ) = 25/4 - (θ.1 - 9/4)^2 - (θ.2 + 3/2)^2` at `a = (5/6, 5/9)`, `b₁ = (3/4, 1/2)`,
  `b₃ = (1/4, 0)`, all hypotheses of Step 3(c)(i) hold with `m(l₂) = 4/3 > 0` and
  `b₄ = (13/28, 2/7) ∈ S₂`, yet `(b₄.1, 0) ∉ Ω_max` (`f(13/28, 0) > 0`), formalized in
  `Papers.arxiv_2510_04123.step3c_i_counterexample_positive_m2` (`HighOrderBP.lean`).
* **Sharp repair**: Require `m(l₂) ≤ 0` or vertical (`0 < n'.1`, `0 ≤ n'.2`) to use `b₄ = l₁ ∩ l₂`
  (`Papers.arxiv_2510_04123.step3c_i_mem_omegaMax`), falling back to `Ob₂ ∩ l₁`
  (`Papers.arxiv_2510_04123.step3c_ii_fallback_mem_omegaMax`) otherwise.

### 9. Missing Nonnegativity Check `0 ≤ θ_{j+1/2}(b_*)` in Step 3(c)(ii) (`paper.tex:929`)

* **Source claim (`paper.tex:929`, Step 3(c)(ii))**: When `b₂ ∈ Ω_{\max;j}^{n+1}`, accepts
  `b₄ = b_* := l₁ ∩ l₂` whenever `b_* ∈ Ω_{\max;j}^{n+1}` and `\theta_{j-1/2}(b_*) ≤ \theta_{j-1/2}(b_1)`,
  omitting the nonnegativity condition `0 ≤ \theta_{j+1/2}(b_*)` (and `m(l₂) ≤ 0`).
* **Counterexample**: On the strictly concave quadratic
  `f(θ) = 1 - (θ.1 - 1/2)^2 - (10(θ.1 - 1/2) - 8(θ.2 - 3/8))^2 + 6(θ.1 - 1/2)` at
  `a = (5/9, 5/9)`, `b₁ = (1/2, 1/2)`, `b₂ = (1/2, 0)`, `b₃ = (1/2, 1/4)`, we have
  `b_* = (1/6, -1/24)` satisfying `b_* ∈ Ω_max` and `b_*.1 ≤ b₁.1`, yet `b_*.2 = -1/24 < 0`
  (falling below the `θ_{j-1/2}`-axis, consistent with Figure 2(e)), formalized in
  `Papers.arxiv_2510_04123.step3c_ii_counterexample_negative_y_bstar` (`HighOrderBP.lean`).
* **Sharp repair**: Verify `0 ≤ b_*.2 ≤ b₁.2` and `0 ≤ b_*.1` with `0 < n'.1, 0 ≤ n'.2`
  (`Papers.arxiv_2510_04123.step3c_ii_bstar_mem_omegaMax`), falling back to `Ob₂ ∩ l₁`
  (`Papers.arxiv_2510_04123.step3c_ii_fallback_mem_omegaMax`) otherwise.
