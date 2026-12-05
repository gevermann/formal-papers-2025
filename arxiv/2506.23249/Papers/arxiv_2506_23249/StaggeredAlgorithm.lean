/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.DiscreteWeakFormulation
public import Papers.arxiv_2506_23249.OptimalLengthScale

/-!
# Staggered Algorithm, Parameter Calibration, and Adaptive Mesh Refinement

Formalization of Section 4 (`\label{rd}`, lines 555–842) of Fernando and Mallikarjunaiah
(`arXiv:2506.23249v1`, `P2-MPF-SMM.tex`): mesh-dependent parameter
calibration (`\eqref{eq:eta_calib}`, `\eqref{eq:alpha_calib}`, Table `\ref{tab:param_calib}`),
the staggered Picard-type alternating solver with linear-elastic initialization, guarded
`L^2(\Omega)` relative convergence, and crack-irreversibility clamping (`Algorithm 1`), adaptive
mesh refinement (AMR) element marking and dyadic termination, and the anti-plane shear Mode-III
edge-crack boundary configuration (`\label{fig:crackdomain}`).

## Main declarations

- **Parameter calibration and discrepancy analysis**: `etaCalib`, `etaCalibRepaired`, `deltaCalib`,
  `optimalGlobalXi_etaCalib_eq_ten_h`, `optimalGlobalXi_etaCalib_ne_five_h`,
  `optimalLocalXi_etaCalib_eq_ten_h_ae`, `optimalGlobalXi_etaCalibRepaired_eq_five_h`,
  `eq_etaCalibRepaired_iff_optimalGlobalXi_eq_five_h`,
  `optimalLocalXi_etaCalibRepaired_eq_five_h_ae`, `etaCalib_comp_deltaCalib`,
  `etaCalibRepaired_comp_deltaCalib`, `deltaCalib_scaling`, `table1_delta_ratios`.
- **Staggered algorithm, guarded `L^2(\Omega)` convergence, irreversibility clamping, and AMR**:
  `IsLinearInitStep`, `existsUnique_isLinearInitStep`, `projectIrreversible`,
  `projectIrreversible_le_old`, `projectIrreversible_mem_Icc`, `projectIrreversible_idempotent`,
  `IsStaggeredStep`, `existsUnique_isStaggeredStep_of_elasticDriving`, `l2SqNorm`, `relL2Error`,
  `IsStaggeredConverged`, `isStaggeredConverged_fixedPoint`, `IsStaggeredConverged.norm_diff_lt`,
  `isMarkedForRefinement`, `amr_halving_terminates`, `amr_unitSquare_four_levels`.
- **Anti-plane shear edge-crack boundary geometry and witnesses**: `gamma1Bottom`, `gamma2Right`,
  `gamma3TopLoaded`, `gamma4Left`, `gammaCrack`, `gammaCrackTikz`, `modeIIIDirichletData`,
  `gamma_segments_disjoint`, `modeIIIDirichletData_top_left`, `modeIIIDirichletData_top_right`,
  `modeIIIDirichletData_odd_symm`, `unitSquareMesh_modeIII_linearInit_witness`,
  `unitSquareOpen_staggeredConverged_const_one`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- Section 4.1 parameter calibration `\eqref{eq:eta_calib}`, `\eqref{eq:alpha_calib}`, and
  Table `\ref{tab:param_calib}` (lines 563–590, 787): `etaCalib`, `etaCalibRepaired`, `deltaCalib`,
  `optimalGlobalXi_etaCalib_eq_ten_h`, `optimalGlobalXi_etaCalibRepaired_eq_five_h`,
  `etaCalib_comp_deltaCalib`, `deltaCalib_scaling`, `table1_delta_ratios`.
- Section 4.2 staggered solver (`Algorithm 1`, lines 594–645), linear initialization (`\beta = 0`,
  `\varphi_0 = 1`, line 600), and crack-irreversibility clamping (line 561):
  `IsLinearInitStep`, `existsUnique_isLinearInitStep`, `projectIrreversible`, `IsStaggeredStep`,
  `existsUnique_isStaggeredStep_of_elasticDriving`, `relL2Error`, `IsStaggeredConverged`.
- Adaptive mesh refinement (`Algorithm 1`, lines 625–638; Section 4.5, lines 783–788):
  `isMarkedForRefinement`, `amr_halving_terminates`, `amr_unitSquare_four_levels`.
- Section 4.3 Mode-III edge-crack setup and TikZ schematic (`\label{fig:crackdomain}`,
  lines 648–690): `gamma1Bottom`, `gamma2Right`, `gamma3TopLoaded`, `gamma4Left`, `gammaCrack`,
  `gammaCrackTikz`, `modeIIIDirichletData`, `gamma_segments_disjoint`,
  `modeIIIDirichletData_top_left`, `modeIIIDirichletData_top_right`,
  `modeIIIDirichletData_odd_symm`.

## Formalization notes

- **Far-field length-scale factor in `\eqref{eq:eta_calib}` and `\eta` column of
  Table `\ref{tab:param_calib}` (lines 566–589)**: Section 4.1 (line 566) states that assigning the
  intact far-field length scale `\xi = 5 h` at `\varphi = 1`, `\|\nabla\varphi\| = 0` yields
  `\eta = 100 h^2 c_v \delta / G_c` (`\eqref{eq:eta_calib}`). Evaluating `optimalGlobalXi` and
  `optimalLocalXi` on the undamaged Sobolev state `TauCeti.W1p.const 1` at `etaCalib` gives
  `\xi^* = 10 h \ne 5 h` (`optimalGlobalXi_etaCalib_eq_ten_h`, `optimalGlobalXi_etaCalib_ne_five_h`,
  `optimalLocalXi_etaCalib_eq_ten_h_ae`, consistent with `10 h` on line 787), whereas `\xi^* = 5 h`
  uniquely requires the prefactor `25` (`etaCalibRepaired`,
  `eq_etaCalibRepaired_iff_optimalGlobalXi_eq_five_h`). Furthermore, substituting
  `\eqref{eq:alpha_calib}` (`\delta = 3 G_c / (96 c_v h^2)`) into `\eqref{eq:eta_calib}` gives the
  mesh-independent ratio `\eta = 100 / 32 = 3.125 \ne 9.36` (`etaCalib_comp_deltaCalib`), whereas
  Table `\ref{tab:param_calib}` lists `9.36` across all three meshes (`h = 0.008, 0.004, 0.002`).
-/

namespace Papers.arxiv_2506_23249

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace Topology

local instance instIsFiniteMeasureUnitSquareOpenStaggered :
    IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩

/-! ### Parameter Calibration and Far-Field / Table-1 Discrepancy Analysis -/

section ParameterCalibration

/-- Far-field calibration `\eta = 100 h^2 c_v \delta / G_c` as printed in `\eqref{eq:eta_calib}`
(corresponding to `\xi^* = 10 h` in the undamaged far field). -/
def etaCalib (h cv delta Gc : ℝ) : ℝ := 100 * h ^ 2 * cv * delta / Gc

/-- Defining formula for `etaCalib`. -/
theorem etaCalib_def (h cv delta Gc : ℝ) :
    etaCalib h cv delta Gc = 100 * h ^ 2 * cv * delta / Gc := rfl

/-- Repaired far-field calibration `\eta = 25 h^2 c_v \delta / G_c` realizing the stated
far-field assignment `\xi^* = 5 h` at `\varphi = 1`, `\nabla\varphi = 0` (line 566). -/
def etaCalibRepaired (h cv delta Gc : ℝ) : ℝ := 25 * h ^ 2 * cv * delta / Gc

/-- Defining formula for `etaCalibRepaired`. -/
theorem etaCalibRepaired_def (h cv delta Gc : ℝ) :
    etaCalibRepaired h cv delta Gc = 25 * h ^ 2 * cv * delta / Gc := rfl

/-- Crack-tip penalty calibration `\delta = 3 G_c / (96 c_v h^2)` (`\eqref{eq:alpha_calib}`). -/
def deltaCalib (Gc cv h : ℝ) : ℝ := 3 * Gc / (96 * cv * h ^ 2)

/-- Defining formula for `deltaCalib`. -/
theorem deltaCalib_def (Gc cv h : ℝ) :
    deltaCalib Gc cv h = 3 * Gc / (96 * cv * h ^ 2) := rfl

/-- Evaluating `optimalGlobalXi` on `unitSquareOpen` at the undamaged Sobolev field
`TauCeti.W1p.const 1` under `etaCalib` yields `10 * h`. -/
theorem optimalGlobalXi_etaCalib_eq_ten_h {Gc cv delta h : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 ≤ h) :
    optimalGlobalXi unitSquareOpen Gc cv (etaCalib h cv delta Gc) delta
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) = 10 * h := by
  rw [optimalGlobalXi_unitSquareOpen_const_one hcv hdelta, etaCalib_def]
  have hsq : Gc * (100 * h ^ 2 * cv * delta / Gc) / (cv * delta) = (10 * h) ^ 2 := by
    field_simp [hGc.ne', hcv.ne', hdelta.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Genuine-carrier refutation of the prose claim on line 566–568: for any `h > 0`, evaluating
`optimalGlobalXi` on the undamaged Sobolev state `TauCeti.W1p.const 1` at `etaCalib` yields
`10 * h ≠ 5 * h`. -/
theorem optimalGlobalXi_etaCalib_ne_five_h {Gc cv delta h : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 < h) :
    optimalGlobalXi unitSquareOpen Gc cv (etaCalib h cv delta Gc) delta
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) ≠ 5 * h := by
  rw [optimalGlobalXi_etaCalib_eq_ten_h hGc hcv hdelta hh.le]
  linarith

/-- Almost-everywhere evaluation of `optimalLocalXi` on `unitSquareOpen` at the undamaged Sobolev
field `TauCeti.W1p.const 1` under `etaCalib`, yielding `10 * h`. -/
theorem optimalLocalXi_etaCalib_eq_ten_h_ae {Gc cv delta h : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 ≤ h) :
    optimalLocalXi Gc cv (etaCalib h cv delta Gc) (fun _ ↦ delta)
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) =ᵐ[
      volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 10 * h := by
  refine (optimalLocalXi_unitSquareOpen_const_one (Gc := Gc) (eta := etaCalib h cv delta Gc)
    hcv hdelta).mono fun x hx ↦ ?_
  dsimp only at hx ⊢
  rw [hx, etaCalib_def]
  have hsq : Gc * (100 * h ^ 2 * cv * delta / Gc) / (cv * delta) = (10 * h) ^ 2 := by
    field_simp [hGc.ne', hcv.ne', hdelta.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Repaired evaluation: under `etaCalibRepaired`, `optimalGlobalXi` on `unitSquareOpen` at the
undamaged Sobolev state `TauCeti.W1p.const 1` equals `5 * h`. -/
theorem optimalGlobalXi_etaCalibRepaired_eq_five_h {Gc cv delta h : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 ≤ h) :
    optimalGlobalXi unitSquareOpen Gc cv (etaCalibRepaired h cv delta Gc) delta
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) = 5 * h := by
  rw [optimalGlobalXi_unitSquareOpen_const_one hcv hdelta, etaCalibRepaired_def]
  have hsq : Gc * (25 * h ^ 2 * cv * delta / Gc) / (cv * delta) = (5 * h) ^ 2 := by
    field_simp [hGc.ne', hcv.ne', hdelta.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Uniqueness of the repaired far-field calibration: among nonnegative `\eta \ge 0`,
`optimalGlobalXi` on the undamaged unit square equals `5 * h` if and only if
`\eta = etaCalibRepaired h cv delta Gc`. -/
theorem eq_etaCalibRepaired_iff_optimalGlobalXi_eq_five_h {Gc cv delta h eta : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 ≤ h) (heta : 0 ≤ eta) :
    optimalGlobalXi unitSquareOpen Gc cv eta delta
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) = 5 * h ↔
      eta = etaCalibRepaired h cv delta Gc := by
  refine ⟨fun hopt ↦ ?_, fun heq ↦ heq ▸
    optimalGlobalXi_etaCalibRepaired_eq_five_h hGc hcv hdelta hh⟩
  rw [optimalGlobalXi_unitSquareOpen_const_one hcv hdelta] at hopt
  have hsq : Gc * eta / (cv * delta) = (5 * h) ^ 2 := by
    rw [← hopt, Real.sq_sqrt (div_nonneg (mul_nonneg hGc.le heta) (mul_pos hcv hdelta).le)]
  have hmul : Gc * eta = (5 * h) ^ 2 * (cv * delta) :=
    (div_eq_iff (mul_pos hcv hdelta).ne').mp hsq
  rw [etaCalibRepaired_def, eq_div_iff hGc.ne']
  linarith

/-- Almost-everywhere evaluation of `optimalLocalXi` on `unitSquareOpen` at the undamaged Sobolev
field `TauCeti.W1p.const 1` under `etaCalibRepaired`, yielding `5 * h`. -/
theorem optimalLocalXi_etaCalibRepaired_eq_five_h_ae {Gc cv delta h : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hdelta : 0 < delta) (hh : 0 ≤ h) :
    optimalLocalXi Gc cv (etaCalibRepaired h cv delta Gc) (fun _ ↦ delta)
      (TauCeti.W1p.const 1 : H1Space unitSquareOpen) =ᵐ[
      volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 5 * h := by
  refine (optimalLocalXi_unitSquareOpen_const_one (Gc := Gc) (eta := etaCalibRepaired h cv delta Gc)
    hcv hdelta).mono fun x hx ↦ ?_
  dsimp only at hx ⊢
  rw [hx, etaCalibRepaired_def]
  have hsq : Gc * (25 * h ^ 2 * cv * delta / Gc) / (cv * delta) = (5 * h) ^ 2 := by
    field_simp [hGc.ne', hcv.ne', hdelta.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Substituting `deltaCalib` (`\eqref{eq:alpha_calib}`) into `etaCalib` (`\eqref{eq:eta_calib}`)
yields the mesh-independent ratio `100 / 32 = 3.125`, which strictly differs from the value `9.36`
reported in Table `\ref{tab:param_calib}`. -/
theorem etaCalib_comp_deltaCalib {Gc cv h : ℝ} (hGc : Gc ≠ 0) (hcv : cv ≠ 0) (hh : h ≠ 0) :
    etaCalib h cv (deltaCalib Gc cv h) Gc = 100 / 32 ∧
      etaCalib h cv (deltaCalib Gc cv h) Gc ≠ (936 / 100 : ℝ) := by
  have heq : etaCalib h cv (deltaCalib Gc cv h) Gc = 100 / 32 := by
    rw [etaCalib_def, deltaCalib_def]; field_simp [hGc, hcv, hh]; ring
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Substituting `deltaCalib` into `etaCalibRepaired` yields the mesh-independent ratio
`25 / 32 = 0.78125`. -/
theorem etaCalibRepaired_comp_deltaCalib {Gc cv h : ℝ}
    (hGc : Gc ≠ 0) (hcv : cv ≠ 0) (hh : h ≠ 0) :
    etaCalibRepaired h cv (deltaCalib Gc cv h) Gc = 25 / 32 := by
  rw [etaCalibRepaired_def, deltaCalib_def]; field_simp [hGc, hcv, hh]; ring

/-- Halving the mesh size `h ↦ h / 2` quadruples `deltaCalib`. -/
theorem deltaCalib_scaling (Gc cv h : ℝ) :
    deltaCalib Gc cv (h / 2) = 4 * deltaCalib Gc cv h := by
  rw [deltaCalib_def, deltaCalib_def]; ring

/-- Quadrupling progression of `deltaCalib` across `h = 0.008, 0.004, 0.002` in
Table `\ref{tab:param_calib}`. -/
theorem table1_delta_ratios (Gc cv : ℝ) :
    deltaCalib Gc cv (4 / 1000) = 4 * deltaCalib Gc cv (8 / 1000) ∧
      deltaCalib Gc cv (2 / 1000) = 4 * deltaCalib Gc cv (4 / 1000) ∧
      (493.75 : ℝ) * 4 = 1975 ∧ (1975 : ℝ) * 4 = 7900 := by
  have h1 : (4 : ℝ) / 1000 = (8 / 1000) / 2 := by norm_num
  have h2 : (2 : ℝ) / 1000 = (4 / 1000) / 2 := by norm_num
  exact ⟨by rw [h1, deltaCalib_scaling], by rw [h2, deltaCalib_scaling], by norm_num, by norm_num⟩

end ParameterCalibration

/-! ### Staggered Iterative Algorithm, Guarded `L^2` Convergence, and AMR Termination -/

section StaggeredAndAMR

/-- Linear-elastic mechanical initialization (`Algorithm 1`, line 600): solving the discrete
mechanical weak equation at `\beta = 0` (`\alpha = 1`) with undamaged `\varphi_0 = 1`. -/
def IsLinearInitStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : PlanarE2 → ℝ) (μ κ₀ : ℝ) (Φ_init : PlanarE2 → ℝ) : Prop :=
  let _ := M.isFiniteMeasure_domain
  IsPicardMechStep M B g μ 1 0 κ₀ 0 (TauCeti.W1p.const 1) Φ_init

/-- Existence and uniqueness of the linear-elastic initialization `Φ_init` (`\beta = 0`,
`\varphi_0 = 1`) on any preconnected mesh domain with at least one Dirichlet node. -/
theorem existsUnique_isLinearInitStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2)) (hD : M.dirichletNodes.Nonempty)
    (g : PlanarE2 → ℝ) {μ κ₀ : ℝ} (hμ : 0 < μ) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) :
    ∃! Φ_init : PlanarE2 → ℝ, IsLinearInitStep M B g μ κ₀ Φ_init := by
  let _ := M.isFiniteMeasure_domain
  have hval1 : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space M.domain) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (M.domain : Set PlanarE2)) (1 : ℝ)
  have hgrad0 : (TauCeti.W1p.gradient (0 : H1Space M.domain) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
  exact existsUnique_isPicardMechStep hconn hD g hμ zero_lt_one le_rfl hκ₀ hκ₁ le_rfl
    (hval1.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num)
    (hgrad0.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num)

/-- Pointwise crack-irreversibility and small-threshold clamping projection (Section 4, line 561
and Section 2.3.2, lines 437–441): clamps `\min(\varphi_{\mathrm{cand}}, \varphi_{\mathrm{old}})`
to `0` below `varkappa`. -/
def projectIrreversible (varkappa : ℝ) (φ_old φ_cand : PlanarE2 → ℝ) (x : PlanarE2) : ℝ :=
  if min (φ_cand x) (φ_old x) < varkappa then 0 else min (φ_cand x) (φ_old x)

/-- Defining formula for `projectIrreversible`. -/
theorem projectIrreversible_def (varkappa : ℝ) (φ_old φ_cand : PlanarE2 → ℝ) (x : PlanarE2) :
    projectIrreversible varkappa φ_old φ_cand x =
      if min (φ_cand x) (φ_old x) < varkappa then 0 else min (φ_cand x) (φ_old x) := rfl

/-- Pointwise irreversibility bound `projectIrreversible varkappa φ_old φ_cand x ≤ φ_old x`
whenever `0 ≤ φ_old x`. -/
theorem projectIrreversible_le_old (varkappa : ℝ) {φ_old φ_cand : PlanarE2 → ℝ} {x : PlanarE2}
    (hold : 0 ≤ φ_old x) :
    projectIrreversible varkappa φ_old φ_cand x ≤ φ_old x := by
  rw [projectIrreversible_def]; split_ifs
  · exact hold
  · exact min_le_right _ _

/-- Invariance of `[0, 1]` under `projectIrreversible` when `0 ≤ varkappa` and
`φ_old x ∈ [0, 1]`. -/
theorem projectIrreversible_mem_Icc {varkappa : ℝ} (hv : 0 ≤ varkappa)
    {φ_old φ_cand : PlanarE2 → ℝ} {x : PlanarE2}
    (hold0 : 0 ≤ φ_old x) (hold1 : φ_old x ≤ 1) :
    projectIrreversible varkappa φ_old φ_cand x ∈ Set.Icc 0 1 := by
  refine ⟨?_, (projectIrreversible_le_old varkappa hold0).trans hold1⟩
  rw [projectIrreversible_def]; split_ifs with hlt
  · exact le_rfl
  · exact hv.trans (not_lt.mp hlt)

/-- Irreversible zero-pinning: once `φ_old x < varkappa` (in particular once `φ_old x = 0` for
`0 < varkappa`), `projectIrreversible` remains `0` for every candidate update `φ_cand`. -/
theorem projectIrreversible_eq_zero_of_old_lt {varkappa : ℝ}
    {φ_old : PlanarE2 → ℝ} (φ_cand : PlanarE2 → ℝ) {x : PlanarE2} (hlt : φ_old x < varkappa) :
    projectIrreversible varkappa φ_old φ_cand x = 0 := by
  rw [projectIrreversible_def]; split_ifs with hmin
  · rfl
  · exfalso; linarith [min_le_right (φ_cand x) (φ_old x)]

/-- Idempotence of `projectIrreversible` with respect to the previous converged state `φ_old` when
`0 ≤ varkappa`. -/
theorem projectIrreversible_idempotent {varkappa : ℝ} (hv : 0 ≤ varkappa)
    (φ_old φ_cand : PlanarE2 → ℝ) (x : PlanarE2) :
    projectIrreversible varkappa φ_old (projectIrreversible varkappa φ_old φ_cand) x =
      projectIrreversible varkappa φ_old φ_cand x := by
  rw [projectIrreversible_def, projectIrreversible_def]
  split_ifs with h1 h2 h3
  · rfl
  · exact le_antisymm (min_le_left 0 (φ_old x)) (hv.trans (not_lt.mp h2))
  · exfalso; exact h1 (by rwa [min_eq_left (min_le_right _ _)] at h3)
  · exact min_eq_left (min_le_right _ _)

/-- One coupled staggered iteration step (`Algorithm 1`, lines 612–615, coupled with the
irreversibility projection of line 561): sequentially solves the mechanical Picard step for
`Φ_curr` using `(Φ_prev, φ_prev)`, solves the phase-field Picard step for `φ_cand` using the
newly computed `Φ_curr`, and projects `φ_proj = projectIrreversible varkappa φ_old φ_cand`. -/
def IsStaggeredStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : PlanarE2 → ℝ) (μ α β κ₀ Gc cv varkappa : ℝ) (xiField φ_old : PlanarE2 → ℝ)
    (Φ_prev φ_prev : H1Space M.domain)
    (step : (PlanarE2 → ℝ) × (PlanarE2 → ℝ) × (PlanarE2 → ℝ)) : Prop :=
  ∃ hmech : IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev step.1,
    IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField
      (feSpace.toW1p M B ⟨step.1, hmech.1.1⟩) φ_prev step.2.1 ∧
    step.2.2 = projectIrreversible varkappa φ_old step.2.1

/-- Existence and uniqueness of the coupled staggered iteration triple `(Φ_curr, φ_cand, φ_proj)`
whenever the newly computed mechanical iterate `Φ_curr` produces positive elastic driving. -/
theorem existsUnique_isStaggeredStep_of_elasticDriving {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2)) (hD : M.dirichletNodes.Nonempty)
    (g : PlanarE2 → ℝ) {μ α β κ₀ Gc cv varkappa xi_min xi_max G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ < 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min) (hG : 0 ≤ G_max)
    {xiField : PlanarE2 → ℝ} (φ_old : PlanarE2 → ℝ)
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    {Φ_prev φ_prev : H1Space M.domain}
    (hφ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max)
    (hdrive : ∀ (Φ_curr : PlanarE2 → ℝ)
      (hmech : IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev Φ_curr),
      0 < ∫ x in (M.domain : Set PlanarE2),
        regStrainDensity α β κ₀
          (TauCeti.W1p.gradient (feSpace.toW1p M B ⟨Φ_curr, hmech.1.1⟩) x)
          (TauCeti.W1p.value φ_prev x)) :
    ∃! step : (PlanarE2 → ℝ) × (PlanarE2 → ℝ) × (PlanarE2 → ℝ),
      IsStaggeredStep M B g μ α β κ₀ Gc cv varkappa xiField φ_old Φ_prev φ_prev step := by
  obtain ⟨Φ_curr, hΦ_step, hΦ_uniq⟩ :=
    existsUnique_isPicardMechStep hconn hD g hμ hα hβ.le hκ₀ hκ₁.le hG hφ hΦ
  obtain ⟨φ_cand, hφ_step, hφ_uniq⟩ :=
    existsUnique_isPicardPhaseFieldStep_of_elasticDriving hconn hμ hα hβ hκ₀ hκ₁ hGc hcv hxi_min
      hxi_meas hxi_bounds (hdrive Φ_curr hΦ_step)
  refine ⟨(Φ_curr, φ_cand, projectIrreversible varkappa φ_old φ_cand),
    ⟨hΦ_step, hφ_step, rfl⟩, ?_⟩
  rintro ⟨Φ', φ', φp'⟩ ⟨hΦ', hφ', hproj'⟩
  have heqΦ : Φ' = Φ_curr := hΦ_uniq Φ' hΦ'
  subst heqΦ
  have heqφ : φ' = φ_cand := hφ_uniq φ' hφ'
  subst heqφ
  exact Prod.ext rfl (Prod.ext rfl hproj')

/-- Squared `L^2(\Omega)` norm of a Sobolev function `u : H1Space Ω`. -/
def l2SqNorm (Ω : Opens PlanarE2) (u : H1Space Ω) : ℝ :=
  ∫ x in (Ω : Set PlanarE2), (TauCeti.W1p.value u x) ^ 2

/-- Defining formula for `l2SqNorm`. -/
theorem l2SqNorm_def (Ω : Opens PlanarE2) (u : H1Space Ω) :
    l2SqNorm Ω u = ∫ x in (Ω : Set PlanarE2), (TauCeti.W1p.value u x) ^ 2 := rfl

/-- Nonnegativity of `l2SqNorm`. -/
theorem l2SqNorm_nonneg (Ω : Opens PlanarE2) (u : H1Space Ω) : 0 ≤ l2SqNorm Ω u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Relative `L^2(\Omega)` error `‖u_curr - u_prev‖_{L^2(\Omega)} / ‖u_curr‖_{L^2(\Omega)}` on
`H1Space Ω` (`Algorithm 1`, lines 617–618). -/
def relL2Error (Ω : Opens PlanarE2) (u_prev u_curr : H1Space Ω) : ℝ :=
  Real.sqrt (l2SqNorm Ω (u_curr - u_prev)) / Real.sqrt (l2SqNorm Ω u_curr)

/-- Defining formula for `relL2Error`. -/
theorem relL2Error_def (Ω : Opens PlanarE2) (u_prev u_curr : H1Space Ω) :
    relL2Error Ω u_prev u_curr =
      Real.sqrt (l2SqNorm Ω (u_curr - u_prev)) / Real.sqrt (l2SqNorm Ω u_curr) := rfl

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg (Ω : Opens PlanarE2) (u_prev u_curr : H1Space Ω) :
    0 ≤ relL2Error Ω u_prev u_curr :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Vanishing of `relL2Error` at an exact fixed point `u_prev = u_curr`. -/
@[simp] theorem relL2Error_self (Ω : Opens PlanarE2) (u : H1Space Ω) :
    relL2Error Ω u u = 0 := by
  rw [relL2Error_def, sub_self, l2SqNorm_def]
  have hv0 : (TauCeti.W1p.value (0 : H1Space Ω) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun _ ↦ 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
  have hae : (fun x ↦ (TauCeti.W1p.value (0 : H1Space Ω) x) ^ 2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun _ ↦ (0 : ℝ) :=
    hv0.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num
  rw [integral_congr_ae hae, integral_zero, Real.sqrt_zero, zero_div]

/-- Guarded staggered convergence criterion (`Algorithm 1`, lines 617–620): requires strictly
positive `L^2(\Omega)` denominators `0 < l2SqNorm Ω Φ_curr` and `0 < l2SqNorm Ω φ_curr` so the
relative error quotients cannot hold vacuously via division by zero. -/
def IsStaggeredConverged (Ω : Opens PlanarE2)
    (Φ_prev Φ_curr φ_prev φ_curr : H1Space Ω) (tol : ℝ) : Prop :=
  0 < l2SqNorm Ω Φ_curr ∧
    0 < l2SqNorm Ω φ_curr ∧
    relL2Error Ω Φ_prev Φ_curr < tol ∧
    relL2Error Ω φ_prev φ_curr < tol

/-- Defining formula for `IsStaggeredConverged`. -/
theorem isStaggeredConverged_def (Ω : Opens PlanarE2)
    (Φ_prev Φ_curr φ_prev φ_curr : H1Space Ω) (tol : ℝ) :
    IsStaggeredConverged Ω Φ_prev Φ_curr φ_prev φ_curr tol =
      (0 < l2SqNorm Ω Φ_curr ∧ 0 < l2SqNorm Ω φ_curr ∧
        relL2Error Ω Φ_prev Φ_curr < tol ∧ relL2Error Ω φ_prev φ_curr < tol) := rfl

/-- Characterization of `IsStaggeredConverged`. -/
@[simp, grind =] theorem isStaggeredConverged_iff {Ω : Opens PlanarE2}
    {Φ_prev Φ_curr φ_prev φ_curr : H1Space Ω} {tol : ℝ} :
    IsStaggeredConverged Ω Φ_prev Φ_curr φ_prev φ_curr tol ↔
      0 < l2SqNorm Ω Φ_curr ∧ 0 < l2SqNorm Ω φ_curr ∧
        relL2Error Ω Φ_prev Φ_curr < tol ∧ relL2Error Ω φ_prev φ_curr < tol := Iff.rfl

/-- Guarded staggered convergence implies `0 < tol` and genuine denominator-free `L^2(\Omega)`
error bounds `‖Φ_curr - Φ_prev‖_{L^2} < tol * ‖Φ_curr‖_{L^2}` and
`‖φ_curr - φ_prev‖_{L^2} < tol * ‖φ_curr‖_{L^2}`. -/
theorem IsStaggeredConverged.norm_diff_lt {Ω : Opens PlanarE2}
    {Φ_prev Φ_curr φ_prev φ_curr : H1Space Ω} {tol : ℝ}
    (h : IsStaggeredConverged Ω Φ_prev Φ_curr φ_prev φ_curr tol) :
    0 < tol ∧
      Real.sqrt (l2SqNorm Ω (Φ_curr - Φ_prev)) < tol * Real.sqrt (l2SqNorm Ω Φ_curr) ∧
      Real.sqrt (l2SqNorm Ω (φ_curr - φ_prev)) < tol * Real.sqrt (l2SqNorm Ω φ_curr) := by
  rcases h with ⟨hΦ_pos, hφ_pos, hΦ_err, hφ_err⟩
  have htol : 0 < tol := (relL2Error_nonneg Ω Φ_prev Φ_curr).trans_lt hΦ_err
  rw [relL2Error_def, div_lt_iff₀ (Real.sqrt_pos.mpr hΦ_pos)] at hΦ_err
  rw [relL2Error_def, div_lt_iff₀ (Real.sqrt_pos.mpr hφ_pos)] at hφ_err
  exact ⟨htol, hΦ_err, hφ_err⟩

/-- Any nontrivial fixed point `(Φ, φ)` (`0 < l2SqNorm Ω Φ`, `0 < l2SqNorm Ω φ`) satisfies
`IsStaggeredConverged` for every positive tolerance `tol > 0`. -/
theorem isStaggeredConverged_fixedPoint {Ω : Opens PlanarE2}
    {Φ φ : H1Space Ω} (hΦ : 0 < l2SqNorm Ω Φ) (hφ : 0 < l2SqNorm Ω φ)
    {tol : ℝ} (htol : 0 < tol) :
    IsStaggeredConverged Ω Φ Φ φ φ tol := by
  rw [isStaggeredConverged_iff, relL2Error_self, relL2Error_self]
  exact ⟨hΦ, hφ, htol, htol⟩

/-- Adaptive mesh refinement (AMR) element-marking predicate (`Algorithm 1`, line 630). -/
def isMarkedForRefinement (ξ_e ξ_refine h_e h_min : ℝ) : Prop :=
  ξ_e < ξ_refine ∧ h_min < h_e

/-- Defining formula for `isMarkedForRefinement`. -/
theorem isMarkedForRefinement_def (ξ_e ξ_refine h_e h_min : ℝ) :
    isMarkedForRefinement ξ_e ξ_refine h_e h_min = (ξ_e < ξ_refine ∧ h_min < h_e) := rfl

/-- Characterization of `isMarkedForRefinement`. -/
@[simp, grind =] theorem isMarkedForRefinement_iff {ξ_e ξ_refine h_e h_min : ℝ} :
    isMarkedForRefinement ξ_e ξ_refine h_e h_min ↔ ξ_e < ξ_refine ∧ h_min < h_e := Iff.rfl

/-- Finite termination of dyadic AMR bisection (`0 < h_0 / 2^K ≤ h_{\min}`): for any initial
element size `h_0 > 0` and minimum threshold `h_{\min} > 0`, after finitely many halvings `K` the
positive refined size `h_0 / 2^K` satisfies `h_0 / 2^K ≤ h_{\min}` and no element can be marked for
further refinement regardless of `ξ_e` and `ξ_refine`. -/
theorem amr_halving_terminates {h₀ h_min : ℝ} (hh₀ : 0 < h₀) (hh_min : 0 < h_min) :
    ∃ K : ℕ, 0 < h₀ / (2 : ℝ) ^ K ∧ h₀ / (2 : ℝ) ^ K ≤ h_min ∧
      ∀ ξ_e ξ_refine : ℝ, ¬ isMarkedForRefinement ξ_e ξ_refine (h₀ / (2 : ℝ) ^ K) h_min := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (h₀ / h_min) (by norm_num : (1 : ℝ) < 2)
  have hle : h₀ / (2 : ℝ) ^ K ≤ h_min := by
    rw [div_lt_iff₀ hh_min] at hK; rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨K, div_pos hh₀ (by positivity), hle, fun _ _ hm ↦ not_lt_of_ge hle hm.2⟩

/-- Four-level AMR hierarchy and conventional `10 h` bounds from Section 4.5 (lines 783–788):
starting from `h_0 = 1 / 2^6 = 0.015625` with `K = 4` dyadic refinements reaches
`h_{\min} = 1 / 2^{10} = 0.0009765625`, where `10 h_0 = 0.15625` and `10 h_{\min} = 0.009765625`. -/
theorem amr_unitSquare_four_levels (ξ_e ξ_refine : ℝ) :
    (1 / (2 : ℝ) ^ 6 : ℝ) = (0.015625 : ℝ) ∧
      ((1 / (2 : ℝ) ^ 6) / (2 : ℝ) ^ 4 = 1 / (2 : ℝ) ^ 10) ∧
      10 * (1 / (2 : ℝ) ^ 6 : ℝ) = (0.15625 : ℝ) ∧
      10 * (1 / (2 : ℝ) ^ 10 : ℝ) = (0.009765625 : ℝ) ∧
      ¬ isMarkedForRefinement ξ_e ξ_refine ((1 / (2 : ℝ) ^ 6) / (2 : ℝ) ^ 4)
        (1 / (2 : ℝ) ^ 10) := by
  have heq : (1 / (2 : ℝ) ^ 6) / (2 : ℝ) ^ 4 = 1 / (2 : ℝ) ^ 10 := by norm_num
  exact ⟨by norm_num, heq, by norm_num, by norm_num, fun hm ↦ not_lt_of_ge heq.le hm.2⟩

end StaggeredAndAMR

/-! ### Anti-Plane Shear Edge-Crack Problem Setup (`\label{fig:crackdomain}`) and Witnesses -/

section EdgeCrackSetupAndWitnesses

/-- Bottom boundary segment `\Gamma_1 = [0, 1] \times \{0\}` (`\label{fig:crackdomain}`). -/
def gamma1Bottom : Set PlanarE2 := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}

/-- Right boundary segment `\Gamma_2 = \{1\} \times [0, 1]` (`\label{fig:crackdomain}`). -/
def gamma2Right : Set PlanarE2 := {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Actively loaded top boundary `\Gamma_3 = ((0, 1/2) \cup (1/2, 1)) \times \{1\}`
(Section 4.3, lines 650–656). -/
def gamma3TopLoaded : Set PlanarE2 :=
  {x | ((0 < x 0 ∧ x 0 < 1 / 2) ∨ (1 / 2 < x 0 ∧ x 0 < 1)) ∧ x 1 = 1}

/-- Left boundary segment `\Gamma_4 = \{0\} \times [0, 1]` (`\label{fig:crackdomain}`). -/
def gamma4Left : Set PlanarE2 := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Pre-existing vertical edge crack `\Gamma_c = \{1/2\} \times [y_{\mathrm{tip}}, 1]`
emanating from the top boundary midpoint `(1/2, 1)`. -/
def gammaCrack (yTip : ℝ) : Set PlanarE2 := {x | x 0 = 1 / 2 ∧ yTip ≤ x 1 ∧ x 1 ≤ 1}

/-- Rescaled TikZ schematic crack segment `\{1/2\} \times [23/40, 19/20]` drawn in `[0, 4]^2` as
`(2, 3.8) -- (2, 2.3)` in Figure `\ref{fig:crackdomain}` (line 684). -/
def gammaCrackTikz : Set PlanarE2 := {x | x 0 = 1 / 2 ∧ 23 / 40 ≤ x 1 ∧ x 1 ≤ 19 / 20}

/-- Mode-III opposing anti-plane Dirichlet boundary datum on `\Gamma_3` (`-c t` on the left half
`x_0 < 1/2`, `+c t` on the right half `x_0 > 1/2`, lines 651–655). -/
def modeIIIDirichletData (c t : ℝ) (x : PlanarE2) : ℝ :=
  if x 0 < 1 / 2 then -c * t else c * t

/-- Defining formula for `modeIIIDirichletData`. -/
theorem modeIIIDirichletData_def (c t : ℝ) (x : PlanarE2) :
    modeIIIDirichletData c t x = if x 0 < 1 / 2 then -c * t else c * t := rfl

/-- Geometric disjointness of the boundary segments and vertical edge crack in `[0, 1]^2`. -/
theorem gamma_segments_disjoint (yTip : ℝ) :
    Disjoint gamma1Bottom gamma3TopLoaded ∧
      Disjoint gamma2Right gamma4Left ∧
      Disjoint gamma3TopLoaded (gammaCrack yTip) ∧
      Disjoint (gammaCrack yTip) gamma2Right ∧
      Disjoint (gammaCrack yTip) gamma4Left ∧
      (yTip ≤ 23 / 40 → gammaCrackTikz ⊆ gammaCrack yTip) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hy x hx ↦ ⟨hx.1, hy.trans hx.2.1, hx.2.2.trans (by norm_num)⟩⟩
  · rw [Set.disjoint_left]; intro x hx1 hx3; linarith [hx1.2.2, hx3.2]
  · rw [Set.disjoint_left]; intro x hx2 hx4; linarith [hx2.1, hx4.1]
  · rw [Set.disjoint_left]; intro x hx3 hxc
    rcases hx3.1 with hlt | hgt <;> linarith [hxc.1]
  · rw [Set.disjoint_left]; intro x hxc hx2; linarith [hxc.1, hx2.1]
  · rw [Set.disjoint_left]; intro x hxc hx4; linarith [hxc.1, hx4.1]

/-- Exact Mode-III Dirichlet value `-c t` on the left half `x_0 ≤ 1/2` of `\Gamma_3` (where
`x ∈ gamma3TopLoaded` excludes the crack-mouth midpoint `x_0 = 1/2`). -/
theorem modeIIIDirichletData_top_left (c t : ℝ) {x : PlanarE2}
    (hx : x ∈ gamma3TopLoaded) (hleft : x 0 ≤ 1 / 2) :
    modeIIIDirichletData c t x = -c * t := by
  rcases hx.1 with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · rw [modeIIIDirichletData_def, ite_eq_left_iff]; intro h; exact absurd hlt h
  · linarith

/-- Exact Mode-III Dirichlet value `+c t` on the right half `1/2 ≤ x_0` of `\Gamma_3` (where
`x ∈ gamma3TopLoaded` excludes the crack-mouth midpoint `x_0 = 1/2`). -/
theorem modeIIIDirichletData_top_right (c t : ℝ) {x : PlanarE2}
    (hx : x ∈ gamma3TopLoaded) (hright : 1 / 2 ≤ x 0) :
    modeIIIDirichletData c t x = c * t := by
  rcases hx.1 with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · linarith
  · rw [modeIIIDirichletData_def, ite_eq_right_iff]; intro h; linarith

/-- Odd reflection antisymmetry of `modeIIIDirichletData` across the crack plane `x_0 = 1/2`. -/
theorem modeIIIDirichletData_odd_symm (c t : ℝ) {x : PlanarE2} (hne : x 0 ≠ 1 / 2) :
    modeIIIDirichletData c t (WithLp.toLp 2 ![1 - x 0, x 1]) =
      -modeIIIDirichletData c t x := by
  have hx0 : (WithLp.toLp 2 ![1 - x 0, x 1] : PlanarE2) 0 = 1 - x 0 := rfl
  rw [modeIIIDirichletData_def, modeIIIDirichletData_def, hx0]
  by_cases h1 : 1 - x 0 < 1 / 2 <;> by_cases h2 : x 0 < 1 / 2
  · exfalso; linarith
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]; ring
  · exfalso; rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith

/-- Non-degenerate Mode-III linear-initialization witness on `unitSquareMesh`: for any `c * t ≠ 0`,
`IsLinearInitStep` with `modeIIIDirichletData c t` admits a unique finite element solution
`Φ_init`, and `Φ_init` is non-constant (`Φ_init (0, 1) = -c * t ≠ c * t = Φ_init (1, 1)`). -/
theorem unitSquareMesh_modeIII_linearInit_witness {μ κ₀ c t : ℝ}
    (hμ : 0 < μ) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) (hct : c * t ≠ 0) :
    ∃! Φ_init : PlanarE2 → ℝ,
      IsLinearInitStep unitSquareMesh unitSquareBasis (modeIIIDirichletData c t) μ κ₀ Φ_init ∧
        Φ_init (unitSquareMesh.vertices 3) = -c * t ∧
        Φ_init (unitSquareMesh.vertices 2) = c * t ∧
        Φ_init ≠ 0 := by
  obtain ⟨Φ_init, hinit, huniq⟩ := existsUnique_isLinearInitStep (M := unitSquareMesh)
    (B := unitSquareBasis) isPreconnected_unitSquareOpen ⟨(0 : Fin 4), Finset.mem_univ 0⟩
    (modeIIIDirichletData c t) hμ hκ₀ hκ₁
  have hv3 : Φ_init (unitSquareMesh.vertices 3) = -c * t := by
    rw [hinit.1.2 3 (Finset.mem_univ 3), modeIIIDirichletData_def]
    split_ifs with hlt
    · rfl
    · exfalso; apply hlt; change (0 : ℝ) < 1 / 2; norm_num
  have hv2 : Φ_init (unitSquareMesh.vertices 2) = c * t := by
    rw [hinit.1.2 2 (Finset.mem_univ 2), modeIIIDirichletData_def]
    split_ifs with hlt
    · exfalso; revert hlt; change ¬ (1 : ℝ) < 1 / 2; norm_num
    · rfl
  have hne0 : Φ_init ≠ 0 := fun h0 ↦ hct (by simpa [h0] using hv2.symm)
  exact ⟨Φ_init, ⟨hinit, hv3, hv2, hne0⟩, fun Φ' hΦ' ↦ huniq Φ' hΦ'.1⟩

/-- Non-degenerate guarded staggered-convergence witness on `unitSquareOpen` at the nonzero
Sobolev state `TauCeti.W1p.const 1`. -/
theorem unitSquareOpen_staggeredConverged_const_one {tol : ℝ} (htol : 0 < tol) :
    l2SqNorm unitSquareOpen (TauCeti.W1p.const 1 : H1Space unitSquareOpen) = 1 ∧
      IsStaggeredConverged unitSquareOpen
        (TauCeti.W1p.const 1) (TauCeti.W1p.const 1)
        (TauCeti.W1p.const 1) (TauCeti.W1p.const 1) tol := by
  have hval1 : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) (1 : ℝ)
  have hae : (fun x ↦ (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x) ^ 2)
      =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ (1 : ℝ) :=
    hval1.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num
  have hnorm1 : l2SqNorm unitSquareOpen (TauCeti.W1p.const 1 : H1Space unitSquareOpen) = 1 := by
    rw [l2SqNorm_def, integral_congr_ae hae, setIntegral_const, Measure.real,
      volume_unitSquareOpen_eq_one]
    norm_num
  exact ⟨hnorm1, isStaggeredConverged_fixedPoint (by linarith) (by linarith) htol⟩

end EdgeCrackSetupAndWitnesses

end
end
end Papers.arxiv_2506_23249
