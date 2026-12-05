module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Papers.arxiv_2510_26279.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_26279.AdmmDecomposition
public import Papers.arxiv_2510_26279.AuxiliarySubproblem
public import Papers.arxiv_2510_26279.ChannelModel
public import Papers.arxiv_2510_26279.PhaseShiftApg
public import Papers.arxiv_2510_26279.TruncatedSvd

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# ADMM-APG Fixed-Point Existence and Stationarity

This module formalizes under standard Lean axioms the fixed-point existence, subproblem optimality
consistency, and KKT / Riemannian torus stationarity theorems for Algorithm 1 (`ADMM-APG`) in
Section III-E of Fuying Li, Yajun Wang, Zhuxian Lian, and Wen Chen, *"Efficient Spectral Efficiency
Maximization Design for IRS-aided MIMO Systems"* (`arXiv:2510.26279v1`), building on the iterate
and trajectory definitions in `Papers.arxiv_2510_26279.Defs`.

## Main declarations

* `Papers.arxiv_2510_26279.admmApgStep_subproblem_properties`,
  `Papers.arxiv_2510_26279.fixedPoint_unitModulusProj_colinear`,
  `Papers.arxiv_2510_26279.hasDerivAt_augmentedLagrangian_torus_zero`,
  `Papers.arxiv_2510_26279.admmApgStep_fixedPoint`,
  `Papers.arxiv_2510_26279.sampleAdmmApgInit`,
  `Papers.arxiv_2510_26279.isFeasibleAdmmApgIterate_sampleAdmmApgInit`,
  `Papers.arxiv_2510_26279.sampleAdmmApgDefaultRun_feasible`,
  `Papers.arxiv_2510_26279.hasDerivAt_spectralEfficiency_torus_zero_of_fixedPoint`,
  `Papers.arxiv_2510_26279.exists_admmApgStep_fixedPoint` — unconditional per-step subproblem
  optimality, first-order KKT / Riemannian torus stationarity of both the augmented Lagrangian and
  `spectralEfficiency` at fixed points, concrete sample feasibility witness, and unconditional
  existence of feasible fixed points.

## Source correspondence

* `SE.tex`, Section III-E, Algorithm 1:
  `admmApgStep_subproblem_properties`, `admmApgStep_fixedPoint`, `sampleAdmmApgInit`,
  `isFeasibleAdmmApgIterate_sampleAdmmApgInit`, `sampleAdmmApgDefaultRun_feasible`,
  `hasDerivAt_spectralEfficiency_torus_zero_of_fixedPoint`, and `exists_admmApgStep_fixedPoint`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### ADMM-APG Subproblem Consistency, Fixed-Point Existence, and Stationarity -/

section Algorithm1

/-- Per-step optimality and gradient consistency of `admmApgStep` (unconditional in the channel
rank):
1. The updated auxiliary covariance `\mathbf{Y}^{k+1}` is positive definite and solves
   `\mathbf{Y}^{k+1} - \rho^{-1}(\mathbf{Y}^{k+1})^{-1} =
   \mathbf{I}_{M_r} + C\mathbf{H}^k\mathbf{G}^{k+1}(\mathbf{G}^{k+1})^{\mathrm{H}}
   (\mathbf{H}^k)^{\mathrm{H}} - \mathbf{Z}^k`;
2. `\mathbf{Y}^{k+1}` uniquely globally minimizes `auxSubproblemObj` over all positive-definite
   matrices `\mathbf{Y} \succ \mathbf{0}`;
3. `generalPhaseGrad` coincides identically with `phaseGrad` at `(\mathbf{G}^{k+1},
   \mathbf{Y}^{k+1}, \mathbf{Z}^k, \boldsymbol{\theta}^k)` because `\mathbf{Y}^{k+1}` and
   `\mathbf{Z}^k` are Hermitian;
4. `\mathbf{G}^{k+1}` unconditionally globally maximizes fixed-phase spectral efficiency over all
   `\|\mathbf{G}\|_F^2 \le M_s`. -/
theorem admmApgStep_subproblem_properties {Mr Mi Mt Ms : ℕ} {P σnSq ρ τ : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ) (k : ℕ)
    (s : AdmmApgIterate Mr Mi Mt Ms) (hs : IsFeasibleAdmmApgIterate s) :
    let C := snrFactor P σnSq Ms
    let HCurr := effectiveChannel H1 Hm H2 s.phase
    let sNext := admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2
    sNext.auxCov.PosDef ∧
      sNext.auxCov - (ρ⁻¹ : ℂ) • sNext.auxCov⁻¹ =
        1 + (C : ℂ) • (HCurr * sNext.precoder * sNext.precoderᴴ * HCurrᴴ) - s.dualCov ∧
      (∀ Y : Matrix (Fin Mr) (Fin Mr) ℂ, Y.PosDef →
        auxSubproblemObj ρ C HCurr sNext.precoder s.dualCov sNext.auxCov ≤
          auxSubproblemObj ρ C HCurr sNext.precoder s.dualCov Y ∧
        (auxSubproblemObj ρ C HCurr sNext.precoder s.dualCov sNext.auxCov =
          auxSubproblemObj ρ C HCurr sNext.precoder s.dualCov Y ↔ Y = sNext.auxCov)) ∧
      generalPhaseGrad C H1 Hm H2 sNext.precoder sNext.auxCov s.dualCov s.phase =
        phaseGrad C H1 Hm H2 sNext.precoder sNext.auxCov s.dualCov s.phase ∧
      (∀ G : Matrix (Fin Mt) (Fin Ms) ℂ, ‖G‖ ^ 2 ≤ (Ms : ℝ) →
        spectralEfficiency P σnSq H1 Hm H2 s.phase G ≤
          spectralEfficiency P σnSq H1 Hm H2 s.phase sNext.precoder) := by
  dsimp only
  rw [admmApgStep_auxCov, admmApgStep_precoder]
  set C := snrFactor P σnSq Ms
  set HCurr := effectiveChannel H1 Hm H2 s.phase
  set GNext := fixedPhaseOptimalPrecoder hMs hP hσn HCurr hMr hMt
  set hQ := isHermitian_auxMatrixTarget C HCurr GNext hs.2.2.2.2
  set YNext := auxClosedFormOfHermitian ρ hQ
  have hYPos : YNext.PosDef := posDef_auxClosedFormOfHermitian hρ hQ
  have hYMin := auxClosedFormOfHermitian_minimizes_auxSubproblemObj_general hρ C HCurr GNext
    hs.2.2.2.2 hQ
  refine ⟨hYPos, auxClosedFormOfHermitian_solves_matrix_eq hρ hQ, hYMin.2,
    generalPhaseGrad_eq_phaseGrad_of_isHermitian C H1 Hm H2 GNext hYPos.isHermitian hs.2.2.2.2
      s.phase,
    fun G hG ↦ (fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency hMs hP hσn
      H1 Hm H2 s.phase hMr hMt).2 G hG⟩

/-- Fixed-point radial colinearity for Euclidean projection onto the unit torus: if
`\boldsymbol{\theta} = \mathrm{Proj}_{|\theta_n|=1}(\boldsymbol{\theta} - \alpha \mathbf{g})`
with `\alpha \ne 0`, then each gradient coordinate `g_n` is a real scalar multiple of `\theta_n`. -/
theorem fixedPoint_unitModulusProj_colinear {Mi : ℕ} {α : ℝ} (hα : α ≠ 0) (φ0 : Fin Mi → ℝ)
    {θ g : Fin Mi → ℂ} (hfix : unitModulusProj φ0 (fun n ↦ θ n - (α : ℂ) * g n) = θ)
    (n : Fin Mi) :
    ∃ c : ℝ, g n = (c : ℂ) * θ n := by
  let ξ : Fin Mi → ℂ := fun m ↦ θ m - (α : ℂ) * g m
  have hproj : unitModulusProj φ0 ξ n = θ n := congrFun hfix n
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  by_cases hξ0 : ξ n = 0
  · refine ⟨α⁻¹, ?_⟩
    have hsub : (α : ℂ) * g n = θ n := (sub_eq_zero.mp hξ0).symm
    calc g n = (α : ℂ)⁻¹ * ((α : ℂ) * g n) := by field_simp
      _ = ((α⁻¹ : ℝ) : ℂ) * θ n := by rw [hsub]; simp
  · have hdiv : ξ n / (‖ξ n‖ : ℂ) = θ n := by
      simpa [unitModulusProj_of_ne_zero φ0 hξ0] using hproj
    have hnorm0 : (‖ξ n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ0)
    have hξeq : ξ n = (‖ξ n‖ : ℂ) * θ n := ((div_eq_iff hnorm0).mp hdiv).trans (mul_comm _ _)
    refine ⟨(1 - ‖ξ n‖) / α, ?_⟩
    have hsub : (α : ℂ) * g n = ((1 - ‖ξ n‖ : ℝ) : ℂ) * θ n := by
      dsimp only [ξ] at hξeq; push_cast; linear_combination -hξeq
    calc g n = (α : ℂ)⁻¹ * ((α : ℂ) * g n) := by field_simp
      _ = ((1 - ‖ξ n‖) / α : ℝ) * θ n := by rw [hsub]; push_cast; field_simp

/-- First-order Riemannian torus stationarity along smooth curves
`\gamma_n(t) = \theta_n e^{j t \delta_n}` on `(S^1)^{M_i}`: whenever `g_n = c_n \theta_n` with
`c_n \in \mathbb{R}`, the directional derivative of the augmented Lagrangian with respect to
`\boldsymbol{\theta}` vanishes along every tangent direction `j \delta_n \theta_n`. -/
theorem hasDerivAt_augmentedLagrangian_torus_zero {Mr Mi Mt Ms : ℕ} (ρ C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y Z : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (θ : Fin Mi → ℂ)
    (hcol : ∀ n : Fin Mi, ∃ c : ℝ, phaseGrad C H1 Hm H2 G Y Z θ n = (c : ℂ) * θ n)
    (δ : Fin Mi → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ augmentedLagrangian ρ C H1 Hm H2 G Y
        (fun n ↦ θ n * Complex.exp (Complex.I * ((t * δ n : ℝ) : ℂ))) Z)
      0 0 := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_phaseSubproblemObj C H1 Hm H2 G hY hZ θ
  let γ : ℝ → Fin Mi → ℂ := fun t n ↦ θ n * Complex.exp (Complex.I * ((t * δ n : ℝ) : ℂ))
  let v : Fin Mi → ℂ := fun n ↦ Complex.I * (δ n : ℂ) * θ n
  have hγ : HasDerivAt γ v 0 := by
    rw [hasDerivAt_pi]; intro n
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * δ n : ℝ) : ℂ))
        (Complex.I * (δ n : ℂ)) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hzero : (fun h : ℝ ↦ Complex.I * (((0 + h) * δ n : ℝ) : ℂ) -
          Complex.I * (((0 : ℝ) * δ n : ℝ) : ℂ) - h • (Complex.I * (δ n : ℂ))) = 0 := by
        ext h; simp [Complex.real_smul]; ring
      rw [hzero]; exact Asymptotics.isLittleO_zero _ _
    simpa [γ, v, mul_comm, mul_left_comm, mul_assoc] using (HasDerivAt.cexp hlin).const_mul (θ n)
  have hcomp : HasDerivAt (fun t : ℝ ↦ phaseSubproblemObj C H1 Hm H2 G Y Z (γ t)) (L v) 0 := by
    refine hL.comp_hasDerivAt_of_eq 0 hγ ?_; ext n; simp [γ]
  have hLv0 : L v = 0 := by
    rw [hLv v]
    have hsum0 : (∑ n : Fin Mi, (star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n).re) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      obtain ⟨c, hc⟩ := hcol n
      have hprod : star (phaseGrad C H1 Hm H2 G Y Z θ n) * v n =
          Complex.I * ((c * δ n * ‖θ n‖ ^ 2 : ℝ) : ℂ) := by
        rw [hc]; simp only [v, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (θ n) * θ n = ((‖θ n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        calc (c : ℂ) * starRingEnd ℂ (θ n) * (Complex.I * (δ n : ℂ) * θ n)
            = Complex.I * ((c : ℂ) * (δ n : ℂ) * (starRingEnd ℂ (θ n) * θ n)) := by ring
          _ = Complex.I * ((c * δ n * ‖θ n‖ ^ 2 : ℝ) : ℂ) := by
              rw [hconj]; push_cast; ring
      rw [hprod]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hsum0, mul_zero]
  have hscaled : HasDerivAt
      (fun t : ℝ ↦ -Real.log Y.det.re +
        (ρ / 2) * phaseSubproblemObj C H1 Hm H2 G Y Z (γ t)) 0 0 := by
    have h1 := (hcomp.const_mul (ρ / 2)).const_add (-Real.log Y.det.re)
    rwa [hLv0, mul_zero] at h1
  refine hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [augmentedLagrangian_def, phaseSubproblemObj_def, phaseResidual_def, effectiveCovariance_def]
  have hmat :
      Y - (1 + (C : ℂ) • (effectiveChannel H1 Hm H2 (γ t) * G * Gᴴ *
        (effectiveChannel H1 Hm H2 (γ t))ᴴ)) + Z =
      Y - 1 - (C : ℂ) • (effectiveChannel H1 Hm H2 (γ t) * G * Gᴴ *
        (effectiveChannel H1 Hm H2 (γ t))ᴴ) + Z := by
    abel
  rw [hmat]

private lemma auxClosedFormOfHermitian_congr {Mr : ℕ} (ρ : ℝ)
    {Q1 Q2 : Matrix (Fin Mr) (Fin Mr) ℂ} (hEq : Q1 = Q2)
    (hQ1 : Q1.IsHermitian) (hQ2 : Q2.IsHermitian) :
    auxClosedFormOfHermitian ρ hQ1 = auxClosedFormOfHermitian ρ hQ2 := by
  subst hEq; congr 1

/-- **Fixed-point optimality and KKT stationarity theorem for Algorithm 1**:
Suppose a feasible state `s = (\mathbf{G}, \mathbf{Y}, \boldsymbol{\theta},
\boldsymbol{\theta}_{\mathrm{prev}}, \mathbf{Z})` is a fixed point of `admmApgStep` with
`\tau > 0`. Then:
1. **Primal feasibility**: `\mathbf{Y} = \mathbf{I}_{M_r} + C \mathbf{H}(\boldsymbol{\theta})
   \mathbf{G}\mathbf{G}^{\mathrm{H}}\mathbf{H}(\boldsymbol{\theta})^{\mathrm{H}}`;
2. **Exact spectral efficiency match**:
   `-\log_2 \det(\mathbf{Y}) = -R(\mathbf{G}, \boldsymbol{\theta})`;
3. **Scaled Lagrange multiplier inverse identity**: `\mathbf{Z} = \rho^{-1}\mathbf{Y}^{-1}`;
4. **Riemannian first-order stationarity on `(S^1)^{M_i}`**: along every smooth curve
   `\boldsymbol{\theta}(t) = (\theta_n e^{j t \delta_n})_{n=1}^{M_i}`,
   `\left.\frac{d}{dt}\right|_{t=0} \mathcal{L}_\rho(\mathbf{G}, \mathbf{Y}, \boldsymbol{\theta}(t),
   \mathbf{Z}) = 0`;
5. **Global fixed-phase precoder optimality** (unconditional in the channel rank): `\mathbf{G}`
   globally maximizes `spectralEfficiency` over all `\|\mathbf{G}'\|_F^2 \le M_s`. -/
theorem admmApgStep_fixedPoint {Mr Mi Mt Ms : ℕ} {P σnSq ρ τ : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ) (k : ℕ)
    (s : AdmmApgIterate Mr Mi Mt Ms) (hs : IsFeasibleAdmmApgIterate s)
    (hfix : admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2 = s) :
    let C := snrFactor P σnSq Ms
    let H := effectiveChannel H1 Hm H2 s.phase
    s.auxCov = effectiveCovariance C H s.precoder ∧
      -Real.logb 2 s.auxCov.det.re = -spectralEfficiency P σnSq H1 Hm H2 s.phase s.precoder ∧
      s.dualCov = (ρ⁻¹ : ℂ) • s.auxCov⁻¹ ∧
      (∀ δ : Fin Mi → ℝ,
        HasDerivAt
          (fun t : ℝ ↦ augmentedLagrangian ρ C H1 Hm H2 s.precoder s.auxCov
            (fun n ↦ s.phase n * Complex.exp (Complex.I * ((t * δ n : ℝ) : ℂ))) s.dualCov)
          0 0) ∧
      (∀ G : Matrix (Fin Mt) (Fin Ms) ℂ, ‖G‖ ^ 2 ≤ (Ms : ℝ) →
        spectralEfficiency P σnSq H1 Hm H2 s.phase G ≤
          spectralEfficiency P σnSq H1 Hm H2 s.phase s.precoder) := by
  dsimp only
  set C := snrFactor P σnSq Ms
  set H := effectiveChannel H1 Hm H2 s.phase
  have hG_eq : fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt = s.precoder := by
    have h := congrArg AdmmApgIterate.precoder hfix; rwa [admmApgStep_precoder] at h
  have hY_raw :
      auxClosedFormOfHermitian ρ
        (isHermitian_auxMatrixTarget C H (fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt)
          hs.2.2.2.2) = s.auxCov := by
    have h := congrArg AdmmApgIterate.auxCov hfix; rwa [admmApgStep_auxCov] at h
  have hY_eq :
      auxClosedFormOfHermitian ρ (isHermitian_auxMatrixTarget C H s.precoder hs.2.2.2.2) =
        s.auxCov :=
    (auxClosedFormOfHermitian_congr ρ (by rw [hG_eq]) _ _).symm.trans hY_raw
  have hθ_raw :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).phase = s.phase :=
    congrArg AdmmApgIterate.phase hfix
  have hθ_eq :
      apgPhaseUpdate C H1 Hm H2 s.precoder s.auxCov s.dualCov τ (apgStepSize (k + 1)) φ0
        s.phase s.prevPhase = s.phase := by
    have h1 := hθ_raw
    rwa [admmApgStep_phase, admmApgStep_precoder, admmApgStep_auxCov, hG_eq, hY_eq] at h1
  have hPrev_eq : s.phase = s.prevPhase := by
    have h := congrArg AdmmApgIterate.prevPhase hfix; rwa [admmApgStep_prevPhase] at h
  have hZ_eq : admmDualUpdate C H s.precoder s.auxCov s.dualCov = s.dualCov := by
    have h1 := congrArg AdmmApgIterate.dualCov hfix
    rwa [admmApgStep_dualCov, hθ_raw, admmApgStep_precoder, admmApgStep_auxCov, hG_eq, hY_eq] at h1
  have hPrimal : s.auxCov = effectiveCovariance C H s.precoder :=
    (admmDualUpdate_eq_self_iff C H s.precoder s.auxCov s.dualCov).mp hZ_eq
  have hStat : s.auxCov - (ρ⁻¹ : ℂ) • s.auxCov⁻¹ =
      effectiveCovariance C H s.precoder - s.dualCov := by
    have hsol := auxClosedFormOfHermitian_solves_matrix_eq hρ
      (isHermitian_auxMatrixTarget C H s.precoder hs.2.2.2.2)
    rwa [hY_eq, auxMatrixTarget_def, ← effectiveCovariance_def] at hsol
  have hCol : ∀ n : Fin Mi, ∃ c : ℝ,
      phaseGrad C H1 Hm H2 s.precoder s.auxCov s.dualCov s.phase n = (c : ℂ) * s.phase n := by
    intro n
    have hproj :
        unitModulusProj φ0
          (fun m ↦ s.phase m - ((1 / τ : ℝ) : ℂ) *
            phaseGrad C H1 Hm H2 s.precoder s.auxCov s.dualCov s.phase m) = s.phase := by
      simpa only [apgPhaseUpdate_def, ← hPrev_eq, sub_self, mul_zero, add_zero,
        apgExtrapolate_apply] using hθ_eq
    exact fixedPoint_unitModulusProj_colinear (one_div_ne_zero hτ.ne') φ0 hproj n
  refine ⟨hPrimal, by rw [spectralEfficiency_def, hPrimal],
    by rw [← hPrimal] at hStat; exact (neg_inj.mp (add_left_cancel hStat)).symm,
    hasDerivAt_augmentedLagrangian_torus_zero ρ C H1 Hm H2 s.precoder
      hs.2.1.isHermitian hs.2.2.2.2 s.phase hCol,
    fun G hG ↦ ?_⟩
  rw [← hG_eq]
  exact (fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency hMs hP hσn H1 Hm H2 s.phase
    hMr hMt).2 G hG

/-- Concrete initial iterate on the sample `M_t = 4, M_r = 2, M_i = 4, M_s = 2` IRS-MIMO channel
(`sampleH1`, `sampleHm`, `sampleH2`, `sampleTheta`, `sampleG`, `P = 10`, `\sigma_n^2 = 1`). -/
def sampleAdmmApgInit : AdmmApgIterate 2 4 4 2 where
  precoder := sampleG
  auxCov := effectiveCovariance (snrFactor 10 1 2)
    (effectiveChannel sampleH1 sampleHm sampleH2 sampleTheta) sampleG
  phase := sampleTheta
  prevPhase := sampleTheta
  dualCov := 0

/-- The sample initial iterate `sampleAdmmApgInit` satisfies `IsFeasibleAdmmApgIterate`. -/
theorem isFeasibleAdmmApgIterate_sampleAdmmApgInit :
    IsFeasibleAdmmApgIterate sampleAdmmApgInit :=
  ⟨isTransmitPowerFeasible_sampleG, posDef_effectiveCovariance_sample,
    isUnitModulusPhase_sampleTheta, isUnitModulusPhase_sampleTheta, Matrix.isHermitian_zero⟩

/-- Every iterate generated by `admmApgDefaultRun` starting from `sampleAdmmApgInit` remains
strictly feasible (`\|\mathbf{G}\|_F^2 = 2`, `\mathbf{Y} \succ \mathbf{0}`,
`|\theta_n| = 1`, `\mathbf{Z}^{\mathrm{H}} = \mathbf{Z}`) for all `k \in \mathbb{N}`. -/
theorem sampleAdmmApgDefaultRun_feasible (k : ℕ) :
    IsFeasibleAdmmApgIterate
      (admmApgDefaultRun 10 1 (by norm_num) zero_lt_one (by norm_num) le_rfl (by decide)
        sampleH1 sampleHm sampleH2 (fun _ ↦ 0) sampleAdmmApgInit
        isFeasibleAdmmApgIterate_sampleAdmmApgInit k) :=
  isFeasibleAdmmApgIterate_admmApgRun 10 1 1 (1 / 1000) (by norm_num) zero_lt_one zero_lt_one
    (by norm_num) le_rfl (by decide) sampleH1 sampleHm sampleH2 (fun _ ↦ 0) sampleAdmmApgInit
    isFeasibleAdmmApgIterate_sampleAdmmApgInit k

private lemma complex_exp_I_deriv (θ : ℂ) (δ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ θ * Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ)))
      (Complex.I * (δ : ℂ) * θ) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * δ : ℝ) : ℂ)) (Complex.I * (δ : ℂ)) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).mul_const δ).ofReal_comp).const_mul Complex.I
  simpa [mul_comm, mul_left_comm, mul_assoc] using (HasDerivAt.cexp hlin).const_mul θ

private lemma complex_star_exp_I_deriv (θ : ℂ) (δ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ star (θ * Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ))))
      (-(Complex.I * (δ : ℂ) * star θ)) 0 := by
  have hstar :
      (fun t : ℝ ↦ star (θ * Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ)))) =
        fun t : ℝ ↦ star θ * Complex.exp (-(Complex.I * ((t * δ : ℝ) : ℂ))) := by
    ext t; rw [star_mul', RCLike.star_def, ← Complex.exp_conj]; simp [map_mul, Complex.conj_I]
  have hlin : HasDerivAt (fun t : ℝ ↦ -(Complex.I * ((t * δ : ℝ) : ℂ)))
      (-(Complex.I * (δ : ℂ))) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * δ : ℝ) : ℂ)) (Complex.I * (δ : ℂ)) 0 := by
      simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).mul_const δ).ofReal_comp).const_mul Complex.I
    exact h0.neg
  rw [hstar]
  simpa [mul_comm, mul_left_comm, mul_assoc] using (HasDerivAt.cexp hlin).const_mul (star θ)

private lemma hasDerivAt_effectiveCovariance_of_curve {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {γ : ℝ → Fin Mi → ℂ} {θ v : Fin Mi → ℂ} {t0 : ℝ} (hγ0 : γ t0 = θ)
    (hγ : ∀ m : Fin Mi, HasDerivAt (fun t : ℝ ↦ γ t m) (v m) t0)
    (hγstar : ∀ m : Fin Mi, HasDerivAt (fun t : ℝ ↦ star (γ t m)) (star (v m)) t0) :
    let H := effectiveChannel H1 Hm H2 θ
    let ΔH := H1 * irsReflectionMatrix v * Hm
    HasDerivAt (fun t : ℝ ↦ effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t)) G)
      ((C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)) t0 := by
  dsimp only
  let H := effectiveChannel H1 Hm H2 θ
  let ΔH := H1 * irsReflectionMatrix v * Hm
  let ΔCov := (C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
  have hmulDiag : ∀ (A : Matrix (Fin Mr) (Fin Mi) ℂ) (B : Matrix (Fin Mi) (Fin Mt) ℂ)
      (φ : Fin Mi → ℂ) (i : Fin Mr) (j : Fin Mt),
      (A * irsReflectionMatrix φ * B) i j = ∑ m : Fin Mi, A i m * B m j * φ m := fun A B φ i j ↦ by
    simp only [Matrix.mul_apply, irsReflectionMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp; ring
    · intro a _ ham; simp [ham]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hH_entry : ∀ i j,
      HasDerivAt (fun t : ℝ ↦ effectiveChannel H1 Hm H2 (γ t) i j) (ΔH i j) t0 := fun i j ↦ by
    have hfun : (fun t : ℝ ↦ effectiveChannel H1 Hm H2 (γ t) i j) =
        fun t : ℝ ↦ (∑ m : Fin Mi, H1 i m * Hm m j * γ t m) + H2 i j := by
      ext t; simp [effectiveChannel_def, hmulDiag]
    rw [hfun, show ΔH i j = ∑ m : Fin Mi, H1 i m * Hm m j * v m from hmulDiag H1 Hm v i j]
    exact (HasDerivAt.fun_sum fun m _ ↦ (hγ m).const_mul (H1 i m * Hm m j)).add_const (H2 i j)
  have hHH_entry : ∀ i j,
      HasDerivAt (fun t : ℝ ↦ (effectiveChannel H1 Hm H2 (γ t))ᴴ i j) (ΔHᴴ i j) t0 :=
    fun i j ↦ by
    have hfun : (fun t : ℝ ↦ (effectiveChannel H1 Hm H2 (γ t))ᴴ i j) =
        fun t : ℝ ↦ (∑ m : Fin Mi, star (Hm m i) * star (H1 j m) * star (γ t m)) +
          star (H2 j i) := by
      ext t; simp [Matrix.conjTranspose_apply, effectiveChannel_def, hmulDiag, star_sum, star_mul',
        mul_comm, mul_left_comm]
    have hΔHH : ΔHᴴ i j = ∑ m : Fin Mi, star (Hm m i) * star (H1 j m) * star (v m) := by
      simp [ΔH, Matrix.conjTranspose_apply, hmulDiag, star_sum, star_mul', mul_comm, mul_left_comm]
    rw [hfun, hΔHH]
    exact (HasDerivAt.fun_sum fun m _ ↦
      (hγstar m).const_mul (star (Hm m i) * star (H1 j m))).add_const (star (H2 j i))
  have hcov_entry : ∀ i j,
      HasDerivAt (fun t : ℝ ↦ effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t)) G i j)
        (ΔCov i j) t0 := fun i j ↦ by
    set M := G * Gᴴ
    have h3sum : ∀ (A : Matrix (Fin Mr) (Fin Mt) ℂ) (B : Matrix (Fin Mt) (Fin Mr) ℂ),
        (A * G * Gᴴ * B) i j = ∑ k : Fin Mt, ∑ l : Fin Mt, A i k * M k l * B l j := fun A B ↦ by
      simp only [Matrix.mul_assoc, M, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hfun : (fun t : ℝ ↦ effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t)) G i j) =
        fun t : ℝ ↦ (1 : Matrix (Fin Mr) (Fin Mr) ℂ) i j +
          (C : ℂ) * ∑ k : Fin Mt, ∑ l : Fin Mt, effectiveChannel H1 Hm H2 (γ t) i k * M k l *
            (effectiveChannel H1 Hm H2 (γ t))ᴴ l j := by
      ext t; simp only [effectiveCovariance_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        h3sum (effectiveChannel H1 Hm H2 (γ t)) (effectiveChannel H1 Hm H2 (γ t))ᴴ]
    have hderiv_val : ΔCov i j = (C : ℂ) * ∑ k : Fin Mt, ∑ l : Fin Mt,
        (ΔH i k * M k l * Hᴴ l j + H i k * M k l * ΔHᴴ l j) := by
      simp only [ΔCov, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h3sum ΔH Hᴴ, h3sum H ΔHᴴ,
        ← Finset.sum_add_distrib]
    rw [hfun, hderiv_val]
    have hterm : ∀ k l, HasDerivAt (fun t : ℝ ↦ effectiveChannel H1 Hm H2 (γ t) i k * M k l *
        (effectiveChannel H1 Hm H2 (γ t))ᴴ l j)
        (ΔH i k * M k l * Hᴴ l j + H i k * M k l * ΔHᴴ l j) t0 := fun k l ↦ by
      simpa only [hγ0] using ((hH_entry i k).mul_const (M k l)).fun_mul (hHH_entry l j)
    exact ((HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      hterm k l).const_mul (C : ℂ)).const_add ((1 : Matrix (Fin Mr) (Fin Mr) ℂ) i j)
  have hEntryLittleO : ∀ i j : Fin Mr,
      (fun h : ℝ ↦ effectiveCovariance C (effectiveChannel H1 Hm H2 (γ (t0 + h))) G i j -
        effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G i j -
        (h • ΔCov) i j) =o[nhds 0] fun h ↦ h := fun i j ↦ by
    have hij := (hasDerivAt_iff_isLittleO_nhds_zero).mp (hcov_entry i j)
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] using hij
  refine (@hasDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
    (fun t : ℝ ↦ effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t)) G) ΔCov t0).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hMr0 : Mr = 0
  · subst hMr0
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have h0 : effectiveCovariance C (effectiveChannel H1 Hm H2 (γ (t0 + h))) G -
        effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G - h • ΔCov = 0 := by
      ext i; exact Fin.elim0 i
    rw [h0, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg h)
  · have hMrPos : (0 : ℝ) < (Mr : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMr0)
    have hc' : 0 < c / (Mr : ℝ) := div_pos hc hMrPos
    have hev : ∀ᶠ h : ℝ in nhds 0, ∀ i j : Fin Mr,
        ‖effectiveCovariance C (effectiveChannel H1 Hm H2 (γ (t0 + h))) G i j -
          effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G i j -
          (h • ΔCov) i j‖ ≤ (c / (Mr : ℝ)) * ‖h‖ :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        (Asymptotics.isLittleO_iff.mp (hEntryLittleO i j)) hc'
    filter_upwards [hev] with h hh
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [Real.rpow_two, Matrix.sub_apply]
    have hsq : ∀ i j : Fin Mr,
        ‖effectiveCovariance C (effectiveChannel H1 Hm H2 (γ (t0 + h))) G i j -
          effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G i j -
          (h • ΔCov) i j‖ ^ 2 ≤ ((c / (Mr : ℝ)) * ‖h‖) ^ 2 := fun i j ↦
      sq_le_sq' (by nlinarith [norm_nonneg (effectiveCovariance C (effectiveChannel H1 Hm H2
        (γ (t0 + h))) G i j - effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G i j -
        (h • ΔCov) i j), norm_nonneg h, hc']) (hh i j)
    calc ∑ i : Fin Mr, ∑ j : Fin Mr,
          ‖effectiveCovariance C (effectiveChannel H1 Hm H2 (γ (t0 + h))) G i j -
            effectiveCovariance C (effectiveChannel H1 Hm H2 (γ t0)) G i j -
            (h • ΔCov) i j‖ ^ 2
        ≤ ∑ _i : Fin Mr, ∑ _j : Fin Mr, ((c / (Mr : ℝ)) * ‖h‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq i j
      _ = (c * ‖h‖) ^ 2 := by
          simp [Finset.sum_const]
          have hne : (Mr : ℝ) ≠ 0 := hMrPos.ne'
          field_simp

private lemma hasDerivAt_det_re_of_cov {Mr : ℕ} {f : ℝ → Matrix (Fin Mr) (Fin Mr) ℂ}
    {Y ΔCov : Matrix (Fin Mr) (Fin Mr) ℂ} {t0 : ℝ}
    (hY : Y.PosDef) (hf : HasDerivAt f ΔCov t0) (hf0 : f t0 = Y) :
    HasDerivAt (fun t : ℝ ↦ (f t).det.re) (Y.det.re * (Y⁻¹ * ΔCov).trace.re) t0 := by
  have hdet_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY.det_pos).1
  have hY_unit : IsUnit Y.det := IsUnit.mk0 Y.det (fun h ↦ by simp [h] at hdet_pos)
  have hY_det_im : Y.det.im = 0 := by
    have hconj : star Y.det = Y.det := by rw [← Matrix.det_conjTranspose, hY.isHermitian.eq]
    rw [RCLike.star_def] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  have hdet_c : HasDerivAt (fun t : ℝ ↦ (f t).det) (Y.det * (Y⁻¹ * ΔCov).trace) t0 := by
    have hfd : HasFDerivAt Matrix.det
        (@fderiv ℂ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
          Matrix.normedAddCommGroup.toAddCommGroup Matrix.normedSpace.toModule
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℂ _ _ _
          Matrix.det Y) Y :=
      @DifferentiableAt.hasFDerivAt ℂ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
        Matrix.normedAddCommGroup.toAddCommGroup Matrix.normedSpace.toModule
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℂ _ _ _ Matrix.det Y
        (@Matrix.differentiable_det (Fin Mr) _ _ ℂ _ Y)
    have h1 := (@HasFDerivAt.comp_hasDerivAt_of_eq ℝ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
      Matrix.normedAddCommGroup Matrix.normedSpace ℂ _ _ f ΔCov t0 Matrix.det _ Y
      ((@HasFDerivAt.restrictScalars ℝ _ ℂ _ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
        Matrix.normedAddCommGroup Matrix.normedSpace Matrix.normedSpace _ ℂ _ _ _ _ Matrix.det _
        Y hfd))
      hf hf0.symm)
    have hval : (ContinuousLinearMap.restrictScalars ℝ
        (@fderiv ℂ _ (Matrix (Fin Mr) (Fin Mr) ℂ)
          Matrix.normedAddCommGroup.toAddCommGroup Matrix.normedSpace.toModule
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℂ _ _ _
          Matrix.det Y)) ΔCov =
        Y.det * (Y⁻¹ * ΔCov).trace := by
      rw [ContinuousLinearMap.coe_restrictScalars']
      exact Matrix.fderiv_det_apply hY_unit ΔCov
    rwa [hval] at h1
  have hre := (Complex.reCLM.hasFDerivAt (x := Y.det)).comp_hasDerivAt_of_eq t0 hdet_c (by rw [hf0])
  have hval : Complex.reCLM (Y.det * (Y⁻¹ * ΔCov).trace) = Y.det.re * (Y⁻¹ * ΔCov).trace.re := by
    have hY_eq : Y.det = (Y.det.re : ℂ) := Complex.ext rfl (by simp [hY_det_im])
    conv_lhs => rw [hY_eq]
    simp [Complex.reCLM_apply]
  simpa only [Function.comp_def, Complex.reCLM_apply, hval] using hre

private lemma trace_inv_mul_cov_deriv_re {Mr Mi Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    {Y : Matrix (Fin Mr) (Fin Mr) ℂ} (hY : Y.PosDef)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (v : Fin Mi → ℂ) :
    let ΔH := H1 * irsReflectionMatrix v * Hm
    let ΔCov := (C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
    (Y⁻¹ * ΔCov).trace.re =
      (2 * C) * (∑ n : Fin Mi, (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n * star (v n)).re := by
  dsimp only
  set ΔH := H1 * irsReflectionMatrix v * Hm
  set ΔCov := (C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
  have hT1_re : (Y⁻¹ * (ΔH * G * Gᴴ * Hᴴ)).trace.re =
      (Y⁻¹ * (H * G * Gᴴ * ΔHᴴ)).trace.re := by
    rw [← Complex.conj_re, ← RCLike.star_def, ← Matrix.trace_conjTranspose]
    have hconj : (Y⁻¹ * (ΔH * G * Gᴴ * Hᴴ))ᴴ = (H * G * Gᴴ * ΔHᴴ) * Y⁻¹ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hY.inv.isHermitian.eq, Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_comm]
  have htr_eq : (Y⁻¹ * ΔCov).trace.re = (2 * C) * ((Y⁻¹ * H * G * Gᴴ * ΔHᴴ).trace.re) := by
    have hmul : Y⁻¹ * ΔCov =
        (C : ℂ) • (Y⁻¹ * (ΔH * G * Gᴴ * Hᴴ) + Y⁻¹ * (H * G * Gᴴ * ΔHᴴ)) := by
      simp only [ΔCov, Matrix.mul_smul, Matrix.mul_add]
    rw [hmul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Complex.re_ofReal_mul,
      Complex.add_re, hT1_re]
    simp only [Matrix.mul_assoc]; ring
  have hΔH_tr : (Y⁻¹ * H * G * Gᴴ * ΔHᴴ).trace =
      ∑ n : Fin Mi, (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n * star (v n) := by
    have hΔH_conj : ΔHᴴ = Hmᴴ * irsReflectionMatrix (star v) * H1ᴴ := by
      simp only [ΔH, Matrix.conjTranspose_mul, irsReflectionMatrix_conjTranspose, Matrix.mul_assoc]
    rw [hΔH_conj,
      show Y⁻¹ * H * G * Gᴴ * (Hmᴴ * irsReflectionMatrix (star v) * H1ᴴ) =
        (Y⁻¹ * H * G * Gᴴ * Hmᴴ * irsReflectionMatrix (star v)) * H1ᴴ by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show H1ᴴ * (Y⁻¹ * H * G * Gᴴ * Hmᴴ * irsReflectionMatrix (star v)) =
        (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) * irsReflectionMatrix (star v) by
        simp only [Matrix.mul_assoc],
      trace_mul_irsReflectionMatrix]
    rfl
  rw [htr_eq, hΔH_tr]

/-- **Riemannian torus stationarity of the original spectral efficiency at any Algorithm 1 fixed
point**: at any feasible fixed point `s` of `admmApgStep` with `0 < P`, `0 < \sigma_n^2`,
`0 < \rho`, `0 < \tau`, `0 < M_s`, `M_s \le M_r`, and `M_s \le M_t`, the original spectral
efficiency `R(\mathbf{G}, \boldsymbol{\theta})` has vanishing directional derivative along every
smooth torus curve `\gamma_n(t) = \theta_n e^{j t \delta_n}` at `t = 0`. -/
theorem hasDerivAt_spectralEfficiency_torus_zero_of_fixedPoint {Mr Mi Mt Ms : ℕ} {P σnSq ρ τ : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ) (k : ℕ)
    (s : AdmmApgIterate Mr Mi Mt Ms) (hs : IsFeasibleAdmmApgIterate s)
    (hfix : admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2 = s)
    (δ : Fin Mi → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ spectralEfficiency P σnSq H1 Hm H2
        (fun n ↦ s.phase n * Complex.exp (Complex.I * ((t * δ n : ℝ) : ℂ))) s.precoder)
      0 0 := by
  set C := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  set H := effectiveChannel H1 Hm H2 s.phase
  set Y := s.auxCov; set G := s.precoder
  obtain ⟨hPrimal, -, hDual, -, -⟩ :=
    admmApgStep_fixedPoint hP hσn hρ hτ hMs hMr hMt H1 Hm H2 φ0 k s hs hfix
  have hYPos : Y.PosDef := hs.2.1
  have hdet_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hYPos.det_pos).1
  let γ : ℝ → Fin Mi → ℂ := fun t n ↦ s.phase n * Complex.exp (Complex.I * ((t * δ n : ℝ) : ℂ))
  let v : Fin Mi → ℂ := fun n ↦ Complex.I * (δ n : ℂ) * s.phase n
  have hγ0 : γ 0 = s.phase := by ext n; simp [γ]
  have hγstar : ∀ n : Fin Mi, HasDerivAt (fun t : ℝ ↦ star (γ t n)) (star (v n)) 0 := fun n ↦ by
    rw [show star (v n) = -(Complex.I * (δ n : ℂ) * star (s.phase n)) by
      simp [v, star_mul', RCLike.star_def, Complex.conj_I]]
    exact complex_star_exp_I_deriv (s.phase n) (δ n)
  have hCov := hasDerivAt_effectiveCovariance_of_curve C H1 Hm H2 G hγ0
    (fun n ↦ complex_exp_I_deriv (s.phase n) (δ n)) hγstar
  have hCov0 : effectiveCovariance C (effectiveChannel H1 Hm H2 (γ 0)) G = Y := by
    rw [hγ0]; exact hPrimal.symm
  have hdet_re := hasDerivAt_det_re_of_cov hYPos hCov hCov0
  have hθ_raw :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).phase = s.phase :=
    congrArg AdmmApgIterate.phase hfix
  have hG_eq : fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt = G := by
    have h := congrArg AdmmApgIterate.precoder hfix; rwa [admmApgStep_precoder] at h
  have hY_eq : auxClosedFormOfHermitian ρ (isHermitian_auxMatrixTarget C H G hs.2.2.2.2) = Y := by
    have h := congrArg AdmmApgIterate.auxCov hfix; rw [admmApgStep_auxCov] at h
    exact (auxClosedFormOfHermitian_congr ρ (by rw [hG_eq]) _ _).symm.trans h
  have hPrev_eq : s.phase = s.prevPhase := by
    have h := congrArg AdmmApgIterate.prevPhase hfix; rwa [admmApgStep_prevPhase] at h
  have hθ_eq : apgPhaseUpdate C H1 Hm H2 G Y s.dualCov τ (apgStepSize (k + 1)) φ0
      s.phase s.prevPhase = s.phase := by
    have h1 := hθ_raw
    rwa [admmApgStep_phase, admmApgStep_precoder, admmApgStep_auxCov, hG_eq, hY_eq] at h1
  have hCol : ∀ n : Fin Mi, ∃ c : ℝ,
      phaseGrad C H1 Hm H2 G Y s.dualCov s.phase n = (c : ℂ) * s.phase n := fun n ↦ by
    have hproj : unitModulusProj φ0 (fun m ↦ s.phase m - ((1 / τ : ℝ) : ℂ) *
        phaseGrad C H1 Hm H2 G Y s.dualCov s.phase m) = s.phase := by
      simpa only [apgPhaseUpdate_def, ← hPrev_eq, sub_self, mul_zero, add_zero,
        apgExtrapolate_apply] using hθ_eq
    exact fixedPoint_unitModulusProj_colinear (one_div_ne_zero hτ.ne') φ0 hproj n
  have hE : phaseResidual C H1 Hm H2 G Y s.dualCov s.phase = (ρ⁻¹ : ℂ) • Y⁻¹ := by
    rw [phaseResidual_eq_sub_effectiveCovariance, ← hPrimal, sub_self, zero_add, hDual]
  have hpg : ∀ n : Fin Mi, phaseGrad C H1 Hm H2 G Y s.dualCov s.phase n =
      ((-2 * C * ρ⁻¹ : ℝ) : ℂ) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n := fun n ↦ by
    rw [phaseGrad_apply, hE]; simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; ring
  have hsum0 : (∑ n : Fin Mi, (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n * star (v n)).re = 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    obtain ⟨c, hc⟩ := hCol n
    have hcoef_ne : ((-2 * C * ρ⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by have : 0 < C * ρ⁻¹ := mul_pos hC (inv_pos.mpr hρ); linarith)
    have hmat_nn : (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n =
        ((c / (-2 * C * ρ⁻¹) : ℝ) : ℂ) * s.phase n := by
      have hc_eq : ((-2 * C * ρ⁻¹ : ℝ) : ℂ) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n =
          (c : ℂ) * s.phase n := by rw [← hpg n, hc]
      calc (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n
          = ((-2 * C * ρ⁻¹ : ℝ) : ℂ)⁻¹ * ((c : ℂ) * s.phase n) := by
            rw [← hc_eq, ← mul_assoc, inv_mul_cancel₀ hcoef_ne, one_mul]
        _ = ((c / (-2 * C * ρ⁻¹) : ℝ) : ℂ) * s.phase n := by push_cast; ring
    have hvstar : star (v n) = -(Complex.I * (δ n : ℂ) * star (s.phase n)) := by
      simp [v, star_mul', RCLike.star_def, Complex.conj_I]
    have hconj_mul : s.phase n * star (s.phase n) = ((‖s.phase n‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hprod : (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n * star (v n) =
        Complex.I * ((-(c / (-2 * C * ρ⁻¹) * δ n * ‖s.phase n‖ ^ 2) : ℝ) : ℂ) := by
      rw [hmat_nn, hvstar]
      calc ((c / (-2 * C * ρ⁻¹) : ℝ) : ℂ) * s.phase n *
            (-(Complex.I * (δ n : ℂ) * star (s.phase n)))
          = -(Complex.I * (((c / (-2 * C * ρ⁻¹) : ℝ) : ℂ) * (δ n : ℂ) *
              (s.phase n * star (s.phase n)))) := by ring
        _ = Complex.I * ((-(c / (-2 * C * ρ⁻¹) * δ n * ‖s.phase n‖ ^ 2) : ℝ) : ℂ) := by
              rw [hconj_mul]; push_cast; ring
    rw [hprod]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have htr_eq := trace_inv_mul_cov_deriv_re C H G hYPos H1 Hm v
  dsimp only at htr_eq
  rw [htr_eq, hsum0, mul_zero, mul_zero] at hdet_re
  have h0 : (effectiveCovariance C (effectiveChannel H1 Hm H2 (γ 0)) G).det.re ≠ 0 := by
    rw [hCov0]; exact hdet_pos.ne'
  have hlog := (hdet_re.log h0).div_const (Real.log 2)
  rw [zero_div, zero_div] at hlog
  simpa only [Function.comp_def, spectralEfficiency_def, Real.logb, γ] using hlog

private lemma effectiveChannel_update_mul {Mr Mi Mt Ms : ℕ}
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) (n : Fin Mi) (ζ : ℂ) :
    let θ0 : Fin Mi → ℂ := Function.update θ n 0
    let B : Matrix (Fin Mr) (Fin Ms) ℂ := effectiveChannel H1 Hm H2 θ0 * G
    let u0 : Fin Mr → ℂ := fun i ↦ θ n * H1 i n
    let w : Fin Ms → ℂ := fun j ↦ (Hm * G) n j
    effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ)) * G =
      B + ζ • Matrix.vecMulVec u0 w := by
  dsimp only; ext i j
  have hsplit : ∀ (φ : Fin Mi → ℂ), (effectiveChannel H1 Hm H2 φ * G) i j =
      (∑ m : Fin Mi, φ m * (H1 i m * (Hm * G) m j)) + (H2 * G) i j := fun φ ↦ by
    have hleft : ∀ m : Fin Mi, (H1 * irsReflectionMatrix φ) i m = H1 i m * φ m := fun m ↦ by
      simp only [Matrix.mul_apply, irsReflectionMatrix_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro a _ ham; simp [ham]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    simp only [effectiveChannel_def, Matrix.add_mul, Matrix.add_apply]
    congr 1
    rw [Matrix.mul_assoc (H1 * irsReflectionMatrix φ) Hm G]
    simp only [Matrix.mul_apply, hleft]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hs1 := hsplit (Function.update θ n (θ n * ζ))
  have hs0 := hsplit (Function.update θ n 0)
  have hsum : ∀ (z : ℂ), (∑ m : Fin Mi, Function.update θ n z m * (H1 i m * (Hm * G) m j)) =
      z * (H1 i n * (Hm * G) n j) +
        ∑ m ∈ Finset.univ.erase n, θ m * (H1 i m * (Hm * G) m j) := fun z ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hs1]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [hs0, hsum (θ n * ζ), hsum 0]
  ring

private lemma det_effectiveCovariance_update_rankOne {Mr Mi Mt Ms : ℕ} {C : ℝ} (hC : 0 < C)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) (n : Fin Mi) :
    let θ0 : Fin Mi → ℂ := Function.update θ n 0
    let B : Matrix (Fin Mr) (Fin Ms) ℂ := effectiveChannel H1 Hm H2 θ0 * G
    let M0 : Matrix (Fin Mr) (Fin Mr) ℂ := 1 + (C : ℂ) • (B * Bᴴ)
    let S0 : Matrix (Fin Ms) (Fin Ms) ℂ := 1 + (C : ℂ) • (Bᴴ * B)
    let u0 : Fin Mr → ℂ := fun i ↦ θ n * H1 i n
    let w : Fin Ms → ℂ := fun j ↦ (Hm * G) n j
    let α0 : ℝ := ((C : ℂ) * (star u0 ⬝ᵥ (M0⁻¹ *ᵥ u0))).re
    let β0 : ℝ := (w ⬝ᵥ (S0⁻¹ *ᵥ star w)).re
    let γ0 : ℂ := (C : ℂ) * (star (B *ᵥ star w) ⬝ᵥ (M0⁻¹ *ᵥ u0))
    0 ≤ α0 ∧ 0 ≤ β0 ∧
      ∀ ζ : ℂ,
        (effectiveCovariance C (effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ))) G).det =
          M0.det * (((1 : ℂ) + (((α0 * β0 + Complex.normSq γ0 : ℝ) : ℂ)) * (ζ * star ζ)) +
            ((2 * (ζ * γ0).re : ℝ) : ℂ)) := by
  dsimp only
  set θ0 := Function.update θ n 0; set B := effectiveChannel H1 Hm H2 θ0 * G
  set M0 : Matrix (Fin Mr) (Fin Mr) ℂ := 1 + (C : ℂ) • (B * Bᴴ)
  set S0 : Matrix (Fin Ms) (Fin Ms) ℂ := 1 + (C : ℂ) • (Bᴴ * B)
  set u0 : Fin Mr → ℂ := fun i ↦ θ n * H1 i n; set w : Fin Ms → ℂ := fun j ↦ (Hm * G) n j
  have hM0_pos : M0.PosDef := Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_self_mul_conjTranspose B).smul (RCLike.ofReal_nonneg.mpr hC.le))
  have hS0_pos : S0.PosDef := Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self B).smul (RCLike.ofReal_nonneg.mpr hC.le))
  have hM0_det_unit : IsUnit M0.det := (Matrix.isUnit_iff_isUnit_det M0).mp hM0_pos.isUnit
  have hα_nonneg : 0 ≤ ((C : ℂ) * (star u0 ⬝ᵥ (M0⁻¹ *ᵥ u0))).re := by
    have hre := hM0_pos.inv.posSemidef.re_dotProduct_nonneg u0
    rw [RCLike.re_eq_complex_re] at hre; rw [Complex.re_ofReal_mul]; exact mul_nonneg hC.le hre
  have hβ_nonneg : 0 ≤ (w ⬝ᵥ (S0⁻¹ *ᵥ star w)).re := by
    have hre := hS0_pos.inv.posSemidef.re_dotProduct_nonneg (star w)
    rwa [RCLike.re_eq_complex_re, star_star] at hre
  have hα_im : (star u0 ⬝ᵥ (M0⁻¹ *ᵥ u0)).im = 0 := by
    have him := hM0_pos.inv.isHermitian.im_star_dotProduct_mulVec_self u0
    rwa [RCLike.im_eq_complex_im] at him
  have hβ_im : (w ⬝ᵥ (S0⁻¹ *ᵥ star w)).im = 0 := by
    have him := hS0_pos.inv.isHermitian.im_star_dotProduct_mulVec_self (star w)
    rwa [RCLike.im_eq_complex_im, star_star] at him
  have hWoodbury : 1 - (C : ℂ) • (Bᴴ * M0⁻¹ * B) = S0⁻¹ := by
    refine (Matrix.inv_eq_right_inv (A := S0) (B := 1 - (C : ℂ) • (Bᴴ * M0⁻¹ * B)) ?_).symm
    have hM0_inv : M0 * M0⁻¹ = 1 := Matrix.mul_nonsing_inv M0 hM0_det_unit
    have hmul : S0 * (Bᴴ * M0⁻¹ * B) = Bᴴ * B := by
      calc S0 * (Bᴴ * M0⁻¹ * B)
          = Bᴴ * (M0 * M0⁻¹) * B := by
            simp only [S0, M0, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.mul_assoc]
        _ = Bᴴ * B := by rw [hM0_inv, Matrix.mul_one]
    calc S0 * (1 - (C : ℂ) • (Bᴴ * M0⁻¹ * B))
        = S0 - (C : ℂ) • (S0 * (Bᴴ * M0⁻¹ * B)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      _ = (1 + (C : ℂ) • (Bᴴ * B)) - (C : ℂ) • (Bᴴ * B) := by rw [hmul]
      _ = 1 := add_sub_cancel_right _ _
  refine ⟨hα_nonneg, hβ_nonneg, fun ζ ↦ ?_⟩
  have hX := effectiveChannel_update_mul H1 Hm H2 G θ n ζ
  set X : Matrix (Fin Mr) (Fin Ms) ℂ := B + ζ • Matrix.vecMulVec u0 w
  have hXh : Xᴴ = Bᴴ + star ζ • Matrix.vecMulVec (star w) (star u0) := by
    ext i j; simp only [X, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, star_add, star_mul', Pi.star_apply]; ring
  have hXXh : 1 + (C : ℂ) • (X * Xᴴ) =
      M0 + (C : ℂ) • (Matrix.vecMulVec
        (star ζ • (B *ᵥ star w) + ((ζ * star ζ) * (w ⬝ᵥ star w)) • u0) (star u0) +
        Matrix.vecMulVec (ζ • u0) (star (B *ᵥ star w))) := by
    have hmul : X * Xᴴ = B * Bᴴ +
        (Matrix.vecMulVec (star ζ • (B *ᵥ star w) + ((ζ * star ζ) * (w ⬝ᵥ star w)) • u0)
          (star u0) + Matrix.vecMulVec (ζ • u0) (star (B *ᵥ star w))) := by
      calc X * Xᴴ = (B + ζ • Matrix.vecMulVec u0 w) *
            (Bᴴ + star ζ • Matrix.vecMulVec (star w) (star u0)) := by rw [hXh]
        _ = B * Bᴴ + ((B * (star ζ • Matrix.vecMulVec (star w) (star u0)) +
              (ζ • Matrix.vecMulVec u0 w) * (star ζ • Matrix.vecMulVec (star w) (star u0))) +
              (ζ • Matrix.vecMulVec u0 w) * Bᴴ) := by
                simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = B * Bᴴ +
            (Matrix.vecMulVec (star ζ • (B *ᵥ star w) + ((ζ * star ζ) * (w ⬝ᵥ star w)) • u0)
              (star u0) + Matrix.vecMulVec (ζ • u0) (star (B *ᵥ star w))) := by
            rw [Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
              Matrix.smul_mul, Matrix.vecMulVec_mul,
              Matrix.vecMul_conjTranspose, Matrix.add_vecMulVec, Matrix.smul_vecMulVec,
              Matrix.smul_vecMulVec, Matrix.smul_vecMulVec]
    rw [hmul, smul_add]; simp only [M0, add_assoc]
  let L : Matrix (Fin Mr) (Fin 2) ℂ := Matrix.of fun i k ↦
    if k = 0 then (C : ℂ) * (star ζ * (B *ᵥ star w) i + ((ζ * star ζ) * (w ⬝ᵥ star w)) * u0 i)
    else (C : ℂ) * (ζ * u0 i)
  let R : Matrix (Fin 2) (Fin Mr) ℂ :=
    Matrix.of fun k j ↦ if k = 0 then star u0 j else star (B *ᵥ star w) j
  have hLR : L * R = (C : ℂ) •
      (Matrix.vecMulVec (star ζ • (B *ᵥ star w) + ((ζ * star ζ) * (w ⬝ᵥ star w)) • u0)
        (star u0) + Matrix.vecMulVec (ζ • u0) (star (B *ᵥ star w))) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, L, R, Matrix.of_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Pi.star_apply]; ring
  have hcov_det : (effectiveCovariance C (effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ)))
      G).det = (M0 + L * R).det := by
    rw [effectiveCovariance_def, show effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ)) *
      G * Gᴴ * (effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ)))ᴴ = X * Xᴴ from by
      rw [Matrix.mul_assoc (_ * G) Gᴴ _, ← Matrix.conjTranspose_mul, hX], hXXh, ← hLR]
  rw [hcov_det, Matrix.det_add_mul L R hM0_det_unit]; congr 1
  let a : ℂ := star u0 ⬝ᵥ (M0⁻¹ *ᵥ (B *ᵥ star w)); let b : ℂ := star u0 ⬝ᵥ (M0⁻¹ *ᵥ u0)
  let d : ℂ := star (B *ᵥ star w) ⬝ᵥ (M0⁻¹ *ᵥ (B *ᵥ star w))
  let e : ℂ := star (B *ᵥ star w) ⬝ᵥ (M0⁻¹ *ᵥ u0)
  have hba : a = star e := by
    calc a = star u0 ⬝ᵥ (M0⁻¹ *ᵥ (B *ᵥ star w)) := rfl
      _ = (star u0 ᵥ* M0⁻¹) ⬝ᵥ (B *ᵥ star w) := Matrix.dotProduct_mulVec _ _ _
      _ = star (M0⁻¹ *ᵥ u0) ⬝ᵥ (B *ᵥ star w) := by
          rw [Matrix.star_mulVec, hM0_pos.inv.isHermitian.eq]
      _ = star e := by dsimp only [e]; rw [Matrix.star_dotProduct]
  have hL0 : (fun i ↦ L i 0) =
      (C : ℂ) • (star ζ • (B *ᵥ star w) + ((ζ * star ζ) * (w ⬝ᵥ star w)) • u0) := by ext i; simp [L]
  have hL1 : (fun i ↦ L i 1) = (C : ℂ) • (ζ • u0) := by ext i; simp [L]
  have hR0 : R 0 = star u0 := by ext j; simp [R]
  have hR1 : R 1 = star (B *ᵥ star w) := by ext j; simp [R]
  have hmulEntry : ∀ p q : Fin 2, (R * M0⁻¹ * L) p q = R p ⬝ᵥ (M0⁻¹ *ᵥ (fun i ↦ L i q)) :=
    fun p q ↦ by rw [Matrix.mul_assoc]; rfl
  have hmat2 : (1 + R * M0⁻¹ * L) = !![
      1 + (C : ℂ) * (star ζ * a + (ζ * star ζ * (w ⬝ᵥ star w)) * b), (C : ℂ) * (ζ * b);
      (C : ℂ) * (star ζ * d + (ζ * star ζ * (w ⬝ᵥ star w)) * e), 1 + (C : ℂ) * (ζ * e)] := by
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    · rw [Matrix.add_apply, Matrix.one_apply_eq, hmulEntry 0 0, hR0, hL0, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_add,
        dotProduct_smul, dotProduct_smul]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, a, b]
    · rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, hmulEntry 0 1, hR0, hL1,
        Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, b]
    · rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, hmulEntry 1 0, hR1, hL0,
        Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, smul_eq_mul, d, e]
    · rw [Matrix.add_apply, Matrix.one_apply_eq, hmulEntry 1 1, hR1, hL1, Matrix.mulVec_smul,
        Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, e]
  have hwd : (w ⬝ᵥ star w) - (C : ℂ) * d = w ⬝ᵥ (S0⁻¹ *ᵥ star w) := by
    have hd_eq : (C : ℂ) * d = w ⬝ᵥ (((C : ℂ) • (Bᴴ * M0⁻¹ * B)) *ᵥ star w) := by
      rw [show d = (w ᵥ* Bᴴ) ⬝ᵥ (M0⁻¹ *ᵥ (B *ᵥ star w)) by
          dsimp only [d]; rw [Matrix.vecMul_conjTranspose],
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [← hWoodbury, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hd_eq]
  have hdet_alg :
      (1 + (C : ℂ) * (star ζ * a + (ζ * star ζ * (w ⬝ᵥ star w)) * b)) * (1 + (C : ℂ) * (ζ * e)) -
        (C : ℂ) * (ζ * b) * ((C : ℂ) * (star ζ * d + (ζ * star ζ * (w ⬝ᵥ star w)) * e)) =
      1 + (((C : ℂ) * b) * ((w ⬝ᵥ star w) - (C : ℂ) * d) +
        ((C : ℂ) * e) * ((C : ℂ) * a)) * (ζ * star ζ) +
        (ζ * ((C : ℂ) * e) + star ζ * ((C : ℂ) * a)) := by ring
  rw [hmat2, Matrix.det_fin_two_of, hdet_alg, hwd]
  have hα_real : (C : ℂ) * b = ((((C : ℂ) * b).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [b, Complex.mul_im, hα_im])
  have hβ_real : w ⬝ᵥ (S0⁻¹ *ᵥ star w) = (((w ⬝ᵥ (S0⁻¹ *ᵥ star w)).re : ℝ) : ℂ) :=
    Complex.ext rfl hβ_im
  have hnormsq_eq : ((C : ℂ) * e) * ((C : ℂ) * a) =
      ((Complex.normSq ((C : ℂ) * e) : ℝ) : ℂ) := by
    rw [hba, mul_comm, Complex.normSq_eq_conj_mul_self, RCLike.star_def, map_mul,
      Complex.conj_ofReal]
  have htwo_re : ζ * ((C : ℂ) * e) + star ζ * ((C : ℂ) * a) =
      ((2 * (ζ * ((C : ℂ) * e)).re : ℝ) : ℂ) := by
    have hconj_a : star (ζ * ((C : ℂ) * e)) = star ζ * ((C : ℂ) * a) := by
      rw [hba, star_mul', star_mul', RCLike.star_def, Complex.conj_ofReal]
    have hsum := Complex.add_conj (ζ * ((C : ℂ) * e))
    rw [← RCLike.star_def, hconj_a] at hsum; rw [hsum]
  rw [hα_real, hβ_real, hnormsq_eq, htwo_re]; push_cast
  simp only [e, b, Complex.mul_re, Complex.ofReal_re]

private lemma star_mul_matrix_entry_of_max_rankOne {Mr Mi Mt Ms : ℕ} {C : ℝ} (hC : 0 < C)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ)
    (θ : Fin Mi → ℂ) (hθ : IsUnitModulusPhase θ)
    (hmax : ∀ θ' : Fin Mi → ℂ, IsUnitModulusPhase θ' →
      (effectiveCovariance C (effectiveChannel H1 Hm H2 θ') G).det.re ≤
        (effectiveCovariance C (effectiveChannel H1 Hm H2 θ) G).det.re)
    (n : Fin Mi) :
    let H := effectiveChannel H1 Hm H2 θ
    let Y := effectiveCovariance C H G
    let g := (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n
    (star (θ n) * g).im = 0 ∧ 0 ≤ (star (θ n) * g).re := by
  dsimp only
  set H := effectiveChannel H1 Hm H2 θ; set Y := effectiveCovariance C H G
  have hY_pos : Y.PosDef := posDef_effectiveCovariance hC.le H G
  let θ0 := Function.update θ n 0; let B := effectiveChannel H1 Hm H2 θ0 * G
  let M0 : Matrix (Fin Mr) (Fin Mr) ℂ := 1 + (C : ℂ) • (B * Bᴴ)
  let S0 : Matrix (Fin Ms) (Fin Ms) ℂ := 1 + (C : ℂ) • (Bᴴ * B)
  let u0 : Fin Mr → ℂ := fun i ↦ θ n * H1 i n; let w : Fin Ms → ℂ := fun j ↦ (Hm * G) n j
  let α0 : ℝ := ((C : ℂ) * (star u0 ⬝ᵥ (M0⁻¹ *ᵥ u0))).re
  let β0 : ℝ := (w ⬝ᵥ (S0⁻¹ *ᵥ star w)).re
  let γ0 : ℂ := (C : ℂ) * (star (B *ᵥ star w) ⬝ᵥ (M0⁻¹ *ᵥ u0))
  have hM0_pos : M0.PosDef := Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_self_mul_conjTranspose B).smul (RCLike.ofReal_nonneg.mpr hC.le))
  have hM0_det_pos : 0 < M0.det.re := (RCLike.pos_iff.mp hM0_pos.det_pos).1
  have hM0_eq : M0.det = (M0.det.re : ℂ) := Complex.ext rfl (by
    have hc : star M0.det = M0.det := by rw [← Matrix.det_conjTranspose, hM0_pos.isHermitian.eq]
    rw [RCLike.star_def] at hc
    exact Complex.conj_eq_iff_im.mp hc)
  obtain ⟨hα0, hβ0, hdet⟩ := det_effectiveCovariance_update_rankOne hC H1 Hm H2 G θ n
  have hdet_re_all : ∀ ζ : ℂ,
      (effectiveCovariance C (effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ))) G).det.re =
        M0.det.re * (1 + (α0 * β0 + Complex.normSq γ0) * (ζ * star ζ).re +
          2 * (ζ * γ0).re) := fun ζ ↦ by
    rw [hdet ζ, show (M0.det * (((1 : ℂ) + (((α0 * β0 + Complex.normSq γ0 : ℝ) : ℂ)) *
        (ζ * star ζ)) + ((2 * (ζ * γ0).re : ℝ) : ℂ))).re =
      M0.det.re * (1 + (α0 * β0 + Complex.normSq γ0) * (ζ * star ζ).re + 2 * (ζ * γ0).re) from by
      conv_lhs => rw [hM0_eq]
      rw [Complex.re_ofReal_mul]; simp [Complex.add_re, Complex.mul_re]]
  have hdet_re : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      (effectiveCovariance C (effectiveChannel H1 Hm H2 (Function.update θ n (θ n * ζ))) G).det.re =
        M0.det.re * (1 + α0 * β0 + Complex.normSq γ0 + 2 * (ζ * γ0).re) := fun ζ hζ ↦ by
    have hζconj : ζ * star ζ = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
    rw [hdet_re_all ζ, hζconj, Complex.one_re, mul_one]; ring_nf
  have hζ_max : ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ * γ0).re ≤ γ0.re := fun ζ hζ ↦ by
    have hθ' : IsUnitModulusPhase (Function.update θ n (θ n * ζ)) := fun m ↦ by
      by_cases hm : m = n
      · subst hm; simp [Function.update_self, hθ m, hζ]
      · rw [Function.update_of_ne hm]; exact hθ m
    have hle := hmax (Function.update θ n (θ n * ζ)) hθ'
    have hre1 := hdet_re 1 (by simp)
    rw [show Function.update θ n (θ n * 1) = θ by simp, one_mul] at hre1
    rw [hdet_re ζ hζ, hre1] at hle
    linarith [(mul_le_mul_iff_of_pos_left hM0_det_pos).mp hle]
  have hγ0_nonneg : γ0.im = 0 ∧ 0 ≤ γ0.re := by
    by_cases hγ : γ0 = 0
    · simp [hγ]
    · set ζ0 : ℂ := star γ0 / (‖γ0‖ : ℂ); have hnorm : 0 < ‖γ0‖ := norm_pos_iff.mpr hγ
      have hζ0_norm : ‖ζ0‖ = 1 := by simp [ζ0, div_self hnorm.ne']
      have hprod : ζ0 * γ0 = (‖γ0‖ : ℂ) := by
        simp only [ζ0, div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul']
        have hne : (‖γ0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'; field_simp
      have hre_eq : γ0.re = ‖γ0‖ := le_antisymm (Complex.re_le_norm γ0)
        (by simpa only [hprod, Complex.ofReal_re] using hζ_max ζ0 hζ0_norm)
      have hnsq : γ0.re ^ 2 + γ0.im ^ 2 = ‖γ0‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hre_eq] at hnsq; exact ⟨sq_eq_zero_iff.mp (by linarith), hre_eq ▸ hnorm.le⟩
  let δ : Fin Mi → ℝ := Pi.single n (1 : ℝ)
  have hDetCurve : ∀ t : ℝ,
      (effectiveCovariance C (effectiveChannel H1 Hm H2
        (fun m ↦ θ m * Complex.exp (Complex.I * ((t * δ m : ℝ) : ℂ)))) G).det.re =
      M0.det.re * (1 + α0 * β0 + Complex.normSq γ0 +
        2 * (Complex.exp (Complex.I * (t : ℂ)) * γ0).re) := fun t ↦ by
    rw [show (fun m ↦ θ m * Complex.exp (Complex.I * ((t * δ m : ℝ) : ℂ))) =
        Function.update θ n (θ n * Complex.exp (Complex.I * (t : ℂ))) from by
        ext m; by_cases hm : m = n <;> simp [δ, hm]]
    exact hdet_re _ (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t)
  have hDeriv_curve1 : HasDerivAt
      (fun t : ℝ ↦ M0.det.re * (1 + α0 * β0 + Complex.normSq γ0 +
        2 * (Complex.exp (Complex.I * (t : ℂ)) * γ0).re))
      (2 * M0.det.re * (-γ0.im)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) * γ0)
        (Complex.I * γ0) 0 := by simpa [mul_comm] using (HasDerivAt.cexp hlin).mul_const γ0
    have hre := (Complex.reCLM.hasFDerivAt (x := γ0)).comp_hasDerivAt_of_eq 0 hexp (by simp)
    convert (((((show HasDerivAt (fun t : ℝ ↦ 2 * (Complex.exp (Complex.I * (t : ℂ)) * γ0).re)
        (2 * (Complex.I * γ0).re) 0 from by
      simpa only [Function.comp_def, Complex.reCLM_apply] using hre.const_mul 2)).const_add
        (1 + α0 * β0 + Complex.normSq γ0))).const_mul M0.det.re) using 1
    simp [Complex.mul_re]; ring
  let v : Fin Mi → ℂ := fun m ↦ Complex.I * (δ m : ℂ) * θ m
  let ΔH := H1 * irsReflectionMatrix v * Hm
  let ΔCov := (C : ℂ) • (ΔH * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔHᴴ)
  have hγ0 : (fun m ↦ θ m * Complex.exp (Complex.I * (((0 : ℝ) * δ m : ℝ) : ℂ))) = θ := by
    ext m; simp
  have hγstar : ∀ m : Fin Mi,
      HasDerivAt (fun t : ℝ ↦ star (θ m * Complex.exp (Complex.I * ((t * δ m : ℝ) : ℂ))))
        (star (v m)) 0 := fun m ↦ by
    rw [show star (v m) = -(Complex.I * (δ m : ℂ) * star (θ m)) by
      simp [v, star_mul', RCLike.star_def, Complex.conj_I]]
    exact complex_star_exp_I_deriv (θ m) (δ m)
  have hDerivEq : Y.det.re * (Y⁻¹ * ΔCov).trace.re = 2 * M0.det.re * (-γ0.im) :=
    ((hasDerivAt_det_re_of_cov hY_pos (hasDerivAt_effectiveCovariance_of_curve C H1 Hm H2 G hγ0
      (fun m ↦ complex_exp_I_deriv (θ m) (δ m)) hγstar) (by rw [hγ0])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (hDetCurve t).symm)).unique hDeriv_curve1
  have him0 : (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n).im = 0 := by
    have htr_eq := trace_inv_mul_cov_deriv_re C H G hY_pos H1 Hm v
    have hsum_eq : (∑ m : Fin Mi, (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) m m * star (v m)).re =
        (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n).im := by
      rw [Finset.sum_eq_single n]
      · have hv0 : star (v n) = -(Complex.I * star (θ n)) := by
          simp [v, δ, star_mul', RCLike.star_def, Complex.conj_I]
        rw [hv0, show (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n * -(Complex.I * star (θ n)) =
          -(Complex.I * (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n)) by ring]
        simp [Complex.mul_re]
      · intro m _ hmn; simp [v, δ, hmn]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    dsimp only at htr_eq; rw [htr_eq, hsum_eq, hγ0_nonneg.1, neg_zero, mul_zero] at hDerivEq
    have hY_det_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY_pos.det_pos).1
    have hne : Y.det.re * (2 * C) ≠ 0 := by positivity
    rw [← mul_assoc] at hDerivEq
    exact (mul_eq_zero.mp hDerivEq).resolve_left hne
  let v_rad : Fin Mi → ℂ := Pi.single n (θ n)
  let ΔH_rad := H1 * irsReflectionMatrix v_rad * Hm
  let ΔCov_rad := (C : ℂ) • (ΔH_rad * G * Gᴴ * Hᴴ + H * G * Gᴴ * ΔH_radᴴ)
  have hγ_rad1 : Function.update θ n (((1 : ℝ) : ℂ) * θ n) = θ := by ext m; simp
  have hid1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp
  have hγ_rad_deriv : ∀ m : Fin Mi,
      HasDerivAt (fun s : ℝ ↦ Function.update θ n ((s : ℂ) * θ n) m) (v_rad m) 1 := fun m ↦ by
    by_cases hm : m = n
    · subst hm; rw [show (fun s : ℝ ↦ Function.update θ m ((s : ℂ) * θ m) m) =
        fun s : ℝ ↦ (s : ℂ) * θ m from by ext s; simp [Function.update_self]]
      simpa [v_rad] using hid1.mul_const (θ m)
    · rw [show (fun s : ℝ ↦ Function.update θ n ((s : ℂ) * θ n) m) = fun _ : ℝ ↦ θ m from by
        ext s; simp [Function.update_of_ne hm]]
      have hv0 : v_rad m = 0 := by simp [v_rad, hm]
      rw [hv0]
      exact hasDerivAt_const 1 (θ m)
  have hγ_rad_star : ∀ m : Fin Mi,
      HasDerivAt (fun s : ℝ ↦ star (Function.update θ n ((s : ℂ) * θ n) m))
        (star (v_rad m)) 1 := fun m ↦ by
    by_cases hm : m = n
    · subst hm; rw [show (fun s : ℝ ↦ star (Function.update θ m ((s : ℂ) * θ m) m)) =
        fun s : ℝ ↦ (s : ℂ) * star (θ m) from by
        ext s; simp [Function.update_self, star_mul', RCLike.star_def, Complex.conj_ofReal]]
      simpa [v_rad] using hid1.mul_const (star (θ m))
    · rw [show (fun s : ℝ ↦ star (Function.update θ n ((s : ℂ) * θ n) m)) =
        fun _ : ℝ ↦ star (θ m) from by ext s; simp [Function.update_of_ne hm]]
      have hv0 : star (v_rad m) = 0 := by simp [v_rad, hm]
      rw [hv0]
      exact hasDerivAt_const 1 (star (θ m))
  have hRadCurve : ∀ s : ℝ,
      (effectiveCovariance C
        (effectiveChannel H1 Hm H2 (Function.update θ n ((s : ℂ) * θ n))) G).det.re =
      M0.det.re * (1 + (α0 * β0 + Complex.normSq γ0) * s ^ 2 + 2 * γ0.re * s) := fun s ↦ by
    rw [show Function.update θ n ((s : ℂ) * θ n) = Function.update θ n (θ n * (s : ℂ)) by
      simp [mul_comm], hdet_re_all (s : ℂ),
      show (((s : ℂ) * star (s : ℂ))).re = s ^ 2 from by
        simp [RCLike.star_def, Complex.conj_ofReal]; ring,
      show (((s : ℂ) * γ0)).re = γ0.re * s from by rw [Complex.re_ofReal_mul]; ring]; ring
  have hDeriv_rad_poly : HasDerivAt
      (fun s : ℝ ↦ M0.det.re * (1 + (α0 * β0 + Complex.normSq γ0) * s ^ 2 + 2 * γ0.re * s))
      (M0.det.re * (2 * (α0 * β0 + Complex.normSq γ0) + 2 * γ0.re)) 1 := by
    convert ((((by simpa using hasDerivAt_pow 2 (1 : ℝ)
      : HasDerivAt (fun s : ℝ ↦ s ^ 2) _ 1).const_mul
      (α0 * β0 + Complex.normSq γ0)).const_add 1).add
      (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 * γ0.re) :
        HasDerivAt (fun s : ℝ ↦ 2 * γ0.re * s) _ 1)).const_mul M0.det.re using 1; ring
  have hDerivRadEq : Y.det.re * (Y⁻¹ * ΔCov_rad).trace.re =
      M0.det.re * (2 * (α0 * β0 + Complex.normSq γ0) + 2 * γ0.re) :=
    ((hasDerivAt_det_re_of_cov hY_pos (hasDerivAt_effectiveCovariance_of_curve C H1 Hm H2 G
      hγ_rad1 hγ_rad_deriv hγ_rad_star) (by rw [hγ_rad1])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hRadCurve s).symm)).unique hDeriv_rad_poly
  have hnonneg_re : 0 ≤ (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n).re := by
    have htr_rad_eq := trace_inv_mul_cov_deriv_re C H G hY_pos H1 Hm v_rad
    have hsum_rad : (∑ m : Fin Mi, (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) m m * star (v_rad m)).re =
        (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n).re := by
      rw [Finset.sum_eq_single n]
      · simp [v_rad, mul_comm]
      · intro m _ hmn; simp [v_rad, hmn]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    dsimp only at htr_rad_eq; rw [htr_rad_eq, hsum_rad] at hDerivRadEq
    have hnonneg_rhs : 0 ≤ M0.det.re * (2 * (α0 * β0 + Complex.normSq γ0) + 2 * γ0.re) :=
      mul_nonneg hM0_det_pos.le
        (by linarith [add_nonneg (mul_nonneg hα0 hβ0) (Complex.normSq_nonneg γ0), hγ0_nonneg.2])
    have hY_det_pos : 0 < Y.det.re := (RCLike.pos_iff.mp hY_pos.det_pos).1
    have hprod_nonneg : 0 ≤ (Y.det.re * (2 * C)) *
        (star (θ n) * (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n).re := by
      rw [mul_assoc, hDerivRadEq]; exact hnonneg_rhs
    exact nonneg_of_mul_nonneg_right hprod_nonneg (by positivity)
  exact ⟨him0, hnonneg_re⟩

/-- **Unconditional existence of a feasible fixed point of Algorithm 1**:
for all positive problem parameters `P, \sigma_n^2, \rho, \tau > 0`, positive stream count
`0 < M_s \le M_r, M_t`, arbitrary channel matrices `(\mathbf{H}_1, \mathbf{H}_m, \mathbf{H}_2)`,
arbitrary default phases `\boldsymbol{\varphi}_0`, and any iteration index `k`, there exists a
feasible iterate `s` satisfying `admmApgStep ... k s hs.2.2.2.2 = s`. -/
theorem exists_admmApgStep_fixedPoint {Mr Mi Mt Ms : ℕ} {P σnSq ρ τ : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ) (k : ℕ) :
    ∃ s : AdmmApgIterate Mr Mi Mt Ms, ∃ hs : IsFeasibleAdmmApgIterate s,
      admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2 = s := by
  obtain ⟨G0, θ, hmax⟩ := exists_isSpectralEfficiencyMax hP.le hσn.le (hMs.trans_le hMt) hMs
    H1 Hm H2
  set C := snrFactor P σnSq Ms; have hC : 0 < C := snrFactor_pos hP hσn hMs
  set H := effectiveChannel H1 Hm H2 θ
  set G := fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt
  set Y := effectiveCovariance C H G; set Z := (ρ⁻¹ : ℂ) • Y⁻¹
  have hY_pos : Y.PosDef := posDef_effectiveCovariance hC.le H G
  have hZ_herm : Z.IsHermitian := by
    change ((ρ⁻¹ : ℂ) • Y⁻¹)ᴴ = (ρ⁻¹ : ℂ) • Y⁻¹
    rw [Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
      hY_pos.inv.isHermitian.eq]
  have hG_feas : IsTransmitPowerFeasible G :=
    isTransmitPowerFeasible_fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt
  have hG_max : IsSpectralEfficiencyMax P σnSq H1 Hm H2 G θ :=
    ⟨hG_feas, hmax.2.1, fun G' θ' hG' hθ' ↦ (hmax.2.2 G' θ' hG' hθ').trans
      ((fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency hMs hP hσn H1 Hm H2 θ hMr hMt).2
        G0 hmax.1.le)⟩
  let s : AdmmApgIterate Mr Mi Mt Ms := ⟨G, Y, θ, θ, Z⟩
  have hs : IsFeasibleAdmmApgIterate s := ⟨hG_feas, hY_pos, hmax.2.1, hmax.2.1, hZ_herm⟩
  refine ⟨s, hs, ?_⟩
  have hY_eq :
      auxClosedFormOfHermitian ρ (isHermitian_auxMatrixTarget C H G hs.2.2.2.2) = Y := by
    symm; refine eq_auxClosedFormOfHermitian_of_sub_inv_eq hρ
      (isHermitian_auxMatrixTarget C H G hs.2.2.2.2) hY_pos ?_
    rw [auxMatrixTarget_def, ← effectiveCovariance_def]
  have hθ_max : ∀ θ' : Fin Mi → ℂ, IsUnitModulusPhase θ' →
      (effectiveCovariance C (effectiveChannel H1 Hm H2 θ') G).det.re ≤
        (effectiveCovariance C H G).det.re := fun θ' hθ' ↦ by
    have hse := hG_max.2.2 G θ' hG_feas hθ'; simp only [spectralEfficiency_def, Real.logb] at hse
    exact (Real.log_le_log_iff (det_effectiveCovariance_pos hC.le _ G)
      (det_effectiveCovariance_pos hC.le H G)).mp
      ((div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mp hse)
  have hθ_eq : apgPhaseUpdate C H1 Hm H2 G Y Z τ (apgStepSize (k + 1)) φ0 θ θ = θ := by
    ext n
    obtain ⟨him0, hre0⟩ := star_mul_matrix_entry_of_max_rankOne hC H1 Hm H2 G θ hmax.2.1 hθ_max n
    set g := (H1ᴴ * Y⁻¹ * H * G * Gᴴ * Hmᴴ) n n; set c : ℝ := (star (θ n) * g).re
    have hθn_norm : ‖θ n‖ = 1 := hmax.2.1 n
    have hθn_ne : θ n ≠ 0 := by intro h; simp [h] at hθn_norm
    have hprod : star (θ n) * g = (c : ℂ) := Complex.ext rfl him0
    have hg_eq : g = (c : ℂ) * θ n := by
      have hmul : θ n * (star (θ n) * g) = (θ n * star (θ n)) * g := by ring
      have hunit : θ n * star (θ n) = 1 := by
        rw [RCLike.star_def, Complex.mul_conj', hθn_norm]; norm_num
      rw [hprod] at hmul; rw [hunit, one_mul] at hmul; linear_combination -hmul
    have hE : phaseResidual C H1 Hm H2 G Y Z θ = (ρ⁻¹ : ℂ) • Y⁻¹ := by
      rw [phaseResidual_eq_sub_effectiveCovariance]; simp only [Y, H, Z]; abel
    have hgrad : phaseGrad C H1 Hm H2 G Y Z θ n = ((-2 * C * ρ⁻¹ * c : ℝ) : ℂ) * θ n := by
      rw [phaseGrad_apply, hE]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      change (-2 * (C : ℂ)) * ((ρ⁻¹ : ℂ) * g) = _; rw [hg_eq]; push_cast; ring
    have hα_pos : 0 < 1 + 2 * C * τ⁻¹ * ρ⁻¹ * c := by
      have hterm : 0 ≤ 2 * C * τ⁻¹ * ρ⁻¹ * c := by positivity
      linarith
    have hξ : apgExtrapolate (apgStepSize (k + 1)) θ θ n -
        ((1 / τ : ℝ) : ℂ) * phaseGrad C H1 Hm H2 G Y Z θ n =
        ((1 + 2 * C * τ⁻¹ * ρ⁻¹ * c : ℝ) : ℂ) * θ n := by
      simp only [apgExtrapolate_apply, sub_self, mul_zero, add_zero, hgrad]; push_cast; ring
    have hξ_ne : apgExtrapolate (apgStepSize (k + 1)) θ θ n -
        ((1 / τ : ℝ) : ℂ) * phaseGrad C H1 Hm H2 G Y Z θ n ≠ 0 := by
      rw [hξ]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne') hθn_ne
    have hnorm : ‖apgExtrapolate (apgStepSize (k + 1)) θ θ n -
        ((1 / τ : ℝ) : ℂ) * phaseGrad C H1 Hm H2 G Y Z θ n‖ = 1 + 2 * C * τ⁻¹ * ρ⁻¹ * c := by
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, hθn_norm, mul_one]
    rw [apgPhaseUpdate_def, unitModulusProj_of_ne_zero φ0 hξ_ne, hnorm, hξ]
    have hne : ((1 + 2 * C * τ⁻¹ * ρ⁻¹ * c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hα_pos.ne'
    field_simp
  have hZ_eq : admmDualUpdate C H G Y Z = Z := by rw [admmDualUpdate_eq_self_iff]
  have hstep_prec :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).precoder = G := by
    rw [admmApgStep_precoder]
  have hstep_aux :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).auxCov = Y := by
    rw [admmApgStep_auxCov]; exact hY_eq
  have hstep_phase :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).phase = θ := by
    rw [admmApgStep_phase, hstep_prec, hstep_aux]; exact hθ_eq
  have hstep_prev :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).prevPhase = θ := by
    rw [admmApgStep_prevPhase]
  have hstep_dual :
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2).dualCov = Z := by
    rw [admmApgStep_dualCov, hstep_phase, hstep_prec, hstep_aux]; exact hZ_eq
  exact AdmmApgIterate.ext hstep_prec hstep_aux hstep_phase hstep_prev hstep_dual

end Algorithm1

end Papers.arxiv_2510_26279

