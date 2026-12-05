module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15854.ReformulatedVP
public import Papers.arxiv_2510_15854.SplittingAndRPE
public import Papers.arxiv_2510_15854.CSLDGScheme
public import Papers.arxiv_2510_15854.APDefs
public import Papers.arxiv_2510_15854.APConsistency
public import Papers.arxiv_2510_15854.StabilityAnalysis

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Asymptotic-Preserving Conclusion and Source Discrepancy Verifications

Synthesis of the consistency, $L^2$ stability, and linearized von Neumann spectral stability
theorems into the weak asymptotic-preserving (`IsWeakAP`) conclusion for AP-CSLDG-1, a spatially
inhomogeneous multi-step ($N = 2$) witness for `lieSemiDiscrete_consistency_error` with active
electric field $\partial_x\phi^0 \ne 0$, and concrete Lean witnesses on genuine mathematical
carriers documenting every source discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2510_15854.apCsldg1_isWeakAP`: weak AP conclusion combining uniform-in-$\lambda$
  operator stability (`csldgStepX_phaseL2Norm_le` and `vonNeumannAmpMatrix_eigenvalue_norm_le_one`)
  and well-prepared quasi-neutral consistency (`lieSemiDiscrete_consistency_error`).
- `Papers.arxiv_2510_15854.not_isQuasiNeutralWellPrepared_two_mul_smooth`: ill-prepared initial
  data fails `IsQuasiNeutralWellPrepared`.
- `Papers.arxiv_2510_15854.lieSemiDiscrete_consistency_inhomogeneous_witness`: spatially
  inhomogeneous multi-step ($N = 2$) intended-domain witness for
  `lieSemiDiscrete_consistency_error` with compactly supported $C^\infty$ velocity profile,
  active electric field $\partial_x\phi^0(\pi/2) \ne 0$, and strictly positive remainder bounds.
- `Papers.arxiv_2510_15854.errataLinearShearProfile`,
  `Papers.arxiv_2510_15854.errata_lemma2_sign_counterexample`: smooth exact solution of $RP^0$
  and $RP^\lambda$ demonstrating the $-t$ sign in the density evolution formula.
- `Papers.arxiv_2510_15854.errata_hermite_fourth_coeff_counterexample`: exact $t^4$ witness
  demonstrating the $\Delta t^2 / 48$ (rather than $\Delta t^2 / 192$) fourth-derivative
  coefficient in the Hermite second-derivative stencil.
- `Papers.arxiv_2510_15854.errata_consistency_constant_time_factor`: finite-time factor
  demonstration for $T > 1$ in the consistency bound constants.
- `Papers.arxiv_2510_15854.errata_csldgStepV_first_moment_periodicity_counterexample`: genuine
  $v$-periodic `IsCSLDGStepV` counterexample showing that the unguarded first-moment identity
  requires vanishing of $f_h^*$ on the velocity-boundary strip.
- `Papers.arxiv_2510_15854.errata_polytropic_linearization_gamma_ne_one`: derivative of the
  polytropic pressure closure $p(\rho) = \rho^\gamma$ at $\rho = 1$ equals $\gamma \ne 1$ for
  $\gamma > 1$.
- `Papers.arxiv_2510_15854.errata_vonNeumannAmpMatrix_jordan_growth`: exact $n$-step power
  formula exhibiting the defective $2 \times 2$ Jordan block of $B^{-1} A$ at $\mu = 1$ for
  $k \ne 0$.

## Source correspondence

- `section4.tex` (`arXiv:2510.15854v1`, lines 62–140, 328–334):
  `apCsldg1_isWeakAP`, `lieSemiDiscrete_consistency_inhomogeneous_witness`.
- `{section2,section3,section4}.tex` (`arXiv:2510.15854v1`):
  formal discrepancy counterexamples and repaired identities documented in
  `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace Papers.arxiv_2510_15854

/-! ### Weak AP conclusion for the AP-CSLDG-1 scheme -/

/-- Weak asymptotic-preserving summary for AP-CSLDG-1: on the class of well-prepared initial
distributions `IsQuasiNeutralWellPrepared vMin vMax`, the scheme simultaneously satisfies:
(1) for every $\lambda > 0$, reduction of the first-order semi-discrete RPE on well-prepared data
to $\partial_x [(\lambda^2 + \rho^0 \Delta t^2) \partial_x \phi^{n+1}] =
  \Delta t^2 \partial_{xx} S^0$,
(2) uniform-in-$\lambda$ operator stability with constant $C = 1$ combining $L^2$ non-expansiveness
of $\mathcal{S}_{\mathbf{f}}^h$ (`csldgStepX_phaseL2Norm_le`) and linearized von Neumann spectral
stability $\|\mu\| \le 1$ of the $H_{\mathbf{E}}$ amplification matrix $B^{-1} A$
(`vonNeumannAmpMatrix_eigenvalue_norm_le_one`), and
(3) quasi-neutral limit consistency combining exact recovery of `IsQuasiNeutralLimRPE` at
$\lambda = 0$ (`isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero`) and first-order error bounds
$\|\rho^N - 1\|_{L^2(\Omega_x)} \le (C_1 + C_2) \Delta t$ and
$\|\partial_x(\rho u)^N\|_{L^2(\Omega_x)} \le C_2 \Delta t$ (`lieSemiDiscrete_consistency_error`)
up to any finite time $T = N \Delta t$. -/
theorem apCsldg1_isWeakAP {vMin vMax xL xR T cMax cBarMax : ℝ}
    (hx : xL ≤ xR) (hv : vMin ≤ vMax) :
    IsWeakAP (IsQuasiNeutralWellPrepared vMin vMax)
      (fun lam f0 ↦
        ∀ (dt : ℝ) (phiNew : ℝ → ℝ),
          IsFirstOrderDiscreteRPE lam dt (vpDensitySlice f0 vMin vMax)
            (vpMomentumSlice f0 vMin vMax) (vpMomentumTensorSlice f0 vMin vMax) phiNew →
          ∀ x,
            deriv (fun y ↦ (lam ^ 2 + vpDensitySlice f0 vMin vMax y * dt ^ 2) *
              deriv phiNew y) x =
              dt ^ 2 * deriv (deriv (vpMomentumTensorSlice f0 vMin vMax)) x)
      (fun lam (δ : {dt : ℝ // 0 < dt} × ℝ × ℝ) _ C ↦
        (∀ (Nx Nv k : ℕ) (t0 : ℝ) (fOld fStar : ℝ → ℝ → ℝ),
          1 ≤ Nx → 1 ≤ Nv →
          TensorPolyDG xL xR vMin vMax Nx Nv k fOld →
          (∀ v, Function.Periodic (fun x ↦ fOld x v) (xR - xL)) →
          (∀ v a b, IntervalIntegrable (fun x ↦ fOld x v) volume a b) →
          (∀ v a b, IntervalIntegrable (fun x ↦ |fOld x v| ^ 2) volume a b) →
          IsCSLDGStepX xL xR vMin vMax Nx Nv k t0 δ.1.val fOld fStar →
          phaseL2Norm xL xR vMin vMax fStar ≤ C * phaseL2Norm xL xR vMin vMax fOld) ∧
        (∀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin' (vonNeumannAmpMatrix lam δ.1.val δ.2.1 δ.2.2)) μ →
          ‖μ‖ ≤ C))
      (fun f0 ↦
        (∀ (dt : ℝ) (phiNew : ℝ → ℝ), dt ≠ 0 →
          IsFirstOrderDiscreteRPE 0 dt (vpDensitySlice f0 vMin vMax)
            (vpMomentumSlice f0 vMin vMax) (vpMomentumTensorSlice f0 vMin vMax) phiNew →
          IsQuasiNeutralLimRPE (vpDensitySlice f0 vMin vMax)
            (vpMomentumTensorSlice f0 vMin vMax) phiNew) ∧
        (∀ (N : ℕ) (dt : ℝ) (f fStar : ℕ → ℝ → ℝ → ℝ) (phi : ℕ → ℝ → ℝ),
          0 ≤ dt → (N : ℝ) * dt = T → f 0 = f0 →
          (∀ n < N, ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ f n p.1 p.2)) →
          (∀ n < N, ContDiff ℝ (2 : ℕ) (phi n)) →
          (∀ n < N, ∀ x, fStar n x vMin = 0 ∧ fStar n x vMax = 0) →
          (∀ n < N, IsLieSemiDiscreteStep vMin vMax dt (f n) (fStar n) (f (n + 1)) (phi n)) →
          (∀ n < N, spatialL2Norm xL xR
            (lieMomentumGradRem dt vMin vMax (deriv (phi n)) (f n) (fStar n)) ≤ cMax) →
          (∀ n < N, spatialL2Norm xL xR
            (lieDensityRem dt vMin vMax (deriv (phi n)) (f n) (fStar n)) ≤ cBarMax) →
          spatialL2Norm xL xR (fun x ↦ vpDensitySlice (f N) vMin vMax x - 1) ≤
            (T * cBarMax + (T + T ^ 2 / 2) * cMax) * dt ∧
          spatialL2Norm xL xR (deriv (vpMomentumSlice (f N) vMin vMax)) ≤
            (T + T ^ 2 / 2) * cMax * dt)) := by
  rw [isWeakAP_iff]
  intro f0 hf0
  obtain ⟨hrho0, hJ0⟩ := (isQuasiNeutralWellPrepared_iff vMin vMax f0).mp hf0
  refine ⟨fun lam _ dt phiNew hrpe x ↦ ?_, ⟨1, fun lam _ δ ↦ ⟨?_, ?_⟩⟩,
    ⟨fun dt phiNew hdt hrpe ↦
      isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero hdt hrho0 hJ0 hrpe, ?_⟩⟩
  · have hEq := (hrpe x).2.2.2.2
    rw [hrho0 x, hJ0 x] at hEq
    linarith
  · intro Nx Nv k t0 fOld fStar hNx hNv hdg hper hint hsq hstep
    rw [one_mul]
    exact csldgStepX_phaseL2Norm_le hx hv hNx hNv hdg hper hint hsq hstep
  · intro μ hμ
    exact vonNeumannAmpMatrix_eigenvalue_norm_le_one δ.1.property hμ
  · intro N dt f fStar phi hdt hT h0 hf hphi hbc hstep hMomRem hDenRem
    have hinit : IsQuasiNeutralWellPrepared vMin vMax (f 0) := h0.symm ▸ hf0
    exact lieSemiDiscrete_consistency_error hx hdt hT hf hphi hbc hstep hinit hMomRem hDenRem

/-- Ill-prepared initial data separation: doubling the smooth equilibrium profile fails
`IsQuasiNeutralWellPrepared` because $\rho^0(0) = 2 \ne 1$. -/
theorem not_isQuasiNeutralWellPrepared_two_mul_smooth :
    ¬ IsQuasiNeutralWellPrepared (-1) 1 (fun x v ↦ 2 * smoothQuasiNeutralProfile x v 0) := by
  intro hwp
  have hrho : vpDensitySlice (fun x v ↦ 2 * smoothQuasiNeutralProfile x v 0) (-1) 1 0 = 2 := by
    have h1 := (isVP1D_smoothQuasiNeutralProfile 0).2.1.2 0 0 ⟨le_rfl, zero_le_one⟩
    rw [vpDensitySlice_apply, intervalIntegral.integral_const_mul]
    rw [vpDensity_apply] at h1
    rw [h1, mul_one]
  have h1 := ((isQuasiNeutralWellPrepared_iff _ _ _).mp hwp).1 0
  linarith

/-! ### Spatially inhomogeneous multi-step witness for semi-discrete Lie consistency -/

private lemma integral_pos_of_cont_nonneg_at_pt {h : ℝ → ℝ} {v0 : ℝ} (hcont : Continuous h)
    (hnn : ∀ v, 0 ≤ h v) (hv0 : v0 ∈ Icc (-1 : ℝ) 1) (hpos : 0 < h v0) :
    0 < ∫ v in (-2 : ℝ)..2, h v := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := v0))
    (h v0 / 2) (half_pos hpos)
  let d : ℝ := min (δ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by norm_num)
  have hd_le1 : d ≤ 1 / 2 := min_le_right _ _
  have hd_lt : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have h1 : (∫ v in (-2 : ℝ)..2, h v) =
      ((∫ v in (-2 : ℝ)..v0, h v) + ∫ v in v0..(v0 + d), h v) + ∫ v in (v0 + d)..2, h v := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
  have hL : 0 ≤ ∫ v in (-2 : ℝ)..v0, h v :=
    intervalIntegral.integral_nonneg (by linarith [hv0.1]) fun v _ ↦ hnn v
  have hR : 0 ≤ ∫ v in (v0 + d)..2, h v :=
    intervalIntegral.integral_nonneg (by linarith [hv0.2, hd_le1]) fun v _ ↦ hnn v
  have hM : d * (h v0 / 2) ≤ ∫ v in v0..(v0 + d), h v := by
    have hconst : ∫ _ in v0..(v0 + d), (h v0 / 2) = d * (h v0 / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun v hv ↦ ?_
    have hdist : dist v v0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hv.2]
    have hlt := hδ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hpos_m : 0 < d * (h v0 / 2) := mul_pos hd_pos (half_pos hpos)
  linarith

private lemma integral_odd_two {g : ℝ → ℝ} (hodd : ∀ v : ℝ, g (-v) = -g v) :
    ∫ v in (-2 : ℝ)..2, g v = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2) g
  simp only [neg_neg] at h
  have hneg : (∫ v in (-2 : ℝ)..2, g (-v)) = -∫ v in (-2 : ℝ)..2, g v := by
    rw [intervalIntegral.integral_congr fun v _ ↦ hodd v, intervalIntegral.integral_neg]
  linarith

private lemma contDiff_antideriv_of_contDiff {E : ℝ → ℝ} {m : ℕ} (hE : ContDiff ℝ (m : ℕ) E) :
    ContDiff ℝ ((m + 1 : ℕ)) (fun x ↦ ∫ y in (0 : ℝ)..x, E y) := by
  have hderiv : ∀ x, HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, E y) (E x) x :=
    fun x ↦ (hE.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hcast : (((m + 1 : ℕ) : WithTop ℕ∞)) = ((m : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  have hdeq : deriv (fun z ↦ ∫ y in (0 : ℝ)..z, E y) = E := funext fun x ↦ (hderiv x).deriv
  simpa [hdeq] using hE

private lemma contDiff_vpDensitySlice_of_contDiff {f : ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (vpDensitySlice f vMin vMax) := by
  simpa [vpDensitySlice_def] using hf.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma contDiff_vpMomentumTensorSlice_of_contDiff {f : ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (vpMomentumTensorSlice f vMin vMax) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 * f q.1 q.2
  have hg : ContDiff ℝ (m : ℕ∞) g := (contDiff_snd.pow 2).mul hf
  simpa [g, vpMomentumTensorSlice_def] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)

/-- Spatially inhomogeneous multi-step ($N = 2$) intended-domain witness for
`lieSemiDiscrete_consistency_error`: using a $C^\infty$ compactly supported velocity bump inside
$[-1/2, 1/2] \subset [-2, 2]$, there exist $\Delta t > 0$, $C^3$ phase-space iterates
`f, fStar : ℕ → ℝ → ℝ → ℝ`, $C^2$ potentials `phi : ℕ → ℝ → ℝ`, and strictly positive remainder
bounds `cMax, cBarMax > 0` satisfying every hypothesis of `lieSemiDiscrete_consistency_error` with
$N = 2$, $T = 2 \Delta t$, active electric field $\partial_x\phi^0(\pi/2) \ne 0$, and the
resulting first-order consistency error bounds. -/
theorem lieSemiDiscrete_consistency_inhomogeneous_witness :
    ∃ (dt cMax cBarMax : ℝ) (f fStar : ℕ → ℝ → ℝ → ℝ) (phi : ℕ → ℝ → ℝ),
      0 < dt ∧ 0 < cMax ∧ 0 < cBarMax ∧
      IsQuasiNeutralWellPrepared (-2) 2 (f 0) ∧
      deriv (phi 0) (Real.pi / 2) ≠ 0 ∧
      (∀ n < 2, ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ f n p.1 p.2)) ∧
      (∀ n < 2, ContDiff ℝ (2 : ℕ) (phi n)) ∧
      (∀ n < 2, ∀ x, fStar n x (-2) = 0 ∧ fStar n x 2 = 0) ∧
      (∀ n < 2, IsLieSemiDiscreteStep (-2) 2 dt (f n) (fStar n) (f (n + 1)) (phi n)) ∧
      (∀ n < 2, spatialL2Norm 0 (2 * Real.pi)
        (lieMomentumGradRem dt (-2) 2 (deriv (phi n)) (f n) (fStar n)) ≤ cMax) ∧
      (∀ n < 2, spatialL2Norm 0 (2 * Real.pi)
        (lieDensityRem dt (-2) 2 (deriv (phi n)) (f n) (fStar n)) ≤ cBarMax) ∧
      spatialL2Norm 0 (2 * Real.pi) (fun x ↦ vpDensitySlice (f 2) (-2) 2 x - 1) ≤
        ((2 * dt) * cBarMax + (2 * dt + (2 * dt) ^ 2 / 2) * cMax) * dt ∧
      spatialL2Norm 0 (2 * Real.pi) (deriv (vpMomentumSlice (f 2) (-2) 2)) ≤
        (2 * dt + (2 * dt) ^ 2 / 2) * cMax * dt := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hβ_cd : ContDiff ℝ (5 : ℕ) (fun v : ℝ ↦ β v) := β.contDiff
  have hβ_zero : ∀ v : ℝ, 1 / 2 ≤ |v| → β v = 0 := fun v hv ↦ by
    by_contra hne
    have hmem : v ∈ Function.support β := hne
    rw [β.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    dsimp [β] at hmem
    linarith
  have hβ_one : ∀ v : ℝ, |v| ≤ 1 / 4 → β v = 1 := fun v hv ↦
    β.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, β] using hv)
  let I0 : ℝ := ∫ v in (-2 : ℝ)..2, β v
  let I2 : ℝ := ∫ v in (-2 : ℝ)..2, v ^ 2 * β v
  let I4 : ℝ := ∫ v in (-2 : ℝ)..2, v ^ 4 * β v
  have hI0_pos : 0 < I0 :=
    integral_pos_of_cont_nonneg_at_pt β.continuous (fun _ ↦ β.nonneg) (v0 := 0)
      ⟨by norm_num, by norm_num⟩ (by rw [hβ_one 0 (by norm_num)]; norm_num)
  have hI2_pos : 0 < I2 :=
    integral_pos_of_cont_nonneg_at_pt ((continuous_pow 2).mul β.continuous)
      (fun v ↦ mul_nonneg (sq_nonneg v) β.nonneg) (v0 := 1 / 8) ⟨by norm_num, by norm_num⟩
      (by rw [hβ_one (1 / 8) (by norm_num)]; norm_num)
  have hI_det_pos : 0 < I0 * I4 - I2 ^ 2 := by
    have hpos_int : 0 < ∫ v in (-2 : ℝ)..2, (I2 - I0 * v ^ 2) ^ 2 * β v :=
      integral_pos_of_cont_nonneg_at_pt
        (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow 2).mul β.continuous)
        (fun v ↦ mul_nonneg (sq_nonneg _) β.nonneg) (v0 := 0) ⟨by norm_num, by norm_num⟩
        (by
          rw [hβ_one 0 (by norm_num)]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            sub_zero, mul_one]
          exact sq_pos_of_pos hI2_pos)
    have hexp : (fun v : ℝ ↦ (I2 - I0 * v ^ 2) ^ 2 * β v) =
        fun v ↦ (I2 ^ 2 * β v - 2 * I0 * I2 * (v ^ 2 * β v)) + I0 ^ 2 * (v ^ 4 * β v) := by
      ext v; ring
    have hβc : Continuous (fun v : ℝ ↦ β v) := β.continuous
    have heq : (∫ v in (-2 : ℝ)..2, (I2 - I0 * v ^ 2) ^ 2 * β v) = I0 * (I0 * I4 - I2 ^ 2) := by
      rw [hexp, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun v : ℝ ↦
          I2 ^ 2 * β v - 2 * I0 * I2 * (v ^ 2 * β v)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun v : ℝ ↦ I0 ^ 2 * (v ^ 4 * β v)).intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun v : ℝ ↦ I2 ^ 2 * β v).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun v : ℝ ↦
            2 * I0 * I2 * (v ^ 2 * β v)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      dsimp only [I0, I2, I4]; ring
    nlinarith
  have hI_det_ne : I2 ^ 2 - I0 * I4 ≠ 0 := by linarith
  let η : ℝ → ℝ := fun v ↦ (I2 - I0 * v ^ 2) * β v
  have hη_cd : ContDiff ℝ (5 : ℕ) η :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).mul hβ_cd
  have hη_zero : ∀ v : ℝ, 1 / 2 ≤ |v| → η v = 0 := fun v hv ↦ by
    dsimp only [η]; rw [hβ_zero v hv, mul_zero]
  have hβc : Continuous (fun v : ℝ ↦ β v) := β.continuous
  have hηc : Continuous η := hη_cd.continuous
  have hη_int0 : ∫ v in (-2 : ℝ)..2, η v = 0 := by
    have hsp : ∀ v, η v = I2 * β v - I0 * (v ^ 2 * β v) := fun v ↦ by dsimp [η]; ring
    rw [intervalIntegral.integral_congr fun v _ ↦ hsp v, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun v : ℝ ↦ I2 * β v).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v : ℝ ↦ I0 * (v ^ 2 * β v)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [I0, I2]; ring
  have hη_int2 : ∫ v in (-2 : ℝ)..2, v ^ 2 * η v = I2 ^ 2 - I0 * I4 := by
    have hsp : ∀ v, v ^ 2 * η v = I2 * (v ^ 2 * β v) - I0 * (v ^ 4 * β v) := fun v ↦ by
      dsimp [η]; ring
    rw [intervalIntegral.integral_congr fun v _ ↦ hsp v, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun v : ℝ ↦ I2 * (v ^ 2 * β v)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v : ℝ ↦ I0 * (v ^ 4 * β v)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [I2, I4]; ring
  obtain ⟨Mη0, hMη0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hηc.continuousOn
  let Mη : ℝ := max 0 Mη0
  have hMη_nn : 0 ≤ Mη := le_max_left 0 Mη0
  have hη_bound : ∀ v : ℝ, |η v| ≤ Mη := fun v ↦ by
    by_cases hv : |v| < 1 / 2
    · have hmem : v ∈ Icc (-1 : ℝ) 1 := by rw [abs_lt] at hv; exact ⟨by linarith, by linarith⟩
      exact (Real.norm_eq_abs _ ▸ hMη0 v hmem).trans (le_max_right 0 Mη0)
    · rw [hη_zero v (not_lt.mp hv), abs_zero]; exact hMη_nn
  have h5_eq : ((5 : ℕ) : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
  have hβ_deriv_cont : Continuous (deriv (fun v : ℝ ↦ β v)) :=
    (h5_eq ▸ hβ_cd).deriv'.continuous
  obtain ⟨Lβ0, hLβ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hβ_deriv_cont.continuousOn
  let Lβ : ℝ := max 0 Lβ0
  have hLβ_nn : 0 ≤ Lβ := le_max_left 0 Lβ0
  have hβ_deriv_bound : ∀ v : ℝ, ‖deriv (fun w : ℝ ↦ β w) v‖ ≤ Lβ := fun v ↦ by
    by_cases hv : |v| ≤ 1
    · rw [abs_le] at hv; exact (hLβ0 v hv).trans (le_max_right 0 Lβ0)
    · have hgt : 1 < |v| := not_le.mp hv
      have hev : (fun w : ℝ ↦ β w) =ᶠ[nhds v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds v (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hw
        have hwa : 1 / 2 ≤ |w| := by
          have := abs_sub_abs_le_abs_sub v w; linarith
        exact hβ_zero w hwa
      rw [hev.deriv_eq, deriv_const, norm_zero]; exact hLβ_nn
  have hβ_lip : ∀ v w : ℝ, |β v - β w| ≤ Lβ * |v - w| := fun v w ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hβ_cd.differentiable (by norm_num) x))
      (fun x _ ↦ hβ_deriv_bound x) (mem_univ w) (mem_univ v)
    simpa [Real.norm_eq_abs] using h
  let eps : ℝ := 1 / (16 * (Mη + 1))
  have heps_pos : 0 < eps := by positivity
  have heps_bnd : 4 * eps * Mη ≤ 1 / 4 := by
    have hpos : 0 < Mη + 1 := by positivity
    dsimp only [eps]
    rw [show 4 * (1 / (16 * (Mη + 1))) * Mη = (4 * Mη) / (16 * (Mη + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let ME : ℝ := 2 * eps * |I2 ^ 2 - I0 * I4|
  have hME_nn : 0 ≤ ME := by positivity
  let dt : ℝ := 1 / (16 * (I0⁻¹ * Lβ * ME + ME + 1))
  have hdt_pos : 0 < dt := by positivity
  have hME_dt : ME * dt ≤ 1 / 2 := by
    have hden : 0 < I0⁻¹ * Lβ * ME + ME + 1 := by positivity
    dsimp only [dt]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ I0⁻¹ * Lβ * ME := by positivity
    linarith
  have hLip_dt : 4 * I0⁻¹ * Lβ * ME * dt ≤ 1 / 4 := by
    have hden : 0 < I0⁻¹ * Lβ * ME + ME + 1 := by positivity
    dsimp only [dt]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let f0 : ℝ → ℝ → ℝ := fun x v ↦ I0⁻¹ * β v + eps * Real.cos x * η v
  let fStar0 : ℝ → ℝ → ℝ := exactHfFlow dt f0
  let E0 : ℝ → ℝ := fun x ↦
    deriv (vpMomentumTensorSlice f0 (-2) 2) x / vpDensitySlice fStar0 (-2) 2 x
  let phi0 : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, E0 y
  let f1 : ℝ → ℝ → ℝ := exactHEFrozenFlow (deriv phi0) dt fStar0
  let fStar1 : ℝ → ℝ → ℝ := exactHfFlow dt f1
  let E1 : ℝ → ℝ := fun x ↦
    deriv (vpMomentumTensorSlice f1 (-2) 2) x / vpDensitySlice fStar1 (-2) 2 x
  let phi1 : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, E1 y
  let f2 : ℝ → ℝ → ℝ := exactHEFrozenFlow (deriv phi1) dt fStar1
  have hf0_cd : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ ↦ f0 p.1 p.2) :=
    (contDiff_const.mul (hβ_cd.comp contDiff_snd)).add
      ((contDiff_const.mul ((Real.contDiff_cos (n := (5 : ℕ))).comp contDiff_fst)).mul
        (hη_cd.comp contDiff_snd))
  have hfStar0_cd : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ ↦ fStar0 p.1 p.2) := by
    change ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ ↦ f0 (p.1 - p.2 * dt) p.2)
    exact hf0_cd.comp ((contDiff_fst.sub (contDiff_snd.mul contDiff_const)).prodMk contDiff_snd)
  have hS0_eq : vpMomentumTensorSlice f0 (-2) 2 =
      fun x ↦ I0⁻¹ * I2 + eps * (I2 ^ 2 - I0 * I4) * Real.cos x := by
    ext x
    rw [vpMomentumTensorSlice_apply]
    have hsp : ∀ v, v ^ 2 * f0 x v = I0⁻¹ * (v ^ 2 * β v) + (eps * Real.cos x) * (v ^ 2 * η v) :=
      fun v ↦ by dsimp [f0]; ring
    rw [intervalIntegral.integral_congr fun v _ ↦ hsp v, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun v : ℝ ↦ I0⁻¹ * (v ^ 2 * β v)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v : ℝ ↦
        (eps * Real.cos x) * (v ^ 2 * η v)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hη_int2]
    dsimp only [I2]; ring
  have hdS0_eq : deriv (vpMomentumTensorSlice f0 (-2) 2) =
      fun x ↦ -(eps * (I2 ^ 2 - I0 * I4)) * Real.sin x := by
    ext x
    rw [hS0_eq]
    have hd : HasDerivAt (fun x ↦ I0⁻¹ * I2 + eps * (I2 ^ 2 - I0 * I4) * Real.cos x)
        (0 + eps * (I2 ^ 2 - I0 * I4) * -Real.sin x) x :=
      (hasDerivAt_const x (I0⁻¹ * I2)).add
        ((Real.hasDerivAt_cos x).const_mul (eps * (I2 ^ 2 - I0 * I4)))
    rw [hd.deriv]; ring
  have hrhoStar0_ge : ∀ x, (1 / 2 : ℝ) ≤ vpDensitySlice fStar0 (-2) 2 x := fun x ↦ by
    rw [vpDensitySlice_apply]
    have hsp : ∀ v, fStar0 x v = I0⁻¹ * β v + eps * (Real.cos (x - v * dt) * η v) :=
      fun v ↦ by dsimp only [fStar0]; rw [exactHfFlow_apply]; dsimp only [f0]; ring
    rw [intervalIntegral.integral_congr fun v _ ↦ hsp v, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun v : ℝ ↦ I0⁻¹ * β v).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v : ℝ ↦
        eps * (Real.cos (x - v * dt) * η v)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 : I0⁻¹ * I0 = 1 := inv_mul_cancel₀ hI0_pos.ne'
    have htail : |∫ v in (-2 : ℝ)..2, Real.cos (x - v * dt) * η v| ≤ 4 * Mη := by
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2)
        (f := fun v ↦ Real.cos (x - v * dt) * η v) (C := Mη) fun v _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (hη_bound v) (abs_nonneg _) zero_le_one).trans
            (by linarith)
      rw [Real.norm_eq_abs] at hnb
      norm_num at hnb; linarith
    have habs : |eps * ∫ v in (-2 : ℝ)..2, Real.cos (x - v * dt) * η v| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos heps_pos]
      calc eps * |∫ v in (-2 : ℝ)..2, Real.cos (x - v * dt) * η v|
          ≤ eps * (4 * Mη) := mul_le_mul_of_nonneg_left htail heps_pos.le
        _ = 4 * eps * Mη := by ring
        _ ≤ 1 / 4 := heps_bnd
    have hge := neg_le_of_abs_le habs
    dsimp only [I0] at h1; linarith
  have hE0_bound : ∀ x, |E0 x| ≤ ME := fun x ↦ by
    dsimp only [E0]
    rw [hdS0_eq, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) (hrhoStar0_ge x)), abs_mul,
      abs_neg, abs_mul, abs_of_pos heps_pos]
    have hnum : eps * |I2 ^ 2 - I0 * I4| * |Real.sin x| ≤ eps * |I2 ^ 2 - I0 * I4| :=
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one x)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hrhoStar0_ge x))]
    have hden := hrhoStar0_ge x
    dsimp only [ME]
    nlinarith [mul_nonneg heps_pos.le (abs_nonneg (I2 ^ 2 - I0 * I4))]
  have hrhoStar0_cd : ContDiff ℝ (5 : ℕ) (vpDensitySlice fStar0 (-2) 2) :=
    contDiff_vpDensitySlice_of_contDiff hfStar0_cd
  have hE0_cd : ContDiff ℝ (4 : ℕ) E0 := by
    have hdS0_cd : ContDiff ℝ (4 : ℕ) (deriv (vpMomentumTensorSlice f0 (-2) 2)) := by
      rw [hdS0_eq]
      exact contDiff_const.mul (Real.contDiff_sin (n := (4 : ℕ)))
    exact hdS0_cd.div (hrhoStar0_cd.of_le (by norm_num))
      fun x ↦ (lt_of_lt_of_le (by norm_num) (hrhoStar0_ge x)).ne'
  have hphi0_cd5 : ContDiff ℝ (5 : ℕ) phi0 := contDiff_antideriv_of_contDiff hE0_cd
  have hdphi0_eq : deriv phi0 = E0 := funext fun x ↦
    (hE0_cd.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv
  have hf1_cd : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ f1 p.1 p.2) := by
    change ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ fStar0 p.1 (p.2 - deriv phi0 p.1 * dt))
    rw [hdphi0_eq]
    exact (hfStar0_cd.of_le (by norm_num)).comp
      (contDiff_fst.prodMk (contDiff_snd.sub ((hE0_cd.comp contDiff_fst).mul contDiff_const)))
  have hfStar1_cd : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ fStar1 p.1 p.2) := by
    change ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ f1 (p.1 - p.2 * dt) p.2)
    exact hf1_cd.comp ((contDiff_fst.sub (contDiff_snd.mul contDiff_const)).prodMk contDiff_snd)
  have hrhoStar1_ge : ∀ x, (1 / 2 : ℝ) ≤ vpDensitySlice fStar1 (-2) 2 x := fun x ↦ by
    rw [vpDensitySlice_apply]
    have hdiff_le : ∀ v ∈ Icc (-2 : ℝ) 2,
        |fStar1 x v - I0⁻¹ * β v| ≤ I0⁻¹ * Lβ * ME * dt + eps * Mη := fun v _ ↦ by
      dsimp only [fStar1, f1, fStar0]
      rw [exactHfFlow_apply, exactHEFrozenFlow_apply, exactHfFlow_apply]
      dsimp only [f0]
      rw [hdphi0_eq]
      let y := x - v * dt
      let w := v - E0 y * dt
      have h1 : |I0⁻¹ * β w + eps * Real.cos (y - w * dt) * η w - I0⁻¹ * β v| ≤
          |I0⁻¹ * (β w - β v)| + |eps * Real.cos (y - w * dt) * η w| := by
        simpa [mul_sub, sub_add_eq_add_sub, add_sub_assoc] using
          abs_add_le (I0⁻¹ * (β w - β v)) (eps * Real.cos (y - w * dt) * η w)
      have h2 : |I0⁻¹ * (β w - β v)| ≤ I0⁻¹ * Lβ * ME * dt := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hI0_pos)]
        have hwv : |w - v| ≤ ME * dt := by
          dsimp only [w]
          rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hdt_pos]
          exact mul_le_mul_of_nonneg_right (hE0_bound y) hdt_pos.le
        calc I0⁻¹ * |β w - β v|
            ≤ I0⁻¹ * (Lβ * |w - v|) :=
              mul_le_mul_of_nonneg_left (hβ_lip w v) (inv_nonneg.mpr hI0_pos.le)
          _ ≤ I0⁻¹ * (Lβ * (ME * dt)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwv hLβ_nn)
                (inv_nonneg.mpr hI0_pos.le)
          _ = I0⁻¹ * Lβ * ME * dt := by ring
      have h3 : |eps * Real.cos (y - w * dt) * η w| ≤ eps * Mη := by
        rw [abs_mul, abs_mul, abs_of_pos heps_pos]
        calc eps * |Real.cos (y - w * dt)| * |η w|
            ≤ eps * 1 * Mη := by
              have h1 := mul_le_mul (Real.abs_cos_le_one (y - w * dt)) (hη_bound w)
                (abs_nonneg _) zero_le_one
              rw [mul_assoc]
              exact (mul_le_mul_of_nonneg_left h1 heps_pos.le).trans_eq (by ring)
          _ = eps * Mη := by ring
      linarith
    have hint1 : IntervalIntegrable (fun v ↦ fStar1 x v) volume (-2) 2 :=
      (hfStar1_cd.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun v ↦ I0⁻¹ * β v) volume (-2) 2 :=
      (continuous_const.mul β.continuous).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2)
      (f := fun v ↦ fStar1 x v - I0⁻¹ * β v) (C := I0⁻¹ * Lβ * ME * dt + eps * Mη) fun v hv ↦ by
        rw [Real.norm_eq_abs]
        exact hdiff_le v (by rw [uIoc_of_le (by norm_num)] at hv; exact Ioc_subset_Icc_self hv)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      show I0⁻¹ * ∫ v in (-2 : ℝ)..2, β v = 1 from inv_mul_cancel₀ hI0_pos.ne',
      Real.norm_eq_abs] at hnorm
    norm_num at hnorm
    have hge := neg_le_of_abs_le hnorm
    linarith
  have hrhoStar1_cd : ContDiff ℝ (4 : ℕ) (vpDensitySlice fStar1 (-2) 2) :=
    contDiff_vpDensitySlice_of_contDiff hfStar1_cd
  have hS1_cd : ContDiff ℝ (4 : ℕ) (vpMomentumTensorSlice f1 (-2) 2) :=
    contDiff_vpMomentumTensorSlice_of_contDiff hf1_cd
  have hE1_cd : ContDiff ℝ (3 : ℕ) E1 := by
    have h4_eq : ((4 : ℕ) : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    exact (h4_eq ▸ hS1_cd).deriv'.div (hrhoStar1_cd.of_le (by norm_num))
      fun x ↦ (lt_of_lt_of_le (by norm_num) (hrhoStar1_ge x)).ne'
  have hphi1_cd4 : ContDiff ℝ (4 : ℕ) phi1 := contDiff_antideriv_of_contDiff hE1_cd
  have hdphi1_eq : deriv phi1 = E1 := funext fun x ↦
    (hE1_cd.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv
  let f : ℕ → ℝ → ℝ → ℝ := fun n ↦ match n with | 0 => f0 | 1 => f1 | _ => f2
  let fStar : ℕ → ℝ → ℝ → ℝ := fun n ↦ match n with | 0 => fStar0 | _ => fStar1
  let phi : ℕ → ℝ → ℝ := fun n ↦ match n with | 0 => phi0 | _ => phi1
  let cMax : ℝ := max 1 (max
    (spatialL2Norm 0 (2 * Real.pi) (lieMomentumGradRem dt (-2) 2 (deriv phi0) f0 fStar0))
    (spatialL2Norm 0 (2 * Real.pi) (lieMomentumGradRem dt (-2) 2 (deriv phi1) f1 fStar1)))
  let cBarMax : ℝ := max 1 (max
    (spatialL2Norm 0 (2 * Real.pi) (lieDensityRem dt (-2) 2 (deriv phi0) f0 fStar0))
    (spatialL2Norm 0 (2 * Real.pi) (lieDensityRem dt (-2) 2 (deriv phi1) f1 fStar1)))
  have hinit : IsQuasiNeutralWellPrepared (-2) 2 (f 0) := by
    rw [isQuasiNeutralWellPrepared_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · change vpDensitySlice f0 (-2) 2 x = 1
      rw [vpDensitySlice_apply]
      have hsp : ∀ v, f0 x v = I0⁻¹ * β v + (eps * Real.cos x) * η v := fun _ ↦ rfl
      rw [intervalIntegral.integral_congr fun v _ ↦ hsp v, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun v : ℝ ↦ I0⁻¹ * β v).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun v : ℝ ↦ (eps * Real.cos x) * η v).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hη_int0,
        mul_zero, add_zero]
      exact inv_mul_cancel₀ hI0_pos.ne'
    · change deriv (vpMomentumSlice f0 (-2) 2) x = 0
      have hJ0 : vpMomentumSlice f0 (-2) 2 = fun _ ↦ 0 := funext fun y ↦ by
        rw [vpMomentumSlice_apply]
        exact integral_odd_two fun v ↦ by
          dsimp only [f0, η]; rw [β.neg v]; ring
      rw [hJ0, deriv_const]
  have hdphi0_ne : deriv (phi 0) (Real.pi / 2) ≠ 0 := by
    change deriv phi0 (Real.pi / 2) ≠ 0
    rw [hdphi0_eq]
    dsimp only [E0]
    rw [hdS0_eq]
    dsimp only
    rw [Real.sin_pi_div_two, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero heps_pos.ne' hI_det_ne))
      (lt_of_lt_of_le (by norm_num) (hrhoStar0_ge _)).ne'
  have hf_cd : ∀ n < 2, ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ f n p.1 p.2) := fun n hn ↦ by
    interval_cases n
    · exact hf0_cd.of_le (by norm_num)
    · exact hf1_cd.of_le (by norm_num)
  have hphi_cd : ∀ n < 2, ContDiff ℝ (2 : ℕ) (phi n) := fun n hn ↦ by
    interval_cases n
    · exact hphi0_cd5.of_le (by norm_num)
    · exact hphi1_cd4.of_le (by norm_num)
  have hbc : ∀ n < 2, ∀ x, fStar n x (-2) = 0 ∧ fStar n x 2 = 0 := fun n hn x ↦ by
    interval_cases n
    · change fStar0 x (-2) = 0 ∧ fStar0 x 2 = 0
      simp only [fStar0, exactHfFlow_apply, f0]
      constructor <;> rw [hβ_zero _ (by norm_num), hη_zero _ (by norm_num)] <;> ring
    · change fStar1 x (-2) = 0 ∧ fStar1 x 2 = 0
      simp only [fStar1, f1, fStar0, exactHfFlow_apply, exactHEFrozenFlow_apply, f0, hdphi0_eq]
      have hb1 : 1 / 2 ≤ |-2 - E0 (x - -2 * dt) * dt| := by
        have hE := hE0_bound (x - -2 * dt)
        have hEdt : |E0 (x - -2 * dt) * dt| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hdt_pos]
          exact (mul_le_mul_of_nonneg_right hE hdt_pos.le).trans hME_dt
        rw [abs_le] at hEdt
        rw [abs_of_nonpos (by linarith)]; linarith
      have hb2 : 1 / 2 ≤ |2 - E0 (x - 2 * dt) * dt| := by
        have hE := hE0_bound (x - 2 * dt)
        have hEdt : |E0 (x - 2 * dt) * dt| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hdt_pos]
          exact (mul_le_mul_of_nonneg_right hE hdt_pos.le).trans hME_dt
        rw [abs_le] at hEdt
        rw [abs_of_nonneg (by linarith)]; linarith
      exact ⟨by rw [hβ_zero _ hb1, hη_zero _ hb1]; ring,
        by rw [hβ_zero _ hb2, hη_zero _ hb2]; ring⟩
  have hstep : ∀ n < 2, IsLieSemiDiscreteStep (-2) 2 dt (f n) (fStar n) (f (n + 1)) (phi n) := by
    intro n hn
    interval_cases n
    · change IsLieSemiDiscreteStep (-2) 2 dt f0 fStar0 f1 phi0
      rw [isLieSemiDiscreteStep_iff, isQuasiNeutralLimRPE_iff]
      refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ ?_⟩
      have hprod : (fun y ↦ vpDensitySlice fStar0 (-2) 2 y * deriv phi0 y) =
          deriv (vpMomentumTensorSlice f0 (-2) 2) := funext fun y ↦ by
        rw [hdphi0_eq]; dsimp only [E0]
        exact mul_div_cancel₀ _ (lt_of_lt_of_le (by norm_num) (hrhoStar0_ge y)).ne'
      have hdS0_diff : DifferentiableAt ℝ (deriv (vpMomentumTensorSlice f0 (-2) 2)) x := by
        rw [hdS0_eq]
        exact ((Real.hasDerivAt_sin x).const_mul _).differentiableAt
      refine ⟨hphi0_cd5.differentiable (by norm_num) x, hprod ▸ hdS0_diff, hdS0_diff, by rw [hprod]⟩
    · change IsLieSemiDiscreteStep (-2) 2 dt f1 fStar1 f2 phi1
      rw [isLieSemiDiscreteStep_iff, isQuasiNeutralLimRPE_iff]
      refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ ?_⟩
      have hprod : (fun y ↦ vpDensitySlice fStar1 (-2) 2 y * deriv phi1 y) =
          deriv (vpMomentumTensorSlice f1 (-2) 2) := funext fun y ↦ by
        rw [hdphi1_eq]; dsimp only [E1]
        exact mul_div_cancel₀ _ (lt_of_lt_of_le (by norm_num) (hrhoStar1_ge y)).ne'
      have h4_eq : ((4 : ℕ) : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
      have hdS1_diff : DifferentiableAt ℝ (deriv (vpMomentumTensorSlice f1 (-2) 2)) x :=
        ((h4_eq ▸ hS1_cd).deriv').differentiable (by norm_num) x
      refine ⟨hphi1_cd4.differentiable (by norm_num) x, hprod ▸ hdS1_diff, hdS1_diff, by rw [hprod]⟩
  have hMomRem : ∀ n < 2, spatialL2Norm 0 (2 * Real.pi)
      (lieMomentumGradRem dt (-2) 2 (deriv (phi n)) (f n) (fStar n)) ≤ cMax := fun n hn ↦ by
    interval_cases n
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hDenRem : ∀ n < 2, spatialL2Norm 0 (2 * Real.pi)
      (lieDensityRem dt (-2) 2 (deriv (phi n)) (f n) (fStar n)) ≤ cBarMax := fun n hn ↦ by
    interval_cases n
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hcons := lieSemiDiscrete_consistency_error (vMin := -2) (vMax := 2)
    (xL := 0) (xR := 2 * Real.pi) (dt := dt) (T := 2 * dt) (cMax := cMax) (cBarMax := cBarMax)
    (N := 2) (f := f) (fStar := fStar) (phi := phi)
    (by positivity) hdt_pos.le (by norm_num)
    hf_cd hphi_cd hbc hstep hinit hMomRem hDenRem
  exact ⟨dt, cMax, cBarMax, f, fStar, phi, hdt_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hinit, hdphi0_ne, hf_cd, hphi_cd, hbc, hstep,
    hMomRem, hDenRem, hcons.1, hcons.2⟩

/-! ### Source discrepancy verifications (backed counterexamples) -/

/-- Exact smooth free-streaming shear profile on $v \in [-1, 1]$:
$f(x, v, t) = \frac{35}{32} (1 - v^2)^3 + (x - v t) v (1 - v^2)^3$. -/
def errataLinearShearProfile (x v t : ℝ) : ℝ :=
  smoothQuasiNeutralProfile x v t + (x - v * t) * v * (1 - v ^ 2) ^ 3

theorem errataLinearShearProfile_def :
    errataLinearShearProfile =
      fun x v t ↦ smoothQuasiNeutralProfile x v t + (x - v * t) * v * (1 - v ^ 2) ^ 3 := by
  rfl

@[simp, grind =]
theorem errataLinearShearProfile_apply (x v t : ℝ) :
    errataLinearShearProfile x v t =
      smoothQuasiNeutralProfile x v t + (x - v * t) * v * (1 - v ^ 2) ^ 3 := by
  rfl

private lemma integral_odd_unit {g : ℝ → ℝ} (hodd : ∀ v : ℝ, g (-v) = -g v) :
    ∫ v in (-1 : ℝ)..1, g v = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g
  simp only [neg_neg] at h
  have hneg : (∫ v in (-1 : ℝ)..1, g (-v)) = -∫ v in (-1 : ℝ)..1, g v := by
    rw [intervalIntegral.integral_congr fun v _ ↦ hodd v, intervalIntegral.integral_neg]
  linarith

private lemma integral_v2_one_sub_v2_cube :
    ∫ v in (-1 : ℝ)..1, v ^ 2 * (1 - v ^ 2) ^ 3 = 32 / 315 := by
  have hpoly : ∀ v : ℝ, v ^ 2 * (1 - v ^ 2) ^ 3 = v ^ 2 - 3 * v ^ 4 + 3 * v ^ 6 - v ^ 8 :=
    fun v ↦ by ring
  have hprim : ∀ v ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ (1 / 3 : ℝ) * w ^ 3 - (3 / 5 : ℝ) * w ^ 5 +
        (3 / 7 : ℝ) * w ^ 7 - (1 / 9 : ℝ) * w ^ 9) (v ^ 2 * (1 - v ^ 2) ^ 3) v := fun v _ ↦ by
    rw [hpoly]
    have hd := ((((hasDerivAt_pow 3 v).const_mul (1 / 3 : ℝ)).sub
      ((hasDerivAt_pow 5 v).const_mul (3 / 5 : ℝ))).add
      ((hasDerivAt_pow 7 v).const_mul (3 / 7 : ℝ))).sub
      ((hasDerivAt_pow 9 v).const_mul (1 / 9 : ℝ))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun v : ℝ ↦ v ^ 2 * (1 - v ^ 2) ^ 3).intervalIntegrable _ _)]
  norm_num

/-- Smooth exact solution counterexample to the intermediate `+ t` sign in the reformulation
equivalence derivations: `errataLinearShearProfile` with $\phi = 0$ solves both $RP^0$ and
$RP^\lambda$ on $[-1, 1] \times [0, 1]$ with vanishing velocity boundary values, satisfies
$\rho(0, 1) = \rho(0, 0) - 1 \cdot \partial_x(\rho u)(0, 0)$, and violates
$\rho(0, 1) = \rho(0, 0) + 1 \cdot \partial_x(\rho u)(0, 0)$. -/
theorem errata_lemma2_sign_counterexample (lam : ℝ) :
    IsReformulatedQuasiNeutralVP1D errataLinearShearProfile (-1) 1 (fun _ _ ↦ 0) 1 ∧
    IsReformulatedVP1D lam errataLinearShearProfile (-1) 1 (fun _ _ ↦ 0) 1 ∧
    (∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      errataLinearShearProfile x (-1) t = 0 ∧ errataLinearShearProfile x 1 t = 0) ∧
    vpDensity errataLinearShearProfile (-1) 1 0 1 =
      vpDensity errataLinearShearProfile (-1) 1 0 0 -
        1 * deriv (fun y ↦ vpMomentum errataLinearShearProfile (-1) 1 y 0) 0 ∧
    vpDensity errataLinearShearProfile (-1) 1 0 1 ≠
      vpDensity errataLinearShearProfile (-1) 1 0 0 +
        1 * deriv (fun y ↦ vpMomentum errataLinearShearProfile (-1) 1 y 0) 0 := by
  have hvl : IsVlasov1D errataLinearShearProfile (fun _ _ ↦ 0) (-1) 1 1 := by
    intro x v _ t _
    have hdx : HasDerivAt (fun y ↦ errataLinearShearProfile y v t) (v * (1 - v ^ 2) ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
          (y - v * t) * v * (1 - v ^ 2) ^ 3) (0 + (1 - 0) * v * (1 - v ^ 2) ^ 3) x :=
        (hasDerivAt_const x _).add
          ((((hasDerivAt_id x).sub (hasDerivAt_const x _)).mul_const v).mul_const _)
      convert h1 using 1
      · ext y; simp [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      · ring
    have hdt : HasDerivAt (fun s ↦ errataLinearShearProfile x v s)
        (-(v ^ 2 * (1 - v ^ 2) ^ 3)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 +
          (x - v * s) * v * (1 - v ^ 2) ^ 3)
          (0 + (0 - v * 1) * v * (1 - v ^ 2) ^ 3) t :=
        (hasDerivAt_const t _).add
          ((((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).mul_const v).mul_const _)
      convert h1 using 1
      · ext s; simp [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      · ring
    have hdv : DifferentiableAt ℝ (fun w ↦ errataLinearShearProfile x w t) v := by
      simp only [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      fun_prop
    refine ⟨hdx.differentiableAt, hdv, hdt.differentiableAt, differentiableAt_const _, ?_⟩
    rw [hdt.deriv, hdx.deriv, deriv_const]
    ring
  have hS_indep : ∀ t : ℝ, ∃ c : ℝ, ∀ y : ℝ,
      vpMomentumTensor errataLinearShearProfile (-1) 1 y t = c := by
    intro t
    refine ⟨∫ v in (-1 : ℝ)..1,
      (v ^ 2 * smoothQuasiNeutralProfile 0 v t - t * (v ^ 4 * (1 - v ^ 2) ^ 3)), fun y ↦ ?_⟩
    rw [vpMomentumTensor_apply]
    have hsplit : (fun v : ℝ ↦ v ^ 2 * errataLinearShearProfile y v t) =
        fun v ↦ (v ^ 2 * smoothQuasiNeutralProfile 0 v t - t * (v ^ 4 * (1 - v ^ 2) ^ 3)) +
          y * (v ^ 3 * (1 - v ^ 2) ^ 3) := by
      ext v
      simp only [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      ring
    rw [hsplit, intervalIntegral.integral_add
      ((by simp only [smoothQuasiNeutralProfile_apply]; fun_prop : Continuous _).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_odd_unit (g := fun v : ℝ ↦ v ^ 3 * (1 - v ^ 2) ^ 3) (fun v ↦ by ring),
      mul_zero, add_zero]
  have hrp0 : IsReformulatedQuasiNeutralVP1D errataLinearShearProfile (-1) 1 (fun _ _ ↦ 0) 1 := by
    refine ⟨hvl, fun x t _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hS_indep t
    simp only [hc, deriv_const', deriv_const, mul_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, trivial⟩
  have hrpl : IsReformulatedVP1D lam errataLinearShearProfile (-1) 1 (fun _ _ ↦ 0) 1 := by
    refine ⟨hvl, fun x t _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hS_indep t
    simp only [hc, deriv_const', deriv_const, mul_zero, add_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, trivial⟩
  have hbc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      errataLinearShearProfile x (-1) t = 0 ∧ errataLinearShearProfile x 1 t = 0 := by
    intro x t _
    norm_num [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
  have hrho_eq : ∀ t : ℝ,
      vpDensity errataLinearShearProfile (-1) 1 0 t = 1 - (32 / 315 : ℝ) * t := by
    intro t
    rw [vpDensity_apply]
    have hsplit : (fun v : ℝ ↦ errataLinearShearProfile 0 v t) =
        fun v ↦ smoothQuasiNeutralProfile 0 v t - t * (v ^ 2 * (1 - v ^ 2) ^ 3) := by
      ext v
      simp only [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      ring
    have h1 := (isVP1D_smoothQuasiNeutralProfile 0).2.1.2 0 0 ⟨le_rfl, zero_le_one⟩
    rw [vpDensity_apply] at h1
    rw [hsplit, intervalIntegral.integral_sub
      ((by simp only [smoothQuasiNeutralProfile_apply]; fun_prop : Continuous _).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_v2_one_sub_v2_cube]
    have h1' : ∫ v in (-1 : ℝ)..1, smoothQuasiNeutralProfile 0 v t = 1 := by
      simpa only [smoothQuasiNeutralProfile_apply] using h1
    rw [h1']
    ring
  have hmom_eq : ∀ y : ℝ, vpMomentum errataLinearShearProfile (-1) 1 y 0 = (32 / 315 : ℝ) * y := by
    intro y
    rw [vpMomentum_apply]
    have hsplit : (fun v : ℝ ↦ v * errataLinearShearProfile y v 0) =
        fun v ↦ v * smoothQuasiNeutralProfile 0 v 0 + y * (v ^ 2 * (1 - v ^ 2) ^ 3) := by
      ext v
      simp only [errataLinearShearProfile_apply, smoothQuasiNeutralProfile_apply]
      ring
    rw [hsplit, intervalIntegral.integral_add
      ((by simp only [smoothQuasiNeutralProfile_apply]; fun_prop : Continuous _).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_odd_unit (g := fun v : ℝ ↦ v * smoothQuasiNeutralProfile 0 v 0) (fun v ↦ by
        simp only [smoothQuasiNeutralProfile_apply]; ring),
      zero_add, intervalIntegral.integral_const_mul, integral_v2_one_sub_v2_cube]
    ring
  have hdmom : deriv (fun y ↦ vpMomentum errataLinearShearProfile (-1) 1 y 0) 0 = 32 / 315 := by
    have heq : (fun y ↦ vpMomentum errataLinearShearProfile (-1) 1 y 0) =
        fun y ↦ (32 / 315 : ℝ) * y := funext hmom_eq
    rw [heq]
    simp
  refine ⟨hrp0, hrpl, hbc, ?_, ?_⟩
  · rw [hrho_eq 1, hrho_eq 0, hdmom]; norm_num
  · rw [hrho_eq 1, hrho_eq 0, hdmom]; norm_num

/-- Exact quartic witness for the fourth-derivative coefficient in the Hermite second-derivative
stencil: on $g(t) = t^4$ at $t = 0$ with any $\Delta t > 0$, the exact defect is
$\frac{\Delta t^2}{48} g^{(4)}(0)$, not $\frac{\Delta t^2}{192} g^{(4)}(0)$. -/
theorem errata_hermite_fourth_coeff_counterexample {dt : ℝ} (hdt : 0 < dt) :
    let g : ℝ → ℝ := fun t ↦ t ^ 4
    iteratedDeriv 2 g 0 - hermiteSecondDerivStencil g 0 dt =
      (dt ^ 2 / 48) * iteratedDeriv 4 g 0 ∧
    iteratedDeriv 2 g 0 - hermiteSecondDerivStencil g 0 dt ≠
      (dt ^ 2 / 192) * iteratedDeriv 4 g 0 := by
  intro g
  have h1 : deriv g = fun t ↦ 4 * t ^ 3 := by
    ext t
    exact (hasDerivAt_pow 4 t).deriv.trans (by norm_num)
  have h2 : iteratedDeriv 2 g = fun t ↦ 12 * t ^ 2 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hd := (hasDerivAt_pow 3 t).const_mul (4 : ℝ)
    convert hd.deriv using 1
    ring
  have h3 : iteratedDeriv 3 g = fun t ↦ 24 * t := by
    ext t
    rw [iteratedDeriv_succ, h2]
    have hd := (hasDerivAt_pow 2 t).const_mul (12 : ℝ)
    convert hd.deriv using 1
    ring
  have h4 : iteratedDeriv 4 g = fun _ ↦ 24 := by
    ext t
    rw [iteratedDeriv_succ, h3]
    simp
  have hdt2_ne : dt ^ 2 ≠ 0 := (sq_pos_of_pos hdt).ne'
  have hsten : hermiteSecondDerivStencil g 0 dt = -(1 / 2 : ℝ) * dt ^ 2 := by
    rw [hermiteSecondDerivStencil_apply, h1]
    dsimp only [g]
    field_simp [hdt2_ne]
    ring
  rw [h2, h4, hsten]
  refine ⟨by ring, ?_⟩
  intro heq
  have hpos : 0 < dt ^ 2 := sq_pos_of_pos hdt
  nlinarith

/-- Finite-time factor witness for the consistency proof constants:
when $T = N \Delta t > 1$ (e.g. $T = 2, N = 4, \Delta t = 1/2$) and each step bound is $c = 1$,
the summed remainder $N c \Delta t^2 = T c \Delta t$ strictly exceeds $c \Delta t$, so the
constants $C_1, C_2$ must incorporate $T$ and $T^2 / 2$ (as in
`lieSemiDiscrete_consistency_error`). -/
theorem errata_consistency_constant_time_factor :
    let N : ℕ := 4
    let dt : ℝ := 1 / 2
    let c : ℝ := 1
    (N : ℝ) * dt = 2 ∧ (N : ℝ) * c * dt ^ 2 > c * dt := by
  norm_num

/-- Genuine $v$-periodic `IsCSLDGStepV` counterexample to the unguarded first-moment update:
constant $f_h^* = f_h^{n+1} \equiv 1$ on $[0, 1] \times [-1, 1]$ with $N_x = N_v = 1$, $k = 1$,
$\Delta t = 1$, and $\partial_x \phi^{n+1} \equiv 1$ satisfies `IsCSLDGStepV`, `TensorPolyDG`,
and $2$-periodicity in $v$, yet fails
$\int_{-1}^1 f_h^{n+1} v \, \mathrm{d}v = \int_{-1}^1 f_h^* v \, \mathrm{d}v +
\Delta t \partial_x \phi^{n+1} \int_{-1}^1 f_h^* \, \mathrm{d}v$ (`0 ≠ 2`). -/
theorem errata_csldgStepV_first_moment_periodicity_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let dphiX : ℝ → ℝ := fun _ ↦ 1
    let x00 := cellGaussNode 0 1 1 1 0 0
    TensorPolyDG 0 1 (-1) 1 1 1 1 f ∧
    (∀ x, Function.Periodic (fun v ↦ f x v) (1 - (-1))) ∧
    IsCSLDGStepV 0 1 (-1) 1 1 1 1 0 1 dphiX f f ∧
    vpMomentumSlice f (-1) 1 x00 ≠
      vpMomentumSlice f (-1) 1 x00 + 1 * dphiX x00 * vpDensitySlice f (-1) 1 x00 := by
  refine ⟨tensorPolyDG_const 0 1 (-1) 1 1 1 1 1, fun _ _ ↦ rfl,
    ⟨tensorPolyDG_const 0 1 (-1) 1 1 1 1 1, fun _ _ ↦
      isCSLDGStep1D_const_speed_const_profile 1 (-1) 1 1 1 1 0 (0 + 1)⟩, ?_⟩
  simp only [vpMomentumSlice_apply, vpDensitySlice_apply, mul_one, one_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Linearization derivative of the polytropic pressure closure $p(\rho) = \rho^\gamma$ about the
steady state $\rho = 1, u = 0$: for every $\gamma > 1$, the exact linearized slope is
$\gamma \ne 1$ (while `charpoly_vonNeumannAmpMatrix` shows the eigenvalues of $B^{-1} A$ are
independent of $\gamma$). -/
theorem errata_polytropic_linearization_gamma_ne_one {gamma : ℝ} (hgamma : 1 < gamma) :
    deriv (fun r : ℝ ↦ r * (0 : ℝ) ^ 2 + r ^ gamma) 1 = gamma ∧
      deriv (fun r : ℝ ↦ r * (0 : ℝ) ^ 2 + r ^ gamma) 1 ≠ 1 := by
  have hd : deriv (fun r : ℝ ↦ r * (0 : ℝ) ^ 2 + r ^ gamma) 1 = gamma :=
    (hasDerivAt_polytropicMomentumFlux_at_steady gamma).deriv
  exact ⟨hd, by linarith⟩

/-- Exact $n$-step action of `vonNeumannAmpMatrix` exhibiting the defective $2 \times 2$ Jordan
block at $\mu = 1$: for every $\lambda, k, \gamma \in \mathbb{R}$, $\Delta t > 0$, and
$n \in \mathbb{N}$,
$(B^{-1} A)^n [1, 0, \gamma, 0]^T = [1, n i k \gamma \Delta t, \gamma, 0]^T$,
so for $k \ne 0$ and $\gamma \ne 0$ the second coordinate norm grows linearly as
$n |k \gamma \Delta t|$ while every eigenvalue of $B^{-1} A$ has modulus at most $1$. -/
theorem errata_vonNeumannAmpMatrix_jordan_growth {lam dt k gamma : ℝ} (hdt : 0 < dt) (n : ℕ) :
    (vonNeumannAmpMatrix lam dt k gamma ^ n) *ᵥ ![(1 : ℂ), 0, (gamma : ℂ), 0] =
      ![(1 : ℂ), (n : ℂ) * Complex.I * (k : ℂ) * (gamma : ℂ) * (dt : ℂ), (gamma : ℂ), 0] ∧
    ‖((vonNeumannAmpMatrix lam dt k gamma ^ n) *ᵥ ![(1 : ℂ), 0, (gamma : ℂ), 0]) 1‖ =
      (n : ℝ) * |k * gamma * dt| := by
  have hD_ne : ((lam : ℂ) ^ 2 + (dt : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < lam ^ 2 + dt ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hstep : ∀ c : ℂ,
      vonNeumannAmpMatrix lam dt k gamma *ᵥ ![(1 : ℂ), c, (gamma : ℂ), 0] =
        ![(1 : ℂ), c + Complex.I * (k : ℂ) * (gamma : ℂ) * (dt : ℂ), (gamma : ℂ), 0] := by
    intro c
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, vonNeumannAmpMatrix_apply,
        Matrix.mul_apply, vonNeumannMatrixBInv_apply, vonNeumannMatrixA_apply] <;>
      field_simp [hD_ne] <;>
      ring
  have hpow : ∀ m : ℕ,
      (vonNeumannAmpMatrix lam dt k gamma ^ m) *ᵥ ![(1 : ℂ), 0, (gamma : ℂ), 0] =
        ![(1 : ℂ), (m : ℂ) * Complex.I * (k : ℂ) * (gamma : ℂ) * (dt : ℂ), (gamma : ℂ), 0] := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep]
      ext i
      fin_cases i
      · rfl
      · dsimp
        push_cast
        ring
      · rfl
      · rfl
  refine ⟨hpow n, ?_⟩
  rw [hpow n]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, abs_mul, abs_mul]
  ring

end Papers.arxiv_2510_15854

end
