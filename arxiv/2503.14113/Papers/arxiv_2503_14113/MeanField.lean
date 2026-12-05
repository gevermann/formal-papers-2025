module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2503_14113.MeanFieldDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Mean-Field Limit and Full-Control Lyapunov Decay

Empirical measure weak continuity equation, mean-field full-control Lyapunov derivative and
strict decay (`Proposition 4.3`), global exponential decay under uniformly positive kernels, and a
smooth Gaussian non-vacuity witness for the constant-kernel mean-field PDE.

## Main declarations

- **Empirical measure weak continuity equation**:
  - `Papers.arxiv_2503_14113.microEmpiricalMeasure_velocity_eq`
  - `Papers.arxiv_2503_14113.hasDerivAt_integral_microEmpiricalMeasure_full_control`
- **Mean-field full-control Lyapunov decay**:
  - `Papers.arxiv_2503_14113.integral_sub_sq_mul_neg_deriv_flux`
  - `Papers.arxiv_2503_14113.integral_sub_mul_nonlocalOp_eq`
  - `Papers.arxiv_2503_14113.integral_sub_mul_feedback_eq`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfLyapunov_full_control`
  - `Papers.arxiv_2503_14113.mfLyapunov_deriv_nonpos`
  - `Papers.arxiv_2503_14113.mfLyapunov_pos_of_integral_eq_one`
  - `Papers.arxiv_2503_14113.prop_mf_full_control`
  - `Papers.arxiv_2503_14113.mfLyapunov_le_mul_exp`
- **Smooth Gaussian non-vacuity witness**:
  - `Papers.arxiv_2503_14113.gaussianFullControlVar`
  - `Papers.arxiv_2503_14113.gaussianFullControlDensity`
  - `Papers.arxiv_2503_14113.gaussianFullControlDt`
  - `Papers.arxiv_2503_14113.isMeanFieldFullControlSolAt_gaussian`
  - `Papers.arxiv_2503_14113.prop_mf_full_control_gaussian`

## Source correspondence

Formalizes the full-control mean-field results from `main.tex`
(`arXiv:2503.14113`):
- Section 2.2: empirical measure `\mu^N(t)` and weak form of the
  mean-field continuity equation `\eqref{eq:mf_linear}`
- Section 4.1: Proposition `\ref{prop:mf_full_control}` on the time
  derivative and strict decay of `\mathcal{L}^\mu(t)`, together with exponential decay under
  uniformly positive interaction kernels

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter (Tendsto atBot atTop)
open MeasureTheory (AEStronglyMeasurable Integrable Measure volume)
open Metric (ball)

namespace Papers.arxiv_2503_14113

/-! ### 1. Empirical measure weak continuity equation -/

section EmpiricalContinuity

/-- At any particle position `x i`, the measure-valued mean-field velocity field evaluated on
`microEmpiricalMeasure N x` equals the microscopic full-control velocity field. -/
theorem microEmpiricalMeasure_velocity_eq (P : ℝ → ℝ → ℝ) (N : ℕ) (k c : ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    nonlocalOpMeasure P (microEmpiricalMeasure N x) (x i) +
      k * (firstMomentMeasure (microEmpiricalMeasure N x) - c) =
    interactionField P N x i + meanFeedback N k c x := by
  rw [nonlocalOpMeasure_microEmpiricalMeasure, firstMomentMeasure_microEmpiricalMeasure,
    meanFeedback_def]

/-- Along any full-control closed-loop microscopic trajectory `x`, testing `microEmpiricalMeasure N`
against any differentiable observable `φ` satisfies the weak form of the mean-field continuity
equation. -/
theorem hasDerivAt_integral_microEmpiricalMeasure_full_control {P : ℝ → ℝ → ℝ} {N : ℕ}
    {k c : ℝ} {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x)
    {φ φ' : ℝ → ℝ} (hφ : ∀ y : ℝ, HasDerivAt φ (φ' y) y) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y : ℝ, φ y ∂microEmpiricalMeasure N (x s))
      (∫ y : ℝ, φ' y * (nonlocalOpMeasure P (microEmpiricalMeasure N (x t)) y +
        k * (firstMomentMeasure (microEmpiricalMeasure N (x t)) - c))
        ∂microEmpiricalMeasure N (x t)) t := by
  have heq : (fun s ↦ ∫ y : ℝ, φ y ∂microEmpiricalMeasure N (x s)) =
      fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, φ (x s i) := by
    ext s
    exact integral_microEmpiricalMeasure N (x s) φ
  rw [heq, integral_microEmpiricalMeasure]
  refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (1 / (N : ℝ))
  have hi : HasDerivAt (fun s ↦ φ (x s i))
      (φ' (x t i) * (interactionField P N (x t) i + 1 * meanFeedback N k c (x t))) t :=
    (hφ (x t i)).comp t (hx.hasDerivAt t i)
  rwa [one_mul, ← microEmpiricalMeasure_velocity_eq P N k c (x t) i] at hi

end EmpiricalContinuity

/-! ### 2. Mean-field full-control Lyapunov decay -/

section MeanFieldFullControl

/-- Integration by parts on `ℝ` for the second centered moment against the divergence of the
mean-field full-control flux. -/
theorem integral_sub_sq_mul_neg_deriv_flux {P : ℝ → ℝ → ℝ} {k c : ℝ}
    {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    ∫ x : ℝ, (x - c) ^ 2 * (-(dtμ t x)) = -(2 * ∫ x : ℝ, (x - c) * mfFullFlux P k c (μ t) x) := by
  rcases hsol with
    ⟨_, _, _, hflux_deriv, hflux_bot, hflux_top, _, hdt_int, hflux_int, _, _, _⟩
  let F : ℝ → ℝ := fun x ↦ (x - c) ^ 2 * mfFullFlux P k c (μ t) x
  let F' : ℝ → ℝ := fun x ↦
    2 * ((x - c) * mfFullFlux P k c (μ t) x) + -((x - c) ^ 2 * dtμ t x)
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c)) x := by
      convert hsub.pow 2 using 1
      ring
    convert hsq.mul (hflux_deriv x) using 1
    dsimp only [F']
    ring
  have hF'_int : Integrable F' volume := (hflux_int.const_mul 2).add hdt_int.neg
  have hftc : ∫ x : ℝ, F' x = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hF'_int hflux_bot hflux_top
  have hadd : ∫ x : ℝ, F' x =
      2 * (∫ x : ℝ, (x - c) * mfFullFlux P k c (μ t) x) +
        -(∫ x : ℝ, (x - c) ^ 2 * dtμ t x) := by
    calc ∫ x : ℝ, F' x
        = ∫ x : ℝ, (2 * ((x - c) * mfFullFlux P k c (μ t) x) + -((x - c) ^ 2 * dtμ t x)) := rfl
      _ = (∫ x : ℝ, 2 * ((x - c) * mfFullFlux P k c (μ t) x)) +
            ∫ x : ℝ, -((x - c) ^ 2 * dtμ t x) :=
          MeasureTheory.integral_add (hflux_int.const_mul 2) hdt_int.neg
      _ = 2 * (∫ x : ℝ, (x - c) * mfFullFlux P k c (μ t) x) +
            -(∫ x : ℝ, (x - c) ^ 2 * dtμ t x) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg]
  have hneg : ∫ x : ℝ, (x - c) ^ 2 * (-(dtμ t x)) = -(∫ x : ℝ, (x - c) ^ 2 * dtμ t x) := by
    have heq : (fun x : ℝ ↦ (x - c) ^ 2 * (-(dtμ t x))) = fun x : ℝ ↦ -((x - c) ^ 2 * dtμ t x) := by
      ext x; ring
    rw [heq, MeasureTheory.integral_neg]
  linarith

/-- Fubini symmetrization identity for the nonlocal interaction contribution to the mean-field
Lyapunov derivative. -/
theorem integral_sub_mul_nonlocalOp_eq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {k c : ℝ} {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    ∫ x : ℝ, (x - c) * μ t x * nonlocalOp P (μ t) x =
      -(1 / 2) * ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 := by
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, hprod1_int, hprod2_int⟩
  let f : ℝ × ℝ → ℝ := fun z ↦ (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * μ t z.1 * μ t z.2
  let g : ℝ × ℝ → ℝ := fun z ↦ P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2
  have hf : Integrable f (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hprod1_int
  have hg : Integrable g (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hprod2_int
  have hlhs : ∫ x : ℝ, (x - c) * μ t x * nonlocalOp P (μ t) x =
      ∫ z : ℝ × ℝ, f z ∂(volume.prod volume) := by
    rw [MeasureTheory.integral_prod f hf]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [nonlocalOp_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    ring
  have hswap : ∫ z : ℝ × ℝ, f z.swap ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, f z ∂(volume.prod volume) :=
    MeasureTheory.integral_prod_swap f
  have hpair : ∀ z : ℝ × ℝ, f z + f z.swap = -g z := by
    intro z
    dsimp only [f, g, Prod.swap]
    rw [hP.symm z.2 z.1]
    ring
  have hsum : ∫ z : ℝ × ℝ, (f z + f z.swap) ∂(volume.prod volume) =
      (∫ z : ℝ × ℝ, f z ∂(volume.prod volume)) +
        ∫ z : ℝ × ℝ, f z.swap ∂(volume.prod volume) :=
    MeasureTheory.integral_add hf hf.swap
  have hneg : ∫ z : ℝ × ℝ, (f z + f z.swap) ∂(volume.prod volume) =
      -(∫ z : ℝ × ℝ, g z ∂(volume.prod volume)) := by
    have heq : (fun z : ℝ × ℝ ↦ f z + f z.swap) = fun z : ℝ × ℝ ↦ -g z := funext hpair
    rw [heq, MeasureTheory.integral_neg]
  rw [hlhs, MeasureTheory.Measure.volume_eq_prod]
  linarith

/-- Evaluation of the feedback control contribution to the mean-field Lyapunov derivative. -/
theorem integral_sub_mul_feedback_eq {P : ℝ → ℝ → ℝ} {k c : ℝ}
    {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    ∫ x : ℝ, (x - c) * μ t x * (k * (firstMoment (μ t) - c)) =
      k * (firstMoment (μ t) - c) ^ 2 := by
  rcases hsol with ⟨_, hμ_mass, hμ_int, _, _, _, _, _, _, hm1_int, _, _⟩
  have hmom : ∫ x : ℝ, (x - c) * μ t x = firstMoment (μ t) - c := by
    have heq : (fun x : ℝ ↦ (x - c) * μ t x) = fun x : ℝ ↦ x * μ t x - c * μ t x := by
      ext x; ring
    rw [heq, MeasureTheory.integral_sub hm1_int (hμ_int.const_mul c),
      MeasureTheory.integral_const_mul, firstMoment_def, hμ_mass, mul_one]
  rw [MeasureTheory.integral_mul_const, hmom]
  ring

/-- Time derivative of the mean-field Lyapunov functional `mfLyapunov c (μ s)` along a classical
full-control solution with symmetric interaction kernel `P`. -/
theorem hasDerivAt_mfLyapunov_full_control {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {k c : ℝ} {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    HasDerivAt (fun s ↦ mfLyapunov c (μ s))
      (-(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2) +
        2 * k * (firstMoment (μ t) - c) ^ 2) t := by
  have hsol' : IsMeanFieldFullControlSolAt P k c μ dtμ t := hsol
  rcases hsol with
    ⟨_, _, hμ_int, _, _, _,
      ⟨ε, hε, hF_meas, hF_int, hF'_meas, ⟨g, hg_int, hg_bound⟩, hdiff⟩,
      _, hflux_int, hm1_int, _, _⟩
  have hdom_deriv :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ (x - c) ^ 2 * μ s x)
      (F' := fun s x ↦ (x - c) ^ 2 * dtμ s x)
      (Metric.ball_mem_nhds t hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) hF_meas)
      hF_int hF'_meas
      (Filter.Eventually.of_forall fun x s hs ↦ by simpa [Real.norm_eq_abs] using hg_bound x s hs)
      hg_int
      (Filter.Eventually.of_forall fun x s hs ↦ (hdiff x s hs).const_mul ((x - c) ^ 2))
  have hdt_eq : ∫ x : ℝ, (x - c) ^ 2 * dtμ t x =
      -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2) +
        2 * k * (firstMoment (μ t) - c) ^ 2 := by
    have hneg_dt : ∫ x : ℝ, (x - c) ^ 2 * dtμ t x =
        -(∫ x : ℝ, (x - c) ^ 2 * (-(dtμ t x))) := by
      have heq : (fun x : ℝ ↦ (x - c) ^ 2 * dtμ t x) =
          fun x : ℝ ↦ -((x - c) ^ 2 * (-(dtμ t x))) := by
        ext x; ring
      rw [heq, MeasureTheory.integral_neg]
    have hsplit : (fun x : ℝ ↦ (x - c) * mfFullFlux P k c (μ t) x) =
        fun x : ℝ ↦ (x - c) * μ t x * nonlocalOp P (μ t) x +
          (x - c) * μ t x * (k * (firstMoment (μ t) - c)) := by
      ext x
      rw [mfFullFlux_def]
      ring
    have hfb_int : Integrable (fun x : ℝ ↦ (x - c) * μ t x * (k * (firstMoment (μ t) - c)))
        volume := by
      have hsub : Integrable (fun x : ℝ ↦ (x - c) * μ t x) volume := by
        convert hm1_int.sub (hμ_int.const_mul c) using 1
        ext x
        dsimp only [Pi.sub_apply]
        ring
      exact hsub.mul_const (k * (firstMoment (μ t) - c))
    have hnl_int : Integrable (fun x : ℝ ↦ (x - c) * μ t x * nonlocalOp P (μ t) x) volume := by
      have hsub := hflux_int.sub hfb_int
      convert hsub using 1
      ext x
      dsimp only [Pi.sub_apply]
      rw [mfFullFlux_def]
      ring
    rw [hneg_dt, integral_sub_sq_mul_neg_deriv_flux hsol', hsplit,
      MeasureTheory.integral_add hnl_int hfb_int,
      integral_sub_mul_nonlocalOp_eq hP hsol',
      integral_sub_mul_feedback_eq hsol']
    ring
  have hfun : (fun s ↦ mfLyapunov c (μ s)) = fun s ↦ ∫ x : ℝ, (x - c) ^ 2 * μ s x := by
    ext s; exact mfLyapunov_def c (μ s)
  rw [hfun, ← hdt_eq]
  exact hdom_deriv.2

/-- Under a symmetric, nonnegative-off-diagonal interaction kernel `P` and nonpositive feedback
gain `k ≤ 0`, the time derivative of the mean-field Lyapunov functional is nonpositive. -/
theorem mfLyapunov_deriv_nonpos {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {k c : ℝ} (hk : k ≤ 0)
    {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    deriv (fun s ↦ mfLyapunov c (μ s)) t ≤ 0 := by
  have hμ_nonneg : ∀ x, 0 ≤ μ t x := hsol.1
  rw [(hasDerivAt_mfLyapunov_full_control hPs hsol).deriv]
  have hint_nonneg :
      0 ≤ ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 := by
    refine MeasureTheory.integral_nonneg fun z ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hPp.nonneg z.1 z.2) (sq_nonneg _))
      (hμ_nonneg z.1)) (hμ_nonneg z.2)
  have hfb_nonpos : 2 * k * (firstMoment (μ t) - c) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Any integrable nonnegative probability density on `ℝ` with finite second centered moment has
strictly positive mean-field Lyapunov functional `0 < mfLyapunov c f`. -/
theorem mfLyapunov_pos_of_integral_eq_one (c : ℝ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (_hf_int : Integrable f) (hf_mass : ∫ x : ℝ, f x = 1)
    (hf_sq_int : Integrable (fun x ↦ (x - c) ^ 2 * f x)) :
    0 < mfLyapunov c f := by
  by_contra! hle
  have hzero : ∫ x : ℝ, (x - c) ^ 2 * f x = 0 :=
    le_antisymm hle (mfLyapunov_nonneg c hf_nonneg)
  have hae_prod : ∀ᵐ x ∂volume, (x - c) ^ 2 * f x = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)) hf_sq_int).mp hzero
  have hae_ne : ∀ᵐ x ∂volume, x ≠ c := by
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    have hcompl : ({x : ℝ | x ≠ c}ᶜ : Set ℝ) = {c} := by ext x; simp
    rw [hcompl, MeasureTheory.measure_singleton]
  have hae_f : f =ᵐ[volume] 0 := by
    filter_upwards [hae_prod, hae_ne] with x hprod hne
    have hsq : (x - c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
    exact (mul_eq_zero.mp hprod).resolve_left hsq
  have hint_zero : ∫ x : ℝ, f x = 0 := MeasureTheory.integral_eq_zero_of_ae hae_f
  linarith

private theorem ae_prod_ne_fst_snd :
    ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.1 ≠ z.2 := by
  have hmeas : MeasurableSet ({z : ℝ × ℝ | z.1 ≠ z.2}ᶜ : Set (ℝ × ℝ)) := by
    have heq : ({z : ℝ × ℝ | z.1 ≠ z.2}ᶜ : Set (ℝ × ℝ)) = {z : ℝ × ℝ | z.1 = z.2} := by
      ext z; simp
    rw [heq]
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff, MeasureTheory.Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ,
      Prod.mk x ⁻¹' ({z : ℝ × ℝ | z.1 ≠ z.2}ᶜ : Set (ℝ × ℝ)) = ({x} : Set ℝ) := by
    intro x
    ext y
    simp [eq_comm]
  simp_rw [hsec, MeasureTheory.measure_singleton]
  simp

/-- **Proposition 4.3**: under a symmetric,
off-diagonal-positive interaction kernel `P` and strictly negative feedback gain `k < 0`, the
mean-field Lyapunov functional along any classical full-control solution has strictly negative
time derivative. -/
theorem prop_mf_full_control {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {k c : ℝ} (hk : k < 0)
    {μ dtμ : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsMeanFieldFullControlSolAt P k c μ dtμ t) :
    (∃ L' < 0, HasDerivAt (fun s ↦ mfLyapunov c (μ s)) L' t) ∧
      deriv (fun s ↦ mfLyapunov c (μ s)) t < 0 := by
  have hμ_nonneg : ∀ x, 0 ≤ μ t x := hsol.1
  have hμ_mass : ∫ x : ℝ, μ t x = 1 := hsol.2.1
  have hprod2_int :
      Integrable (fun z : ℝ × ℝ ↦ P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2)
        (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hsol.2.2.2.2.2.2.2.2.2.2.2
  have hd := hasDerivAt_mfLyapunov_full_control hPs hsol
  set I : ℝ := ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 ∂(volume.prod volume)
  have hI_eq : ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 = I := by
    rw [MeasureTheory.Measure.volume_eq_prod]
  have hI_nonneg : 0 ≤ I := by
    refine MeasureTheory.integral_nonneg fun z ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hPp.nonneg z.1 z.2) (sq_nonneg _))
      (hμ_nonneg z.1)) (hμ_nonneg z.2)
  have hfb_nonpos : 2 * k * (firstMoment (μ t) - c) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hL'_lt : -I + 2 * k * (firstMoment (μ t) - c) ^ 2 < 0 := by
    by_contra! hge
    have hI0 : I = 0 := by linarith
    have hae_g : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
        P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (f := fun z : ℝ × ℝ ↦ P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2)
        (fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg (hPp.nonneg z.1 z.2) (sq_nonneg _))
          (hμ_nonneg z.1)) (hμ_nonneg z.2))
        hprod2_int).mp hI0
    have hae_prod_zero : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), μ t z.1 * μ t z.2 = 0 := by
      filter_upwards [hae_g, ae_prod_ne_fst_snd] with z hgz hne
      have hPpos : 0 < P z.1 z.2 := hPp.pos_of_ne hne
      have hsqpos : 0 < (z.2 - z.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      have hcoef : P z.1 z.2 * (z.2 - z.1) ^ 2 ≠ 0 := (mul_pos hPpos hsqpos).ne'
      have hrew : (P z.1 z.2 * (z.2 - z.1) ^ 2) * (μ t z.1 * μ t z.2) = 0 := by
        linarith [show P z.1 z.2 * (z.2 - z.1) ^ 2 * μ t z.1 * μ t z.2 =
          (P z.1 z.2 * (z.2 - z.1) ^ 2) * (μ t z.1 * μ t z.2) by ring]
      exact (mul_eq_zero.mp hrew).resolve_left hcoef
    have hint_zero : ∫ z : ℝ × ℝ, μ t z.1 * μ t z.2 ∂(volume.prod volume) = 0 :=
      MeasureTheory.integral_eq_zero_of_ae hae_prod_zero
    have hint_one : ∫ z : ℝ × ℝ, μ t z.1 * μ t z.2 ∂(volume.prod volume) = 1 := by
      rw [MeasureTheory.integral_prod_mul, hμ_mass, mul_one]
    linarith
  rw [hI_eq] at hd
  refine ⟨⟨-I + 2 * k * (firstMoment (μ t) - c) ^ 2, hL'_lt, hd⟩, ?_⟩
  rw [hd.deriv]
  exact hL'_lt

/-- Under a symmetric interaction kernel `P` uniformly bounded below by `pMin`, along any
full-control mean-field solution for `s ≥ 0`, the Lyapunov functional satisfies the global
exponential decay bound
`mfLyapunov c (μ t) ≤ mfLyapunov c (μ 0) * Real.exp (-(min (2 * pMin) (-2 * k)) * t)`. -/
theorem mfLyapunov_le_mul_exp {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    {pMin k c : ℝ} (hPmin : ∀ x y, pMin ≤ P x y)
    {μ dtμ : ℝ → ℝ → ℝ} (hsol : ∀ s ≥ 0, IsMeanFieldFullControlSolAt P k c μ dtμ s)
    {t : ℝ} (ht : 0 ≤ t) :
    mfLyapunov c (μ t) ≤ mfLyapunov c (μ 0) * Real.exp (-(min (2 * pMin) (-2 * k)) * t) := by
  let L : ℝ → ℝ := fun s ↦ mfLyapunov c (μ s)
  let L' : ℝ → ℝ := fun s ↦
    -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2) +
      2 * k * (firstMoment (μ s) - c) ^ 2
  have hderiv : ∀ s ≥ 0, HasDerivAt L (L' s) s := fun s hs ↦
    hasDerivAt_mfLyapunov_full_control hPs (hsol s hs)
  have hdiff_ineq : ∀ s ≥ 0, L' s ≤ -(min (2 * pMin) (-2 * k)) * L s := by
    intro s hs0
    have hs := hsol s hs0
    have hμ_nonneg : ∀ x, 0 ≤ μ s x := hs.1
    have hμ_mass : ∫ x : ℝ, μ s x = 1 := hs.2.1
    have hμ_int : Integrable (μ s) := hs.2.2.1
    have hsq_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * μ s x) := by
      rcases hs with ⟨_, _, _, _, _, _, ⟨_, _, _, h, _⟩, _⟩
      exact h
    have hm1_int : Integrable (fun x : ℝ ↦ x * μ s x) :=
      hs.2.2.2.2.2.2.2.2.2.1
    have hprod2_int :
        Integrable (Function.uncurry fun x y : ℝ ↦ P x y * (y - x) ^ 2 * μ s x * μ s y) :=
      hs.2.2.2.2.2.2.2.2.2.2.2
    have hsub_int : Integrable (fun x : ℝ ↦ (x - c) * μ s x) := by
      convert hm1_int.sub (hμ_int.const_mul c) using 1
      ext x
      dsimp only [Pi.sub_apply]
      ring
    let M : ℝ := firstMoment (μ s) - c
    have hM_eq : ∫ x : ℝ, (x - c) * μ s x = M := by
      have heq : (fun x : ℝ ↦ (x - c) * μ s x) = fun x : ℝ ↦ x * μ s x - c * μ s x := by
        ext x; ring
      dsimp only [M]
      rw [heq, MeasureTheory.integral_sub hm1_int (hμ_int.const_mul c),
        MeasureTheory.integral_const_mul, firstMoment_def, hμ_mass, mul_one]
    have hJ_int : Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2)
        (volume.prod volume) := by
      have h1 : Integrable (fun z : ℝ × ℝ ↦ μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2))
          (volume.prod volume) := hμ_int.mul_prod hsq_int
      have h2 : Integrable (fun z : ℝ × ℝ ↦ 2 * (((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2)))
          (volume.prod volume) := (hsub_int.mul_prod hsub_int).const_mul 2
      have h3 : Integrable (fun z : ℝ × ℝ ↦ ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2)
          (volume.prod volume) := hsq_int.mul_prod hμ_int
      convert (h1.sub h2).add h3 using 1
      ext z
      dsimp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hJ_val : ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2 = 2 * L s - 2 * M ^ 2 := by
      have h1 : Integrable (fun z : ℝ × ℝ ↦ μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2))
          (volume.prod volume) := hμ_int.mul_prod hsq_int
      have h2 : Integrable (fun z : ℝ × ℝ ↦ 2 * (((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2)))
          (volume.prod volume) := (hsub_int.mul_prod hsub_int).const_mul 2
      have h3 : Integrable (fun z : ℝ × ℝ ↦ ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2)
          (volume.prod volume) := hsq_int.mul_prod hμ_int
      calc ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2
          = ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2 ∂(volume.prod volume) := by
              rw [MeasureTheory.Measure.volume_eq_prod]
        _ = ∫ z : ℝ × ℝ,
              ((μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2) -
                2 * (((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2))) +
                ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2) ∂(volume.prod volume) := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
              ring
        _ = (∫ z : ℝ × ℝ, (μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2) -
                2 * (((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2))) ∂(volume.prod volume)) +
              ∫ z : ℝ × ℝ, ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2 ∂(volume.prod volume) :=
              MeasureTheory.integral_add (h1.sub h2) h3
        _ = ((∫ z : ℝ × ℝ, μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2) ∂(volume.prod volume)) -
                ∫ z : ℝ × ℝ, 2 * (((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2))
                  ∂(volume.prod volume)) +
              ∫ z : ℝ × ℝ, ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2 ∂(volume.prod volume) := by
              rw [MeasureTheory.integral_sub h1 h2]
        _ = 2 * L s - 2 * M ^ 2 := by
              have hi1 : ∫ z : ℝ × ℝ, μ s z.1 * ((z.2 - c) ^ 2 * μ s z.2) ∂(volume.prod volume) =
                  (∫ x : ℝ, μ s x) * ∫ y : ℝ, (y - c) ^ 2 * μ s y :=
                MeasureTheory.integral_prod_mul (μ s) (fun y ↦ (y - c) ^ 2 * μ s y)
              have hi2 : ∫ z : ℝ × ℝ, ((z.1 - c) * μ s z.1) * ((z.2 - c) * μ s z.2)
                  ∂(volume.prod volume) =
                  (∫ x : ℝ, (x - c) * μ s x) * ∫ y : ℝ, (y - c) * μ s y :=
                MeasureTheory.integral_prod_mul (fun x ↦ (x - c) * μ s x) (fun y ↦ (y - c) * μ s y)
              have hi3 : ∫ z : ℝ × ℝ, ((z.1 - c) ^ 2 * μ s z.1) * μ s z.2 ∂(volume.prod volume) =
                  (∫ x : ℝ, (x - c) ^ 2 * μ s x) * ∫ y : ℝ, μ s y :=
                MeasureTheory.integral_prod_mul (fun x ↦ (x - c) ^ 2 * μ s x) (μ s)
              rw [MeasureTheory.integral_const_mul, hi1, hi2, hi3,
                hμ_mass, hM_eq, ← mfLyapunov_def]
              dsimp only [L]
              ring
    have hI_lower :
        pMin * (2 * L s - 2 * M ^ 2) ≤
          ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2 := by
      have hprod2_prod :
          Integrable (fun z : ℝ × ℝ ↦ P z.1 z.2 * (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2)
            (volume.prod volume) := by
        rw [← MeasureTheory.Measure.volume_eq_prod]
        exact hprod2_int
      rw [← hJ_val, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (hJ_int.const_mul pMin) hprod2_prod fun z ↦ ?_
      have hnonneg : 0 ≤ (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (hμ_nonneg z.1)) (hμ_nonneg z.2)
      calc pMin * ((z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2)
          ≤ P z.1 z.2 * ((z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2) :=
            mul_le_mul_of_nonneg_right (hPmin z.1 z.2) hnonneg
        _ = P z.1 z.2 * (z.2 - z.1) ^ 2 * μ s z.1 * μ s z.2 := by ring
    have hM_sq_le : M ^ 2 ≤ L s := by
      have hvar_nonneg : 0 ≤ ∫ x : ℝ, ((x - c) - M) ^ 2 * μ s x :=
        MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hμ_nonneg x)
      have hvar_eq : ∫ x : ℝ, ((x - c) - M) ^ 2 * μ s x = L s - M ^ 2 := by
        calc ∫ x : ℝ, ((x - c) - M) ^ 2 * μ s x
            = ∫ x : ℝ, ((x - c) ^ 2 * μ s x - 2 * M * ((x - c) * μ s x) + M ^ 2 * μ s x) := by
                refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
                ring
          _ = (∫ x : ℝ, ((x - c) ^ 2 * μ s x - 2 * M * ((x - c) * μ s x))) +
                ∫ x : ℝ, M ^ 2 * μ s x :=
                MeasureTheory.integral_add (hsq_int.sub (hsub_int.const_mul (2 * M)))
                  (hμ_int.const_mul (M ^ 2))
          _ = ((∫ x : ℝ, (x - c) ^ 2 * μ s x) - ∫ x : ℝ, 2 * M * ((x - c) * μ s x)) +
                ∫ x : ℝ, M ^ 2 * μ s x := by
                rw [MeasureTheory.integral_sub hsq_int (hsub_int.const_mul (2 * M))]
          _ = L s - M ^ 2 := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  ← mfLyapunov_def, hM_eq, hμ_mass]
                dsimp only [L]
                ring
      linarith
    have hL'_bound : L' s ≤ -2 * pMin * L s + 2 * (pMin + k) * M ^ 2 := by
      dsimp only [L', M] at hI_lower ⊢
      linarith
    rcases le_total (pMin + k) 0 with hpk | hpk
    · have hmin : min (2 * pMin) (-2 * k) = 2 * pMin := min_eq_left (by linarith)
      have hrem : 2 * (pMin + k) * M ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      rw [hmin]
      linarith
    · have hmin : min (2 * pMin) (-2 * k) = -2 * k := min_eq_right (by linarith)
      have hrem : 2 * (pMin + k) * M ^ 2 ≤ 2 * (pMin + k) * L s :=
        mul_le_mul_of_nonneg_left hM_sq_le (by linarith)
      rw [hmin]
      linarith
  have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (g := L) (g' := L') (T := 0) (lam := min (2 * pMin) (-2 * k))
    hderiv hdiff_ineq ht
  simpa only [L, sub_zero, neg_mul] using h

end MeanFieldFullControl

/-! ### 3. Smooth Gaussian non-vacuity witness -/

section GaussianWitness

/-- Variance `exp (-2 * pBar * t)` of the centered Gaussian solution to the constant-kernel
full-control mean-field PDE. -/
@[expose] def gaussianFullControlVar (pBar t : ℝ) : ℝ :=
  Real.exp (-2 * pBar * t)

/-- Definitional equality for `gaussianFullControlVar`. -/
theorem gaussianFullControlVar_def (pBar t : ℝ) :
    gaussianFullControlVar pBar t = Real.exp (-2 * pBar * t) := rfl

/-- Evaluation of `gaussianFullControlVar`. -/
@[simp]
theorem gaussianFullControlVar_apply (pBar t : ℝ) :
    gaussianFullControlVar pBar t = Real.exp (-2 * pBar * t) := rfl

/-- Centered Gaussian probability density solving the constant-kernel (`P = fun _ _ ↦ pBar`)
full-control mean-field continuity equation. -/
@[expose] def gaussianFullControlDensity (pBar c t x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
    Real.exp (-((x - c) ^ 2 / (2 * gaussianFullControlVar pBar t)))

/-- Definitional equality for `gaussianFullControlDensity`. -/
theorem gaussianFullControlDensity_def (pBar c t x : ℝ) :
    gaussianFullControlDensity pBar c t x =
      (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
        Real.exp (-((x - c) ^ 2 / (2 * gaussianFullControlVar pBar t))) := rfl

/-- Evaluation of `gaussianFullControlDensity`. -/
@[simp]
theorem gaussianFullControlDensity_apply (pBar c t x : ℝ) :
    gaussianFullControlDensity pBar c t x =
      (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
        Real.exp (-((x - c) ^ 2 / (2 * gaussianFullControlVar pBar t))) := rfl

/-- Exact time derivative `∂_t μ(t, x)` of `gaussianFullControlDensity pBar c`. -/
@[expose] def gaussianFullControlDt (pBar c t x : ℝ) : ℝ :=
  pBar * (1 - (x - c) ^ 2 / gaussianFullControlVar pBar t) *
    gaussianFullControlDensity pBar c t x

/-- Definitional equality for `gaussianFullControlDt`. -/
theorem gaussianFullControlDt_def (pBar c t x : ℝ) :
    gaussianFullControlDt pBar c t x =
      pBar * (1 - (x - c) ^ 2 / gaussianFullControlVar pBar t) *
        gaussianFullControlDensity pBar c t x := rfl

/-- Evaluation of `gaussianFullControlDt`. -/
@[simp]
theorem gaussianFullControlDt_apply (pBar c t x : ℝ) :
    gaussianFullControlDt pBar c t x =
      pBar * (1 - (x - c) ^ 2 / gaussianFullControlVar pBar t) *
        gaussianFullControlDensity pBar c t x := rfl

private theorem integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-b * x ^ 2)) volume := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs : (-1 : ℝ) < (n : ℝ) := by linarith
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hs

private theorem integral_mul_exp_neg_mul_sq_zero {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ -(1 / (2 * b)) * Real.exp (-b * y ^ 2))
        (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (-b)).exp) using 1
      norm_num
    convert hexp.const_mul (-(1 / (2 * b))) using 1
    field_simp [hb0]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_mul_exp_neg_mul_sq hb) ((integrable_exp_neg_mul_sq hb).const_mul _)

private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let F : ℝ → ℝ := fun x ↦ x * Real.exp (-b * x ^ 2)
  let F' : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (-b)).exp) using 1
      norm_num
    convert (hasDerivAt_id x).mul hexp using 1
    · ext y
      rfl
    · dsimp only [F', id_eq]
      ring
  have hF_int : Integrable F volume := integrable_mul_exp_neg_mul_sq hb
  have hF'_int : Integrable F' volume :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul (2 * b))
  have hzero : ∫ x : ℝ, F' x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hsub : ∫ x : ℝ, F' x =
      (∫ x : ℝ, Real.exp (-b * x ^ 2)) - 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    change ∫ x : ℝ, (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) = _
    rw [MeasureTheory.integral_sub (integrable_exp_neg_mul_sq hb)
      ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul (2 * b)),
      MeasureTheory.integral_const_mul]
  rw [integral_gaussian b] at hsub
  have hb0 : b ≠ 0 := hb.ne'
  have hmul : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
    linarith
  calc ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)
      = (1 / (2 * b)) * (2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) := by
        rw [← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hb0), one_mul]
    _ = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by rw [hmul]

private theorem gaussianFullControlDensity_nonneg (pBar c t x : ℝ) :
    0 ≤ gaussianFullControlDensity pBar c t x := by
  rw [gaussianFullControlDensity_apply]
  positivity

private theorem integrable_gaussianFullControlDensity (pBar c t : ℝ) :
    Integrable (gaussianFullControlDensity pBar c t) volume := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
  have hshift :
      Integrable (fun x : ℝ ↦ Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2))
        volume :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have heq : gaussianFullControlDensity pBar c t =
      fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2) := by
    ext x
    rw [gaussianFullControlDensity_apply]
    ring_nf
  rw [heq]
  exact hshift.const_mul _

private theorem integral_gaussianFullControlDensity (pBar c t : ℝ) :
    ∫ x : ℝ, gaussianFullControlDensity pBar c t x = 1 := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t) := by positivity
  have heq : gaussianFullControlDensity pBar c t =
      fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2) := by
    ext x
    rw [gaussianFullControlDensity_apply]
    ring_nf
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2)) c,
    integral_gaussian]
  have hdiv : Real.pi / (1 / (2 * gaussianFullControlVar pBar t)) =
      2 * Real.pi * gaussianFullControlVar pBar t := by
    field_simp
  rw [hdiv, one_div_mul_cancel hsqrt_pos.ne']

private theorem integrable_mul_gaussianFullControlDensity (pBar c t : ℝ) :
    Integrable (fun x : ℝ ↦ x * gaussianFullControlDensity pBar c t x) volume := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
  have h1 : Integrable (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) volume := by
    have hshift := (integrable_mul_exp_neg_mul_sq hb).comp_sub_right c
    have heq : (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) =
        fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
          ((x - c) * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2)) := by
      ext x
      rw [gaussianFullControlDensity_apply]
      ring_nf
    rw [heq]
    exact hshift.const_mul _
  have h2 : Integrable (fun x : ℝ ↦ c * gaussianFullControlDensity pBar c t x) volume :=
    (integrable_gaussianFullControlDensity pBar c t).const_mul c
  convert h1.add h2 using 1
  ext x
  dsimp only [Pi.add_apply]
  ring

private theorem firstMoment_gaussianFullControlDensity (pBar c t : ℝ) :
    firstMoment (gaussianFullControlDensity pBar c t) = c := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
  have hsub : ∫ x : ℝ, (x - c) * gaussianFullControlDensity pBar c t x = 0 := by
    have heq : (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) =
        fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
          ((x - c) * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2)) := by
      ext x
      rw [gaussianFullControlDensity_apply]
      ring_nf
    rw [heq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ u * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2)) c,
      integral_mul_exp_neg_mul_sq_zero hb, mul_zero]
  have heq2 : (fun x : ℝ ↦ x * gaussianFullControlDensity pBar c t x) =
      fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x +
        c * gaussianFullControlDensity pBar c t x := by
    ext x; ring
  have h1 : Integrable (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) volume := by
    convert (integrable_mul_gaussianFullControlDensity pBar c t).sub
      ((integrable_gaussianFullControlDensity pBar c t).const_mul c) using 1
    ext x
    dsimp only [Pi.sub_apply]
    ring
  rw [firstMoment_def, heq2,
    MeasureTheory.integral_add h1 ((integrable_gaussianFullControlDensity pBar c t).const_mul c),
    MeasureTheory.integral_const_mul, hsub, integral_gaussianFullControlDensity]
  ring

private theorem nonlocalOp_const_gaussianFullControlDensity (pBar c t x : ℝ) :
    nonlocalOp (fun _ _ ↦ pBar) (gaussianFullControlDensity pBar c t) x = -pBar * (x - c) := by
  have heq : (fun y : ℝ ↦ pBar * (y - x) * gaussianFullControlDensity pBar c t y) =
      fun y : ℝ ↦ pBar * (y * gaussianFullControlDensity pBar c t y -
        x * gaussianFullControlDensity pBar c t y) := by
    ext y; ring
  rw [nonlocalOp_def, heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrable_mul_gaussianFullControlDensity pBar c t)
      ((integrable_gaussianFullControlDensity pBar c t).const_mul x),
    MeasureTheory.integral_const_mul, ← firstMoment_def,
    firstMoment_gaussianFullControlDensity, integral_gaussianFullControlDensity]
  ring

private theorem hasDerivAt_gaussianFullControlDensity_x (pBar c t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gaussianFullControlDensity pBar c t y)
      (-((x - c) / gaussianFullControlVar pBar t) * gaussianFullControlDensity pBar c t x) x := by
  have hv0 : gaussianFullControlVar pBar t ≠ 0 := (Real.exp_pos _).ne'
  have hquad : HasDerivAt (fun y : ℝ ↦ -((y - c) ^ 2 / (2 * gaussianFullControlVar pBar t)))
      (-((x - c) / gaussianFullControlVar pBar t)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c)) x := by
      convert hsub.pow 2 using 1
      norm_num
    convert (hsq.div_const (2 * gaussianFullControlVar pBar t)).neg using 1
    field_simp
  convert hquad.exp.const_mul (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) using 1
  · ext y
    rw [gaussianFullControlDensity_apply]
  · rw [gaussianFullControlDensity_apply]
    ring

private theorem hasDerivAt_gaussianFullControlDensity_t (pBar c t x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gaussianFullControlDensity pBar c r x)
      (gaussianFullControlDt pBar c t x) t := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hv0 : gaussianFullControlVar pBar t ≠ 0 := hv.ne'
  have hpi : 0 < 2 * Real.pi * gaussianFullControlVar pBar t := by positivity
  have hv_deriv : HasDerivAt (fun r : ℝ ↦ gaussianFullControlVar pBar r)
      (-2 * pBar * gaussianFullControlVar pBar t) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * pBar * r) (-2 * pBar) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * pBar)
    convert hlin.exp using 1
    · ext r
      rw [gaussianFullControlVar_apply]
    · rw [gaussianFullControlVar_apply]
      ring
  have hsqrt_deriv : HasDerivAt
      (fun r : ℝ ↦ Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar r))
      ((-2 * pBar * Real.pi * gaussianFullControlVar pBar t) /
        Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) t := by
    have hinner : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * gaussianFullControlVar pBar r)
        (2 * Real.pi * (-2 * pBar * gaussianFullControlVar pBar t)) t :=
      hv_deriv.const_mul (2 * Real.pi)
    convert HasDerivAt.sqrt hinner hpi.ne' using 1
    ring
  have hnorm_deriv : HasDerivAt
      (fun r : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar r))
      (pBar / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) t := by
    have hsqrt_ne : Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t) ≠ 0 :=
      (Real.sqrt_pos.mpr hpi).ne'
    have hinv := hsqrt_deriv.inv hsqrt_ne
    have heq : (fun r : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar r)) =
        fun r : ℝ ↦ (Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar r))⁻¹ := by
      ext r; exact one_div _
    rw [heq]
    convert hinv using 1
    have hsq : Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t) ^ 2 =
        2 * Real.pi * gaussianFullControlVar pBar t := Real.sq_sqrt hpi.le
    field_simp [hsqrt_ne, hv0]
    linear_combination pBar * hsq
  have hexp_arg : HasDerivAt
      (fun r : ℝ ↦ -((x - c) ^ 2 / (2 * gaussianFullControlVar pBar r)))
      (-pBar * (x - c) ^ 2 / gaussianFullControlVar pBar t) t := by
    have hden : HasDerivAt (fun r : ℝ ↦ 2 * gaussianFullControlVar pBar r)
        (2 * (-2 * pBar * gaussianFullControlVar pBar t)) t :=
      hv_deriv.const_mul 2
    have hquo := (hasDerivAt_const t ((x - c) ^ 2)).div hden (mul_ne_zero two_ne_zero hv0)
    convert hquo.neg using 1
    field_simp [hv0]
    ring
  convert hnorm_deriv.mul hexp_arg.exp using 1
  · ext r
    dsimp only [Pi.mul_apply]
    rw [gaussianFullControlDensity_apply]
  · rw [gaussianFullControlDt_apply, gaussianFullControlDensity_apply]
    ring

private theorem integrable_sub_pow_mul_gaussianFullControlDensity
    (pBar c t : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ n * gaussianFullControlDensity pBar c t x) volume := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
  have hshift := (integrable_pow_mul_exp_neg_mul_sq hb n).comp_sub_right c
  have heq : (fun x : ℝ ↦ (x - c) ^ n * gaussianFullControlDensity pBar c t x) =
      fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
        ((x - c) ^ n * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2)) := by
    ext x
    rw [gaussianFullControlDensity_apply]
    ring_nf
  rw [heq]
  exact hshift.const_mul _

/-- For every `pBar > 0` and every `k, c, t : ℝ`, the centered Gaussian density
`gaussianFullControlDensity pBar c` is a classical solution to the constant-kernel
(`P = fun _ _ ↦ pBar`) full-control mean-field continuity equation at time `t`. -/
theorem isMeanFieldFullControlSolAt_gaussian {pBar : ℝ} (hp : 0 < pBar) (k c t : ℝ) :
    IsMeanFieldFullControlSolAt (fun _ _ ↦ pBar) k c
      (gaussianFullControlDensity pBar c) (gaussianFullControlDt pBar c) t := by
  have hv : 0 < gaussianFullControlVar pBar t := Real.exp_pos _
  have hv0 : gaussianFullControlVar pBar t ≠ 0 := hv.ne'
  have hflux_eq : ∀ s x : ℝ,
      mfFullFlux (fun _ _ ↦ pBar) k c (gaussianFullControlDensity pBar c s) x =
        -pBar * ((x - c) * gaussianFullControlDensity pBar c s x) := by
    intro s x
    rw [mfFullFlux_def, nonlocalOp_const_gaussianFullControlDensity,
      firstMoment_gaussianFullControlDensity]
    ring
  refine ⟨gaussianFullControlDensity_nonneg pBar c t,
    integral_gaussianFullControlDensity pBar c t,
    integrable_gaussianFullControlDensity pBar c t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hfun : (fun y : ℝ ↦ mfFullFlux (fun _ _ ↦ pBar) k c
        (gaussianFullControlDensity pBar c t) y) =
        fun y : ℝ ↦ -pBar * ((y - c) * gaussianFullControlDensity pBar c t y) := by
      ext y; exact hflux_eq t y
    rw [hfun]
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hprod := hsub.mul (hasDerivAt_gaussianFullControlDensity_x pBar c t x)
    convert hprod.const_mul (-pBar) using 1
    rw [gaussianFullControlDt_apply]
    field_simp [hv0]
    ring
  · have hfun : (fun x : ℝ ↦ (x - c) ^ 2 * mfFullFlux (fun _ _ ↦ pBar) k c
        (gaussianFullControlDensity pBar c t) x) =
        fun x : ℝ ↦ (-pBar / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
          ((x - c) ^ 3 * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2)) := by
      ext x
      rw [hflux_eq t x, gaussianFullControlDensity_apply]
      ring_nf
    rw [hfun]
    have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
    have hlim_rpow : Tendsto (fun u : ℝ ↦ u ^ (3 : ℝ) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2))
        atTop (nhds 0) := by
      refine (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (3 : ℝ)).tendsto_zero_of_tendsto
        (y := (0 : ℝ)) ?_
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hlim : Tendsto (fun u : ℝ ↦ u ^ (3 : ℕ) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2))
        atTop (nhds 0) := by
      refine hlim_rpow.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u _
      simp
    have hlim_neg : Tendsto (fun u : ℝ ↦ u ^ (3 : ℕ) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2))
        atBot (nhds 0) := by
      have hcomp := hlim.comp Filter.tendsto_neg_atBot_atTop
      have heq_neg : (fun u : ℝ ↦ (-u) ^ (3 : ℕ) *
          Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (-u) ^ 2)) =
          fun u : ℝ ↦ -(u ^ (3 : ℕ) *
            Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2)) := by
        ext u; ring_nf
      rw [Function.comp_def, heq_neg] at hcomp
      simpa using hcomp.neg
    have hshift_bot :=
      hlim_neg.comp (Filter.tendsto_atBot_add_const_right atBot (-c) Filter.tendsto_id)
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
      hshift_bot.const_mul (-pBar / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t))
  · have hfun : (fun x : ℝ ↦ (x - c) ^ 2 * mfFullFlux (fun _ _ ↦ pBar) k c
        (gaussianFullControlDensity pBar c t) x) =
        fun x : ℝ ↦ (-pBar / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t)) *
          ((x - c) ^ 3 * Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * (x - c) ^ 2)) := by
      ext x
      rw [hflux_eq t x, gaussianFullControlDensity_apply]
      ring_nf
    rw [hfun]
    have hb : 0 < 1 / (2 * gaussianFullControlVar pBar t) := by positivity
    have hlim_rpow : Tendsto (fun u : ℝ ↦ u ^ (3 : ℝ) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2))
        atTop (nhds 0) := by
      refine (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (3 : ℝ)).tendsto_zero_of_tendsto
        (y := (0 : ℝ)) ?_
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hlim : Tendsto (fun u : ℝ ↦ u ^ (3 : ℕ) *
        Real.exp (-(1 / (2 * gaussianFullControlVar pBar t)) * u ^ 2))
        atTop (nhds 0) := by
      refine hlim_rpow.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u _
      simp
    have hshift_top :=
      hlim.comp (Filter.tendsto_atTop_add_const_right atTop (-c) Filter.tendsto_id)
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
      hshift_top.const_mul (-pBar / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar t))
  · refine ⟨1, zero_lt_one, ?_,
      integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2, ?_, ?_,
      fun x s _ ↦ hasDerivAt_gaussianFullControlDensity_t pBar c s x⟩
    · intro s _
      exact (integrable_sub_pow_mul_gaussianFullControlDensity pBar c s 2).aestronglyMeasurable
    · have hdt_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * gaussianFullControlDt pBar c t x)
          volume := by
        have heq : (fun x : ℝ ↦ (x - c) ^ 2 * gaussianFullControlDt pBar c t x) =
            fun x : ℝ ↦ pBar * ((x - c) ^ 2 * gaussianFullControlDensity pBar c t x) -
              (pBar / gaussianFullControlVar pBar t) *
                ((x - c) ^ 4 * gaussianFullControlDensity pBar c t x) := by
          ext x
          rw [gaussianFullControlDt_apply]
          ring
        rw [heq]
        exact ((integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2).const_mul pBar).sub
          ((integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 4).const_mul
            (pBar / gaussianFullControlVar pBar t))
      exact hdt_int.aestronglyMeasurable
    · set vmin : ℝ := gaussianFullControlVar pBar (t + 1)
      set vmax : ℝ := gaussianFullControlVar pBar (t - 1)
      have hvmin : 0 < vmin := Real.exp_pos _
      have hvmax : 0 < vmax := Real.exp_pos _
      have hbmin : 0 < 1 / (2 * vmax) := by positivity
      let g : ℝ → ℝ := fun x ↦
        (pBar / Real.sqrt (2 * Real.pi * vmin)) *
          ((x - c) ^ 2 * Real.exp (-(1 / (2 * vmax)) * (x - c) ^ 2)) +
        (pBar / (vmin * Real.sqrt (2 * Real.pi * vmin))) *
          ((x - c) ^ 4 * Real.exp (-(1 / (2 * vmax)) * (x - c) ^ 2))
      refine ⟨g, ?_, ?_⟩
      · exact (((integrable_pow_mul_exp_neg_mul_sq hbmin 2).comp_sub_right c).const_mul _).add
          (((integrable_pow_mul_exp_neg_mul_sq hbmin 4).comp_sub_right c).const_mul _)
      · intro x s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hs_lo : t - 1 < s := by linarith
        have hs_hi : s < t + 1 := by linarith
        have hvs_pos : 0 < gaussianFullControlVar pBar s := Real.exp_pos _
        have hvs_ge : vmin ≤ gaussianFullControlVar pBar s := by
          dsimp only [vmin, gaussianFullControlVar]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hvs_le : gaussianFullControlVar pBar s ≤ vmax := by
          dsimp only [vmax, gaussianFullControlVar]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hsqrt_le : 1 / Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar s) ≤
            1 / Real.sqrt (2 * Real.pi * vmin) := by
          have h1 : 0 < Real.sqrt (2 * Real.pi * vmin) := by positivity
          have h2 : Real.sqrt (2 * Real.pi * vmin) ≤
              Real.sqrt (2 * Real.pi * gaussianFullControlVar pBar s) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
          exact one_div_le_one_div_of_le h1 h2
        have hexp_le : Real.exp (-((x - c) ^ 2 / (2 * gaussianFullControlVar pBar s))) ≤
            Real.exp (-(1 / (2 * vmax)) * (x - c) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv_ge : (x - c) ^ 2 / (2 * vmax) ≤
              (x - c) ^ 2 / (2 * gaussianFullControlVar pBar s) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
          linarith [show (1 / (2 * vmax)) * (x - c) ^ 2 = (x - c) ^ 2 / (2 * vmax) by ring]
        have hdens_le : gaussianFullControlDensity pBar c s x ≤
            (1 / Real.sqrt (2 * Real.pi * vmin)) *
              Real.exp (-(1 / (2 * vmax)) * (x - c) ^ 2) := by
          rw [gaussianFullControlDensity_apply]
          exact mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity)
        have hpoly_le : |pBar * (1 - (x - c) ^ 2 / gaussianFullControlVar pBar s)| ≤
            pBar * (1 + (x - c) ^ 2 / vmin) := by
          rw [abs_mul, abs_of_pos hp]
          refine mul_le_mul_of_nonneg_left ?_ hp.le
          have hterm_le : (x - c) ^ 2 / gaussianFullControlVar pBar s ≤ (x - c) ^ 2 / vmin :=
            div_le_div_of_nonneg_left (sq_nonneg _) hvmin hvs_ge
          calc |1 - (x - c) ^ 2 / gaussianFullControlVar pBar s|
              ≤ |(1 : ℝ)| + |(x - c) ^ 2 / gaussianFullControlVar pBar s| := abs_sub _ _
            _ = 1 + (x - c) ^ 2 / gaussianFullControlVar pBar s := by
                rw [abs_one, abs_of_nonneg (div_nonneg (sq_nonneg _) hvs_pos.le)]
            _ ≤ 1 + (x - c) ^ 2 / vmin := by linarith
        rw [gaussianFullControlDt_apply, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (gaussianFullControlDensity_nonneg pBar c s x)]
        calc (x - c) ^ 2 * (|pBar * (1 - (x - c) ^ 2 / gaussianFullControlVar pBar s)| *
              gaussianFullControlDensity pBar c s x)
            ≤ (x - c) ^ 2 * ((pBar * (1 + (x - c) ^ 2 / vmin)) *
              ((1 / Real.sqrt (2 * Real.pi * vmin)) *
                Real.exp (-(1 / (2 * vmax)) * (x - c) ^ 2))) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact mul_le_mul hpoly_le hdens_le
                (gaussianFullControlDensity_nonneg pBar c s x) (by positivity)
          _ = g x := by
              dsimp only [g]
              ring
  · have heq : (fun x : ℝ ↦ (x - c) ^ 2 * gaussianFullControlDt pBar c t x) =
        fun x : ℝ ↦ pBar * ((x - c) ^ 2 * gaussianFullControlDensity pBar c t x) -
          (pBar / gaussianFullControlVar pBar t) *
            ((x - c) ^ 4 * gaussianFullControlDensity pBar c t x) := by
      ext x
      rw [gaussianFullControlDt_apply]
      ring
    rw [heq]
    exact ((integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2).const_mul pBar).sub
      ((integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 4).const_mul
        (pBar / gaussianFullControlVar pBar t))
  · have heq : (fun x : ℝ ↦ (x - c) * mfFullFlux (fun _ _ ↦ pBar) k c
        (gaussianFullControlDensity pBar c t) x) =
        fun x : ℝ ↦ (-pBar) * ((x - c) ^ 2 * gaussianFullControlDensity pBar c t x) := by
      ext x
      rw [hflux_eq t x]
      ring
    rw [heq]
    exact (integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2).const_mul (-pBar)
  · exact integrable_mul_gaussianFullControlDensity pBar c t
  · have heq : (Function.uncurry fun x y : ℝ ↦
        (x - c) * pBar * (y - x) * gaussianFullControlDensity pBar c t x *
          gaussianFullControlDensity pBar c t y) =
        fun z : ℝ × ℝ ↦
          pBar * (((z.1 - c) * gaussianFullControlDensity pBar c t z.1) *
            ((z.2 - c) * gaussianFullControlDensity pBar c t z.2)) -
          pBar * (((z.1 - c) ^ 2 * gaussianFullControlDensity pBar c t z.1) *
            gaussianFullControlDensity pBar c t z.2) := by
      ext z
      dsimp only [Function.uncurry]
      ring
    rw [MeasureTheory.Measure.volume_eq_prod, heq]
    have h1 : Integrable (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 1
    have h2 := integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2
    have h0 := integrable_gaussianFullControlDensity pBar c t
    exact ((h1.mul_prod h1).const_mul pBar).sub ((h2.mul_prod h0).const_mul pBar)
  · have heq : (Function.uncurry fun x y : ℝ ↦
        pBar * (y - x) ^ 2 * gaussianFullControlDensity pBar c t x *
          gaussianFullControlDensity pBar c t y) =
        fun z : ℝ × ℝ ↦
          pBar * (gaussianFullControlDensity pBar c t z.1 *
            ((z.2 - c) ^ 2 * gaussianFullControlDensity pBar c t z.2)) -
          (2 * pBar) * (((z.1 - c) * gaussianFullControlDensity pBar c t z.1) *
            ((z.2 - c) * gaussianFullControlDensity pBar c t z.2)) +
          pBar * (((z.1 - c) ^ 2 * gaussianFullControlDensity pBar c t z.1) *
            gaussianFullControlDensity pBar c t z.2) := by
      ext z
      dsimp only [Function.uncurry]
      ring
    rw [MeasureTheory.Measure.volume_eq_prod, heq]
    have h0 := integrable_gaussianFullControlDensity pBar c t
    have h1 : Integrable (fun x : ℝ ↦ (x - c) * gaussianFullControlDensity pBar c t x) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 1
    have h2 := integrable_sub_pow_mul_gaussianFullControlDensity pBar c t 2
    exact (((h0.mul_prod h2).const_mul pBar).sub ((h1.mul_prod h1).const_mul (2 * pBar))).add
      ((h2.mul_prod h0).const_mul pBar)

/-- Non-vacuity witness for `prop_mf_full_control`: along the centered Gaussian density
`gaussianFullControlDensity pBar c` with `0 < pBar` and `k < 0`, the mean-field Lyapunov
functional has strictly negative derivative at every time `t : ℝ`. -/
theorem prop_mf_full_control_gaussian {pBar : ℝ} (hp : 0 < pBar) {k : ℝ} (hk : k < 0)
    (c t : ℝ) :
    (∃ L' < 0, HasDerivAt (fun s ↦ mfLyapunov c (gaussianFullControlDensity pBar c s)) L' t) ∧
      deriv (fun s ↦ mfLyapunov c (gaussianFullControlDensity pBar c s)) t < 0 :=
  prop_mf_full_control
    (fun _ _ ↦ rfl)
    ⟨fun _ _ ↦ hp.le, fun _ _ _ ↦ hp⟩
    hk
    (isMeanFieldFullControlSolAt_gaussian hp k c t)

end GaussianWitness

end Papers.arxiv_2503_14113
