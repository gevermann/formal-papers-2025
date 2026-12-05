module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16792.ETSCMMAlgorithm
public import Papers.arxiv_2510_16792.ExtendedWelchBound

/-!
# Closed-Form Updates, Concrete ETSC-MM Algorithm, and Convergence Analysis

This module formalizes the closed-form blockwise updates (Problems $\mathcal{P}1$ and
$\mathcal{P}2$), the composite double-MM surrogate, the concrete Algorithm 1 (`Algorithm_ETSC`)
using exact step sizes $\lambda_1 = \tau$ and $\lambda_2 = \lambda_{\max}(\mathbf{\Lambda}_2)$,
the monotone descent and convergence analysis (Section IV-D), and intended-domain non-vacuity of
Zhi Gu and Wai Ho Mow, *Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference Networks*
(`arXiv:2510.16792v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_16792.normalizeBlock`, `Papers.arxiv_2510_16792.unitPhaseSeq`, and
  `Papers.arxiv_2510_16792.unimodularPhaseSeq`: closed-form blockwise optimal updates for
  unit-energy (`normalizeBlock_isUnitEnergySeq`, `normalizeBlock_minimizes_distSq`) and unimodular
  (`unimodularPhaseSeq_isUnimodularSeq`, `unimodularPhaseSeq_minimizes_distSq`) constraints,
  together with the counterexample showing that the literal unnormalized phase update
  $e^{i\arg(y_n[t])}$ has squared norm $\tau$ (`seqNormSq_unitPhaseSeq`) and violates both
  `IsUnimodularSeq` (`unitPhaseSeq_not_isUnimodularSeq`) and `IsUnitEnergySeq`
  (`unitPhaseSeq_not_isUnitEnergySeq`) whenever $\tau \ge 2$.
- `Papers.arxiv_2510_16792.etscCompositeSurrogate`,
  `Papers.arxiv_2510_16792.etscMMStepUnit`, `Papers.arxiv_2510_16792.etscMMStepUnimodular`,
  `Papers.arxiv_2510_16792.etscMMTrajectoryUnit`, and
  `Papers.arxiv_2510_16792.etscMMTrajectoryUnimodular`: the composite two-stage MM surrogate
  (`etscCompositeSurrogate_isMajorizerOn`, `etscCompositeSurrogate_isMajorizerOn_unimodular`),
  parameterized single-step updates and trajectories, monotone nonincreasing ETSC descent
  (`etscMMStepUnit_etsc_le`, `etscMMStepUnimodular_etsc_le`, `etscMMTrajectoryUnit_antitone`,
  `etscMMTrajectoryUnimodular_antitone`), and convergence to a finite nonnegative infimum
  (`etscMMTrajectoryUnit_tendsto`, `etscMMTrajectoryUnimodular_tendsto`).
- `Papers.arxiv_2510_16792.algorithm1StepUnit`,
  `Papers.arxiv_2510_16792.algorithm1StepUnimodular`,
  `Papers.arxiv_2510_16792.algorithm1Unit`, and
  `Papers.arxiv_2510_16792.algorithm1Unimodular`: self-contained Algorithm 1 steps and
  trajectories instantiated at $\lambda_1 = \tau$ and $\lambda_2 = \mathrm{lambda2Max}$, with
  unconditional feasibility, monotone descent, and convergence
  (`algorithm1StepUnit_etsc_le`, `algorithm1Unit_antitone`, `algorithm1Unit_tendsto`,
  `algorithm1StepUnimodular_etsc_le`, `algorithm1Unimodular_antitone`,
  `algorithm1Unimodular_tendsto`) and joint intended-domain non-vacuity on the Section V-B
  benchmark parameters $J = 3, K = 42, \tau = 39$ and $\mathbf{B}_1$
  (`algorithm1_intended_domain_nonvacuous`).

## Source correspondence

- Section IV-B, Eqs. (47)–(48) (`equation_solution1`, `equation_solution2`, `Manuscript_v6.tex`,
  lines 596–608): `normalizeBlock`, `normalizeBlock_isUnitEnergySeq`,
  `normalizeBlock_minimizes_distSq`, `unitPhaseSeq`, `seqNormSq_unitPhaseSeq`,
  `unitPhaseSeq_not_isUnimodularSeq`, `unitPhaseSeq_not_isUnitEnergySeq`,
  `unitPhaseSeq_minimizes_distSq`, `unimodularPhaseSeq`, `unimodularPhaseSeq_isUnimodularSeq`,
  `unimodularPhaseSeq_isUnitEnergySeq`, `unimodularPhaseSeq_minimizes_distSq`.
- Section IV-B, Algorithm 1 (`Algorithm_ETSC`, `Manuscript_v6.tex`, lines 610–627):
  `etscCompositeSurrogate`, `etscMMStepUnit`, `etscMMStepUnimodular`, `algorithm1StepUnit`,
  `algorithm1StepUnimodular`, `algorithm1Unit`, `algorithm1Unimodular`.
- Section IV-D, Convergence Analysis (`Manuscript_v6.tex`, lines 668–671):
  `etscCompositeSurrogate_isMajorizerOn`, `etscCompositeSurrogate_isMajorizerOn_unimodular`,
  `etscMMStepUnit_etsc_le`, `etscMMStepUnimodular_etsc_le`, `etscMMTrajectoryUnit_antitone`,
  `etscMMTrajectoryUnit_tendsto`, `etscMMTrajectoryUnimodular_antitone`,
  `etscMMTrajectoryUnimodular_tendsto`, `algorithm1StepUnit_etsc_le`, `algorithm1Unit_antitone`,
  `algorithm1Unit_tendsto`, `algorithm1StepUnimodular_etsc_le`, `algorithm1Unimodular_antitone`,
  `algorithm1Unimodular_tendsto`, `algorithm1_intended_domain_nonvacuous`.

## Formalization notes

- In Section IV-B, Eq. (48) (`equation_solution2`, `Manuscript_v6.tex`, line 604), the closed-form
  solution for the unimodular problem $\mathcal{P}2$ is printed as
  $x_n[t] = e^{i\arg(y_n[t])}$ (`unitPhaseSeq`), omitting the normalization factor $1/\sqrt{\tau}$
  required by the standing unimodular constraint $|x_n[t]|^2 = 1/\tau$ (`equation_unimodular`) and
  unit-energy constraint $\|\mathbf{x}_n\|^2 = 1$. For every $\tau \ge 2$, `unitPhaseSeq y_n` has
  squared norm $\tau \ne 1$ (`seqNormSq_unitPhaseSeq`, `unitPhaseSeq_not_isUnitEnergySeq`) and
  entries of squared modulus $1 \ne 1/\tau$ (`unitPhaseSeq_not_isUnimodularSeq`). We formalize both
  this counterexample and the repaired $1/\sqrt{\tau}$-scaled solution `unimodularPhaseSeq`,
  proving its feasibility and optimality (`unimodularPhaseSeq_isUnimodularSeq`,
  `unimodularPhaseSeq_minimizes_distSq`) and all downstream convergence results.
-/

public section

namespace Papers.arxiv_2510_16792

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder Kronecker

/-! ### Closed-Form Blockwise Optimal Updates -/

/-- Closed-form normalized block update $\mathbf{x}_n = \mathbf{y}_n / \|\mathbf{y}_n\|$ for
unit-energy pilot design, falling back to a unit-energy sequence `x_fallback` if
$\|\mathbf{y}_n\|^2 = 0$. -/
noncomputable def normalizeBlock {τ : ℕ} (y_n x_fallback : Fin τ → ℂ) : Fin τ → ℂ :=
  if seqNormSq y_n = 0 then x_fallback
  else fun t ↦ (1 / Real.sqrt (seqNormSq y_n) : ℂ) * y_n t

theorem normalizeBlock_def {τ : ℕ} (y_n x_fallback : Fin τ → ℂ) :
    normalizeBlock y_n x_fallback =
      if seqNormSq y_n = 0 then x_fallback
      else fun t ↦ (1 / Real.sqrt (seqNormSq y_n) : ℂ) * y_n t := by
  rfl

/-- The normalized block update `normalizeBlock y_n x_fallback` always has unit energy whenever
`x_fallback` has unit energy. -/
theorem normalizeBlock_isUnitEnergySeq {τ : ℕ} (y_n x_fallback : Fin τ → ℂ)
    (hx : IsUnitEnergySeq x_fallback) :
    IsUnitEnergySeq (normalizeBlock y_n x_fallback) := by
  unfold normalizeBlock
  split_ifs with h0
  · exact hx
  · have hpos : 0 < seqNormSq y_n :=
      lt_of_le_of_ne (seqNormSq_nonneg y_n) (Ne.symm h0)
    rw [isUnitEnergySeq_iff, seqNormSq_def]
    have hterm : ∀ t : Fin τ,
        ‖(1 / Real.sqrt (seqNormSq y_n) : ℂ) * y_n t‖ ^ 2 =
          (1 / seqNormSq y_n) * ‖y_n t‖ ^ 2 := by
      intro t
      rw [norm_mul, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt hpos.le, one_div]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← seqNormSq_def]
    exact one_div_mul_cancel h0

/-- The inner product $\langle \mathrm{normalizeBlock}(\mathbf{y}_n), \mathbf{y}_n \rangle$ has
real part equal to $\|\mathbf{y}_n\| = \sqrt{\mathrm{seqNormSq}(\mathbf{y}_n)}$. -/
theorem seqInner_normalizeBlock_re {τ : ℕ} (y_n x_fallback : Fin τ → ℂ) :
    (seqInner (normalizeBlock y_n x_fallback) y_n).re = Real.sqrt (seqNormSq y_n) := by
  unfold normalizeBlock
  split_ifs with h0
  · have hy0 : y_n = 0 := (seqNormSq_eq_zero_iff y_n).mp h0
    simp [hy0]
  · have hinner :
        seqInner (fun t ↦ (1 / Real.sqrt (seqNormSq y_n) : ℂ) * y_n t) y_n =
          (1 / Real.sqrt (seqNormSq y_n) : ℂ) * seqInner y_n y_n := by
      rw [seqInner_def, seqInner_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hinner, ← ofReal_seqNormSq]
    have hcast :
        (1 / Real.sqrt (seqNormSq y_n) : ℂ) * (seqNormSq y_n : ℂ) =
          (((1 / Real.sqrt (seqNormSq y_n)) * seqNormSq y_n : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re, one_div_mul_eq_div, Real.div_sqrt]

/-- Optimality of the closed-form normalized block update: among all unit-energy sequences
$\mathbf{s} \in \mathbb{C}^\tau$, `normalizeBlock y_n x_fallback` minimizes the squared Euclidean
distance $\|\mathbf{s} - \mathbf{y}_n\|^2$. -/
theorem normalizeBlock_minimizes_distSq {τ : ℕ} (y_n x_fallback s : Fin τ → ℂ)
    (hx : IsUnitEnergySeq x_fallback) (hs : IsUnitEnergySeq s) :
    seqNormSq (fun t ↦ normalizeBlock y_n x_fallback t - y_n t) ≤
      seqNormSq (fun t ↦ s t - y_n t) := by
  have hnorm_nb : seqNormSq (normalizeBlock y_n x_fallback) = 1 :=
    normalizeBlock_isUnitEnergySeq y_n x_fallback hx
  have hnorm_s : seqNormSq s = 1 := hs
  rw [seqNormSq_sub, seqNormSq_sub, hnorm_nb, hnorm_s, seqInner_normalizeBlock_re]
  have hcs : (seqInner s y_n).re ≤ Real.sqrt (seqNormSq y_n) := by
    have h1 : (seqInner s y_n).re ≤ ‖seqInner s y_n‖ := Complex.re_le_norm _
    have h2 : ‖seqInner s y_n‖ ^ 2 ≤ seqNormSq y_n := by
      simpa [hnorm_s] using norm_seqInner_sq_le s y_n
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  linarith

/-- The unnormalized unit-modulus phase sequence $x_n[t] = e^{i \arg(y_n[t])}$. -/
noncomputable def unitPhaseSeq {τ : ℕ} (y_n : Fin τ → ℂ) : Fin τ → ℂ :=
  fun t ↦ Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ))

theorem unitPhaseSeq_def {τ : ℕ} (y_n : Fin τ → ℂ) :
    unitPhaseSeq y_n = fun t ↦ Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ)) := by
  rfl

@[simp, grind =]
theorem unitPhaseSeq_apply {τ : ℕ} (y_n : Fin τ → ℂ) (t : Fin τ) :
    unitPhaseSeq y_n t = Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ)) := by
  rfl

/-- Every entry of `unitPhaseSeq y_n` has unit modulus $|e^{i \arg(y_n[t])}| = 1$. -/
theorem norm_unitPhaseSeq {τ : ℕ} (y_n : Fin τ → ℂ) (t : Fin τ) :
    ‖unitPhaseSeq y_n t‖ = 1 := by
  rw [unitPhaseSeq_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- The squared Euclidean norm of `unitPhaseSeq y_n` equals $\tau$. -/
theorem seqNormSq_unitPhaseSeq {τ : ℕ} (y_n : Fin τ → ℂ) :
    seqNormSq (unitPhaseSeq y_n) = (τ : ℝ) := by
  rw [seqNormSq_def]
  simp_rw [norm_unitPhaseSeq]
  simp

/-- For $\tau \ge 2$, the unnormalized phase sequence `unitPhaseSeq y_n` fails the unimodular
constraint $|x_n[t]|^2 = 1/\tau$. -/
theorem unitPhaseSeq_not_isUnimodularSeq {τ : ℕ} (hτ : 2 ≤ τ) (y_n : Fin τ → ℂ) :
    ¬ IsUnimodularSeq (unitPhaseSeq y_n) := by
  intro h
  have h0 := h ⟨0, by omega⟩
  rw [norm_unitPhaseSeq, one_pow] at h0
  have hτ_gt : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast (show 1 < τ by omega)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
  have hmul : (1 : ℝ) * (τ : ℝ) = (1 / (τ : ℝ)) * (τ : ℝ) := congrArg (· * (τ : ℝ)) h0
  rw [one_mul, one_div_mul_cancel hτ_pos.ne'] at hmul
  linarith

/-- For $\tau \ge 2$, the unnormalized phase sequence `unitPhaseSeq y_n` fails the unit-energy
constraint $\|\mathbf{x}_n\|^2 = 1$. -/
theorem unitPhaseSeq_not_isUnitEnergySeq {τ : ℕ} (hτ : 2 ≤ τ) (y_n : Fin τ → ℂ) :
    ¬ IsUnitEnergySeq (unitPhaseSeq y_n) := by
  rw [isUnitEnergySeq_iff, seqNormSq_unitPhaseSeq]
  have hτ_gt : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast (show 1 < τ by omega)
  linarith

/-- Multiplying $e^{i \arg(z)}$ by $z^*$ yields the real nonnegative modulus $\|z\|$. -/
theorem exp_I_mul_arg_mul_star (z : ℂ) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) * star z = (‖z‖ : ℂ) := by
  have hz : star z = (‖z‖ : ℂ) * star (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  rw [hz, mul_comm Complex.I (Complex.arg z : ℂ)]
  have hunit :
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
        star (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  calc
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
        ((‖z‖ : ℂ) * star (Complex.exp ((Complex.arg z : ℂ) * Complex.I)))
      = (‖z‖ : ℂ) *
          (Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
            star (Complex.exp ((Complex.arg z : ℂ) * Complex.I))) := by ring
    _ = (‖z‖ : ℂ) := by rw [hunit, mul_one]

/-- Among all unit-modulus sequences ($|s[t]| = 1$), `unitPhaseSeq y_n` minimizes the squared
Euclidean distance $\|\mathbf{s} - \mathbf{y}_n\|^2$. -/
theorem unitPhaseSeq_minimizes_distSq {τ : ℕ} (y_n s : Fin τ → ℂ)
    (hs : ∀ t : Fin τ, ‖s t‖ = 1) :
    seqNormSq (fun t ↦ unitPhaseSeq y_n t - y_n t) ≤
      seqNormSq (fun t ↦ s t - y_n t) := by
  rw [seqNormSq_def, seqNormSq_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hterm : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star w).re + ‖w‖ ^ 2 := by
    intro z w
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.star_def]
    ring
  rw [hterm, hterm, norm_unitPhaseSeq, hs t]
  have h1 : (unitPhaseSeq y_n t * star (y_n t)).re = ‖y_n t‖ := by
    rw [unitPhaseSeq_apply, exp_I_mul_arg_mul_star, Complex.ofReal_re]
  have h2 : (s t * star (y_n t)).re ≤ ‖y_n t‖ := by
    calc
      (s t * star (y_n t)).re ≤ ‖s t * star (y_n t)‖ := Complex.re_le_norm _
      _ = ‖y_n t‖ := by rw [norm_mul, norm_star, hs t, one_mul]
  linarith

/-- The $1/\sqrt{\tau}$-scaled unimodular phase sequence
$x_n[t] = \frac{1}{\sqrt{\tau}} e^{i \arg(y_n[t])}$ satisfying $|x_n[t]|^2 = 1/\tau$. -/
noncomputable def unimodularPhaseSeq {τ : ℕ} (y_n : Fin τ → ℂ) : Fin τ → ℂ :=
  fun t ↦ (1 / Real.sqrt (τ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ))

theorem unimodularPhaseSeq_def {τ : ℕ} (y_n : Fin τ → ℂ) :
    unimodularPhaseSeq y_n = fun t ↦
      (1 / Real.sqrt (τ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ)) := by
  rfl

@[simp, grind =]
theorem unimodularPhaseSeq_apply {τ : ℕ} (y_n : Fin τ → ℂ) (t : Fin τ) :
    unimodularPhaseSeq y_n t =
      (1 / Real.sqrt (τ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (y_n t) : ℂ)) := by
  rfl

theorem unimodularPhaseSeq_eq_smul_unitPhaseSeq {τ : ℕ} (y_n : Fin τ → ℂ) (t : Fin τ) :
    unimodularPhaseSeq y_n t = (1 / Real.sqrt (τ : ℝ) : ℂ) * unitPhaseSeq y_n t := by
  rfl

/-- For $\tau > 0$, `unimodularPhaseSeq y_n` satisfies the unimodular constraint
$|x_n[t]|^2 = 1/\tau$ for all $t \in \mathrm{Fin}\,\tau$. -/
theorem unimodularPhaseSeq_isUnimodularSeq {τ : ℕ} (hτ : 0 < τ) (y_n : Fin τ → ℂ) :
    IsUnimodularSeq (unimodularPhaseSeq y_n) := by
  intro t
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  rw [unimodularPhaseSeq_eq_smul_unitPhaseSeq, norm_mul, norm_unitPhaseSeq, mul_one,
    one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hτ_pos.le, one_div]

/-- For $\tau > 0$, `unimodularPhaseSeq y_n` has unit energy $\|\mathbf{x}_n\|^2 = 1$. -/
theorem unimodularPhaseSeq_isUnitEnergySeq {τ : ℕ} (hτ : 0 < τ) (y_n : Fin τ → ℂ) :
    IsUnitEnergySeq (unimodularPhaseSeq y_n) :=
  (unimodularPhaseSeq_isUnimodularSeq hτ y_n).isUnitEnergySeq hτ

/-- Optimality of the closed-form unimodular phase update: among all unimodular sequences
$\mathbf{s} \in \mathbb{C}^\tau$ ($|s[t]|^2 = 1/\tau$), `unimodularPhaseSeq y_n` minimizes the
squared Euclidean distance $\|\mathbf{s} - \mathbf{y}_n\|^2$. -/
theorem unimodularPhaseSeq_minimizes_distSq {τ : ℕ} (hτ : 0 < τ) (y_n s : Fin τ → ℂ)
    (hs : IsUnimodularSeq s) :
    seqNormSq (fun t ↦ unimodularPhaseSeq y_n t - y_n t) ≤
      seqNormSq (fun t ↦ s t - y_n t) := by
  rw [seqNormSq_def, seqNormSq_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hterm : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star w).re + ‖w‖ ^ 2 := by
    intro z w
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.star_def]
    ring
  have hunimod := unimodularPhaseSeq_isUnimodularSeq hτ y_n t
  have hst := hs t
  rw [hterm, hterm, hunimod, hst]
  have h1 : (unimodularPhaseSeq y_n t * star (y_n t)).re =
      (1 / Real.sqrt (τ : ℝ)) * ‖y_n t‖ := by
    rw [unimodularPhaseSeq_apply, mul_assoc, exp_I_mul_arg_mul_star]
    have hcast : (1 / Real.sqrt (τ : ℝ) : ℂ) * (‖y_n t‖ : ℂ) =
        (((1 / Real.sqrt (τ : ℝ)) * ‖y_n t‖ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hnorm_s : ‖s t‖ = 1 / Real.sqrt (τ : ℝ) := by
    have hsq : ‖s t‖ ^ 2 = (1 / Real.sqrt (τ : ℝ)) ^ 2 := by
      have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
      rw [hst, div_pow, one_pow, Real.sq_sqrt hτ_pos.le]
    exact (sq_eq_sq₀ (norm_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq
  have h2 : (s t * star (y_n t)).re ≤ (1 / Real.sqrt (τ : ℝ)) * ‖y_n t‖ := by
    calc
      (s t * star (y_n t)).re ≤ ‖s t * star (y_n t)‖ := Complex.re_le_norm _
      _ = (1 / Real.sqrt (τ : ℝ)) * ‖y_n t‖ := by rw [norm_mul, norm_star, hnorm_s]
  linarith

/-! ### Composite Double-MM Surrogate and Parameterized ETSC-MM Trajectories -/

/-- The composite two-stage MM surrogate function for ETSC at anchor $\mathcal{S}^{(l)}$, obtained
by substituting the second majorizer $u_2(\mathbf{x}, \mathbf{x}^{(l)})$ into the first majorizer
$u_1(\mathbf{X}, \mathbf{X}^{(l)})$. -/
noncomputable def etscCompositeSurrogate {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S S_l : PilotSeqSet J K τ) : ℝ :=
  lam1 * ((J : ℝ) * (K : ℝ)) ^ 2 +
    2 * u2Surrogate B lam1 lam2 (stackPilotVec S) (stackPilotVec S_l) +
    quadForm ((lam1 : ℂ) • 1 - lambda1Matrix B K τ)
      (Matrix.vec (outerMatrix (stackPilotVec S_l)))

theorem etscCompositeSurrogate_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S S_l : PilotSeqSet J K τ) :
    etscCompositeSurrogate B lam1 lam2 S S_l =
      lam1 * ((J : ℝ) * (K : ℝ)) ^ 2 +
        2 * u2Surrogate B lam1 lam2 (stackPilotVec S) (stackPilotVec S_l) +
        quadForm ((lam1 : ℂ) • 1 - lambda1Matrix B K τ)
          (Matrix.vec (outerMatrix (stackPilotVec S_l))) := by
  rfl

/-- At the anchor point $\mathcal{S} = \mathcal{S}^{(l)}$ (with unit-energy pilot sequences and
nonnegative interference weights), the composite surrogate coincides with
$\mathrm{ETSC}(\mathcal{S}^{(l)}, \mathbf{B})$. -/
theorem etscCompositeSurrogate_self {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (lam1 lam2 : ℝ) {S_l : PilotSeqSet J K τ}
    (hB : ∀ m n : Fin J, 0 ≤ B m n) (hS_l : IsUnitEnergyPilotSet S_l) :
    etscCompositeSurrogate B lam1 lam2 S_l S_l = etsc S_l B := by
  rw [etscCompositeSurrogate_def, u2Surrogate_self,
    ← u1Surrogate_outerMatrix_eq B lam1 hS_l (stackPilotVec S_l),
    u1Surrogate_self, etsc_eq_quadForm_lambda1Matrix S_l B hB]

/-- Upper-bound property of `etscCompositeSurrogate`: for any unit-energy pilot sequence set
$\mathcal{S}$, $\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) \le
\mathrm{etscCompositeSurrogate}(\mathcal{S}, \mathcal{S}^{(l)})$. -/
theorem etsc_le_etscCompositeSurrogate {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {lam1 lam2 : ℝ} {S S_l : PilotSeqSet J K τ}
    (hB : IsInterferenceMatrix B) (hS : IsUnitEnergyPilotSet S)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef) :
    etsc S B ≤ etscCompositeSurrogate B lam1 lam2 S S_l := by
  have hlam1_nonneg : 0 ≤ lam1 := (Nat.cast_nonneg τ).trans hlam1
  have hu1 := u1Surrogate_isGlobalMajorizer (K := K) hB.entry_le_one hlam1
  have hu2 := u2Surrogate_isMajorizerOn hB.isSymm hlam1_nonneg hlam2 Set.univ
  have h1 : etsc S B ≤
      u1Surrogate B lam1 (outerMatrix (stackPilotVec S)) (outerMatrix (stackPilotVec S_l)) := by
    rw [etsc_eq_quadForm_lambda1Matrix S B hB.entry_nonneg]
    exact hu1.le (outerMatrix (stackPilotVec S)) (outerMatrix (stackPilotVec S_l))
  have h2 : quadForm (lambda2Matrix B (outerMatrix (stackPilotVec S_l)) -
        (lam1 : ℂ) • outerMatrix (stackPilotVec S_l)) (stackPilotVec S) ≤
      u2Surrogate B lam1 lam2 (stackPilotVec S) (stackPilotVec S_l) :=
    hu2.le (Set.mem_univ _)
  rw [u1Surrogate_outerMatrix_eq B lam1 hS (stackPilotVec S_l)] at h1
  unfold etscCompositeSurrogate
  linarith

/-- Under standing multi-cell interference conditions (`IsInterferenceMatrix B`),
$\tau \le \lambda_1$, and $\lambda_2 \mathbf{I} \succeq \mathbf{\Lambda}_2$,
`etscCompositeSurrogate B lam1 lam2` majorizes `fun S ↦ etsc S B` on the set of unit-energy pilot
sequence sets at $\mathcal{S}^{(l)}$. -/
theorem etscCompositeSurrogate_isMajorizerOn {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {lam1 lam2 : ℝ} {S_l : PilotSeqSet J K τ}
    (hB : IsInterferenceMatrix B) (hS_l : IsUnitEnergyPilotSet S_l)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef) :
    IsMajorizerOn (fun S ↦ etsc S B) (etscCompositeSurrogate B lam1 lam2)
      {S | IsUnitEnergyPilotSet S} S_l :=
  ⟨fun _ hS ↦ etsc_le_etscCompositeSurrogate hB hS hlam1 hlam2,
    etscCompositeSurrogate_self lam1 lam2 hB.entry_nonneg hS_l⟩

/-- For $\tau > 0$, `etscCompositeSurrogate B lam1 lam2` also majorizes `fun S ↦ etsc S B` on the
set of unimodular pilot sequence sets at any unimodular anchor $\mathcal{S}^{(l)}$. -/
theorem etscCompositeSurrogate_isMajorizerOn_unimodular {J K τ : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} {lam1 lam2 : ℝ} {S_l : PilotSeqSet J K τ}
    (hτ : 0 < τ) (hB : IsInterferenceMatrix B) (hS_l : IsUnimodularPilotSet S_l)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef) :
    IsMajorizerOn (fun S ↦ etsc S B) (etscCompositeSurrogate B lam1 lam2)
      {S | IsUnimodularPilotSet S} S_l :=
  (etscCompositeSurrogate_isMajorizerOn hB (hS_l.isUnitEnergyPilotSet hτ) hlam1 hlam2).mono
    fun _ hS ↦ hS.isUnitEnergyPilotSet hτ

/-- Monotonicity of `etscCompositeSurrogate` with respect to the separable squared-distance
objective across any two unit-energy pilot sequence sets $\mathcal{S}_1, \mathcal{S}_2$. -/
theorem etscCompositeSurrogate_le_of_p8_objective_le {J K τ : ℕ}
    (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ)
    {S₁ S₂ : PilotSeqSet J K τ} (hS₁ : IsUnitEnergyPilotSet S₁) (hS₂ : IsUnitEnergyPilotSet S₂)
    (S_l : PilotSeqSet J K τ)
    (hdist :
      (∑ n : UserIdx J K,
        seqNormSq (fun t ↦
          stackPilotVec S₁ (n, t) - proxyVec B lam1 lam2 (stackPilotVec S_l) (n, t))) ≤
      (∑ n : UserIdx J K,
        seqNormSq (fun t ↦
          stackPilotVec S₂ (n, t) - proxyVec B lam1 lam2 (stackPilotVec S_l) (n, t)))) :
    etscCompositeSurrogate B lam1 lam2 S₁ S_l ≤
      etscCompositeSurrogate B lam1 lam2 S₂ S_l := by
  unfold etscCompositeSurrogate
  rw [u2Surrogate_eq_p8_objective B lam1 lam2 hS₁ (stackPilotVec S_l),
    u2Surrogate_eq_p8_objective B lam1 lam2 hS₂ (stackPilotVec S_l)]
  linarith

/-- One iteration step of the ETSC-MM algorithm for unit-energy pilot sequence design, updating
each user block by `normalizeBlock`. -/
noncomputable def etscMMStepUnit {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) : PilotSeqSet J K τ :=
  fun j t k ↦
    normalizeBlock
      (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s))
      (userSeq S_l j k) t

theorem etscMMStepUnit_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) :
    etscMMStepUnit B lam1 lam2 S_l =
      fun j t k ↦
        normalizeBlock
          (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s))
          (userSeq S_l j k) t := by
  rfl

theorem userSeq_etscMMStepUnit {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) :
    userSeq (etscMMStepUnit B lam1 lam2 S_l) j k =
      normalizeBlock
        (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s))
        (userSeq S_l j k) := by
  rfl

/-- The unit-energy ETSC-MM update preserves the unit-energy constraint `IsUnitEnergyPilotSet`. -/
theorem etscMMStepUnit_isUnitEnergyPilotSet {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) {S_l : PilotSeqSet J K τ} (hS_l : IsUnitEnergyPilotSet S_l) :
    IsUnitEnergyPilotSet (etscMMStepUnit B lam1 lam2 S_l) :=
  fun j k ↦ normalizeBlock_isUnitEnergySeq _ _ (hS_l j k)

/-- The unit-energy ETSC-MM update globally minimizes `etscCompositeSurrogate` over all
unit-energy pilot sequence sets $\mathcal{S}$. -/
theorem etscMMStepUnit_minimizes_surrogate {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) {S_l S : PilotSeqSet J K τ}
    (hS_l : IsUnitEnergyPilotSet S_l) (hS : IsUnitEnergyPilotSet S) :
    etscCompositeSurrogate B lam1 lam2 (etscMMStepUnit B lam1 lam2 S_l) S_l ≤
      etscCompositeSurrogate B lam1 lam2 S S_l := by
  refine etscCompositeSurrogate_le_of_p8_objective_le B lam1 lam2
    (etscMMStepUnit_isUnitEnergyPilotSet B lam1 lam2 hS_l) hS S_l ?_
  refine Finset.sum_le_sum ?_
  rintro ⟨j, k⟩ _
  exact normalizeBlock_minimizes_distSq
    (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s))
    (userSeq S_l j k)
    (userSeq S j k)
    (hS_l j k) (hS j k)

/-- Single-step monotone descent of the ETSC-MM algorithm for unit-energy pilot design:
$\mathrm{ETSC}(\mathcal{S}^{(l+1)}, \mathbf{B}) \le
\mathrm{ETSC}(\mathcal{S}^{(l)}, \mathbf{B})$. -/
theorem etscMMStepUnit_etsc_le {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 lam2 : ℝ} {S_l : PilotSeqSet J K τ}
    (hB : IsInterferenceMatrix B) (hS_l : IsUnitEnergyPilotSet S_l)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef) :
    etsc (etscMMStepUnit B lam1 lam2 S_l) B ≤ etsc S_l B :=
  (etsc_le_etscCompositeSurrogate hB
    (etscMMStepUnit_isUnitEnergyPilotSet B lam1 lam2 hS_l) hlam1 hlam2).trans
    ((etscMMStepUnit_minimizes_surrogate B lam1 lam2 hS_l hS_l).trans
      (etscCompositeSurrogate_self lam1 lam2 hB.entry_nonneg hS_l).le)

/-- One iteration step of the ETSC-MM algorithm for unimodular pilot sequence design, updating
each user block by `unimodularPhaseSeq`. -/
noncomputable def etscMMStepUnimodular {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) : PilotSeqSet J K τ :=
  fun j t k ↦
    unimodularPhaseSeq
      (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s)) t

theorem etscMMStepUnimodular_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) :
    etscMMStepUnimodular B lam1 lam2 S_l =
      fun j t k ↦
        unimodularPhaseSeq
          (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s)) t := by
  rfl

theorem userSeq_etscMMStepUnimodular {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) :
    userSeq (etscMMStepUnimodular B lam1 lam2 S_l) j k =
      unimodularPhaseSeq
        (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s)) := by
  rfl

/-- For $\tau > 0$, the unimodular ETSC-MM update always produces a unimodular pilot sequence
set. -/
theorem etscMMStepUnimodular_isUnimodularPilotSet {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ) :
    IsUnimodularPilotSet (etscMMStepUnimodular B lam1 lam2 S_l) :=
  fun _ _ ↦ unimodularPhaseSeq_isUnimodularSeq hτ _

/-- For $\tau > 0$, the unimodular ETSC-MM update globally minimizes `etscCompositeSurrogate` over
all unimodular pilot sequence sets $\mathcal{S}$. -/
theorem etscMMStepUnimodular_minimizes_surrogate {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (lam1 lam2 : ℝ) (S_l : PilotSeqSet J K τ)
    {S : PilotSeqSet J K τ} (hS : IsUnimodularPilotSet S) :
    etscCompositeSurrogate B lam1 lam2 (etscMMStepUnimodular B lam1 lam2 S_l) S_l ≤
      etscCompositeSurrogate B lam1 lam2 S S_l := by
  refine etscCompositeSurrogate_le_of_p8_objective_le B lam1 lam2
    ((etscMMStepUnimodular_isUnimodularPilotSet hτ B lam1 lam2 S_l).isUnitEnergyPilotSet hτ)
    (hS.isUnitEnergyPilotSet hτ) S_l ?_
  refine Finset.sum_le_sum ?_
  rintro ⟨j, k⟩ _
  exact unimodularPhaseSeq_minimizes_distSq hτ
    (fun s ↦ proxyVec B lam1 lam2 (stackPilotVec S_l) ((j, k), s))
    (userSeq S j k)
    (hS j k)

/-- Single-step monotone descent of the ETSC-MM algorithm for unimodular pilot design:
$\mathrm{ETSC}(\mathcal{S}^{(l+1)}, \mathbf{B}) \le
\mathrm{ETSC}(\mathcal{S}^{(l)}, \mathbf{B})$. -/
theorem etscMMStepUnimodular_etsc_le {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 lam2 : ℝ} {S_l : PilotSeqSet J K τ}
    (hτ : 0 < τ) (hB : IsInterferenceMatrix B) (hS_l : IsUnimodularPilotSet S_l)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ((lam2 : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
      lambda2Matrix B (outerMatrix (stackPilotVec S_l))).PosSemidef) :
    etsc (etscMMStepUnimodular B lam1 lam2 S_l) B ≤ etsc S_l B :=
  (etsc_le_etscCompositeSurrogate hB
    ((etscMMStepUnimodular_isUnimodularPilotSet hτ B lam1 lam2 S_l).isUnitEnergyPilotSet hτ)
    hlam1 hlam2).trans
    ((etscMMStepUnimodular_minimizes_surrogate hτ B lam1 lam2 S_l hS_l).trans
      (etscCompositeSurrogate_self lam1 lam2 hB.entry_nonneg
        (hS_l.isUnitEnergyPilotSet hτ)).le)

/-- The iterative sequence $\{\mathcal{S}^{(l)}\}_{l \in \mathbb{N}}$ generated by the ETSC-MM
algorithm for unit-energy pilot design from initial point $\mathcal{S}^{(0)}$ with step-size
sequence `lam2Seq`. -/
noncomputable def etscMMTrajectoryUnit {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) : ℕ → PilotSeqSet J K τ
  | 0 => S₀
  | l + 1 => etscMMStepUnit B lam1 (lam2Seq l) (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l)

@[simp]
theorem etscMMTrajectoryUnit_zero {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) :
    etscMMTrajectoryUnit B lam1 lam2Seq S₀ 0 = S₀ := by
  rfl

@[simp]
theorem etscMMTrajectoryUnit_succ {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) (l : ℕ) :
    etscMMTrajectoryUnit B lam1 lam2Seq S₀ (l + 1) =
      etscMMStepUnit B lam1 (lam2Seq l) (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l) := by
  rfl

/-- Every iterate of `etscMMTrajectoryUnit` is a unit-energy pilot sequence set whenever the
initial point $\mathcal{S}^{(0)}$ is a unit-energy pilot sequence set. -/
theorem etscMMTrajectoryUnit_isUnitEnergyPilotSet {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) {S₀ : PilotSeqSet J K τ}
    (hS₀ : IsUnitEnergyPilotSet S₀) (l : ℕ) :
    IsUnitEnergyPilotSet (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l) := by
  induction l with
  | zero => exact hS₀
  | succ l ih => exact etscMMStepUnit_isUnitEnergyPilotSet B lam1 (lam2Seq l) ih

/-- The sequence of ETSC objective values along the unit-energy ETSC-MM trajectory is
monotone nonincreasing (`Antitone`). -/
theorem etscMMTrajectoryUnit_antitone {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 : ℝ} {lam2Seq : ℕ → ℝ} {S₀ : PilotSeqSet J K τ}
    (hB : IsInterferenceMatrix B) (hS₀ : IsUnitEnergyPilotSet S₀)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ∀ l : ℕ,
      ((lam2Seq l : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
        lambda2Matrix B
          (outerMatrix (stackPilotVec (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l)))).PosSemidef) :
    Antitone (fun l ↦ etsc (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l) B) :=
  antitone_nat_of_succ_le fun l ↦
    etscMMStepUnit_etsc_le hB
      (etscMMTrajectoryUnit_isUnitEnergyPilotSet B lam1 lam2Seq hS₀ l)
      hlam1 (hlam2 l)

/-- The sequence of ETSC objective values along the unit-energy ETSC-MM trajectory is bounded below
by $0$ and converges to its finite nonnegative infimum. -/
theorem etscMMTrajectoryUnit_tendsto {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 : ℝ} {lam2Seq : ℕ → ℝ} {S₀ : PilotSeqSet J K τ}
    (hB : IsInterferenceMatrix B) (hS₀ : IsUnitEnergyPilotSet S₀)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ∀ l : ℕ,
      ((lam2Seq l : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
        lambda2Matrix B
          (outerMatrix (stackPilotVec (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l)))).PosSemidef) :
    Filter.Tendsto
      (fun l ↦ etsc (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l) B)
      Filter.atTop
      (nhds (⨅ l, etsc (etscMMTrajectoryUnit B lam1 lam2Seq S₀ l) B)) := by
  refine tendsto_atTop_ciInf (etscMMTrajectoryUnit_antitone hB hS₀ hlam1 hlam2) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact etsc_nonneg _ B

/-- The iterative sequence $\{\mathcal{S}^{(l)}\}_{l \in \mathbb{N}}$ generated by the ETSC-MM
algorithm for unimodular pilot design from initial point $\mathcal{S}^{(0)}$ with step-size
sequence `lam2Seq`. -/
noncomputable def etscMMTrajectoryUnimodular {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) : ℕ → PilotSeqSet J K τ
  | 0 => S₀
  | l + 1 =>
      etscMMStepUnimodular B lam1 (lam2Seq l) (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l)

@[simp]
theorem etscMMTrajectoryUnimodular_zero {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) :
    etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ 0 = S₀ := by
  rfl

@[simp]
theorem etscMMTrajectoryUnimodular_succ {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (lam1 : ℝ) (lam2Seq : ℕ → ℝ) (S₀ : PilotSeqSet J K τ) (l : ℕ) :
    etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ (l + 1) =
      etscMMStepUnimodular B lam1 (lam2Seq l) (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l) := by
  rfl

/-- Every iterate of `etscMMTrajectoryUnimodular` is a unimodular pilot sequence set whenever
$\tau > 0$ and the initial point $\mathcal{S}^{(0)}$ is unimodular. -/
theorem etscMMTrajectoryUnimodular_isUnimodularPilotSet {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (lam1 : ℝ) (lam2Seq : ℕ → ℝ)
    {S₀ : PilotSeqSet J K τ} (hS₀ : IsUnimodularPilotSet S₀) (l : ℕ) :
    IsUnimodularPilotSet (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l) := by
  induction l with
  | zero => exact hS₀
  | succ l _ => exact etscMMStepUnimodular_isUnimodularPilotSet hτ B lam1 (lam2Seq l) _

/-- The sequence of ETSC objective values along the unimodular ETSC-MM trajectory is
monotone nonincreasing (`Antitone`). -/
theorem etscMMTrajectoryUnimodular_antitone {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 : ℝ} {lam2Seq : ℕ → ℝ} {S₀ : PilotSeqSet J K τ}
    (hτ : 0 < τ) (hB : IsInterferenceMatrix B) (hS₀ : IsUnimodularPilotSet S₀)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ∀ l : ℕ,
      ((lam2Seq l : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
        lambda2Matrix B
          (outerMatrix
            (stackPilotVec (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l)))).PosSemidef) :
    Antitone (fun l ↦ etsc (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l) B) :=
  antitone_nat_of_succ_le fun l ↦
    etscMMStepUnimodular_etsc_le hτ hB
      (etscMMTrajectoryUnimodular_isUnimodularPilotSet hτ B lam1 lam2Seq hS₀ l)
      hlam1 (hlam2 l)

/-- The sequence of ETSC objective values along the unimodular ETSC-MM trajectory is bounded below
by $0$ and converges to its finite nonnegative infimum. -/
theorem etscMMTrajectoryUnimodular_tendsto {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {lam1 : ℝ} {lam2Seq : ℕ → ℝ} {S₀ : PilotSeqSet J K τ}
    (hτ : 0 < τ) (hB : IsInterferenceMatrix B) (hS₀ : IsUnimodularPilotSet S₀)
    (hlam1 : (τ : ℝ) ≤ lam1)
    (hlam2 : ∀ l : ℕ,
      ((lam2Seq l : ℂ) • (1 : Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ) -
        lambda2Matrix B
          (outerMatrix
            (stackPilotVec (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l)))).PosSemidef) :
    Filter.Tendsto
      (fun l ↦ etsc (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l) B)
      Filter.atTop
      (nhds (⨅ l, etsc (etscMMTrajectoryUnimodular B lam1 lam2Seq S₀ l) B)) := by
  refine tendsto_atTop_ciInf (etscMMTrajectoryUnimodular_antitone hτ hB hS₀ hlam1 hlam2) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact etsc_nonneg _ B

/-! ### Self-Contained ETSC-MM Algorithm with Exact Eigenvalue Step Sizes -/

/-- One concrete iteration of the ETSC-MM algorithm for unit-energy pilot design using the exact
analytical step sizes $\lambda_1 = \tau$ and $\lambda_2 = \lambda_{\max}(\mathbf{\Lambda}_2) =
\mathrm{lambda2Max}\,\mathbf{B}\,\mathcal{S}^{(l)}$. -/
noncomputable def algorithm1StepUnit {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) : PilotSeqSet J K τ :=
  etscMMStepUnit B (τ : ℝ) (lambda2Max B S_l) S_l

theorem algorithm1StepUnit_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    algorithm1StepUnit B S_l = etscMMStepUnit B (τ : ℝ) (lambda2Max B S_l) S_l := by
  rfl

/-- One concrete iteration of the ETSC-MM algorithm for unimodular pilot design using the exact
analytical step sizes $\lambda_1 = \tau$ and $\lambda_2 = \lambda_{\max}(\mathbf{\Lambda}_2) =
\mathrm{lambda2Max}\,\mathbf{B}\,\mathcal{S}^{(l)}$. -/
noncomputable def algorithm1StepUnimodular {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) : PilotSeqSet J K τ :=
  etscMMStepUnimodular B (τ : ℝ) (lambda2Max B S_l) S_l

theorem algorithm1StepUnimodular_def {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S_l : PilotSeqSet J K τ) :
    algorithm1StepUnimodular B S_l = etscMMStepUnimodular B (τ : ℝ) (lambda2Max B S_l) S_l := by
  rfl

/-- The concrete ETSC-MM iterative trajectory for unit-energy pilot design starting from
$\mathcal{S}^{(0)}$ with exact step sizes $\lambda_1 = \tau$ and
$\lambda_2^{(l)} = \lambda_{\max}(\mathbf{\Lambda}_2^{(l)})$. -/
noncomputable def algorithm1Unit {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) : ℕ → PilotSeqSet J K τ
  | 0 => S₀
  | l + 1 => algorithm1StepUnit B (algorithm1Unit B S₀ l)

@[simp]
theorem algorithm1Unit_zero {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) :
    algorithm1Unit B S₀ 0 = S₀ := by
  rfl

@[simp]
theorem algorithm1Unit_succ {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) (l : ℕ) :
    algorithm1Unit B S₀ (l + 1) = algorithm1StepUnit B (algorithm1Unit B S₀ l) := by
  rfl

/-- The concrete ETSC-MM iterative trajectory for unimodular pilot design starting from
$\mathcal{S}^{(0)}$ with exact step sizes $\lambda_1 = \tau$ and
$\lambda_2^{(l)} = \lambda_{\max}(\mathbf{\Lambda}_2^{(l)})$. -/
noncomputable def algorithm1Unimodular {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) : ℕ → PilotSeqSet J K τ
  | 0 => S₀
  | l + 1 => algorithm1StepUnimodular B (algorithm1Unimodular B S₀ l)

@[simp]
theorem algorithm1Unimodular_zero {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) :
    algorithm1Unimodular B S₀ 0 = S₀ := by
  rfl

@[simp]
theorem algorithm1Unimodular_succ {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (S₀ : PilotSeqSet J K τ) (l : ℕ) :
    algorithm1Unimodular B S₀ (l + 1) =
      algorithm1StepUnimodular B (algorithm1Unimodular B S₀ l) := by
  rfl

/-- The concrete unit-energy ETSC-MM step preserves `IsUnitEnergyPilotSet`. -/
theorem algorithm1StepUnit_isUnitEnergyPilotSet {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    {S_l : PilotSeqSet J K τ} (hS_l : IsUnitEnergyPilotSet S_l) :
    IsUnitEnergyPilotSet (algorithm1StepUnit B S_l) :=
  etscMMStepUnit_isUnitEnergyPilotSet B (τ : ℝ) (lambda2Max B S_l) hS_l

/-- Unconditional single-step monotone descent of the concrete unit-energy ETSC-MM update. -/
theorem algorithm1StepUnit_etsc_le {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S_l : PilotSeqSet J K τ} (hB : IsInterferenceMatrix B) (hS_l : IsUnitEnergyPilotSet S_l) :
    etsc (algorithm1StepUnit B S_l) B ≤ etsc S_l B :=
  etscMMStepUnit_etsc_le hB hS_l le_rfl
    (lambda2Max_smul_one_sub_lambda2Matrix_posSemidef hB.isSymm S_l)

/-- Every iterate of `algorithm1Unit` is a unit-energy pilot sequence set whenever the initial point
$\mathcal{S}^{(0)}$ is unit-energy. -/
theorem algorithm1Unit_isUnitEnergyPilotSet {J K τ : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    {S₀ : PilotSeqSet J K τ} (hS₀ : IsUnitEnergyPilotSet S₀) (l : ℕ) :
    IsUnitEnergyPilotSet (algorithm1Unit B S₀ l) := by
  induction l with
  | zero => exact hS₀
  | succ l ih => exact algorithm1StepUnit_isUnitEnergyPilotSet B ih

/-- Unconditional monotone nonincreasing ETSC descent along `algorithm1Unit`. -/
theorem algorithm1Unit_antitone {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S₀ : PilotSeqSet J K τ} (hB : IsInterferenceMatrix B) (hS₀ : IsUnitEnergyPilotSet S₀) :
    Antitone (fun l ↦ etsc (algorithm1Unit B S₀ l) B) :=
  antitone_nat_of_succ_le fun l ↦
    algorithm1StepUnit_etsc_le hB (algorithm1Unit_isUnitEnergyPilotSet B hS₀ l)

/-- Unconditional convergence of the ETSC objective sequence along `algorithm1Unit` to its finite
nonnegative infimum. -/
theorem algorithm1Unit_tendsto {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S₀ : PilotSeqSet J K τ} (hB : IsInterferenceMatrix B) (hS₀ : IsUnitEnergyPilotSet S₀) :
    Filter.Tendsto
      (fun l ↦ etsc (algorithm1Unit B S₀ l) B)
      Filter.atTop
      (nhds (⨅ l, etsc (algorithm1Unit B S₀ l) B)) := by
  refine tendsto_atTop_ciInf (algorithm1Unit_antitone hB hS₀) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact etsc_nonneg _ B

/-- For $\tau > 0$, the concrete unimodular ETSC-MM step always yields a unimodular pilot sequence
set. -/
theorem algorithm1StepUnimodular_isUnimodularPilotSet {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (S_l : PilotSeqSet J K τ) :
    IsUnimodularPilotSet (algorithm1StepUnimodular B S_l) :=
  etscMMStepUnimodular_isUnimodularPilotSet hτ B (τ : ℝ) (lambda2Max B S_l) S_l

/-- Unconditional single-step monotone descent of the concrete unimodular ETSC-MM update. -/
theorem algorithm1StepUnimodular_etsc_le {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S_l : PilotSeqSet J K τ} (hτ : 0 < τ) (hB : IsInterferenceMatrix B)
    (hS_l : IsUnimodularPilotSet S_l) :
    etsc (algorithm1StepUnimodular B S_l) B ≤ etsc S_l B :=
  etscMMStepUnimodular_etsc_le hτ hB hS_l le_rfl
    (lambda2Max_smul_one_sub_lambda2Matrix_posSemidef hB.isSymm S_l)

/-- Every iterate of `algorithm1Unimodular` is a unimodular pilot sequence set whenever $\tau > 0$
and the initial point $\mathcal{S}^{(0)}$ is unimodular. -/
theorem algorithm1Unimodular_isUnimodularPilotSet {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) {S₀ : PilotSeqSet J K τ}
    (hS₀ : IsUnimodularPilotSet S₀) (l : ℕ) :
    IsUnimodularPilotSet (algorithm1Unimodular B S₀ l) := by
  induction l with
  | zero => exact hS₀
  | succ l _ => exact algorithm1StepUnimodular_isUnimodularPilotSet hτ B _

/-- Unconditional monotone nonincreasing ETSC descent along `algorithm1Unimodular`. -/
theorem algorithm1Unimodular_antitone {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S₀ : PilotSeqSet J K τ} (hτ : 0 < τ) (hB : IsInterferenceMatrix B)
    (hS₀ : IsUnimodularPilotSet S₀) :
    Antitone (fun l ↦ etsc (algorithm1Unimodular B S₀ l) B) :=
  antitone_nat_of_succ_le fun l ↦
    algorithm1StepUnimodular_etsc_le hτ hB
      (algorithm1Unimodular_isUnimodularPilotSet hτ B hS₀ l)

/-- Unconditional convergence of the ETSC objective sequence along `algorithm1Unimodular` to its
finite nonnegative infimum. -/
theorem algorithm1Unimodular_tendsto {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    {S₀ : PilotSeqSet J K τ} (hτ : 0 < τ) (hB : IsInterferenceMatrix B)
    (hS₀ : IsUnimodularPilotSet S₀) :
    Filter.Tendsto
      (fun l ↦ etsc (algorithm1Unimodular B S₀ l) B)
      Filter.atTop
      (nhds (⨅ l, etsc (algorithm1Unimodular B S₀ l) B)) := by
  refine tendsto_atTop_ciInf (algorithm1Unimodular_antitone hτ hB hS₀) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact etsc_nonneg _ B

/-- Joint intended-domain non-vacuity of the concrete unimodular ETSC-MM algorithm on the benchmark
parameters $J = 3, K = 42, \tau = 39$ with interference matrix $\mathbf{B}_1$ and truncated-Fourier
initialization $\mathcal{S}^{(0)}$: $\mathbf{B}_1$ is an interference matrix, $\mathcal{S}^{(0)}$
and every iterate remain unimodular, and the ETSC objective sequence is antitone and converges to
its infimum. -/
theorem algorithm1_intended_domain_nonvacuous :
    let S₀ : PilotSeqSet 3 42 39 := optimalFourierPilotSet 3 (by decide : 39 ≤ 42)
    IsInterferenceMatrix exampleMatrixB1 ∧
      IsUnimodularPilotSet S₀ ∧
      (∀ l, IsUnimodularPilotSet (algorithm1Unimodular exampleMatrixB1 S₀ l)) ∧
      Antitone (fun l ↦ etsc (algorithm1Unimodular exampleMatrixB1 S₀ l) exampleMatrixB1) ∧
      Filter.Tendsto
        (fun l ↦ etsc (algorithm1Unimodular exampleMatrixB1 S₀ l) exampleMatrixB1)
        Filter.atTop
        (nhds (⨅ l, etsc (algorithm1Unimodular exampleMatrixB1 S₀ l) exampleMatrixB1)) := by
  intro S₀
  have hτ : 0 < 39 := by decide
  have hK : 39 ≤ 42 := by decide
  have hB : IsInterferenceMatrix exampleMatrixB1 := exampleMatrixB1_isInterferenceMatrix
  have hS₀ : IsUnimodularPilotSet S₀ := optimalFourierPilotSet_isUnimodular 3 hτ hK
  exact ⟨hB, hS₀,
    algorithm1Unimodular_isUnimodularPilotSet hτ exampleMatrixB1 hS₀,
    algorithm1Unimodular_antitone hτ hB hS₀,
    algorithm1Unimodular_tendsto hτ hB hS₀⟩

end Papers.arxiv_2510_16792
