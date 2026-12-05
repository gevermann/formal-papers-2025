module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_15621.TravelingWaves
public import Papers.arxiv_2501_15621.PeriodicWaveforms
public import Papers.arxiv_2501_15621.LaxPairSquaredEigenfunctions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Floquet Integral Positivity and Spectral Instability for Complex-Root Periodic Waves

This file proves the analytical core of Theorem 2 of Cui–Pelinovsky
(`arXiv:2501.15621v1`) without any local Taylor assumption at axis crossings: for the periodic
traveling wave $U = \mathrm{periodicWaveform2}(u_1, u_2, \gamma, \eta)$ with $u_2 < u_1$,
$\eta > 0$, and `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`, no subset
$S_+ \subseteq \mathrm{laxSpectrum}(U)$ accumulating at the complex Kamchatnov root
$\lambda_2 = \frac{u_1 + \gamma}{2} + i \frac{\eta}{2}$ can lie entirely in
$\{\lambda \in \mathbb{C} : \mathrm{Im} P(\lambda) = 0 \wedge \mathrm{Re} P(\lambda)
\le 0\}$.

The proof proceeds in four stages: (1) uniform nonvanishing of $B_1(x, \lambda)$ and continuity of
$J(\lambda) = \int_0^L \frac{U(x)}{B_1(x, \lambda)}\,dx$ at $\lambda_2$; (2) vanishing of
$\mathrm{Im} J(\lambda)$ on the negative-$P$ Lax spectrum via projection onto separated
Lax eigenfunctions and a constant Wronskian-type invariant; (3) an explicit $L$-periodic
antiderivative reducing $\mathrm{Im} J(\lambda_2)$ to a positive multiple of
$\int_0^L (\alpha (U(x)^2 - \gamma^2) + \beta R \eta)\,dx$; and (4) strict positivity of that
integral via $\theta(x) = \arccos((-\gamma - U(x))/R)$ and symmetrization across
$\theta \leftrightarrow \pi - \theta$. We also record
`abstract_curve_through_critical_point_counterexample`, showing why a local perpendicular-crossing
Taylor argument fails at a critical point $P'(\lambda_0) = 0$.

## Main declarations

* `Papers.arxiv_2501_15621.laxA0`, `Papers.arxiv_2501_15621.laxB1`,
  `Papers.arxiv_2501_15621.laxB2`: scalar entries of the separated Lax matrix $A(x, \lambda)$.
* `Papers.arxiv_2501_15621.floquetIntegral`: period integral
  $\int_0^L \frac{U(x)}{B_1(x, \lambda)}\,dx$.
* `Papers.arxiv_2501_15621.charPolyP'`: derivative $P'(\lambda)$ of `charPolyP`.
* `Papers.arxiv_2501_15621.mem_closure_diff_singleton_of_isConnected`: every point of a
  nontrivial connected set in $\mathbb{C}$ is an accumulation point.
* `Papers.arxiv_2501_15621.floquetIntegral_im_pos_at_kamchatnovLambda2`:
  strict positivity $0 < \mathrm{Im} J(\lambda_2)$.
* `Papers.arxiv_2501_15621.exists_unstable_charPolyP_on_laxSpectrum_accumulating_at_lambda2`:
  any subset $S_+ \subseteq \mathrm{laxSpectrum}(U)$ accumulating at $\lambda_2$ contains a point
  with $\mathrm{Im} P(\lambda) \ne 0 \vee 0 < \mathrm{Re} P(\lambda)$.
* `Papers.arxiv_2501_15621.abstract_curve_through_critical_point_counterexample`:
  smooth conjugation-symmetric curve crossing $(0, |\lambda_1|)$ perpendicularly at a critical
  point of $P$ with $P(\Gamma(y)) \in (-\infty, 0)$ for all $y \in \mathbb{R}$.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - `\label{theorem-instab}` (L608–660): `floquetIntegral_im_pos_at_kamchatnovLambda2`,
    `exists_unstable_charPolyP_on_laxSpectrum_accumulating_at_lambda2`,
    `mem_closure_diff_singleton_of_isConnected`.
  - L650–656 (local perpendicular-crossing Taylor step):
    `abstract_curve_through_critical_point_counterexample`.

## Formalization Notes

The local perpendicular-crossing Taylor step in `MKDVstabilityPerWave.tex` (L650–656) implicitly
assumes $P'(\lambda_0) \ne 0$; `abstract_curve_through_critical_point_counterexample` shows that
an abstract smooth conjugation-symmetric curve crossing $(0, |\lambda_1|)$ perpendicularly at a
critical point $P'(\lambda_0) = 0$ can remain strictly inside
$\{\mathrm{Im} P = 0, \mathrm{Re} P < 0\}$. Theorem 2 itself holds unconditionally
by the global Floquet-integral proof formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open TauCeti.Real
open scoped Matrix

/-! ### Scalar entries of the separated Lax matrix and Floquet integral -/

/-- The $(1, 1)$ entry $4 \lambda^3 + 2 \lambda U(x)^2 - c \lambda$ of the separated traveling-wave
Lax matrix $A(x, \lambda)$. -/
def laxA0 (c : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  4 * lam ^ 3 + 2 * lam * (U x : ℂ) ^ 2 - (c : ℂ) * lam

theorem laxA0_def (c : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxA0 c U lam x = 4 * lam ^ 3 + 2 * lam * (U x : ℂ) ^ 2 - (c : ℂ) * lam := by rfl

@[simp, grind =]
theorem laxA0_apply (c : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxA0 c U lam x = 4 * lam ^ 3 + 2 * lam * (U x : ℂ) ^ 2 - (c : ℂ) * lam := by rfl

/-- The $(0, 1)$ entry $-(4 \lambda^2 U(x) + b + 2 \lambda U'(x))$ of the separated traveling-wave
Lax matrix $A(x, \lambda)$ along a profile solving $U'' + 2 U^3 - c U = b$. -/
def laxB1 (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  -(4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) + 2 * lam * ((deriv U x : ℝ) : ℂ))

theorem laxB1_def (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxB1 b U lam x =
      -(4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) + 2 * lam * ((deriv U x : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem laxB1_apply (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxB1 b U lam x =
      -(4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) + 2 * lam * ((deriv U x : ℝ) : ℂ)) := by rfl

/-- The $(1, 0)$ entry $4 \lambda^2 U(x) + b - 2 \lambda U'(x)$ of the separated traveling-wave
Lax matrix $A(x, \lambda)$ along a profile solving $U'' + 2 U^3 - c U = b$. -/
def laxB2 (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) - 2 * lam * ((deriv U x : ℝ) : ℂ)

theorem laxB2_def (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxB2 b U lam x =
      4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) - 2 * lam * ((deriv U x : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem laxB2_apply (b : ℝ) (U : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    laxB2 b U lam x =
      4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) - 2 * lam * ((deriv U x : ℝ) : ℂ) := by rfl

/-- The period Floquet integral $\int_0^L \frac{U(x)}{B_1(x, \lambda)}\,dx$ governing the growth
rate of separated Lax eigenfunctions across one spatial period $L$. -/
def floquetIntegral (b L : ℝ) (U : ℝ → ℝ) (lam : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..L, (U x : ℂ) / laxB1 b U lam x

theorem floquetIntegral_def (b L : ℝ) (U : ℝ → ℝ) (lam : ℂ) :
    floquetIntegral b L U lam = ∫ x in (0 : ℝ)..L, (U x : ℂ) / laxB1 b U lam x := by rfl

@[simp, grind =]
theorem floquetIntegral_apply (b L : ℝ) (U : ℝ → ℝ) (lam : ℂ) :
    floquetIntegral b L U lam = ∫ x in (0 : ℝ)..L, (U x : ℂ) / laxB1 b U lam x := by rfl

/-- The derivative $P'(\lambda) = 96 \lambda^5 - 32 c \lambda^3 + 2 (c^2 + 4 d) \lambda$ of the
characteristic polynomial `charPolyP`. -/
def charPolyP' (c d : ℝ) (lam : ℂ) : ℂ :=
  96 * lam ^ 5 - 32 * (c : ℂ) * lam ^ 3 + 2 * ((c : ℂ) ^ 2 + 4 * (d : ℂ)) * lam

theorem charPolyP'_def (c d : ℝ) (lam : ℂ) :
    charPolyP' c d lam =
      96 * lam ^ 5 - 32 * (c : ℂ) * lam ^ 3 + 2 * ((c : ℂ) ^ 2 + 4 * (d : ℂ)) * lam := by rfl

@[simp, grind =]
theorem charPolyP'_apply (c d : ℝ) (lam : ℂ) :
    charPolyP' c d lam =
      96 * lam ^ 5 - 32 * (c : ℂ) * lam ^ 3 + 2 * ((c : ℂ) ^ 2 + 4 * (d : ℂ)) * lam := by rfl

/-! ### Private algebraic, periodicity, and differentiation helpers -/

private lemma vieta_params {u₁ u₂ γ η c b d : ℝ}
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    let R := (u₁ - u₂) / 2
    u₁ = -γ + R ∧ u₂ = -γ - R ∧ c = 2 * γ ^ 2 + R ^ 2 - η ^ 2 ∧
      b = -γ * (R ^ 2 + η ^ 2) ∧ d = -(γ ^ 2 - R ^ 2) * (γ ^ 2 + η ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := (satisfiesComplexVietaRelations_iff ..).mp hV
  set R := (u₁ - u₂) / 2
  have hu1 : u₁ = -γ + R := by dsimp [R]; linarith
  have hu2 : u₂ = -γ - R := by dsimp [R]; linarith
  rw [hu1, hu2] at h2 h3 h4
  exact ⟨hu1, hu2, by linarith, by linarith, by linarith⟩

private lemma periodic_reduce_Icc {L : ℝ} (hL : 0 < L) (x : ℝ) :
    x - ⌊x / L⌋ * L ∈ Set.Icc 0 L := by
  rw [show x - ⌊x / L⌋ * L = Int.fract (x / L) * L by
    rw [Int.fract, sub_mul, div_mul_cancel₀ x hL.ne']]
  exact ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
    mul_le_of_le_one_left hL.le (le_of_lt (Int.fract_lt_one _))⟩

private lemma periodic_deriv_of_periodic {U : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic U L) :
    Function.Periodic (deriv U) L := fun x ↦ by
  have h1 := deriv_comp_add_const U L x
  rwa [show (fun y ↦ U (y + L)) = U from funext hper, eq_comm] at h1

private lemma periodic_laxB1 {b L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) (lam : ℂ) :
    Function.Periodic (laxB1 b U lam) L := fun x ↦ by
  simp only [laxB1_apply, hper x, periodic_deriv_of_periodic hper x]

private lemma periodic_laxB2 {b L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) (lam : ℂ) :
    Function.Periodic (laxB2 b U lam) L := fun x ↦ by
  simp only [laxB2_apply, hper x, periodic_deriv_of_periodic hper x]

private lemma periodic_laxA0 {c L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) (lam : ℂ) :
    Function.Periodic (laxA0 c U lam) L := fun x ↦ by simp only [laxA0_apply, hper x]

private lemma norm_bounded_of_continuous_periodic {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {L : ℝ} (hL : 0 < L) (hcont : Continuous f) (hper : Function.Periodic f L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp hcont).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [← hper.sub_int_mul_eq ⌊x / L⌋]
  exact (hC ⟨_, periodic_reduce_Icc hL x, rfl⟩).trans (le_max_left _ _)

private lemma travelingLaxA_entries_of_profile2 {c b : ℝ} {U : ℝ → ℝ}
    (h2 : IsTravelingProfile2 c b U) (lam : ℂ) (x : ℝ) :
    let A := travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam
    A 0 0 = -laxA0 c U lam x ∧ A 0 1 = laxB1 b U lam x ∧
      A 1 0 = laxB2 b U lam x ∧ A 1 1 = laxA0 c U lam x := by
  have hode : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
      (b : ℂ) := by exact_mod_cast ((isTravelingProfile2_iff ..).mp h2).2 x
  exact ⟨by simp [travelingLaxA_apply_zero_zero, laxA0_apply]; ring,
    by simp only [travelingLaxA_apply_zero_one, laxB1_apply]; linear_combination -hode,
    by simp only [travelingLaxA_apply_one_zero, laxB2_apply]; linear_combination hode,
    by simp [travelingLaxA_apply_one_one, laxA0_apply]⟩

private lemma laxA0_sq_add_laxB1_mul_laxB2 {c b d : ℝ} {U : ℝ → ℝ}
    (h2 : IsTravelingProfile2 c b U) (h1 : IsFirstOrderInvariant c b d U) (lam : ℂ) (x : ℝ) :
    laxA0 c U lam x ^ 2 + laxB1 b U lam x * laxB2 b U lam x =
      charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by
  have h4 : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
      (b : ℂ) := by exact_mod_cast ((isTravelingProfile2_iff ..).mp h2).2 x
  have h5 : ((deriv U x : ℝ) : ℂ) ^ 2 + (U x : ℂ) ^ 4 - (c : ℂ) * (U x : ℂ) ^ 2 -
      2 * (b : ℂ) * (U x : ℂ) = (d : ℂ) := by
    have hr := ((isFirstOrderInvariant_iff ..).mp h1).2 x; rw [quarticQ_apply] at hr
    exact_mod_cast (show deriv U x ^ 2 + U x ^ 4 - c * U x ^ 2 - 2 * b * U x = d by linarith)
  have hent := travelingLaxA_entries_of_profile2 h2 lam x
  rw [← neg_det_travelingLaxA_eq_charPolyP lam h4 h5, Matrix.det_fin_two,
    hent.1, hent.2.1, hent.2.2.1, hent.2.2.2]; ring

private lemma hasDerivAt_deriv_of_contDiff_two {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (x : ℝ) :
    HasDerivAt (deriv U) (iteratedDeriv 2 U x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hU)).2.2.differentiable
    (by norm_num) x).hasDerivAt

private lemma hasDerivAt_laxA0 {c : ℝ} {U : ℝ → ℝ} (hdiff : Differentiable ℝ U)
    (lam : ℂ) (x : ℝ) :
    HasDerivAt (laxA0 c U lam) (4 * lam * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x := by
  have hU : HasDerivAt (fun y ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x :=
    (hdiff x).hasDerivAt.ofReal_comp
  exact (((hasDerivAt_const x (4 * lam ^ 3)).fun_add
    ((hU.fun_pow 2).const_mul (2 * lam))).fun_sub
      (hasDerivAt_const x ((c : ℂ) * lam))).congr_deriv (by ring)

private lemma hasDerivAt_laxB1 {c b : ℝ} {U : ℝ → ℝ} (h2 : IsTravelingProfile2 c b U)
    (lam : ℂ) (x : ℝ) :
    HasDerivAt (laxB1 b U lam)
      (2 * lam * laxB1 b U lam x + 2 * (U x : ℂ) * laxA0 c U lam x) x := by
  obtain ⟨hU2, hode_r⟩ := (isTravelingProfile2_iff ..).mp h2
  have hU := ((hU2.differentiable (by norm_num)) x).hasDerivAt.ofReal_comp
  have hU' := (hasDerivAt_deriv_of_contDiff_two hU2 x).ofReal_comp
  have hode : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
      (b : ℂ) := by exact_mod_cast hode_r x
  refine ((((hU.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_add
    (hU'.const_mul (2 * lam))).fun_neg).congr_deriv ?_
  simp only [laxB1_apply, laxA0_apply]; linear_combination -2 * lam * hode

private lemma hasDerivAt_laxB2 {c b : ℝ} {U : ℝ → ℝ} (h2 : IsTravelingProfile2 c b U)
    (lam : ℂ) (x : ℝ) :
    HasDerivAt (laxB2 b U lam)
      (2 * (U x : ℂ) * laxA0 c U lam x - 2 * lam * laxB2 b U lam x) x := by
  obtain ⟨hU2, hode_r⟩ := (isTravelingProfile2_iff ..).mp h2
  have hU := ((hU2.differentiable (by norm_num)) x).hasDerivAt.ofReal_comp
  have hU' := (hasDerivAt_deriv_of_contDiff_two hU2 x).ofReal_comp
  have hode : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
      (b : ℂ) := by exact_mod_cast hode_r x
  refine (((hU.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_sub
    (hU'.const_mul (2 * lam))).congr_deriv ?_
  simp only [laxB2_apply, laxA0_apply]; linear_combination -2 * lam * hode

/-! ### Step 1: Nonvanishing of `laxB1` and neighborhood continuity around `λ₂` -/

private lemma lambda2_eq_R {u₁ u₂ γ η c b d : ℝ}
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I =
      ((((u₁ - u₂) / 2) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show u₁ + γ = (u₁ - u₂) / 2 by
    linarith [((satisfiesComplexVietaRelations_iff ..).mp hV).1]]

private lemma charPolyP_factor_complex {u₁ u₂ γ η c b d : ℝ}
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (lam : ℂ) :
    let R := (u₁ - u₂) / 2
    let lam₁ : ℂ := ((-γ : ℝ) : ℂ)
    let lam₂ : ℂ := ((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    let lam₃ : ℂ := ((-R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam =
      16 * (lam - lam₁) * (lam + lam₁) * (lam - lam₂) * (lam + lam₂) *
        (lam - lam₃) * (lam + lam₃) := by
  obtain ⟨_, _, hc, hb, hd⟩ := vieta_params hV
  simp only [charPolyP_apply, hc, hb, hd]; push_cast
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  ring_nf; rw [Complex.I_sq, hI4]; ring

private lemma laxA0_at_lambda2 {u₁ u₂ γ η c b d : ℝ}
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (U : ℝ → ℝ) (x : ℝ) :
    let R := (u₁ - u₂) / 2
    let lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    laxA0 c U lam₂ x =
      2 * lam₂ * ((U x : ℂ) ^ 2 - (γ : ℂ) ^ 2 + ((R * η : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨_, _, hc, _, _⟩ := vieta_params hV
  dsimp only; rw [lambda2_eq_R hV, laxA0_apply, hc]; push_cast
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  ring_nf; rw [Complex.I_sq, hI3]; ring

private lemma laxB1_ne_zero_at_lambda2 {u₁ u₂ γ η c b d : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (x : ℝ) :
    laxB1 b (periodicWaveform2 u₁ u₂ γ η)
      ((((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I) x ≠ 0 := by
  set U := periodicWaveform2 u₁ u₂ γ η
  set R := (u₁ - u₂) / 2
  set lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  have hR : 0 < R := by dsimp [R]; linarith
  have hdet := laxA0_sq_add_laxB1_mul_laxB2 (isTravelingProfile2_periodicWaveform2 hη hV)
    (isFirstOrderInvariant_periodicWaveform2 hη hV) lam₂ x
  have hP0 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₂ = 0 := by
    have hlam : lam₂ = ((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := lambda2_eq_R hV
    rw [charPolyP_factor_complex hV lam₂, hlam, sub_self]; ring
  rw [hP0] at hdet
  have hlam₂_ne : lam₂ ≠ 0 := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂] at this; linarith
  have hw_ne : (U x : ℂ) ^ 2 - (γ : ℂ) ^ 2 + ((R * η : ℝ) : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have him : ((U x : ℂ) ^ 2 - (γ : ℂ) ^ 2 + ((R * η : ℝ) : ℂ) * Complex.I).im = R * η := by
      simp [sq, Complex.mul_im]
    rw [h, Complex.zero_im] at him; nlinarith
  have hA0_ne : laxA0 c U lam₂ x ≠ 0 := by
    rw [laxA0_at_lambda2 hV U x]; exact mul_ne_zero (mul_ne_zero two_ne_zero hlam₂_ne) hw_ne
  intro hB1; rw [hB1, zero_mul, add_zero] at hdet; exact hA0_ne (sq_eq_zero_iff.mp hdet)

private lemma exists_ball_lambda2_good {u₁ u₂ γ η c b d : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    let U := periodicWaveform2 u₁ u₂ γ η
    let L := 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
    let lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    ∃ δ : ℝ, 0 < δ ∧
      (∀ lam ∈ Metric.ball lam₂ δ, ∀ x : ℝ, laxB1 b U lam x ≠ 0) ∧
      (∀ lam ∈ Metric.ball lam₂ δ, lam ≠ lam₂ → charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam ≠ 0) ∧
      ContinuousAt (floquetIntegral b L U) lam₂ := by
  set U := periodicWaveform2 u₁ u₂ γ η
  set L := 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
  set R := (u₁ - u₂) / 2
  set lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  have hR : 0 < R := by dsimp [R]; linarith
  have hL : 0 < L := periodicWaveform2_period_pos hη
  have hper : Function.Periodic U L := periodic_periodicWaveform2 hη
  have hU_cont : Continuous U := (contDiff_periodicWaveform2 hη).continuous
  have hU'_cont : Continuous (deriv U) := (contDiff_periodicWaveform2 hη).continuous_deriv (by simp)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := norm_bounded_of_continuous_periodic hL hU_cont hper
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    norm_bounded_of_continuous_periodic hL hU'_cont (periodic_deriv_of_periodic hper)
  have hB1_cont : Continuous (laxB1 b U lam₂) := by unfold laxB1; fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le)
    (continuous_norm.comp hB1_cont).continuousOn
  set m : ℝ := ‖laxB1 b U lam₂ x₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (laxB1_ne_zero_at_lambda2 hu hη hV x₀)
  have hm_le : ∀ x : ℝ, m ≤ ‖laxB1 b U lam₂ x‖ := fun x ↦ by
    rw [← (periodic_laxB1 hper lam₂).sub_int_mul_eq ⌊x / L⌋]; exact hx₀ (periodic_reduce_Icc hL x)
  set Clip : ℝ := 4 * (2 * ‖lam₂‖ + 1) * M₁ + 2 * M₂ + 1
  have hClip_pos : 0 < Clip := by positivity
  have hB1_lip : ∀ lam : ℂ, ‖lam - lam₂‖ ≤ 1 → ∀ x : ℝ,
      ‖laxB1 b U lam x - laxB1 b U lam₂ x‖ ≤ Clip * ‖lam - lam₂‖ := by
    intro lam hlam1 x
    have hadd : ‖lam + lam₂‖ ≤ 2 * ‖lam₂‖ + 1 := by
      calc ‖lam + lam₂‖ = ‖(lam - lam₂) + 2 * lam₂‖ := by ring_nf
        _ ≤ ‖lam - lam₂‖ + ‖(2 : ℂ) * lam₂‖ := norm_add_le _ _
        _ = ‖lam - lam₂‖ + 2 * ‖lam₂‖ := by simp
        _ ≤ 2 * ‖lam₂‖ + 1 := by linarith
    have hUx : ‖(U x : ℂ)‖ ≤ M₁ := by simpa [Complex.norm_real] using hM₁ x
    have hU'x : ‖((deriv U x : ℝ) : ℂ)‖ ≤ M₂ := by simpa [Complex.norm_real] using hM₂ x
    rw [show laxB1 b U lam x - laxB1 b U lam₂ x =
      -(4 * ((lam - lam₂) * (lam + lam₂)) * (U x : ℂ) +
        2 * (lam - lam₂) * ((deriv U x : ℝ) : ℂ)) by simp only [laxB1_apply]; ring, norm_neg]
    calc ‖4 * ((lam - lam₂) * (lam + lam₂)) * (U x : ℂ) +
            2 * (lam - lam₂) * ((deriv U x : ℝ) : ℂ)‖
        ≤ ‖4 * ((lam - lam₂) * (lam + lam₂)) * (U x : ℂ)‖ +
            ‖2 * (lam - lam₂) * ((deriv U x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = 4 * (‖lam - lam₂‖ * ‖lam + lam₂‖) * ‖(U x : ℂ)‖ +
            2 * ‖lam - lam₂‖ * ‖((deriv U x : ℝ) : ℂ)‖ := by
              simp only [norm_mul, Complex.norm_ofNat]
      _ ≤ 4 * (‖lam - lam₂‖ * (2 * ‖lam₂‖ + 1)) * M₁ + 2 * ‖lam - lam₂‖ * M₂ := by gcongr
      _ ≤ Clip * ‖lam - lam₂‖ := by dsimp [Clip]; nlinarith [norm_nonneg (lam - lam₂)]
  set lam₁ : ℂ := ((-γ : ℝ) : ℂ)
  set lam₃ : ℂ := ((-R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  have hlam₂_eq : lam₂ = ((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := lambda2_eq_R hV
  have hne1 : lam₂ ≠ lam₁ := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂, lam₁] at this; linarith
  have hne2 : lam₂ ≠ -lam₁ := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂, lam₁] at this; linarith
  have hne3 : lam₂ ≠ -lam₂ := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂] at this; linarith
  have hne4 : lam₂ ≠ lam₃ := fun h ↦ by
    rw [hlam₂_eq] at h; have := congr_arg Complex.re h; simp [lam₃] at this; linarith
  have hne5 : lam₂ ≠ -lam₃ := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂, lam₃] at this; linarith
  set δ₁ : ℝ := min 1 (m / (2 * Clip))
  set δ₂ : ℝ := min (min ‖lam₂ - lam₁‖ ‖lam₂ + lam₁‖)
    (min ‖lam₂ + lam₂‖ (min ‖lam₂ - lam₃‖ ‖lam₂ + lam₃‖))
  set δ : ℝ := min δ₁ δ₂
  have hδ₂_pos : 0 < δ₂ := lt_min
    (lt_min (norm_sub_pos_iff.mpr hne1) (by rw [← sub_neg_eq_add]; exact norm_sub_pos_iff.mpr hne2))
    (lt_min (by rw [← sub_neg_eq_add]; exact norm_sub_pos_iff.mpr hne3)
      (lt_min (norm_sub_pos_iff.mpr hne4)
        (by rw [← sub_neg_eq_add]; exact norm_sub_pos_iff.mpr hne5)))
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) hδ₂_pos
  have hB1_lower : ∀ lam ∈ Metric.ball lam₂ δ, ∀ x : ℝ, m / 2 ≤ ‖laxB1 b U lam x‖ := by
    intro lam hlam x
    have hd : ‖lam - lam₂‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hlam
    have h1 : ‖lam - lam₂‖ ≤ 1 := le_of_lt (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ‖lam - lam₂‖ ≤ m / (2 * Clip) :=
      le_of_lt (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hCd : Clip * ‖lam - lam₂‖ ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left h2 hClip_pos.le).trans_eq (by field_simp)
    have htri : ‖laxB1 b U lam₂ x‖ ≤ ‖laxB1 b U lam x‖ + ‖laxB1 b U lam x - laxB1 b U lam₂ x‖ := by
      simpa using norm_sub_le (laxB1 b U lam x) (laxB1 b U lam x - laxB1 b U lam₂ x)
    linarith [hm_le x, hB1_lip lam h1 x]
  refine ⟨δ, hδ_pos,
    fun lam hlam x ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hB1_lower lam hlam x)),
    ?_, ?_⟩
  · intro lam hlam hne
    rw [charPolyP_factor_complex hV lam]
    have hd : ‖lam - lam₂‖ < δ₂ :=
      (by simpa [Metric.mem_ball, dist_eq_norm] using hlam : ‖lam - lam₂‖ < δ).trans_le
        (min_le_right _ _)
    have hnot : ∀ z : ℂ, δ₂ ≤ ‖lam₂ - z‖ → lam - z ≠ 0 := fun z hz h0 ↦ by
      rw [sub_eq_zero.mp h0, norm_sub_rev] at hd; linarith
    have f1 : lam - lam₁ ≠ 0 := hnot lam₁ ((min_le_left _ _).trans (min_le_left _ _))
    have f2 : lam + lam₁ ≠ 0 := by
      rw [← sub_neg_eq_add]
      exact hnot (-lam₁) (by rw [sub_neg_eq_add]; exact (min_le_left _ _).trans (min_le_right _ _))
    have f3 : lam - (((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      rw [← hlam₂_eq]; exact sub_ne_zero.mpr hne
    have f4 : lam + (((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      rw [← hlam₂_eq, ← sub_neg_eq_add]
      exact hnot (-lam₂) (by rw [sub_neg_eq_add]; exact (min_le_right _ _).trans (min_le_left _ _))
    have f5 : lam - lam₃ ≠ 0 :=
      hnot lam₃ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have f6 : lam + lam₃ ≠ 0 := by
      rw [← sub_neg_eq_add]
      exact hnot (-lam₃) (by
        rw [sub_neg_eq_add]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) f1) f2) f3) f4) f5) f6
  · rw [Metric.continuousAt_iff]
    intro ε hε
    set K : ℝ := L * (M₁ * Clip / (m / 2 * m)) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨min δ (ε / K), lt_min hδ_pos (by positivity), fun lam hlam ↦ ?_⟩
    have hball : lam ∈ Metric.ball lam₂ δ := by
      rw [Metric.mem_ball]; exact hlam.trans_le (min_le_left _ _)
    have hεK : ‖lam - lam₂‖ < ε / K := by
      simpa [dist_eq_norm] using hlam.trans_le (min_le_right _ _)
    have hle1 : ‖lam - lam₂‖ ≤ 1 := le_of_lt
      ((by simpa [Metric.mem_ball, dist_eq_norm] using hball : ‖lam - lam₂‖ < δ).trans_le
        ((min_le_left _ _).trans (min_le_left _ _)))
    have hcl : Continuous (fun x ↦ (U x : ℂ) / laxB1 b U lam x) :=
      (Complex.continuous_ofReal.comp hU_cont).div (by unfold laxB1; fun_prop)
        (fun x ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hB1_lower lam hball x)))
    have hcl₂ : Continuous (fun x ↦ (U x : ℂ) / laxB1 b U lam₂ x) :=
      (Complex.continuous_ofReal.comp hU_cont).div hB1_cont (laxB1_ne_zero_at_lambda2 hu hη hV)
    rw [dist_eq_norm, floquetIntegral_apply, floquetIntegral_apply,
      ← intervalIntegral.integral_sub (hcl.intervalIntegrable 0 L) (hcl₂.intervalIntegrable 0 L)]
    have hpt : ∀ x ∈ Set.uIoc (0 : ℝ) L,
        ‖(U x : ℂ) / laxB1 b U lam x - (U x : ℂ) / laxB1 b U lam₂ x‖ ≤
          (M₁ * Clip / (m / 2 * m)) * ‖lam - lam₂‖ := fun x _ ↦ by
      have hb1 : laxB1 b U lam x ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hB1_lower lam hball x))
      have hb2 : laxB1 b U lam₂ x ≠ 0 := laxB1_ne_zero_at_lambda2 hu hη hV x
      rw [show (U x : ℂ) / laxB1 b U lam x - (U x : ℂ) / laxB1 b U lam₂ x =
        -(U x : ℂ) * (laxB1 b U lam x - laxB1 b U lam₂ x) /
          (laxB1 b U lam x * laxB1 b U lam₂ x) by field_simp; ring,
        norm_div, norm_mul, norm_neg, norm_mul]
      have hnum : ‖(U x : ℂ)‖ * ‖laxB1 b U lam x - laxB1 b U lam₂ x‖ ≤
          M₁ * (Clip * ‖lam - lam₂‖) :=
        mul_le_mul (by simpa [Complex.norm_real] using hM₁ x) (hB1_lip lam hle1 x)
          (norm_nonneg _) hM₁_nn
      have hden : m / 2 * m ≤ ‖laxB1 b U lam x‖ * ‖laxB1 b U lam₂ x‖ :=
        mul_le_mul (hB1_lower lam hball x) (hm_le x) hm_pos.le (by positivity)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hL] at hint
    calc ‖∫ x in (0 : ℝ)..L,
            ((U x : ℂ) / laxB1 b U lam x - (U x : ℂ) / laxB1 b U lam₂ x)‖
        ≤ (M₁ * Clip / (m / 2 * m)) * ‖lam - lam₂‖ * L := hint
      _ ≤ K * ‖lam - lam₂‖ := by dsimp [K]; nlinarith [norm_nonneg (lam - lam₂)]
      _ < K * (ε / K) := by gcongr
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-! ### Step 2: Vanishing of `Im(floquetIntegral)` on negative-`P` Lax spectrum -/

private lemma exists_separated_eigenfunction_of_mem_laxSpectrum {c b d L : ℝ} {U : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic U L)
    (h2 : IsTravelingProfile2 c b U) (h1 : IsFirstOrderInvariant c b d U)
    {lam : ℂ} (hlam : lam ∈ laxSpectrum U)
    (hP_im : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im = 0)
    (hP_re : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re < 0) :
    ∃ (p q : ℝ → ℂ) (ω' : ℝ),
      ω' ≠ 0 ∧ (∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0) ∧
      IsBoundedScalar p ∧ IsBoundedScalar q ∧
      IsSeparatedLaxEigenfunction c U lam ((ω' : ℂ) * Complex.I) p q := by
  set ω : ℝ := Real.sqrt (-(charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hP_re)
  set Ω : ℂ := (ω : ℂ) * Complex.I
  have hΩ_sq : Ω ^ 2 = charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by
    apply Complex.ext
    · simp only [Ω, mul_pow, Complex.I_sq, mul_neg_one, Complex.neg_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Real.sq_sqrt (neg_nonneg.mpr hP_re.le), neg_neg]
    · simp only [Ω, mul_pow, Complex.I_sq, mul_neg_one, Complex.neg_im,
        ← Complex.ofReal_pow, Complex.ofReal_im, neg_zero]
      exact hP_im.symm
  obtain ⟨p₀, q₀, hne₀, hp₀_bdd, hq₀_bdd, hode₀⟩ := (mem_laxSpectrum_iff_bounded U lam).mp hlam
  obtain ⟨Cp, hCp⟩ := (isBoundedScalar_def p₀) ▸ hp₀_bdd
  obtain ⟨Cq, hCq⟩ := (isBoundedScalar_def q₀) ▸ hq₀_bdd
  obtain ⟨hU2, hode_r⟩ := (isTravelingProfile2_iff ..).mp h2
  have hU_cont : Continuous U := hU2.continuous
  have hU'_cont : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
  obtain ⟨MA, _, hMA⟩ := norm_bounded_of_continuous_periodic hL
    (by unfold laxA0; fun_prop : Continuous (laxA0 c U lam)) (periodic_laxA0 hper lam)
  obtain ⟨MB1, _, hMB1⟩ := norm_bounded_of_continuous_periodic hL
    (by unfold laxB1; fun_prop : Continuous (laxB1 b U lam)) (periodic_laxB1 hper lam)
  obtain ⟨MB2, _, hMB2⟩ := norm_bounded_of_continuous_periodic hL
    (by unfold laxB2; fun_prop : Continuous (laxB2 b U lam)) (periodic_laxB2 hper lam)
  let p₁ : ℝ → ℂ := fun x ↦ (-laxA0 c U lam x + Ω) * p₀ x + laxB1 b U lam x * q₀ x
  let q₁ : ℝ → ℂ := fun x ↦ laxB2 b U lam x * p₀ x + (laxA0 c U lam x + Ω) * q₀ x
  have hmulVec₁ : ∀ x : ℝ,
      travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
          ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p₀ x, q₀ x] + Ω • ![p₀ x, q₀ x] =
        ![p₁ x, q₁ x] := fun x ↦ by
    have hent := travelingLaxA_entries_of_profile2 h2 lam x
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hent.1, hent.2.1, hent.2.2.1,
        hent.2.2.2, p₁, q₁] <;> ring
  by_cases hne₁ : ∃ x : ℝ, p₁ x ≠ 0 ∨ q₁ x ≠ 0
  · refine ⟨p₁, q₁, ω, hω_pos.ne', hne₁, ?_, ?_, ?_⟩
    · rw [isBoundedScalar_def]
      refine ⟨(MA + ‖Ω‖) * max Cp 0 + MB1 * max Cq 0, fun x ↦ ?_⟩
      dsimp only [p₁]
      calc ‖(-laxA0 c U lam x + Ω) * p₀ x + laxB1 b U lam x * q₀ x‖
          ≤ ‖(-laxA0 c U lam x + Ω) * p₀ x‖ + ‖laxB1 b U lam x * q₀ x‖ := norm_add_le _ _
        _ = ‖-laxA0 c U lam x + Ω‖ * ‖p₀ x‖ + ‖laxB1 b U lam x‖ * ‖q₀ x‖ := by simp only [norm_mul]
        _ ≤ (MA + ‖Ω‖) * max Cp 0 + MB1 * max Cq 0 := by
            gcongr
            · calc ‖-laxA0 c U lam x + Ω‖ ≤ ‖-laxA0 c U lam x‖ + ‖Ω‖ := norm_add_le _ _
                _ = ‖laxA0 c U lam x‖ + ‖Ω‖ := by rw [norm_neg]
                _ ≤ MA + ‖Ω‖ := by linarith [hMA x]
            · exact (hCp x).trans (le_max_left _ _)
            · exact hMB1 x
            · exact (hCq x).trans (le_max_left _ _)
    · rw [isBoundedScalar_def]
      refine ⟨MB2 * max Cp 0 + (MA + ‖Ω‖) * max Cq 0, fun x ↦ ?_⟩
      dsimp only [q₁]
      calc ‖laxB2 b U lam x * p₀ x + (laxA0 c U lam x + Ω) * q₀ x‖
          ≤ ‖laxB2 b U lam x * p₀ x‖ + ‖(laxA0 c U lam x + Ω) * q₀ x‖ := norm_add_le _ _
        _ = ‖laxB2 b U lam x‖ * ‖p₀ x‖ + ‖laxA0 c U lam x + Ω‖ * ‖q₀ x‖ := by simp only [norm_mul]
        _ ≤ MB2 * max Cp 0 + (MA + ‖Ω‖) * max Cq 0 := by
            gcongr
            · exact hMB2 x
            · exact (hCp x).trans (le_max_left _ _)
            · exact (norm_add_le _ _).trans (by linarith [hMA x])
            · exact (hCq x).trans (le_max_left _ _)
    · rw [isSeparatedLaxEigenfunction_iff, isLaxODESolution_iff]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · have hA0' := hasDerivAt_laxA0 (c := c) (hU2.differentiable (by norm_num)) lam x
        have hode₀x := (isLaxODESolution_iff ..).mp hode₀ x
        have hsum_B : laxB1 b U lam x + laxB2 b U lam x = -4 * lam * ((deriv U x : ℝ) : ℂ) := by
          simp only [laxB1_apply, laxB2_apply]; ring
        refine ⟨(((hA0'.fun_neg.fun_add (hasDerivAt_const x Ω)).fun_mul hode₀x.1).fun_add
            ((hasDerivAt_laxB1 h2 lam x).fun_mul hode₀x.2)).congr_deriv ?_,
          (((hasDerivAt_laxB2 h2 lam x).fun_mul hode₀x.1).fun_add
            ((hA0'.fun_add (hasDerivAt_const x Ω)).fun_mul hode₀x.2)).congr_deriv ?_⟩
        · dsimp only [p₁, q₁]; linear_combination -(U x : ℂ) * p₀ x * hsum_B
        · dsimp only [p₁, q₁]; linear_combination (U x : ℂ) * q₀ x * hsum_B
      · have h4 : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
            (b : ℂ) := by exact_mod_cast hode_r x
        have h5 : ((deriv U x : ℝ) : ℂ) ^ 2 + (U x : ℂ) ^ 4 - (c : ℂ) * (U x : ℂ) ^ 2 -
            2 * (b : ℂ) * (U x : ℂ) = (d : ℂ) := by
          have hr := ((isFirstOrderInvariant_iff ..).mp h1).2 x; rw [quarticQ_apply] at hr
          exact_mod_cast (show deriv U x ^ 2 + U x ^ 4 - c * U x ^ 2 - 2 * b * U x = d by linarith)
        have hsq := travelingLaxA_sq_eq_charPolyP_smul_one lam h4 h5
        rw [← hΩ_sq] at hsq
        rw [← hmulVec₁ x, Matrix.mulVec_add, Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.mulVec_smul, smul_add, smul_smul, sq, add_comm]
  · push Not at hne₁
    refine ⟨p₀, q₀, -ω, neg_ne_zero.mpr hω_pos.ne', hne₀, hp₀_bdd, hq₀_bdd, ?_⟩
    rw [isSeparatedLaxEigenfunction_iff]
    refine ⟨hode₀, fun x ↦ ?_⟩
    have hmv := hmulVec₁ x
    rw [show ![p₁ x, q₁ x] = (0 : Fin 2 → ℂ) from by
      ext i; fin_cases i
      · exact (hne₁ x).1
      · exact (hne₁ x).2] at hmv
    rw [eq_neg_of_add_eq_zero_left hmv, ← neg_smul]; congr 1; simp [Ω]

private lemma p_zero_ne_zero_of_separated {c b : ℝ} {U : ℝ → ℝ}
    (h2 : IsTravelingProfile2 c b U) {lam Ω : ℂ} {p q : ℝ → ℂ}
    (hB1 : ∀ x : ℝ, laxB1 b U lam x ≠ 0) (hne : ∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0)
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q) : p 0 ≠ 0 := by
  intro hp0
  obtain ⟨hode, hAeig⟩ := (isSeparatedLaxEigenfunction_iff ..).mp hsep
  have hU2 : ContDiff ℝ 2 U := ((isTravelingProfile2_iff ..).mp h2).1
  have hq0 : q 0 = 0 := by
    have hent := travelingLaxA_entries_of_profile2 h2 lam 0
    have hr : -laxA0 c U lam 0 * p 0 + laxB1 b U lam 0 * q 0 = Ω * p 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hent.1, hent.2.1] using
        congr_fun (hAeig 0) 0
    rw [hp0, mul_zero, zero_add, mul_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (hB1 0)
  let M₀ : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![lam * v 0, -lam * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring }
  let M₁ : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 1, -v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [Complex.real_smul] }
  let M : ℝ → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := fun t ↦ M₀ + U t • M₁
  have hM : Continuous M := continuous_const.add (hU2.continuous.smul continuous_const)
  let w : ℝ → Fin 2 → ℂ := fun t ↦ ![p t, q t]
  have hw : ∀ t : ℝ, HasDerivAt w (M t (w t)) t := fun t ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hdt := (isLaxODESolution_iff ..).mp hode t
    fin_cases i
    · exact hdt.1.congr_deriv (by simp [M, M₀, M₁, w, Complex.real_smul])
    · exact hdt.2.congr_deriv (by simp [M, M₀, M₁, w, Complex.real_smul]; ring)
  have hw0 : w 0 = 0 := by
    ext i; fin_cases i
    · exact hp0
    · exact hq0
  obtain ⟨x, hx⟩ := hne
  have hwx : w x = 0 := by rw [TauCeti.eq_dysonSeriesLeft_apply hM hw x, hw0, map_zero]
  rcases hx with hp | hq
  · exact hp (congr_fun hwx 0)
  · exact hq (congr_fun hwx 1)

private lemma intervalIntegral_nat_mul_periodic {g : ℝ → ℂ} {L : ℝ}
    (hcont : Continuous g) (hper : Function.Periodic g L) (n : ℕ) :
    ∫ s in (0 : ℝ)..((n : ℝ) * L), g s = (n : ℂ) * ∫ s in (0 : ℝ)..L, g s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((↑(n + 1) : ℝ) * L) = (n : ℝ) * L + L by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 ((n : ℝ) * L))
        (hcont.intervalIntegrable ((n : ℝ) * L) ((n : ℝ) * L + L)), ih]
    have hshift : ∫ s in ((n : ℝ) * L)..((n : ℝ) * L + L), g s = ∫ s in (0 : ℝ)..L, g s := by
      have hc := intervalIntegral.integral_comp_add_right g ((n : ℝ) * L) (a := (0 : ℝ)) (b := L)
      rw [zero_add, add_comm L ((n : ℝ) * L)] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun s _ ↦ hper.nat_mul n s
    rw [hshift]; push_cast; ring

private lemma intervalIntegral_neg_nat_mul_periodic {g : ℝ → ℂ} {L : ℝ}
    (hcont : Continuous g) (hper : Function.Periodic g L) (n : ℕ) :
    ∫ s in (0 : ℝ)..(-((n : ℝ) * L)), g s = -((n : ℂ) * ∫ s in (0 : ℝ)..L, g s) := by
  rw [intervalIntegral.integral_symm]
  have hc := intervalIntegral.integral_comp_add_right g (-((n : ℝ) * L))
    (a := (0 : ℝ)) (b := (n : ℝ) * L)
  rw [zero_add, add_neg_cancel] at hc; rw [← hc]
  have hcongr : ∫ s in (0 : ℝ)..((n : ℝ) * L), g (s + -((n : ℝ) * L)) =
      ∫ s in (0 : ℝ)..((n : ℝ) * L), g s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simpa [sub_eq_add_neg] using hper.sub_nat_mul_eq n (x := s)
  rw [hcongr, intervalIntegral_nat_mul_periodic hcont hper n]

private lemma exp_growth_contra {C a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hbound : ∀ n : ℕ, a * Real.exp (2 * (n : ℝ) * r) ≤ C) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a / (2 * r))
  have h1 : C / a < 2 * (n : ℝ) * r := by
    have := (div_lt_iff₀ (show 0 < 2 * r by linarith)).mp hn; linarith
  have h2 : C / a < Real.exp (2 * (n : ℝ) * r) :=
    h1.trans_le (by linarith [Real.add_one_le_exp (2 * (n : ℝ) * r)])
  linarith [(div_lt_iff₀ ha).mp h2, hbound n]

private lemma floquetIntegral_im_eq_zero_of_mem_laxSpectrum {c b d L : ℝ} {U : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic U L)
    (h2 : IsTravelingProfile2 c b U) (h1 : IsFirstOrderInvariant c b d U)
    {lam : ℂ} (hlam : lam ∈ laxSpectrum U) (hB1 : ∀ x : ℝ, laxB1 b U lam x ≠ 0)
    (hP_im : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im = 0)
    (hP_re : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re < 0) :
    (floquetIntegral b L U lam).im = 0 := by
  obtain ⟨p, q, ω', hω', hne, hp_bdd, _, hsep⟩ :=
    exists_separated_eigenfunction_of_mem_laxSpectrum hL hper h2 h1 hlam hP_im hP_re
  obtain ⟨Cp, hCp⟩ := (isBoundedScalar_def p) ▸ hp_bdd
  obtain ⟨hode, hAeig⟩ := (isSeparatedLaxEigenfunction_iff ..).mp hsep
  have hU2 : ContDiff ℝ 2 U := ((isTravelingProfile2_iff ..).mp h2).1
  set Ω' : ℂ := (ω' : ℂ) * Complex.I
  have hp0 : p 0 ≠ 0 := p_zero_ne_zero_of_separated h2 hB1 hne hsep
  have hq_eq : ∀ x : ℝ, q x = ((laxA0 c U lam x + Ω') / laxB1 b U lam x) * p x := fun x ↦ by
    have hent := travelingLaxA_entries_of_profile2 h2 lam x
    have hr : -laxA0 c U lam x * p x + laxB1 b U lam x * q x = Ω' * p x := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hent.1, hent.2.1] using
        congr_fun (hAeig x) 0
    have hB := hB1 x; field_simp [hB]; linear_combination hr
  set g : ℝ → ℂ := fun x ↦ (U x : ℂ) / laxB1 b U lam x
  have hg_cont : Continuous g := by
    have hU_cont : Continuous U := hU2.continuous
    have hU'_cont : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    exact (Complex.continuous_ofReal.comp hU_cont).div (by unfold laxB1; fun_prop) hB1
  have hg_per : Function.Periodic g L := fun x ↦ by
    dsimp only [g]; rw [hper x, periodic_laxB1 hper lam x]
  let φ : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  let F : ℝ → ℂ := fun x ↦ (p x ^ 2 / laxB1 b U lam x) * Complex.exp (-2 * Ω' * φ x)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
    have hp' := ((isLaxODESolution_iff ..).mp hode x).1
    have hquot' := (hp'.fun_pow 2).fun_div (hasDerivAt_laxB1 h2 lam x) (hB1 x)
    have hφ' : HasDerivAt φ (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hg_cont.continuousAt
    refine (hquot'.fun_mul (hφ'.const_mul (-2 * Ω')).cexp).congr_deriv ?_
    have hB := hB1 x; rw [hq_eq x]; dsimp only [g]; field_simp [hB]; ring
  have hF_const : ∀ x : ℝ, F x = F 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hF_deriv y).differentiableAt)
      (fun y ↦ (hF_deriv y).deriv) x 0
  set J : ℂ := floquetIntegral b L U lam
  set r : ℝ := (Ω' * J).re
  have hnorm_at : ∀ (x : ℝ) (s : ℝ), laxB1 b U lam x = laxB1 b U lam 0 →
      φ x = (s : ℂ) * J → ‖p x‖ ^ 2 = ‖p 0‖ ^ 2 * Real.exp (2 * s * r) := by
    intro x s hBx hφx
    have hFx := hF_const x
    rw [show F 0 = p 0 ^ 2 / laxB1 b U lam 0 by simp [F, φ]] at hFx
    dsimp only [F] at hFx; rw [hBx, hφx] at hFx
    have hB0 := hB1 0
    have h1' : p x ^ 2 * Complex.exp (-2 * Ω' * ((s : ℂ) * J)) = p 0 ^ 2 := by
      have hmul : p x ^ 2 / laxB1 b U lam 0 * laxB1 b U lam 0 *
          Complex.exp (-2 * Ω' * ((s : ℂ) * J)) = p 0 ^ 2 / laxB1 b U lam 0 * laxB1 b U lam 0 := by
        linear_combination laxB1 b U lam 0 * hFx
      rwa [div_mul_cancel₀ _ hB0, div_mul_cancel₀ _ hB0] at hmul
    have hpeq : p x ^ 2 = p 0 ^ 2 * Complex.exp (2 * (s : ℂ) * (Ω' * J)) := by
      calc p x ^ 2 = p x ^ 2 * (Complex.exp (-2 * Ω' * ((s : ℂ) * J)) *
              Complex.exp (2 * (s : ℂ) * (Ω' * J))) := by
            rw [← Complex.exp_add, show -2 * Ω' * ((s : ℂ) * J) + 2 * (s : ℂ) * (Ω' * J) = 0 by
              ring, Complex.exp_zero, mul_one]
        _ = (p x ^ 2 * Complex.exp (-2 * Ω' * ((s : ℂ) * J))) *
              Complex.exp (2 * (s : ℂ) * (Ω' * J)) := by ring
        _ = p 0 ^ 2 * Complex.exp (2 * (s : ℂ) * (Ω' * J)) := by rw [h1']
    have hn := congr_arg norm hpeq
    simp only [norm_pow, norm_mul, Complex.norm_exp] at hn
    rw [hn]; congr 2
    rw [show 2 * (s : ℂ) * (Ω' * J) = ((2 * s : ℝ) : ℂ) * (Ω' * J) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hle_C : ∀ x : ℝ, ‖p x‖ ^ 2 ≤ (max Cp 0) ^ 2 := fun x ↦ by
    have h1' : ‖p x‖ ≤ max Cp 0 := (hCp x).trans (le_max_left _ _)
    nlinarith [norm_nonneg (p x)]
  have hpos_p0 : 0 < ‖p 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hr_le : r ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact exp_growth_contra hpos_p0 hpos fun n ↦ by
      rw [← hnorm_at ((n : ℝ) * L) (n : ℝ)
        (by simpa using (periodic_laxB1 hper lam).nat_mul n 0)
        (intervalIntegral_nat_mul_periodic hg_cont hg_per n)]
      exact hle_C _
  have hr_ge : 0 ≤ r := by
    by_contra hneg; push Not at hneg
    exact exp_growth_contra hpos_p0 (neg_pos.mpr hneg) fun n ↦ by
      have hφneg : φ (-((n : ℝ) * L)) = ((-(n : ℝ) : ℝ) : ℂ) * J := by
        dsimp only [φ, J, floquetIntegral, g]
        rw [intervalIntegral_neg_nat_mul_periodic hg_cont hg_per n]; push_cast; ring
      have h := hnorm_at (-((n : ℝ) * L)) (-(n : ℝ))
        (by simpa using (periodic_laxB1 hper lam).sub_nat_mul_eq n (x := 0)) hφneg
      rw [show 2 * -(n : ℝ) * r = 2 * (n : ℝ) * (-r) by ring] at h
      rw [← h]; exact hle_C _
  have hr0 : r = 0 := le_antisymm hr_le hr_ge
  have hr_eq : r = -(ω' * J.im) := by simp [r, Ω', Complex.mul_re]
  rw [hr_eq, neg_eq_zero] at hr0
  exact (mul_eq_zero.mp hr0).resolve_left hω'

/-! ### Step 3: Exact antiderivative reduction at `λ₂` -/

private lemma charPolyP'_at_lambda2 {u₁ u₂ γ η c b d : ℝ}
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    let R := (u₁ - u₂) / 2
    let lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    let α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
    let β : ℝ := 2 * R * η
    charPolyP' c d lam₂ =
      8 * lam₂ * ((α : ℂ) + (β : ℂ) * Complex.I) * (((R * η : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨_, _, hc, _, hd⟩ := vieta_params hV
  dsimp only; rw [lambda2_eq_R hV, charPolyP'_apply, hc, hd]; push_cast
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by
    calc (Complex.I : ℂ) ^ 5 = Complex.I * Complex.I ^ 4 := by ring
      _ = Complex.I := by rw [hI4]; ring
  ring_nf; rw [Complex.I_sq, hI3, hI4, hI5]; ring

private lemma g_deriv_cleared_alg (R γ η u u' : ℂ)
    (hu'2 : u' ^ 2 = -(γ ^ 2 - R ^ 2) * (γ ^ 2 + η ^ 2) -
      (u ^ 4 - (2 * γ ^ 2 + R ^ 2 - η ^ 2) * u ^ 2 - 2 * (-γ * (R ^ 2 + η ^ 2)) * u)) :
    let c : ℂ := 2 * γ ^ 2 + R ^ 2 - η ^ 2
    let b : ℂ := -γ * (R ^ 2 + η ^ 2)
    let lam₂ : ℂ := R / 2 + η / 2 * Complex.I
    let w : ℂ := u ^ 2 - γ ^ 2 + R * η * Complex.I
    let Pp : ℂ := 8 * lam₂ * ((R ^ 2 - η ^ 2 - 4 * γ ^ 2) + 2 * R * η * Complex.I) *
      (R * η * Complex.I)
    let B1 : ℂ := -(4 * lam₂ ^ 2 * u + b + 2 * lam₂ * u')
    let A0 : ℂ := 2 * lam₂ * w
    let N : ℂ := -((4 * lam₂ ^ 2 * u - b) * u' + Pp / 4)
    let N' : ℂ := -((4 * lam₂ ^ 2 * u') * u' + (4 * lam₂ ^ 2 * u - b) * (b + c * u - 2 * u ^ 3))
    (N' * (lam₂ * w) - N * (lam₂ * (2 * u * u'))) * B1 =
      (Pp * u + 2 * A0 * B1) * (lam₂ * w) ^ 2 := by
  intro c b lam₂ w Pp B1 A0 N N'
  set L2 : ℂ := (R ^ 2 - η ^ 2) + 2 * R * η * Complex.I
  set P0 : ℂ := -16 * R ^ 2 * η ^ 2 + 8 * R * η * (R ^ 2 - η ^ 2 - 4 * γ ^ 2) * Complex.I
  set Q : ℂ := -(γ ^ 2 - R ^ 2) * (γ ^ 2 + η ^ 2) - (u ^ 4 - c * u ^ 2 - 2 * b * u)
  have hL2 : 4 * lam₂ ^ 2 = L2 := by
    dsimp only [lam₂, L2]; linear_combination η ^ 2 * Complex.I_sq
  have hPp : Pp = lam₂ * P0 := by
    dsimp only [Pp, P0]; linear_combination 16 * lam₂ * R ^ 2 * η ^ 2 * Complex.I_sq
  have hQ : u' ^ 2 = Q := by simpa only [Q, c, b] using hu'2
  have hN' : N' = -(L2 * Q + (L2 * u - b) * (b + c * u - 2 * u ^ 3)) := by
    dsimp only [N']; linear_combination -(u' ^ 2 + u * (b + c * u - 2 * u ^ 3)) * hL2 - L2 * hQ
  have hN : N = -((L2 * u - b) * u' + lam₂ * (P0 / 4)) := by
    dsimp only [N]; linear_combination -u * u' * hL2 - hPp / 4
  have hB1 : B1 = -(L2 * u + b) - 2 * (lam₂ * u') := by
    dsimp only [B1]; linear_combination -u * hL2
  have hA0 : A0 = 2 * lam₂ * w := rfl
  set S : ℂ := N' * w + 2 * u * (L2 * u - b) * Q
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; norm_num
  have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by
    calc (Complex.I : ℂ) ^ 5 = Complex.I * Complex.I ^ 4 := by ring
      _ = Complex.I := by rw [hI4]; ring
  have hOdd : -2 * S - (L2 * u + b) * (u * P0 / 2) = -2 * L2 * w ^ 3 := by
    dsimp only [S]; rw [hN']; dsimp only [c, b, w, L2, P0, Q]
    ring_nf; rw [hI2, hI3, hI4]; ring
  have hEven : -S * (L2 * u + b) - (u * P0 / 4) * L2 * Q =
      ((L2 / 4) * P0 * u - L2 * w * (L2 * u + b)) * w ^ 2 := by
    dsimp only [S]; rw [hN']; dsimp only [c, b, w, L2, P0, Q]
    ring_nf; rw [hI2, hI3, hI4, hI5]; ring
  have hcomb : ∀ (lam₂ w L2 P0 Q u u' b N' N S : ℂ),
      4 * lam₂ ^ 2 = L2 → u' ^ 2 = Q →
      N = -((L2 * u - b) * u' + lam₂ * (P0 / 4)) →
      S = N' * w + 2 * u * (L2 * u - b) * Q →
      -2 * S - (L2 * u + b) * (u * P0 / 2) = -2 * L2 * w ^ 3 →
      -S * (L2 * u + b) - (u * P0 / 4) * L2 * Q =
        ((L2 / 4) * P0 * u - L2 * w * (L2 * u + b)) * w ^ 2 →
      (N' * (lam₂ * w) - N * (lam₂ * (2 * u * u'))) * (-(L2 * u + b) - 2 * (lam₂ * u')) =
        (lam₂ * P0 * u + 2 * (2 * lam₂ * w) * (-(L2 * u + b) - 2 * (lam₂ * u'))) *
          (lam₂ * w) ^ 2 := by
    intro lam₂ w L2 P0 Q u u' b N' N S hL2 hQ hN hS hOdd hEven
    rw [hN]
    linear_combination lam₂ * hEven + lam₂ ^ 2 * u' * hOdd +
      lam₂ * (L2 * u + b + 2 * lam₂ * u') * hS +
      lam₂ * (-2 * u * (L2 * u - b) * (L2 * u + b) - 4 * u * (L2 * u - b) * lam₂ * u' -
        u * P0 * lam₂ ^ 2) * hQ +
      lam₂ * (-(u * P0 * Q / 4) -
        (u * P0 / 4 + w * (-(L2 * u + b) - 2 * lam₂ * u')) * w ^ 2) * hL2
  rw [hB1, hA0, hPp]
  exact hcomb lam₂ w L2 P0 Q u u' b N' N S hL2 hQ hN rfl hOdd hEven

private lemma floquetIntegral_im_formula_at_lambda2 {u₁ u₂ γ η c b d : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    let U := periodicWaveform2 u₁ u₂ γ η
    let L := 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
    let R := (u₁ - u₂) / 2
    let α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
    let β : ℝ := 2 * R * η
    let lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
    (floquetIntegral b L U lam₂).im =
      (∫ x in (0 : ℝ)..L, (α * (U x ^ 2 - γ ^ 2) + β * R * η)) /
        (2 * R * η * (α ^ 2 + β ^ 2)) := by
  dsimp only
  set U := periodicWaveform2 u₁ u₂ γ η
  set L := 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
  set R := (u₁ - u₂) / 2
  set α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
  set β : ℝ := 2 * R * η
  set lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨hU2, hode_r⟩ :=
    (isTravelingProfile2_iff ..).mp (isTravelingProfile2_periodicWaveform2 hη hV)
  have hinv_r := ((isFirstOrderInvariant_iff ..).mp
    (isFirstOrderInvariant_periodicWaveform2 hη hV)).2
  have hper : Function.Periodic U L := periodic_periodicWaveform2 hη
  have hU_cont : Continuous U := hU2.continuous
  have hU'_cont : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
  have hlam₂_ne : lam₂ ≠ 0 := fun h ↦ by
    have := congr_arg Complex.im h; simp [lam₂] at this; linarith
  let w : ℝ → ℂ := fun x ↦ (U x : ℂ) ^ 2 - (γ : ℂ) ^ 2 + ((R * η : ℝ) : ℂ) * Complex.I
  have hw_ne : ∀ x : ℝ, w x ≠ 0 := fun x h ↦ by
    have him : (w x).im = R * η := by simp [w, sq, Complex.mul_im]
    rw [h, Complex.zero_im] at him; nlinarith
  let N : ℝ → ℂ := fun x ↦
    -((4 * lam₂ ^ 2 * (U x : ℂ) - (b : ℂ)) * ((deriv U x : ℝ) : ℂ) + charPolyP' c d lam₂ / 4)
  let G : ℝ → ℂ := fun x ↦ N x / (lam₂ * w x)
  have hG_per : G L = G 0 := by
    have hUL : U L = U 0 := by simpa using hper 0
    have hU'L : deriv U L = deriv U 0 := by simpa using periodic_deriv_of_periodic hper 0
    dsimp only [G, N, w]; rw [hUL, hU'L]
  have hPp_eq : charPolyP' c d lam₂ =
      8 * lam₂ * ((α : ℂ) + (β : ℂ) * Complex.I) * (((R * η : ℝ) : ℂ) * Complex.I) :=
    charPolyP'_at_lambda2 hV
  have hA0_eq : ∀ x : ℝ, laxA0 c U lam₂ x = 2 * lam₂ * w x := fun x ↦ laxA0_at_lambda2 hV U x
  have hG_deriv : ∀ x : ℝ,
      HasDerivAt G (charPolyP' c d lam₂ * ((U x : ℂ) / laxB1 b U lam₂ x) +
        2 * laxA0 c U lam₂ x) x := fun x ↦ by
    have hU := ((hU2.differentiable (by norm_num)) x).hasDerivAt.ofReal_comp
    have hU' := (hasDerivAt_deriv_of_contDiff_two hU2 x).ofReal_comp
    have hw' : HasDerivAt w (2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x :=
      (((hU.fun_pow 2).fun_sub (hasDerivAt_const x ((γ : ℂ) ^ 2))).fun_add
        (hasDerivAt_const x (((R * η : ℝ) : ℂ) * Complex.I))).congr_deriv (by ring)
    have hN' : HasDerivAt N
        (-((4 * lam₂ ^ 2 * ((deriv U x : ℝ) : ℂ)) * ((deriv U x : ℝ) : ℂ) +
          (4 * lam₂ ^ 2 * (U x : ℂ) - (b : ℂ)) * ((iteratedDeriv 2 U x : ℝ) : ℂ))) x := by
      have h1' := (hU.const_mul (4 * lam₂ ^ 2)).fun_sub (hasDerivAt_const x (b : ℂ))
      exact (((h1'.fun_mul hU').fun_add
        (hasDerivAt_const x (charPolyP' c d lam₂ / 4))).fun_neg).congr_deriv (by ring)
    refine (hN'.fun_div (hw'.const_mul lam₂) (mul_ne_zero hlam₂_ne (hw_ne x))).congr_deriv ?_
    have hB1 := laxB1_ne_zero_at_lambda2 hu hη hV x
    have hwx := hw_ne x
    have hode : ((iteratedDeriv 2 U x : ℝ) : ℂ) =
        (b : ℂ) + (c : ℂ) * (U x : ℂ) - 2 * (U x : ℂ) ^ 3 := by
      have hr := hode_r x
      exact_mod_cast (show iteratedDeriv 2 U x = b + c * U x - 2 * U x ^ 3 by linarith)
    have hinv : ((deriv U x : ℝ) : ℂ) ^ 2 =
        (d : ℂ) - ((U x : ℂ) ^ 4 - (c : ℂ) * (U x : ℂ) ^ 2 - 2 * (b : ℂ) * (U x : ℂ)) := by
      have hr := hinv_r x; rw [quarticQ_apply] at hr
      exact_mod_cast (show deriv U x ^ 2 = d - (U x ^ 4 - c * U x ^ 2 - 2 * b * U x) by linarith)
    obtain ⟨_, _, hc, hb, hd⟩ := vieta_params hV
    change c = 2 * γ ^ 2 + R ^ 2 - η ^ 2 at hc
    change b = -γ * (R ^ 2 + η ^ 2) at hb
    change d = -(γ ^ 2 - R ^ 2) * (γ ^ 2 + η ^ 2) at hd
    have hu'2 : ((deriv U x : ℝ) : ℂ) ^ 2 = -((γ : ℂ) ^ 2 - (R : ℂ) ^ 2) *
        ((γ : ℂ) ^ 2 + (η : ℂ) ^ 2) - ((U x : ℂ) ^ 4 -
          (2 * (γ : ℂ) ^ 2 + (R : ℂ) ^ 2 - (η : ℂ) ^ 2) * (U x : ℂ) ^ 2 -
          2 * (-(γ : ℂ) * ((R : ℂ) ^ 2 + (η : ℂ) ^ 2)) * (U x : ℂ)) := by
      rw [hinv, hc, hb, hd]; push_cast; ring
    have halg := g_deriv_cleared_alg (R : ℂ) (γ : ℂ) (η : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) hu'2
    have hlam_eq : lam₂ = (R : ℂ) / 2 + (η : ℂ) / 2 * Complex.I := by
      rw [show lam₂ = ((R / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I from lambda2_eq_R hV]
      push_cast; ring
    have hPpC : charPolyP' c d lam₂ = 8 * lam₂ * (((R : ℂ) ^ 2 - (η : ℂ) ^ 2 - 4 * (γ : ℂ) ^ 2) +
        2 * (R : ℂ) * (η : ℂ) * Complex.I) * ((R : ℂ) * (η : ℂ) * Complex.I) := by
      rw [hPp_eq]; dsimp only [α, β]; push_cast; ring
    have hwx_eq : w x = (U x : ℂ) ^ 2 - (γ : ℂ) ^ 2 + (R : ℂ) * (η : ℂ) * Complex.I := by
      dsimp only [w]; push_cast; ring
    have hcC : (c : ℂ) = 2 * (γ : ℂ) ^ 2 + (R : ℂ) ^ 2 - (η : ℂ) ^ 2 := by rw [hc]; push_cast; ring
    have hbC : (b : ℂ) = -(γ : ℂ) * ((R : ℂ) ^ 2 + (η : ℂ) ^ 2) := by rw [hb]; push_cast; ring
    have hB1_ne : laxB1 b U lam₂ x ≠ 0 := hB1
    rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero hlam₂_ne hwx))]
    apply mul_right_cancel₀ hB1_ne
    have hrhs : (charPolyP' c d lam₂ * ((U x : ℂ) / laxB1 b U lam₂ x) + 2 * laxA0 c U lam₂ x) *
        (lam₂ * w x) ^ 2 * laxB1 b U lam₂ x =
        (charPolyP' c d lam₂ * (U x : ℂ) + 2 * laxA0 c U lam₂ x * laxB1 b U lam₂ x) *
          (lam₂ * w x) ^ 2 := by field_simp [hB1_ne]
    rw [hrhs, hode, hA0_eq x, hPpC, hcC, hbC]
    dsimp only [N, laxB1]
    rw [hPpC, hwx_eq, hlam_eq, hbC]
    exact halg
  have hcont_1 : Continuous (fun x ↦ (U x : ℂ) / laxB1 b U lam₂ x) :=
    (Complex.continuous_ofReal.comp hU_cont).div (by unfold laxB1; fun_prop)
      (laxB1_ne_zero_at_lambda2 hu hη hV)
  have hci1 : Continuous (fun x ↦ charPolyP' c d lam₂ * ((U x : ℂ) / laxB1 b U lam₂ x)) :=
    continuous_const.mul hcont_1
  have hci2 : Continuous (fun x ↦ 2 * laxA0 c U lam₂ x) :=
    continuous_const.mul (by unfold laxA0; fun_prop)
  have hftc : ∫ x in (0 : ℝ)..L,
      (charPolyP' c d lam₂ * ((U x : ℂ) / laxB1 b U lam₂ x) + 2 * laxA0 c U lam₂ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
      ((hci1.add hci2).intervalIntegrable 0 L), hG_per, sub_self]
  rw [intervalIntegral.integral_add (hci1.intervalIntegrable 0 L) (hci2.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  set X : ℝ := ∫ x in (0 : ℝ)..L, (U x ^ 2 - γ ^ 2)
  set Y : ℝ := R * η * L
  have hA0_int : ∫ x in (0 : ℝ)..L, laxA0 c U lam₂ x =
      2 * lam₂ * ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    have hcongr : (fun x ↦ laxA0 c U lam₂ x) =
        fun x ↦ 2 * lam₂ * (((U x ^ 2 - γ ^ 2 : ℝ) : ℂ) + ((R * η : ℝ) : ℂ) * Complex.I) := by
      ext x; rw [hA0_eq x]; dsimp only [w]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hc1 : Continuous (fun x ↦ ((U x ^ 2 - γ ^ 2 : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 L)
      (continuous_const.intervalIntegrable 0 L), intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    simp only [X, Y]; push_cast; ring
  rw [hA0_int] at hftc
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hden_pos : 0 < 2 * R * η * (α ^ 2 + β ^ 2) := by positivity
  have hPp_ne : charPolyP' c d lam₂ ≠ 0 := by
    rw [hPp_eq]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam₂_ne) ?_)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
    intro h; have him : ((α : ℂ) + (β : ℂ) * Complex.I).im = β := by simp
    rw [h, Complex.zero_im] at him; linarith
  have hJ_eq : floquetIntegral b L U lam₂ =
      (((β : ℂ) + (α : ℂ) * Complex.I) / ((2 * R * η * (α ^ 2 + β ^ 2) : ℝ) : ℂ)) *
        ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ hPp_ne
    have hsolve : charPolyP' c d lam₂ * floquetIntegral b L U lam₂ =
        -4 * lam₂ * ((X : ℂ) + (Y : ℂ) * Complex.I) := by
      rw [floquetIntegral_apply]; linear_combination hftc
    rw [hsolve, hPp_eq]
    have hden_ne : ((2 * R * η * (α ^ 2 + β ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      calc (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I ^ 2 := by ring
        _ = -Complex.I := by rw [hI2]; ring
    have h1 : 8 * lam₂ * ((α : ℂ) + (β : ℂ) * Complex.I) * (((R * η : ℝ) : ℂ) * Complex.I) *
        (((β : ℂ) + (α : ℂ) * Complex.I) / ((2 * R * η * (α ^ 2 + β ^ 2) : ℝ) : ℂ)) =
        -4 * lam₂ := by
      rw [mul_div_assoc', div_eq_iff hden_ne]
      push_cast; ring_nf; rw [hI2, hI3]; ring
    rw [← mul_assoc, h1]
  have him_J : (floquetIntegral b L U lam₂).im =
      (α * X + β * Y) / (2 * R * η * (α ^ 2 + β ^ 2)) := by
    rw [hJ_eq, div_mul_eq_mul_div, Complex.div_ofReal_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
      sub_zero]
    ring
  rw [him_J]; congr 1
  have hcX : Continuous (fun x ↦ α * (U x ^ 2 - γ ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_add (hcX.intervalIntegrable 0 L)
    (continuous_const.intervalIntegrable 0 L), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [X, Y]; ring

/-! ### Step 4: Strict positivity of the transformed Floquet integral -/

private lemma deriv_periodicWaveform2_pos_on_Ioo {u₁ u₂ γ η : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * legendreK (complexRootModulus u₁ u₂ γ η) *
      (complexRootMu u₁ u₂ γ η)⁻¹)) :
    0 < deriv (periodicWaveform2 u₁ u₂ γ η) x := by
  set δ := complexRootDelta u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  have hδ : 0 < δ := complexRootDelta_pos hη
  have hμ : 0 < μ := complexRootMu_pos hη
  have hk : k ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  rw [(hasDerivAt_periodicWaveform2 hη x).deriv]
  have harg1 : μ * x < 2 * legendreK k :=
    (mul_lt_mul_of_pos_left hx.2 hμ).trans_eq (by field_simp [hμ.ne'])
  have ham0 : 0 < jacobiAm k (μ * x) := by
    rw [← jacobiAm_zero k]; exact strictMono_jacobiAm k (mul_pos hμ hx.1)
  have ham1 : jacobiAm k (μ * x) < Real.pi := by
    have h2K : jacobiAm k (2 * legendreK k) = Real.pi := by
      simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk 0
    rw [← h2K]; exact strictMono_jacobiAm k harg1
  have hsn : 0 < jacobiSn k (μ * x) := by
    rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi ham0 ham1
  have hdn : 0 < jacobiDn k (μ * x) := jacobiDn_pos hk (μ * x)
  have hden : 0 < ((δ + 1) + (δ - 1) * jacobiCn k (μ * x)) ^ 2 :=
    sq_pos_of_pos (periodicWaveform2_denom_jacobiCn_pos hη x)
  have hu' : 0 < u₁ - u₂ := sub_pos.mpr hu
  positivity

private lemma symIntegrand_pos {R γ η t : ℝ}
    (hR : 0 < R) (hη : 0 < η) (ht0 : 0 ≤ t) (htR : t ≤ R) :
    let α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
    let β : ℝ := 2 * R * η
    let f : ℝ → ℝ := fun u ↦ α * (u ^ 2 - γ ^ 2) + β * R * η
    0 < f (-γ - t) / Real.sqrt ((2 * γ + t) ^ 2 + η ^ 2) +
        f (-γ + t) / Real.sqrt ((2 * γ - t) ^ 2 + η ^ 2) := by
  dsimp only
  set α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
  set β : ℝ := 2 * R * η
  set G : ℝ := 2 * γ
  set y : ℝ := η ^ 2
  set x : ℝ := t ^ 2 - G ^ 2
  set A : ℝ := Real.sqrt ((G - t) ^ 2 + y)
  set B : ℝ := Real.sqrt ((G + t) ^ 2 + y)
  have hy : 0 < y := sq_pos_of_pos hη
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = (G - t) ^ 2 + y := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = (G + t) ^ 2 + y := Real.sq_sqrt (by positivity)
  have hAB_sq : (A * B) ^ 2 = (x + y) ^ 2 + 4 * G ^ 2 * y := by
    calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
      _ = ((G - t) ^ 2 + y) * ((G + t) ^ 2 + y) := by rw [hA2, hB2]
      _ = (x + y) ^ 2 + 4 * G ^ 2 * y := by dsimp [x]; ring
  have hAB_pos : 0 < A * B + x + y := by
    by_cases hG0 : G = 0
    · have hx0 : x = t ^ 2 := by dsimp [x]; rw [hG0]; ring
      have hxy : 0 < x + y := by rw [hx0]; positivity
      linarith [mul_pos hA hB]
    · have h4 : 0 < 4 * G ^ 2 * y := by positivity
      have hstrict : (x + y) ^ 2 < (A * B) ^ 2 := by rw [hAB_sq]; linarith
      have hlt : |x + y| < A * B := by
        nlinarith [sq_abs (x + y), abs_nonneg (x + y), mul_pos hA hB]
      linarith [neg_abs_le (x + y)]
  have hident :
      (α * ((-γ - t) ^ 2 - γ ^ 2) + β * R * η) / B +
        (α * ((-γ + t) ^ 2 - γ ^ 2) + β * R * η) / A =
      (2 * (R ^ 2 - t ^ 2) * (y * (A + B) ^ 2 + t ^ 2 * (x + y + A * B)) +
        2 * t ^ 2 * A * B * (A * B + x + y)) / (A * B * (A + B)) := by
    have hAB : A * B * (A + B) ≠ 0 := by positivity
    field_simp [hA.ne', hB.ne', hAB]
    dsimp only [α, β, G, y, x] at hA2 hB2 ⊢
    ring_nf; rw [hA2, hB2]; ring
  have hfac : 0 < y * (A + B) ^ 2 + t ^ 2 * (x + y + A * B) := by
    have h1 : 0 < y * (A + B) ^ 2 := by positivity
    have h2 : 0 ≤ t ^ 2 * (x + y + A * B) := by nlinarith [sq_nonneg t]
    linarith
  have hnum_pos :
      0 < 2 * (R ^ 2 - t ^ 2) * (y * (A + B) ^ 2 + t ^ 2 * (x + y + A * B)) +
        2 * t ^ 2 * A * B * (A * B + x + y) := by
    have hterm2_nn : 0 ≤ 2 * t ^ 2 * A * B * (A * B + x + y) := by positivity
    by_cases ht_lt : t < R
    · have hRt : 0 < R ^ 2 - t ^ 2 := by nlinarith
      linarith [mul_pos (show 0 < 2 * (R ^ 2 - t ^ 2) by linarith) hfac]
    · have ht_pos : 0 < t := (le_antisymm htR (not_lt.mp ht_lt)) ▸ hR
      have hterm1_nn : 0 ≤ 2 * (R ^ 2 - t ^ 2) * (y * (A + B) ^ 2 + t ^ 2 * (x + y + A * B)) :=
        mul_nonneg (by nlinarith) hfac.le
      linarith [show 0 < 2 * t ^ 2 * A * B * (A * B + x + y) by positivity]
  change (α * ((-γ - t) ^ 2 - γ ^ 2) + β * R * η) / B +
      (α * ((-γ + t) ^ 2 - γ ^ 2) + β * R * η) / A > 0
  rw [hident]
  exact div_pos hnum_pos (by positivity)

/-! ### Main public theorems -/

/-- Every point of a connected set in $\mathbb{C}$ containing at least one other point is an
accumulation point of that set. -/
theorem mem_closure_diff_singleton_of_isConnected {S : Set ℂ} {a b : ℂ}
    (hconn : IsConnected S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    a ∈ closure (S \ {a}) := by
  by_contra hnot
  have hcover : S ⊆ (closure (S \ {a}))ᶜ ∪ ({a} : Set ℂ)ᶜ := fun x _ ↦
    if hxa : x = a then Or.inl (hxa ▸ hnot) else Or.inr hxa
  obtain ⟨x, hxS, hx1, hx2⟩ := hconn.2 _ _ isClosed_closure.isOpen_compl
    isClosed_singleton.isOpen_compl hcover ⟨a, ha, hnot⟩ ⟨b, hb, hab.symm⟩
  exact hx1 (subset_closure ⟨hxS, hx2⟩)

/-- For the complex-conjugate-root periodic traveling wave `periodicWaveform2 u₁ u₂ γ η` with
$u_2 < u_1$, $\eta > 0$, and `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`, the imaginary part
of the period Floquet integral at $\lambda_2 = \frac{u_1 + \gamma}{2} + i \frac{\eta}{2}$ is
strictly positive. -/
theorem floquetIntegral_im_pos_at_kamchatnovLambda2 {u₁ u₂ γ η c b d : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    0 < (floquetIntegral b
      (4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹)
      (periodicWaveform2 u₁ u₂ γ η)
      ((((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I)).im := by
  set U := periodicWaveform2 u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set L := 4 * legendreK k * μ⁻¹
  set Lhalf := 2 * legendreK k * μ⁻¹
  set R := (u₁ - u₂) / 2
  set α : ℝ := R ^ 2 - η ^ 2 - 4 * γ ^ 2
  set β : ℝ := 2 * R * η
  let f : ℝ → ℝ := fun u ↦ α * (u ^ 2 - γ ^ 2) + β * R * η
  have hR : 0 < R := by dsimp [R]; linarith
  have hL : 0 < L := periodicWaveform2_period_pos hη
  have hLhalf_eq : Lhalf = L / 2 := by dsimp [L, Lhalf]; ring
  have hLhalf_pos : 0 < Lhalf := by rw [hLhalf_eq]; linarith
  have hper : Function.Periodic U L := periodic_periodicWaveform2 hη
  have hU_cont : Continuous U := (contDiff_periodicWaveform2 hη).continuous
  have hinv_r := ((isFirstOrderInvariant_iff ..).mp
    (isFirstOrderInvariant_periodicWaveform2 hη hV)).2
  obtain ⟨hu1, hu2, _, _, _⟩ := vieta_params hV
  change u₁ = -γ + R at hu1
  change u₂ = -γ - R at hu2
  rw [floquetIntegral_im_formula_at_lambda2 hu hη hV]
  have hden_pos : 0 < 2 * R * η * (α ^ 2 + β ^ 2) := by
    have hβ : 0 < β := by dsimp [β]; positivity
    positivity
  refine div_pos ?_ hden_pos
  have hfU_cont : Continuous (fun x ↦ f (U x)) := by dsimp [f]; fun_prop
  have heven_split : ∫ x in (0 : ℝ)..L, f (U x) = 2 * ∫ x in (0 : ℝ)..Lhalf, f (U x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfU_cont.intervalIntegrable 0 Lhalf) (hfU_cont.intervalIntegrable Lhalf L)]
    have hsecond : ∫ x in Lhalf..L, f (U x) = ∫ x in (0 : ℝ)..Lhalf, f (U x) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun x ↦ f (U x)) L
        (a := (0 : ℝ)) (b := Lhalf)
      rw [sub_zero, show L - Lhalf = Lhalf by rw [hLhalf_eq]; ring] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        have hUx : U (L - x) = U x := by
          calc U (L - x) = U (-x + L) := by ring_nf
            _ = U (-x) := hper (-x)
            _ = U x := periodicWaveform2_neg u₁ u₂ γ η x
        rw [hUx]
    rw [hsecond]; ring
  rw [heven_split]
  refine mul_pos two_pos ?_
  let θ : ℝ → ℝ := fun x ↦ Real.arccos ((-γ - U x) / R)
  let g : ℝ → ℝ := fun t ↦
    f (-γ - R * Real.cos t) / Real.sqrt ((2 * γ + R * Real.cos t) ^ 2 + η ^ 2)
  have hg_cont : Continuous g :=
    (Continuous.div (by dsimp [f]; fun_prop) (by fun_prop)
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hU0 : U 0 = u₂ := periodicWaveform2_zero u₁ u₂ γ η
  have hUhalf : U Lhalf = u₁ := periodicWaveform2_half_period hη
  have hθ0 : θ 0 = 0 := by
    dsimp [θ]; rw [hU0, hu2, show (-γ - (-γ - R)) / R = 1 by field_simp [hR.ne']; ring,
      Real.arccos_one]
  have hθhalf : θ Lhalf = Real.pi := by
    dsimp [θ]; rw [hUhalf, hu1, show (-γ - (-γ + R)) / R = -1 by field_simp [hR.ne']; ring,
      Real.arccos_neg_one]
  have hmono : StrictMonoOn U (Set.Icc 0 Lhalf) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hU_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact deriv_periodicWaveform2_pos_on_Ioo hu hη hx
  have hbounds : ∀ x ∈ Set.Ioo 0 Lhalf, u₂ < U x ∧ U x < u₁ ∧ -1 < (-γ - U x) / R ∧
      (-γ - U x) / R < 1 ∧ U x = -γ - R * Real.cos (θ x) := fun x hx ↦ by
    have hgt : u₂ < U x := by
      rw [← hU0]; exact hmono ⟨le_refl 0, hLhalf_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hlt : U x < u₁ := by
      rw [← hUhalf]; exact hmono ⟨hx.1.le, hx.2.le⟩ ⟨hLhalf_pos.le, le_refl Lhalf⟩ hx.2
    have hy1 : -1 < (-γ - U x) / R := by rw [lt_div_iff₀ hR]; linarith
    have hy2 : (-γ - U x) / R < 1 := by rw [div_lt_iff₀ hR]; linarith
    have hUθ : U x = -γ - R * Real.cos (θ x) := by
      dsimp [θ]; rw [Real.cos_arccos hy1.le hy2.le]; field_simp [hR.ne']; ring
    exact ⟨hgt, hlt, hy1, hy2, hUθ⟩
  have hθ_deriv : ∀ x ∈ Set.Ioo 0 Lhalf,
      HasDerivAt θ (Real.sqrt ((2 * γ + R * Real.cos (θ x)) ^ 2 + η ^ 2)) x := fun x hx ↦ by
    obtain ⟨hgt, hlt, hy1, hy2, hUθ⟩ := hbounds x hx
    set y : ℝ := (-γ - U x) / R
    have hU' : HasDerivAt U (deriv U x) x :=
      ((contDiff_periodicWaveform2 hη).differentiable (by simp) x).hasDerivAt
    have hy' : HasDerivAt (fun s ↦ (-γ - U s) / R) (-(deriv U x) / R) x :=
      (((hasDerivAt_const x (-γ)).fun_sub hU').div_const R).congr_deriv (by ring)
    have harccos' := (Real.hasDerivAt_arccos hy1.ne' hy2.ne).comp x hy'
    have hprod_pos : 0 < (u₁ - U x) * (U x - u₂) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgt)
    have hsqrt_1my2 : Real.sqrt (1 - y ^ 2) = Real.sqrt ((u₁ - U x) * (U x - u₂)) / R := by
      rw [show 1 - y ^ 2 = (u₁ - U x) * (U x - u₂) / R ^ 2 by
          dsimp [y]; field_simp [hR.ne']; rw [hu1, hu2]; ring,
        Real.sqrt_div hprod_pos.le, Real.sqrt_sq hR.le]
    have hU'_sq : deriv U x ^ 2 = ((u₁ - U x) * (U x - u₂)) * ((U x - γ) ^ 2 + η ^ 2) := by
      have hfac := quarticQ_sub_eq_prod_of_satisfiesComplexVietaRelations hV (U x)
      linarith [hinv_r x, show -(U x - u₁) * (U x - u₂) * ((U x - γ) ^ 2 + η ^ 2) =
        ((u₁ - U x) * (U x - u₂)) * ((U x - γ) ^ 2 + η ^ 2) by ring]
    have hU'_eq : deriv U x =
        Real.sqrt ((u₁ - U x) * (U x - u₂)) * Real.sqrt ((U x - γ) ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq (deriv_periodicWaveform2_pos_on_Ioo hu hη hx).le, hU'_sq,
        Real.sqrt_mul hprod_pos.le]
    refine harccos'.congr_deriv ?_
    rw [hsqrt_1my2, hU'_eq, show (U x - γ) ^ 2 + η ^ 2 = (2 * γ + R * Real.cos (θ x)) ^ 2 + η ^ 2
      by rw [hUθ]; ring]
    have hsq_pos : 0 < Real.sqrt ((u₁ - U x) * (U x - u₂)) := Real.sqrt_pos.mpr hprod_pos
    field_simp [hR.ne', hsq_pos.ne']
  let H : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..x, f (U s)) - ∫ t in (0 : ℝ)..(θ x), g t
  have hH_cont : ContinuousOn H (Set.Icc 0 Lhalf) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hfU_cont.intervalIntegrable a b) 0).sub
      ((intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0).comp
        (by dsimp [θ]; fun_prop))).continuousOn
  have hH_deriv : ∀ x ∈ Set.Ioo 0 Lhalf, HasDerivAt H 0 x := fun x hx ↦ by
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hfU_cont.intervalIntegrable 0 x)
      (hfU_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hfU_cont.continuousAt
    have hdJ := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (θ x))
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (θ x))) hg_cont.continuousAt
    have hd2 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..(θ y), g t)
        (g (θ x) * Real.sqrt ((2 * γ + R * Real.cos (θ x)) ^ 2 + η ^ 2)) x :=
      hdJ.comp x (hθ_deriv x hx)
    refine (hd1.fun_sub hd2).congr_deriv ?_
    dsimp [g]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne', ← (hbounds x hx).2.2.2.2,
      sub_self]
  have hchg : ∫ x in (0 : ℝ)..Lhalf, f (U x) = ∫ t in (0 : ℝ)..Real.pi, g t := by
    obtain ⟨c₀, _, hc₀⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hLhalf_pos hH_cont hH_deriv
    have hdiv : (H Lhalf - H 0) / (Lhalf - 0) = 0 := hc₀.symm
    rw [sub_zero, div_eq_zero_iff] at hdiv
    have hH_eq := sub_eq_zero.mp (hdiv.resolve_right hLhalf_pos.ne')
    rw [show H 0 = 0 by simp [H, hθ0]] at hH_eq
    dsimp [H] at hH_eq; rw [hθhalf] at hH_eq; linarith
  rw [hchg]
  have hg_rev_cont : Continuous (fun t ↦ g (Real.pi - t)) :=
    hg_cont.comp (continuous_const.sub continuous_id)
  have hsym : ∫ t in (0 : ℝ)..Real.pi, g t =
      ∫ t in (0 : ℝ)..(Real.pi / 2), (g t + g (Real.pi - t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hback : ∫ t in (Real.pi / 2)..Real.pi, g t =
        ∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.pi - t) := by
      have hc := intervalIntegral.integral_comp_sub_left g Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
      exact hc.symm
    rw [hback, ← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_rev_cont.intervalIntegrable 0 (Real.pi / 2))]
  rw [hsym]
  have hsym_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < g t + g (Real.pi - t) := fun t ht ↦ by
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hgt : g (Real.pi - t) =
        f (-γ + R * Real.cos t) / Real.sqrt ((2 * γ - R * Real.cos t) ^ 2 + η ^ 2) := by
      simp only [g, Real.cos_pi_sub, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [hgt]
    exact symIntegrand_pos (γ := γ) hR hη (mul_nonneg hR.le hcos_nn)
      (mul_le_of_le_one_right hR.le (Real.cos_le_one t))
  exact intervalIntegral.integral_pos (by positivity) (hg_cont.add hg_rev_cont).continuousOn
    (fun t ht ↦ (hsym_pos t ⟨ht.1.le, ht.2⟩).le)
    ⟨0, ⟨le_refl 0, by positivity⟩, hsym_pos 0 ⟨le_refl 0, by positivity⟩⟩

/-- **Theorem 2 analytical engine (no circular curve assumption)**: for the complex-conjugate-root
periodic traveling wave $U = \mathrm{periodicWaveform2}(u_1, u_2, \gamma, \eta)$ with $u_2 < u_1$,
$\eta > 0$, and `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`, any subset
$S_+ \subseteq \mathrm{laxSpectrum}(U)$ accumulating at
$\lambda_2 = \frac{u_1 + \gamma}{2} + i \frac{\eta}{2}$ contains a point $\lambda \in S_+$ where
$\mathrm{Im} P(\lambda) \ne 0$ or $0 < \mathrm{Re} P(\lambda)$. -/
theorem exists_unstable_charPolyP_on_laxSpectrum_accumulating_at_lambda2
    {u₁ u₂ γ η c b d : ℝ} (hu : u₂ < u₁) (hη : 0 < η)
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) {S_plus : Set ℂ}
    (hsub : S_plus ⊆ laxSpectrum (periodicWaveform2 u₁ u₂ γ η))
    (hacc : (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I ∈
      closure (S_plus \ {(((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I})) :
    ∃ lam ∈ S_plus,
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re := by
  by_contra hno
  push Not at hno
  set U := periodicWaveform2 u₁ u₂ γ η
  set L := 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
  set lam₂ : ℂ := (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨δ, hδ_pos, hB1_ball, hP_ball, hJ_cont⟩ := exists_ball_lambda2_good hu hη hV
  have hpos : 0 < (floquetIntegral b L U lam₂).im :=
    floquetIntegral_im_pos_at_kamchatnovLambda2 hu hη hV
  have him_cont : ContinuousAt (fun lam ↦ (floquetIntegral b L U lam).im) lam₂ :=
    Complex.continuous_im.continuousAt.comp hJ_cont
  rw [Metric.continuousAt_iff] at him_cont
  obtain ⟨δ', hδ'_pos, hδ'⟩ := him_cont ((floquetIntegral b L U lam₂).im / 2) (by linarith)
  obtain ⟨lam, ⟨hlamS, hlam_ne⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp hacc (min δ δ') (lt_min hδ_pos hδ'_pos)
  have hlam_ball : lam ∈ Metric.ball lam₂ δ := by
    rw [Metric.mem_ball, dist_comm]; exact hdist.trans_le (min_le_left _ _)
  have hP_ne := hP_ball lam hlam_ball hlam_ne
  have hP_lt : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re < 0 :=
    lt_of_le_of_ne (hno lam hlamS).2 fun hre0 ↦ hP_ne (Complex.ext hre0 (hno lam hlamS).1)
  have him0 : (floquetIntegral b L U lam).im = 0 :=
    floquetIntegral_im_eq_zero_of_mem_laxSpectrum (periodicWaveform2_period_pos hη)
      (periodic_periodicWaveform2 hη) (isTravelingProfile2_periodicWaveform2 hη hV)
      (isFirstOrderInvariant_periodicWaveform2 hη hV) (hsub hlamS)
      (hB1_ball lam hlam_ball) (hno lam hlamS).1 hP_lt
  have hclose := hδ' (by rw [dist_comm]; exact hdist.trans_le (min_le_right _ _))
  rw [him0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hclose
  linarith

/-- Counterexample showing why the local perpendicular-crossing Taylor argument in
`MKDVstabilityPerWave.tex` (L650–651) fails without ruling out critical points $P'(\lambda_0) = 0$:
for the genuine complex-root Vieta parameters $(u_1, u_2, \gamma, \eta) = (2, 0, -1, 1)$
($c = 2$, $b = 2$, $d = 0$, $|\lambda_1| = 1$), the smooth conjugation-symmetric hyperbola
$\Gamma(y) = \sqrt{3 y^2 + \tfrac{1}{2}} + i y$ crosses $(0, |\lambda_1|)$ perpendicularly at the
critical point $\lambda_0 = \frac{1}{\sqrt{2}}$ ($P'(\lambda_0) = 0$), yet satisfies
$\mathrm{Im} P(\Gamma(y)) = 0$ and $\mathrm{Re} P(\Gamma(y)) < 0$ for all
$y \in \mathbb{R}$. -/
theorem abstract_curve_through_critical_point_counterexample :
    ∃ (u₁ u₂ γ η c b d : ℝ) (Γ : ℝ → ℂ),
      u₂ < u₁ ∧ 0 < η ∧ SatisfiesComplexVietaRelations u₁ u₂ γ η c b d ∧
      (∀ y : ℝ, starRingEnd ℂ (Γ y) = Γ (-y)) ∧
      0 < (Γ 0).re ∧ (Γ 0).re < |(u₁ + u₂) / 2| ∧ (Γ 0).im = 0 ∧
      HasDerivAt Γ Complex.I 0 ∧
      charPolyP' c d (Γ 0) = 0 ∧
      ∀ y : ℝ,
        (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (Γ y)).im = 0 ∧
          (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (Γ y)).re < 0 := by
  let Γ : ℝ → ℂ := fun y ↦ ((Real.sqrt (3 * y ^ 2 + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
  refine ⟨2, 0, -1, 1, 2, 2, 0, Γ, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesComplexVietaRelations_iff]; norm_num
  · intro y; simp [Γ]
  · simp only [Γ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero]; positivity
  · simp only [Γ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero]
    have hnorm : |(2 + 0 : ℝ) / 2| = 1 := by norm_num
    simpa [hnorm] using (Real.sqrt_lt' zero_lt_one).mpr
      (by norm_num : 3 * (0 : ℝ) ^ 2 + 1 / 2 < 1 ^ 2)
  · simp [Γ]
  · have harg : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 + 1 / 2) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3).fun_add
        (hasDerivAt_const 0 (1 / 2 : ℝ))).congr_deriv (by simp)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (3 * y ^ 2 + 1 / 2)) 0 0 :=
      ((Real.hasDerivAt_sqrt (by norm_num : 3 * (0 : ℝ) ^ 2 + 1 / 2 ≠ 0)).comp 0 harg).congr_deriv
        (by ring)
    have hre : HasDerivAt (fun y : ℝ ↦ ((Real.sqrt (3 * y ^ 2 + 1 / 2) : ℝ) : ℂ)) 0 0 := by
      simpa using hsqrt.ofReal_comp
    have him : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    exact (hre.fun_add him).congr_deriv (by ring)
  · have hΓ0 : Γ 0 = ((Real.sqrt (1 / 2) : ℝ) : ℂ) := by simp [Γ]
    rw [hΓ0, charPolyP'_apply]; norm_cast
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt (1 / 2 : ℝ) ^ 3 = Real.sqrt (1 / 2) * (1 / 2) := by
      rw [pow_succ, hsq]; ring
    have h5 : Real.sqrt (1 / 2 : ℝ) ^ 5 = Real.sqrt (1 / 2) * (1 / 4) := by
      calc Real.sqrt (1 / 2 : ℝ) ^ 5 = Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) ^ 2) ^ 2 := by ring
        _ = Real.sqrt (1 / 2) * (1 / 4) := by rw [hsq]; norm_num
    rw [h3, h5]; ring
  · intro y
    set x : ℝ := Real.sqrt (3 * y ^ 2 + 1 / 2)
    have hx2C : (x : ℂ) ^ 2 = ((3 * y ^ 2 + 1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 3 * y ^ 2 + 1 / 2)
    have hP_eq : charPolyP ((2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((2 : ℝ) : ℂ) (Γ y) =
        ((-4 * (64 * y ^ 4 + 1) * (4 * y ^ 2 + 1) : ℝ) : ℂ) := by
      simp only [charPolyP_apply, Γ]
      change 16 * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 6 -
          8 * ((2 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 4 +
          (((2 : ℝ) : ℂ) ^ 2 + 4 * ((0 : ℝ) : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
          ((2 : ℝ) : ℂ) ^ 2 =
        ((-4 * (64 * y ^ 4 + 1) * (4 * y ^ 2 + 1) : ℝ) : ℂ)
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
        calc (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I ^ 2 := by ring
          _ = -Complex.I := by rw [hI2]; ring
      have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hI2]; norm_num
      have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by
        calc (Complex.I : ℂ) ^ 5 = Complex.I * Complex.I ^ 4 := by ring
          _ = Complex.I := by rw [hI4]; ring
      have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
        calc (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
          _ = -1 := by rw [hI2]; norm_num
      have hx3 : (x : ℂ) ^ 3 = (x : ℂ) * (x : ℂ) ^ 2 := by ring
      have hx4 : (x : ℂ) ^ 4 = ((x : ℂ) ^ 2) ^ 2 := by ring
      have hx5 : (x : ℂ) ^ 5 = (x : ℂ) * ((x : ℂ) ^ 2) ^ 2 := by ring
      have hx6 : (x : ℂ) ^ 6 = ((x : ℂ) ^ 2) ^ 3 := by ring
      push_cast at hx2C ⊢; ring_nf
      rw [hx6, hx5, hx4, hx3, hx2C, hI2, hI3, hI4, hI5, hI6]; ring
    rw [hP_eq]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]

end Papers.arxiv_2501_15621
