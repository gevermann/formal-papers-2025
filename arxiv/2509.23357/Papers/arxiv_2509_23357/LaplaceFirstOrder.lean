module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.GaussianTail

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# First-Order Nonasymptotic Laplace Method

This module formalizes the nonasymptotic first-order Laplace method and its accompanying
statement-discrepancy counterexamples from `arXiv:2509.23357v2` inside
`namespace Papers.«arxiv-2509.23357»`.

## Main declarations

- `laplaceFirstOrderError`, `laplaceFirstOrderError_def`: explicit nonasymptotic first-order
  Laplace error bound $E_1(\sigma)$.
- `laplaceSigmaBar`, `laplaceSigmaBar_def`, `laplaceSigmaBar_pos`, `mem_Ioo_laplaceSigmaBar`:
  explicit positive noise threshold $\bar{\sigma}(\eta, C) > 0$ ensuring $\sigma \in (0, 1)$,
  $\sigma\lvert\log\sigma\rvert \le \eta$, and $C\sigma\lvert\log\sigma\rvert^3 \le \log 2$.
- `laplaceFirstOrder_nonasymptotic`, `laplaceFirstOrder_minEig`, `laplaceFirstOrderError_isBigO`:
  nonasymptotic first-order Laplace approximation theorem, minimum-eigenvalue specialization, and
  $O(\sigma\lvert\log\sigma\rvert^3)$ asymptotic rate as $\sigma \to 0^+$.
- `erratum_laplace_logCube_gt_sqrt`, `erratum_laplace_paperSigmaBar_exceeds_log_two`,
  `erratum_laplaceFirstOrder_neg_f0`, `erratum_laplace_sqrt_lambdaMin`: counterexamples witnessing
  the constant and sign discrepancies in the source formulas for $E_1(\sigma)$ and $\bar{\sigma}$.

## Source correspondence

- Appendix E.1, Theorem 15 (`thm:laplacefirstOrderNonasymptotic`, `eq:asymptoticLaplaceConstant`,
  `eq:asymptoticLaplaceLinearErrorBound`, lines 1371–1483 of `iclr2026_conference_camera.tex` in
  `arXiv:2509.23357v2`): `laplaceFirstOrder_nonasymptotic`, `laplaceFirstOrder_minEig`,
  `laplaceFirstOrderError_isBigO`.

## Formalization notes

In `arXiv:2509.23357v2`, Appendix E.1 Theorem 15 contains three constant/sign discrepancies in the
stated nonasymptotic bound (all leaving the asymptotic order $O(\sigma\lvert\log\sigma\rvert^3)$
unchanged):
1. Equation (`eq:asymptoticLaplaceLinearErrorBound`, line 1477) writes un-absoluted $f(0)$ instead
   of $\lvert f(0)\rvert$, making the right-hand side strictly negative when $f(0) < 0$ for small
   $\sigma$ (`erratum_laplaceFirstOrder_neg_f0`).
2. Lines 1419, 1426, and 1477 write $\lambda_{\min}(\Sigma)$ instead of
   $\sqrt{\lambda_{\min}(\Sigma)}$ under the substitution $u = \Sigma^{1/2} w$
   (`erratum_laplace_sqrt_lambdaMin`).
3. Lines 1375, 1458, and 1470 set $\bar{\sigma} = \min\{\eta^2, (\log 2 / (2C))^2\}$ using the
   claim $\sigma\lvert\log\sigma\rvert^3 \le \sigma^{1/2}$ on $(0, 1)$, which fails for small
   $\sigma$ (`erratum_laplace_logCube_gt_sqrt`, `erratum_laplace_paperSigmaBar_exceeds_log_two`);
   using $\sigma\lvert\log\sigma\rvert^3 \le 64\sigma^{1/4}$ gives the explicit valid threshold
   `laplaceSigmaBar`.
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace
open scoped Topology

noncomputable section

/-! ### 1. First-Order Nonasymptotic Laplace Error Bound and Threshold -/

/-- First-order nonasymptotic Laplace error bound $E_1(\sigma)$:
$\frac{\sqrt{\det\Sigma}}{Z_\sigma}\exp(-\min\{c(\log\sigma)^2, \Delta/\sigma^2\})\|f\|_{L^1(V)} +
\lvert f(0)\rvert(2C\sigma\lvert\log\sigma\rvert^3 +
\mathrm{G}_0(\sqrt{\lambda_{\min}}\min\{r/\sigma, \lvert\log\sigma\rvert\})) +
C\sigma\lvert\log\sigma\rvert(1 + 2C\sigma\lvert\log\sigma\rvert^3)$. -/
def laplaceFirstOrderError (k : ℕ) (detSigma r c Δ C lamMin f0 normF1 σ : ℝ) : ℝ :=
  (Real.sqrt detSigma / gaussianNormConst k σ) *
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1 +
    |f0| * (2 * C * σ * |Real.log σ| ^ 3 +
      gaussianTailG0 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)) +
    C * σ * |Real.log σ| * (1 + 2 * C * σ * |Real.log σ| ^ 3)

/-- Definitional unfolding of `laplaceFirstOrderError`. -/
theorem laplaceFirstOrderError_def (k : ℕ) (detSigma r c Δ C lamMin f0 normF1 σ : ℝ) :
    laplaceFirstOrderError k detSigma r c Δ C lamMin f0 normF1 σ =
      (Real.sqrt detSigma / gaussianNormConst k σ) *
          Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1 +
        |f0| * (2 * C * σ * |Real.log σ| ^ 3 +
          gaussianTailG0 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)) +
        C * σ * |Real.log σ| * (1 + 2 * C * σ * |Real.log σ| ^ 3) := by
  rfl

/-- Explicit noise threshold $\bar{\sigma}(\eta, C) = \min\{\frac{1}{2}, (\frac{\eta}{2})^2,
(\frac{\log 2}{64 C})^4\}$ guaranteeing $\sigma \in (0, 1)$, $\sigma\lvert\log\sigma\rvert \le
\eta$, and $C\sigma\lvert\log\sigma\rvert^3 \le \log 2$ for every $\sigma \in
(0, \bar{\sigma}(\eta, C))$. -/
def laplaceSigmaBar (η C : ℝ) : ℝ :=
  min (1 / 2) (min ((η / 2) ^ 2) ((Real.log 2 / (64 * C)) ^ 4))

/-- Definitional unfolding of `laplaceSigmaBar`. -/
theorem laplaceSigmaBar_def (η C : ℝ) :
    laplaceSigmaBar η C = min (1 / 2) (min ((η / 2) ^ 2) ((Real.log 2 / (64 * C)) ^ 4)) := by
  rfl

/-- For $\eta > 0$ and $C > 0$, `laplaceSigmaBar η C > 0`. -/
theorem laplaceSigmaBar_pos {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    0 < laplaceSigmaBar η C := by
  rw [laplaceSigmaBar_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- Every $\sigma \in (0, \bar{\sigma}(\eta, C))$ satisfies $\sigma \in (0, 1)$,
$\sigma\lvert\log\sigma\rvert \le \eta$, and $C\sigma\lvert\log\sigma\rvert^3 \le \log 2$. -/
theorem mem_Ioo_laplaceSigmaBar {η C σ : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hσ : σ ∈ Ioo 0 (laplaceSigmaBar η C)) :
    σ ∈ Ioo (0 : ℝ) 1 ∧ σ * |Real.log σ| ≤ η ∧ C * σ * |Real.log σ| ^ 3 ≤ Real.log 2 := by
  have hσ1 : σ < 1 := (hσ.2.trans_le (min_le_left _ _)).trans (by norm_num)
  have hη_sq : σ ≤ (η / 2) ^ 2 := hσ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC_pow : σ ≤ (Real.log 2 / (64 * C)) ^ 4 :=
    hσ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨hσ.1, hσ1⟩, ?_, ?_⟩
  · calc σ * |Real.log σ| ≤ 2 * Real.sqrt σ := mul_abs_log_le_two_sqrt hσ.1 hσ1
      _ ≤ 2 * Real.sqrt ((η / 2) ^ 2) := by gcongr
      _ = η := by rw [Real.sqrt_sq (half_pos hη).le]; ring
  · have hlog2 : 0 ≤ Real.log 2 / (64 * C) :=
      div_nonneg (Real.log_nonneg one_le_two) (by positivity)
    have hq : σ ^ (1 / 4 : ℝ) ≤ Real.log 2 / (64 * C) := by
      calc σ ^ (1 / 4 : ℝ) ≤ ((Real.log 2 / (64 * C)) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hσ.1.le hC_pow (by positivity)
        _ = Real.log 2 / (64 * C) := by
            rw [← Real.rpow_natCast (Real.log 2 / (64 * C)), ← Real.rpow_mul hlog2]; norm_num
    calc C * σ * |Real.log σ| ^ 3 = C * (σ * |Real.log σ| ^ 3) := by ring
      _ ≤ C * (64 * σ ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_abs_log_cube_le_rpow_quarter hσ.1 hσ1) hC.le
      _ ≤ C * (64 * (Real.log 2 / (64 * C))) := by gcongr
      _ = Real.log 2 := by field_simp

/-! ### 2. First-Order Nonasymptotic Laplace Approximation Theorem -/

private lemma laplaceFirstOrder_outer_bound {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) {h f : EuclideanSpace ℝ (Fin k) → ℝ} {η c Δ σ : ℝ}
    (hf_int : IntegrableOn f V)
    (hint_V : IntegrableOn (fun z ↦ f z * Real.exp (-(h z - h 0) / σ ^ 2)) V)
    (hc : 0 < c) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, c * ‖z‖ ^ 2 ≤ h z - h 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, Δ ≤ h z - h 0) :
    |∫ z in V \ Metric.ball 0 (σ * |Real.log σ|), f z * Real.exp (-(h z - h 0) / σ ^ 2)| ≤
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * ∫ z in V, ‖f z‖ := by
  set α : ℝ := σ * |Real.log σ|
  have hα_pos : 0 < α := mul_pos hσ.1 (abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne)
  calc |∫ z in V \ Metric.ball 0 α, f z * Real.exp (-(h z - h 0) / σ ^ 2)|
      ≤ ∫ z in V \ Metric.ball 0 α, |f z * Real.exp (-(h z - h 0) / σ ^ 2)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z in V \ Metric.ball 0 α,
          ‖f z‖ * Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) := by
        refine setIntegral_mono_on (hint_V.mono_set sdiff_subset).abs
          ((hf_int.mono_set sdiff_subset).norm.mul_const _)
          (hV_open.measurableSet.diff measurableSet_ball) fun z hz ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hdiv := div_le_div_of_nonneg_right
          (sub_zero_ge_min_of_notMem_ball hc.le hα_pos.le hquad hsep hz) (sq_nonneg σ)
        have hmin_eq : min (c * α ^ 2) Δ / σ ^ 2 = min (c * Real.log σ ^ 2) (Δ / σ ^ 2) := by
          rw [← min_div_div_right (sq_pos_of_pos hσ.1).le]; congr 1
          simp only [α, mul_pow, sq_abs]; field_simp [hσ.1.ne']
        rw [← hmin_eq, neg_div]; exact neg_le_neg hdiv
    _ = Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * ∫ z in V \ Metric.ball 0 α, ‖f z‖ := by
        rw [integral_mul_const, mul_comm]
    _ ≤ Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * ∫ z in V, ‖f z‖ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hf_int.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hz ↦ hz.1))
          (Real.exp_pos _).le

private lemma laplaceFirstOrder_gauss_diff {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {lamMin β ε σ : ℝ}
    (hlamMin : 0 < lamMin) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hlam : ∀ w : EuclideanSpace ℝ (Fin k), lamMin * ‖w‖ ^ 2 ≤ ⟪w, S.toEuclideanLin w⟫)
    (hh_decomp : ∀ w : EuclideanSpace ℝ (Fin k),
      -(h (σ • w) - h 0) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫ + (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)))
    (hexp_chi : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β,
      |Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1| ≤ ε)
    (hint_hscale : IntegrableOn (fun w : EuclideanSpace ℝ (Fin k) ↦
      Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) (Metric.ball 0 β)) :
    let K₁ := Real.sqrt S.det * (2 * Real.pi) ^ (-(k : ℝ) / 2)
    |K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) - 1| ≤
        ε + gaussianTailG0 k (Real.sqrt lamMin * β) ∧
      K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) ≤ 1 + ε := by
  intro K₁
  have hK₁_pos : 0 < K₁ := mul_pos (Real.sqrt_pos.mpr hS.det_pos)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hint_gauss := integrable_exp_neg_half_quad hS
  have hgauss_one : K₁ * (∫ w : EuclideanSpace ℝ (Fin k),
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) = 1 := by
    simpa [K₁, Fintype.card_fin] using gaussian_integral_posDef hS
  have h1 : (∫ w : EuclideanSpace ℝ (Fin k),
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) =
      (∫ w in Metric.ball 0 β, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) +
        ∫ w in (Metric.ball 0 β)ᶜ, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) := by
    rw [← setIntegral_union disjoint_compl_right measurableSet_ball.compl
      hint_gauss.integrableOn hint_gauss.integrableOn, union_compl_self, setIntegral_univ]
  have hpt : ∀ w : EuclideanSpace ℝ (Fin k),
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
          (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1) =
        Real.exp (-(h (σ • w) - h 0) / σ ^ 2) -
          Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) := fun w ↦ by
    rw [hh_decomp w, Real.exp_add]; ring
  have hsub_int : (∫ w in Metric.ball 0 β,
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
        (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1)) =
      (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) -
        ∫ w in Metric.ball 0 β, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) := by
    rw [← integral_sub hint_hscale hint_gauss.integrableOn]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ hpt w
  have hI1 : |K₁ * ∫ w in Metric.ball 0 β,
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
        (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1)| ≤ ε := by
    rw [abs_mul, abs_of_pos hK₁_pos]
    have hint_diff : IntegrableOn (fun w ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
          (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1)) (Metric.ball 0 β) :=
      (hint_hscale.sub hint_gauss.integrableOn).congr_fun
        (fun w _ ↦ (hpt w).symm) measurableSet_ball
    calc K₁ * |∫ w in Metric.ball 0 β,
          Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
            (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1)|
        ≤ K₁ * ∫ w in Metric.ball 0 β,
            Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) * ε := by
          refine mul_le_mul_of_nonneg_left (MeasureTheory.abs_integral_le_integral_abs.trans
            (setIntegral_mono_on hint_diff.abs (hint_gauss.integrableOn.mul_const _)
              measurableSet_ball fun w hw ↦ ?_)) hK₁_pos.le
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hexp_chi w hw) (Real.exp_pos _).le
      _ ≤ K₁ * ((∫ w, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) * ε) := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (setIntegral_le_integral (s := Metric.ball 0 β) hint_gauss
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) hε) hK₁_pos.le
      _ = ε := by rw [← mul_assoc, hgauss_one, one_mul]
  have hI2 : |K₁ * ∫ w in (Metric.ball 0 β)ᶜ,
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)| ≤
      gaussianTailG0 k (Real.sqrt lamMin * β) := by
    have hchg := setIntegral_posDef_sqrt hS (Metric.ball 0 β)ᶜ (fun _ ↦ 1)
    simp only [one_mul] at hchg
    have hnn : 0 ≤ ∫ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β)ᶜ,
        Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) :=
      setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg (mul_nonneg hK₁_pos.le hnn),
      show K₁ * ∫ w in (Metric.ball 0 β)ᶜ, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) =
        (2 * Real.pi) ^ (-(k : ℝ) / 2) *
          (Real.sqrt S.det * ∫ w in (Metric.ball 0 β)ᶜ,
            Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) by simp only [K₁]; ring,
      hchg, gaussianTailG0_def]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (integrable_exp_neg_norm_sq_div_two (ι := Fin k)).integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hu ↦
        image_compl_ball_subset_of_le_inner hS hlamMin hβ hlam _ hu))
      (Real.rpow_nonneg (by positivity) _)
  refine ⟨?_, ?_⟩
  · have hid : K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) - 1 =
        K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) *
          (Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1)) -
        K₁ * ∫ w in (Metric.ball 0 β)ᶜ, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) := by
      rw [hsub_int]
      have h1K : K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) +
          K₁ * (∫ w in (Metric.ball 0 β)ᶜ, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) =
          1 := by rw [← mul_add, ← h1, hgauss_one]
      linarith
    rw [hid]; exact (abs_sub _ _).trans (add_le_add hI1 hI2)
  · calc K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2))
        ≤ K₁ * (∫ w in Metric.ball 0 β,
            Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫) * (1 + ε)) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_hscale
            (hint_gauss.integrableOn.mul_const _) measurableSet_ball fun w hw ↦ ?_) hK₁_pos.le
          rw [hh_decomp w, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hexp_chi w hw)).2])
            (Real.exp_pos _).le
      _ ≤ K₁ * ((∫ w, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) * (1 + ε)) := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (setIntegral_le_integral (s := Metric.ball 0 β) hint_gauss
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)) (by linarith)) hK₁_pos.le
      _ = 1 + ε := by rw [← mul_assoc, hgauss_one, one_mul]

/-- Nonasymptotic first-order Laplace method estimate: for $h \in C^3(V)$ with $\nabla h(0) = 0$
and $f \in C^1(V) \cap L^1(V)$ on an open neighborhood $V \supseteq B_r(0) \subseteq \mathbb{R}^k$
satisfying first-order and third-order remainder bounds and quadratic growth on $B_\eta(0)$ and
minimum separation outside $B_\eta(0)$, every $\sigma \in (0, 1)$ with
$\sigma\lvert\log\sigma\rvert \le \eta$ and $C\sigma\lvert\log\sigma\rvert^3 \le \log 2$ satisfies
$\lvert e^{h(0)/\sigma^2}\frac{\sqrt{\det\Sigma}}{Z_\sigma}\int_V f(z)e^{-h(z)/\sigma^2}
\,\mathrm{d}z - f(0)\rvert \le E_1(\sigma)$. -/
theorem laplaceFirstOrder_nonasymptotic {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r ⊆ V)
    {h f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : ContDiffOn ℝ 3 h V) (hf : ContDiffOn ℝ 1 f V) (hf_int : IntegrableOn f V)
    (hgrad : ∇ h 0 = 0)
    {η C c Δ lamMin : ℝ} (hη : 0 < η) (hηr : η ≤ r)
    (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin)
    (hlam : ∀ w : EuclideanSpace ℝ (Fin k),
      lamMin * ‖w‖ ^ 2 ≤ ⟪w, (hessianMatrix h 0).toEuclideanLin w⟫)
    (hrem_f : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder f z| ≤ C * ‖z‖)
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, c * ‖z‖ ^ 2 ≤ h z - h 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, Δ ≤ h z - h 0)
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hσα : σ * |Real.log σ| ≤ η)
    (hσC : C * σ * |Real.log σ| ^ 3 ≤ Real.log 2) :
    |Real.exp (h 0 / σ ^ 2) *
        (Real.sqrt (hessianMatrix h 0).det / gaussianNormConst k σ) *
        (∫ z in V, f z * Real.exp (-h z / σ ^ 2)) - f 0| ≤
      laplaceFirstOrderError k (hessianMatrix h 0).det r c Δ C lamMin (f 0)
        (∫ z in V, ‖f z‖) σ := by
  set S := hessianMatrix h 0
  have hh2 : ContDiffAt ℝ 2 h 0 :=
    (hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt
      (hV_open.mem_nhds (hball_sub (Metric.mem_ball_self hr)))
  have hS : S.PosDef :=
    (posDef_hessianMatrix_of_quadraticGrowth hh2 hgrad hη hC.le hc hrem_h hquad).2
  set β : ℝ := |Real.log σ|
  set α : ℝ := σ * β
  have hβ_pos : 0 < β := abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne
  have hmin_r : min (r / σ) β = β :=
    min_eq_right ((le_div_iff₀ hσ.1).mpr (by linarith [hσα.trans hηr]))
  have hB_sub_V : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) α ⊆ V :=
    (Metric.ball_subset_ball (hσα.trans hηr)).trans hball_sub
  have hpull : Real.exp (h 0 / σ ^ 2) * (∫ z in V, f z * Real.exp (-h z / σ ^ 2)) =
      ∫ z in V, f z * Real.exp (-(h z - h 0) / σ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hV_open.measurableSet fun z _ ↦ by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_V : IntegrableOn (fun z ↦ f z * Real.exp (-(h z - h 0) / σ ^ 2)) V := by
    have hh_cont : ContinuousOn (fun z ↦ Real.exp (-(h z - h 0) / σ ^ 2)) V :=
      Real.continuous_exp.comp_continuousOn
        (((hh.continuousOn.sub continuousOn_const).neg).div_const (σ ^ 2))
    refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
      (hh_cont.aestronglyMeasurable hV_open.measurableSet))
      (ae_restrict_of_forall_mem hV_open.measurableSet fun z hz ↦ ?_)
    have hnn : 0 ≤ h z - h 0 := by
      by_cases hzη : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η
      · exact (by positivity : 0 ≤ c * ‖z‖ ^ 2).trans (hquad z hzη)
      · exact hΔ.le.trans (hsep z ⟨hz, hzη⟩)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg (f z))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) (sq_nonneg σ)))
  have hsplit_int : (∫ z in V, f z * Real.exp (-(h z - h 0) / σ ^ 2)) =
      (∫ z in V \ Metric.ball 0 α, f z * Real.exp (-(h z - h 0) / σ ^ 2)) +
        ∫ z in Metric.ball 0 α, f z * Real.exp (-(h z - h 0) / σ ^ 2) := by
    conv_lhs => rw [(sdiff_union_of_subset hB_sub_V).symm]
    exact setIntegral_union disjoint_sdiff_left measurableSet_ball
      (hint_V.mono_set sdiff_subset) (hint_V.mono_set hB_sub_V)
  have houter := laplaceFirstOrder_outer_bound hV_open hf_int hint_V hc hσ hquad hsep
  set K₁ : ℝ := Real.sqrt S.det * (2 * Real.pi) ^ (-(k : ℝ) / 2)
  have hK₁_pos : 0 < K₁ := mul_pos (Real.sqrt_pos.mpr hS.det_pos)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hZ_scale : Real.sqrt S.det / gaussianNormConst k σ = K₁ * (σ ^ k)⁻¹ := by
    rw [gaussianNormConst_eq_pow_mul k hσ.1]
    have hinv : ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity)]; congr 1; ring
    calc Real.sqrt S.det / (σ ^ k * (2 * Real.pi) ^ ((k : ℝ) / 2))
        = Real.sqrt S.det * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (σ ^ k)⁻¹ := by ring
      _ = K₁ * (σ ^ k)⁻¹ := by rw [hinv]
  have hball_smul : σ • Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β = Metric.ball 0 α := by
    rw [smul_ball hσ.1.ne', smul_zero, Real.norm_of_nonneg hσ.1.le]
  have hsmul_int : ∀ g : EuclideanSpace ℝ (Fin k) → ℝ,
      (σ ^ k)⁻¹ * (∫ z in Metric.ball 0 α, g z) = ∫ w in Metric.ball 0 β, g (σ • w) := fun g ↦ by
    have h0 := Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin k)))) g (Metric.ball 0 β) hσ.1
    rw [finrank_euclideanSpace_fin, hball_smul, smul_eq_mul] at h0; exact h0.symm
  have hh_decomp : ∀ w : EuclideanSpace ℝ (Fin k),
      -(h (σ • w) - h 0) / σ ^ 2 =
        -(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫ + (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) := by
    intro w
    have hexp := laplaceSecondRemainder_eq_inner_gradient h (σ • w)
    rw [hgrad, inner_zero_left, sub_zero, ← inner_hessianMatrix_toEuclideanLin] at hexp
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hexp
    have hnum : -(h (σ • w) - h 0) =
        -(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫ * σ ^ 2 - laplaceSecondRemainder h (σ • w) := by
      change laplaceSecondRemainder h (σ • w) =
        h (σ • w) - h 0 - 1 / 2 * (σ * (σ * ⟪w, S.toEuclideanLin w⟫)) at hexp; linarith
    rw [hnum, sub_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hσ.1).ne', sub_eq_add_neg]
  have hsw_η : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β,
      σ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η := fun w hw ↦ by
    have hw_norm : ‖w‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hσ.1.le]
    exact (mul_lt_mul_of_pos_left hw_norm hσ.1).trans_le hσα
  have hexp_chi_le : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β,
      |Real.exp (-(laplaceSecondRemainder h (σ • w) / σ ^ 2)) - 1| ≤ 2 * C * σ * β ^ 3 := by
    intro w hw
    have hw_norm : ‖w‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hr1 := hrem_h (σ • w) (hsw_η w hw)
    rw [norm_smul, Real.norm_of_nonneg hσ.1.le, mul_pow] at hr1
    have h1 : |laplaceSecondRemainder h (σ • w) / σ ^ 2| ≤ C * σ * β ^ 3 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσ.1), div_le_iff₀ (sq_pos_of_pos hσ.1)]
      calc |laplaceSecondRemainder h (σ • w)| ≤ C * (σ ^ 3 * ‖w‖ ^ 3) := hr1
        _ ≤ C * (σ ^ 3 * β ^ 3) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm.le 3)
                (pow_nonneg hσ.1.le 3)) hC.le
        _ = C * σ * β ^ 3 * σ ^ 2 := by ring
    exact (abs_exp_neg_sub_one_le_two_mul (h1.trans hσC)).trans (by linarith)
  have hzeta_le : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β,
      |laplaceFirstRemainder f (σ • w)| ≤ C * σ * β := fun w hw ↦ by
    have hw_norm : ‖w‖ < β := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hr1 := hrem_f (σ • w) (hsw_η w hw)
    rw [norm_smul, Real.norm_of_nonneg hσ.1.le] at hr1
    exact hr1.trans (by
      calc C * (σ * ‖w‖) ≤ C * (σ * β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_norm.le hσ.1.le) hC.le
        _ = C * σ * β := by ring)
  have h2C_nn : 0 ≤ 2 * C * σ * β ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC.le) hσ.1.le) (pow_nonneg hβ_pos.le 3)
  have hC_nn : 0 ≤ C * σ * β := mul_nonneg (mul_nonneg hC.le hσ.1.le) hβ_pos.le
  have hsw_V : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) β, σ • w ∈ V := fun w hw ↦ by
    rw [← hball_smul] at hB_sub_V; exact hB_sub_V ⟨w, hw, rfl⟩
  have hint_hscale : IntegrableOn (fun w : EuclideanSpace ℝ (Fin k) ↦
      Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) (Metric.ball 0 β) := by
    have hcont : ContinuousOn (fun w ↦ Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) (Metric.ball 0 β) :=
      Real.continuous_exp.comp_continuousOn
        (((hh.continuousOn.comp (continuous_const_smul σ).continuousOn hsw_V).sub
          continuousOn_const).neg.div_const (σ ^ 2))
    refine ((integrable_exp_neg_half_quad hS).const_mul (1 + 2 * C * σ * β ^ 3)).integrableOn.mono'
      (hcont.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hh_decomp w, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hexp_chi_le w hw)).2])
      (Real.exp_pos _).le
  have hint_fscale : IntegrableOn (fun w : EuclideanSpace ℝ (Fin k) ↦
      laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2))
      (Metric.ball 0 β) := by
    have hcont : ContinuousOn (fun w ↦ laplaceFirstRemainder f (σ • w)) (Metric.ball 0 β) := by
      simp_rw [laplaceFirstRemainder_def]
      exact (hf.continuousOn.comp (continuous_const_smul σ).continuousOn hsw_V).sub
        continuousOn_const
    refine (hint_hscale.const_mul (C * σ * β)).mono'
      ((hcont.aestronglyMeasurable measurableSet_ball).mul hint_hscale.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hzeta_le w hw) (Real.exp_pos _).le
  obtain ⟨hI_diff, hmass⟩ := laplaceFirstOrder_gauss_diff hS hlamMin hβ_pos h2C_nn hlam
    hh_decomp hexp_chi_le hint_hscale
  have hJ_bound : |K₁ * ∫ w in Metric.ball 0 β,
      laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2)| ≤
      C * σ * β * (1 + 2 * C * σ * β ^ 3) := by
    rw [abs_mul, abs_of_pos hK₁_pos]
    calc K₁ * |∫ w in Metric.ball 0 β,
          laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2)|
        ≤ K₁ * ∫ w in Metric.ball 0 β,
            (C * σ * β) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (MeasureTheory.abs_integral_le_integral_abs.trans
            (setIntegral_mono_on hint_fscale.abs (hint_hscale.const_mul _) measurableSet_ball
              fun w hw ↦ ?_)) hK₁_pos.le
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hzeta_le w hw) (Real.exp_pos _).le
      _ = (C * σ * β) * (K₁ * ∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) := by
          rw [integral_const_mul]; ring
      _ ≤ (C * σ * β) * (1 + 2 * C * σ * β ^ 3) := mul_le_mul_of_nonneg_left hmass hC_nn
  have hinner_eq : K₁ * (σ ^ k)⁻¹ *
        (∫ z in Metric.ball 0 α, f z * Real.exp (-(h z - h 0) / σ ^ 2)) =
      f 0 * (K₁ * ∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) +
        K₁ * ∫ w in Metric.ball 0 β,
          laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2) := by
    rw [mul_assoc, hsmul_int, show (∫ w in Metric.ball 0 β,
        f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) =
      ∫ w in Metric.ball 0 β, (f 0 * Real.exp (-(h (σ • w) - h 0) / σ ^ 2) +
        laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) from
      setIntegral_congr_fun measurableSet_ball fun w _ ↦ by
        rw [laplaceFirstRemainder_def]; ring,
      integral_add (hint_hscale.const_mul (f 0)) hint_fscale, integral_const_mul]
    ring
  have htotal : Real.exp (h 0 / σ ^ 2) * (Real.sqrt S.det / gaussianNormConst k σ) *
        (∫ z in V, f z * Real.exp (-h z / σ ^ 2)) - f 0 =
      (Real.sqrt S.det / gaussianNormConst k σ) *
          (∫ z in V \ Metric.ball 0 α, f z * Real.exp (-(h z - h 0) / σ ^ 2)) +
        f 0 * (K₁ * (∫ w in Metric.ball 0 β, Real.exp (-(h (σ • w) - h 0) / σ ^ 2)) - 1) +
        K₁ * ∫ w in Metric.ball 0 β,
          laplaceFirstRemainder f (σ • w) * Real.exp (-(h (σ • w) - h 0) / σ ^ 2) := by
    rw [show Real.exp (h 0 / σ ^ 2) * (Real.sqrt S.det / gaussianNormConst k σ) *
          (∫ z in V, f z * Real.exp (-h z / σ ^ 2)) =
        (Real.sqrt S.det / gaussianNormConst k σ) *
          (Real.exp (h 0 / σ ^ 2) * ∫ z in V, f z * Real.exp (-h z / σ ^ 2)) by ring,
      hpull, hsplit_int, mul_add]
    conv_lhs => arg 1; arg 2; rw [hZ_scale, hinner_eq]
    ring
  rw [htotal, laplaceFirstOrderError_def, hmin_r]
  have hZ_nn : 0 ≤ Real.sqrt S.det / gaussianNormConst k σ :=
    div_nonneg (Real.sqrt_nonneg _) (gaussianNormConst_pos k hσ.1.ne').le
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
  rw [abs_mul, abs_of_nonneg hZ_nn, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left houter hZ_nn
  have h2 := mul_le_mul_of_nonneg_left hI_diff (abs_nonneg (f 0))
  linarith

/-- Specialization of `laplaceFirstOrder_nonasymptotic` to $\sigma \in (0, \bar{\sigma}(\eta, C))$
and $\lambda_{\min} = \mathrm{minEigenvalue}(\nabla^2 h(0))$ in dimension $k \ge 1$. -/
theorem laplaceFirstOrder_minEig {k : ℕ} (hk : 1 ≤ k) {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r ⊆ V)
    {h f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : ContDiffOn ℝ 3 h V) (hf : ContDiffOn ℝ 1 f V) (hf_int : IntegrableOn f V)
    (hgrad : ∇ h 0 = 0)
    {η C c Δ : ℝ} (hη : 0 < η) (hηr : η ≤ r)
    (hC : 0 < C) (hc : 0 < c) (hΔ : 0 < Δ)
    (hrem_f : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceFirstRemainder f z| ≤ C * ‖z‖)
    (hrem_h : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, c * ‖z‖ ^ 2 ≤ h z - h 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, Δ ≤ h z - h 0)
    {σ : ℝ} (hσ : σ ∈ Ioo 0 (laplaceSigmaBar η C)) :
    have hh2 : ContDiffAt ℝ 2 h 0 :=
      (hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt
        (hV_open.mem_nhds (hball_sub (Metric.mem_ball_self hr)))
    |Real.exp (h 0 / σ ^ 2) *
        (Real.sqrt (hessianMatrix h 0).det / gaussianNormConst k σ) *
        (∫ z in V, f z * Real.exp (-h z / σ ^ 2)) - f 0| ≤
      laplaceFirstOrderError k (hessianMatrix h 0).det r c Δ C
        (minEigenvalue hk (isHermitian_hessianMatrix hh2)) (f 0) (∫ z in V, ‖f z‖) σ := by
  intro hh2
  have hS := (posDef_hessianMatrix_of_quadraticGrowth hh2 hgrad hη hC.le hc hrem_h hquad).2
  obtain ⟨hσ01, hσα, hσC⟩ := mem_Ioo_laplaceSigmaBar hη hC hσ
  exact laplaceFirstOrder_nonasymptotic hV_open hr hball_sub hh hf hf_int hgrad hη hηr hC hc hΔ
    (minEigenvalue_pos_of_posDef hk hS)
    (minEigenvalue_mul_norm_sq_le hk (isHermitian_hessianMatrix hh2))
    hrem_f hrem_h hquad hsep hσ01 hσα hσC

/-- Asymptotic order $E_1(\sigma) = O(\sigma\lvert\log\sigma\rvert^3)$ as $\sigma \to 0^+$. -/
theorem laplaceFirstOrderError_isBigO (k : ℕ) (detSigma r c Δ C lamMin f0 normF1 : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hΔ : 0 < Δ) (hlamMin : 0 < lamMin) :
    laplaceFirstOrderError k detSigma r c Δ C lamMin f0 normF1 =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  have h1 : (fun σ : ℝ ↦ (Real.sqrt detSigma / gaussianNormConst k σ) *
      Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * normF1) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine ((inv_pow_mul_exp_neg_min_isBigO k hc hΔ).const_mul_left
      (Real.sqrt detSigma * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * normF1)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [gaussianNormConst_eq_pow_mul k (mem_Ioi.mp hσ)]; ring
  have h2a : (fun σ : ℝ ↦ 2 * C * σ * |Real.log σ| ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    simpa [mul_assoc] using
      (Asymptotics.isBigO_refl (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) (𝓝[>] 0)).const_mul_left (2 * C)
  have hsub1 : (fun σ : ℝ ↦ σ ^ 1) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
    have hlog : Real.log σ < -1 := by simpa using Real.log_lt_log hσ.1 hσ.2
    rw [pow_one, Real.norm_of_nonneg hσ.1.le,
      Real.norm_of_nonneg (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)), one_mul]
    exact le_mul_of_one_le_right hσ.1.le
      (by rw [abs_of_neg (by linarith)]; exact one_le_pow₀ (by linarith))
  have h2b : (fun σ : ℝ ↦ gaussianTailG0 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|))
      =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine ((gaussianTailG0_mul_abs_log_isBigO k (Real.sqrt_pos.mpr hlamMin) 1).trans hsub1).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (sq_pos_of_pos (half_pos hr)))] with σ hσ
    have hσ1 : σ < 1 := (hσ.2.trans_le (min_le_left _ _)).trans (by norm_num)
    have hle : σ * |Real.log σ| ≤ r := (mul_abs_log_le_two_sqrt hσ.1 hσ1).trans
      (by calc 2 * Real.sqrt σ ≤ 2 * Real.sqrt ((r / 2) ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hσ.2.le.trans (min_le_right _ _)))
                  zero_le_two
            _ = r := by rw [Real.sqrt_sq (half_pos hr).le]; ring)
    rw [min_eq_right ((le_div_iff₀ hσ.1).mpr (by linarith))]
  have h3 : (fun σ : ℝ ↦ C * σ * |Real.log σ| * (1 + 2 * C * σ * |Real.log σ| ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (|C| * (1 + 2 * |C| * 64)) ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
    have hσ1 : σ < 1 := hσ.2.trans_le (by simp)
    have hlog : Real.log σ < -1 := by simpa using Real.log_lt_log hσ.1 hσ.2
    have habs1 : 1 ≤ |Real.log σ| := by rw [abs_of_neg (by linarith)]; linarith
    have habs_le : |Real.log σ| ≤ |Real.log σ| ^ 3 := by nlinarith [sq_nonneg |Real.log σ|]
    have hcube64 : σ * |Real.log σ| ^ 3 ≤ 64 :=
      (mul_abs_log_cube_le_rpow_quarter hσ.1 hσ1).trans
        (by linarith [Real.rpow_le_one hσ.1.le hσ1.le (by positivity : (0 : ℝ) ≤ 1 / 4)])
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))]
    have htri : |1 + 2 * C * σ * |Real.log σ| ^ 3| ≤ 1 + 2 * |C| * 64 := by
      calc |1 + 2 * C * σ * |Real.log σ| ^ 3|
          = |1 + (2 * C) * (σ * |Real.log σ| ^ 3)| := by ring_nf
        _ ≤ |1| + |(2 * C) * (σ * |Real.log σ| ^ 3)| := abs_add_le _ _
        _ = 1 + 2 * |C| * (σ * |Real.log σ| ^ 3) := by
            rw [abs_one, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              abs_of_nonneg (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))]
        _ ≤ 1 + 2 * |C| * 64 := by gcongr
    have hprod_nn : 0 ≤ |C| * (σ * |Real.log σ| ^ 3) :=
      mul_nonneg (abs_nonneg C) (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
    calc |C * σ * |Real.log σ| * (1 + 2 * C * σ * |Real.log σ| ^ 3)|
        = |C| * (σ * |Real.log σ|) * |1 + 2 * C * σ * |Real.log σ| ^ 3| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hσ.1, abs_abs]; ring
      _ ≤ |C| * (σ * |Real.log σ| ^ 3) * (1 + 2 * |C| * 64) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_le hσ.1.le)
            (abs_nonneg C)) htri (abs_nonneg _) hprod_nn
      _ = |C| * (1 + 2 * |C| * 64) * (σ * |Real.log σ| ^ 3) := by ring
  exact ((h1.add ((h2a.add h2b).const_mul_left |f0|)).add h3).congr'
    (Eventually.of_forall fun σ ↦ (laplaceFirstOrderError_def ..).symm) EventuallyEq.rfl

/-! ### 3. Source Discrepancy Witnesses -/

/-- Counterexample to the inequality $\sigma\lvert\log\sigma\rvert^3 \le \sqrt{\sigma}$ on $(0, 1)$
used in the source derivation of $\bar{\sigma}$: at $\sigma = e^{-6} \in (0, 1)$,
$\sigma\lvert\log\sigma\rvert^3 = 216 e^{-6} > e^{-3} = \sqrt{\sigma}$. -/
theorem erratum_laplace_logCube_gt_sqrt :
    ∃ σ ∈ Ioo (0 : ℝ) 1, Real.sqrt σ < σ * |Real.log σ| ^ 3 := by
  refine ⟨Real.exp (-6), ⟨Real.exp_pos _, by simp⟩, ?_⟩
  rw [Real.log_exp, show |(-6 : ℝ)| = 6 by norm_num]
  have hsqrt : Real.sqrt (Real.exp (-6)) = Real.exp (-3) := by
    rw [show Real.exp (-6) = (Real.exp (-3)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; norm_num, Real.sqrt_sq (Real.exp_pos _).le]
  have he3 : Real.exp 3 < 27 := by
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
    simpa [show (3 : ℝ) ^ 3 = 27 by norm_num] using
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
  rw [hsqrt, show Real.exp (-3) = Real.exp 3 * Real.exp (-6) by rw [← Real.exp_add]; norm_num]
  nlinarith [Real.exp_pos (-6)]

/-- Counterexample showing that at $\eta = 1, C = 1$, $\sigma = e^{-4}$ lies strictly inside the
source interval $(0, \min\{\eta^2, (\log 2 / (2C))^2\})$ while violating the required condition
$C\sigma\lvert\log\sigma\rvert^3 \le \log 2$. -/
theorem erratum_laplace_paperSigmaBar_exceeds_log_two :
    let η : ℝ := 1
    let C : ℝ := 1
    let σBarPaper : ℝ := min (η ^ 2) ((Real.log 2 / (2 * C)) ^ 2)
    ∃ σ ∈ Ioo 0 σBarPaper, Real.log 2 < C * σ * |Real.log σ| ^ 3 := by
  refine ⟨Real.exp (-4), ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · have he4 : (16 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
      simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using
        pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by norm_num : 4 ≠ 0)
    have hexp_m4 : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he4
    exact lt_min (hexp_m4.trans (by norm_num))
      (hexp_m4.trans (by nlinarith [Real.log_two_gt_d9]))
  · rw [Real.log_exp, show |(-4 : ℝ)| = 4 by norm_num]
    have he4 : Real.exp 4 < 81 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
      simpa [show (3 : ℝ) ^ 4 = 81 by norm_num] using
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    have hexp_m4 : 1 / 81 < Real.exp (-4) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 4) he4
    nlinarith [Real.log_two_lt_d9]

/-- Counterexample on genuine smooth functions ($k = 1$, $V = B_2(0)$, $r = 1$, $\eta = 1$,
$h(z) = \frac{1}{2}\|z\|^2$, $f(z) = -1$, $C = 1$, $c = \frac{1}{2}$, $\Delta = \frac{1}{2}$)
satisfying every hypothesis of the first-order Laplace theorem, where the source formula writing
un-absoluted $f(0)$ instead of $\lvert f(0)\rvert$ evaluates to a strictly negative number at
$\sigma = e^{-10} \in (0, \min\{\eta^2, (\log 2 / (2C))^2\})$. -/
theorem erratum_laplaceFirstOrder_neg_f0 :
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ -1
    let r : ℝ := 1
    let η : ℝ := 1
    let C : ℝ := 1
    let c : ℝ := 1 / 2
    let Δ : ℝ := 1 / 2
    let σ : ℝ := Real.exp (-10)
    let E1Paper : ℝ :=
      (Real.sqrt (hessianMatrix h 0).det / gaussianNormConst 1 σ) *
          Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) * (∫ z in V, ‖f z‖) +
        f 0 * (2 * C * σ * |Real.log σ| ^ 3 +
          gaussianTailG0 1 (1 * min (r / σ) |Real.log σ|)) +
        C * σ * |Real.log σ| * (1 + 2 * C * σ * |Real.log σ| ^ 3)
    IsOpen V ∧ Metric.ball 0 r ⊆ V ∧ (V \ Metric.ball 0 η).Nonempty ∧
      ContDiffOn ℝ 3 h V ∧ ContDiffOn ℝ 1 f V ∧ IntegrableOn f V ∧ ∇ h 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 η, |laplaceFirstRemainder f z| ≤ C * ‖z‖) ∧
      (∀ z ∈ Metric.ball 0 η, |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3) ∧
      (∀ z ∈ Metric.ball 0 η, c * ‖z‖ ^ 2 ≤ h z - h 0) ∧
      (∀ z ∈ V \ Metric.ball 0 η, Δ ≤ h z - h 0) ∧
      σ ∈ Ioo 0 (min (η ^ 2) ((Real.log 2 / (2 * C)) ^ 2)) ∧
      E1Paper < 0 := by
  intro V h f r η C c Δ σ E1Paper
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hne : (V \ Metric.ball 0 η).Nonempty :=
    ⟨(3 / 2 : ℝ) • EuclideanSpace.single 0 1,
      by simp [V, Metric.mem_ball, dist_zero_right, norm_smul, he0_norm]; norm_num,
      by simp [η, Metric.mem_ball, dist_zero_right, norm_smul, he0_norm]; norm_num⟩
  have hvol_V : volume.real V = 4 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, pow_one, Nat.cast_one]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two, ENNReal.toReal_ofReal (by positivity)]
    field_simp; ring
  have hf_int : IntegrableOn f V := by
    refine integrableOn_const ?_
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, pow_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hgrad0 : ∇ h 0 = 0 := by
    simpa [h] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 1 0 0
  have hfderiv_h : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ h x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x := fun x ↦ by
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 1 0 x
    simpa [h, one_smul] using (hasGradientAt_iff_hasFDerivAt.mp hg).fderiv
  have hfderiv2_h : fderiv ℝ (fderiv ℝ h) 0 =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap := by
    rw [funext hfderiv_h]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap.fderiv
  have hdet1 : (hessianMatrix h 0).det = 1 := by
    have : hessianMatrix h 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [hessianMatrix_def, hfderiv2_h, he0_norm]
    rw [this, Matrix.det_one]
  have hm10 : σ < 1 / 1024 := by
    have he10 : (1024 : ℝ) < Real.exp 10 := by
      rw [show Real.exp 10 = (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
      simpa [show (2 : ℝ) ^ 10 = 1024 by norm_num] using
        pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by norm_num : 10 ≠ 0)
    simp only [σ, Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he10
  have hE1_neg : E1Paper < 0 := by
    simp only [E1Paper, hdet1, Real.sqrt_one]
    have hint_norm : (∫ z in V, ‖f z‖) = 4 := by simp [f, hvol_V]
    have hZ : gaussianNormConst 1 σ = σ * Real.sqrt (2 * Real.pi) := by
      rw [gaussianNormConst_eq_pow_mul 1 (Real.exp_pos (-10)), pow_one, Nat.cast_one,
        ← Real.sqrt_eq_rpow]
    have hlogσ : Real.log σ = -10 := by simp [σ]
    have hmin_exp : min (c * Real.log σ ^ 2) (Δ / σ ^ 2) = 50 := by
      rw [hlogσ]
      have h3 : 1 / σ ^ 2 = Real.exp 20 := by
        simp only [σ, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; norm_num
      have h2 : (100 : ℝ) ≤ Real.exp 20 := by
        rw [show Real.exp 20 = (Real.exp 10) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; norm_num]
        nlinarith [Real.add_one_le_exp 10]
      have hle_div : c * (-10 : ℝ) ^ 2 ≤ Δ / σ ^ 2 := by
        rw [show Δ / σ ^ 2 = Δ * (1 / σ ^ 2) by ring, h3]
        simp only [c, Δ]; linarith
      rw [min_eq_left hle_div]; simp only [c]; norm_num
    have ht1 : (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-50) * 4 ≤ 4 * σ := by
      have hdiv : 1 / (σ * Real.sqrt (2 * Real.pi)) ≤ 1 / σ :=
        one_div_le_one_div_of_le (Real.exp_pos (-10))
          (le_mul_of_one_le_right (Real.exp_pos (-10)).le
            ((Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [Real.two_le_pi])))
      have hexp40 : (1 / σ) * Real.exp (-50) = Real.exp (-40) := by
        simp only [σ, one_div, ← Real.exp_neg, ← Real.exp_add]; norm_num
      calc (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-50) * 4
          ≤ (1 / σ) * Real.exp (-50) * 4 := by gcongr
        _ = Real.exp (-40) * 4 := by rw [hexp40]
        _ ≤ σ * 4 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
        _ = 4 * σ := mul_comm _ _
    have hg0_nn := gaussianTailG0_nonneg 1 (1 * min (r / σ) |Real.log σ|)
    have hσ_pos : 0 < σ := Real.exp_pos (-10)
    rw [hZ, hmin_exp, hint_norm]
    have habs10 : |Real.log σ| = 10 := by rw [hlogσ]; norm_num
    simp only [f, C, habs10] at *; nlinarith
  refine ⟨Metric.isOpen_ball, Metric.ball_subset_ball (by norm_num), hne,
    (contDiff_const.mul (contDiff_norm_sq ℝ (n := 3))).contDiffOn, contDiff_const.contDiffOn,
    hf_int, hgrad0, ?_, ?_, ?_, ?_,
    ⟨Real.exp_pos _, lt_min (hm10.trans (by norm_num [η]))
      (hm10.trans (by nlinarith [Real.log_two_gt_d9, show C = 1 from rfl]))⟩, hE1_neg⟩
  · intro z _; simp [laplaceFirstRemainder_def, f, C]
  · intro z _
    have : laplaceSecondRemainder h z = 0 := by
      rw [laplaceSecondRemainder_def, hfderiv_h 0, hfderiv2_h]; simp [h]
    rw [this, abs_zero]; simp only [C]; positivity
  · intro z _; simp [h, c]
  · intro z hz
    have h1 : 1 ≤ ‖z‖ := by simpa [η, Metric.mem_ball, dist_zero_right] using hz.2
    have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    simp only [h, Δ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]; linarith

/-- Counterexample to the inclusion $\Sigma^{1/2}(\mathbb{R}^k \setminus B_R(0)) \subseteq
\mathbb{R}^k \setminus B_{\lambda_{\min}(\Sigma) R}(0)$ used in the source proof: for $k = 1$,
$\Sigma = 4 I_1$ ($\lambda_{\min}(\Sigma) = 4$, $\Sigma^{1/2} = 2 I_1$), and $R = 1$, the vector
$w = e_0 \in \mathbb{R}^1 \setminus B_1(0)$ maps to $\Sigma^{1/2} w = 2 e_0 \in B_4(0)$. -/
theorem erratum_laplace_sqrt_lambdaMin :
    let S : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    ∃ hS : S.PosDef,
      minEigenvalue (le_refl 1) hS.isHermitian = 4 ∧
      ¬ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ''
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ ⊆
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1))
          (minEigenvalue (le_refl 1) hS.isHermitian * 1))ᶜ) := by
  intro S
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hS : S.PosDef := by
    rw [show S = Matrix.diagonal (fun _ : Fin 1 ↦ (4 : ℝ)) by
      ext i j; fin_cases i; fin_cases j; simp [S]]
    exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hmin : minEigenvalue (le_refl 1) hS.isHermitian = 4 := by
    apply le_antisymm
    · have h1 := minEigenvalue_mul_norm_sq_le (le_refl 1) hS.isHermitian
        (EuclideanSpace.single 0 1)
      rw [he0_norm, one_pow, mul_one] at h1
      have h2 : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          S.toEuclideanLin (EuclideanSpace.single 0 1)⟫ = 4 := by
        simp [S, inner_smul_right, he0_norm]
      linarith
    · rw [le_minEigenvalue_iff]; intro w; simp [S, inner_smul_right]
  refine ⟨hS, hmin, ?_⟩
  rw [hmin, mul_one]; intro hsub
  have hsqrt : CFC.sqrt S = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hpsd : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
      rw [show (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 2) by
        ext i j; fin_cases i; fin_cases j; simp]
      exact Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
    exact (CFC.sqrt_eq_iff S ((2 : ℝ) • 1) hS.posSemidef.nonneg hpsd.nonneg).mpr (by
      ext i j; fin_cases i; fin_cases j; simp [S]; norm_num)
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have himg := hsub ⟨w, by simp [w, Metric.mem_ball, dist_zero_right, he0_norm], rfl⟩
  rw [hsqrt] at himg
  simp [w, Metric.mem_ball, dist_zero_right, norm_smul, he0_norm] at himg; linarith

end

end Papers.arxiv_2509_23357
