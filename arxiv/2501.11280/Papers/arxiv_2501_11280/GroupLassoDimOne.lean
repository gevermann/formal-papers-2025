module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledErfc
public import Papers.arxiv_2501_11280.GroupLassoDimOneProfile
public import Papers.arxiv_2501_11280.GroupLassoReduction
public import Papers.arxiv_2501_11280.RidgeAndLasso

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2501_11280.Regularizers

/-!
# Empirical Bayes Estimator for One-Dimensional Group Lasso and Lasso

Complete formalization of Eq. (7) (`\label{eq: empirical Bayes estimator for lasso}`), Proposition 4
(`\label{prop: Z_GL quasiconcavity}` for $m = 1$), and Theorem 1
(`\label{theorem: EB group lasso model}` for $m = 1$) of Yoshida and Watanabe
(`main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.whitenedGLIntegral_fin_one_eq`,
  `Papers.arxiv_2501_11280.marginalLikelihoodGL_fin_one_eq`: closed-form evaluation of
  `whitenedGLIntegral` and $Z_{\mathrm{GL}}(\lambda)$ at $m = 1$ in terms of `Real.erfcx`.
- `Papers.arxiv_2501_11280.quasiconcaveOn_marginalLikelihoodGL_fin_one` (Proposition 4, $m = 1$):
  quasiconcavity of $Z_{\mathrm{GL}}(\lambda)$ on $(0, \infty)$ under $\Phi^\top \Phi = n I_1$,
  strictly increasing when $\|\tilde{y}\|_2 \le 1$ and unimodal with unique maximizer
  $\lambda^*_{\mathrm{GL}} \in \bigl(0, \sqrt{4n / (\|\tilde{y}\|_2^2 - 1)}\bigr)$ when
  $\|\tilde{y}\|_2 > 1$.
- `Papers.arxiv_2501_11280.eb_groupLasso_fin_one_divergent`,
  `Papers.arxiv_2501_11280.eb_groupLasso_fin_one_unique_maximizer`,
  `Papers.arxiv_2501_11280.eb_groupLasso_fin_one_depends_only_on_norm`,
  `Papers.arxiv_2501_11280.eb_lasso_one_one` (Theorem 1 at $m = 1$, and Eq. (7) at $m = n = 1$,
  $\Phi = I_1$): exact ARD dichotomy, uniqueness of the stationary point, upper bound
  $\sqrt{4n / (\|\tilde{y}\|_2^2 - 1)}$, and radial dependence solely on $\|\tilde{y}\|_2$.

## Source correspondence (`main.tex`)

- Eq. (7) (`\label{eq: empirical Bayes estimator for lasso}`, lines 220–235): `eb_lasso_one_one`.
- Proposition 4 (`\label{prop: Z_GL quasiconcavity}`, $m = 1$, lines 350–355):
  `quasiconcaveOn_marginalLikelihoodGL_fin_one`.
- Theorem 1 (`\label{theorem: EB group lasso model}`, $m = 1$, lines 273–295):
  `eb_groupLasso_fin_one_divergent`, `eb_groupLasso_fin_one_unique_maximizer`,
  `eb_groupLasso_fin_one_depends_only_on_norm`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Closed-form representation of `Z_GL` at `m = 1` via `Real.erfcx` -/

private lemma integral_real_exp_neg_half_sub_sq_sub_abs (y₀ α : ℝ) :
    (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * (y₀ - t) ^ 2 - α * |t|)) =
      Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ) * y₀ ^ 2) *
        (Real.erfcx (α / Real.sqrt 2 - y₀ / Real.sqrt 2) +
          Real.erfcx (α / Real.sqrt 2 + y₀ / Real.sqrt 2)) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * (y₀ - t) ^ 2 - α * |t|)
  have hf_int : Integrable f volume := by
    have hcomp : ∀ t : ℝ, f t ≤ Real.exp (α ^ 2 / 2 + |α * y₀|) *
        (Real.exp (-(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2) +
          Real.exp (-(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2)) := fun t ↦ by
      rcases le_or_gt 0 t with ht | ht
      · have h1 : -(1 / 2 : ℝ) * (y₀ - t) ^ 2 - α * |t| =
            (α ^ 2 / 2 - α * y₀) + -(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2 := by
          rw [abs_of_nonneg ht]; ring
        have hle : α ^ 2 / 2 - α * y₀ ≤ α ^ 2 / 2 + |α * y₀| := by
          linarith [neg_abs_le (α * y₀)]
        calc
          f t = Real.exp (α ^ 2 / 2 - α * y₀) *
              Real.exp (-(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2) := by
            dsimp only [f]; rw [h1, Real.exp_add]
          _ ≤ Real.exp (α ^ 2 / 2 + |α * y₀|) *
              Real.exp (-(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le
          _ ≤ _ := by
            have := (Real.exp_pos (-(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2)).le
            have := (Real.exp_pos (α ^ 2 / 2 + |α * y₀|)).le
            nlinarith
      · have h1 : -(1 / 2 : ℝ) * (y₀ - t) ^ 2 - α * |t| =
            (α ^ 2 / 2 + α * y₀) + -(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2 := by
          rw [abs_of_neg ht]; ring
        have hle : α ^ 2 / 2 + α * y₀ ≤ α ^ 2 / 2 + |α * y₀| := by
          linarith [le_abs_self (α * y₀)]
        calc
          f t = Real.exp (α ^ 2 / 2 + α * y₀) *
              Real.exp (-(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2) := by
            dsimp only [f]; rw [h1, Real.exp_add]
          _ ≤ Real.exp (α ^ 2 / 2 + |α * y₀|) *
              Real.exp (-(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le
          _ ≤ _ := by
            have := (Real.exp_pos (-(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2)).le
            have := (Real.exp_pos (α ^ 2 / 2 + |α * y₀|)).le
            nlinarith
    have hg1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (t - (y₀ - α)) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (y₀ - α)
    have hg2 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (t - (y₀ + α)) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right (y₀ + α)
    refine ((hg1.add hg2).const_mul (Real.exp (α ^ 2 / 2 + |α * y₀|))).mono' ?_
      (Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous f := by dsimp only [f]; fun_prop
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hcomp t
  have hpos : ∫ t in Ioi (0 : ℝ), f t =
      Real.exp (-(1 / 2 : ℝ) * y₀ ^ 2) *
        (Real.sqrt (Real.pi / 2) * Real.erfcx ((α - y₀) / Real.sqrt 2)) := by
    have heq : EqOn f (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y₀ ^ 2) *
        Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * ((α - y₀) / Real.sqrt 2) * t)) (Ioi 0) := by
      intro t ht
      dsimp only [f]
      rw [abs_of_pos (mem_Ioi.mp ht), ← Real.exp_add]
      congr 1
      have hmul : Real.sqrt 2 * ((α - y₀) / Real.sqrt 2) = α - y₀ :=
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne'
      rw [hmul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      Real.integral_Ioi_exp_neg_half_sq_sub]
  have hneg : ∫ t in Iio (0 : ℝ), f t =
      Real.exp (-(1 / 2 : ℝ) * y₀ ^ 2) *
        (Real.sqrt (Real.pi / 2) * Real.erfcx ((α + y₀) / Real.sqrt 2)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have hind : (fun t : ℝ ↦ (Iio (0 : ℝ)).indicator f (-t)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y₀ ^ 2) *
          Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * ((α + y₀) / Real.sqrt 2) * t)) := by
      ext t
      by_cases ht : 0 < t
      · simp only [Set.indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr ht)),
          Set.indicator_of_mem (mem_Ioi.mpr ht), f]
        rw [abs_neg, abs_of_pos ht, ← Real.exp_add]
        congr 1
        have hmul : Real.sqrt 2 * ((α + y₀) / Real.sqrt 2) = α + y₀ :=
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne'
        rw [hmul]
        ring
      · have hnt : -t ∉ Iio (0 : ℝ) := by simp; linarith
        have ht' : t ∉ Ioi (0 : ℝ) := by simp; linarith
        rw [Set.indicator_of_notMem hnt, Set.indicator_of_notMem ht']
    rw [hind, integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
      Real.integral_Ioi_exp_neg_half_sq_sub]
  have hunion : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} := by
      ext t
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, not_or, not_lt, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
    exact ae_eq_univ.mpr (by rw [hcompl]; exact measure_singleton 0)
  have hsum : (∫ t : ℝ, f t) = (∫ t in Iio (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
    calc
      (∫ t : ℝ, f t) = ∫ t in (univ : Set ℝ), f t := setIntegral_univ.symm
      _ = ∫ t in Iio (0 : ℝ) ∪ Ioi 0, f t := setIntegral_congr_set hunion.symm
      _ = (∫ t in Iio (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t :=
          setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi
            hf_int.integrableOn hf_int.integrableOn
  rw [hsum, hneg, hpos, sub_div, add_div]
  ring

/-- Closed-form evaluation of `whitenedGLIntegral` at `m = 1`:
`whitenedGLIntegral yTilde n lam = √(π/2) * exp(-‖ỹ‖^2/2) * (erfcx (Λ + M) + erfcx (Λ - M))`
where `Λ = lam / √(2n)` and `M = ‖ỹ‖ / √2`. -/
theorem whitenedGLIntegral_fin_one_eq (yTilde : EuclideanSpace ℝ (Fin 1)) (n : ℕ) (lam : ℝ) :
    let Lam := lam / Real.sqrt (2 * (n : ℝ))
    let M := ‖yTilde‖ / Real.sqrt 2
    whitenedGLIntegral yTilde n lam =
      Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ) * ‖yTilde‖ ^ 2) *
        (Real.erfcx (Lam + M) + Real.erfcx (Lam - M)) := by
  intro Lam M
  rw [whitenedGLIntegral_def]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding]
  have heq : (fun y : Fin 1 → ℝ ↦ Real.exp (-(1 / 2 : ℝ) *
      ‖yTilde - (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm y‖ ^ 2 -
        lam / Real.sqrt (n : ℝ) * ‖(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm y‖)) =
      fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1,
        Real.exp (-(1 / 2 : ℝ) * (yTilde.ofLp i - y i) ^ 2 -
          (lam / Real.sqrt (n : ℝ)) * |y i|) := by
    ext y
    simp only [MeasurableEquiv.symm_symm, PiLp.norm_eq_of_L2, Fin.sum_univ_one,
      Fin.prod_univ_one, PiLp.sub_apply, MeasurableEquiv.coe_toLp, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (i : Fin 1) (t : ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * (yTilde.ofLp i - t) ^ 2 -
      (lam / Real.sqrt (n : ℝ)) * |t|)),
    Fin.prod_univ_one, integral_real_exp_neg_half_sub_sq_sub_abs]
  have hy_norm : ‖yTilde‖ = |yTilde.ofLp 0| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hy_sq : ‖yTilde‖ ^ 2 = (yTilde.ofLp 0) ^ 2 := by rw [hy_norm, sq_abs]
  have hLam : (lam / Real.sqrt (n : ℝ)) / Real.sqrt 2 = Lam := by
    dsimp only [Lam]
    rw [div_div, ← Real.sqrt_mul (Nat.cast_nonneg n), mul_comm]
  rw [hy_sq, hLam]
  congr 1
  dsimp only [M]
  rw [hy_norm]
  rcases le_or_gt 0 (yTilde.ofLp 0) with hy0 | hy0
  · rw [abs_of_nonneg hy0, add_comm]
  · rw [abs_of_neg hy0, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Explicit expression for `marginalLikelihoodGL` at `m = 1` under `IsWhitened Phi`, `n > 0`, and
`lam > 0` in terms of `glDimOneProfile`:
`Z_GL(λ) = C_1 * glDimOneProfile M Λ`, with `C_1 > 0` independent of `λ`. -/
theorem marginalLikelihoodGL_fin_one_eq {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    let yTilde := whitenedResponse Phi y
    let C1 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / 2
    0 < C1 ∧
      marginalLikelihoodGL y Phi lam =
        C1 * glDimOneProfile (‖yTilde‖ / Real.sqrt 2) (lam / Real.sqrt (2 * (n : ℝ))) := by
  intro yTilde C1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  refine ⟨hC1_pos, ?_⟩
  obtain ⟨_, hprop2⟩ :=
    marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral hPhi hn y hlam
  have hnorm1 : priorNormConst (groupLassoReg (m := 1)) 1 = 2 := by
    rw [show (groupLassoReg : EuclideanSpace ℝ (Fin 1) → ℝ) = lassoReg from
      funext groupLassoReg_eq_lassoReg_fin_one, priorNormConst_lassoReg_one, pow_one]
  rw [hprop2, pow_one, whitenedGLIntegral_fin_one_eq, hnorm1, glDimOneProfile_def]
  dsimp only [C1, yTilde]
  have hsqn : (Real.sqrt (n : ℝ)) ^ (-(1 : ℕ) : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Nat.cast_one, Real.rpow_neg_one]
  have hsq2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul zero_le_two (n : ℝ)
  have hexp_cancel :
      Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsqn, hsq2n]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  set Esum :=
    Real.erfcx (lam / (Real.sqrt 2 * Real.sqrt (n : ℝ)) + ‖whitenedResponse Phi y‖ / Real.sqrt 2) +
      Real.erfcx (lam / (Real.sqrt 2 * Real.sqrt (n : ℝ)) - ‖whitenedResponse Phi y‖ / Real.sqrt 2)
  calc
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
        (Real.sqrt (n : ℝ))⁻¹ / 2 *
        (lam * (Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) *
          Esum))
        = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
            (Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
              Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) / 2 *
            (lam / (Real.sqrt 2 * Real.sqrt (n : ℝ))) * Esum := by
      field_simp [hsq2_ne, hsqn_ne]
    _ = _ := by rw [hexp_cancel, mul_assoc]

/-! ### Main theorems for `m = 1`: Proposition 4, Theorem 1 (`m = 1`), and Eq. (7) -/

private lemma hasDerivAt_marginalLikelihoodGL_fin_one {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    let yTilde := whitenedResponse Phi y
    let C1 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / 2
    HasDerivAt (marginalLikelihoodGL y Phi)
      ((C1 / Real.sqrt (2 * (n : ℝ))) *
        deriv (glDimOneProfile (‖yTilde‖ / Real.sqrt 2)) (lam / Real.sqrt (2 * (n : ℝ)))) lam := by
  intro yTilde C1
  have heq : marginalLikelihoodGL y Phi =ᶠ[𝓝 lam] fun t ↦
      C1 * glDimOneProfile (‖yTilde‖ / Real.sqrt 2) (t / Real.sqrt (2 * (n : ℝ))) := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    exact (marginalLikelihoodGL_fin_one_eq hPhi hn y ht).2
  have hd_inner : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (2 * (n : ℝ)))
      (1 / Real.sqrt (2 * (n : ℝ))) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const (Real.sqrt (2 * (n : ℝ)))⁻¹
  have hd_prof := (hasDerivAt_glDimOneProfile (‖yTilde‖ / Real.sqrt 2)
    (lam / Real.sqrt (2 * (n : ℝ)))).comp lam hd_inner
  have hd_mul := hd_prof.const_mul C1
  rw [(hasDerivAt_glDimOneProfile (‖yTilde‖ / Real.sqrt 2)
    (lam / Real.sqrt (2 * (n : ℝ)))).deriv]
  exact (hd_mul.congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- **Theorem 1 (`m = 1`, ARD branch `‖ỹ‖_2 ≤ 1`)**: under `IsWhitened Phi` and `n > 0`, if
`‖whitenedResponse Phi y‖ ≤ 1`, then `Z_GL` is strictly increasing on `(0, ∞)` and its empirical
Bayes maximizer diverges (`IsEBDivergentMax`). -/
theorem eb_groupLasso_fin_one_divergent {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : ‖whitenedResponse Phi y‖ ≤ 1) :
    StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) ∧
      IsEBDivergentMax (marginalLikelihoodGL y Phi) := by
  set yTilde := whitenedResponse Phi y
  set M := ‖yTilde‖ / Real.sqrt 2
  set C1 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
    Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hM1 : 2 * M ^ 2 ≤ 1 := by
    dsimp only [M]
    rw [div_pow, Real.sq_sqrt zero_le_two]
    have hsq : ‖yTilde‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg yTilde) hy 2
      simpa using this
    linarith
  have hcont : ContinuousOn (marginalLikelihoodGL y Phi) (Ioi 0) := fun lam hlam ↦
    (hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y
      hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (marginalLikelihoodGL y Phi) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun lam hlam ↦ ?_
    rw [interior_Ioi] at hlam
    have hlam_pos : 0 < lam := hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y hlam_pos).deriv]
    have hLam_pos : 0 < lam / Real.sqrt (2 * (n : ℝ)) := by positivity
    have hd_pos := deriv_glDimOneProfile_pos_of_two_mul_sq_le_one hM0 hM1 hLam_pos
    exact mul_pos (by positivity) hd_pos
  have hlim : Tendsto (marginalLikelihoodGL y Phi) atTop (𝓝 (C1 * (2 / Real.sqrt Real.pi))) := by
    have hcomp : Tendsto (fun lam : ℝ ↦ C1 * glDimOneProfile M (lam / Real.sqrt (2 * (n : ℝ))))
        atTop (𝓝 (C1 * (2 / Real.sqrt Real.pi))) := by
      have hscale : Tendsto (fun lam : ℝ ↦ lam / Real.sqrt (2 * (n : ℝ))) atTop atTop :=
        tendsto_id.atTop_mul_const (inv_pos.mpr (by positivity))
      exact ((tendsto_glDimOneProfile_atTop M).comp hscale).const_mul C1
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (marginalLikelihoodGL_fin_one_eq hPhi hn y hlam).2.symm
  refine ⟨hmono, isEBDivergentMax_iff.mpr ⟨C1 * (2 / Real.sqrt Real.pi), hlim, fun lam hlam ↦ ?_⟩⟩
  have hlt : marginalLikelihoodGL y Phi lam < marginalLikelihoodGL y Phi (lam + 1) :=
    hmono hlam (by linarith : 0 < lam + 1) (by linarith)
  have hle : marginalLikelihoodGL y Phi (lam + 1) ≤ C1 * (2 / Real.sqrt Real.pi) :=
    ge_of_tendsto hlim (eventually_ge_atTop (lam + 1) |>.mono fun s hs ↦
      hmono.monotoneOn (by linarith : (0 : ℝ) < lam + 1) (by linarith : (0 : ℝ) < s) hs)
  exact hlt.trans_le hle

private lemma exists_unimodal_marginalLikelihoodGL_fin_one {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : 1 < ‖whitenedResponse Phi y‖) :
    let yTilde := whitenedResponse Phi y
    ∃ lamStar : ℝ, 0 < lamStar ∧
      lamStar < Real.sqrt (4 * (n : ℝ) / (‖yTilde‖ ^ 2 - 1)) ∧
      StrictMonoOn (marginalLikelihoodGL y Phi) (Ioc 0 lamStar) ∧
      StrictAntiOn (marginalLikelihoodGL y Phi) (Ici lamStar) ∧
      (∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar) := by
  intro yTilde
  set M := ‖yTilde‖ / Real.sqrt 2
  set C1 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
    Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hy_sq : 1 < ‖yTilde‖ ^ 2 := by
    have := pow_lt_pow_left₀ hy zero_le_one two_ne_zero
    simpa using this
  have hM2 : 1 < 2 * M ^ 2 := by
    dsimp only [M]
    rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith
  obtain ⟨LamStar, ⟨hLam_pos, hLam_ub⟩, hd_pos, hd_zero, hd_neg⟩ :=
    exists_unimodal_glDimOneProfile hM2 hM0
  set lamStar := Real.sqrt (2 * (n : ℝ)) * LamStar
  have hstar_pos : 0 < lamStar := mul_pos hsq2n_pos hLam_pos
  have hstar_div : lamStar / Real.sqrt (2 * (n : ℝ)) = LamStar :=
    mul_div_cancel_left₀ LamStar hsq2n_pos.ne'
  have hstar_ub : lamStar < Real.sqrt (4 * (n : ℝ) / (‖yTilde‖ ^ 2 - 1)) := by
    have h2M_eq : 2 * M ^ 2 - 1 = ‖yTilde‖ ^ 2 - 1 := by
      dsimp only [M]
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring
    have hrhs : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 / (2 * M ^ 2 - 1)) =
        Real.sqrt (4 * (n : ℝ) / (‖yTilde‖ ^ 2 - 1)) := by
      rw [← Real.sqrt_mul (by positivity), h2M_eq]
      congr 1
      ring
    rw [← hrhs]
    exact mul_lt_mul_of_pos_left hLam_ub hsq2n_pos
  have hcont : ContinuousOn (marginalLikelihoodGL y Phi) (Ioi 0) := fun lam hlam ↦
    (hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y
      hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono_left : StrictMonoOn (marginalLikelihoodGL y Phi) (Ioc 0 lamStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 lamStar)
      (hcont.mono Ioc_subset_Ioi_self) fun lam hlam ↦ ?_
    rw [interior_Ioc] at hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y hlam.1).deriv]
    have hL_in : lam / Real.sqrt (2 * (n : ℝ)) ∈ Ioo 0 LamStar := by
      refine ⟨div_pos hlam.1 hsq2n_pos, ?_⟩
      rw [← hstar_div]
      exact div_lt_div_of_pos_right hlam.2 hsq2n_pos
    exact mul_pos (by positivity) (hd_pos _ hL_in)
  have hanti_right : StrictAntiOn (marginalLikelihoodGL y Phi) (Ici lamStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici lamStar)
      (hcont.mono (Ici_subset_Ioi.mpr hstar_pos)) fun lam hlam ↦ ?_
    rw [interior_Ici] at hlam
    have hlam0 : 0 < lam := hstar_pos.trans hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y hlam0).deriv]
    have hL_gt : LamStar < lam / Real.sqrt (2 * (n : ℝ)) := by
      rw [← hstar_div]
      exact div_lt_div_of_pos_right hlam hsq2n_pos
    exact mul_neg_of_pos_of_neg (by positivity) (hd_neg _ hL_gt)
  have hstat_iff : ∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar := by
    intro lam hlam
    rw [(hasDerivAt_marginalLikelihoodGL_fin_one hPhi hn y hlam).deriv]
    have hfac_ne : C1 / Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right hfac_ne]
    constructor
    · intro h0
      rcases lt_trichotomy lam lamStar with hlt | heq | hgt
      · have hL_in : lam / Real.sqrt (2 * (n : ℝ)) ∈ Ioo 0 LamStar :=
          ⟨div_pos hlam hsq2n_pos, hstar_div ▸ div_lt_div_of_pos_right hlt hsq2n_pos⟩
        exact absurd h0 (hd_pos _ hL_in).ne'
      · exact heq
      · have hL_gt : LamStar < lam / Real.sqrt (2 * (n : ℝ)) :=
          hstar_div ▸ div_lt_div_of_pos_right hgt hsq2n_pos
        exact absurd h0 (hd_neg _ hL_gt).ne
    · rintro rfl
      rw [hstar_div]
      exact hd_zero
  exact ⟨lamStar, hstar_pos, hstar_ub, hmono_left, hanti_right, hstat_iff⟩

/-- **Theorem 1 (`m = 1`, finite maximizer branch `‖ỹ‖_2 > 1`)**: under `IsWhitened Phi` and
`n > 0`, if `1 < ‖whitenedResponse Phi y‖`, there exists a unique `lamStar > 0` maximizing `Z_GL`
on `(0, ∞)`; moreover `lamStar < √(4 * n / (‖ỹ‖_2^2 - 1))` (matching `√((m+3)mn / (‖ỹ‖_2^2 - m))`
at `m = 1`) and `lamStar` is the unique stationary point of `Z_GL` on `(0, ∞)`. -/
theorem eb_groupLasso_fin_one_unique_maximizer {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : 1 < ‖whitenedResponse Phi y‖) :
    let yTilde := whitenedResponse Phi y
    ∃! lamStar : ℝ, 0 < lamStar ∧
      lamStar < Real.sqrt (4 * (n : ℝ) / (‖yTilde‖ ^ 2 - 1)) ∧
      IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar ∧
      deriv (marginalLikelihoodGL y Phi) lamStar = 0 ∧
      ∀ lam > 0, deriv (marginalLikelihoodGL y Phi) lam = 0 ↔ lam = lamStar := by
  intro yTilde
  obtain ⟨lamStar, hstar_pos, hstar_ub, hmono_left, hanti_right, hstat_iff⟩ :=
    exists_unimodal_marginalLikelihoodGL_fin_one hPhi hn y hy
  have hmax : IsEBUniqueMaximizer (marginalLikelihoodGL y Phi) lamStar := by
    refine isEBUniqueMaximizer_iff.mpr ⟨hstar_pos, fun lam hlam ↦ ?_, fun lam hlam hge ↦ ?_⟩
    · rcases le_or_gt lam lamStar with hle | hgt
      · exact hmono_left.monotoneOn ⟨hlam, hle⟩ ⟨hstar_pos, le_rfl⟩ hle
      · exact hanti_right.antitoneOn le_rfl hgt.le hgt.le
    · rcases lt_trichotomy lam lamStar with hlt | heq | hgt
      · exact absurd (hmono_left ⟨hlam, hlt.le⟩ ⟨hstar_pos, le_rfl⟩ hlt) hge.not_gt
      · exact heq
      · exact absurd (hanti_right le_rfl hgt.le hgt) hge.not_gt
  refine ⟨lamStar, ⟨hstar_pos, hstar_ub, hmax, (hstat_iff lamStar hstar_pos).mpr rfl, hstat_iff⟩,
    fun z hz ↦ (hstat_iff z hz.1).mp hz.2.2.2.1⟩

/-- **Proposition 4 (`\label{prop: Z_GL quasiconcavity}`, `m = 1`)**: under `IsWhitened Phi` and
`n > 0`, `marginalLikelihoodGL y Phi` is quasiconcave on `(0, ∞)`. -/
theorem quasiconcaveOn_marginalLikelihoodGL_fin_one {n : ℕ} {Phi : Matrix (Fin n) (Fin 1) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi) := by
  rcases le_or_gt ‖whitenedResponse Phi y‖ 1 with hy | hy
  · exact (eb_groupLasso_fin_one_divergent hPhi hn y hy).1.monotoneOn.quasiconcaveOn (convex_Ioi 0)
  · obtain ⟨_, _, _, hmono, hanti, _⟩ :=
      exists_unimodal_marginalLikelihoodGL_fin_one hPhi hn y hy
    exact quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn hmono.monotoneOn hanti.antitoneOn

/-- **Theorem 1 (`m = 1`, radial dependence — finite maximizer)**: for any two whitened problems
`(n, Phi₁, y₁)` and `(n, Phi₂, y₂)` at `m = 1` with
`‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖`, the empirical Bayes maximizer predicate
`IsEBUniqueMaximizer` is identical. -/
theorem eb_groupLasso_fin_one_depends_only_on_norm {n : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin 1) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) (lamStar : ℝ) :
    IsEBUniqueMaximizer (marginalLikelihoodGL y₁ Phi₁) lamStar ↔
      IsEBUniqueMaximizer (marginalLikelihoodGL y₂ Phi₂) lamStar := by
  have h1 := fun {lam : ℝ} (hlam : 0 < lam) ↦ marginalLikelihoodGL_fin_one_eq hPhi₁ hn y₁ hlam
  have h2 := fun {lam : ℝ} (hlam : 0 < lam) ↦ marginalLikelihoodGL_fin_one_eq hPhi₂ hn y₂ hlam
  set C₁ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
    Real.exp (-(1 / 2 : ℝ) * ‖y₁‖ ^ 2) / 2
  set C₂ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (Real.pi / 2) * Real.sqrt 2 *
    Real.exp (-(1 / 2 : ℝ) * ‖y₂‖ ^ 2) / 2
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hle_iff : ∀ a b : ℝ, 0 < a → 0 < b →
      (marginalLikelihoodGL y₁ Phi₁ a ≤ marginalLikelihoodGL y₁ Phi₁ b ↔
        marginalLikelihoodGL y₂ Phi₂ a ≤ marginalLikelihoodGL y₂ Phi₂ b) := by
    intro a b ha hb
    rw [(h1 ha).2, (h1 hb).2, (h2 ha).2, (h2 hb).2, hnorm]
    exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hC₂).mpr ((mul_le_mul_iff_right₀ hC₁).mp h),
      fun h ↦ (mul_le_mul_iff_right₀ hC₁).mpr ((mul_le_mul_iff_right₀ hC₂).mp h)⟩
  simp only [isEBUniqueMaximizer_iff]
  constructor
  · rintro ⟨hpos, hmax, huniq⟩
    refine ⟨hpos, fun lam hlam ↦ (hle_iff lam lamStar hlam hpos).mp (hmax lam hlam),
      fun lam hlam hge ↦ huniq lam hlam ((hle_iff lamStar lam hpos hlam).mpr hge)⟩
  · rintro ⟨hpos, hmax, huniq⟩
    refine ⟨hpos, fun lam hlam ↦ (hle_iff lam lamStar hlam hpos).mpr (hmax lam hlam),
      fun lam hlam hge ↦ huniq lam hlam ((hle_iff lamStar lam hpos hlam).mp hge)⟩

/-- **Theorem 1 (`m = 1`, radial dependence — divergent maximizer)**: for any two whitened problems
at `m = 1` with equal `‖whitenedResponse Phi y‖`, `IsEBDivergentMax` is identical. -/
theorem isEBDivergentMax_groupLasso_fin_one_depends_only_on_norm {n : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin n) (Fin 1) ℝ} (hPhi₁ : IsWhitened Phi₁) (hPhi₂ : IsWhitened Phi₂)
    (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hnorm : ‖whitenedResponse Phi₁ y₁‖ = ‖whitenedResponse Phi₂ y₂‖) :
    IsEBDivergentMax (marginalLikelihoodGL y₁ Phi₁) ↔
      IsEBDivergentMax (marginalLikelihoodGL y₂ Phi₂) := by
  constructor <;> intro h
  · have hy : ‖whitenedResponse Phi₂ y₂‖ ≤ 1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨lamStar, ⟨_, _, hmax, _⟩, _⟩ :=
        eb_groupLasso_fin_one_unique_maximizer hPhi₁ hn y₁ (hnorm ▸ hlt)
      exact h.not_exists_maximizer ⟨lamStar, (isEBUniqueMaximizer_iff.mp hmax).1,
        (isEBUniqueMaximizer_iff.mp hmax).2.1⟩
    exact (eb_groupLasso_fin_one_divergent hPhi₂ hn y₂ hy).2
  · have hy : ‖whitenedResponse Phi₁ y₁‖ ≤ 1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨lamStar, ⟨_, _, hmax, _⟩, _⟩ :=
        eb_groupLasso_fin_one_unique_maximizer hPhi₂ hn y₂ (hnorm.symm ▸ hlt)
      exact h.not_exists_maximizer ⟨lamStar, (isEBUniqueMaximizer_iff.mp hmax).1,
        (isEBUniqueMaximizer_iff.mp hmax).2.1⟩
    exact (eb_groupLasso_fin_one_divergent hPhi₁ hn y₁ hy).2

/-- **Eq. (7) (`\label{eq: empirical Bayes estimator for lasso}`, Section 2.2)**: for the
one-parameter lasso model (`m = 1, n = 1, Φ = I_1`), `Z_lasso` is quasiconcave on `(0, ∞)`,
diverges (`IsEBDivergentMax`) when `|y_0| ≤ 1`, and has a unique global maximizer `λ^*_lasso`
satisfying `deriv Z_lasso λ^*_lasso = 0` and `0 < λ^*_lasso < 2 / √(|y_0|^2 - 1)` when
`|y_0| > 1`. -/
theorem eb_lasso_one_one (y : EuclideanSpace ℝ (Fin 1)) :
    let y0 := y.ofLp 0
    QuasiconcaveOn ℝ (Ioi (0 : ℝ))
        (marginalLikelihoodLasso y (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (|y0| ≤ 1 →
        IsEBDivergentMax (marginalLikelihoodLasso y (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (1 < |y0| →
        ∃! lamStar : ℝ, 0 < lamStar ∧ lamStar < 2 / Real.sqrt (|y0| ^ 2 - 1) ∧
          IsEBUniqueMaximizer
            (marginalLikelihoodLasso y (1 : Matrix (Fin 1) (Fin 1) ℝ)) lamStar ∧
          deriv (marginalLikelihoodLasso y (1 : Matrix (Fin 1) (Fin 1) ℝ)) lamStar = 0) := by
  intro y0
  have hPhi : IsWhitened (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isWhitened_iff, Matrix.transpose_one, mul_one, Nat.cast_one, one_smul]
  have hZ_eq : marginalLikelihoodLasso y (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      marginalLikelihoodGL y (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    funext fun lam ↦ (marginalLikelihoodGL_eq_lasso_fin_one y 1 lam).symm
  have hy_tilde : ‖whitenedResponse (1 : Matrix (Fin 1) (Fin 1) ℝ) y‖ = |y0| := by
    rw [whitenedResponse_def, Nat.cast_one, Real.sqrt_one, inv_one, one_smul,
      Matrix.transpose_one]
    have hid : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) y = y := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hid, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hZ_eq]
  refine ⟨quasiconcaveOn_marginalLikelihoodGL_fin_one hPhi one_pos y, fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · exact (eb_groupLasso_fin_one_divergent hPhi one_pos y (hy_tilde ▸ hle)).2
  · obtain ⟨lamStar, ⟨hpos, hub, hmax, hd0, hiff⟩, _⟩ :=
      eb_groupLasso_fin_one_unique_maximizer hPhi one_pos y (hy_tilde ▸ hgt)
    have hub' : Real.sqrt (4 * ((1 : ℕ) : ℝ) /
          (‖whitenedResponse (1 : Matrix (Fin 1) (Fin 1) ℝ) y‖ ^ 2 - 1)) =
        2 / Real.sqrt (|y0| ^ 2 - 1) := by
      rw [hy_tilde, Nat.cast_one, mul_one, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    rw [hub'] at hub
    refine ⟨lamStar, ⟨hpos, hub, hmax, hd0⟩, fun z hz ↦ (hiff z hz.1).mp hz.2.2.2⟩

end Papers.arxiv_2501_11280

end
