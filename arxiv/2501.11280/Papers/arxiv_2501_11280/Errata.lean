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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_11280.Defs
public import Papers.arxiv_2501_11280.Regularizers

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Formal Counterexamples to Theorem 2 Boundary and Stationary-Point Discrepancies

Formal counterexamples on the canonical carriers of `Defs.lean` and `Regularizers.lean` for the
boundary and stationary-point discrepancies in Theorem 2 of Yoshida and Watanabe, *Empirical Bayes
Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination*
(`main.tex`; moment-integrability and `σ_w^2` scaling counterexamples
are formalized in `ErrataMoments.lean`):

1. **Theorem 2 (`\label{theorem: EB regularized linear regression model}`, Eq. (16)) at `Φ = 0`**:
   For `n = m = 1`, `y = 0`, `Φ = 0`, and `h = ridgeReg`, `‖Φᵀ y‖₂ = 0 ≤ 0 = ‖Φ‖_F`, yet `Z(λ)`
   is strictly positive and constant on `(0, ∞)` (`Z(λ) = (2π)^(-1/2)`), so neither
   `IsEBDivergentMax Z` nor `∃ λ^*, IsEBUniqueMaximizer Z λ^*` holds.
2. **Theorem 2 (`\label{theorem: EB regularized linear regression model}`, Eq. (16)) at equality
   `‖Φᵀ y‖₂ = ‖Φ‖_F` with `Φ ≠ 0`**: For `n = 2, m = 2`, `Φ = !![2, 0; 0, 1]`,
   `y = WithLp.toLp 2 ![0, √5]`, and `h = ridgeReg (m := 2)`, `‖Φᵀ y‖₂ = √5 = ‖Φ‖_F`, yet `Z(λ)`
   is quasiconcave on `(0, ∞)` with unique global maximizer `λ^* = 8/7`
   (`IsEBUniqueMaximizer Z (8 / 7)`), refuting `λ̂ = ∞` (`¬ IsEBDivergentMax Z`).
3. **Theorem 2 (`\label{theorem: EB regularized linear regression model}`, line 379)
   stationary-point non-uniqueness**: The real-analytic quasiconcave polynomial
   `P(λ) = -(1/4)λ^4 + (4/3)λ^3 - (5/2)λ^2 + 2λ` on `(0, ∞)` has `IsEBUniqueMaximizer P 2` and
   `deriv P 2 = 0`, yet `deriv P 1 = 0` as well (an inflection point on the rising branch).

## Main declarations

- `Papers.arxiv_2501_11280.priorMean_ridgeReg_fin_one`,
  `Papers.arxiv_2501_11280.priorSecondMoment_ridgeReg_one`,
  `Papers.arxiv_2501_11280.marginalLikelihood_zero_zero_ridge`,
  `Papers.arxiv_2501_11280.theorem2_counterexample_zero_design`: counterexample at `Φ = 0`.
- `Papers.arxiv_2501_11280.counterexamplePhi`, `Papers.arxiv_2501_11280.counterexampleY`,
  `Papers.arxiv_2501_11280.marginalLikelihood_counterexample_eq`,
  `Papers.arxiv_2501_11280.theorem2_counterexample_equality_nonzero_design`: counterexample at
  `‖Φᵀ y‖₂ = ‖Φ‖_F > 0` (`λ^* = 8/7`).
- `Papers.arxiv_2501_11280.polyQuasiconcaveCounterexample`,
  `Papers.arxiv_2501_11280.theorem2_counterexample_stationary_point`: quasiconcave function with
  unique global maximizer `λ^* = 2` and two distinct roots of `deriv f = 0` on `(0, ∞)`.

## Source correspondence (`main.tex`)

- Theorem 2 (`\label{theorem: EB regularized linear regression model}`, lines 365–380, Eq. (16)):
  `theorem2_counterexample_zero_design`, `theorem2_counterexample_equality_nonzero_design`,
  `theorem2_counterexample_stationary_point`.

## Formalization notes

Items 1–3 are formalized here and items 4–5 in `ErrataMoments.lean`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

private lemma quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn {f : ℝ → ℝ} {s : ℝ}
    (hmono : MonotoneOn f (Ioc 0 s)) (hanti : AntitoneOn f (Ici s)) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
  set u := a • x + b • z
  have hu_pos : 0 < u := convex_Ioi 0 hx hz ha hb hab
  have hmin : min x z ≤ u := by
    have h1 : a * min x z + b * min x z ≤ a * x + b * z :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left x z) ha)
        (mul_le_mul_of_nonneg_left (min_le_right x z) hb)
    have h2 : a * min x z + b * min x z = min x z := by
      calc
        a * min x z + b * min x z = (a + b) * min x z := by ring
        _ = min x z := by rw [hab, one_mul]
    dsimp only [u, smul_eq_mul]
    linarith
  have hmax : u ≤ max x z := by
    have h1 : a * x + b * z ≤ a * max x z + b * max x z :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left x z) ha)
        (mul_le_mul_of_nonneg_left (le_max_right x z) hb)
    have h2 : a * max x z + b * max x z = max x z := by
      calc
        a * max x z + b * max x z = (a + b) * max x z := by ring
        _ = max x z := by rw [hab, one_mul]
    dsimp only [u, smul_eq_mul]
    linarith
  rcases le_or_gt u s with hu_le | hu_gt
  · have hmin_pos : 0 < min x z := lt_min hx hz
    have hZ_le : f (min x z) ≤ f u := hmono ⟨hmin_pos, hmin.trans hu_le⟩ ⟨hu_pos, hu_le⟩ hmin
    rcases min_cases x z with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
    · exact (min_le_left (f x) (f z)).trans (h_eq ▸ hZ_le)
    · exact (min_le_right (f x) (f z)).trans (h_eq ▸ hZ_le)
  · have hZ_le : f (max x z) ≤ f u := hanti hu_gt.le (hu_gt.le.trans hmax) hmax
    rcases max_cases x z with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
    · exact (min_le_left (f x) (f z)).trans (h_eq ▸ hZ_le)
    · exact (min_le_right (f x) (f z)).trans (h_eq ▸ hZ_le)

/-! ### Counterexample 1: Theorem 2 fails when `Φ = 0` (`‖Φᵀ y‖₂ = 0 ≤ 0 = ‖Φ‖_F`) -/

private lemma integral_sq_mul_gaussian_one :
    (∫ u : ℝ, u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) = Real.sqrt (2 * Real.pi) := by
  let f : ℝ → ℝ := fun u ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  let f' : ℝ → ℝ := fun u ↦
    Real.exp (-(1 / 2 : ℝ) * u ^ 2) - u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-u) u := by
      have hp := (hasDerivAt_id u).pow 2
      simp only [id_eq] at hp
      exact (hp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have h2 := (hasDerivAt_id u).mul h1.exp
    simp only [id_eq] at h2
    refine h2.congr_deriv ?_
    dsimp only [f']
    ring
  have hint1 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
    have h1 := integrable_norm_pow_mul_exp_neg_ridgeReg 1 2
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding).mpr h1
    have hfu := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hcomp2 := (hfu.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hcomp
    refine hcomp2.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.symm_symm, MeasurableEquiv.funUnique_symm_apply,
      ridgeReg_def]
    have hnorm : ‖MeasurableEquiv.toLp 2 (Fin 1 → ℝ) (uniqueElim u)‖ ^ 2 = u ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    ring_nf
  have hlim_top : Tendsto f atTop (𝓝 0) := by
    have hdom : ∀ᶠ u : ℝ in atTop,
        ‖f u‖ ≤ 2 * Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have h1 : u ≤ 2 * Real.exp (u / 2) := by
        have h := Real.add_one_le_exp (u / 2)
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
      calc
        u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
            ≤ (2 * Real.exp (u / 2)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by gcongr
        _ = 2 * Real.exp (u / 2 + -(1 / 2 : ℝ) * u ^ 2) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ 2 * Real.exp ((1 / 4 : ℝ) + -(1 / 4 : ℝ) * u ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsq : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
            linarith [show (u - 1) ^ 2 = u ^ 2 - 2 * u + 1 by ring]
        _ = 2 * Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
            rw [Real.exp_add, mul_assoc]
    have hzero : Tendsto
        (fun u : ℝ ↦ 2 * Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have harg : Tendsto (fun u : ℝ ↦ -(1 / 4 : ℝ) * u ^ 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr
          fun u ↦ by dsimp only [Function.comp_apply]; ring
      simpa using (tendsto_const_nhds (x := 2 * Real.exp (1 / 4 : ℝ))).mul
        (Real.tendsto_exp_atBot.comp harg)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom)
  have hlim_bot : Tendsto f atBot (𝓝 0) := by
    have heq : f = fun u : ℝ ↦ -f (-u) := by
      ext u
      dsimp only [f]
      ring_nf
    rw [heq]
    simpa using (hlim_top.comp tendsto_neg_atBot_atTop).neg
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
    hlim_bot hlim_top
  rw [sub_self, MeasureTheory.integral_sub hint1 hint2] at hftc
  have hg := integral_gaussian (1 / 2 : ℝ)
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi] at hg
  linarith

/-- For `h = ridgeReg (m := 1)` and any `λ > 0`, `priorMean h λ = 0`. -/
theorem priorMean_ridgeReg_fin_one {lam : ℝ} (hlam : 0 < lam) :
    priorMean (ridgeReg (m := 1)) lam = 0 := by
  rw [priorMean_def]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hfu := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (1 : Fin 1 → ℝ)
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.toSpanSingleton ℝ e1
  let g : ℝ → ℝ := fun u ↦
    priorDensity (ridgeReg (m := 1)) lam (T u) * u
  have hT_eq : ∀ u : ℝ,
      MeasurableEquiv.toLp 2 (Fin 1 → ℝ) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) = T u := by
    intro u
    ext i
    fin_cases i
    simp [T, e1]
  have hg_int : Integrable g volume := by
    have h1 := integrable_norm_pow_mul_exp_neg_ridgeReg 1 1
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding).mpr h1
    have hcomp2 := (hfu.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hcomp
    set c : ℝ := Real.sqrt lam
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hlam
    have hc_sq : c ^ 2 = lam := Real.sq_sqrt hlam.le
    have hbase : Integrable
        (fun u : ℝ ↦ |u| * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
      refine hcomp2.congr (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [Function.comp_apply, MeasurableEquiv.symm_symm, ridgeReg_def, PiLp.norm_eq_of_L2,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs]
    have hscaled2 := hbase.comp_mul_left' hc_pos.ne'
    let C : ℝ := priorNormConst (ridgeReg (m := 1)) lam
    refine (hscaled2.const_mul (c⁻¹ * C⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
    · have hcont : Continuous g := by
        have heq : g = fun u : ℝ ↦
            (Real.exp (-lam * ((1 / 2 : ℝ) * ‖T u‖ ^ 2)) / C) * u := by
          ext u
          dsimp only [g, C]
          rw [priorDensity_def, ridgeReg_def]
        rw [heq]
        fun_prop
      exact hcont.aestronglyMeasurable
    · dsimp only [g, C]
      rw [priorDensity_def, ridgeReg_def, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos ((isHomogeneousReg_ridgeReg 1).priorNormConst_pos hlam), div_eq_mul_inv]
      have hnorm_T : ‖T u‖ ^ 2 = u ^ 2 := by
        rw [← hT_eq u, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      have habs_c : |c * u| = c * |u| := by rw [abs_mul, abs_of_pos hc_pos]
      have hsq_c : (c * u) ^ 2 = lam * u ^ 2 := by
        calc
          (c * u) ^ 2 = c ^ 2 * u ^ 2 := by ring
          _ = lam * u ^ 2 := by rw [hc_sq]
      rw [hnorm_T, habs_c, hsq_c]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hC_pos : 0 < priorNormConst (ridgeReg (m := 1)) lam :=
        (isHomogeneousReg_ridgeReg 1).priorNormConst_pos hlam
      have hcalc : c⁻¹ * (priorNormConst (ridgeReg (m := 1)) lam)⁻¹ *
          (c * |u| * Real.exp (-(1 / 2 : ℝ) * (lam * u ^ 2))) =
          Real.exp (-lam * ((1 / 2 : ℝ) * u ^ 2)) *
            (priorNormConst (ridgeReg (m := 1)) lam)⁻¹ * |u| := by
        have hexp_eq : -(1 / 2 : ℝ) * (lam * u ^ 2) = -lam * ((1 / 2 : ℝ) * u ^ 2) := by ring
        rw [hexp_eq]
        field_simp [hc_ne, hC_pos.ne']
      rw [hcalc]
  have hg_zero : (∫ u : ℝ, g u) = 0 := by
    have hneg : (∫ u : ℝ, g (-u)) = ∫ u : ℝ, g u :=
      MeasureTheory.integral_neg_eq_self g volume
    have hodd : (fun u : ℝ ↦ g (-u)) = fun u : ℝ ↦ -g u := by
      ext u
      dsimp only [g]
      rw [map_neg, priorDensity_def, priorDensity_def, (isHomogeneousReg_ridgeReg 1).hom.map_neg]
      ring
    rw [hodd, MeasureTheory.integral_neg] at hneg
    exact eq_zero_of_neg_eq hneg
  have hcomp1 : (∫ w : EuclideanSpace ℝ (Fin 1), priorDensity (ridgeReg (m := 1)) lam w • w) =
      ∫ x : Fin 1 → ℝ,
        priorDensity (ridgeReg (m := 1)) lam (MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x) •
          MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x := by
    simpa using (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ priorDensity (ridgeReg (m := 1)) lam w • w)).symm
  have hcomp2 : (∫ x : Fin 1 → ℝ,
        priorDensity (ridgeReg (m := 1)) lam (MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x) •
          MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x) =
      ∫ u : ℝ, priorDensity (ridgeReg (m := 1)) lam (T u) • T u := by
    have hc := hfu.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      (fun x : Fin 1 → ℝ ↦
        priorDensity (ridgeReg (m := 1)) lam (MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x) •
          MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x)
    refine hc.symm.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
    simp only [hT_eq]
  have hT_pull : (∫ u : ℝ, priorDensity (ridgeReg (m := 1)) lam (T u) • T u) =
      T (∫ u : ℝ, g u) := by
    have heq : (fun u : ℝ ↦ priorDensity (ridgeReg (m := 1)) lam (T u) • T u) =
        fun u : ℝ ↦ T (g u) := by
      ext u
      dsimp only [g, T]
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
    rw [heq, T.integral_comp_comm hg_int]
  rw [hcomp1, hcomp2, hT_pull, hg_zero, map_zero]

/-- For `h = ridgeReg (m := 1)` at `λ = 1`, `priorSecondMoment h 1 = (1 : ℝ) • I_1`. -/
theorem priorSecondMoment_ridgeReg_one :
    priorSecondMoment (ridgeReg (m := 1)) 1 = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [priorSecondMoment_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    priorDensity_def, one_mul, neg_mul, priorNormConst_ridgeReg_one, Nat.cast_one]
  have h2pi : (2 * Real.pi) ^ ((1 : ℝ) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow]
  have hpull : (∫ w : EuclideanSpace ℝ (Fin 1),
      Real.exp (-ridgeReg w) / Real.sqrt (2 * Real.pi) * (w.ofLp 0 * w.ofLp 0)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ w : EuclideanSpace ℝ (Fin 1), Real.exp (-ridgeReg w) * (w.ofLp 0 * w.ofLp 0) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    ring
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hfu := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hcomp1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-ridgeReg w) * (w.ofLp 0 * w.ofLp 0))
  have hcomp2 := hfu.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
    (fun x : Fin 1 → ℝ ↦
      Real.exp (-ridgeReg ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm x)) *
        (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm x).ofLp 0 *
          ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm x).ofLp 0))
  have heq : (fun u : ℝ ↦
      Real.exp (-ridgeReg ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u))) *
        (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm
          ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u)).ofLp 0 *
          ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.symm
            ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u)).ofLp 0)) =
      fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.funUnique_symm_apply, ridgeReg_def,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, MeasurableEquiv.coe_toLp, Real.norm_eq_abs, sq_abs]
    ring_nf
    rfl
  have hval : (∫ w : EuclideanSpace ℝ (Fin 1),
      Real.exp (-ridgeReg w) * (w.ofLp 0 * w.ofLp 0)) = Real.sqrt (2 * Real.pi) := by
    rw [← hcomp1]
    exact hcomp2.symm.trans (by rw [heq, integral_sq_mul_gaussian_one])
  rw [h2pi]
  exact hpull.trans (by rw [hval]; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne')

/-- When `n = m = 1`, `y = 0`, `Φ = 0`, and `h = ridgeReg`, the marginal likelihood is the
strictly positive constant `(2π)^(-1/2)` for every `λ > 0`. -/
theorem marginalLikelihood_zero_zero_ridge {lam : ℝ} (hlam : 0 < lam) :
    marginalLikelihood (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ridgeReg (m := 1)) lam = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
  rw [marginalLikelihood_def]
  have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦
      iidGaussianLikelihood (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ) w *
        priorDensity (ridgeReg (m := 1)) lam w) =
      fun w : EuclideanSpace ℝ (Fin 1) ↦
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * priorDensity (ridgeReg (m := 1)) lam w := by
    ext w
    simp [iidGaussianLikelihood_def]
  rw [heq, MeasureTheory.integral_const_mul,
    (isHomogeneousReg_ridgeReg 1).integral_priorDensity hlam, mul_one]

/-- **Counterexample 1 (Theorem 2 at `Φ = 0`)**: For `n = m = 1`, `y = 0`, `Φ = 0`, and
`h = ridgeReg`, `‖Φᵀ y‖₂ = 0 ≤ 0 = ‖Φ‖_F`, yet `Z(λ)` is constant on `(0, ∞)`, so neither
`IsEBDivergentMax Z` nor `∃ λ^*, IsEBUniqueMaximizer Z λ^*` holds. -/
theorem theorem2_counterexample_zero_design :
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let Phi : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z := marginalLikelihood y Phi (ridgeReg (m := 1))
    IsHomogeneousReg 2 (ridgeReg (m := 1)) ∧
      priorMean (ridgeReg (m := 1)) 1 = 0 ∧
      priorSecondMoment (ridgeReg (m := 1)) 1 = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ‖Matrix.toEuclideanLin Phiᵀ y‖ ≤ ‖Phi‖ ∧
      QuasiconcaveOn ℝ (Ioi (0 : ℝ)) Z ∧
      ¬ IsEBDivergentMax Z ∧
      ¬ ∃ lamStar, IsEBUniqueMaximizer Z lamStar := by
  dsimp only
  have hconst : ∀ lam ∈ Ioi (0 : ℝ),
      marginalLikelihood (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (ridgeReg (m := 1)) lam = (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
    fun _ hlam ↦ marginalLikelihood_zero_zero_ridge hlam
  refine ⟨isHomogeneousReg_ridgeReg 1, priorMean_ridgeReg_fin_one one_pos,
    priorSecondMoment_ridgeReg_one, by simp, ?_, ?_, ?_⟩
  · rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have hm : a • x + b • z ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hz ha hb hab
    rw [hconst x hx, hconst z hz, hconst _ hm, min_self]
  · intro hdiv
    rcases isEBDivergentMax_iff.mp hdiv with ⟨L, hlim, hlt⟩
    have hlim_c : Tendsto
        (marginalLikelihood (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (ridgeReg (m := 1))) atTop (𝓝 ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (marginalLikelihood_zero_zero_ridge hlam).symm
    have hEq : L = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := tendsto_nhds_unique hlim hlim_c
    have h1 := hlt 1 one_pos
    rw [marginalLikelihood_zero_zero_ridge one_pos, hEq] at h1
    exact lt_irrefl _ h1
  · rintro ⟨lamStar, hmax⟩
    rcases isEBUniqueMaximizer_iff.mp hmax with ⟨hpos, _, huniq⟩
    have h2 : lamStar + 1 = lamStar := huniq (lamStar + 1) (by linarith) (by
      rw [marginalLikelihood_zero_zero_ridge hpos,
        marginalLikelihood_zero_zero_ridge (by linarith : 0 < lamStar + 1)])
    linarith

/-! ### Counterexample 2: Theorem 2 fails at equality `‖Φᵀ y‖₂ = ‖Φ‖_F` with `Φ ≠ 0` -/

/-- Nonzero design matrix `Φ = !![2, 0; 0, 1]` in `ℝ^(2 × 2)` with `‖Φ‖_F = √5`. -/
def counterexamplePhi : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- Response vector `y = (0, √5)` in `EuclideanSpace ℝ (Fin 2)` satisfying
`‖Φᵀ y‖₂ = √5 = ‖Φ‖_F`. -/
def counterexampleY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt 5]

/-- Unfolding formula for `counterexamplePhi`. -/
theorem counterexamplePhi_def : counterexamplePhi = !![2, 0; 0, 1] := by
  rw [counterexamplePhi]

/-- Unfolding formula for `counterexampleY`. -/
theorem counterexampleY_def : counterexampleY = WithLp.toLp 2 ![0, Real.sqrt 5] := by
  rw [counterexampleY]

/-- `counterexamplePhi` is nonzero. -/
theorem counterexamplePhi_ne_zero : counterexamplePhi ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [counterexamplePhi_def] at h00

/-- Frobenius norm `‖counterexamplePhi‖_F = √5`. -/
theorem norm_counterexamplePhi : ‖counterexamplePhi‖ = Real.sqrt 5 := by
  have hsq : ‖counterexamplePhi‖ ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.sq_sqrt (by norm_num)]
    simp [counterexamplePhi_def]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Euclidean norm `‖counterexamplePhiᵀ counterexampleY‖₂ = √5`. -/
theorem norm_transpose_mul_counterexampleY :
    ‖Matrix.toEuclideanLin counterexamplePhiᵀ counterexampleY‖ = Real.sqrt 5 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have h0 : (Matrix.toEuclideanLin counterexamplePhiᵀ counterexampleY).ofLp 0 = 0 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, counterexamplePhi_def,
      counterexampleY_def]
  have h1 : (Matrix.toEuclideanLin counterexamplePhiᵀ counterexampleY).ofLp 1 = Real.sqrt 5 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, counterexamplePhi_def,
      counterexampleY_def]
  rw [h0, h1]
  simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma priorNormConst_ridgeReg_two :
    priorNormConst (ridgeReg (m := 2)) 1 = 2 * Real.pi := by
  rw [priorNormConst_def]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1 * ridgeReg w))
  have harrow := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hcomp2 := harrow.integral_comp (MeasurableEquiv.finTwoArrow.symm).measurableEmbedding
    (fun x : Fin 2 → ℝ ↦
      Real.exp (-1 * ridgeReg ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x)))
  have h12 : (∫ w : EuclideanSpace ℝ (Fin 2), Real.exp (-1 * ridgeReg w)) =
      ∫ p : ℝ × ℝ,
        Real.exp (-1 * ridgeReg ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm
          (MeasurableEquiv.finTwoArrow.symm p))) := by
    rw [← hcomp1]
    exact hcomp2.symm
  rw [h12]
  have heq : (fun p : ℝ × ℝ ↦
      Real.exp (-1 * ridgeReg ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm
        (MeasurableEquiv.finTwoArrow.symm p)))) =
      fun p : ℝ × ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) := by
    ext p
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.finTwoArrow_symm_apply, ridgeReg_def,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, MeasurableEquiv.coe_toLp, Fin.cons_zero,
      Fin.cons_one, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2)),
    integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, Real.mul_self_sqrt (by positivity)]

private lemma integral_counterexample_exp_neg_mapLoss {lam : ℝ} (hlam : 0 < lam) :
    (∫ w : EuclideanSpace ℝ (Fin 2),
      Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam w)) =
      (2 * Real.pi / Real.sqrt ((lam + 4) * (lam + 1))) *
        Real.exp (-5 * lam / (2 * (lam + 1))) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hlam4 : 0 < lam + 4 := by linarith
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp1 := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam w))
  have harrow := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hcomp2 := harrow.integral_comp (MeasurableEquiv.finTwoArrow.symm).measurableEmbedding
    (fun x : Fin 2 → ℝ ↦
      Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm x)))
  have h12 : (∫ w : EuclideanSpace ℝ (Fin 2),
      Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam w)) =
      ∫ p : ℝ × ℝ,
        Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam
          ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm
            (MeasurableEquiv.finTwoArrow.symm p))) := by
    rw [← hcomp1]
    exact hcomp2.symm
  rw [h12]
  have heq : (fun p : ℝ × ℝ ↦
      Real.exp (-mapLoss counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm
          (MeasurableEquiv.finTwoArrow.symm p)))) =
      fun p : ℝ × ℝ ↦
        Real.exp (-((lam + 4) / 2) * p.1 ^ 2) *
          (Real.exp (-5 * lam / (2 * (lam + 1))) *
            Real.exp (-((lam + 1) / 2) * (p.2 + (-Real.sqrt 5 / (lam + 1))) ^ 2)) := by
    ext p
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.finTwoArrow_symm_apply, mapLoss_def,
      ridgeReg_def]
    have hnorm_w :
        ‖MeasurableEquiv.toLp 2 (Fin 2 → ℝ) (Fin.cons p.1 (Fin.cons p.2 finZeroElim))‖ ^ 2 =
          p.1 ^ 2 + p.2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm_res :
        ‖counterexampleY - Matrix.toEuclideanLin counterexamplePhi
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ) (Fin.cons p.1 (Fin.cons p.2 finZeroElim)))‖ ^ 2 =
        (2 * p.1) ^ 2 + (Real.sqrt 5 - p.2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : (counterexampleY - Matrix.toEuclideanLin counterexamplePhi
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
            (Fin.cons p.1 (Fin.cons p.2 finZeroElim)))).ofLp 0 = -(2 * p.1) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          counterexamplePhi_def, counterexampleY_def]
        ring
      have h1 : (counterexampleY - Matrix.toEuclideanLin counterexamplePhi
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
            (Fin.cons p.1 (Fin.cons p.2 finZeroElim)))).ofLp 1 = Real.sqrt 5 - p.2 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          counterexamplePhi_def, counterexampleY_def]
      rw [h0, h1]
      simp [Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm_w, hnorm_res, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [hlam1.ne']
    rw [← sub_eq_zero]
    ring_nf
    rw [hsq5]
    ring
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ ↦ Real.exp (-((lam + 1) / 2) * t ^ 2)) (-Real.sqrt 5 / (lam + 1))
  rw [heq, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ Real.exp (-((lam + 4) / 2) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-5 * lam / (2 * (lam + 1))) *
        Real.exp (-((lam + 1) / 2) * (y + (-Real.sqrt 5 / (lam + 1))) ^ 2)),
    MeasureTheory.integral_const_mul, hshift,
    integral_gaussian ((lam + 4) / 2), integral_gaussian ((lam + 1) / 2)]
  have hdiv4 : Real.pi / ((lam + 4) / 2) = 2 * Real.pi / (lam + 4) := by
    field_simp [hlam4.ne']
  have hdiv1 : Real.pi / ((lam + 1) / 2) = 2 * Real.pi / (lam + 1) := by
    field_simp [hlam1.ne']
  rw [hdiv4, hdiv1]
  have hsqrt_prod : Real.sqrt (2 * Real.pi / (lam + 4)) * Real.sqrt (2 * Real.pi / (lam + 1)) =
      2 * Real.pi / Real.sqrt ((lam + 4) * (lam + 1)) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, Real.sqrt_div (by positivity),
      Real.sqrt_mul_self (by positivity)]
  calc
    Real.sqrt (2 * Real.pi / (lam + 4)) *
        (Real.exp (-5 * lam / (2 * (lam + 1))) * Real.sqrt (2 * Real.pi / (lam + 1)))
        = (Real.sqrt (2 * Real.pi / (lam + 4)) * Real.sqrt (2 * Real.pi / (lam + 1))) *
            Real.exp (-5 * lam / (2 * (lam + 1))) := by ring
    _ = (2 * Real.pi / Real.sqrt ((lam + 4) * (lam + 1))) *
          Real.exp (-5 * lam / (2 * (lam + 1))) := by rw [hsqrt_prod]

/-- Closed-form marginal likelihood for `counterexampleY`, `counterexamplePhi`, and
`ridgeReg (m := 2)` at any `λ > 0`:
`Z(λ) = (2π)^(-1) * (λ / √((λ + 4)(λ + 1))) * exp (-5λ / (2(λ + 1)))`. -/
theorem marginalLikelihood_counterexample_eq {lam : ℝ} (hlam : 0 < lam) :
    marginalLikelihood counterexampleY counterexamplePhi (ridgeReg (m := 2)) lam =
      (2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
        Real.exp (-5 * lam / (2 * (lam + 1))) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hlam4 : 0 < lam + 4 := by linarith
  rw [marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
    priorNormConst_eq_rpow_mul (isHomogeneousReg_ridgeReg 2) hlam, priorNormConst_ridgeReg_two,
    integral_counterexample_exp_neg_mapLoss hlam]
  have hnum_cast : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [hnum_cast, Real.rpow_neg_one, Real.rpow_neg_one]
  have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt ((lam + 4) * (lam + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hlam.ne', hpi_ne, hsqrt_ne]

private lemma hasDerivAt_marginalLikelihood_counterexample {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (marginalLikelihood counterexampleY counterexamplePhi (ridgeReg (m := 2)))
      ((2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
        Real.exp (-5 * lam / (2 * (lam + 1))) *
        ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2))) lam := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hlam4 : 0 < lam + 4 := by linarith
  let f : ℝ → ℝ := fun t ↦
    Real.log t - (1 / 2 : ℝ) * Real.log (t + 4) - (1 / 2 : ℝ) * Real.log (t + 1) -
      5 * t / (2 * (t + 1))
  let g : ℝ → ℝ := fun t ↦ (2 * Real.pi) ^ (-1 : ℝ) * Real.exp (f t)
  have heq :
      marginalLikelihood counterexampleY counterexamplePhi (ridgeReg (m := 2)) =ᶠ[𝓝 lam] g := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    have ht1 : 0 < t + 1 := by linarith
    have ht4 : 0 < t + 4 := by linarith
    rw [marginalLikelihood_counterexample_eq ht]
    dsimp only [g, f]
    have hsplit : Real.log t - (1 / 2 : ℝ) * Real.log (t + 4) - (1 / 2 : ℝ) * Real.log (t + 1) -
        5 * t / (2 * (t + 1)) =
        Real.log t + (-(1 / 2 : ℝ) * Real.log (t + 4) +
          (-(1 / 2 : ℝ) * Real.log (t + 1) + -5 * t / (2 * (t + 1)))) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log ht]
    have h4 : Real.exp (-(1 / 2 : ℝ) * Real.log (t + 4)) = (Real.sqrt (t + 4))⁻¹ := by
      have hm : -(1 / 2 : ℝ) * Real.log (t + 4) = Real.log (t + 4) * -((1 : ℝ) / 2) := by ring
      rw [hm, ← Real.rpow_def_of_pos ht4, Real.rpow_neg ht4.le, ← Real.sqrt_eq_rpow]
    have h1 : Real.exp (-(1 / 2 : ℝ) * Real.log (t + 1)) = (Real.sqrt (t + 1))⁻¹ := by
      have hm : -(1 / 2 : ℝ) * Real.log (t + 1) = Real.log (t + 1) * -((1 : ℝ) / 2) := by ring
      rw [hm, ← Real.rpow_def_of_pos ht1, Real.rpow_neg ht1.le, ← Real.sqrt_eq_rpow]
    rw [h4, h1, Real.sqrt_mul ht4.le]
    have hsq4 : Real.sqrt (t + 4) ≠ 0 := (Real.sqrt_pos.mpr ht4).ne'
    have hsq1 : Real.sqrt (t + 1) ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
    field_simp [hsq4, hsq1]
  have hd_log0 : HasDerivAt (fun t : ℝ ↦ Real.log t) (1 / lam) lam := by
    simpa using (hasDerivAt_id lam).log hlam.ne'
  have hd_log4 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t + 4))
      ((1 / 2 : ℝ) * (1 / (lam + 4))) lam := by
    have h := ((hasDerivAt_id lam).add (hasDerivAt_const lam 4)).log hlam4.ne'
    simp only [Pi.add_apply, id_eq, add_zero] at h
    exact h.const_mul (1 / 2 : ℝ)
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t + 1))
      ((1 / 2 : ℝ) * (1 / (lam + 1))) lam := by
    have h := ((hasDerivAt_id lam).add (hasDerivAt_const lam 1)).log hlam1.ne'
    simp only [Pi.add_apply, id_eq, add_zero] at h
    exact h.const_mul (1 / 2 : ℝ)
  have hd_rat : HasDerivAt (fun t : ℝ ↦ 5 * t / (2 * (t + 1))) (5 / (2 * (lam + 1) ^ 2)) lam := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 lam := by
      simpa using (hasDerivAt_id lam).const_mul (5 : ℝ)
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1)) 2 lam := by
      have h := ((hasDerivAt_id lam).add (hasDerivAt_const lam 1)).const_mul (2 : ℝ)
      simpa using h
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hlam1.ne']
    ring
  have hd_f : HasDerivAt f ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2)) lam := by
    refine (((hd_log0.sub hd_log4).sub hd_log1).sub hd_rat).congr_deriv ?_
    field_simp [hlam.ne', hlam4.ne', hlam1.ne']
    ring
  have hd_g : HasDerivAt g
      ((2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
        Real.exp (-5 * lam / (2 * (lam + 1))) *
        ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2))) lam := by
    have h1 := (hd_f.exp).const_mul ((2 * Real.pi) ^ (-1 : ℝ))
    have hval_g : g lam = (2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
        Real.exp (-5 * lam / (2 * (lam + 1))) :=
      (heq.eq_of_nhds).symm.trans (marginalLikelihood_counterexample_eq hlam)
    refine h1.congr_deriv ?_
    have hexp_f : (2 * Real.pi) ^ (-1 : ℝ) * Real.exp (f lam) =
        (2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
          Real.exp (-5 * lam / (2 * (lam + 1))) := hval_g
    calc
      (2 * Real.pi) ^ (-1 : ℝ) *
          (Real.exp (f lam) * ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2)))
          = ((2 * Real.pi) ^ (-1 : ℝ) * Real.exp (f lam)) *
              ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2)) := by ring
      _ = (2 * Real.pi) ^ (-1 : ℝ) * (lam / Real.sqrt ((lam + 4) * (lam + 1))) *
            Real.exp (-5 * lam / (2 * (lam + 1))) *
            ((8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2)) := by rw [hexp_f]
  exact hd_g.congr_of_eventuallyEq heq

/-- **Counterexample 2 (Theorem 2 at equality `‖Φᵀ y‖₂ = ‖Φ‖_F > 0`)**: For `n = 2, m = 2`,
`Φ = !![2, 0; 0, 1] ≠ 0`, `y = (0, √5)`, and `h = ridgeReg (m := 2)`, `‖Φᵀ y‖₂ ≤ ‖Φ‖_F` holds
(with equality `√5 = √5`), yet `Z(λ)` is quasiconcave on `(0, ∞)` with unique global maximizer
`λ^* = 8/7` (`IsEBUniqueMaximizer Z (8 / 7)`), refuting `λ̂ = ∞` (`¬ IsEBDivergentMax Z`). -/
theorem theorem2_counterexample_equality_nonzero_design :
    let Z := marginalLikelihood counterexampleY counterexamplePhi (ridgeReg (m := 2))
    counterexamplePhi ≠ 0 ∧
      ‖Matrix.toEuclideanLin counterexamplePhiᵀ counterexampleY‖ ≤ ‖counterexamplePhi‖ ∧
      QuasiconcaveOn ℝ (Ioi (0 : ℝ)) Z ∧
      IsEBUniqueMaximizer Z (8 / 7) ∧
      ¬ IsEBDivergentMax Z := by
  dsimp only
  let Z := marginalLikelihood counterexampleY counterexamplePhi (ridgeReg (m := 2))
  have hcont : ContinuousOn Z (Ioi 0) := fun lam hlam ↦
    (hasDerivAt_marginalLikelihood_counterexample
      hlam).differentiableAt.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn Z (Ioc 0 (8 / 7)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (8 / 7)) (hcont.mono Ioc_subset_Ioi_self)
      fun lam hlam ↦ ?_
    rw [interior_Ioc] at hlam
    rcases hlam with ⟨hlam0, hlam8⟩
    rw [(hasDerivAt_marginalLikelihood_counterexample hlam0).deriv]
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hsq : 0 < lam / Real.sqrt ((lam + 4) * (lam + 1)) :=
      div_pos hlam0 (Real.sqrt_pos.mpr (by positivity))
    have hexp : 0 < Real.exp (-5 * lam / (2 * (lam + 1))) := Real.exp_pos _
    have hrat : 0 < (8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2) :=
      div_pos (by linarith) (by positivity)
    exact mul_pos (mul_pos (mul_pos hpi hsq) hexp) hrat
  have hanti : StrictAntiOn Z (Ici (8 / 7)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (8 / 7))
      (hcont.mono (Ici_subset_Ioi.mpr (by norm_num : (0 : ℝ) < 8 / 7))) fun lam hlam ↦ ?_
    rw [interior_Ici] at hlam
    have hlam_gt : 8 / 7 < lam := hlam
    have hlam0 : 0 < lam := by linarith
    rw [(hasDerivAt_marginalLikelihood_counterexample hlam0).deriv]
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hsq : 0 < lam / Real.sqrt ((lam + 4) * (lam + 1)) :=
      div_pos hlam0 (Real.sqrt_pos.mpr (by positivity))
    have hexp : 0 < Real.exp (-5 * lam / (2 * (lam + 1))) := Real.exp_pos _
    have hrat : (8 - 7 * lam) / (2 * lam * (lam + 4) * (lam + 1) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hpi hsq) hexp) hrat
  have hmax : IsEBUniqueMaximizer Z (8 / 7) := by
    refine isEBUniqueMaximizer_iff.mpr ⟨by norm_num, fun lam hlam ↦ ?_, fun lam hlam hge ↦ ?_⟩
    · rcases le_or_gt lam (8 / 7) with hle | hgt
      · exact hmono.monotoneOn ⟨hlam, hle⟩ ⟨by norm_num, le_rfl⟩ hle
      · exact hanti.antitoneOn (le_refl (8 / 7)) hgt.le hgt.le
    · rcases lt_trichotomy lam (8 / 7) with hlt | heq | hgt
      · exact absurd (hmono ⟨hlam, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt) hge.not_gt
      · exact heq
      · exact absurd (hanti (le_refl (8 / 7)) hgt.le hgt) hge.not_gt
  refine ⟨counterexamplePhi_ne_zero, ?_,
    quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn hmono.monotoneOn hanti.antitoneOn, hmax, ?_⟩
  · rw [norm_transpose_mul_counterexampleY, norm_counterexamplePhi]
  · intro hdiv
    exact hdiv.not_exists_maximizer ⟨8 / 7, by norm_num, (isEBUniqueMaximizer_iff.mp hmax).2.1⟩

/-! ### Counterexample 3: Stationary-point non-uniqueness for quasiconcave functions -/

/-- Smooth quasiconcave polynomial `P(λ) = -(1/4)λ^4 + (4/3)λ^3 - (5/2)λ^2 + 2λ` on `(0, ∞)`
with derivative `(λ - 1)^2 (2 - λ)`. -/
def polyQuasiconcaveCounterexample (lam : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * lam ^ 4 + (4 / 3 : ℝ) * lam ^ 3 - (5 / 2 : ℝ) * lam ^ 2 + 2 * lam

/-- Unfolding formula for `polyQuasiconcaveCounterexample`. -/
theorem polyQuasiconcaveCounterexample_def (lam : ℝ) :
    polyQuasiconcaveCounterexample lam =
      -(1 / 4 : ℝ) * lam ^ 4 + (4 / 3 : ℝ) * lam ^ 3 - (5 / 2 : ℝ) * lam ^ 2 + 2 * lam := by
  rw [polyQuasiconcaveCounterexample]

/-- Exact derivative `P'(λ) = (λ - 1)^2 * (2 - λ)` for all `λ : ℝ`. -/
theorem hasDerivAt_polyQuasiconcaveCounterexample (lam : ℝ) :
    HasDerivAt polyQuasiconcaveCounterexample ((lam - 1) ^ 2 * (2 - lam)) lam := by
  have h4 := ((hasDerivAt_id lam).pow 4).const_mul (-(1 / 4 : ℝ))
  have h3 := ((hasDerivAt_id lam).pow 3).const_mul (4 / 3 : ℝ)
  have h2 := ((hasDerivAt_id lam).pow 2).const_mul (5 / 2 : ℝ)
  have h1 := (hasDerivAt_id lam).const_mul (2 : ℝ)
  have hsum := ((h4.add h3).sub h2).add h1
  have heq : polyQuasiconcaveCounterexample = fun x : ℝ ↦
      -(1 / 4 : ℝ) * x ^ 4 + (4 / 3 : ℝ) * x ^ 3 - (5 / 2 : ℝ) * x ^ 2 + 2 * x :=
    funext polyQuasiconcaveCounterexample_def
  rw [heq]
  refine hsum.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat]
  ring

/-- **Counterexample 3 (Theorem 2, line 379 stationary-point characterization)**:
`polyQuasiconcaveCounterexample` is quasiconcave on `(0, ∞)` and has unique global maximizer
`λ^* = 2` (`IsEBUniqueMaximizer`), yet `deriv P 1 = 0` as well as `deriv P 2 = 0`. -/
theorem theorem2_counterexample_stationary_point :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) polyQuasiconcaveCounterexample ∧
      IsEBUniqueMaximizer polyQuasiconcaveCounterexample 2 ∧
      deriv polyQuasiconcaveCounterexample 1 = 0 ∧
      deriv polyQuasiconcaveCounterexample 2 = 0 := by
  have hcont : ContinuousOn polyQuasiconcaveCounterexample (Ioi 0) := fun lam _ ↦
    (hasDerivAt_polyQuasiconcaveCounterexample lam).differentiableAt.continuousAt.continuousWithinAt
  have hmono1 : StrictMonoOn polyQuasiconcaveCounterexample (Ioc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) (hcont.mono Ioc_subset_Ioi_self)
      fun lam hlam ↦ ?_
    rw [interior_Ioc] at hlam
    rcases hlam with ⟨_, hlt1⟩
    rw [(hasDerivAt_polyQuasiconcaveCounterexample lam).deriv]
    have hsq : 0 < (lam - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact mul_pos hsq (by linarith)
  have hmono2 : StrictMonoOn polyQuasiconcaveCounterexample (Icc 1 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 2)
      (hcont.mono fun x hx ↦ zero_lt_one.trans_le hx.1) fun lam hlam ↦ ?_
    rw [interior_Icc] at hlam
    rcases hlam with ⟨hgt1, hlt2⟩
    rw [(hasDerivAt_polyQuasiconcaveCounterexample lam).deriv]
    have hsq : 0 < (lam - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact mul_pos hsq (by linarith)
  have hmono : StrictMonoOn polyQuasiconcaveCounterexample (Ioc 0 2) := by
    intro x hx y hy hxy
    rcases le_or_gt y 1 with hy1 | hy1
    · exact hmono1 ⟨hx.1, hxy.le.trans hy1⟩ ⟨hy.1, hy1⟩ hxy
    · rcases le_or_gt 1 x with hx1 | hx1
      · exact hmono2 ⟨hx1, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
      · exact (hmono1 ⟨hx.1, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1).trans
          (hmono2 ⟨le_rfl, one_le_two⟩ ⟨hy1.le, hy.2⟩ hy1)
  have hanti : StrictAntiOn polyQuasiconcaveCounterexample (Ici 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 2)
      (hcont.mono (Ici_subset_Ioi.mpr (by norm_num : (0 : ℝ) < 2))) fun lam hlam ↦ ?_
    rw [interior_Ici] at hlam
    have hlam_gt2 : 2 < lam := hlam
    rw [(hasDerivAt_polyQuasiconcaveCounterexample lam).deriv]
    have hsq : 0 < (lam - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact mul_neg_of_pos_of_neg hsq (by linarith)
  have hmax : IsEBUniqueMaximizer polyQuasiconcaveCounterexample 2 := by
    refine isEBUniqueMaximizer_iff.mpr ⟨by norm_num, fun lam hlam ↦ ?_, fun lam hlam hge ↦ ?_⟩
    · rcases le_or_gt lam 2 with hle | hgt
      · exact hmono.monotoneOn ⟨hlam, hle⟩ ⟨by norm_num, le_rfl⟩ hle
      · exact hanti.antitoneOn (le_refl 2) hgt.le hgt.le
    · rcases lt_trichotomy lam 2 with hlt | heq | hgt
      · exact absurd (hmono ⟨hlam, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt) hge.not_gt
      · exact heq
      · exact absurd (hanti (le_refl 2) hgt.le hgt) hge.not_gt
  refine ⟨quasiconcaveOn_Ioi_of_monotoneOn_antitoneOn hmono.monotoneOn hanti.antitoneOn,
    hmax, ?_, ?_⟩
  · rw [(hasDerivAt_polyQuasiconcaveCounterexample 1).deriv]
    ring
  · rw [(hasDerivAt_polyQuasiconcaveCounterexample 2).deriv]
    ring


end Papers.arxiv_2501_11280

end
