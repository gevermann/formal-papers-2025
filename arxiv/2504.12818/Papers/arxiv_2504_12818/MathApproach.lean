module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12818.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Mathematical Approach: Phase Integrals and Renormalization

Section 2 (`34_eng.tex:120-308`, Lemmas 1–3, Example 2, Remarks 2–7, Theorem 1) of A. V. Ivanov's
*An etude on a renormalization* (`arXiv:2504.12818`), under standard Lean axioms.

## Main declarations

- Infinite Gaussian product: `gaussianCoordMeasure_integral`,
  `phiFin_eq_integral_gaussianProductMeasure`, `gaussianCoordIntegral_tail_hasProd`,
  `phiFin_eq_mul_tail_tprod`.
- Polar forms: `one_sub_I_mul_div_eq_polar`, `one_sub_I_mul_div_cpow_neg_half`,
  `phiFinC_eq_prod_cpow`, `phiFin_eq_prod_cpow`, `phiFin_eq_fFin_mul_cexp_gFin`, `phiFin_at_zero`.
- Asymptotics & `L^p`: `arctan_sub_self_eq_integral`, `abs_arctan_sub_self_le`,
  `abs_gFin_sub_sum_le`, `hasProd_fLim`, `tendsto_fFin`, `fLim_ge_exp`, `fLim_pos`, `fLim_le_one`,
  `fLim_le_fFin`, `fLim_lt_fFin_succ_lt_fFin_lt_one`, `fLim_rpow_integrable`, `fLim_memLp`,
  `tendsto_gFin`, `bddAbove_gFin_iff_inBClass1`, `tendsto_gFin_iff_inBClass1`, `tendsto_phiFin`,
  `tendsto_phiFin_iff_inBClass1`.
- Regularization & renorm: `indicator_Icc_not_continuousOn`, `canonicalRegularizingData`,
  `tendsto_tsum_invRegBeta_of_inBClass1`, `gRenorm`, `phiRenorm`, `fInvLim_invRegBeta_tendsto`,
  `tendstoUniformlyOn_prod_cpow_invRegBeta`, `hasPhiInvLim_invRegBeta`, `tendsto_bSum_invRegBeta`,
  `tendsto_phiInvLim_renorm`, `isRenormalizablePhi_of_inBClass2`,
  `phiRenorm_eq_phiLim_of_inBClass1`.

## Source correspondence & errata

`34_eng.tex:120-290` (`\label{34-r-1,34-l-3,34-l-1,34-l-2,34-e-8,34-r-2,34-r-12,34-t-1}`,
`\eqref{34-2}`–`\eqref{34-19}`). Since `[0, a].indicator 1` in `\label{34-e-8}` is discontinuous
(`indicator_Icc_not_continuousOn`), `canonicalRegularizingData` uses `(1 + x ^ 2)⁻¹`.
`\label{34-r-2}` gives `tendsto_tsum_invRegBeta_of_inBClass1`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex
open scoped NNReal ENNReal

/-! ## Infinite product Gaussian representation -/

/-- Reduction of `gaussianCoordMeasure βj` integral to Lebesgue density integration. -/
theorem gaussianCoordMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {βj : ℝ} (hβ : 0 < βj) (f : ℝ → E) : ∫ x, f x ∂(gaussianCoordMeasure βj) =
      ∫ x, ((Real.sqrt (Real.pi / βj))⁻¹ * Real.exp (-βj * x ^ 2)) • f x := by
  rw [gaussianCoordMeasure_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul
    (mt toNNReal_eq_zero.mp (by positivity : (0 : ℝ) < (2 * βj)⁻¹).not_ge)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [ProbabilityTheory.gaussianPDFReal_def, coe_toNNReal _ (by positivity)]; dsimp only
  rw [show 2 * π * (2 * βj)⁻¹ = π / βj by field_simp,
    show -(x - 0) ^ 2 / (2 * (2 * βj)⁻¹) = -βj * x ^ 2 by field_simp; ring]

/-- Finite-dimensional phase observable `Φ_n(s, β)` via `gaussianProductMeasure β`. -/
theorem phiFin_eq_integral_gaussianProductMeasure (n : ℕ) (s : ℝ) {β : ℕ → ℝ}
    (hβ : ∀ j, 0 < β j) : phiFin n s β = ∫ a, Complex.exp (Complex.I * (s : ℂ) *
      (actionNormSq (seqProj n a) : ℂ)) ∂(gaussianProductMeasure β) := by
  let S := Finset.range n; let f : ℝ → ℂ := fun x ↦ Complex.exp (I * (s : ℂ) * (x : ℂ) ^ 2)
  have hg : AEStronglyMeasurable (fun y : S → ℝ ↦ ∏ i : S, f (y i))
      (Measure.pi fun i : S ↦ gaussianCoordMeasure (β i.1)) :=
    (Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop).aestronglyMeasurable
  rw [show (fun a ↦ Complex.exp (I * (s : ℂ) * (actionNormSq (seqProj n a) : ℂ))) =
      fun a ↦ ∏ i : S, f (S.restrict a i) from funext fun a ↦ (by
        rw [actionNormSq_seqProj]; push_cast; rw [Finset.mul_sum, Complex.exp_sum]
        exact (Finset.prod_coe_sort S fun j ↦ f (a j)).symm), gaussianProductMeasure_def,
    integral_restrict_infinitePi (μ := fun j ↦ gaussianCoordMeasure (β j)) (s := S) hg,
    integral_fintype_prod_eq_prod (fun (_ : S) ↦ f), Finset.prod_coe_sort S
      (fun j ↦ ∫ x, f x ∂gaussianCoordMeasure (β j)), phiFin_def, phiFinC_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [gaussianCoordMeasure_integral (hβ j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_); dsimp only [f]
  rw [real_smul, ofReal_mul, ofReal_inv, ofReal_exp, mul_assoc ((√(π / β j) : ℝ) : ℂ)⁻¹,
    ← Complex.exp_add]; congr 2; push_cast; ring

/-- Tail Gaussian product over `n ≤ j` converges to `1`. -/
theorem gaussianCoordIntegral_tail_hasProd (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    HasProd (fun j : {j : ℕ // n ≤ j} ↦ ∫ a : ℝ, ((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j.1 : ℂ) * (a : ℂ) ^ 2)) 1 := by
  have h (j : {j : ℕ // n ≤ j}) : ∫ a : ℝ, ((√(π / β j.1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j.1 : ℂ) * (a : ℂ) ^ 2) = 1 := by
    simp_rw [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_inv, ← ofReal_mul]
    rw [integral_complex_ofReal, integral_const_mul, integral_gaussian (β j.1),
      inv_mul_cancel₀ (sqrt_pos.mpr (div_pos pi_pos (hβ j.1))).ne', ofReal_one]
  simp_rw [h]; exact hasProd_one

/-- Factorization of `phiFin n s β` into finite active factors and unit tail product. -/
theorem phiFin_eq_mul_tail_tprod (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : phiFin n s β =
    (∏ j ∈ Finset.range n, ∫ a : ℝ, ((Real.sqrt (Real.pi / β j) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j : ℂ) * (a : ℂ) ^ 2 + Complex.I * (s : ℂ) * (a : ℂ) ^ 2)) *
    ∏' j : {j : ℕ // n ≤ j}, ∫ a : ℝ, ((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j.1 : ℂ) * (a : ℂ) ^ 2) := by
  rw [phiFin_def, phiFinC_def, (gaussianCoordIntegral_tail_hasProd n hβ).tprod_eq, mul_one]

/-! ## Explicit Gaussian evaluation and polar factorization -/

private lemma one_sub_I_mul_eq_polar (v : ℝ) : (1 : ℂ) - I * (v : ℂ) =
    (√(1 + v ^ 2) : ℂ) * Complex.exp (-I * (arctan v : ℂ)) := by
  have hr : 0 < √(1 + v ^ 2) := sqrt_pos.mpr (by positivity)
  rw [show -I * (arctan v : ℂ) = ((-arctan v : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, cos_arctan, sin_arctan]; push_cast; field_simp [hr.ne']; ring
private lemma one_sub_I_mul_cpow_neg_half (v : ℝ) : ((1 : ℂ) - I * (v : ℂ)) ^ (-(1 : ℂ) / 2) =
    (((1 + v ^ 2) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (I * (arctan v : ℂ) / 2) := by
  rw [one_sub_I_mul_eq_polar v]; set r := √(1 + v ^ 2)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)),
    log_ofReal_mul hr (exp_ne_zero _), Complex.log_exp
      (by simp; linarith [arctan_lt_pi_div_two v, pi_pos])
      (by simp; linarith [neg_pi_div_two_lt_arctan v, pi_pos]),
    show ((Real.log r : ℂ) + -I * (arctan v : ℂ)) * (-(1 : ℂ) / 2) =
      ((Real.log r * (-(1 : ℝ) / 2) : ℝ) : ℂ) + I * (arctan v : ℂ) / 2 by push_cast; ring,
    Complex.exp_add, ← ofReal_exp, rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2),
    show r = (1 + v ^ 2) ^ (1 / 2 : ℝ) from sqrt_eq_rpow _, Real.log_rpow (by positivity)]
  congr 3; ring
/-- Polar factorization of `1 - i * s / b` for `b ≠ 0`. -/
theorem one_sub_I_mul_div_eq_polar (s : ℝ) {b : ℝ} (hb : b ≠ 0) : (1 : ℂ) - Complex.I * (s : ℂ) /
    (b : ℂ) = (Real.sqrt (1 + s ^ 2 / b ^ 2) : ℂ) * Complex.exp (-Complex.I *
      (Real.arctan (s / b) : ℂ)) := by
  simpa [div_pow, show (1 : ℂ) - I * (s : ℂ) / (b : ℂ) = 1 - I * ((s / b : ℝ) : ℂ) by
    push_cast; field_simp [hb]] using one_sub_I_mul_eq_polar (s / b)
/-- Polar factorization of `(1 - i * s / b) ^ (-1 / 2)` for `b ≠ 0`. -/
theorem one_sub_I_mul_div_cpow_neg_half (s : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ((1 : ℂ) - Complex.I * (s : ℂ) / (b : ℂ)) ^ (-(1 : ℂ) / 2) = (((1 + s ^ 2 / b ^ 2) ^
      (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.arctan (s / b) : ℂ) / 2) := by
  simpa [div_pow, show (1 : ℂ) - I * (s : ℂ) / (b : ℂ) = 1 - I * ((s / b : ℝ) : ℂ) by
    push_cast; field_simp [hb]] using one_sub_I_mul_cpow_neg_half (s / b)
private lemma gaussianFactor_eq_cpow {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : -b < s.im) :
    ∫ a : ℝ, ((√(π / b) : ℝ) : ℂ)⁻¹ * Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 +
      I * s * (a : ℂ) ^ 2) = ((1 : ℂ) - I * s / (b : ℂ)) ^ (-(1 : ℂ) / 2) := by
  let w : ℂ := (b : ℂ) - I * s; let z : ℂ := 1 - I * s / (b : ℂ)
  have hw_re : 0 < w.re := by simp [w]; linarith
  have hz_re : 0 < z.re := by
    rw [show z = w / (b : ℂ) by dsimp [z, w]; field_simp [hb.ne'], div_ofReal_re]
    exact div_pos hw_re hb
  have hz_ne : z ≠ 0 := fun hz ↦ by rw [hz, zero_re] at hz_re; exact hz_re.false
  have hpb : 0 < π / b := div_pos pi_pos hb
  have hsplit : (((π / b : ℝ) : ℂ) * z⁻¹) ^ ((1 : ℂ) / 2) =
      ((√(π / b) : ℝ) : ℂ) * (z⁻¹) ^ ((1 : ℂ) / 2) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hpb.ne') (inv_ne_zero hz_ne)),
      log_ofReal_mul hpb (inv_ne_zero hz_ne), ofReal_log hpb.le, add_mul, Complex.exp_add,
      ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpb.ne'),
      ← cpow_def_of_ne_zero (inv_ne_zero hz_ne), show ((π / b : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
        (√(π / b) : ℂ) by rw [sqrt_eq_rpow, ofReal_cpow hpb.le]; norm_num]
  rw [integral_const_mul, show (fun a : ℝ ↦ Complex.exp (-(b : ℂ) * (a : ℂ) ^ 2 +
      I * s * (a : ℂ) ^ 2)) = fun a : ℝ ↦ Complex.exp (-w * (a : ℂ) ^ 2) from funext fun _ ↦
      congrArg Complex.exp (by dsimp [w]; ring), integral_gaussian_complex hw_re, show (π : ℂ) /
      w = ((π / b : ℝ) : ℂ) * z⁻¹ by dsimp [z, w]; push_cast; field_simp [hb.ne'], hsplit,
    ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (sqrt_pos.mpr hpb).ne'), one_mul,
    inv_cpow _ _ (fun hpi ↦ by linarith [(arg_eq_pi_iff.mp hpi).1]), ← cpow_neg, neg_div]
/-- Analytic continuation product representation of `phiFinC n s β` for `Im(s) > -specMin β`. -/
theorem phiFinC_eq_prod_cpow (n : ℕ) {k : ℕ} {β : ℕ → ℝ} (hβ : InBClass k β) {s : ℂ}
    (hs : -specMin β < s.im) : phiFinC n s β = ∏ j ∈ Finset.range n,
      (1 - Complex.I * s / (β j : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [phiFinC_def]; exact Finset.prod_congr rfl fun j _ ↦
    gaussianFactor_eq_cpow (hβ.pos j) (by linarith [specMin_le hβ j])
/-- Closed-form product representation of `phiFin n s β`. -/
theorem phiFin_eq_prod_cpow (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : phiFin n s β =
    ∏ j ∈ Finset.range n, (1 - Complex.I * (s : ℂ) / (β j : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [phiFin_def, phiFinC_def]; exact Finset.prod_congr rfl fun j _ ↦
    gaussianFactor_eq_cpow (hβ j) (by rw [ofReal_im]; linarith [hβ j])
/-- Polar modulus-phase decomposition `phiFin n s β = fFin n s β * exp (i * gFin n s β / 2)`. -/
theorem phiFin_eq_fFin_mul_cexp_gFin (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    phiFin n s β = (fFin n s β : ℂ) * Complex.exp (Complex.I * (gFin n s β : ℂ) / 2) := by
  rw [phiFin_eq_prod_cpow n s hβ]; simp_rw [fun j ↦ one_sub_I_mul_div_cpow_neg_half s (hβ j).ne']
  rw [Finset.prod_mul_distrib, fFin_def, gFin_def]; push_cast
  rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]
@[simp] theorem phiFin_at_zero (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : phiFin n 0 β = 1 := by
  rw [phiFin_eq_fFin_mul_cexp_gFin n 0 hβ]; simp

/-! ## Asymptotics, `L^p` integrability, and convergence criteria -/

/-- Exact integral remainder `arctan v - v = -v^3 ∫_0^1 t^2 / (1 + v^2 t^2) dt`. -/
theorem arctan_sub_self_eq_integral (v : ℝ) :
    Real.arctan v - v = -v ^ 3 * ∫ t in (0 : ℝ)..1, t ^ 2 / (1 + v ^ 2 * t ^ 2) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ v / (1 + v ^ 2 * t ^ 2)) volume 0 1 :=
    (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_pow 2)))
      fun t ↦ (by positivity : (0 : ℝ) < 1 + v ^ 2 * t ^ 2).ne').intervalIntegrable 0 1
  have harctan : ∫ t in (0 : ℝ)..1, v / (1 + v ^ 2 * t ^ 2) = arctan v := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      ((hasDerivAt_arctan (v * t)).comp t (hasDerivAt_const_mul v)).congr_deriv (by ring)) hint1
  rw [show arctan v - v = ∫ t in (0 : ℝ)..1, (v / (1 + v ^ 2 * t ^ 2) - v) by
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, harctan]; simp,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    have hp : 1 + v ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp [hp]; ring
/-- Cubic bound `|arctan v - v| ≤ |v|^3 / 3`. -/
theorem abs_arctan_sub_self_le (v : ℝ) : |Real.arctan v - v| ≤ |v| ^ 3 / 3 := by
  rw [arctan_sub_self_eq_integral, abs_mul, abs_neg, abs_pow,
    abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity)]
  have hmono : ∫ t in (0 : ℝ)..1, t ^ 2 / (1 + v ^ 2 * t ^ 2) ≤ ∫ t in (0 : ℝ)..1, t ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one (((continuous_pow 2).div (continuous_const.add
      (continuous_const.mul (continuous_pow 2))) fun t ↦ (by positivity : (0 : ℝ) < 1 +
      v ^ 2 * t ^ 2).ne').intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1)
      fun t _ ↦ div_le_self (sq_nonneg t) (by linarith [mul_nonneg (sq_nonneg v) (sq_nonneg t)])
  linarith [mul_le_mul_of_nonneg_left (hmono.trans_eq (by norm_num [integral_pow] :
    (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3)) (pow_nonneg (abs_nonneg v) 3)]
private lemma abs_arctan_sub_mul_le {β : ℕ → ℝ} (hβ : InBClass 2 β) {s u : ℝ} {j : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (β j)⁻¹) :
    |arctan (s * u) - s * u| ≤ |s| ^ 3 / (3 * specMin β) * (β j)⁻¹ ^ 2 := by
  have hsu : |s * u| ≤ |s| * (β j)⁻¹ := by rw [abs_mul, abs_of_nonneg hu0]; gcongr
  have hinv := inv_anti₀ (specMin_pos hβ) (specMin_le hβ j)
  refine (abs_arctan_sub_self_le _).trans ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hsu 3) (by positivity)).trans ?_)
  calc (|s| * (β j)⁻¹) ^ 3 / 3 = (|s| ^ 3 / 3) * (β j)⁻¹ * (β j)⁻¹ ^ 2 := by ring
    _ ≤ (|s| ^ 3 / 3) * (specMin β)⁻¹ * (β j)⁻¹ ^ 2 := by gcongr
    _ = |s| ^ 3 / (3 * specMin β) * (β j)⁻¹ ^ 2 := by ring
/-- Uniform bound on `|gFin n s β - s * ∑ j ∈ Finset.range n, (β j)⁻¹|` for `β ∈ B_2`. -/
theorem abs_gFin_sub_sum_le (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    |gFin n s β - s * ∑ j ∈ Finset.range n, (β j)⁻¹| ≤ |s| ^ 3 * bSum 2 β / (3 * specMin β) := by
  rw [gFin_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Finset.range n, |arctan (s / β j) - s * (β j)⁻¹| ≤
      ∑ j ∈ Finset.range n, |s| ^ 3 / (3 * specMin β) * (β j)⁻¹ ^ 2 := Finset.sum_le_sum fun j _ ↦
    by simpa [div_eq_mul_inv] using abs_arctan_sub_mul_le hβ (inv_nonneg.mpr (hβ.pos j).le) le_rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans ?_)
  rw [← Finset.mul_sum, bSum_def, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hβ.summable.sum_le_tsum _ fun _ _ ↦ by positivity)
    (div_nonneg (by positivity) (by linarith [specMin_pos hβ]))

private lemma abs_log_fInvTerm_le (s u : ℝ) :
    |Real.log ((1 + s ^ 2 * u ^ 2) ^ (-(1 : ℝ) / 4))| ≤ s ^ 2 / 4 * u ^ 2 := by
  have hp : 0 < 1 + s ^ 2 * u ^ 2 := by positivity
  rw [Real.log_rpow hp, abs_mul, abs_of_nonpos (by norm_num : (-(1 : ℝ) / 4) ≤ 0), abs_of_nonneg
    (Real.log_nonneg (by linarith [sq_nonneg (s * u)]))]; linarith [Real.log_le_sub_one_of_pos hp]
private lemma summable_log_fInvTerm {s : ℝ} {u : ℕ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    Summable (fun j ↦ Real.log ((1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4))) :=
  Summable.of_norm_bounded (hu.mul_left (s ^ 2 / 4)) fun j ↦
    (Real.norm_eq_abs _).symm ▸ abs_log_fInvTerm_le s (u j)
private lemma fInvLim_eq_exp_tsum_log {s : ℝ} {u : ℕ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    fInvLim s u = Real.exp (∑' j, Real.log ((1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4))) := by
  rw [fInvLim_def]; exact (rexp_tsum_eq_tprod (fun _ ↦ rpow_pos_of_pos (by positivity) _)
    (summable_log_fInvTerm hu)).symm
private lemma fInvLim_ge_exp_of_summable (s : ℝ) {u : ℕ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    Real.exp (-s ^ 2 * (∑' j, (u j) ^ 2) / 4) ≤ fInvLim s u := by
  rw [fInvLim_eq_exp_tsum_log hu, show -s ^ 2 * (∑' j, (u j) ^ 2) / 4 = ∑' j, (-(s ^ 2 / 4)) *
    (u j) ^ 2 by rw [tsum_mul_left]; ring]
  refine Real.exp_le_exp.mpr
    ((hu.mul_left _).tsum_le_tsum (fun j ↦ ?_) (summable_log_fInvTerm hu))
  rw [Real.log_rpow (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s ^ 2 * (u j) ^ 2)]
private lemma fInvLim_le_one_of_summable (s : ℝ) {u : ℕ → ℝ} (hu : Summable (fun j ↦ (u j) ^ 2)) :
    fInvLim s u ≤ 1 := by
  rw [fInvLim_eq_exp_tsum_log hu, Real.exp_le_one_iff]
  exact tsum_nonpos fun j ↦ by
    rw [Real.log_rpow (by positivity)]
    linarith [Real.log_nonneg (by linarith [sq_nonneg (s * u j)] : 1 ≤ 1 + s ^ 2 * (u j) ^ 2)]
/-- Infinite product convergence of `(1 + s ^ 2 / (β j) ^ 2) ^ (-1 / 4)` to `fLim s β`. -/
theorem hasProd_fLim (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    HasProd (fun j : ℕ ↦ (1 + s ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4)) (fLim s β) := by
  simpa only [fLim_eq_fInvLim, fInvLim_def, div_eq_mul_inv, inv_pow] using
    (multipliable_of_summable_log (fun _ ↦ rpow_pos_of_pos (by positivity) _)
      (summable_log_fInvTerm (s := s) hβ.summable)).hasProd
/-- Convergence of finite modulus products `fFin n s β` to `fLim s β`. -/
theorem tendsto_fFin (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    Tendsto (fun n ↦ fFin n s β) atTop (𝓝 (fLim s β)) := by
  simpa only [fFin_def] using (hasProd_fLim s hβ).tendsto_prod_nat
/-- Lower bound `exp (-s^2 * bSum 2 β / 4) ≤ fLim s β` for `β ∈ B_2`. -/
theorem fLim_ge_exp (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    Real.exp (-s ^ 2 * bSum 2 β / 4) ≤ fLim s β := by
  rw [fLim_eq_fInvLim, bSum_def]; exact fInvLim_ge_exp_of_summable s hβ.summable
/-- Strict positivity `0 < fLim s β` for `β ∈ B_2`. -/
theorem fLim_pos (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) : 0 < fLim s β :=
  (Real.exp_pos _).trans_le (fLim_ge_exp s hβ)
/-- Upper bound `fLim s β ≤ 1` for `β ∈ B_2`. -/
theorem fLim_le_one (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) : fLim s β ≤ 1 := by
  rw [fLim_eq_fInvLim]; exact fInvLim_le_one_of_summable s hβ.summable
private lemma fFin_antitone (s : ℝ) (β : ℕ → ℝ) : Antitone (fun n ↦ fFin n s β) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [fFin_succ]; exact mul_le_of_le_one_right (fFin_pos n s β).le
      (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num))
/-- Monotonicity bound `fLim s β ≤ fFin n s β` for `β ∈ B_2`. -/
lemma fLim_le_fFin (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) : fLim s β ≤ fFin n s β :=
  le_of_tendsto_of_tendsto (tendsto_fFin s hβ) tendsto_const_nhds
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ fFin_antitone s β hm⟩)
/-- Strict chain `0 < fLim s β < fFin (n+1) s β < fFin n s β < 1` for `1 ≤ n`, `s ≠ 0`, `B_2`. -/
theorem fLim_lt_fFin_succ_lt_fFin_lt_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0)
    {β : ℕ → ℝ} (hβ : InBClass 2 β) : 0 < fLim s β ∧ fLim s β < fFin (n + 1) s β ∧
      fFin (n + 1) s β < fFin n s β ∧ fFin n s β < 1 := by
  have hstep (m : ℕ) : fFin (m + 1) s β < fFin m s β := by
    rw [fFin_succ]; refine mul_lt_of_lt_one_right (fFin_pos m s β) ?_
    simpa using rpow_lt_rpow_of_neg zero_lt_one
      (by linarith [div_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos (hβ.pos m))]) (by norm_num)
  exact ⟨fLim_pos s hβ, (fLim_le_fFin (n + 2) s hβ).trans_lt (hstep (n + 1)), hstep n,
    (fFin_antitone s β hn).trans_lt (by simpa [fFin_zero] using hstep 0)⟩
private lemma measurable_fLim {β : ℕ → ℝ} (hβ : InBClass 2 β) : Measurable (fun s ↦ fLim s β) :=
  measurable_of_tendsto_metrizable (fun n ↦ by
    simp_rw [fFin_def]; exact Finset.measurable_prod (Finset.range n) fun _ _ ↦ by fun_prop)
    (tendsto_pi_nhds.mpr fun s ↦ tendsto_fFin s hβ)

/-- Lebesgue integrability of `(fLim · β) ^ p` on `ℝ` for `p > 0` and `β ∈ B_2`. -/
theorem fLim_rpow_integrable {β : ℕ → ℝ} (hβ : InBClass 2 β) {p : ℝ} (hp : 0 < p) :
    Integrable (fun s ↦ (fLim s β) ^ p) := by
  let n := ⌊2 / p⌋₊ + 1; let C := ∏ j ∈ Finset.range n, (β j) ^ ((1 : ℝ) / 2)
  have hn_gt : 2 < p * (n : ℝ) :=
    (div_lt_iff₀' hp).mp (by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _)
  have hm : AEStronglyMeasurable (fun s ↦ (fLim s β) ^ p) volume :=
    ((measurable_fLim hβ).pow_const p).aestronglyMeasurable
  have hIci : IntegrableOn (fun s ↦ (fLim s β) ^ p) (Set.Ici 0) volume := by
    rw [← Set.Icc_union_Ioi_eq_Ici zero_le_one]
    have hint : IntegrableOn (fun s : ℝ ↦ C ^ p * s ^ (-p * (n : ℝ) / 2)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (C ^ p)
    refine IntegrableOn.union ((integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hm.restrict
      (Filter.Eventually.of_forall fun s ↦ ?_)) (hint.mono' hm.restrict ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (fLim_pos s hβ).le p)]
      exact rpow_le_one (fLim_pos s hβ).le (fLim_le_one s hβ) hp.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 := zero_lt_one.trans hs
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (fLim_pos s hβ).le p)]
      have hfac : ∀ j ∈ Finset.range n, (1 + s ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4) ≤
          (β j) ^ ((1 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2) := fun j _ ↦ by
        have hbj := hβ.pos j
        refine (rpow_le_rpow_of_nonpos (sq_pos_of_pos (div_pos hs0 hbj))
          (by rw [div_pow]; linarith) (by norm_num)).trans_eq ?_
        rw [← rpow_natCast (s / β j) 2, ← rpow_mul (div_nonneg hs0.le hbj.le), show
          ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 4) = -(1 : ℝ) / 2 by norm_num, div_rpow hs0.le hbj.le,
          div_eq_mul_inv, ← rpow_neg hbj.le, mul_comm]; norm_num
      have hbd1 : fLim s β ≤ C * s ^ (-(n : ℝ) / 2) := (fLim_le_fFin n s hβ).trans (by
        rw [fFin_def]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ rpow_nonneg (by positivity) _) hfac).trans_eq ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← rpow_natCast _ n,
          ← rpow_mul hs0.le]; congr 2; ring)
      exact (rpow_le_rpow (fLim_pos s hβ).le hbd1 hp.le).trans_eq (by
        rw [mul_rpow (Finset.prod_nonneg fun j _ ↦ rpow_nonneg (hβ.pos j).le _)
          (rpow_nonneg hs0.le _), ← rpow_mul hs0.le]; congr 2; ring)
  let G := (Set.Ici (0 : ℝ)).indicator (fun s ↦ (fLim s β) ^ p)
  refine ((hIci.integrable_indicator measurableSet_Ici).add
    (hIci.integrable_indicator measurableSet_Ici).comp_neg).mono' hm
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (fLim_pos s hβ).le p)]
  change (fLim s β) ^ p ≤ G s + G (-s)
  have hG t : 0 ≤ G t := Set.indicator_nonneg (fun _ _ ↦ rpow_nonneg (fLim_pos _ hβ).le p) t
  rcases le_total 0 s with hs | hs
  · linarith [hG (-s), show G s = (fLim s β) ^ p from Set.indicator_of_mem hs _]
  · linarith [hG s, show G (-s) = (fLim s β) ^ p by
      dsimp [G]; rw [Set.indicator_of_mem (neg_nonneg.mpr hs) _, fLim_neg]]
/-- `L^p(ℝ)` membership of `fLim · β` for all `p > 0` when `β ∈ B_2`. -/
theorem fLim_memLp {β : ℕ → ℝ} (hβ : InBClass 2 β) {p : ℝ} (hp : 0 < p) :
    MemLp (fun s ↦ fLim s β) (ENNReal.ofReal p) volume := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top (measurable_fLim hβ).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ?_
  rw [show (fun s : ℝ ↦ ‖fLim s β‖ₑ ^ p) = fun s ↦ ‖(fLim s β) ^ p‖ₑ from funext fun s ↦ by
    rw [eNorm_of_nonneg (fLim_pos s hβ).le, eNorm_of_nonneg (rpow_nonneg (fLim_pos s hβ).le p),
      ← ENNReal.ofReal_rpow_of_nonneg (fLim_pos s hβ).le hp.le]]
  exact (fLim_rpow_integrable hβ hp).hasFiniteIntegral.ne

private lemma summable_arctan_mul (s : ℝ) {u : ℕ → ℝ} (hu_nn : ∀ j, 0 ≤ u j) (hu : Summable u) :
    Summable (fun j ↦ arctan (s * u j)) := Summable.of_norm_bounded (hu.mul_left |s|) fun j ↦ by
  rw [Real.norm_eq_abs]
  exact abs_arctan_le_abs.trans_eq (by rw [abs_mul, abs_of_nonneg (hu_nn j)])
/-- Convergence of `gFin n s β` to `gLim s β` when `β ∈ B_1`. -/
theorem tendsto_gFin {s : ℝ} {β : ℕ → ℝ} (hβ : InBClass 1 β) :
    Tendsto (fun n ↦ gFin n s β) atTop (𝓝 (gLim s β)) := by
  simpa only [gFin_def, gLim_def, div_eq_mul_inv] using (summable_arctan_mul s
    (fun j ↦ inv_nonneg.mpr (hβ.pos j).le) (by simpa using hβ.summable)).hasSum.tendsto_sum_nat
/-- For `s > 0` and `β ∈ B_2`, `gFin n s β` is bounded above iff `β ∈ B_1`. -/
theorem bddAbove_gFin_iff_inBClass1 {s : ℝ} (hs : 0 < s) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    BddAbove (Set.range (fun n ↦ gFin n s β)) ↔ InBClass 1 β := by
  refine ⟨?_, fun h1 ↦ (tendsto_gFin h1).bddAbove_range⟩
  rintro ⟨M, hM⟩; let C := |s| ^ 3 * bSum 2 β / (3 * specMin β); rw [inBClass_iff]
  refine ⟨hβ.pos, summable_of_sum_range_le (c := (M + C) / s)
    (fun j ↦ pow_nonneg (inv_nonneg.mpr (hβ.pos j).le) 1) fun n ↦ ?_⟩
  have h1 : s * ∑ j ∈ Finset.range n, (β j)⁻¹ - gFin n s β ≤ C :=
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (abs_gFin_sub_sum_le n s hβ))
  simpa only [pow_one] using (le_div_iff₀' hs).mpr (by linarith [hM ⟨n, rfl⟩])
/-- For `s ≠ 0` and `β ∈ B_2`, `gFin n s β` converges iff `β ∈ B_1`. -/
theorem tendsto_gFin_iff_inBClass1 {s : ℝ} (hs : s ≠ 0) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    (∃ L : ℝ, Tendsto (fun n ↦ gFin n s β) atTop (𝓝 L)) ↔ InBClass 1 β := by
  refine ⟨?_, fun h1 ↦ ⟨gLim s β, tendsto_gFin h1⟩⟩; rintro ⟨L, hL⟩
  refine (bddAbove_gFin_iff_inBClass1 (abs_pos.mpr hs) hβ).mp ?_
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [abs_of_neg hlt]; simpa only [gFin_neg] using hL.neg.bddAbove_range
  · rw [abs_of_pos hgt]; exact hL.bddAbove_range
/-- Convergence of `phiFin n s β` to `phiLim s β` when `β ∈ B_1`. -/
theorem tendsto_phiFin (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 1 β) :
    Tendsto (fun n ↦ phiFin n s β) atTop (𝓝 (phiLim s β)) := by
  rw [phiLim_def]; refine ((continuous_ofReal.continuousAt.tendsto.comp (tendsto_fFin s (hβ.mono
    (by norm_num)))).mul (Complex.continuous_exp.continuousAt.tendsto.comp ((continuous_ofReal
    |>.continuousAt.tendsto.comp (tendsto_gFin (s := s) hβ)).const_mul I |>.div_const 2))).congr
    fun n ↦ (phiFin_eq_fFin_mul_cexp_gFin n s hβ.pos).symm

private lemma not_tendsto_cexp_gFin_of_not_inBClass1 {s : ℝ} (hs : 0 < s) {β : ℕ → ℝ}
    (hβ : InBClass 2 β) (h1 : ¬ InBClass 1 β) :
    ¬ ∃ u : ℂ, Tendsto (fun n ↦ Complex.exp (I * (gFin n s β : ℂ) / 2)) atTop (𝓝 u) := by
  rintro ⟨u, hu⟩; let y : ℕ → ℝ := fun n ↦ gFin n s β / 2
  have hy_mono : Monotone y := monotone_nat_of_le_succ fun n ↦ by
    dsimp [y]; rw [gFin_succ]; linarith [arctan_pos.mpr (div_pos hs (hβ.pos n))]
  have hy_step : Tendsto (fun n ↦ y (n + 1) - y n) atTop (𝓝 0) := by
    simpa [y, gFin_succ, add_div] using (continuous_arctan.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop hβ.tendsto_atTop_atTop)).div_const 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hy_step (Iio_mem_nhds (by positivity : 0 < π / 2)))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hu) (1 / 2) (by positivity); let N := max N₁ N₂
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := not_bddAbove_iff.mp
    ((bddAbove_gFin_iff_inBClass1 hs hβ).not.mpr h1) (2 * (y N + π / 2))
  have hex : ∃ n, N ≤ n ∧ y N + π / 2 ≤ y n := ⟨max N M, le_max_left _ _, by
    have := hy_mono (le_max_right N M); dsimp [y] at hM this ⊢; linarith⟩
  classical
  obtain ⟨hmN, hma⟩ := Nat.find_spec hex; set m := Nat.find hex
  have hNm : N < m := lt_of_le_of_ne hmN fun h ↦ by rw [← h] at hma; linarith [pi_pos]
  have hpred : y (m - 1) < y N + π / 2 :=
    not_le.mp fun h ↦ Nat.find_min hex (by omega) ⟨by omega, h⟩
  have hstep : y m - y (m - 1) < π / 2 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hN₁ (m - 1) (by omega)
  let e (k : ℕ) : ℂ := Complex.exp ((y k : ℂ) * I)
  have hcos : Real.cos (y m - y N) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])
  have hnorm1 : 1 ≤ ‖e N - e m‖ := by
    rw [show e N - e m = e N * (1 - Complex.exp (((y m - y N : ℝ) : ℂ) * I)) by
      dsimp [e]; rw [mul_one_sub, ← Complex.exp_add]; congr 2; push_cast; ring, norm_mul,
      show ‖e N‖ = 1 by dsimp [e]; rw [mul_comm, norm_exp_I_mul_ofReal], one_mul]
    exact (by rw [sub_re, one_re, exp_ofReal_mul_I_re]; linarith :
      1 ≤ (1 - Complex.exp (((y m - y N : ℝ) : ℂ) * I)).re).trans (re_le_norm _)
  have hd k (hk : N ≤ k) : ‖e k - u‖ < 1 / 2 := by
    simpa [e, y, dist_eq_norm, mul_comm, mul_div_assoc] using
      hN₂ k ((le_max_right N₁ N₂).trans hk)
  linarith [norm_sub_le_norm_sub_add_norm_sub (e N) u (e m),
    show ‖e N - u‖ + ‖u - e m‖ < 1 by rw [norm_sub_rev u]; linarith [hd N le_rfl, hd m hmN]]

/-- For `s ≠ 0` and `β ∈ B_2`, `phiFin n s β` converges iff `β ∈ B_1`. -/
theorem tendsto_phiFin_iff_inBClass1 {s : ℝ} (hs : s ≠ 0) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    (∃ L : ℂ, Tendsto (fun n ↦ phiFin n s β) atTop (𝓝 L)) ↔ InBClass 1 β := by
  refine ⟨?_, fun h1 ↦ ⟨phiLim s β, tendsto_phiFin s h1⟩⟩; rintro ⟨L, hL⟩; by_contra hnot
  have hpos {t : ℝ} (ht : 0 < t) (M : ℂ) (hM : Tendsto (fun n ↦ phiFin n t β) atTop (𝓝 M)) :
      False := not_tendsto_cexp_gFin_of_not_inBClass1 ht hβ hnot ⟨M / (fLim t β : ℂ),
    (hM.div (continuous_ofReal.continuousAt.tendsto.comp (tendsto_fFin t hβ))
      (ofReal_ne_zero.mpr (fLim_pos t hβ).ne')).congr' (Filter.Eventually.of_forall fun n ↦ by
        dsimp only [Pi.div_apply, Function.comp_apply]; rw [phiFin_eq_fFin_mul_cexp_gFin n t
          hβ.pos, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (fFin_pos n t β).ne')])⟩
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · refine hpos (neg_pos.mpr hlt) (starRingEnd ℂ L)
      ((Complex.continuous_conj.continuousAt.tendsto.comp hL).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [phiFin_eq_fFin_mul_cexp_gFin n (-s) hβ.pos,
          phiFin_eq_fFin_mul_cexp_gFin n s hβ.pos, fFin_neg, gFin_neg, map_mul, conj_ofReal,
          ← exp_conj]; congr 2
        simp only [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]; push_cast; ring)
  · exact hpos hgt L hL

/-! ## Canonical continuous regularization -/

/-- Pointwise limit `invRegBeta β ρ Λ j → (β j)⁻¹` for profiles continuous at `0` (`ρ 0 = 1`). -/
lemma tendsto_invRegBeta_of_profile (β : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Set.Ici 0)) (h0 : ρ 0 = 1) (j : ℕ) :
    Tendsto (fun Λ : ℝ ↦ invRegBeta β ρ Λ j) atTop (𝓝 (β j)⁻¹) := by
  have hsqrt : Tendsto (fun Λ ↦ √(β j / Λ)) atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa only [Function.comp_def, id_eq, sqrt_zero] using
        continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id))
      (Filter.Eventually.of_forall fun _ ↦ sqrt_nonneg _)
  simpa only [invRegBeta_def, one_div, Function.comp_def, h0] using
    ((hcont 0 Set.self_mem_Ici).tendsto.comp hsqrt).div_const (β j)
private lemma continuousOn_inv_one_add_sq : ContinuousOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
    (Set.Ici 0) := ((continuous_const.add (continuous_pow 2)).inv₀ fun x ↦
  (by positivity : (0 : ℝ) < 1 + x ^ 2).ne').continuousOn
private lemma summable_invRegBeta_canonical {β : ℕ → ℝ} (hβ : InBClass 2 β) {Λ : ℝ}
    (hΛ : 0 < Λ) : Summable (invRegBeta β (fun x ↦ (1 + x ^ 2)⁻¹) Λ) :=
  Summable.of_nonneg_of_le (fun j ↦ by rw [invRegBeta_def]; have := hβ.pos j; positivity)
    (fun j ↦ by
      rw [invRegBeta_def, sq_sqrt (div_nonneg (hβ.pos j).le hΛ.le)]
      exact (div_le_div_of_nonneg_right (inv_anti₀ (div_pos (hβ.pos j) hΛ) (by linarith))
        (hβ.pos j).le).trans_eq (by rw [inv_div]; ring)) (hβ.summable.mul_left Λ)

/-- Discontinuity of `[0, a].indicator 1` on `[0, ∞)` for `a ≥ 0`. -/
theorem indicator_Icc_not_continuousOn {a : ℝ} (ha : 0 ≤ a) :
    ¬ ContinuousOn ((Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))) (Set.Ici 0) := fun hc ↦ by
  have h1 : Tendsto ((Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))) (𝓝[>] a) (𝓝 1) := by
    simpa [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ha, le_rfl⟩)] using (hc a ha).tendsto.mono_left
      (nhdsWithin_mono a fun _ (hx : _ ∈ Set.Ioi a) ↦ Set.mem_Ici.mpr (le_trans ha hx.le))
  have h0 : Tendsto ((Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))) (𝓝[>] a) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hx : a < _) ↦ by
      simp [Set.indicator, hx.not_ge])
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Explicit smooth `RegularizingData β` with `ρ x = (1 + x^2)⁻¹` and `κ = 0` on `B_2 \ B_1`. -/
noncomputable def canonicalRegularizingData {β : ℕ → ℝ} (hβ2 : InBClass 2 β)
    (hβ1 : ¬ InBClass 1 β) : RegularizingData β where
  ρ := fun x ↦ (1 + x ^ 2)⁻¹; r := fun Λ ↦ ∑' j, invRegBeta β (fun x ↦ (1 + x ^ 2)⁻¹) Λ j
  κ := 0; continuousOn_ρ := continuousOn_inv_one_add_sq; ρ_zero := by norm_num
  ρ_nonneg := fun _ _ ↦ inv_nonneg.mpr (by positivity)
  ρ_le_one := fun x _ ↦ inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  summable_invRegBeta :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ↦ summable_invRegBeta_canonical hβ2
  tendsto_asymptotic := by simp only [sub_self, tendsto_const_nhds]
  tendsto_r_atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ : ∃ N, M + 1 ≤ ∑ j ∈ Finset.range N, (β j)⁻¹ := by
      by_contra! hle; rw [inBClass_iff] at hβ1
      exact hβ1 ⟨hβ2.pos, summable_of_sum_range_le (fun j ↦ by simp [(hβ2.pos j).le])
        fun n ↦ by simpa using (hle n).le⟩
    obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.mp ((tendsto_finsetSum _ fun j _ ↦
      tendsto_invRegBeta_of_profile β continuousOn_inv_one_add_sq (by norm_num) j).eventually
      (Ioi_mem_nhds (by linarith : M < ∑ j ∈ Finset.range N, (β j)⁻¹)))
    exact ⟨max Λ₁ 1, fun Λ hΛ ↦ ((hΛ₁ Λ ((le_max_left Λ₁ 1).trans hΛ)).trans_le
      ((summable_invRegBeta_canonical hβ2 (lt_of_lt_of_le zero_lt_one
        ((le_max_right Λ₁ 1).trans hΛ))).sum_le_tsum (Finset.range N) fun j _ ↦ by
          rw [invRegBeta_def]; have := hβ2.pos j; positivity)).le⟩

/-- Convergence `∑' j, invRegBeta β ρ Λ j → bSum 1 β` as `Λ → +∞` when `β ∈ B_1`. -/
theorem tendsto_tsum_invRegBeta_of_inBClass1 {β : ℕ → ℝ} (hβ : InBClass 1 β) {ρ : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Set.Ici 0)) (h0 : ρ 0 = 1)
    (hnonneg : ∀ x, 0 ≤ x → 0 ≤ ρ x) (hle : ∀ x, 0 ≤ x → ρ x ≤ 1) :
    Tendsto (fun Λ : ℝ ↦ ∑' j : ℕ, invRegBeta β ρ Λ j) atTop (𝓝 (bSum 1 β)) := by
  rw [bSum_def]; refine tendsto_tsum_of_dominated_convergence (by simpa using hβ.summable)
    (fun j ↦ by simpa using tendsto_invRegBeta_of_profile β hcont h0 j)
    (Filter.Eventually.of_forall fun Λ j ↦ ?_)
  rw [invRegBeta_def, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnonneg _ (sqrt_nonneg _))
    (hβ.pos j).le), div_eq_mul_inv]
  simpa using mul_le_of_le_one_left (inv_nonneg.mpr (hβ.pos j).le) (hle _ (sqrt_nonneg _))

/-! ## Renormalization of `Φ(s, β(Λ))` -/

/-- Renormalized phase function `g_r(s, β, κ)`. -/
noncomputable def gRenorm (s : ℝ) (β : ℕ → ℝ) (κ : ℝ) : ℝ := -s * κ + s ^ 3 *
  ∫ t in (0 : ℝ)..1, ∑' j, t ^ 2 * (β j)⁻¹ ^ 3 / (1 + s ^ 2 * t ^ 2 / (β j) ^ 2)
lemma gRenorm_def (s : ℝ) (β : ℕ → ℝ) (κ : ℝ) : gRenorm s β κ = -s * κ + s ^ 3 *
    ∫ t in (0 : ℝ)..1, ∑' j, t ^ 2 * (β j)⁻¹ ^ 3 / (1 + s ^ 2 * t ^ 2 / (β j) ^ 2) := by rfl
@[simp] lemma gRenorm_zero (β : ℕ → ℝ) (κ : ℝ) : gRenorm 0 β κ = 0 := by simp [gRenorm_def]
@[simp] lemma gRenorm_neg (s : ℝ) (β : ℕ → ℝ) (κ : ℝ) : gRenorm (-s) β κ = -gRenorm s β κ := by
  simp only [gRenorm_def, neg_sq]; ring

/-- Renormalized phase observable `Φ(s, β, κ, θ)`. -/
noncomputable def phiRenorm (s : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) : ℂ :=
  (fLim s β : ℂ) * Complex.exp (-Complex.I * ((s : ℂ) * (θ : ℂ) + (gRenorm s β κ : ℂ)) / 2)
lemma phiRenorm_def (s : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) : phiRenorm s β κ θ = (fLim s β : ℂ) *
    Complex.exp (-Complex.I * ((s : ℂ) * (θ : ℂ) + (gRenorm s β κ : ℂ)) / 2) := by rfl
@[simp] lemma phiRenorm_zero (β : ℕ → ℝ) (κ θ : ℝ) : phiRenorm 0 β κ θ = 1 := by
  simp [phiRenorm_def]
@[simp] lemma phiRenorm_conj_neg (s : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) :
    phiRenorm (-s) β κ θ = starRingEnd ℂ (phiRenorm s β κ θ) := by
  rw [phiRenorm_def, phiRenorm_def, fLim_neg, gRenorm_neg, map_mul, conj_ofReal, ← exp_conj]
  congr 2; simp only [map_div₀, map_mul, map_neg, conj_I, map_add, conj_ofReal, map_ofNat]
  push_cast; ring

private lemma sq_invRegBeta_le {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (Λ : ℝ) (j : ℕ) : (invRegBeta β R.ρ Λ j) ^ 2 ≤ (β j)⁻¹ ^ 2 :=
  sq_le_sq' (by linarith [R.invRegBeta_nonneg hβ.pos Λ j, inv_nonneg.mpr (hβ.pos j).le])
    (R.invRegBeta_le hβ.pos Λ j)
private lemma summable_sq_invRegBeta {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (Λ : ℝ) : Summable (fun j ↦ (invRegBeta β R.ρ Λ j) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (sq_invRegBeta_le hβ R Λ) hβ.summable
/-- Upper bound `fInvLim s (invRegBeta β R.ρ Λ) ≤ 1` for `β ∈ B_2`. -/
lemma fInvLim_invRegBeta_le_one {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (s Λ : ℝ) : fInvLim s (invRegBeta β R.ρ Λ) ≤ 1 :=
  fInvLim_le_one_of_summable s (summable_sq_invRegBeta hβ R Λ)
/-- Strict positivity `0 < fInvLim s (invRegBeta β R.ρ Λ)` for `β ∈ B_2`. -/
lemma fInvLim_invRegBeta_pos {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (s Λ : ℝ) : 0 < fInvLim s (invRegBeta β R.ρ Λ) :=
  (Real.exp_pos _).trans_le (fInvLim_ge_exp_of_summable s (summable_sq_invRegBeta hβ R Λ))
/-- Nonnegativity `0 ≤ fInvLim s (invRegBeta β R.ρ Λ)` for `β ∈ B_2`. -/
lemma fInvLim_invRegBeta_nonneg {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (s Λ : ℝ) : 0 ≤ fInvLim s (invRegBeta β R.ρ Λ) := (fInvLim_invRegBeta_pos hβ R s Λ).le

/-- Convergence `fInvLim s (invRegBeta β R.ρ Λ) → fLim s β` as `Λ → +∞`. -/
theorem fInvLim_invRegBeta_tendsto {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (s : ℝ) : Tendsto (fun Λ : ℝ ↦ fInvLim s (invRegBeta β R.ρ Λ)) atTop (𝓝 (fLim s β)) := by
  simp_rw [fun Λ ↦ fInvLim_eq_exp_tsum_log (s := s) (summable_sq_invRegBeta hβ R Λ),
    fLim_eq_fInvLim, fInvLim_eq_exp_tsum_log hβ.summable]
  refine Real.continuous_exp.continuousAt.tendsto.comp (tendsto_tsum_of_dominated_convergence
    (hβ.summable.mul_left (s ^ 2 / 4)) (fun j ↦ ?_) (Filter.Eventually.of_forall fun Λ j ↦ ?_))
  · have hbp : 0 < 1 + s ^ 2 * (β j)⁻¹ ^ 2 := by positivity
    exact ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const
      (Or.inl hbp.ne')).log (rpow_pos_of_pos hbp _).ne').tendsto).comp
      (tendsto_invRegBeta_of_profile β R.continuousOn_ρ R.ρ_zero j)
  · rw [Real.norm_eq_abs]; exact (abs_log_fInvTerm_le s _).trans
      (mul_le_mul_of_nonneg_left (sq_invRegBeta_le hβ R Λ j) (by positivity))

private lemma norm_cexp_I_div_two (x : ℝ) : ‖Complex.exp (I * (x : ℂ) / 2)‖ = 1 := by
  rw [show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]
private lemma fProd_le_one (n : ℕ) (s : ℝ) (u : ℕ → ℝ) :
    0 ≤ (∏ j ∈ Finset.range n, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4)) ∧
      ∏ j ∈ Finset.range n, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (by positivity) _, Finset.prod_le_one₀ (fun _ _ ↦
    rpow_nonneg (by positivity) _) fun j _ ↦ rpow_le_one_of_one_le_of_nonpos
    (by linarith [sq_nonneg (s * u j)]) (by norm_num)⟩
private lemma prod_cpow_eq_mul_cexp (n : ℕ) (s : ℝ) (u : ℕ → ℝ) :
    (∏ j ∈ Finset.range n, (1 - I * (s : ℂ) * (u j : ℂ)) ^ (-(1 : ℂ) / 2)) =
      ((∏ j ∈ Finset.range n, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (I * ((∑ j ∈ Finset.range n, arctan (s * u j) : ℝ) : ℂ) / 2) := by
  simp_rw [mul_assoc I (s : ℂ), ← ofReal_mul, one_sub_I_mul_cpow_neg_half, mul_pow]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; push_cast; rw [Finset.mul_sum, Finset.sum_div]
/-- Uniform-in-`s` norm bound `‖∏_{j<n} (1 - i * s * invRegBeta β R.ρ Λ j)^(-1/2)‖ ≤ 1`. -/
lemma norm_prod_cpow_invRegBeta_le_one {β : ℕ → ℝ} (R : RegularizingData β) (n : ℕ) (s Λ : ℝ) :
    ‖∏ j ∈ Finset.range n, (1 - Complex.I * (s : ℂ) * (invRegBeta β R.ρ Λ j : ℂ)) ^
      (-(1 : ℂ) / 2)‖ ≤ 1 := by
  rw [prod_cpow_eq_mul_cexp, norm_mul, norm_cexp_I_div_two, mul_one, norm_real,
    Real.norm_of_nonneg (fProd_le_one n s _).1]; exact (fProd_le_one n s _).2

private lemma tendsto_tsum_nat_add {v : ℕ → ℝ} (hv : Summable v) :
    Tendsto (fun n ↦ ∑' j, v (j + n)) atTop (𝓝 0) := by
  rw [show (fun n ↦ ∑' j, v (j + n)) = fun n ↦ (∑' j, v j) - ∑ j ∈ Finset.range n, v j from
    funext fun n ↦ eq_sub_of_add_eq' (hv.sum_add_tsum_nat_add n), ← sub_self (∑' j, v j)]
  exact tendsto_const_nhds.sub hv.hasSum.tendsto_sum_nat
/-- Uniform convergence of regularized partial products to `phiInvLim · (invRegBeta β R.ρ Λ)`. -/
theorem tendstoUniformlyOn_prod_cpow_invRegBeta {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {Λ : ℝ} (hΛ : Summable (invRegBeta β R.ρ Λ)) (M : ℝ) :
    TendstoUniformlyOn (fun n (s : ℝ) ↦ ∏ j ∈ Finset.range n,
      (1 - Complex.I * (s : ℂ) * (invRegBeta β R.ρ Λ j : ℂ)) ^ (-(1 : ℂ) / 2))
      (fun (s : ℝ) ↦ phiInvLim s (invRegBeta β R.ρ Λ)) atTop (Set.Icc (-M) M) := by
  let u := invRegBeta β R.ρ Λ; have hu2 := summable_sq_invRegBeta hβ R Λ
  let err : ℕ → ℝ := fun n ↦ M ^ 2 * (∑' j, (u (j + n)) ^ 2) / 4 + |M| / 2 * ∑' j, u (j + n)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((tendsto_tsum_nat_add hu2).const_mul (M ^ 2)).div_const 4).add
      ((tendsto_tsum_nat_add hΛ).const_mul (|M| / 2))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr) ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
  have hsM : |s| ≤ |M| := (abs_le.mpr hs).trans (le_abs_self M)
  let fn := ∏ j ∈ Finset.range n, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4)
  let gn := ∑ j ∈ Finset.range n, arctan (s * u j)
  let z1 := Complex.exp (I * (gInvLim s u : ℂ) / 2); let z2 := Complex.exp (I * (gn : ℂ) / 2)
  have hfn : 0 ≤ fn ∧ fn ≤ 1 := fProd_le_one n s u
  have hf_err : |fInvLim s u - fn| ≤ M ^ 2 * (∑' j, (u (j + n)) ^ 2) / 4 := by
    let T := ∑' j, (u (j + n)) ^ 2; have hu2t := (summable_nat_add_iff n).mpr hu2
    have hle := fInvLim_le_one_of_summable s hu2t
    have hf_tail : fInvLim s u = fn * fInvLim s (fun j ↦ u (j + n)) := by
      rw [fInvLim_eq_exp_tsum_log hu2, fInvLim_eq_exp_tsum_log hu2t,
        ← (summable_log_fInvTerm (s := s) hu2).sum_add_tsum_nat_add n, Real.exp_add, Real.exp_sum]
      exact congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ Real.exp_log (by positivity))
    have htail_nn : 0 ≤ T := tsum_nonneg fun _ ↦ sq_nonneg _
    have h3 : s ^ 2 * T / 4 ≤ M ^ 2 * T / 4 := by have := sq_le_sq.mpr hsM; gcongr
    rw [hf_tail, abs_of_nonpos (by linarith [mul_le_of_le_one_right hfn.1 hle])]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hle) hfn.2, add_one_le_exp (-s ^ 2 * T / 4),
      fInvLim_ge_exp_of_summable s hu2t, show fn * (1 - fInvLim s (fun j ↦ u (j + n))) =
        fn - fn * fInvLim s (fun j ↦ u (j + n)) by ring]
  have hg_err : |gInvLim s u - gn| ≤ |M| * ∑' j, u (j + n) := by
    have hsum := summable_arctan_mul s (R.invRegBeta_nonneg hβ.pos Λ) hΛ
    have hgt := (summable_nat_add_iff n).mpr hsum
    rw [show gInvLim s u - gn = ∑' j, arctan (s * u (j + n)) by
      rw [gInvLim_def]; exact sub_eq_of_eq_add' (hsum.sum_add_tsum_nat_add n).symm]
    refine (norm_tsum_le_tsum_norm hgt.norm).trans ((hgt.norm.tsum_le_tsum (fun j ↦ ?_)
      (((summable_nat_add_iff n).mpr hΛ).mul_left |M|)).trans_eq tsum_mul_left)
    rw [Real.norm_eq_abs]; refine abs_arctan_le_abs.trans ?_
    rw [abs_mul, abs_of_nonneg (R.invRegBeta_nonneg hβ.pos Λ (j + n))]
    exact mul_le_mul_of_nonneg_right hsM (R.invRegBeta_nonneg hβ.pos Λ _)
  have hexp : ‖z1 - z2‖ ≤ |M| / 2 * ∑' j, u (j + n) := by
    rw [show z1 - z2 = z2 * (Complex.exp (I * (((gInvLim s u - gn) / 2 : ℝ) : ℂ)) - 1) by
      dsimp [z1, z2]; rw [mul_sub_one, ← Complex.exp_add]; congr 2; push_cast; ring, norm_mul,
      norm_cexp_I_div_two, one_mul]
    exact norm_exp_I_mul_ofReal_sub_one_le.trans (by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
  have hmain : ‖phiInvLim s u - (fn : ℂ) * z2‖ ≤ err n := by
    rw [phiInvLim_def, show (fInvLim s u : ℂ) * z1 - (fn : ℂ) * z2 =
      ((fInvLim s u - fn : ℝ) : ℂ) * z1 + (fn : ℂ) * (z1 - z2) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, norm_cexp_I_div_two, mul_one,
      Real.norm_of_nonneg hfn.1]
    have := (mul_le_of_le_one_left (norm_nonneg _) hfn.2).trans hexp; dsimp [err]; linarith
  dsimp only [u, fn, gn, z2] at hmain; rw [prod_cpow_eq_mul_cexp, dist_eq_norm]
  exact hmain.trans_lt ((le_abs_self (err n)).trans_lt (by simpa [Real.dist_eq] using hN n hn))

/-- Pointwise limit of regularized partial products to `phiInvLim s (invRegBeta β R.ρ Λ)`. -/
theorem hasPhiInvLim_invRegBeta {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    {Λ : ℝ} (hΛ : Summable (invRegBeta β R.ρ Λ)) (s : ℝ) : Tendsto (fun n ↦ ∏ j ∈ Finset.range n,
      (1 - Complex.I * (s : ℂ) * (invRegBeta β R.ρ Λ j : ℂ)) ^ (-(1 : ℂ) / 2))
      atTop (𝓝 (phiInvLim s (invRegBeta β R.ρ Λ))) :=
  (tendstoUniformlyOn_prod_cpow_invRegBeta hβ R hΛ |s|).tendsto_at ⟨neg_abs_le s, le_abs_self s⟩

/-- Convergence of regularized higher spectral sums `∑_j (invRegBeta β R.ρ Λ j)^k → bSum k β`. -/
theorem tendsto_bSum_invRegBeta {k : ℕ} (hk : 2 ≤ k) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) :
    Tendsto (fun Λ : ℝ ↦ ∑' j : ℕ, invRegBeta β R.ρ Λ j ^ k) atTop (𝓝 (bSum k β)) := by
  rw [bSum_def]; refine tendsto_tsum_of_dominated_convergence (hβ.mono hk).summable (fun j ↦
    (tendsto_invRegBeta_of_profile β R.continuousOn_ρ R.ρ_zero j).pow k)
    (Filter.Eventually.of_forall fun Λ j ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (R.invRegBeta_nonneg hβ.pos Λ j) k)]
  exact pow_le_pow_left₀ (R.invRegBeta_nonneg hβ.pos Λ j) (R.invRegBeta_le hβ.pos Λ j) k

private lemma tsum_arctan_sub_eq_integral (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) : ∑' j,
    (arctan (s / β j) - s / β j) = -s ^ 3 * ∫ t in (0 : ℝ)..1, ∑' j, t ^ 2 * (β j)⁻¹ ^ 3 /
      (1 + s ^ 2 * t ^ 2 / (β j) ^ 2) := by
  let F : ℕ → ℝ → ℝ := fun j t ↦ t ^ 2 * (β j)⁻¹ ^ 3 / (1 + s ^ 2 * t ^ 2 / (β j) ^ 2)
  have hF_int j : Integrable (F j) (volume.restrict (Set.Ioc 0 1)) :=
    (((continuous_pow 2).mul continuous_const).div (continuous_const.add ((continuous_const.mul
      (continuous_pow 2)).div_const _)) fun _ ↦ (by positivity :
        (0 : ℝ) < 1 + s ^ 2 * _ ^ 2 / (β j) ^ 2).ne').continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun j ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F j t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (hβ.summable.mul_left (specMin β)⁻¹)
    have hbj := hβ.pos j
    have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖F j t‖ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (β j)⁻¹ ^ 3 :=
      integral_mono_ae (hF_int j).norm (integrableOn_const (by simp)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
        exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
          (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1.le ht.2)))
    have h2 : (β j)⁻¹ ^ 3 ≤ (specMin β)⁻¹ * (β j)⁻¹ ^ 2 := (mul_le_mul_of_nonneg_right
      (inv_anti₀ (specMin_pos hβ) (specMin_le hβ j)) (sq_nonneg _)).trans_eq' (by ring)
    exact (h1.trans_eq (by simp)).trans h2
  have hterm j : arctan (s / β j) - s / β j = -s ^ 3 * ∫ t in Set.Ioc (0 : ℝ) 1, F j t := by
    rw [arctan_sub_self_eq_integral (s / β j), intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp [F]; field_simp [(hβ.pos j).ne'])
  simp_rw [hterm, tsum_mul_left, integral_tsum_of_summable_integral_norm hF_int hF_sum,
    ← intervalIntegral.integral_of_le zero_le_one]; rfl

/-- Convergence of the phase-renormalized family to `phiRenorm s β R.κ θ` as `Λ → +∞`. -/
theorem tendsto_phiInvLim_renorm {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (s θ : ℝ) : Tendsto (fun Λ : ℝ ↦ phiInvLim s (invRegBeta β R.ρ Λ) * Complex.exp (-Complex.I *
      (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2)) atTop (𝓝 (phiRenorm s β R.κ θ)) := by
  have hsum_diff : Tendsto (fun Λ ↦ ∑' j, (arctan (s * invRegBeta β R.ρ Λ j) -
      s * invRegBeta β R.ρ Λ j)) atTop (𝓝 (∑' j, (arctan (s / β j) - s / β j))) := by
    refine tendsto_tsum_of_dominated_convergence (hβ.summable.mul_left (|s| ^ 3 /
      (3 * specMin β))) (fun j ↦ ?_) (Filter.Eventually.of_forall fun Λ j ↦ ?_)
    · have hmul : Tendsto (fun Λ ↦ s * invRegBeta β R.ρ Λ j) atTop (𝓝 (s / β j)) := by
        simpa [div_eq_mul_inv] using
          (tendsto_invRegBeta_of_profile β R.continuousOn_ρ R.ρ_zero j).const_mul s
      exact (continuous_arctan.continuousAt.tendsto.comp hmul).sub hmul
    · rw [Real.norm_eq_abs]; exact abs_arctan_sub_mul_le hβ (R.invRegBeta_nonneg hβ.pos Λ j)
        (R.invRegBeta_le hβ.pos Λ j)
  have hphase : Tendsto (fun Λ ↦ gInvLim s (invRegBeta β R.ρ Λ) - s * (R.r Λ + θ)) atTop
      (𝓝 (-(s * θ + gRenorm s β R.κ))) := by
    refine Tendsto.congr' (R.summable_invRegBeta.mono fun Λ hΛ ↦ (by
      rw [gInvLim_def, (summable_arctan_mul s (R.invRegBeta_nonneg hβ.pos Λ) hΛ).tsum_sub
        (hΛ.mul_left s), tsum_mul_left]; ring :
      (∑' j, (arctan (s * invRegBeta β R.ρ Λ j) - s * invRegBeta β R.ρ Λ j)) +
        s * ((∑' j, invRegBeta β R.ρ Λ j) - R.r Λ) - s * θ =
      gInvLim s (invRegBeta β R.ρ Λ) - s * (R.r Λ + θ))) ?_
    rw [show -(s * θ + gRenorm s β R.κ) = (∑' j, (arctan (s / β j) - s / β j)) + s * R.κ - s * θ
      by rw [tsum_arctan_sub_eq_integral s hβ, gRenorm_def]; ring]
    exact (hsum_diff.add (R.tendsto_asymptotic.const_mul s)).sub tendsto_const_nhds
  have hcexp : Tendsto (fun Λ ↦ Complex.exp (I * ((gInvLim s (invRegBeta β R.ρ Λ) -
      s * (R.r Λ + θ) : ℝ) : ℂ) / 2)) atTop (𝓝 (Complex.exp (-I * ((s : ℂ) * (θ : ℂ) +
      (gRenorm s β R.κ : ℂ)) / 2))) := by
    have h1 := ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (I * (x : ℂ) / 2))
      |>.continuousAt.tendsto.comp hphase)
    rwa [show I * ((-(s * θ + gRenorm s β R.κ) : ℝ) : ℂ) / 2 = -I * ((s : ℂ) * (θ : ℂ) +
      (gRenorm s β R.κ : ℂ)) / 2 by push_cast; ring] at h1
  rw [phiRenorm_def]; refine ((continuous_ofReal.continuousAt.tendsto.comp
    (fInvLim_invRegBeta_tendsto hβ R s)).mul hcexp).congr fun Λ ↦ ?_
  rw [phiInvLim_def, mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Renormalizability of `phiInvLim · (invRegBeta β R.ρ ·)` for `β ∈ B_2` and `R`. -/
theorem isRenormalizablePhi_of_inBClass2 {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) : IsRenormalizablePhi β R := by
  rw [isRenormalizablePhi_def]; let h₂ : ℝ → ℝ → ℝ := fun Λ s ↦ -s * R.r Λ / 2
  refine ⟨fun _ _ ↦ 0, h₂, fun _ _ ↦ 0, fun _ _ _ ↦ 0, isAdmissibleRenormShift_zero, ?_,
    isAdmissibleRenormShift_zero, fun _ ↦ isAdmissibleRenormShift_zero, fun s ↦ ?_⟩
  · rw [isAdmissibleRenormShift_def]; refine Or.inr ⟨fun s _ ↦ ?_, fun Λ ↦ ?_⟩
    · rw [show (fun Λ ↦ |h₂ Λ s|) = fun Λ ↦ (|s| / 2) * |R.r Λ| from funext fun Λ ↦ by
        simp only [h₂, neg_mul, abs_div, abs_neg, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring]
      exact (tendsto_abs_atTop_atTop.comp R.tendsto_r_atTop).const_mul_atTop (by positivity)
    · simpa [h₂] using ((by fun_prop : Continuous fun s : ℝ ↦ -(s * R.r Λ) / 2)
        |>.continuousAt (x := 0)).tendsto
  · refine ⟨phiRenorm s β R.κ 0, (tendsto_phiInvLim_renorm hβ R s 0).congr fun Λ ↦ ?_⟩
    simp only [h₂, ite_true, add_zero]; rw [mul_comm]; congr 2; push_cast; ring

/-- Agreement of `phiRenorm s β (bSum 1 β) 0` with `phiLim s β` when `β ∈ B_1`. -/
theorem phiRenorm_eq_phiLim_of_inBClass1 (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 1 β) :
    phiRenorm s β (bSum 1 β) 0 = phiLim s β := by
  have harctan := summable_arctan_mul s (fun j ↦ inv_nonneg.mpr (hβ.pos j).le)
    (by simpa using hβ.summable)
  have hg : gRenorm s β (bSum 1 β) = -gLim s β := by
    rw [gRenorm_def, gLim_def, bSum_def]
    have hint := tsum_arctan_sub_eq_integral s (hβ.mono (by norm_num))
    simp_rw [div_eq_mul_inv] at harctan hint ⊢
    have hsub := harctan.tsum_sub (by simpa using hβ.summable.mul_left s)
    have hs : s * ∑' j, (β j)⁻¹ ^ 1 = ∑' j, s * (β j)⁻¹ := by simp_rw [pow_one, tsum_mul_left]
    linarith
  rw [phiRenorm_def, phiLim_def, hg]; congr 2; push_cast; ring

end Papers.arxiv_2504_12818
