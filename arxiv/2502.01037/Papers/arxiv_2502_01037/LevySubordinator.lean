module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy–Schlömilch and Lévy Subordinator Convolution Identities

Exact half-line Cauchy–Schlömilch integrals, half-line Lévy Laplace moments, and finite-time
inverse-Gaussian / Lévy subordinator convolution identities supporting the forward diffusion kernel
and saddle-point analysis in Chen, Eom, Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0), in
Lean with standard Lean axioms.

## Main declarations

- Cauchy–Schlömilch integrals: `Papers.«arxiv-2502.01037».integral_Ioi_cauchySchlomilch`,
  `Papers.«arxiv-2502.01037».integral_Ioi_cauchySchlomilch_deriv`,
  `Papers.«arxiv-2502.01037».integral_Ioi_cauchySchlomilch_inv_sq`,
  `Papers.«arxiv-2502.01037».integral_Ioi_cauchySchlomilch_second_moment`.
- Half-line Lévy Laplace integrals: `Papers.«arxiv-2502.01037».integral_Ioi_levy_laplace`,
  `Papers.«arxiv-2502.01037».integral_Ioi_levy_laplace_centered_first`,
  `Papers.«arxiv-2502.01037».integral_Ioi_levy_laplace_centered_second`.
- Finite-time Lévy convolution integrals: `Papers.«arxiv-2502.01037».integrableOn_levy_conv`,
  `Papers.«arxiv-2502.01037».integral_Ioo_levy_conv`,
  `Papers.«arxiv-2502.01037».integral_Ioo_levy_conv_sq_le`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

private lemma cauchySchlomilch_image {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (fun x : ℝ ↦ p * x - q / x) '' Set.Ioi 0 = Set.univ := by
  ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
  let Δ := y ^ 2 + 4 * p * q; have hΔ : 0 < Δ := by positivity
  let x := (y + Real.sqrt Δ) / (2 * p)
  have hy : |y| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [Δ]; linarith [mul_pos hp hq])
  have hx : 0 < x := div_pos (by linarith [neg_le_abs y, abs_le.mp hy.le]) (by positivity)
  have hyΔ : y + Real.sqrt Δ ≠ 0 := by linarith [neg_le_abs y, abs_le.mp hy.le]
  refine ⟨x, hx, ?_⟩; dsimp [x]; field_simp [hp.ne', hx.ne', hyΔ]; linarith [Real.sq_sqrt hΔ.le]

private lemma cauchySchlomilch_strictMonoOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (fun x : ℝ ↦ p * x - q / x) (Set.Ioi 0) := fun _ hx _ _ hxy ↦ by
  linarith [mul_lt_mul_of_pos_left hxy hp, div_lt_div_of_pos_left hq hx hxy]

private lemma cauchySchlomilch_hasDerivWithinAt (p q : ℝ) : ∀ x ∈ Set.Ioi (0 : ℝ),
    HasDerivWithinAt (fun t : ℝ ↦ p * t - q / t) (p + q / x ^ 2) (Set.Ioi 0) x := fun x hx ↦ by
  rw [show (fun t : ℝ ↦ p * t - q / t) = fun t ↦ p * t - q * t⁻¹ from funext fun t ↦ by ring]
  exact ((((hasDerivAt_id x).const_mul p).sub ((hasDerivAt_inv hx.ne').const_mul q)).congr_deriv
    (by ring)).hasDerivWithinAt

private lemma integrableOn_cauchySchlomilch_comp {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {g : ℝ → ℝ} (hg : Integrable g) :
    IntegrableOn (fun x : ℝ ↦ (p + q / x ^ 2) * g (p * x - q / x)) (Set.Ioi 0) := by
  have himg := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (cauchySchlomilch_hasDerivWithinAt p q) (cauchySchlomilch_strictMonoOn hp hq).injOn g).mp
  rw [cauchySchlomilch_image hp hq, integrableOn_univ] at himg
  refine (himg hg).congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [smul_eq_mul, abs_of_pos (by positivity : 0 < p + q / x ^ 2)]

private lemma integral_cauchySchlomilch_comp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : ℝ → ℝ) :
    ∫ x in Set.Ioi 0, (p + q / x ^ 2) * g (p * x - q / x) = ∫ y : ℝ, g y := by
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (cauchySchlomilch_hasDerivWithinAt p q) (cauchySchlomilch_strictMonoOn hp hq).injOn g
  rw [cauchySchlomilch_image hp hq, setIntegral_univ] at heq; rw [heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < p + q / x ^ 2)]

private lemma measurable_cauchySchlomilch_exp (p q : ℝ) :
    Measurable (fun x : ℝ ↦ Real.exp (-(p * x - q / x) ^ 2)) := Real.measurable_exp.comp
  ((((measurable_id.const_mul p).sub (measurable_const.div measurable_id)).pow_const 2).neg)

private lemma integrableOn_cauchySchlomilch_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(p * x - q / x) ^ 2)) (Set.Ioi 0) := by
  refine ((integrableOn_cauchySchlomilch_comp hp hq
    (by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos)).const_mul p⁻¹).mono'
    (measurable_cauchySchlomilch_exp p q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_inv_mul_iff₀ hp]
  exact mul_le_mul_of_nonneg_right
    (by linarith [show 0 < q / x ^ 2 by positivity]) (Real.exp_pos _).le

private lemma integrableOn_cauchySchlomilch_inv_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ ↦ (1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)) (Set.Ioi 0) := by
  refine ((integrableOn_cauchySchlomilch_comp hp hq
    (by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos)).const_mul q⁻¹).mono'
    ((measurable_const.div (measurable_id.pow_const 2)).mul
      (measurable_cauchySchlomilch_exp p q)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (_ : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le),
    le_inv_mul_iff₀ hq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_one_div]; linarith) (Real.exp_pos _).le

/-- Derivative-weighted Cauchy–Schlömilch half-line integral:
`∫_{0}^∞ (p + q / x²) exp (-(p x - q / x)²) dx = √π` for `p > 0`, `q > 0`. -/
theorem integral_Ioi_cauchySchlomilch_deriv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Set.Ioi 0, (p + q / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) = Real.sqrt Real.pi := by
  rw [integral_cauchySchlomilch_comp hp hq (fun y ↦ Real.exp (-y ^ 2))]
  simpa using integral_gaussian (1 : ℝ)

private lemma cauchySchlomilch_inv_integral_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : ℝ → ℝ) :
    ∫ x in Set.Ioi 0, g (p * x - q / x) =
      ∫ x in Set.Ioi 0, ((q / p) / x ^ 2) * g (-(p * x - q / x)) := by
  let φ : ℝ → ℝ := fun x ↦ (q / p) / x
  have hφ_img : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, φ]; constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hy; refine ⟨(q / p) / y, by positivity, ?_⟩; field_simp [hp.ne', hq.ne', hy.ne']
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (-((q / p) / x ^ 2)) (Set.Ioi 0) x := fun x hx ↦ by
    rw [show φ = fun t ↦ (q / p) * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _]
    exact (((hasDerivAt_inv hx.ne').const_mul (q / p)).congr_deriv (by ring)).hasDerivWithinAt
  have heq := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hφ_deriv
    (fun _ hx _ _ hxy ↦ div_le_div_of_nonneg_left (by positivity) hx hxy)
    (fun y ↦ g (p * y - q / y))
  rw [hφ_img] at heq; rw [heq]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [neg_neg, smul_eq_mul, show p * φ x - q / φ x = -(p * x - q / x) by
    dsimp [φ]; field_simp [hp.ne', hq.ne', hx.ne']; ring]

private lemma integral_Ioi_cauchySchlomilch_even {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {g : ℝ → ℝ} (hg_even : ∀ y, g (-y) = g y) (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g)
    (hg_meas : Measurable (fun x : ℝ ↦ g (p * x - q / x))) :
    ∫ x in Set.Ioi 0, g (p * x - q / x) = (2 * p)⁻¹ * ∫ y : ℝ, g y := by
  have hint_full := integrableOn_cauchySchlomilch_comp hp hq hg_int
  have hint1 : IntegrableOn (fun x : ℝ ↦ g (p * x - q / x)) (Set.Ioi 0) := by
    refine (hint_full.const_mul p⁻¹).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (hg_nn _), le_inv_mul_iff₀ hp]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 < q / x ^ 2 by positivity]) (hg_nn _)
  have hint2 : IntegrableOn (fun x : ℝ ↦ (q / x ^ 2) * g (p * x - q / x)) (Set.Ioi 0) := by
    rw [show (fun x : ℝ ↦ (q / x ^ 2) * g (p * x - q / x)) = fun x ↦
      (p + q / x ^ 2) * g (p * x - q / x) - p * g (p * x - q / x) from funext fun _ ↦ by ring]
    exact hint_full.sub (hint1.const_mul p)
  have hmul_p : p * ∫ x in Set.Ioi 0, g (p * x - q / x) =
      ∫ x in Set.Ioi 0, (q / x ^ 2) * g (p * x - q / x) := by
    rw [cauchySchlomilch_inv_integral_eq hp hq g, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [hg_even]; field_simp [hp.ne', hx.ne']
  have hsum : ∫ x in Set.Ioi 0, (p + q / x ^ 2) * g (p * x - q / x) =
      (∫ x in Set.Ioi 0, p * g (p * x - q / x)) +
        ∫ x in Set.Ioi 0, (q / x ^ 2) * g (p * x - q / x) := by
    rw [← integral_add (hint1.const_mul p) hint2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [integral_cauchySchlomilch_comp hp hq g, integral_const_mul, ← hmul_p] at hsum
  exact (eq_inv_mul_iff_mul_eq₀ (by positivity : 2 * p ≠ 0)).mpr (by linarith)

/-- Standard Cauchy–Schlömilch half-line integral:
`∫_{0}^∞ exp (-(p x - q / x)²) dx = √π / (2 p)` for `p > 0`, `q > 0`. -/
theorem integral_Ioi_cauchySchlomilch {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Set.Ioi 0, Real.exp (-(p * x - q / x) ^ 2) = Real.sqrt Real.pi / (2 * p) := by
  rw [integral_Ioi_cauchySchlomilch_even hp hq (g := fun y ↦ Real.exp (-y ^ 2))
    (fun _ ↦ by simp) (fun _ ↦ (Real.exp_pos _).le)
    (by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos)
    (measurable_cauchySchlomilch_exp p q),
    show ∫ y : ℝ, Real.exp (-y ^ 2) = Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ)]
  ring

/-- Inverse-square Cauchy–Schlömilch half-line integral:
`∫_{0}^∞ (1 / x²) exp (-(p x - q / x)²) dx = √π / (2 q)` for `p > 0`, `q > 0`. -/
theorem integral_Ioi_cauchySchlomilch_inv_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Set.Ioi 0, (1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) =
      Real.sqrt Real.pi / (2 * q) := by
  have hinv := cauchySchlomilch_inv_integral_eq hp hq (fun y ↦ Real.exp (-y ^ 2))
  simp only [neg_sq] at hinv; rw [integral_Ioi_cauchySchlomilch hp hq] at hinv
  have hpull : (q / p) * ∫ x in Set.Ioi 0, (1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) =
      ∫ x in Set.Ioi 0, ((q / p) / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [← hinv] at hpull; field_simp [hp.ne', hq.ne'] at hpull ⊢; linarith

private lemma integrable_sq_mul_exp_neg_sq : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-y ^ 2)) :=
  (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (by norm_num : (-1 : ℝ) < 2)).congr
    (Eventually.of_forall fun _ ↦ by simp)

private lemma integral_sq_mul_exp_neg_sq :
    ∫ y : ℝ, y ^ 2 * Real.exp (-y ^ 2) = Real.sqrt Real.pi / 2 := by
  let F : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * y * Real.exp (-y ^ 2)
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      (y ^ 2 * Real.exp (-y ^ 2) - (1 / 2 : ℝ) * Real.exp (-y ^ 2)) y := fun y ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * y * Real.exp (-y ^ 2)) y := by
      simpa using (((hasDerivAt_pow 2 y).neg).exp).congr_deriv (by simp; ring)
    exact (((hasDerivAt_id y).const_mul (-(1 / 2 : ℝ))).mul hexp).congr_deriv (by dsimp [F]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    have ho : (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) =o[atTop]
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x) := by
      simpa [Real.rpow_one, neg_one_mul] using
        rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos (1 : ℝ)
    simpa [F, mul_assoc] using (ho.tendsto_zero_of_tendsto (Real.tendsto_exp_atBot.comp
      ((tendsto_id).const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))).const_mul
      (-(1 / 2 : ℝ))
  have hbot : Tendsto F atBot (𝓝 0) :=
    ((htop.neg.congr (fun _ ↦ rfl)).comp tendsto_neg_atBot_atTop).congr'
      (Eventually.of_forall fun y ↦ by dsimp [F]; simp) |>.mono_right (by simp)
  have hexp_int : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h0 := integral_of_hasDerivAt_of_tendsto hF_deriv
    (integrable_sq_mul_exp_neg_sq.sub (hexp_int.const_mul (1 / 2 : ℝ))) hbot htop
  rw [sub_self, integral_sub integrable_sq_mul_exp_neg_sq (hexp_int.const_mul (1 / 2 : ℝ)),
    integral_const_mul, show ∫ y : ℝ, Real.exp (-y ^ 2) = Real.sqrt Real.pi by
      simpa using integral_gaussian (1 : ℝ)] at h0; linarith

/-- Second Gaussian moment Cauchy–Schlömilch half-line integral:
`∫_{0}^∞ (p + q / x²) (p x - q / x)² exp (-(p x - q / x)²) dx = √π / 2` for `p > 0`, `q > 0`. -/
theorem integral_Ioi_cauchySchlomilch_second_moment {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Set.Ioi 0, (p + q / x ^ 2) * (p * x - q / x) ^ 2 *
        Real.exp (-(p * x - q / x) ^ 2) = Real.sqrt Real.pi / 2 := by
  rw [show (fun x : ℝ ↦ (p + q / x ^ 2) * (p * x - q / x) ^ 2 * Real.exp (-(p * x - q / x) ^ 2)) =
      fun x ↦ (p + q / x ^ 2) * ((p * x - q / x) ^ 2 * Real.exp (-(p * x - q / x) ^ 2)) from
      funext fun _ ↦ by ring, integral_cauchySchlomilch_comp hp hq
      (fun y ↦ y ^ 2 * Real.exp (-y ^ 2)), integral_sq_mul_exp_neg_sq]

private lemma rpow_sq_neg_three_halves {x : ℝ} (hx : 0 < x) :
    (x ^ 2) ^ (-(3 / 2 : ℝ)) = (x ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
    show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast]

private lemma levyLaplace_exponent_eq {k lam x : ℝ} (hk : 0 < k) (hx : x ≠ 0) :
    -(k * x ^ 2 + lam ^ 2 / x ^ 2) = -2 * lam * Real.sqrt k + -(Real.sqrt k * x - lam / x) ^ 2 := by
  conv_lhs => rw [← Real.sq_sqrt hk.le]
  field_simp [hx]; ring

private lemma integral_Ioi_sq_subst (g : ℝ → ℝ) :
    ∫ s in Set.Ioi 0, g s = ∫ x in Set.Ioi 0, (2 * x) * g (x ^ 2) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨_, _, rfl⟩; positivity
    · exact fun hs ↦ ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have heq := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.le hxy 2) g
  rw [himg] at heq; simpa [smul_eq_mul] using heq

/-- Half-line Lévy Laplace integral:
`∫_{0}^∞ s^{-3/2} exp (-(k s + λ² / s)) ds = (√π / λ) exp (-2 λ √k)` for `k > 0`, `λ > 0`. -/
theorem integral_Ioi_levy_laplace {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ∫ s in Set.Ioi 0, s ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * s + lam ^ 2 / s)) =
      Real.sqrt Real.pi / lam * Real.exp (-2 * lam * Real.sqrt k) := by
  rw [integral_Ioi_sq_subst]
  have hcongr : ∫ x in Set.Ioi 0, (2 * x) *
      ((x ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-(k * x ^ 2 + lam ^ 2 / x ^ 2))) =
      (2 * Real.exp (-2 * lam * Real.sqrt k)) *
        ∫ x in Set.Ioi 0, (1 / x ^ 2) * Real.exp (-(Real.sqrt k * x - lam / x) ^ 2) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [rpow_sq_neg_three_halves hx, levyLaplace_exponent_eq hk hx.ne', Real.exp_add]
    field_simp [hx.ne']
  rw [hcongr, integral_Ioi_cauchySchlomilch_inv_sq (Real.sqrt_pos.mpr hk) hlam]
  field_simp [hlam.ne']

/-- Centered first moment of the half-line Lévy density vanishes around `s₀ := λ / √k`. -/
theorem integral_Ioi_levy_laplace_centered_first {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ∫ s in Set.Ioi 0, (s - lam / Real.sqrt k) * s ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(k * s + lam ^ 2 / s)) = 0 := by
  rw [integral_Ioi_sq_subst]; set p := Real.sqrt k; have hp : 0 < p := Real.sqrt_pos.mpr hk
  have hcongr : ∫ x in Set.Ioi 0, (2 * x) *
      ((x ^ 2 - lam / p) * (x ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(k * x ^ 2 + lam ^ 2 / x ^ 2))) = (2 * Real.exp (-2 * lam * p)) *
      ∫ x in Set.Ioi 0, (Real.exp (-(p * x - lam / x) ^ 2) -
        (lam / p) * ((1 / x ^ 2) * Real.exp (-(p * x - lam / x) ^ 2))) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [rpow_sq_neg_three_halves hx, levyLaplace_exponent_eq hk hx.ne', Real.exp_add]
    field_simp [hx.ne', hp.ne']; ring
  rw [hcongr, integral_sub (integrableOn_cauchySchlomilch_exp hp hlam)
      ((integrableOn_cauchySchlomilch_inv_sq hp hlam).const_mul (lam / p)),
    integral_const_mul, integral_Ioi_cauchySchlomilch hp hlam,
    integral_Ioi_cauchySchlomilch_inv_sq hp hlam]; field_simp [hp.ne', hlam.ne']; ring

/-- Exact centered second moment of the half-line Lévy density around `s₀ := λ / √k`. -/
theorem integral_Ioi_levy_laplace_centered_second {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ∫ s in Set.Ioi 0, (s - lam / Real.sqrt k) ^ 2 * s ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(k * s + lam ^ 2 / s)) =
      (Real.sqrt Real.pi / 2) * k ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * lam * Real.sqrt k) := by
  rw [integral_Ioi_sq_subst]; set p := Real.sqrt k; have hp : 0 < p := Real.sqrt_pos.mpr hk
  have hcongr : ∫ x in Set.Ioi 0, (2 * x) * ((x ^ 2 - lam / p) ^ 2 * (x ^ 2) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(k * x ^ 2 + lam ^ 2 / x ^ 2))) = (2 / k * Real.exp (-2 * lam * p)) *
      ∫ x in Set.Ioi 0, (p * x - lam / x) ^ 2 * Real.exp (-(p * x - lam / x) ^ 2) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [rpow_sq_neg_three_halves hx, levyLaplace_exponent_eq hk hx.ne', Real.exp_add,
      show k = p ^ 2 from (Real.sq_sqrt hk.le).symm, Real.sqrt_sq hp.le]
    field_simp [hx.ne', hp.ne']
  have hval := integral_Ioi_cauchySchlomilch_even hp hlam (g := fun y ↦ y ^ 2 * Real.exp (-y ^ 2))
    (fun _ ↦ by simp) (fun y ↦ mul_nonneg (sq_nonneg y) (Real.exp_pos _).le)
    integrable_sq_mul_exp_neg_sq ((((measurable_id.const_mul p).sub
      (measurable_const.div measurable_id)).pow_const 2).mul
        (measurable_cauchySchlomilch_exp p lam))
  rw [integral_sq_mul_exp_neg_sq] at hval
  rw [hcongr, hval, show k ^ (-(3 / 2 : ℝ)) = (k * p)⁻¹ by
    rw [Real.rpow_neg hk.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk,
      Real.rpow_one, ← Real.sqrt_eq_rpow]]; field_simp [hk.ne', hp.ne']

private lemma levyConvSub_image {t : ℝ} (ht : 0 < t) :
    (fun x : ℝ ↦ t / (1 + x ^ 2)) '' Set.Ioi 0 = Set.Ioo 0 t := by
  ext s; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨div_pos ht (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_pos_of_pos hx])⟩
  · intro hs
    refine ⟨Real.sqrt ((t - s) / s), Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hs.2) hs.1), ?_⟩
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le)]
    field_simp [hs.1.ne', ht.ne']; ring

private lemma levyConvSub_antitoneOn {t : ℝ} (ht : 0 < t) :
    AntitoneOn (fun x : ℝ ↦ t / (1 + x ^ 2)) (Set.Ioi 0) := fun _ hx _ _ hxy ↦
  div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith [mem_Ioi.mp hx])

private lemma levyConvSub_hasDerivWithinAt (t : ℝ) : ∀ x ∈ Set.Ioi (0 : ℝ),
    HasDerivWithinAt (fun u : ℝ ↦ t / (1 + u ^ 2)) (-(2 * t * x / (1 + x ^ 2) ^ 2))
      (Set.Ioi 0) x := fun x _ ↦ (((hasDerivAt_const x t).div
  ((hasDerivAt_pow 2 x).const_add (1 : ℝ)) (by positivity)).congr_deriv (by ring)).hasDerivWithinAt

private lemma levyConv_integrand_subst {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hx : 0 < x) :
    (2 * t * x / (1 + x ^ 2) ^ 2) * (((t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2))) ^ (-(3 / 2 : ℝ))
        * Real.exp (-a / (t - t / (1 + x ^ 2)) - b / (t / (1 + x ^ 2)))) =
      (2 / t ^ 2 * Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 / t)) *
        ((1 + 1 / x ^ 2) * Real.exp (-(Real.sqrt (b / t) * x - Real.sqrt (a / t) / x) ^ 2)) := by
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have hsub : t - t / (1 + x ^ 2) = t * x ^ 2 / (1 + x ^ 2) := by field_simp [h1x]; ring
  have hrpow : ((t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2))) ^ (-(3 / 2 : ℝ)) =
      (1 + x ^ 2) ^ 3 / (t ^ 3 * x ^ 3) := by
    rw [show (t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2)) = (t * x / (1 + x ^ 2)) ^ 2 by
      rw [hsub]; ring, rpow_sq_neg_three_halves (by positivity : 0 < t * x / (1 + x ^ 2))]
    field_simp [ht.ne', hx.ne', h1x]
  have hexp_arg : -a / (t - t / (1 + x ^ 2)) - b / (t / (1 + x ^ 2)) =
      -(Real.sqrt a + Real.sqrt b) ^ 2 / t + -(Real.sqrt (b / t) * x -
        Real.sqrt (a / t) / x) ^ 2 := by
    rw [hsub, Real.sqrt_div ha.le, Real.sqrt_div hb.le]
    field_simp [h1x, ht.ne', hx.ne', (Real.sqrt_pos.mpr ht).ne']
    rw [Real.sq_sqrt ht.le]; ring_nf; rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring
  rw [hrpow, hexp_arg, Real.exp_add]; field_simp [ht.ne', hx.ne', h1x]; ring

/-- Finite-time Lévy subordinator convolution integral:
`∫_{0}^t ((t - s) s)^{-3/2} exp (-a / (t - s) - b / s) ds`
`= √π (a^{-1/2} + b^{-1/2}) t^{-3/2} exp (-(√a + √b)² / t)` for `a, b, t > 0`. -/
theorem integral_Ioo_levy_conv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s) =
      Real.sqrt Real.pi * (1 / Real.sqrt a + 1 / Real.sqrt b) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 / t) := by
  have heq := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
    (levyConvSub_hasDerivWithinAt t) (levyConvSub_antitoneOn ht)
    (fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s))
  rw [levyConvSub_image ht] at heq; rw [heq]
  set p := Real.sqrt (b / t); set q := Real.sqrt (a / t)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hcongr : ∫ x in Set.Ioi 0, (-(-(2 * t * x / (1 + x ^ 2) ^ 2))) •
      (((t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2))) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-a / (t - t / (1 + x ^ 2)) - b / (t / (1 + x ^ 2)))) = (2 / t ^ 2 *
      Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 / t)) * ∫ x in Set.Ioi 0,
        (Real.exp (-(p * x - q / x) ^ 2) + (1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [neg_neg, smul_eq_mul, levyConv_integrand_subst ha hb ht hx]; ring
  rw [hcongr, integral_add (integrableOn_cauchySchlomilch_exp hp hq)
      (integrableOn_cauchySchlomilch_inv_sq hp hq), integral_Ioi_cauchySchlomilch hp hq,
    integral_Ioi_cauchySchlomilch_inv_sq hp hq, show t ^ (-(3 / 2 : ℝ)) = Real.sqrt t / t ^ 2 by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht]; norm_num,
    show p = Real.sqrt b / Real.sqrt t from Real.sqrt_div hb.le t,
    show q = Real.sqrt a / Real.sqrt t from Real.sqrt_div ha.le t]
  field_simp [ht.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne',
    (Real.sqrt_pos.mpr ht).ne']; ring

private lemma measurable_levy_conv (a b t : ℝ) :
    Measurable (fun s : ℝ ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)) :=
  (((measurable_const.sub measurable_id).mul measurable_id).pow_const _).mul
    (Real.measurable_exp.comp ((measurable_const.div (measurable_const.sub measurable_id)).sub
      (measurable_const.div measurable_id)))

/-- Integrability of the finite-time Lévy subordinator convolution kernel on `(0, t)`. -/
theorem integrableOn_levy_conv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-a / (t - s) - b / s)) (Set.Ioo 0 t) := by
  have hint_equiv := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi (levyConvSub_hasDerivWithinAt t) (levyConvSub_antitoneOn ht)
    (fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s))
  rw [levyConvSub_image ht] at hint_equiv; rw [hint_equiv]
  set p := Real.sqrt (b / t); set q := Real.sqrt (a / t)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hsum : IntegrableOn (fun x : ℝ ↦ (2 / t ^ 2 * Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 /
      t)) * ((1 + 1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2))) (Set.Ioi 0) :=
    (((integrableOn_cauchySchlomilch_exp hp hq).add (integrableOn_cauchySchlomilch_inv_sq hp
      hq)).congr_fun (fun x _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _
  exact hsum.congr_fun (fun x hx ↦ by
    rw [neg_neg, smul_eq_mul, levyConv_integrand_subst ha hb ht hx]) measurableSet_Ioi

private lemma integrableOn_weight_sq_mul_levy_conv {a b t c M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hM : ∀ s ∈ Set.Ioo 0 t, (t - 2 * s - c) ^ 2 ≤ M) :
    IntegrableOn (fun s : ℝ ↦ (t - 2 * s - c) ^ 2 * (((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-a / (t - s) - b / s))) (Set.Ioo 0 t) := by
  have hmeas : Measurable (fun s : ℝ ↦ (t - 2 * s - c) ^ 2 *
      (((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s))) :=
    (((measurable_const.sub (measurable_id.const_mul 2)).sub measurable_const).pow_const 2).mul
      (measurable_levy_conv a b t)
  refine ((integrableOn_levy_conv ha hb ht).const_mul M).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hnn : 0 ≤ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s) := mul_nonneg
    (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
  simpa [Real.norm_of_nonneg (mul_nonneg (le_trans (sq_nonneg _) (hM s hs)) hnn)] using
    mul_le_mul_of_nonneg_right (hM s hs) hnn

/-- Second-moment upper bound around the midpoint `t / 2` for the finite-time Lévy convolution
integrand, for `a, b, t > 0`. -/
theorem integral_Ioo_levy_conv_sq_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in Set.Ioo 0 t,
        (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s) ≤
      (2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 +
        2 * ((Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)) ^ 2 * t ^ 2) *
        (∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)) := by
  let p := Real.sqrt (b / t); let q := Real.sqrt (a / t)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  let μ_r := (Real.sqrt a - Real.sqrt b) / (Real.sqrt a + Real.sqrt b)
  let g1 : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-a / (t - s) - b / s)
  let g2 : ℝ → ℝ := fun s ↦ (t - 2 * s - μ_r * t) ^ 2 * g1 s
  have hint1 : IntegrableOn g1 (Set.Ioo 0 t) := integrableOn_levy_conv ha hb ht
  have hint_lhs : IntegrableOn (fun s ↦ (t - 2 * s) ^ 2 * g1 s) (Set.Ioo 0 t) := by
    simpa only [sub_zero] using integrableOn_weight_sq_mul_levy_conv ha hb ht (c := 0) (M := t ^ 2)
      fun s hs ↦ by rw [sub_zero]; nlinarith [hs.1, hs.2]
  have hint_g2 : IntegrableOn g2 (Set.Ioo 0 t) := integrableOn_weight_sq_mul_levy_conv ha hb ht
      (c := μ_r * t) (M := (t + |μ_r * t|) ^ 2) fun s hs ↦ by
    have habs : |t - 2 * s - μ_r * t| ≤ t + |μ_r * t| := (abs_sub _ _).trans
      (add_le_add (abs_le.mpr ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩) le_rfl)
    nlinarith [sq_abs (t - 2 * s - μ_r * t), abs_nonneg (t - 2 * s - μ_r * t)]
  have hpoint : ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s ≤
      (2 * ∫ s in Set.Ioo 0 t, g2 s) + (2 * μ_r ^ 2 * t ^ 2 * ∫ s in Set.Ioo 0 t, g1 s) := by
    have hrhs : ∫ s in Set.Ioo 0 t, (2 * g2 s + 2 * μ_r ^ 2 * t ^ 2 * g1 s) =
        (2 * ∫ s in Set.Ioo 0 t, g2 s) + (2 * μ_r ^ 2 * t ^ 2 * ∫ s in Set.Ioo 0 t, g1 s) := by
      rw [integral_add (hint_g2.const_mul 2) (hint1.const_mul _),
        integral_const_mul, integral_const_mul]
    refine (setIntegral_mono_on hint_lhs ((hint_g2.const_mul 2).add (hint1.const_mul _))
      measurableSet_Ioo fun s hs ↦ ?_).trans_eq hrhs
    have hg1_nn : 0 ≤ g1 s := mul_nonneg (Real.rpow_nonneg (mul_nonneg
      (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((t - 2 * s - μ_r * t) - μ_r * t)] :
      (t - 2 * s) ^ 2 ≤ 2 * (t - 2 * s - μ_r * t) ^ 2 + 2 * (μ_r * t) ^ 2) hg1_nn).trans_eq
      (by dsimp [g2]; ring)
  set Cexp := Real.exp (-(Real.sqrt a + Real.sqrt b) ^ 2 / t)
  have hg2_subst : ∫ s in Set.Ioo 0 t, g2 s ≤
      (8 / (p + q) ^ 3 * Cexp) * (Real.sqrt Real.pi / 2) := by
    have hsub := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
      (levyConvSub_hasDerivWithinAt t) (levyConvSub_antitoneOn ht) g2
    rw [levyConvSub_image ht] at hsub
    rw [hsub, ← integral_Ioi_cauchySchlomilch_second_moment hp hq, ← integral_const_mul]
    have hint_g2x := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
      measurableSet_Ioi (levyConvSub_hasDerivWithinAt t) (levyConvSub_antitoneOn ht) g2).mp
      (by rw [levyConvSub_image ht]; exact hint_g2)
    refine setIntegral_mono_on hint_g2x (((integrableOn_cauchySchlomilch_comp hp hq
      integrable_sq_mul_exp_neg_sq).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi).const_mul _)
      measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [neg_neg, smul_eq_mul]; dsimp [g2, g1]
    rw [show (2 * t * x / (1 + x ^ 2) ^ 2) * ((t - 2 * (t / (1 + x ^ 2)) - μ_r * t) ^ 2 *
        (((t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2))) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-a / (t - t / (1 + x ^ 2)) - b / (t / (1 + x ^ 2))))) =
        (t - 2 * (t / (1 + x ^ 2)) - μ_r * t) ^ 2 * ((2 * t * x / (1 + x ^ 2) ^ 2) *
          (((t - t / (1 + x ^ 2)) * (t / (1 + x ^ 2))) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-a / (t - t / (1 + x ^ 2)) - b / (t / (1 + x ^ 2))))) by ring,
      levyConv_integrand_subst ha hb ht hx]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have h1x : 1 + x ^ 2 ≠ 0 := (by positivity); have hpq : p + q ≠ 0 := (by positivity)
    have hdiff_id : t - 2 * (t / (1 + x ^ 2)) - μ_r * t =
        2 * t * x / ((1 + x ^ 2) * (p + q)) * (p * x - q / x) := by
      rw [show μ_r = (q - p) / (p + q) by
        dsimp [μ_r, p, q]; rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le]
        field_simp [hst, show Real.sqrt a + Real.sqrt b ≠ 0 by positivity]; ring]
      field_simp [h1x, hpq, hx.ne']; ring
    change (t - 2 * (t / (1 + x ^ 2)) - μ_r * t) ^ 2 *
        (2 / t ^ 2 * Cexp * ((1 + 1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2))) ≤ _
    rw [hdiff_id, show (2 * t * x / ((1 + x ^ 2) * (p + q)) * (p * x - q / x)) ^ 2 *
        (2 / t ^ 2 * Cexp * ((1 + 1 / x ^ 2) * Real.exp (-(p * x - q / x) ^ 2))) =
        8 / ((1 + x ^ 2) * (p + q) ^ 2) * Cexp * (p * x - q / x) ^ 2 *
          Real.exp (-(p * x - q / x) ^ 2) by field_simp [ht.ne', hx.ne', h1x, hpq]; ring]
    have hinv1x : 1 / (1 + x ^ 2) ≤ (p + q / x ^ 2) / (p + q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (p + q / x ^ 2) * (1 + x ^ 2) - (p + q) = p * x ^ 2 + q / x ^ 2 by
        field_simp [hx.ne']; ring, show 0 < p * x ^ 2 + q / x ^ 2 by positivity]
    have hscale : 8 / ((1 + x ^ 2) * (p + q) ^ 2) ≤ 8 / (p + q) ^ 3 * (p + q / x ^ 2) := by
      rw [show 8 / ((1 + x ^ 2) * (p + q) ^ 2) = 8 / (p + q) ^ 2 * (1 / (1 + x ^ 2)) by
          field_simp [h1x, hpq], show 8 / (p + q) ^ 3 * (p + q / x ^ 2) =
          8 / (p + q) ^ 2 * ((p + q / x ^ 2) / (p + q)) by field_simp [hpq, hx.ne']]
      exact mul_le_mul_of_nonneg_left hinv1x (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hscale
      (by positivity : 0 ≤ Cexp * (p * x - q / x) ^ 2 * Real.exp (-(p * x - q / x) ^ 2))]
  have h2g2 : 2 * ∫ s in Set.Ioo 0 t, g2 s ≤
      2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 * ∫ s in Set.Ioo 0 t, g1 s := by
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hI1 : ∫ s in Set.Ioo 0 t, g1 s = Real.sqrt Real.pi * (1 / p + 1 / q) / t ^ 2 * Cexp := by
      dsimp [g1]; rw [integral_Ioo_levy_conv ha hb ht, show t ^ (-(3 / 2 : ℝ)) = Real.sqrt t /
        t ^ 2 by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht]; norm_num,
        show p = Real.sqrt b / Real.sqrt t from Real.sqrt_div hb.le t,
        show q = Real.sqrt a / Real.sqrt t from Real.sqrt_div ha.le t]
      congr 1; field_simp [ht.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hst]
      ring
    have hRHS_eq : 2 * t ^ 3 / (Real.sqrt a + Real.sqrt b) ^ 2 * ∫ s in Set.Ioo 0 t, g1 s =
        2 * Real.sqrt Real.pi / (p * q * (p + q)) * Cexp := by
      rw [hI1, show Real.sqrt a + Real.sqrt b = Real.sqrt t * (p + q) by
        dsimp [p, q]; rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le]; field_simp [hst]; ring,
        mul_pow, Real.sq_sqrt ht.le, ← mul_assoc]; congr 1
      field_simp [ht.ne', hp.ne', hq.ne', hst]; ring
    have hfrac : 8 / (p + q) ^ 3 ≤ 2 / (p * q * (p + q)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p - q), mul_pos hp hq, show 0 < p + q by positivity]
    have hmul := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ Real.sqrt Real.pi * Cexp)
    exact (by linarith [hg2_subst, hmul] : 2 * ∫ s in Set.Ioo 0 t, g2 s ≤
      2 / (p * q * (p + q)) * (Real.sqrt Real.pi * Cexp)).trans_eq (by rw [hRHS_eq]; ring)
  rw [show (∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-a / (t - s) - b / s)) = ∫ s in Set.Ioo 0 t, (t - 2 * s) ^ 2 * g1 s from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [g1]; ring]
  exact (hpoint.trans (add_le_add h2g2 le_rfl)).trans_eq (by dsimp [g1, μ_r]; rw [← add_mul])

end Papers.arxiv_2502_01037
