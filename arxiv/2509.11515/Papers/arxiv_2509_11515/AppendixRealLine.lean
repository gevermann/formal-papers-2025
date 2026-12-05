module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Whole-Line Fourier Multiplier Bounds and Convergence (Appendix Lemmas A1 and A2)

This module proves the whole-real-line technical estimates from the Appendix of `arXiv:2509.11515`
for the standard Fourier transform $\widehat{G}(p)$, the non-selfadjoint symbol
$\lambda_{a,b}(p) = p^4 - a - i b p$, and the multiplier norms $N_{a,b}$ and $N_{a,b,m}$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_11515.norm_realFourierTransform_le`,
  `Papers.arxiv_2509_11515.eLpNorm_realFourierTransform_top_le`,
  `Papers.arxiv_2509_11515.continuous_realFourierTransform`,
  `Papers.arxiv_2509_11515.realFourierTransform_zero_eq_zero_iff`: $L^1(\mathbb{R}) \to
  L^\infty(\mathbb{R})$ Fourier bound, continuity, and zero-frequency zero-mean criterion.
* `Papers.arxiv_2509_11515.norm_sq_realLineSymbol`,
  `Papers.arxiv_2509_11515.exists_pos_le_norm_realLineSymbol`,
  `Papers.arxiv_2509_11515.abs_mul_abs_le_norm_realLineSymbol`,
  `Papers.arxiv_2509_11515.hasDerivAt_realFourierTransform`,
  `Papers.arxiv_2509_11515.norm_realFourierTransform_sub_zero_le`: symbol lower bounds and
  first-moment Fourier differentiability / Fundamental Theorem of Calculus estimate.
* `Papers.arxiv_2509_11515.realLineMultiplierNorm_lt_top_of_pos`,
  `Papers.arxiv_2509_11515.realLineMultiplierNorm_zero_lt_top_iff`: finiteness of $N_{a,b}$.
* `Papers.arxiv_2509_11515.integrable_of_tendsto_eLpNorm_one`,
  `Papers.arxiv_2509_11515.tendsto_realLineMultiplier_of_pos`,
  `Papers.arxiv_2509_11515.tendsto_realLineMultiplier_of_zero`: $L^1$ limit integrability,
  $L^\infty$ multiplier convergence, and preservation of $2\sqrt{\pi} N_{a,b} l \le 1 -
  \varepsilon$.

## Source correspondence

* Equation (5.2) (`nfnldbi.tex:1083-1086`): `norm_realFourierTransform_le`,
  `eLpNorm_realFourierTransform_top_le`.
* Lemma A1 (`nfnldbi.tex:1104-1200`): `realLineMultiplierNorm_lt_top_of_pos`,
  `realLineMultiplierNorm_zero_lt_top_iff`.
* Lemma A2 (`nfnldbi.tex:1221-1404`): `tendsto_realLineMultiplier_of_pos`,
  `tendsto_realLineMultiplier_of_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate

/-! ### Section 1: Pointwise, $L^\infty$, and Continuity Properties of $\widehat{G}$ -/

private theorem norm_fourierKernel (p x : ℝ) :
    ‖Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (p : ℂ) * (x : ℂ)) = ((-p * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-p * x)

private theorem integrable_fourierIntegrand {G : ℝ → ℝ} (hG : Integrable G volume) (p : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)) volume :=
  hG.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_fourierKernel, one_mul, Complex.norm_real])

/-- Pointwise bound $|\widehat{G}(p)| \le (2\pi)^{-1/2} \int_{\mathbb{R}} |G(x)|\,dx$. -/
theorem norm_realFourierTransform_le (G : ℝ → ℝ) (p : ℝ) :
    ‖realFourierTransform G p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |G x| := by
  rw [realFourierTransform_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos))]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [norm_mul, norm_fourierKernel, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- For an integrable kernel $G \in L^1(\mathbb{R})$, its Fourier transform $\widehat{G}$ is
continuous on $\mathbb{R}$. -/
theorem continuous_realFourierTransform {G : ℝ → ℝ} (hG : Integrable G volume) :
    Continuous (realFourierTransform G) := by
  rw [funext (realFourierTransform_apply G)]
  refine Continuous.const_smul (continuous_of_dominated
    (fun p ↦ (integrable_fourierIntegrand hG p).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_fourierKernel, one_mul, Complex.norm_real]) hG.norm
    (Filter.Eventually.of_forall fun x ↦ by fun_prop)) ((Real.sqrt (2 * Real.pi))⁻¹)

/-- Essential-supremum Fourier bound
$\|\widehat{G}\|_{L^\infty(\mathbb{R})} \le (2\pi)^{-1/2} \|G\|_{L^1(\mathbb{R})}$. -/
theorem eLpNorm_realFourierTransform_top_le {G : ℝ → ℝ} (hG : Integrable G volume) :
    eLpNorm (realFourierTransform G) ⊤ volume ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * eLpNorm G 1 volume := by
  rw [eLpNorm_exponent_top (continuous_realFourierTransform hG).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound
    (Filter.Eventually.of_forall fun p ↦ norm_realFourierTransform_le G p)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),
    show (∫ x : ℝ, |G x|) = ∫ x : ℝ, ‖G x‖ by simp only [Real.norm_eq_abs],
    ofReal_integral_norm_eq_lintegral_eNorm hG,
    eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]

/-- Linearity of `realFourierTransform` on differences of $L^1(\mathbb{R})$ functions. -/
theorem realFourierTransform_sub {G₁ G₂ : ℝ → ℝ} (hG₁ : Integrable G₁ volume)
    (hG₂ : Integrable G₂ volume) (p : ℝ) :
    realFourierTransform (fun x : ℝ ↦ G₁ x - G₂ x) p =
      realFourierTransform G₁ p - realFourierTransform G₂ p := by
  rw [realFourierTransform_apply, realFourierTransform_apply, realFourierTransform_apply,
    ← smul_sub, ← integral_sub (integrable_fourierIntegrand hG₁ p)
      (integrable_fourierIntegrand hG₂ p)]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [Complex.ofReal_sub, mul_sub])

/-- Conjugate symmetry $\widehat{G}(-p) = \overline{\widehat{G}(p)}$ for real-valued kernels
$G : \mathbb{R} \to \mathbb{R}$. -/
theorem realFourierTransform_neg (G : ℝ → ℝ) (p : ℝ) :
    realFourierTransform G (-p) = star (realFourierTransform G p) := by
  rw [realFourierTransform_apply, realFourierTransform_apply, Complex.real_smul,
    Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]; congr 2; simp

/-- Zero-frequency evaluation $\widehat{G}(0) = (2\pi)^{-1/2} \int_{\mathbb{R}} G(x)\,dx$. -/
theorem realFourierTransform_zero (G : ℝ → ℝ) :
    realFourierTransform G 0 = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) • ((∫ x : ℝ, G x : ℝ) : ℂ) := by
  rw [realFourierTransform_apply]
  congr 1
  rw [show (∫ x : ℝ, Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) * (G x : ℂ)) =
    ∫ x : ℝ, (G x : ℂ) by simp]
  exact integral_ofReal

/-- Zero-frequency vanishing $\widehat{G}(0) = 0$ is equivalent to the orthogonality condition
$\int_{\mathbb{R}} G(x)\,dx = 0$. -/
theorem realFourierTransform_zero_eq_zero_iff {G : ℝ → ℝ} :
    realFourierTransform G 0 = 0 ↔ HasRealLineZeroMean G := by
  rw [realFourierTransform_zero, hasRealLineZeroMean_iff, smul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_right (inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))

/-! ### Section 2: Symbol Lower Bounds and First-Moment Derivative of $\widehat{G}$ -/

/-- Continuity of the symbol $p \mapsto \lambda_{a,b}(p) = p^4 - a - i b p$. -/
theorem continuous_realLineSymbol (a b : ℝ) : Continuous (realLineSymbol a b) := by
  rw [funext (realLineSymbol_apply a b)]; fun_prop

/-- Conjugate symmetry $\lambda_{a,b}(-p) = \overline{\lambda_{a,b}(p)}$ of the symbol. -/
theorem realLineSymbol_neg (a b p : ℝ) :
    realLineSymbol a b (-p) = star (realLineSymbol a b p) := by
  rw [realLineSymbol_apply, realLineSymbol_apply]; simp [mul_assoc]; ring

/-- Squared modulus identity $|\lambda_{a,b}(p)|^2 = (p^4 - a)^2 + b^2 p^2$. -/
theorem norm_sq_realLineSymbol (a b p : ℝ) :
    ‖realLineSymbol a b p‖ ^ 2 = (p ^ 4 - a) ^ 2 + b ^ 2 * p ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, show realLineSymbol a b p =
    ((p ^ 4 - a : ℝ) : ℂ) + ((-b * p : ℝ) : ℂ) * Complex.I by
      rw [realLineSymbol_apply]; push_cast; ring,
    Complex.normSq_add_mul_I]
  ring

/-- Uniform drift lower bound $|b| |p| \le |\lambda_{a,b}(p)|$ for all $a, b, p \in
\mathbb{R}$. -/
theorem abs_mul_abs_le_norm_realLineSymbol (a b p : ℝ) :
    |b| * |p| ≤ ‖realLineSymbol a b p‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, sq_abs, sq_abs, norm_sq_realLineSymbol]
  linarith [sq_nonneg (p ^ 4 - a)]

/-- For $a > 0$ and $b \ne 0$, the symbol modulus $|\lambda_{a,b}(p)|$ is bounded below on
$\mathbb{R}$ by a uniform positive constant. -/
theorem exists_pos_le_norm_realLineSymbol {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, c ≤ ‖realLineSymbol a b p‖ := by
  have hc_sq_pos : 0 < min ((a / 2) ^ 2) (b ^ 2 * Real.sqrt (a / 2)) :=
    lt_min (by positivity) (mul_pos (sq_pos_of_ne_zero hb) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨Real.sqrt (min ((a / 2) ^ 2) (b ^ 2 * Real.sqrt (a / 2))),
    Real.sqrt_pos.mpr hc_sq_pos, fun p ↦ Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩⟩
  rw [norm_sq_realLineSymbol]
  rcases le_total (p ^ 4) (a / 2) with hp | hp
  · exact le_trans (min_le_left _ _)
      (by nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg p)])
  · have hp2 : Real.sqrt (a / 2) ≤ p ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨sq_nonneg p, by linarith [show (p ^ 2) ^ 2 = p ^ 4 by ring]⟩
    exact le_trans (min_le_right _ _)
      (by linarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg b), sq_nonneg (p ^ 4 - a)])

/-- For $a > 0$ and $b \ne 0$, the symbol $\lambda_{a,b}(p)$ never vanishes on $\mathbb{R}$. -/
theorem realLineSymbol_ne_zero_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (p : ℝ) :
    realLineSymbol a b p ≠ 0 := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_norm_realLineSymbol ha hb
  exact norm_ne_zero_iff.mp (ne_of_gt (hc.trans_le (hle p)))

/-- At $a = 0$, the symbol $\lambda_{0,b}(p) = p^4 - i b p$ vanishes if and only if $p = 0$. -/
theorem realLineSymbol_zero_eq_zero_iff (b p : ℝ) :
    realLineSymbol 0 b p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖realLineSymbol 0 b p‖ ^ 2 = 0 := by rw [h, norm_zero, sq, zero_mul]
  rw [norm_sq_realLineSymbol, sub_zero] at hsq
  have hp4_sq : (p ^ 4) ^ 2 = 0 := by
    linarith [sq_nonneg (p ^ 4), mul_nonneg (sq_nonneg b) (sq_nonneg p)]
  exact (pow_eq_zero_iff (by norm_num)).mp ((pow_eq_zero_iff (by norm_num)).mp hp4_sq)

private theorem ae_realLineSymbol_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ p : ℝ ∂volume, realLineSymbol a b p ≠ 0 := by
  have hp0 : ∀ᵐ p : ℝ ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hp0] with p hp hsym
  have hle := abs_mul_abs_le_norm_realLineSymbol a b p
  rw [hsym, norm_zero] at hle
  linarith [mul_pos (abs_pos.mpr hb) (abs_pos.mpr hp)]

private theorem aestronglyMeasurable_div_realLineSymbol {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (a b : ℝ) :
    AEStronglyMeasurable (fun p : ℝ ↦ g p / realLineSymbol a b p) volume :=
  hg.div₀ (continuous_realLineSymbol a b).aestronglyMeasurable

private theorem aestronglyMeasurable_pow_four_mul_div_realLineSymbol {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (a b : ℝ) :
    AEStronglyMeasurable (fun p : ℝ ↦ (p : ℂ) ^ 4 * g p / realLineSymbol a b p) volume :=
  ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun p : ℝ ↦ (p : ℂ) ^ 4)).mul
    hg).div₀ (continuous_realLineSymbol a b).aestronglyMeasurable

private theorem eLpNorm_pow_four_mul_div_realLineSymbol_le {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * g p / realLineSymbol a b p) ⊤ volume ≤
      2 * eLpNorm g ⊤ volume +
        ENNReal.ofReal |a| * eLpNorm (fun p : ℝ ↦ g p / realLineSymbol a b p) ⊤ volume := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_pow_four_mul_div_realLineSymbol hg a b),
    eLpNorm_exponent_top hg,
    eLpNorm_exponent_top (aestronglyMeasurable_div_realLineSymbol hg a b)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_realLineSymbol_ne_zero a hb, ae_le_eLpNormEssSup (f := g) (μ := volume),
    ae_le_eLpNormEssSup (f := fun p : ℝ ↦ g p / realLineSymbol a b p) (μ := volume)]
    with p hsym hg_le hdiv_le
  have hid : (p : ℂ) ^ 4 * g p / realLineSymbol a b p =
      g p + (a : ℂ) * (g p / realLineSymbol a b p) +
        (Complex.I * (b : ℂ) * (p : ℂ) / realLineSymbol a b p) * g p := by
    have hp4 : (p : ℂ) ^ 4 =
        realLineSymbol a b p + (a : ℂ) + Complex.I * (b : ℂ) * (p : ℂ) := by
      rw [realLineSymbol_apply]; ring
    rw [hp4]; field_simp [hsym]
  have hbp_le : ‖Complex.I * (b : ℂ) * (p : ℂ) / realLineSymbol a b p‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact div_le_one_of_le₀ (abs_mul_abs_le_norm_realLineSymbol a b p) (norm_nonneg _)
  have hnorm_le : ‖(p : ℂ) ^ 4 * g p / realLineSymbol a b p‖ ≤
      2 * ‖g p‖ + |a| * ‖g p / realLineSymbol a b p‖ := by
    rw [hid]
    have h1 := norm_add_le (g p + (a : ℂ) * (g p / realLineSymbol a b p))
      ((Complex.I * (b : ℂ) * (p : ℂ) / realLineSymbol a b p) * g p)
    have h2 := norm_add_le (g p) ((a : ℂ) * (g p / realLineSymbol a b p))
    have h3 : ‖(a : ℂ) * (g p / realLineSymbol a b p)‖ = |a| * ‖g p / realLineSymbol a b p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖(Complex.I * (b : ℂ) * (p : ℂ) / realLineSymbol a b p) * g p‖ ≤ ‖g p‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hbp_le
    linarith
  calc ‖(p : ℂ) ^ 4 * g p / realLineSymbol a b p‖ₑ
      ≤ ENNReal.ofReal (2 * ‖g p‖ + |a| * ‖g p / realLineSymbol a b p‖) :=
        (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hnorm_le)
    _ = 2 * ‖g p‖ₑ + ENNReal.ofReal |a| * ‖g p / realLineSymbol a b p‖ₑ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat, ofReal_norm, ofReal_norm]
    _ ≤ 2 * eLpNormEssSup g volume +
        ENNReal.ofReal |a| *
          eLpNormEssSup (fun p : ℝ ↦ g p / realLineSymbol a b p) volume := by gcongr

private def realFourierTransformDeriv (G : ℝ → ℝ) (p : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
    ∫ x : ℝ, -(Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)

private theorem norm_fourierDerivIntegrand (G : ℝ → ℝ) (p x : ℝ) :
    ‖-(Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)‖ =
      |x * G x| := by
  rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_fourierKernel,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

private theorem integrable_fourierDerivIntegrand {G : ℝ → ℝ}
    (hxG : Integrable (fun x : ℝ ↦ x * G x) volume) (p : ℝ) :
    Integrable (fun x : ℝ ↦
      -(Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ))
      volume := by
  refine hxG.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [show (fun x : ℝ ↦
        -(Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)) =
      fun x : ℝ ↦ (-Complex.I * Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ)))) *
        ((x * G x : ℝ) : ℂ) by ext x; push_cast; ring]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hxG.aestronglyMeasurable)
  · rw [norm_fourierDerivIntegrand, Real.norm_eq_abs]

/-- Differentiability under the integral sign for $\widehat{G}(p)$ when $G \in L^1(\mathbb{R})$
and $x G(x) \in L^1(\mathbb{R})$. -/
theorem hasDerivAt_realFourierTransform {G : ℝ → ℝ} (hG : Integrable G volume)
    (hxG : Integrable (fun x : ℝ ↦ x * G x) volume) (p : ℝ) :
    HasDerivAt (realFourierTransform G)
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
        ∫ x : ℝ, -(Complex.I * (x : ℂ)) *
          Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)) p := by
  have hint_deriv : HasDerivAt
      (fun q : ℝ ↦ ∫ x : ℝ, Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))) * (G x : ℂ))
      (∫ x : ℝ, -(Complex.I * (x : ℂ)) *
        Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (G x : ℂ)) p := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F := fun q x : ℝ ↦ Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))) * (G x : ℂ))
      (F' := fun q x : ℝ ↦
        -(Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (q : ℂ) * (x : ℂ))) * (G x : ℂ))
      (bound := fun x : ℝ ↦ ‖x * G x‖) Filter.univ_mem
      (Filter.Eventually.of_forall fun q ↦
        (integrable_fourierIntegrand hG q).aestronglyMeasurable)
      (integrable_fourierIntegrand hG p)
      (integrable_fourierDerivIntegrand hxG p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x q _ ↦ by
        rw [norm_fourierDerivIntegrand, Real.norm_eq_abs])
      hxG.norm ?_).2
    refine Filter.Eventually.of_forall fun x q _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ -(Complex.I * (r : ℂ) * (x : ℂ)))
        (-(Complex.I * (x : ℂ))) q := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (-Complex.I) * (r : ℂ) * (x : ℂ))
          ((-Complex.I) * 1 * (x : ℂ)) q :=
        (((hasDerivAt_id q).ofReal_comp).const_mul (-Complex.I)).mul_const (x : ℂ)
      convert h1 using 1 <;> [ext r; skip] <;> ring
    convert (hlin.cexp).mul_const (G x : ℂ) using 1; ring
  rw [funext (realFourierTransform_apply G)]
  exact hint_deriv.const_smul ((Real.sqrt (2 * Real.pi))⁻¹)

private theorem continuous_realFourierTransformDeriv {G : ℝ → ℝ}
    (hxG : Integrable (fun x : ℝ ↦ x * G x) volume) :
    Continuous (realFourierTransformDeriv G) :=
  Continuous.const_smul (continuous_of_dominated
    (fun p ↦ (integrable_fourierDerivIntegrand hxG p).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [norm_fourierDerivIntegrand, Real.norm_eq_abs]) hxG.norm
    (Filter.Eventually.of_forall fun x ↦ by fun_prop)) ((Real.sqrt (2 * Real.pi))⁻¹)

private theorem norm_realFourierTransformDeriv_le (G : ℝ → ℝ) (p : ℝ) :
    ‖realFourierTransformDeriv G p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |x * G x| := by
  unfold realFourierTransformDeriv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos))]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ norm_fourierDerivIntegrand G p x))

/-- Fundamental Theorem of Calculus increment bound
$|\widehat{G}(p) - \widehat{G}(0)| \le (2\pi)^{-1/2} \bigl(\int_{\mathbb{R}} |x G(x)|\,dx\bigr)
|p|$ for $G, x G \in L^1(\mathbb{R})$. -/
theorem norm_realFourierTransform_sub_zero_le {G : ℝ → ℝ} (hG : Integrable G volume)
    (hxG : Integrable (fun x : ℝ ↦ x * G x) volume) (p : ℝ) :
    ‖realFourierTransform G p - realFourierTransform G 0‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (∫ x : ℝ, |x * G x|) * |p| := by
  have hftc : ∫ s in (0 : ℝ)..p, realFourierTransformDeriv G s =
      realFourierTransform G p - realFourierTransform G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_realFourierTransform hG hxG s)
      ((continuous_realFourierTransformDeriv hxG).intervalIntegrable 0 p)
  rw [← hftc]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := p) (C := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |x * G x|)
    (f := realFourierTransformDeriv G) (fun s _ ↦ norm_realFourierTransformDeriv_le G s)

/-! ### Section 3: Finiteness of $N_{a,b}$ (Lemma A1) -/

private theorem eLpNorm_realFourierTransform_div_symbol_pos_le {G : ℝ → ℝ}
    (hG : Integrable G volume) {a b c : ℝ} (hc : 0 < c)
    (hsym : ∀ p : ℝ, c ≤ ‖realLineSymbol a b p‖) :
    eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / c) * eLpNorm G 1 volume := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_div_realLineSymbol
    (continuous_realFourierTransform hG).aestronglyMeasurable a b)]
  refine (eLpNormEssSup_le_of_ae_bound (C := ((Real.sqrt (2 * Real.pi))⁻¹ / c) * ∫ x : ℝ, |G x|)
    (Filter.Eventually.of_forall fun p ↦ ?_)).trans_eq ?_
  · rw [norm_div]
    exact (div_le_div₀ (by positivity) (norm_realFourierTransform_le G p) hc
      (hsym p)).trans_eq (by ring)
  · rw [ENNReal.ofReal_mul (by positivity),
      show (∫ x : ℝ, |G x|) = ∫ x : ℝ, ‖G x‖ by simp only [Real.norm_eq_abs],
      ofReal_integral_norm_eq_lintegral_eNorm hG,
      eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]

private theorem eLpNorm_realFourierTransform_div_symbol_zero_le {G : ℝ → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : ℝ ↦ x * G x) volume)
    (horth : HasRealLineZeroMean G) {b : ℝ} (hb : b ≠ 0) :
    eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / |b|) *
        eLpNorm (fun x : ℝ ↦ x * G x) 1 volume := by
  have hG0 : realFourierTransform G 0 = 0 := realFourierTransform_zero_eq_zero_iff.mpr horth
  have hint_nonneg : 0 ≤ ∫ x : ℝ, |x * G x| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [eLpNorm_exponent_top (aestronglyMeasurable_div_realLineSymbol
    (continuous_realFourierTransform hG).aestronglyMeasurable 0 b)]
  refine (eLpNormEssSup_le_of_ae_bound
    (C := ((Real.sqrt (2 * Real.pi))⁻¹ / |b|) * ∫ x : ℝ, |x * G x|)
    (Filter.Eventually.of_forall fun p ↦ ?_)).trans_eq ?_
  · by_cases hp : p = 0
    · subst hp; rw [hG0, zero_div, norm_zero]; positivity
    · have hbp_pos : 0 < |b| * |p| := mul_pos (abs_pos.mpr hb) (abs_pos.mpr hp)
      have hnum : ‖realFourierTransform G p‖ ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * (∫ x : ℝ, |x * G x|) * |p| := by
        simpa only [hG0, sub_zero] using norm_realFourierTransform_sub_zero_le hG hxG p
      rw [norm_div]
      exact (div_le_div₀ (by positivity) hnum hbp_pos
        (abs_mul_abs_le_norm_realLineSymbol 0 b p)).trans_eq
        (by field_simp [abs_ne_zero.mpr hp, abs_ne_zero.mpr hb])
  · rw [ENNReal.ofReal_mul (by positivity),
      show (∫ x : ℝ, |x * G x|) = ∫ x : ℝ, ‖x * G x‖ by simp only [Real.norm_eq_abs],
      ofReal_integral_norm_eq_lintegral_eNorm hxG,
      eLpNorm_one_eq_lintegral_eNorm hxG.aestronglyMeasurable]

private theorem realLineMultiplierNorm_lt_top_of_div {G : ℝ → ℝ} (hG : Integrable G volume)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (hdiv : eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume < ⊤) :
    realLineMultiplierNorm G a b < ⊤ := by
  have hGhat : eLpNorm (realFourierTransform G) ⊤ volume < ⊤ :=
    (eLpNorm_realFourierTransform_top_le hG).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top)
  rw [realLineMultiplierNorm_def]
  exact max_lt hdiv ((eLpNorm_pow_four_mul_div_realLineSymbol_le
    (continuous_realFourierTransform hG).aestronglyMeasurable a hb).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hGhat,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv⟩))

/-- For $G \in L^1(\mathbb{R})$, $a > 0$, and $b \ne 0$, the multiplier norm $N_{a,b}$ is
finite. -/
theorem realLineMultiplierNorm_lt_top_of_pos {G : ℝ → ℝ} (hG : Integrable G volume)
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    realLineMultiplierNorm G a b < ⊤ := by
  obtain ⟨c, hc, hsym⟩ := exists_pos_le_norm_realLineSymbol ha hb
  exact realLineMultiplierNorm_lt_top_of_div hG a hb
    ((eLpNorm_realFourierTransform_div_symbol_pos_le hG hc hsym).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top))

/-- For $G \in L^1(\mathbb{R})$ with $x G(x) \in L^1(\mathbb{R})$ and $b \ne 0$, the critical
multiplier norm $N_{0,b}$ is finite if and only if $\int_{\mathbb{R}} G(x)\,dx = 0$. -/
theorem realLineMultiplierNorm_zero_lt_top_iff {G : ℝ → ℝ} (hG : Integrable G volume)
    (hxG : Integrable (fun x : ℝ ↦ x * G x) volume) {b : ℝ} (hb : b ≠ 0) :
    realLineMultiplierNorm G 0 b < ⊤ ↔ HasRealLineZeroMean G := by
  refine ⟨fun hN ↦ ?_, fun horth ↦ realLineMultiplierNorm_lt_top_of_div hG 0 hb
    ((eLpNorm_realFourierTransform_div_symbol_zero_le hG hxG horth hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memLp_one_iff_integrable.mpr hxG).eLpNorm_lt_top))⟩
  rw [realLineMultiplierNorm_def] at hN
  have hdiv_lt :
      eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume < ⊤ :=
    (le_max_left _ _).trans_lt hN
  rw [eLpNorm_exponent_top (aestronglyMeasurable_div_realLineSymbol
    (continuous_realFourierTransform hG).aestronglyMeasurable 0 b)] at hdiv_lt
  set M : ℝ :=
    (eLpNormEssSup (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol 0 b p) volume).toReal
  have hae_le : ∀ᵐ p : ℝ ∂volume, ‖realFourierTransform G p‖ ≤ M * ‖realLineSymbol 0 b p‖ := by
    filter_upwards [ae_realLineSymbol_ne_zero 0 hb, ae_le_eLpNormEssSup
      (f := fun p : ℝ ↦ realFourierTransform G p / realLineSymbol 0 b p) (μ := volume)]
      with p hsym hp_le
    have hfp : ‖realFourierTransform G p / realLineSymbol 0 b p‖ ≤ M :=
      (ENNReal.ofReal_le_iff_le_toReal hdiv_lt.ne).mp (by simpa only [ofReal_norm] using hp_le)
    exact (div_le_iff₀ (norm_pos_iff.mpr hsym)).mp (by simpa only [norm_div] using hfp)
  have hclosed : IsClosed {p : ℝ | ‖realFourierTransform G p‖ ≤ M * ‖realLineSymbol 0 b p‖} :=
    isClosed_le (continuous_realFourierTransform hG).norm
      (continuous_const.mul (continuous_realLineSymbol 0 b).norm)
  have hcompl_empty :
      {p : ℝ | ‖realFourierTransform G p‖ ≤ M * ‖realLineSymbol 0 b p‖}ᶜ = ∅ :=
    (hclosed.isOpen_compl.measure_eq_zero_iff (volume : Measure ℝ)).mp (ae_iff.mp hae_le)
  have h0_mem : 0 ∈ {p : ℝ | ‖realFourierTransform G p‖ ≤ M * ‖realLineSymbol 0 b p‖} := by
    by_contra hnot
    have hmem : (0 : ℝ) ∈ {p : ℝ | ‖realFourierTransform G p‖ ≤ M * ‖realLineSymbol 0 b p‖}ᶜ :=
      hnot
    rw [hcompl_empty] at hmem; exact hmem
  exact realFourierTransform_zero_eq_zero_iff.mp
    (norm_le_zero_iff.mp (by simpa [realLineSymbol_apply] using h0_mem))

/-! ### Section 4: $L^1(\mathbb{R})$ Limit Integrability and Multiplier Convergence (Lemma A2) -/

/-- If $G_m \in L^1(\mathbb{R})$ for every $m \in \mathbb{N}$ and $\|G_m - G\|_{L^1(\mathbb{R})}
\to 0$, then the limit $G$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_of_tendsto_eLpNorm_one {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGm : ∀ m : ℕ, Integrable (G_seq m) volume)
    (hconv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0)) :
    Integrable G volume := by
  obtain ⟨m, hm⟩ := (hconv.eventually (Iio_mem_nhds zero_lt_one)).exists
  rw [show G = fun x : ℝ ↦ G_seq m x - (G_seq m x - G x) by ext x; ring]
  exact (hGm m).sub (memLp_one_iff_integrable.mp (memLp_iff.mpr (hm.trans_le le_top)))

private theorem tendsto_eLpNorm_top_of_sub {f_seq : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hfin : eLpNorm f ⊤ volume < ⊤)
    (hsub : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume)
      atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ eLpNorm (f_seq m) ⊤ volume) atTop (nhds (eLpNorm f ⊤ volume)) ∧
    Tendsto (fun m : ℕ ↦ (eLpNorm (f_seq m) ⊤ volume).toReal)
      atTop (nhds (eLpNorm f ⊤ volume).toReal) := by
  have hsub_toReal : Tendsto
      (fun m : ℕ ↦ (eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
  have hev_lt : ∀ᶠ m : ℕ in atTop, eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume < 1 :=
    hsub.eventually (Iio_mem_nhds zero_lt_one)
  have hle1 : ∀ m : ℕ, eLpNorm (f_seq m) ⊤ volume ≤
      eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume + eLpNorm f ⊤ volume := fun m ↦
    (congrArg (fun h ↦ eLpNorm h ⊤ volume) (by ext p; simp : f_seq m =
      (fun p : ℝ ↦ f_seq m p - f p) + f)).trans_le (eLpNorm_add_le le_top)
  have hle2 : ∀ m : ℕ, eLpNorm f ⊤ volume ≤
      eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume + eLpNorm (f_seq m) ⊤ volume := fun m ↦
    (congrArg (fun h ↦ eLpNorm h ⊤ volume) (by ext p; simp : f =
      -(fun p : ℝ ↦ f_seq m p - f p) + f_seq m)).trans_le
      ((eLpNorm_add_le le_top).trans_eq (by rw [eLpNorm_neg]))
  have htoReal : Tendsto (fun m : ℕ ↦ (eLpNorm (f_seq m) ⊤ volume).toReal)
      atTop (nhds (eLpNorm f ⊤ volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub_toReal
    filter_upwards [hev_lt] with m hm
    have hd_ne : eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume ≠ ⊤ := (hm.trans_le le_top).ne
    have hfm_ne : eLpNorm (f_seq m) ⊤ volume ≠ ⊤ :=
      ((hle1 m).trans_lt (ENNReal.add_lt_top.mpr ⟨hm.trans_le le_top, hfin⟩)).ne
    have hb1 : (eLpNorm (f_seq m) ⊤ volume).toReal ≤
        (eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume).toReal +
          (eLpNorm f ⊤ volume).toReal := by
      rw [← ENNReal.toReal_add hd_ne hfin.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd_ne, hfin.ne⟩) (hle1 m)
    have hb2 : (eLpNorm f ⊤ volume).toReal ≤
        (eLpNorm (fun p : ℝ ↦ f_seq m p - f p) ⊤ volume).toReal +
          (eLpNorm (f_seq m) ⊤ volume).toReal := by
      rw [← ENNReal.toReal_add hd_ne hfm_ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd_ne, hfm_ne⟩) (hle2 m)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨?_, htoReal⟩
  have hofReal := ENNReal.tendsto_ofReal htoReal
  rw [ENNReal.ofReal_toReal hfin.ne] at hofReal
  refine hofReal.congr' ?_
  filter_upwards [hev_lt] with m hm
  exact ENNReal.ofReal_toReal
    ((hle1 m).trans_lt (ENNReal.add_lt_top.mpr ⟨hm.trans_le le_top, hfin⟩)).ne

private theorem toReal_max_eq {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (max x y).toReal = max x.toReal y.toReal := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (ENNReal.toReal_mono hy hxy)]
  · rw [max_eq_left hyx, max_eq_left (ENNReal.toReal_mono hx hyx)]

private def MultiplierConvProp (G_seq : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (a b l ε : ℝ) : Prop :=
  Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
    realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
    atTop (nhds 0) ∧
  Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
    realLineSymbol a b p - (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p)
    ⊤ volume) atTop (nhds 0) ∧
  Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
    realLineSymbol a b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
    realFourierTransform G p / realLineSymbol a b p) ⊤ volume)) ∧
  Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
    realLineSymbol a b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
    (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume)) ∧
  realLineMultiplierNorm G a b < ⊤ ∧
  2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l ≤ 1 - ε

private theorem tendsto_const_mul_zero {c : ℝ≥0∞} (hc : c ≠ ⊤) {u : ℕ → ℝ≥0∞}
    (hu : Tendsto u atTop (nhds 0)) : Tendsto (fun m : ℕ ↦ c * u m) atTop (nhds 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hu (Or.inr hc)

private theorem realLineMultiplier_convergence_tail {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGm : ∀ m : ℕ, Integrable (G_seq m) volume) (hG : Integrable G volume)
    (hG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0)) {a b l ε : ℝ} (hb : b ≠ 0) (hN : realLineMultiplierNorm G a b < ⊤)
    (hNm : ∀ m : ℕ, realLineMultiplierNorm (G_seq m) a b < ⊤)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε)
    (hdiv : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0)) : MultiplierConvProp G_seq G a b l ε := by
  have hft : Tendsto (fun m : ℕ ↦ eLpNorm
      (fun p : ℝ ↦ realFourierTransform (G_seq m) p - realFourierTransform G p) ⊤ volume)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0))
      (tendsto_const_mul_zero (c := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹))
        ENNReal.ofReal_ne_top hG_conv) (fun _ ↦ zero_le) fun m ↦ ?_
    rw [show (fun p : ℝ ↦ realFourierTransform (G_seq m) p - realFourierTransform G p) =
      realFourierTransform (fun x : ℝ ↦ G_seq m x - G x) from
      funext fun p ↦ (realFourierTransform_sub (hGm m) hG p).symm]
    exact eLpNorm_realFourierTransform_top_le ((hGm m).sub hG)
  have hp4 : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦
      (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p / realLineSymbol a b p -
        (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0) := by
    have h1 := tendsto_const_mul_zero (c := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top hft
    have h2 := tendsto_const_mul_zero (c := ENNReal.ofReal |a|) ENNReal.ofReal_ne_top hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0))
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ zero_le) fun m ↦ ?_
    rw [show (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p / realLineSymbol a b p -
          (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) =
        fun p : ℝ ↦ (p : ℂ) ^ 4 * (realFourierTransform (G_seq m) p - realFourierTransform G p) /
          realLineSymbol a b p by ext p; rw [mul_sub, sub_div],
      show (fun p : ℝ ↦ realFourierTransform (G_seq m) p / realLineSymbol a b p -
          realFourierTransform G p / realLineSymbol a b p) =
        fun p : ℝ ↦ (realFourierTransform (G_seq m) p - realFourierTransform G p) /
          realLineSymbol a b p by ext p; rw [sub_div]]
    exact eLpNorm_pow_four_mul_div_realLineSymbol_le
      ((continuous_realFourierTransform (hGm m)).sub
        (continuous_realFourierTransform hG)).aestronglyMeasurable a hb
  have hN_rw := hN; rw [realLineMultiplierNorm_def] at hN_rw
  obtain ⟨hdiv_norm, hdiv_toReal⟩ :=
    tendsto_eLpNorm_top_of_sub ((le_max_left _ _).trans_lt hN_rw) hdiv
  obtain ⟨hp4_norm, hp4_toReal⟩ :=
    tendsto_eLpNorm_top_of_sub ((le_max_right _ _).trans_lt hN_rw) hp4
  have hN_toReal : Tendsto (fun m : ℕ ↦ (realLineMultiplierNorm (G_seq m) a b).toReal)
      atTop (nhds (realLineMultiplierNorm G a b).toReal) := by
    have hmax := hdiv_toReal.max hp4_toReal
    rw [show max
        (eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume).toReal
        (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p)
          ⊤ volume).toReal = (realLineMultiplierNorm G a b).toReal by
      rw [realLineMultiplierNorm_def]
      exact (toReal_max_eq ((le_max_left _ _).trans_lt hN_rw).ne
        ((le_max_right _ _).trans_lt hN_rw).ne).symm] at hmax
    refine hmax.congr fun m ↦ ?_
    have hNm_rw := hNm m; rw [realLineMultiplierNorm_def] at hNm_rw ⊢
    exact (toReal_max_eq ((le_max_left _ _).trans_lt hNm_rw).ne
      ((le_max_right _ _).trans_lt hNm_rw).ne).symm
  exact ⟨hdiv, hp4, hdiv_norm, hp4_norm, hN,
    le_of_tendsto ((tendsto_const_nhds.mul hN_toReal).mul tendsto_const_nhds)
      (Filter.Eventually.of_forall hsmall)⟩

/-- Whole-line multiplier convergence in $L^\infty(\mathbb{R})$ and preservation of the
contraction bound $2\sqrt{\pi} N_{a,b} l \le 1 - \varepsilon$ in the noncritical case $a > 0$,
$b \ne 0$. -/
theorem tendsto_realLineMultiplier_of_pos {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGm : ∀ m : ℕ, Integrable (G_seq m) volume)
    (hG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0)) {a b l ε : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
      realLineSymbol a b p - (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p)
      ⊤ volume) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
      realFourierTransform G p / realLineSymbol a b p) ⊤ volume)) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
      realLineSymbol a b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
      (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume)) ∧
    realLineMultiplierNorm G a b < ⊤ ∧
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l ≤ 1 - ε := by
  have hG : Integrable G volume := integrable_of_tendsto_eLpNorm_one hGm hG_conv
  obtain ⟨c, hc, hsym⟩ := exists_pos_le_norm_realLineSymbol ha hb
  have hdiv : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0))
      (tendsto_const_mul_zero (c := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / c))
        ENNReal.ofReal_ne_top hG_conv) (fun _ ↦ zero_le) fun m ↦ ?_
    rw [show (fun p : ℝ ↦ realFourierTransform (G_seq m) p / realLineSymbol a b p -
        realFourierTransform G p / realLineSymbol a b p) =
      fun p : ℝ ↦ realFourierTransform (fun x : ℝ ↦ G_seq m x - G x) p /
        realLineSymbol a b p by ext p; rw [← sub_div, realFourierTransform_sub (hGm m) hG p]]
    exact eLpNorm_realFourierTransform_div_symbol_pos_le ((hGm m).sub hG) hc hsym
  exact realLineMultiplier_convergence_tail hGm hG hG_conv hb
    (realLineMultiplierNorm_lt_top_of_pos hG ha hb)
    (fun m ↦ realLineMultiplierNorm_lt_top_of_pos (hGm m) ha hb) hsmall hdiv

/-- Whole-line multiplier convergence in $L^\infty(\mathbb{R})$, preservation of zero mean, and
preservation of the contraction bound $2\sqrt{\pi} N_{0,b} l \le 1 - \varepsilon$ in the critical
case $a = 0$, $b \ne 0$. -/
theorem tendsto_realLineMultiplier_of_zero {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGm : ∀ m : ℕ, Integrable (G_seq m) volume)
    (hG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0))
    (hxGm : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x * G_seq m x) volume)
    (hxG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ x * G_seq m x - x * G x) 1 volume)
      atTop (nhds 0))
    (horth : ∀ m : ℕ, HasRealLineZeroMean (G_seq m)) {b l ε : ℝ} (hb : b ≠ 0)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) 0 b).toReal * l ≤ 1 - ε) :
    HasRealLineZeroMean G ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol 0 b p - realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume)
      atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
      realLineSymbol 0 b p - (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol 0 b p)
      ⊤ volume) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol 0 b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
      realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume)) ∧
    Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
      realLineSymbol 0 b p) ⊤ volume) atTop (nhds (eLpNorm (fun p : ℝ ↦
      (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume)) ∧
    realLineMultiplierNorm G 0 b < ⊤ ∧
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm G 0 b).toReal * l ≤ 1 - ε := by
  have hG : Integrable G volume := integrable_of_tendsto_eLpNorm_one hGm hG_conv
  have hxG : Integrable (fun x : ℝ ↦ x * G x) volume :=
    integrable_of_tendsto_eLpNorm_one hxGm hxG_conv
  have horth_G : HasRealLineZeroMean G := by
    rw [hasRealLineZeroMean_iff]
    have htoReal : Tendsto
        (fun m : ℕ ↦ (eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume).toReal) atTop (nhds 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hG_conv
    have hbound : ∀ m : ℕ, |∫ x : ℝ, G x| ≤
        (eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume).toReal := fun m ↦ by
      have hsub_int : ∫ x : ℝ, (G_seq m x - G x) = -(∫ x : ℝ, G x) := by
        rw [integral_sub (hGm m) hG, hasRealLineZeroMean_iff.mp (horth m), zero_sub]
      have hdiff_meas : AEStronglyMeasurable (fun x : ℝ ↦ G_seq m x - G x) volume :=
        ((hGm m).sub hG).aestronglyMeasurable
      calc |∫ x : ℝ, G x| = ‖∫ x : ℝ, (G_seq m x - G x)‖ := by
            rw [hsub_int, norm_neg, Real.norm_eq_abs]
        _ ≤ ∫ x : ℝ, ‖G_seq m x - G x‖ := norm_integral_le_integral_norm _
        _ = (eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume).toReal := by
            rw [integral_norm_eq_lintegral_eNorm hdiff_meas,
              eLpNorm_one_eq_lintegral_eNorm hdiff_meas]
    exact abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto tendsto_const_nhds htoReal (Filter.Eventually.of_forall hbound))
  have hdiv : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol 0 b p - realFourierTransform G p / realLineSymbol 0 b p) ⊤ volume)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0))
      (tendsto_const_mul_zero (c := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ / |b|))
        ENNReal.ofReal_ne_top hxG_conv) (fun _ ↦ zero_le) fun m ↦ ?_
    have hrew : (fun p : ℝ ↦ realFourierTransform (G_seq m) p / realLineSymbol 0 b p -
        realFourierTransform G p / realLineSymbol 0 b p) =
        fun p : ℝ ↦ realFourierTransform (fun x : ℝ ↦ G_seq m x - G x) p /
          realLineSymbol 0 b p := by ext p; rw [← sub_div, realFourierTransform_sub (hGm m) hG p]
    have hxrew : (fun x : ℝ ↦ x * (G_seq m x - G x)) =
        fun x : ℝ ↦ x * G_seq m x - x * G x := by ext x; ring
    have horth_diff : HasRealLineZeroMean (fun x : ℝ ↦ G_seq m x - G x) := by
      rw [hasRealLineZeroMean_iff, integral_sub (hGm m) hG,
        hasRealLineZeroMean_iff.mp (horth m), hasRealLineZeroMean_iff.mp horth_G, sub_zero]
    rw [hrew, ← hxrew]
    exact eLpNorm_realFourierTransform_div_symbol_zero_le ((hGm m).sub hG)
      (hxrew ▸ (hxGm m).sub hxG) horth_diff hb
  exact ⟨horth_G, realLineMultiplier_convergence_tail hGm hG hG_conv hb
    ((realLineMultiplierNorm_zero_lt_top_iff hG hxG hb).mpr horth_G)
    (fun m ↦ (realLineMultiplierNorm_zero_lt_top_iff (hGm m) (hxGm m) hb).mpr (horth m))
    hsmall hdiv⟩

end Papers.arxiv_2509_11515
