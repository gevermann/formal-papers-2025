module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14451.Applications

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix-Inverse Fourier Representation and Linear System Solver

This module formalizes Application 3 (the 4D linear-system solver in Section II.A,
`main.tex:165-179`), the matrix-inverse and Green's function Fourier representation in
Section IV.B (`main.tex:511-536`), and a public counterexample and sharp repair for the sign error
in Eq. (513) (`main.tex:513`).

## Main definitions

* `Papers.arxiv_2509_14451.matrixInvTruncatedRepaired`,
  `Papers.arxiv_2509_14451.matrixInvTruncatedLiteral`: the repaired ($+i/\sqrt{2\pi}$) and
  literal ($-i/\sqrt{2\pi}$) truncated Fourier representations of $H^{-1}$ (`main.tex:513`).
* `Papers.arxiv_2509_14451.truncatedGaussZ`: the normalization constant
  $Z(L) = 1 - e^{-L^2/2}$ (`main.tex:168, 528`).
* `Papers.arxiv_2509_14451.greenFunctionPdf`: the 2D Green's function probability density
  (`main.tex:532`).
* `Papers.arxiv_2509_14451.linearSystemPdf`,
  `Papers.arxiv_2509_14451.linearSystemIntegrand`: the 4D linear-system density and integrand
  (Example 3, `main.tex:172-177`).

## Main results

* `Papers.arxiv_2509_14451.integral_mul_exp_neg_sq_div_two_mul_cexp`: exact 1D $z$-integral
  $\int_{-\infty}^\infty z e^{-z^2/2} e^{-itz}\, dz = -i\sqrt{2\pi}\, t e^{-t^2/2}$.
* `Papers.arxiv_2509_14451.matrixInv_fourier_repaired_truncation_bound` and
  `Papers.arxiv_2509_14451.matrixInv_fourier_eps_truncation`: exact spectral-norm truncation
  error bound $\le b e^{-y_c^2 / (2b^2)} + \sqrt{2/\pi}\, y_c e^{-z_c^2 / 2}$ and explicit
  $\varepsilon$-accuracy cutoffs (`main.tex:513, 516`).
* `Papers.arxiv_2509_14451.matrixInv_fourier_sign_counterexample`: Formalization Note
  counterexample proving that literal Eq. (513) converges to $-H^{-1} \ne H^{-1}$.
* `Papers.arxiv_2509_14451.greenFunctionPdf_integral_eq_one`,
  `Papers.arxiv_2509_14451.linearSystemPdf_integral_eq_one`,
  `Papers.arxiv_2509_14451.linearSystem_lcu_eq_product`, and
  `Papers.arxiv_2509_14451.linearSystem_lcu_tendsto`: exact 2D/4D normalizations and
  convergence of Example 3 to $A^{-1} O A^{-1}$.
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Section IV.B: Matrix-inverse Fourier representation, sign counterexample, and sharp
truncation bound (`main.tex:511-536`) -/

private lemma smul_conj_diagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    c • (U * Matrix.diagonal v * star U) =
      U * Matrix.diagonal (fun i ↦ c * v i) * star U := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

/-- Exact 1D $z$-integral identity:
$$\int_{-\infty}^\infty z\, e^{-z^2/2} e^{-itz}\, dz = -i \sqrt{2\pi}\, t\, e^{-t^2/2}.$$ -/
theorem integral_mul_exp_neg_sq_div_two_mul_cexp (t : ℝ) :
    ∫ z : ℝ, (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (z : ℂ))) =
      -Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (t : ℂ) *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  let F : ℝ → ℂ := fun z ↦ -Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ))
  have hderiv : ∀ z : ℝ, HasDerivAt F
      (((z : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ))) z := by
    intro z
    have hinner : HasDerivAt
        (fun x : ℝ ↦ -((x : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (x : ℂ))
        (-((z : ℂ) + Complex.I * (t : ℂ))) z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 2 / 2)) (-(z : ℂ)) z := by
        convert (((h1.pow 2).div_const (2 : ℂ)).neg) using 1
        ring
      have h3 : HasDerivAt (fun x : ℝ ↦ Complex.I * (t : ℂ) * (x : ℂ))
          (Complex.I * (t : ℂ)) z := by
        simpa using h1.const_mul (Complex.I * (t : ℂ))
      convert h2.sub h3 using 1; ring
    convert (hinner.cexp).neg using 1; ring
  have hnorm : ∀ z : ℝ, ‖F z‖ = Real.exp (-(z ^ 2 / 2)) := fun z ↦ by
    simp only [F, norm_neg, Complex.norm_exp]
    congr 1
    have hre : (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)).re = -(z ^ 2 / 2) := by
      simp [sq]
    exact hre
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        (tendsto_pow_atTop two_ne_zero)).congr fun z ↦ by ring)
  have hlim_bot : Tendsto F atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    have hsq : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
      have hneg : Tendsto (fun z : ℝ ↦ -z) atBot atTop := tendsto_neg_atBot_atTop
      have := (tendsto_pow_atTop two_ne_zero).comp hneg
      exact this.congr fun z ↦ by simp
    exact Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) hsq).congr
        fun z ↦ by ring)
  have hint_z : Integrable fun z : ℝ ↦
      (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)) := by
    have hdom : Integrable fun z : ℝ ↦ |z| * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le] using
        (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)).re =
          -(1 / 2 : ℝ) * z ^ 2 := by
        simp [sq]; ring
      rw [hre]
  have hint_c : Integrable fun z : ℝ ↦
      (Complex.I * (t : ℂ)) *
        Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)) := by
    have hbase : Integrable fun z : ℝ ↦
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 + (-(Complex.I * (t : ℂ))) * (z : ℂ) + 0) :=
      integrable_cexp_quadratic (b := ((1 / 2 : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; norm_num) _ _
    refine (hbase.const_mul (Complex.I * (t : ℂ))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  have hint_sum : Integrable fun z : ℝ ↦
      ((z : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)) :=
    (hint_z.add hint_c).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint_sum hlim_bot hlim_top
  simp only [sub_self, add_mul] at hftc
  rw [MeasureTheory.integral_add hint_z hint_c] at hftc
  have heq_z : ∫ z : ℝ, (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (z : ℂ))) =
      ∫ z : ℝ, (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
  have hgauss : ∫ z : ℝ,
      Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    have hrew : (fun z : ℝ ↦
        Complex.exp (-((z : ℂ) ^ 2 / 2) - Complex.I * (t : ℂ) * (z : ℂ))) =
        fun z : ℝ ↦ Complex.exp (Complex.I * (-(t : ℂ)) * (z : ℂ)) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2) := by
      funext z; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hrew, fourierIntegral_gaussian (by rw [Complex.ofReal_re]; norm_num)]
    congr 1
    · have hnonneg : (0 : ℝ) ≤ Real.pi / (1 / 2) := by positivity
      have hdiv : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) = ((Real.pi / (1 / 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hnonneg,
        ← Real.sqrt_eq_rpow]
      congr 2; ring
    · congr 1; push_cast; field_simp; norm_num
  rw [MeasureTheory.integral_const_mul, hgauss] at hftc
  rw [heq_z]
  linear_combination hftc

private lemma integral_Ioi_mul_exp_neg_sq_div_two (z_c : ℝ) :
    ∫ z : ℝ in Set.Ioi z_c, z * Real.exp (-(z ^ 2 / 2)) = Real.exp (-(z_c ^ 2 / 2)) := by
  have hderiv : ∀ z ∈ Set.Ici z_c,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) (z * Real.exp (-(z ^ 2 / 2))) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-z) z := by
      convert (((hasDerivAt_pow 2 z).div_const 2).neg) using 1; ring
    convert (h1.exp).neg using 1; ring
  have hint : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-(z ^ 2 / 2))) (Set.Ioi z_c) := by
    have h1 := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (s := Set.Ioi z_c)
    exact h1.congr_fun (fun z _ ↦ by
      dsimp only; congr 2; ring) measurableSet_Ioi
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        (tendsto_pow_atTop two_ne_zero)).congr fun z ↦ by ring)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  linarith

private lemma z_tail_bound {z_c : ℝ} (hz : 0 ≤ z_c) (t : ℝ) :
    ‖(∫ z : ℝ in Set.Icc (-z_c) z_c, (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (z : ℂ)))) -
      (-Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (t : ℂ) *
        Complex.exp (-((t : ℂ) ^ 2 / 2)))‖ ≤
      2 * Real.exp (-(z_c ^ 2 / 2)) := by
  let φ : ℝ → ℂ := fun z ↦
    (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) * Complex.exp (-(Complex.I * (t : ℂ) * (z : ℂ)))
  have hφ_int : Integrable φ := by
    have hdom : Integrable fun z : ℝ ↦ |z| * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le] using
        (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (by fun_prop))).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have h1 : (-((z : ℂ) ^ 2 / 2)).re = -(1 / 2 : ℝ) * z ^ 2 := by simp [sq]; ring
      have h2 : (-(Complex.I * (t : ℂ) * (z : ℂ))).re = 0 := by simp
      rw [h1, h2, Real.exp_zero, mul_one]
  rw [← integral_mul_exp_neg_sq_div_two_mul_cexp t]
  have hsplit : (∫ z in Set.Icc (-z_c) z_c, φ z) - (∫ z, φ z) =
      -(∫ z in (Set.Icc (-z_c) z_c)ᶜ, φ z) := by
    have hadd : (∫ z in Set.Icc (-z_c) z_c, φ z) + (∫ z in (Set.Icc (-z_c) z_c)ᶜ, φ z) =
        ∫ z, φ z :=
      MeasureTheory.integral_add_compl (s := Set.Icc (-z_c) z_c) measurableSet_Icc hφ_int
    exact sub_eq_of_eq_add' (by linear_combination hadd)
  rw [hsplit, norm_neg]
  have hcompl : (Set.Icc (-z_c) z_c)ᶜ = Set.Iio (-z_c) ∪ Set.Ioi z_c := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h1 : z < -z_c
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 ↦ h ⟨not_lt.mp h1, h2⟩)
    · rintro (h1 | h2) ⟨ha, hb⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-z_c)) (Set.Ioi z_c) := by
    rw [Set.disjoint_left]; intro z h1 h2; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    hφ_int.integrableOn hφ_int.integrableOn]
  have hnorm_φ : ∀ z : ℝ, ‖φ z‖ = |z| * Real.exp (-(z ^ 2 / 2)) := fun z ↦ by
    simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have h1 : (-((z : ℂ) ^ 2 / 2)).re = -(z ^ 2 / 2) := by simp [sq]
    have h2 : (-(Complex.I * (t : ℂ) * (z : ℂ))).re = 0 := by simp
    rw [h1, h2, Real.exp_zero, mul_one]
  have hright : ‖∫ z in Set.Ioi z_c, φ z‖ ≤ Real.exp (-(z_c ^ 2 / 2)) := by
    calc
      ‖∫ z in Set.Ioi z_c, φ z‖ ≤ ∫ z in Set.Ioi z_c, ‖φ z‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ z in Set.Ioi z_c, z * Real.exp (-(z ^ 2 / 2)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz' ↦ ?_
        rw [hnorm_φ, abs_of_nonneg (hz.trans (Set.mem_Ioi.mp hz').le)]
      _ = Real.exp (-(z_c ^ 2 / 2)) := integral_Ioi_mul_exp_neg_sq_div_two z_c
  have hleft : ‖∫ z in Set.Iio (-z_c), φ z‖ ≤ Real.exp (-(z_c ^ 2 / 2)) := by
    calc
      ‖∫ z in Set.Iio (-z_c), φ z‖ ≤ ∫ z in Set.Iio (-z_c), ‖φ z‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ z in Set.Iio (-z_c), (-z) * Real.exp (-((-z) ^ 2 / 2)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun z hz' ↦ ?_
        have hzn : z ≤ 0 := by linarith [Set.mem_Iio.mp hz']
        rw [hnorm_φ, abs_of_nonpos hzn, neg_sq]
      _ = ∫ z in Set.Ioi z_c, z * Real.exp (-(z ^ 2 / 2)) := by
        have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
          Measure.measurePreserving_neg volume
        have hpre : (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi z_c = Set.Iio (-z_c) := by
          ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;>
            linarith
        have hch := hmp.setIntegral_preimage_emb (measurableEmbedding_neg (α := ℝ))
          (fun u : ℝ ↦ u * Real.exp (-(u ^ 2 / 2))) (Set.Ioi z_c)
        rwa [hpre] at hch
      _ = Real.exp (-(z_c ^ 2 / 2)) := integral_Ioi_mul_exp_neg_sq_div_two z_c
  calc
    ‖(∫ z in Set.Iio (-z_c), φ z) + ∫ z in Set.Ioi z_c, φ z‖
        ≤ ‖∫ z in Set.Iio (-z_c), φ z‖ + ‖∫ z in Set.Ioi z_c, φ z‖ := norm_add_le _ _
    _ ≤ Real.exp (-(z_c ^ 2 / 2)) + Real.exp (-(z_c ^ 2 / 2)) := add_le_add hleft hright
    _ = 2 * Real.exp (-(z_c ^ 2 / 2)) := by ring

private lemma continuous_inner_z_integral (z_c lam : ℝ) :
    Continuous fun y : ℝ ↦
      ∫ z : ℝ in Set.Icc (-z_c) z_c,
        (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
          Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (lam : ℂ))) := by
  let g2 : ℝ × ℝ → ℂ := fun p ↦
    (p.2 : ℂ) * Complex.exp (-((p.2 : ℂ) ^ 2 / 2)) *
      Complex.exp (-(Complex.I * (p.1 : ℂ) * (p.2 : ℂ) * (lam : ℂ)))
  have hcont2 : Continuous g2 := by dsimp only [g2]; fun_prop
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  have hmeas : ∀ᶠ y : ℝ in 𝓝 y₀,
      AEStronglyMeasurable (fun z : ℝ ↦ g2 (y, z)) (volume.restrict (Set.Icc (-z_c) z_c)) :=
    Filter.Eventually.of_forall fun y ↦
      (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hdom : ∀ᶠ y : ℝ in 𝓝 y₀, ∀ᵐ z : ℝ ∂volume.restrict (Set.Icc (-z_c) z_c),
      ‖g2 (y, z)‖ ≤ |z_c| := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz'
    simp only [g2, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have h1 : (-((z : ℂ) ^ 2 / 2)).re = -(z ^ 2 / 2) := by simp [sq]
    have h2 : (-(Complex.I * (y : ℂ) * (z : ℂ) * (lam : ℂ))).re = 0 := by simp
    rw [h1, h2, Real.exp_zero, mul_one]
    have hzc : 0 ≤ z_c := by linarith [hz'.1, hz'.2]
    have habs : |z| ≤ |z_c| := by rw [abs_of_nonneg hzc]; exact abs_le.mpr hz'
    exact (mul_le_of_le_one_right (abs_nonneg z)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans habs
  have hlim : ∀ᵐ z : ℝ ∂volume.restrict (Set.Icc (-z_c) z_c),
      Tendsto (fun y : ℝ ↦ g2 (y, z)) (𝓝 y₀) (𝓝 (g2 (y₀, z))) :=
    Filter.Eventually.of_forall fun z ↦
      (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |z_c|)
    hmeas hdom (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) hlim

private lemma scalar_matrixInv_truncation_bound {lam : ℝ} (hlam : lam ≠ 0)
    {y_c z_c : ℝ} (hy : 0 ≤ y_c) (hz : 0 ≤ z_c) :
    ‖(Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
          (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
            Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (lam : ℂ)))) -
      ((lam : ℂ))⁻¹‖ ≤
      |lam|⁻¹ * Real.exp (-(y_c ^ 2 * lam ^ 2 / 2)) +
        Real.sqrt (2 / Real.pi) * y_c * Real.exp (-(z_c ^ 2 / 2)) := by
  let inner : ℝ → ℂ := fun y ↦
    ∫ z in Set.Icc (-z_c) z_c,
      (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
        Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (lam : ℂ)))
  let exact_z : ℝ → ℂ := fun y ↦
    -Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * ((y * lam : ℝ) : ℂ) *
      Complex.exp (-(((y * lam : ℝ) : ℂ) ^ 2 / 2))
  let c : ℂ := Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_c : ‖c‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [c, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqrt_pos, one_div]
  have hy_int : c * (∫ y in Set.Icc (0 : ℝ) y_c, exact_z y) =
      ((lam : ℂ))⁻¹ * (1 - Complex.exp (-((y_c ^ 2 * lam ^ 2 / 2 : ℝ) : ℂ))) := by
    have hsimp : ∀ y : ℝ, c * exact_z y =
        ((y * lam * Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℝ) : ℂ) := fun y ↦ by
      simp only [c, exact_z]
      have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      have hexp : Complex.exp (-(((y * lam : ℝ) : ℂ) ^ 2 / 2)) =
          (Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hci : Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
          (-Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)) = 1 := by
        field_simp [hne]
        rw [Complex.I_sq, neg_neg]
      rw [hexp]
      calc
        Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
            (-Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * ((y * lam : ℝ) : ℂ) *
              (Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℂ))
            = (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
                (-Complex.I * (Real.sqrt (2 * Real.pi) : ℂ))) *
              (((y * lam : ℝ) : ℂ) * (Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℂ)) := by ring
        _ = ((y * lam : ℝ) : ℂ) * (Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℂ) := by
              rw [hci, one_mul]
        _ = ((y * lam * Real.exp (-(y ^ 2 * lam ^ 2 / 2)) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
    rw [← MeasureTheory.integral_const_mul]
    simp_rw [hsimp]
    have hcont_r : Continuous fun a : ℝ ↦ a * lam * Real.exp (-(a ^ 2 * lam ^ 2 / 2)) := by
      fun_prop
    have hofReal : (∫ a in Set.Icc (0 : ℝ) y_c,
          ((a * lam * Real.exp (-(a ^ 2 * lam ^ 2 / 2)) : ℝ) : ℂ)) =
        ((∫ a in Set.Icc (0 : ℝ) y_c, a * lam * Real.exp (-(a ^ 2 * lam ^ 2 / 2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hcont_r.continuousOn.integrableOn_compact isCompact_Icc)
    rw [hofReal, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]
    have hftc : ∫ y in (0 : ℝ)..y_c, y * lam * Real.exp (-(y ^ 2 * lam ^ 2 / 2)) =
        (-lam⁻¹ * Real.exp (-(y_c ^ 2 * lam ^ 2 / 2))) -
          (-lam⁻¹ * Real.exp (-(0 ^ 2 * lam ^ 2 / 2))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -lam⁻¹ * Real.exp (-(x ^ 2 * lam ^ 2 / 2))) (fun y _ ↦ ?_) ?_
      · have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 * lam ^ 2 / 2)) (-(y * lam ^ 2)) y := by
          convert ((((hasDerivAt_pow 2 y).mul_const (lam ^ 2)).div_const 2).neg) using 1
          ring
        convert (h1.exp).const_mul (-lam⁻¹) using 1
        field_simp [hlam]
      · exact Continuous.intervalIntegrable (μ := volume)
          (by fun_prop : Continuous fun y : ℝ ↦ y * lam * Real.exp (-(y ^ 2 * lam ^ 2 / 2)))
          0 y_c
    rw [hftc]
    have h0 : -lam⁻¹ * Real.exp (-(y_c ^ 2 * lam ^ 2 / 2)) -
        -lam⁻¹ * Real.exp (-(0 ^ 2 * lam ^ 2 / 2)) =
        lam⁻¹ * (1 - Real.exp (-(y_c ^ 2 * lam ^ 2 / 2))) := by
      simp only [zero_pow two_ne_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
      ring
    rw [h0]
    push_cast [Complex.ofReal_exp]
    rfl
  have hint_inner : IntegrableOn inner (Set.Icc (0 : ℝ) y_c) :=
    (continuous_inner_z_integral z_c lam).continuousOn.integrableOn_compact isCompact_Icc
  have hint_exact : IntegrableOn exact_z (Set.Icc (0 : ℝ) y_c) :=
    (by fun_prop : Continuous exact_z).continuousOn.integrableOn_compact isCompact_Icc
  have hsplit : c * (∫ y in Set.Icc (0 : ℝ) y_c, inner y) - ((lam : ℂ))⁻¹ =
      (c * (∫ y in Set.Icc (0 : ℝ) y_c, exact_z y) - ((lam : ℂ))⁻¹) +
        c * (∫ y in Set.Icc (0 : ℝ) y_c, (inner y - exact_z y)) := by
    rw [MeasureTheory.integral_sub hint_inner hint_exact]
    ring
  rw [hsplit]
  have hterm1 : ‖c * (∫ y in Set.Icc (0 : ℝ) y_c, exact_z y) - ((lam : ℂ))⁻¹‖ =
      |lam|⁻¹ * Real.exp (-(y_c ^ 2 * lam ^ 2 / 2)) := by
    rw [hy_int]
    have hrew : ((lam : ℂ))⁻¹ * (1 - Complex.exp (-((y_c ^ 2 * lam ^ 2 / 2 : ℝ) : ℂ))) -
        ((lam : ℂ))⁻¹ =
        -(((lam : ℂ))⁻¹ * Complex.exp (-((y_c ^ 2 * lam ^ 2 / 2 : ℝ) : ℂ))) := by ring
    rw [hrew, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hterm2 : ‖c * (∫ y in Set.Icc (0 : ℝ) y_c, (inner y - exact_z y))‖ ≤
      Real.sqrt (2 / Real.pi) * y_c * Real.exp (-(z_c ^ 2 / 2)) := by
    rw [norm_mul, hnorm_c]
    have hint_diff : ‖∫ y in Set.Icc (0 : ℝ) y_c, (inner y - exact_z y)‖ ≤
        y_c * (2 * Real.exp (-(z_c ^ 2 / 2))) := by
      calc
        ‖∫ y in Set.Icc (0 : ℝ) y_c, (inner y - exact_z y)‖
            ≤ ∫ y in Set.Icc (0 : ℝ) y_c, ‖inner y - exact_z y‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Icc (0 : ℝ) y_c, (2 * Real.exp (-(z_c ^ 2 / 2))) := by
              refine MeasureTheory.setIntegral_mono_on (hint_inner.sub hint_exact).norm
                (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
                fun y _ ↦ ?_
              have hrew_y : inner y = ∫ z in Set.Icc (-z_c) z_c,
                  (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
                    Complex.exp (-(Complex.I * ((y * lam : ℝ) : ℂ) * (z : ℂ))) := by
                refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
                congr 2; push_cast; ring
              rw [hrew_y]
              exact z_tail_bound hz (y * lam)
        _ = y_c * (2 * Real.exp (-(z_c ^ 2 / 2))) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
                Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), sub_zero]
    have hsq2 : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        mul_inv]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hpine : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [h2ne, hpine]
      linarith [h2]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * ‖∫ y in Set.Icc (0 : ℝ) y_c, (inner y - exact_z y)‖
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (y_c * (2 * Real.exp (-(z_c ^ 2 / 2)))) :=
            mul_le_mul_of_nonneg_left hint_diff (inv_nonneg.mpr hsqrt_pos.le)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * 2) * y_c * Real.exp (-(z_c ^ 2 / 2)) := by ring
      _ = Real.sqrt (2 / Real.pi) * y_c * Real.exp (-(z_c ^ 2 / 2)) := by rw [hsq2]
  exact (norm_add_le _ _).trans (by rw [hterm1]; linarith)

/-- Repaired truncated Fourier representation of $H^{-1}$ with prefactor $+i/\sqrt{2\pi}$
(Sec. IV.B Eq. (513) repaired, `main.tex:513`). -/
noncomputable def matrixInvTruncatedRepaired {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (y_c z_c : ℝ) : Matrix ι ι ℂ :=
  (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) •
    ∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
      ((z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2))) •
        NormedSpace.exp (-(Complex.I * (y : ℂ) * (z : ℂ)) • H)

/-- Literal Eq. (513) truncated Fourier representation of $H^{-1}$ with prefactor $-i/\sqrt{2\pi}$
(`main.tex:513`). -/
noncomputable def matrixInvTruncatedLiteral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (y_c z_c : ℝ) : Matrix ι ι ℂ :=
  -(Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) •
    ∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
      ((z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2))) •
        NormedSpace.exp (-(Complex.I * (y : ℂ) * (z : ℂ)) • H)

private lemma matrixInvTruncatedRepaired_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (y_c z_c : ℝ) :
    matrixInvTruncatedRepaired H y_c z_c =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦
          (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
            ∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
              (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
                Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ)))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold matrixInvTruncatedRepaired
  have hinner : ∀ y : ℝ,
      ∫ z in Set.Icc (-z_c) z_c,
        ((z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2))) •
          NormedSpace.exp (-(Complex.I * (y : ℂ) * (z : ℂ)) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦
          ∫ z in Set.Icc (-z_c) z_c,
            (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
              Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ)))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := fun y ↦ by
    have hstep : ∀ z : ℝ,
        ((z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2))) •
          NormedSpace.exp (-(Complex.I * (y : ℂ) * (z : ℂ)) • H) =
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i ↦
            (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
              Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ)))) *
          star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := fun z ↦ by
      rw [exp_smul_hermitian_eq_conj_diagonal hH, smul_conj_diagonal']
      congr 2; ext i; simp [mul_assoc]
    simp_rw [hstep]
    exact integral_conj_diagonal _ fun i ↦
      (by fun_prop : Continuous fun z : ℝ ↦
        (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
          Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) *
            (hH.eigenvalues i : ℂ)))).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [hinner]
  have hint_outer : ∀ i : ι, IntegrableOn (fun y : ℝ ↦
      ∫ z in Set.Icc (-z_c) z_c,
        (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
          Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ))))
      (Set.Icc (0 : ℝ) y_c) := fun i ↦
    (continuous_inner_z_integral z_c (hH.eigenvalues i)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [integral_conj_diagonal _ hint_outer, smul_conj_diagonal']

/-- **Sharp spectral-norm truncation error bound for the repaired $H^{-1}$ Fourier representation**
(Sec. IV.B `main.tex:513, 516`): for any Hermitian matrix $H$ whose eigenvalues satisfy
$|\lambda_j| \ge 1/b$ ($b > 0$) and any cutoffs $y_c, z_c \ge 0$,
$$\left\| \frac{i}{\sqrt{2\pi}} \int_0^{y_c} dy \int_{-z_c}^{z_c} dz\;
    z e^{-z^2/2} e^{-iyzH} - H^{-1} \right\|
  \le b\, e^{-y_c^2 / (2 b^2)} + \sqrt{\frac{2}{\pi}}\, y_c\, e^{-z_c^2 / 2}.$$ -/
theorem matrixInv_fourier_repaired_truncation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b : ℝ} (hb : 0 < b)
    (hspec : ∀ i, b⁻¹ ≤ |hH.eigenvalues i|) {y_c z_c : ℝ} (hy : 0 ≤ y_c) (hz : 0 ≤ z_c) :
    ‖matrixInvTruncatedRepaired H y_c z_c - H⁻¹‖ ≤
      b * Real.exp (-(y_c ^ 2 / (2 * b ^ 2))) +
        Real.sqrt (2 / Real.pi) * y_c * Real.exp (-(z_c ^ 2 / 2)) := by
  have hne : ∀ i, hH.eigenvalues i ≠ 0 := fun i hi ↦ by
    have := hspec i; rw [hi, abs_zero] at this; linarith [inv_pos.mpr hb]
  rw [matrixInvTruncatedRepaired_eq_conj_diagonal hH, inv_hermitian_eq_conj_diagonal hH hne]
  have hsub : (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦
        (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
            (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
              Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ)))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) -
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦
          (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
            (∫ y in Set.Icc (0 : ℝ) y_c, ∫ z in Set.Icc (-z_c) z_c,
              (z : ℂ) * Complex.exp (-((z : ℂ) ^ 2 / 2)) *
                Complex.exp (-(Complex.I * (y : ℂ) * (z : ℂ) * (hH.eigenvalues i : ℂ)))) -
            ((hH.eigenvalues i : ℂ))⁻¹) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hsub]
  refine (l2_opNorm_conj_unitary_le hH.eigenvectorUnitary.2 _).trans ?_
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h1 := scalar_matrixInv_truncation_bound (hne i) hy hz
  have hinv_le : |hH.eigenvalues i|⁻¹ ≤ b := by
    have hi_pos : 0 < |hH.eigenvalues i| := abs_pos.mpr (hne i)
    rw [inv_le_comm₀ hi_pos hb]
    exact hspec i
  have hexp_le : Real.exp (-(y_c ^ 2 * hH.eigenvalues i ^ 2 / 2)) ≤
      Real.exp (-(y_c ^ 2 / (2 * b ^ 2))) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : b⁻¹ ^ 2 ≤ hH.eigenvalues i ^ 2 := by
      rw [← sq_abs (hH.eigenvalues i)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hb.le) (hspec i) 2
    have hmul : y_c ^ 2 * b⁻¹ ^ 2 ≤ y_c ^ 2 * hH.eigenvalues i ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg y_c)
    have hrw : y_c ^ 2 * b⁻¹ ^ 2 / 2 = y_c ^ 2 / (2 * b ^ 2) := by
      field_simp [hb.ne']
    linarith
  have hlead : |hH.eigenvalues i|⁻¹ * Real.exp (-(y_c ^ 2 * hH.eigenvalues i ^ 2 / 2)) ≤
      b * Real.exp (-(y_c ^ 2 / (2 * b ^ 2))) :=
    mul_le_mul hinv_le hexp_le (Real.exp_pos _).le hb.le
  linarith

/-- **Explicit $\varepsilon$-accuracy cutoff choice** (Sec. IV.B `main.tex:516`):
for $0 < \varepsilon \le b$, choosing $y_c = b \sqrt{2 \log(2b/\varepsilon)}$ and
$z_c = \sqrt{2 \log(\max(1, 2 \sqrt{2/\pi}\, y_c / \varepsilon))}$ guarantees
$\|I_{\mathrm{inv}}(H; y_c, z_c) - H^{-1}\| \le \varepsilon$. -/
theorem matrixInv_fourier_eps_truncation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hεb : ε ≤ b)
    (hspec : ∀ i, b⁻¹ ≤ |hH.eigenvalues i|) :
    let y_c : ℝ := b * Real.sqrt (2 * Real.log (2 * b / ε))
    let z_c : ℝ := Real.sqrt (2 * Real.log (max 1 (2 * Real.sqrt (2 / Real.pi) * y_c / ε)))
    ‖matrixInvTruncatedRepaired H y_c z_c - H⁻¹‖ ≤ ε := by
  intro y_c z_c
  have hlog1_pos : 0 < Real.log (2 * b / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hy : 0 ≤ y_c := by dsimp only [y_c]; positivity
  have hz : 0 ≤ z_c := by dsimp only [z_c]; positivity
  have hbound := matrixInv_fourier_repaired_truncation_bound hH hb hspec hy hz
  have hterm1 : b * Real.exp (-(y_c ^ 2 / (2 * b ^ 2))) = ε / 2 := by
    have hy2 : y_c ^ 2 = b ^ 2 * (2 * Real.log (2 * b / ε)) := by
      dsimp only [y_c]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hy2, show b ^ 2 * (2 * Real.log (2 * b / ε)) / (2 * b ^ 2) = Real.log (2 * b / ε) by
      field_simp [hb.ne'], Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hb.ne', hε.ne']
  have hterm2 : Real.sqrt (2 / Real.pi) * y_c * Real.exp (-(z_c ^ 2 / 2)) ≤ ε / 2 := by
    set M : ℝ := max 1 (2 * Real.sqrt (2 / Real.pi) * y_c / ε)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
    have hz2 : z_c ^ 2 / 2 = Real.log M := by
      dsimp only [z_c]; rw [Real.sq_sqrt (by positivity)]; ring
    rw [hz2, Real.exp_neg, Real.exp_log hM_pos]
    have hleM : 2 * Real.sqrt (2 / Real.pi) * y_c / ε ≤ M := le_max_right _ _
    have hmul : 2 * Real.sqrt (2 / Real.pi) * y_c ≤ M * ε := (div_le_iff₀ hε).mp hleM
    rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
    linarith
  linarith

/-- **Formalization Note — Sign error in literal Eq. (513)** (`main.tex:513`):
the literal prefactor $-\frac{i}{\sqrt{2\pi}}$ satisfies
`matrixInvTruncatedLiteral H y_c z_c = -matrixInvTruncatedRepaired H y_c z_c`, so it converges to
$-H^{-1}$ rather than $+H^{-1}$ as $y_c, z_c \to \infty$. Concretely, for the $1 \times 1$
identity matrix $H = I_1$, the literal integral converges to $-I_1 \ne I_1 = H^{-1}$. -/
theorem matrixInv_fourier_sign_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    Tendsto (fun R : ℝ ↦ matrixInvTruncatedLiteral H R R) atTop (𝓝 (-H⁻¹)) ∧
    (-H⁻¹ ≠ H⁻¹) := by
  intro H
  have hH : H.IsHermitian := Matrix.isHermitian_one
  have hspec : ∀ i : Fin 1, (1 : ℝ)⁻¹ ≤ |hH.eigenvalues i| := fun i ↦ by
    have hev := hH.eigenvalues_eq i
    have h1 : hH.eigenvalues i = 1 := by
      have hbasis := hH.eigenvectorBasis.orthonormal.1 i
      rw [hev]
      dsimp only [H]
      rw [Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hbasis]
      norm_num
    rw [h1]; norm_num
  have hlit_neg : ∀ y_c z_c,
      matrixInvTruncatedLiteral H y_c z_c = -matrixInvTruncatedRepaired H y_c z_c := by
    intro y_c z_c
    unfold matrixInvTruncatedLiteral matrixInvTruncatedRepaired
    rw [neg_smul]
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrew : (fun R : ℝ ↦ ‖matrixInvTruncatedLiteral H R R - -H⁻¹‖) =
        fun R : ℝ ↦ ‖matrixInvTruncatedRepaired H R R - H⁻¹‖ := by
      funext R
      rw [hlit_neg, show -matrixInvTruncatedRepaired H R R - -H⁻¹ =
        -(matrixInvTruncatedRepaired H R R - H⁻¹) by abel, norm_neg]
    rw [hrew]
    refine squeeze_zero_norm'
      (a := fun R : ℝ ↦ 1 * Real.exp (-(R ^ 2 / (2 * 1 ^ 2))) +
        Real.sqrt (2 / Real.pi) * R * Real.exp (-(R ^ 2 / 2))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact matrixInv_fourier_repaired_truncation_bound hH zero_lt_one hspec hR hR
    · have h1 : Tendsto (fun R : ℝ ↦ 1 * Real.exp (-(R ^ 2 / (2 * 1 ^ 2)))) atTop (𝓝 0) := by
        have harg : Tendsto (fun R : ℝ ↦ -(R ^ 2 / (2 * 1 ^ 2))) atTop atBot :=
          (Filter.Tendsto.atTop_mul_const_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
            (tendsto_pow_atTop two_ne_zero)).congr fun R ↦ by ring
        exact (Real.tendsto_exp_atBot.comp harg).congr fun R ↦ by
          dsimp only [Function.comp_def]; ring
      have h2 : Tendsto (fun R : ℝ ↦
          Real.sqrt (2 / Real.pi) * R * Real.exp (-(R ^ 2 / 2))) atTop (𝓝 0) := by
        have hdom : Tendsto (fun R : ℝ ↦
            Real.sqrt (2 / Real.pi) * (R * Real.exp (-R))) atTop (𝓝 0) := by
          have hexp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          simpa using hexp.const_mul (Real.sqrt (2 / Real.pi))
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) (Real.exp_pos _).le
        · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
          have hle : -(R ^ 2 / 2) ≤ -R := by nlinarith
          have hmul : R * Real.exp (-(R ^ 2 / 2)) ≤ R * Real.exp (-R) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by linarith)
          have hmul' := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (2 / Real.pi))
          linarith
      simpa using h1.add h2
  · intro heq
    have h0 := congrFun (congrFun heq 0) 0
    simp [H] at h0
    norm_num at h0

/-! ### Application 3: Linear system solver ($d = 4$, Section II.A `main.tex:165-179`) and
Green's function density (Section IV.B Eq. (532), `main.tex:532`) -/

/-- Normalization factor $Z(L) = 1 - e^{-L^2/2}$ (`main.tex:168, 528`). -/
noncomputable def truncatedGaussZ (L : ℝ) : ℝ :=
  1 - Real.exp (-(L ^ 2 / 2))

/-- `truncatedGaussZ L > 0` for `L > 0`. -/
theorem truncatedGaussZ_pos {L : ℝ} (hL : 0 < L) : 0 < truncatedGaussZ L := by
  unfold truncatedGaussZ
  have : Real.exp (-(L ^ 2 / 2)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  linarith

private lemma integral_Icc_abs_mul_exp_neg_sq_div_two {L : ℝ} (hL : 0 ≤ L) :
    ∫ z in Set.Icc (-L) L, |z| * Real.exp (-(z ^ 2 / 2)) = 2 * truncatedGaussZ L := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hint_pos : ∫ z in (0 : ℝ)..L, z * Real.exp (-(z ^ 2 / 2)) = truncatedGaussZ L := by
    have hftc : ∫ z in (0 : ℝ)..L, z * Real.exp (-(z ^ 2 / 2)) =
        (-Real.exp (-(L ^ 2 / 2))) - (-Real.exp (-(0 ^ 2 / 2))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) (fun z _ ↦ ?_) ?_
      · have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-z) z := by
          convert (((hasDerivAt_pow 2 z).div_const 2).neg) using 1; ring
        convert (h1.exp).neg using 1; ring
      · exact Continuous.intervalIntegrable (μ := volume)
          (by fun_prop : Continuous fun z : ℝ ↦ z * Real.exp (-(z ^ 2 / 2))) 0 L
    rw [hftc, truncatedGaussZ]
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
    ring
  have hint_l : IntervalIntegrable (fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) volume (-L) 0 :=
    Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) (-L) 0
  have hint_r : IntervalIntegrable (fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) volume 0 L :=
    Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) 0 L
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_l hint_r).symm
  rw [hsplit]
  have hr : ∫ z in (0 : ℝ)..L, |z| * Real.exp (-(z ^ 2 / 2)) = truncatedGaussZ L := by
    rw [← hint_pos]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hL] at hz
    rw [abs_of_nonneg hz.1]
  have hl : ∫ z in (-L)..(0 : ℝ), |z| * Real.exp (-(z ^ 2 / 2)) = truncatedGaussZ L := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) (a := -L) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg, neg_sq] at hcomp
    rw [hcomp, hr]
  rw [hl, hr]; ring

/-- Green's function 2D probability density $f(y, z) = \frac{1}{2 y_c Z(z_c)} |z| e^{-z^2/2}$
on $[0, y_c] \times [-z_c, z_c]$ (Sec. IV.B Eq. (532), `main.tex:532`). -/
noncomputable def greenFunctionPdf (y_c z_c : ℝ) (t : Fin 2 → ℝ) : ℝ :=
  (1 / (2 * y_c * truncatedGaussZ z_c)) * |t 1| * Real.exp (-(t 1 ^ 2 / 2))

/-- The Green's function density integrates to $1$ on $[0, y_c] \times [-z_c, z_c]$
(Sec. IV.B Eq. (532), `main.tex:532`). -/
theorem greenFunctionPdf_integral_eq_one {y_c z_c : ℝ} (hy : 0 < y_c) (hz : 0 < z_c) :
    ∫ t in hyperrect (![0, -z_c]) (![y_c, z_c]), greenFunctionPdf y_c z_c t = 1 := by
  have hmeas := (volume_preserving_finTwoArrow ℝ).symm
  have hset : MeasurableEquiv.finTwoArrow.symm ⁻¹' hyperrect (![0, -z_c]) (![y_c, z_c]) =
      Set.Icc (0 : ℝ) y_c ×ˢ Set.Icc (-z_c) z_c := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, mem_hyperrect_iff, Fin.forall_fin_two, Set.mem_prod,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  rw [← hmeas.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding, hset]
  have hrew : (fun p : ℝ × ℝ ↦ greenFunctionPdf y_c z_c (MeasurableEquiv.finTwoArrow.symm p)) =
      fun p : ℝ × ℝ ↦
        (fun _ : ℝ ↦ 1 / (2 * y_c * truncatedGaussZ z_c)) p.1 *
          ((fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))) p.2) := by
    funext ⟨y, z⟩
    unfold greenFunctionPdf
    have h1 : MeasurableEquiv.finTwoArrow.symm (y, z) 1 = z := rfl
    rw [h1]; ring
  rw [hrew, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun _ : ℝ ↦ 1 / (2 * y_c * truncatedGaussZ z_c))
      (g := fun z : ℝ ↦ |z| * Real.exp (-(z ^ 2 / 2))),
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hy.le, integral_Icc_abs_mul_exp_neg_sq_div_two hz.le]
  have hZ : truncatedGaussZ z_c ≠ 0 := (truncatedGaussZ_pos hz).ne'
  field_simp [hy.ne', hZ]

/-- Real sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$ (`main.tex:168`). -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- The 4D linear-system solver density (Sec. II.A Eq. (172), `main.tex:172`):
$$f(\mathbf{t}) = \frac{1}{4 L_1 L_3 Z(L_2) Z(L_4)} |t_2 t_4|\, e^{-(t_2^2 + t_4^2)/2}$$
on $V = [0, L_1] \times [-L_2, L_2] \times [0, L_3] \times [-L_4, L_4]$. -/
noncomputable def linearSystemPdf (L₁ L₂ L₃ L₄ : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  (1 / (4 * L₁ * L₃ * truncatedGaussZ L₂ * truncatedGaussZ L₄)) *
    |t 1 * t 3| * Real.exp (-((t 1 ^ 2 + t 3 ^ 2) / 2))

/-- The 4D linear-system solver integrand $G(A, \mathbf{t})$ (Sec. II.A Eqs. (174)–(176),
`main.tex:174-176`). -/
noncomputable def linearSystemIntegrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L₁ L₂ L₃ L₄ : ℝ) (A O : Matrix ι ι ℂ) (t : Fin 4 → ℝ) : Matrix ι ι ℂ :=
  ((-(2 * truncatedGaussZ L₂ * truncatedGaussZ L₄ / Real.pi) *
    (realSign (t 1 * t 3) * L₁ * L₃) : ℝ) : ℂ) •
    (NormedSpace.exp (-(Complex.I * (t 0 : ℂ) * (t 1 : ℂ)) • A) * O *
      NormedSpace.exp (-(Complex.I * (t 2 : ℂ) * (t 3 : ℂ)) • A))

private noncomputable def fin4SplitEquiv : (Fin 4 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let p : Fin 4 → Prop := fun j ↦ j.1 < 2
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 ↦ ℝ) p
  let eL : Fin 2 ≃ {j : Fin 4 // p j} :=
    { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : Fin 2 ≃ {j : Fin 4 // ¬p j} :=
    { toFun := fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by dsimp only [p]; omega⟩
      invFun := fun j ↦ ⟨j.1.1 - 2, by have := j.1.2; have := j.2; dsimp only [p] at this; omega⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun j ↦ by
        apply Subtype.ext; apply Fin.ext
        change j.1.1 - 2 + 2 = j.1.1
        have := j.2; dsimp only [p] at this; omega }
  e1.trans (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin 4 // p j} ↦ ℝ) eL).symm
    (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin 4 // ¬p j} ↦ ℝ) eR).symm)

private lemma volume_preserving_fin4SplitEquiv :
    MeasurePreserving fin4SplitEquiv volume (volume.prod volume) := by
  let p : Fin 4 → Prop := fun j ↦ j.1 < 2
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 ↦ ℝ) p
  let eL : Fin 2 ≃ {j : Fin 4 // p j} :=
    { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : Fin 2 ≃ {j : Fin 4 // ¬p j} :=
    { toFun := fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by dsimp only [p]; omega⟩
      invFun := fun j ↦ ⟨j.1.1 - 2, by have := j.1.2; have := j.2; dsimp only [p] at this; omega⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun j ↦ by
        apply Subtype.ext; apply Fin.ext
        change j.1.1 - 2 + 2 = j.1.1
        have := j.2; dsimp only [p] at this; omega }
  have h1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 4 ↦ ℝ) p
  have hL : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin 4 // p j} ↦ ℝ) eL).symm volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : {j : Fin 4 // p j} ↦ ℝ) eL).symm
  have hR : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin 4 // ¬p j} ↦ ℝ) eR).symm volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : {j : Fin 4 // ¬p j} ↦ ℝ) eR).symm
  exact (hL.prod hR).comp h1

private lemma fin4SplitEquiv_symm_apply (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fin4SplitEquiv.symm p 0 = p.1 0 ∧ fin4SplitEquiv.symm p 1 = p.1 1 ∧
    fin4SplitEquiv.symm p 2 = p.2 0 ∧ fin4SplitEquiv.symm p 3 = p.2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

private lemma fin4SplitEquiv_preimage_hyperrect (L₁ L₂ L₃ L₄ : ℝ) :
    fin4SplitEquiv.symm ⁻¹' hyperrect (![0, -L₂, 0, -L₄]) (![L₁, L₂, L₃, L₄]) =
      hyperrect (![0, -L₂]) (![L₁, L₂]) ×ˢ hyperrect (![0, -L₄]) (![L₃, L₄]) := by
  ext ⟨u, v⟩
  obtain ⟨h0, h1, h2, h3⟩ := fin4SplitEquiv_symm_apply (u, v)
  simp only [Set.mem_preimage, mem_hyperrect_iff, Fin.forall_fin_two, Set.mem_prod,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [h0] using h 0
    · simpa [h1] using h 1
    · simpa [h2] using h 2
    · simpa [h3] using h 3
  · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ j
    fin_cases j
    · simpa [h0] using ha
    · simpa [h1] using hb
    · simpa [h2] using hc
    · simpa [h3] using hd

/-- Exact normalization of the 4D linear-system density on
$V = [0, L_1] \times [-L_2, L_2] \times [0, L_3] \times [-L_4, L_4]$ (`main.tex:172`). -/
theorem linearSystemPdf_integral_eq_one {L₁ L₂ L₃ L₄ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hL₄ : 0 < L₄) :
    ∫ t in hyperrect (![0, -L₂, 0, -L₄]) (![L₁, L₂, L₃, L₄]),
      linearSystemPdf L₁ L₂ L₃ L₄ t = 1 := by
  have hmp := volume_preserving_fin4SplitEquiv.symm
  rw [← hmp.setIntegral_preimage_emb fin4SplitEquiv.symm.measurableEmbedding,
    fin4SplitEquiv_preimage_hyperrect]
  have hrew : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      linearSystemPdf L₁ L₂ L₃ L₄ (fin4SplitEquiv.symm p)) =
      fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        greenFunctionPdf L₁ L₂ p.1 * greenFunctionPdf L₃ L₄ p.2 := by
    funext ⟨u, v⟩
    obtain ⟨_, h1, _, h3⟩ := fin4SplitEquiv_symm_apply (u, v)
    unfold linearSystemPdf greenFunctionPdf
    rw [h1, h3, abs_mul, show -((u 1 ^ 2 + v 1 ^ 2) / 2) = -(u 1 ^ 2 / 2) + -(v 1 ^ 2 / 2) by ring,
      Real.exp_add]
    ring
  rw [hrew, MeasureTheory.setIntegral_prod_mul,
    greenFunctionPdf_integral_eq_one hL₁ hL₂, greenFunctionPdf_integral_eq_one hL₃ hL₄, mul_one]

private lemma abs_mul_realSign_eq_self (x : ℝ) : |x| * realSign x = x := by
  unfold realSign
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [abs_of_neg h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
  · simp
  · rw [abs_of_pos h, ite_eq_left h, mul_one]

private noncomputable def smulMatCLM' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c : ℂ ↦ c • M
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ M
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        ext i j; simp [Complex.real_smul, mul_assoc] }
    ‖M‖ (fun c ↦ by change ‖c • M‖ ≤ ‖M‖ * ‖c‖; rw [norm_smul, mul_comm])

private noncomputable def mulLeftCLM' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ A * M
      map_add' := fun M N ↦ Matrix.mul_add A M N
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
    ‖A‖ (fun M ↦ Matrix.l2_opNorm_mul A M)

private noncomputable def mulRightCLM' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M * B
      map_add' := fun M N ↦ Matrix.add_mul M N B
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }
    ‖B‖ (fun M ↦ (Matrix.l2_opNorm_mul M B).trans_eq (mul_comm _ _))

/-- **Application 3 — Linear system solver ($d = 4$)** (Sec. II.A Eqs. (171)–(179),
`main.tex:165-179`): the product $f(\mathbf{t}) G(A, \mathbf{t})$ equals the exact outer product of
two repaired $H^{-1}$ integrands, so the 4D truncated integral equals
`matrixInvTruncatedRepaired A L₁ L₂ * O * matrixInvTruncatedRepaired A L₃ L₄`. -/
theorem linearSystem_lcu_eq_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ L₃ L₄ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hL₄ : 0 < L₄)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (O : Matrix ι ι ℂ) :
    ∫ t in hyperrect (![0, -L₂, 0, -L₄]) (![L₁, L₂, L₃, L₄]),
      (linearSystemPdf L₁ L₂ L₃ L₄ t : ℂ) • linearSystemIntegrand L₁ L₂ L₃ L₄ A O t =
    matrixInvTruncatedRepaired A L₁ L₂ * O * matrixInvTruncatedRepaired A L₃ L₄ := by
  let ψ : (Fin 2 → ℝ) → Matrix ι ι ℂ := fun u ↦
    ((Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ((u 1 : ℂ) * Complex.exp (-((u 1 : ℂ) ^ 2 / 2)))) •
      NormedSpace.exp (-(Complex.I * (u 0 : ℂ) * (u 1 : ℂ)) • A)
  have hψ_cont : Continuous ψ := by
    have hdiag_sum : ∀ (U : Matrix ι ι ℂ) (v : ι → ℂ),
        U * Matrix.diagonal v * star U =
          ∑ i : ι, v i • (U * Matrix.single i i (1 : ℂ) * star U) := fun U v ↦ by
      have hdiag : Matrix.diagonal v = ∑ i : ι, v i • Matrix.single i i (1 : ℂ) := by
        ext a b; rw [Matrix.sum_apply]
        by_cases hab : a = b
        · subst hab; rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a]
          · simp
          · intro i _ hi; simp [hi]
          · simp
        · rw [Matrix.diagonal_apply_ne _ hab]
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
          by_cases hi : i = a
          · subst hi; simp [hab]
          · simp [hi]
      rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
    have hstep : ψ = fun u : Fin 2 → ℝ ↦
        ∑ i : ι, ((Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((u 1 : ℂ) * Complex.exp (-((u 1 : ℂ) ^ 2 / 2))) *
          Complex.exp (-(Complex.I * (u 0 : ℂ) * (u 1 : ℂ)) * (hA.eigenvalues i : ℂ))) •
          ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single i i (1 : ℂ) *
            star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) := by
      funext u
      dsimp only [ψ]
      rw [exp_smul_hermitian_eq_conj_diagonal hA, smul_conj_diagonal', hdiag_sum]
    rw [hstep]
    have hsum_cont : ∀ (s : Finset ι), Continuous (fun u : Fin 2 → ℝ ↦
        ∑ i ∈ s, ((Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((u 1 : ℂ) * Complex.exp (-((u 1 : ℂ) ^ 2 / 2))) *
          Complex.exp (-(Complex.I * (u 0 : ℂ) * (u 1 : ℂ)) * (hA.eigenvalues i : ℂ))) •
          ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single i i (1 : ℂ) *
            star (hA.eigenvectorUnitary : Matrix ι ι ℂ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        refine Continuous.add ((smulMatCLM' _).continuous.comp ?_) ih
        fun_prop
    exact hsum_cont Finset.univ
  have hψ_eq : ∀ {y_c z_c : ℝ}, 0 < y_c → 0 < z_c →
      ∫ u in hyperrect (![0, -z_c]) (![y_c, z_c]), ψ u = matrixInvTruncatedRepaired A y_c z_c := by
    intro y_c z_c _ _
    have hmeas := (volume_preserving_finTwoArrow ℝ).symm
    have hset : MeasurableEquiv.finTwoArrow.symm ⁻¹' hyperrect (![0, -z_c]) (![y_c, z_c]) =
        Set.Icc (0 : ℝ) y_c ×ˢ Set.Icc (-z_c) z_c := by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, mem_hyperrect_iff, Fin.forall_fin_two, Set.mem_prod,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [← hmeas.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding, hset]
    have hfin2_cont : Continuous (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
      continuous_pi fun j ↦ by
        fin_cases j
        · exact continuous_fst
        · exact continuous_snd
    rw [Measure.volume_eq_prod]
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ ψ (MeasurableEquiv.finTwoArrow.symm p))
        (Set.Icc (0 : ℝ) y_c ×ˢ Set.Icc (-z_c) z_c) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hψ_cont.comp hfin2_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.setIntegral_prod _ hint2]
    unfold matrixInvTruncatedRepaired
    rw [← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    simp only [ψ, smul_smul]
    rfl
  have hmp := volume_preserving_fin4SplitEquiv.symm
  rw [← hmp.setIntegral_preimage_emb fin4SplitEquiv.symm.measurableEmbedding,
    fin4SplitEquiv_preimage_hyperrect]
  have hZ₂ : truncatedGaussZ L₂ ≠ 0 := (truncatedGaussZ_pos hL₂).ne'
  have hZ₄ : truncatedGaussZ L₄ ≠ 0 := (truncatedGaussZ_pos hL₄).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrew : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      (linearSystemPdf L₁ L₂ L₃ L₄ (fin4SplitEquiv.symm p) : ℂ) •
        linearSystemIntegrand L₁ L₂ L₃ L₄ A O (fin4SplitEquiv.symm p)) =
      fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ψ p.1 * O * ψ p.2 := by
    funext ⟨u, v⟩
    obtain ⟨h0, h1, h2, h3⟩ := fin4SplitEquiv_symm_apply (u, v)
    simp only [linearSystemPdf, linearSystemIntegrand, ψ, h0, h1, h2, h3,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hreal : (1 / (4 * L₁ * L₃ * truncatedGaussZ L₂ * truncatedGaussZ L₄)) *
        |u 1 * v 1| * Real.exp (-((u 1 ^ 2 + v 1 ^ 2) / 2)) *
        (-(2 * truncatedGaussZ L₂ * truncatedGaussZ L₄ / Real.pi) *
          (realSign (u 1 * v 1) * L₁ * L₃)) =
        -(1 / (2 * Real.pi)) * (u 1 * v 1) *
          (Real.exp (-(u 1 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) := by
      have hsign : |u 1 * v 1| * realSign (u 1 * v 1) = u 1 * v 1 := abs_mul_realSign_eq_self _
      rw [show -((u 1 ^ 2 + v 1 ^ 2) / 2) = -(u 1 ^ 2 / 2) + -(v 1 ^ 2 / 2) by ring, Real.exp_add]
      have hmul : (1 / (4 * L₁ * L₃ * truncatedGaussZ L₂ * truncatedGaussZ L₄)) *
          (-(2 * truncatedGaussZ L₂ * truncatedGaussZ L₄ / Real.pi) * (L₁ * L₃)) =
          -(1 / (2 * Real.pi)) := by
        field_simp [hL₁.ne', hL₃.ne', hZ₂, hZ₄, hpi]; ring
      calc
        (1 / (4 * L₁ * L₃ * truncatedGaussZ L₂ * truncatedGaussZ L₄)) * |u 1 * v 1| *
            (Real.exp (-(u 1 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) *
            (-(2 * truncatedGaussZ L₂ * truncatedGaussZ L₄ / Real.pi) *
              (realSign (u 1 * v 1) * L₁ * L₃))
            = ((1 / (4 * L₁ * L₃ * truncatedGaussZ L₂ * truncatedGaussZ L₄)) *
                (-(2 * truncatedGaussZ L₂ * truncatedGaussZ L₄ / Real.pi) * (L₁ * L₃))) *
              (|u 1 * v 1| * realSign (u 1 * v 1)) *
              (Real.exp (-(u 1 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) := by ring
        _ = -(1 / (2 * Real.pi)) * (u 1 * v 1) *
              (Real.exp (-(u 1 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) := by rw [hmul, hsign]
    rw [← Complex.ofReal_mul, hreal]
    have hsq_i : (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) = -((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      rw [div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      push_cast; ring
    have hexp1 : Complex.exp (-((u 1 : ℂ) ^ 2 / 2)) = (Real.exp (-(u 1 ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-((v 1 : ℂ) ^ 2 / 2)) = (Real.exp (-(v 1 ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp1, hexp2]
    calc
      ((-(1 / (2 * Real.pi)) * (u 1 * v 1) *
          (Real.exp (-(u 1 ^ 2 / 2)) * Real.exp (-(v 1 ^ 2 / 2))) : ℝ) : ℂ)
          = -((1 / (2 * Real.pi) : ℝ) : ℂ) * ((u 1 : ℂ) * (v 1 : ℂ)) *
              ((Real.exp (-(u 1 ^ 2 / 2)) : ℂ) * (Real.exp (-(v 1 ^ 2 / 2)) : ℂ)) := by
            push_cast; ring
      _ = (Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
            ((v 1 : ℂ) * (Real.exp (-(v 1 ^ 2 / 2)) : ℂ)) *
          ((Complex.I / (Real.sqrt (2 * Real.pi) : ℂ)) *
            ((u 1 : ℂ) * (Real.exp (-(u 1 ^ 2 / 2)) : ℂ))) := by
            rw [← hsq_i]; ring
  rw [hrew]
  have hint4 : IntegrableOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ψ p.1 * O * ψ p.2)
      (hyperrect (![0, -L₂]) (![L₁, L₂]) ×ˢ hyperrect (![0, -L₄]) (![L₃, L₄]))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ψ p.1 * O * ψ p.2) :=
      ((hψ_cont.comp continuous_fst).mul continuous_const).mul (hψ_cont.comp continuous_snd)
    rw [← Measure.volume_eq_prod]
    exact hcont.continuousOn.integrableOn_compact
      ((isCompact_hyperrect _ _).prod (isCompact_hyperrect _ _))
  rw [MeasureTheory.setIntegral_prod _ hint4]
  have hint_v : IntegrableOn ψ (hyperrect (![0, -L₄]) (![L₃, L₄])) :=
    hψ_cont.continuousOn.integrableOn_compact (isCompact_hyperrect _ _)
  have hint_u : IntegrableOn ψ (hyperrect (![0, -L₂]) (![L₁, L₂])) :=
    hψ_cont.continuousOn.integrableOn_compact (isCompact_hyperrect _ _)
  have hinner : ∀ u : Fin 2 → ℝ,
      ∫ v in hyperrect (![0, -L₄]) (![L₃, L₄]), ψ u * O * ψ v =
        ψ u * O * (∫ v in hyperrect (![0, -L₄]) (![L₃, L₄]), ψ v) := fun u ↦
    (mulLeftCLM' (ψ u * O)).integral_comp_comm hint_v
  simp_rw [hinner]
  have houter :=
    (mulRightCLM' (O * ∫ v in hyperrect (![0, -L₄]) (![L₃, L₄]), ψ v)).integral_comp_comm hint_u
  have houter' : ∫ u in hyperrect (![0, -L₂]) (![L₁, L₂]),
      ψ u * O * (∫ v in hyperrect (![0, -L₄]) (![L₃, L₄]), ψ v) =
      (∫ u in hyperrect (![0, -L₂]) (![L₁, L₂]), ψ u) * O *
        (∫ v in hyperrect (![0, -L₄]) (![L₃, L₄]), ψ v) := by
    simpa only [mulRightCLM', LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_assoc] using houter
  rw [houter', hψ_eq hL₁ hL₂, hψ_eq hL₃ hL₄]

/-- **Convergence of the 4D linear-system LCU representation to $A^{-1} O A^{-1}$**
(Sec. II.A `main.tex:179`): for any Hermitian $A$ with spectral gap $|\lambda_j| \ge 1/b$ and any
matrix $O$,
$$\int_V f(\mathbf{t})\, G(A, \mathbf{t})\, d\mathbf{t} \longrightarrow A^{-1} O A^{-1}$$
as $L \to \infty$ (with $L_1 = L_2 = L_3 = L_4 = L$). -/
theorem linearSystem_lcu_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A O : Matrix ι ι ℂ} (hA : A.IsHermitian) {b : ℝ} (hb : 0 < b)
    (hspec : ∀ i, b⁻¹ ≤ |hA.eigenvalues i|) :
    Tendsto
      (fun L : ℝ ↦
        ∫ t in hyperrect (![0, -L, 0, -L]) (![L, L, L, L]),
          (linearSystemPdf L L L L t : ℂ) • linearSystemIntegrand L L L L A O t)
      atTop (𝓝 (A⁻¹ * O * A⁻¹)) := by
  have hinv_lim : Tendsto (fun L : ℝ ↦ matrixInvTruncatedRepaired A L L) atTop (𝓝 A⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm'
      (a := fun L : ℝ ↦ b * Real.exp (-(L ^ 2 / (2 * b ^ 2))) +
        Real.sqrt (2 / Real.pi) * L * Real.exp (-(L ^ 2 / 2))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact matrixInv_fourier_repaired_truncation_bound hA hb hspec hL hL
    · have h1 : Tendsto (fun L : ℝ ↦ b * Real.exp (-(L ^ 2 / (2 * b ^ 2)))) atTop (𝓝 0) := by
        have hc : -(1 / (2 * b ^ 2)) < 0 := by
          have : (0 : ℝ) < 1 / (2 * b ^ 2) := by positivity
          linarith
        simpa using (Real.tendsto_exp_atBot.comp
          ((Filter.Tendsto.atTop_mul_const_of_neg hc
            (tendsto_pow_atTop two_ne_zero)).congr fun L ↦ by ring)).const_mul b
      have h2 : Tendsto (fun L : ℝ ↦
          Real.sqrt (2 / Real.pi) * L * Real.exp (-(L ^ 2 / 2))) atTop (𝓝 0) := by
        have hdom : Tendsto (fun L : ℝ ↦
            Real.sqrt (2 / Real.pi) * (L * Real.exp (-L))) atTop (𝓝 0) := by
          simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
            (Real.sqrt (2 / Real.pi))
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) (Real.exp_pos _).le
        · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with L hL
          have hle : -(L ^ 2 / 2) ≤ -L := by nlinarith
          have hmul : L * Real.exp (-(L ^ 2 / 2)) ≤ L * Real.exp (-L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by linarith)
          have hmul' := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (2 / Real.pi))
          linarith
      simpa using h1.add h2
  have hprod : Tendsto
      (fun L : ℝ ↦ matrixInvTruncatedRepaired A L L * O * matrixInvTruncatedRepaired A L L)
      atTop (𝓝 (A⁻¹ * O * A⁻¹)) :=
    (hinv_lim.mul tendsto_const_nhds).mul hinv_lim
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  exact (linearSystem_lcu_eq_product hL hL hL hL hA O).symm

end Papers.arxiv_2509_14451
