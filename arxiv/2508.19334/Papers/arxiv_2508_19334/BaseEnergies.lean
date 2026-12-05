module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Papers.arxiv_2508_19334.KernelsAndTBA
public import Papers.arxiv_2508_19334.Model

/-!
# Tower Base Energies, Digamma Integral Representations, and Boundary Energy Shifts

Formalizes the continuous-parameter Cauchy kernel $K_\alpha(\mu)$, the hyperbolic-secant
convolution $(G * K_\alpha)(0)$, the digamma integral representations for the string-tower
base energy $E_{\mathrm{str}}$ in the Kondo ($\gamma < 1/2$) and bound-mode ($\gamma > 1/2$)
regimes, the bare boundary-root and higher-order boundary-string energies, the exact digamma
recurrence and reflection relations for the boundary-string tower base energy $E_{\mathrm{BS}}$,
and the counterexample resolving the sign typo in Eq. (772).

## Main declarations

* `Papers.arxiv_2508_19334.cauchyKernelReal`, `Papers.arxiv_2508_19334.sechConvAtZero`:
  continuous-width Cauchy kernel $K_\alpha(\mu)$ and zero-rapidity convolution $(G * K_\alpha)(0)$.
* `Papers.arxiv_2508_19334.digamma_half_sub_digamma_half_eq_integral`,
  `Papers.arxiv_2508_19334.integral_sech_exp_diff_eq_digamma`,
  `Papers.arxiv_2508_19334.integral_sech_exp_sum_eq_digamma`: exact Laplace-type integral
  identities connecting $(G * K_\alpha)(0)$ with `Real.digamma`.
* `Papers.arxiv_2508_19334.stringTowerBaseEnergyKondo`,
  `Papers.arxiv_2508_19334.stringTowerBaseEnergyBound`: closed-form digamma expressions for
  $E_{\mathrm{str}}$ across $\gamma < 1/2$ and $\gamma > 1/2$.
* `Papers.arxiv_2508_19334.four_pi_mul_cauchyKernelComplex_boundaryRoot`,
  `Papers.arxiv_2508_19334.neg_four_pi_sum_higherBoundaryString_energy`,
  `Papers.arxiv_2508_19334.stringTowerBaseEnergyBound_step`,
  `Papers.arxiv_2508_19334.boundaryStringBaseEnergy_mid_eq`: exact boundary-root energies,
  equality $E_{\mathrm{BS}} = E_{\mathrm{str}}$ for $\gamma > 3/2$, and splitting
  $E_{\mathrm{BS}} = E_{\mathrm{str}} - 2\pi / \sin(\pi\gamma)$ for $1/2 < \gamma < 3/2$.
* `Papers.arxiv_2508_19334.eq772_unnegated_sign_counterexample`: counterexample at
  $\gamma = 3/4$ demonstrating the sign typo $+4\pi K_1(i(\gamma - 1/2))$ in Eq. (772).

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eq. (664): `stringTowerBaseEnergyKondo` and `integral_sech_exp_sum_eq_digamma`.
  - Eq. (669): `stringTowerBaseEnergyBound` and `integral_sech_exp_diff_eq_digamma`.
  - Eq. (766): `four_pi_mul_cauchyKernelComplex_boundaryRoot` and
    `stringTowerBaseEnergyBound_step`.
  - Eqs. (772)–(773), line 776: `boundaryStringBaseEnergy_mid_eq`,
    `abm_boundaryStringBaseEnergy_lt`, `fbm_boundaryStringBaseEnergy_gt`, and
    `eq772_unnegated_sign_counterexample`.
  - Eq. (807): `neg_four_pi_sum_higherBoundaryString_energy`.

## Formalization Notes

* `main.tex` (`arXiv:2508.19334v1`), Eq. (772) (line 772):
  writes $+4\pi K_1(i(\gamma - 1/2))$ instead of $-4\pi K_1(i(\gamma - 1/2))$ in the constant
  term of $F_{\mathrm{BS}}^{\mathrm{imp}}$ for $\gamma \in (1/2, 3/2)$; see
  `eq772_unnegated_sign_counterexample` and `boundaryStringBaseEnergy_mid_eq`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2508_19334

/-! ### Continuous-Width Cauchy Kernel and Hyperbolic Secant Convolution -/

/-- Continuous-width Cauchy kernel $K_\alpha(x) = \frac{1}{\pi} \frac{\alpha/2}{(\alpha/2)^2 + x^2}$
for real parameter $\alpha > 0$. -/
noncomputable def cauchyKernelReal (α x : ℝ) : ℝ :=
  1 / Real.pi * (α / 2) / ((α / 2) ^ 2 + x ^ 2)

theorem cauchyKernelReal_def (α x : ℝ) :
    cauchyKernelReal α x = 1 / Real.pi * (α / 2) / ((α / 2) ^ 2 + x ^ 2) := by
  unfold cauchyKernelReal; exact (zero_add _).symm.trans (zero_add _)

theorem cauchyKernelReal_natCast (n : ℕ) (x : ℝ) :
    cauchyKernelReal (n : ℝ) x = cauchyKernel n x := by
  rw [cauchyKernelReal_def, cauchyKernel_def]

theorem cauchyKernelReal_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 < cauchyKernelReal α x := by
  rw [cauchyKernelReal_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < (α / 2) ^ 2 + x ^ 2 := by positivity
  positivity

theorem integrable_cauchyKernelReal {α : ℝ} (hα : 0 < α) :
    Integrable (cauchyKernelReal α) := by
  have hr : 0 < α / 2 := by positivity
  let g : ℝ → ℝ := fun x ↦ 1 / (x ^ 2 + (α / 2) ^ 2)
  have h1 : Integrable g := by
    have hpos : IntegrableOn g (Ioi 0) :=
      Real.integrableOn_Ioi_one_div_sq_add_sq hr 0
    have hneg : IntegrableOn g (Iio 0) := by
      have hcomp := hpos.comp_neg
      simp only [Set.neg_Ioi, neg_zero] at hcomp
      refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
      dsimp only [g]
      simp
    have hunion : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
      ext x
      simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
      rcases lt_trichotomy x 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr hgt
    rw [← integrableOn_univ, ← hunion]
    exact (hneg.union (integrableOn_singleton (hx := by simp))).union hpos
  have h2 : cauchyKernelReal α = fun x : ℝ ↦ (1 / Real.pi * (α / 2)) * g x := by
    ext x
    rw [cauchyKernelReal_def]
    dsimp only [g]
    ring
  rw [h2]
  exact h1.const_mul _

/-- Zero-rapidity convolution $(G * K_\alpha)(0) = \int_{-\infty}^\infty \frac{1}{2\cosh(\pi x)}
K_\alpha(x)\,dx$ appearing in the tower base energies (Eqs. (664), (669), (766), (772)). -/
noncomputable def sechConvAtZero (α : ℝ) : ℝ :=
  ∫ x : ℝ, sechKernel x * cauchyKernelReal α x

theorem sechConvAtZero_def (α : ℝ) :
    sechConvAtZero α = ∫ x : ℝ, sechKernel x * cauchyKernelReal α x := by
  unfold sechConvAtZero; exact (zero_add _).symm.trans (zero_add _)

/-- Positivity $(G * K_\alpha)(0) > 0$ for every $\alpha > 0$. -/
theorem sechConvAtZero_pos {α : ℝ} (hα : 0 < α) : 0 < sechConvAtZero α := by
  rw [sechConvAtZero_def]
  have hcont : Continuous (fun x : ℝ ↦ sechKernel x * cauchyKernelReal α x) := by
    refine Continuous.mul ?_ ?_
    · simp only [funext sechKernel_def]
      refine Continuous.div continuous_const
        (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
        fun x ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'
    · simp only [funext (cauchyKernelReal_def α)]
      refine Continuous.div continuous_const
        ((continuous_const).add (continuous_pow 2))
        fun x ↦ by positivity
  have hint : Integrable (fun x : ℝ ↦ sechKernel x * cauchyKernelReal α x) := by
    have hcont_sech : Continuous sechKernel := by
      simp only [funext sechKernel_def]
      refine Continuous.div continuous_const
        (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
        fun x ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'
    refine (integrable_cauchyKernelReal hα).bdd_mul (c := 1) hcont_sech.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sechKernel_pos x).le, sechKernel_def]
    have hcosh : 1 ≤ 2 * Real.cosh (Real.pi * x) := by
      rw [Real.cosh_eq]
      rcases le_total 0 (Real.pi * x) with h0 | h0
      · linarith [Real.one_le_exp h0, Real.exp_pos (-(Real.pi * x))]
      · have h0' : 0 ≤ -(Real.pi * x) := neg_nonneg.mpr h0
        linarith [Real.one_le_exp h0', Real.exp_pos (Real.pi * x)]
    exact div_le_one_of_le₀ hcosh (by positivity)
  have hsupp : Function.support (fun x : ℝ ↦ sechKernel x * cauchyKernelReal α x) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, mem_univ, iff_true]
    exact ⟨(sechKernel_pos x).ne', (cauchyKernelReal_pos hα x).ne'⟩
  exact (integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (sechKernel_pos x).le (cauchyKernelReal_pos hα x).le) hint).mpr
    (by rw [hsupp]; simp)

/-! ### Digamma Integral Representations for Tower Base Energies (Eqs. (664), (669)) -/

private lemma integrableOn_exp_sub_exp_div_one_sub_exp_two_Ioi {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun ω : ℝ ↦ (Real.exp (-a * ω) - Real.exp (-b * ω)) / (1 - Real.exp (-2 * ω)))
      (Ioi 0) := by
  have h0 := Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi
    (by positivity : 0 < a / 2) (by positivity : 0 < b / 2)
  have hind : Integrable
      ((Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (Real.exp (-(a / 2) * t) - Real.exp (-(b / 2) * t)) / (1 - Real.exp (-t)))) :=
    h0.integrable_indicator measurableSet_Ioi
  have hcomp := (hind.comp_mul_right' (by norm_num : (2 : ℝ) ≠ 0)).integrableOn (s := Ioi 0)
  refine hcomp.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi
  have h2ω : ω * 2 ∈ Ioi (0 : ℝ) := mul_pos hω (by norm_num)
  dsimp only
  rw [Set.indicator_of_mem h2ω]
  have e1 : -(a / 2) * (ω * 2) = -a * ω := by ring
  have e2 : -(b / 2) * (ω * 2) = -b * ω := by ring
  have e3 : -(ω * 2) = -2 * ω := by ring
  rw [e1, e2, e3]

private lemma integrable_exp_sub_exp_div_one_sub_exp_abs {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Integrable
      (fun ω : ℝ ↦ (Real.exp (-a * |ω|) - Real.exp (-b * |ω|)) / (1 - Real.exp (-2 * |ω|))) := by
  let f : ℝ → ℝ :=
    fun ω ↦ (Real.exp (-a * |ω|) - Real.exp (-b * |ω|)) / (1 - Real.exp (-2 * |ω|))
  have hpos : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_exp_sub_exp_div_one_sub_exp_two_Ioi ha hb).congr_fun
      (fun ω hx ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [abs_of_pos hx]
  have hneg : IntegrableOn f (Iio 0) := by
    have hcomp := hpos.comp_neg
    simp only [Set.neg_Ioi, neg_zero] at hcomp
    refine hcomp.congr_fun (fun ω _ ↦ ?_) measurableSet_Iio
    dsimp only [f]
    simp [abs_neg]
  have hunion : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi 0 = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr hgt
  rw [← integrableOn_univ, ← hunion]
  exact (hneg.union (integrableOn_singleton (hx := by simp))).union hpos

/-- Symmetric Fourier-frequency digamma difference formula:
$$\psi(b/2) - \psi(a/2) = \int_{-\infty}^\infty \frac{e^{-a|\omega|} - e^{-b|\omega|}}
{1 - e^{-2|\omega|}}\,d\omega \qquad (a, b > 0).$$ -/
theorem digamma_half_sub_digamma_half_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.digamma (b / 2) - Real.digamma (a / 2) =
      ∫ ω : ℝ, (Real.exp (-a * |ω|) - Real.exp (-b * |ω|)) / (1 - Real.exp (-2 * |ω|)) := by
  rw [Real.digamma_sub_digamma_eq_integral (by positivity : 0 < a / 2) (by positivity : 0 < b / 2)]
  set f : ℝ → ℝ :=
    fun ω ↦ (Real.exp (-a * |ω|) - Real.exp (-b * |ω|)) / (1 - Real.exp (-2 * |ω|))
  have hf_int : Integrable f := integrable_exp_sub_exp_div_one_sub_exp_abs ha hb
  have hsplit : (∫ ω : ℝ, f ω) = (∫ ω in Iic (0 : ℝ), f ω) + (∫ ω in Ioi (0 : ℝ), f ω) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  have heven : (∫ ω in Iic (0 : ℝ), f ω) = ∫ ω in Ioi (0 : ℝ), f ω := by
    have h0 : (0 : ℝ) = -0 := neg_zero.symm
    rw [h0, ← integral_comp_neg_Ioi]
    simp only [neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    simp [f, abs_neg]
  have hpos_eq : (∫ ω in Ioi (0 : ℝ), f ω) =
      (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(a / 2) * t) - Real.exp (-(b / 2) * t)) / (1 - Real.exp (-t)) := by
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (Real.exp (-(a / 2) * t) - Real.exp (-(b / 2) * t)) / (1 - Real.exp (-t)))
      (0 : ℝ) (by norm_num : (0 : ℝ) < 2)
    simp only [mul_zero, smul_eq_mul] at hscale
    rw [one_div, ← hscale]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    dsimp only [f]
    rw [abs_of_pos hω]
    have e1 : -(a / 2) * (2 * ω) = -a * ω := by ring
    have e2 : -(b / 2) * (2 * ω) = -b * ω := by ring
    have e3 : -(2 * ω) = -2 * ω := by ring
    rw [e1, e2, e3]
  rw [hsplit, heven, hpos_eq]
  ring

private lemma sech_exp_diff_decomp {α ω : ℝ} (hω : ω ≠ 0) :
    (Real.exp (-α * |ω|) - Real.exp (-(α + 1) * |ω|)) / (1 + Real.exp (-|ω|)) =
      (Real.exp (-α * |ω|) - Real.exp (-(α + 1) * |ω|)) / (1 - Real.exp (-2 * |ω|)) -
      (Real.exp (-(α + 1) * |ω|) - Real.exp (-(α + 2) * |ω|)) / (1 - Real.exp (-2 * |ω|)) := by
  have habs : 0 < |ω| := abs_pos.mpr hω
  have he1 : Real.exp (-|ω|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he2 : Real.exp (-2 * |ω|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd1 : 1 + Real.exp (-|ω|) ≠ 0 := by linarith [Real.exp_pos (-|ω|)]
  have hd2 : 1 - Real.exp (-2 * |ω|) ≠ 0 := by linarith
  have hsq : 1 - Real.exp (-2 * |ω|) = (1 + Real.exp (-|ω|)) * (1 - Real.exp (-|ω|)) := by
    have h2 : Real.exp (-2 * |ω|) = Real.exp (-|ω|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2]
    ring
  have hexp1 : Real.exp (-(α + 1) * |ω|) = Real.exp (-α * |ω|) * Real.exp (-|ω|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(α + 2) * |ω|) = Real.exp (-α * |ω|) * Real.exp (-|ω|) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hsq, hexp1, hexp2]
  field_simp [hd1, hd2, show 1 - Real.exp (-|ω|) ≠ 0 by linarith]

private lemma sech_exp_sum_decomp {γ ω : ℝ} (hω : ω ≠ 0) :
    (Real.exp (-(1 + γ) * |ω|) + Real.exp (-(1 - γ) * |ω|)) / (1 + Real.exp (-|ω|)) =
      (Real.exp (-(1 + γ) * |ω|) - Real.exp (-(2 + γ) * |ω|)) / (1 - Real.exp (-2 * |ω|)) +
      (Real.exp (-(1 - γ) * |ω|) - Real.exp (-(2 - γ) * |ω|)) / (1 - Real.exp (-2 * |ω|)) := by
  have habs : 0 < |ω| := abs_pos.mpr hω
  have he1 : Real.exp (-|ω|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he2 : Real.exp (-2 * |ω|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd1 : 1 + Real.exp (-|ω|) ≠ 0 := by linarith [Real.exp_pos (-|ω|)]
  have hd2 : 1 - Real.exp (-2 * |ω|) ≠ 0 := by linarith
  have hsq : 1 - Real.exp (-2 * |ω|) = (1 + Real.exp (-|ω|)) * (1 - Real.exp (-|ω|)) := by
    have h2 : Real.exp (-2 * |ω|) = Real.exp (-|ω|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2]
    ring
  have hexp1 : Real.exp (-(2 + γ) * |ω|) = Real.exp (-(1 + γ) * |ω|) * Real.exp (-|ω|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(2 - γ) * |ω|) = Real.exp (-(1 - γ) * |ω|) * Real.exp (-|ω|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, hexp1, hexp2]
  field_simp [hd1, hd2, show 1 - Real.exp (-|ω|) ≠ 0 by linarith]

/-- Fourier-frequency integral identity for the bound-mode string tower base energy
(Eqs. (669), (766)):
$$\int_{-\infty}^\infty \frac{e^{-\alpha|\omega|} - e^{-(\alpha+1)|\omega|}}
{1 + e^{-|\omega|}}\,d\omega
= 2\psi\left(\frac{\alpha+1}{2}\right) - \psi\left(\frac{\alpha+2}{2}\right) -
\psi\left(\frac{\alpha}{2}\right) \qquad (\alpha > 0).$$ -/
theorem integral_sech_exp_diff_eq_digamma {α : ℝ} (hα : 0 < α) :
    (∫ ω : ℝ, (Real.exp (-α * |ω|) - Real.exp (-(α + 1) * |ω|)) /
      (1 + Real.exp (-|ω|))) =
    2 * Real.digamma ((α + 1) / 2) - Real.digamma ((α + 2) / 2) - Real.digamma (α / 2) := by
  have h1 := integrable_exp_sub_exp_div_one_sub_exp_abs hα (by linarith : 0 < α + 1)
  have h2 := integrable_exp_sub_exp_div_one_sub_exp_abs (by linarith : 0 < α + 1)
    (by linarith : 0 < α + 2)
  have hae :
      (fun ω : ℝ ↦ (Real.exp (-α * |ω|) - Real.exp (-(α + 1) * |ω|)) / (1 + Real.exp (-|ω|)))
      =ᵐ[volume]
      (fun ω : ℝ ↦
        (Real.exp (-α * |ω|) - Real.exp (-(α + 1) * |ω|)) / (1 - Real.exp (-2 * |ω|)) -
        (Real.exp (-(α + 1) * |ω|) - Real.exp (-(α + 2) * |ω|)) / (1 - Real.exp (-2 * |ω|))) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω
    exact sech_exp_diff_decomp hω
  rw [integral_congr_ae hae, integral_sub h1 h2,
    ← digamma_half_sub_digamma_half_eq_integral hα (by linarith : 0 < α + 1),
    ← digamma_half_sub_digamma_half_eq_integral (by linarith : 0 < α + 1) (by linarith : 0 < α + 2)]
  ring

/-- Fourier-frequency integral identity for the Kondo-regime string tower base energy
(Eq. (664)):
$$-\int_{-\infty}^\infty \frac{e^{-(1+\gamma)|\omega|} + e^{-(1-\gamma)|\omega|}}
{1 + e^{-|\omega|}}\,d\omega =
\sum_{v = \pm} \left(\psi\left(\frac{1 + v\gamma}{2}\right) -
\psi\left(\frac{2 + v\gamma}{2}\right)\right) \qquad (-1 < \gamma < 1).$$ -/
theorem integral_sech_exp_sum_eq_digamma {γ : ℝ} (hlo : -1 < γ) (hhi : γ < 1) :
    -(∫ ω : ℝ, (Real.exp (-(1 + γ) * |ω|) + Real.exp (-(1 - γ) * |ω|)) /
      (1 + Real.exp (-|ω|))) =
    (Real.digamma ((1 + γ) / 2) - Real.digamma ((2 + γ) / 2)) +
      (Real.digamma ((1 - γ) / 2) - Real.digamma ((2 - γ) / 2)) := by
  have h1 := integrable_exp_sub_exp_div_one_sub_exp_abs
    (by linarith : 0 < 1 + γ) (by linarith : 0 < 2 + γ)
  have h2 := integrable_exp_sub_exp_div_one_sub_exp_abs
    (by linarith : 0 < 1 - γ) (by linarith : 0 < 2 - γ)
  have hae :
      (fun ω : ℝ ↦
        (Real.exp (-(1 + γ) * |ω|) + Real.exp (-(1 - γ) * |ω|)) / (1 + Real.exp (-|ω|)))
      =ᵐ[volume]
      (fun ω : ℝ ↦
        (Real.exp (-(1 + γ) * |ω|) - Real.exp (-(2 + γ) * |ω|)) / (1 - Real.exp (-2 * |ω|)) +
        (Real.exp (-(1 - γ) * |ω|) - Real.exp (-(2 - γ) * |ω|)) / (1 - Real.exp (-2 * |ω|))) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω
    exact sech_exp_sum_decomp hω
  rw [integral_congr_ae hae, integral_add h1 h2,
    ← digamma_half_sub_digamma_half_eq_integral (by linarith : 0 < 1 + γ) (by linarith : 0 < 2 + γ),
    ← digamma_half_sub_digamma_half_eq_integral (by linarith : 0 < 1 - γ) (by linarith : 0 < 2 - γ)]
  ring

/-! ### Tower Base Energies $E_{\mathrm{str}}$, $E_{\mathrm{BS}}$, and $E_{\mathrm{hBS}}$ -/

/-- Impurity part of the string tower base energy $E_{\mathrm{str}}$ in the imaginary-parameter
Kondo regime ($0 < \gamma < 1/2$, Eq. (664)). -/
noncomputable def stringTowerBaseEnergyKondo (γ : ℝ) : ℝ :=
  (Real.digamma ((1 + γ) / 2) - Real.digamma ((2 + γ) / 2)) +
    (Real.digamma ((1 - γ) / 2) - Real.digamma ((2 - γ) / 2))

theorem stringTowerBaseEnergyKondo_def (γ : ℝ) :
    stringTowerBaseEnergyKondo γ =
      (Real.digamma ((1 + γ) / 2) - Real.digamma ((2 + γ) / 2)) +
        (Real.digamma ((1 - γ) / 2) - Real.digamma ((2 - γ) / 2)) := by
  unfold stringTowerBaseEnergyKondo; exact (zero_add _).symm.trans (zero_add _)

/-- Impurity part of the string tower base energy $E_{\mathrm{str}}$ in the bound-mode and
ferromagnetic regimes ($\gamma > 1/2$, Eq. (669)). -/
noncomputable def stringTowerBaseEnergyBound (γ : ℝ) : ℝ :=
  2 * Real.digamma ((γ + 1) / 2) - Real.digamma ((γ + 2) / 2) - Real.digamma (γ / 2)

theorem stringTowerBaseEnergyBound_def (γ : ℝ) :
    stringTowerBaseEnergyBound γ =
      2 * Real.digamma ((γ + 1) / 2) - Real.digamma ((γ + 2) / 2) - Real.digamma (γ / 2) := by
  unfold stringTowerBaseEnergyBound; exact (zero_add _).symm.trans (zero_add _)

/-- Strict positivity $E_{\mathrm{str}}(\gamma) > 0$ for all $\gamma > 0$. -/
theorem stringTowerBaseEnergyBound_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < stringTowerBaseEnergyBound γ := by
  rw [stringTowerBaseEnergyBound_def, ← integral_sech_exp_diff_eq_digamma hγ]
  have h1 := integrable_exp_sub_exp_div_one_sub_exp_abs hγ (by linarith : 0 < γ + 1)
  have h2 := integrable_exp_sub_exp_div_one_sub_exp_abs (by linarith : 0 < γ + 1)
    (by linarith : 0 < γ + 2)
  have hint : Integrable
      (fun ω : ℝ ↦ (Real.exp (-γ * |ω|) - Real.exp (-(γ + 1) * |ω|)) / (1 + Real.exp (-|ω|))) := by
    refine (h1.sub h2).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω
    exact (sech_exp_diff_decomp hω).symm
  refine (integral_pos_iff_support_of_nonneg (fun ω ↦ ?_) hint).mpr ?_
  · have hle : -(γ + 1) * |ω| ≤ -γ * |ω| := by nlinarith [abs_nonneg ω]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)) (by positivity)
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
        (fun ω : ℝ ↦ (Real.exp (-γ * |ω|) - Real.exp (-(γ + 1) * |ω|)) /
          (1 + Real.exp (-|ω|))) := by
      intro ω hω
      have hω_pos : 0 < ω := hω
      rw [Function.mem_support, abs_of_pos hω_pos]
      have hlt : -(γ + 1) * ω < -γ * ω := by linarith
      have hnum : Real.exp (-γ * ω) - Real.exp (-(γ + 1) * ω) ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne'
      exact div_ne_zero hnum (by positivity)
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Bare energy $4\pi K_1^{\mathbb{C}}(i(\gamma - 1/2)) = \frac{2}{\gamma(1 - \gamma)}$ of the
fundamental boundary root $\mu_\gamma = i(\gamma - 1/2)$ for $\gamma \notin \{0, 1\}$
(Eqs. (755), (760), (772)). -/
theorem four_pi_mul_cauchyKernelComplex_boundaryRoot {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    4 * (Real.pi : ℂ) * cauchyKernelComplex 1 (boundaryRoot γ) =
      ((2 / (γ * (1 - γ)) : ℝ) : ℂ) := by
  rw [cauchyKernelComplex_def, boundaryRoot_def]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ0
  have hg1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
    intro h
    apply hγ1
    exact Complex.ofReal_injective (by push_cast; linear_combination -h)
  have hden : ((1 : ℂ) / 2) ^ 2 + (Complex.I * ((γ : ℂ) - 1 / 2)) ^ 2 =
      (γ : ℂ) * (1 - (γ : ℂ)) := by
    calc ((1 : ℂ) / 2) ^ 2 + (Complex.I * ((γ : ℂ) - 1 / 2)) ^ 2
      _ = ((1 : ℂ) / 2) ^ 2 + Complex.I ^ 2 * ((γ : ℂ) - 1 / 2) ^ 2 := by ring
      _ = ((1 : ℂ) / 2) ^ 2 + (-1) * ((γ : ℂ) - 1 / 2) ^ 2 := by rw [Complex.I_sq]
      _ = (γ : ℂ) * (1 - (γ : ℂ)) := by ring
  rw [hden]
  field_simp [hpi, hg0, hg1]
  ring

/-- Telescoping bare energy sum $-4\pi \sum_{k=0}^m K_1^{\mathbb{C}}(\mu_{\gamma, k}^{(m)}) =
\frac{2}{\gamma - m - 1} - \frac{2}{\gamma}$ of the higher-order boundary $m$-string
(Eq. (807)). -/
theorem neg_four_pi_sum_higherBoundaryString_energy (γ : ℝ) :
    ∀ (m : ℕ),
      (∀ k : ℕ, k ≤ m → γ ≠ (k : ℝ) ∧ γ ≠ (k : ℝ) + 1) →
      -4 * (Real.pi : ℂ) *
          (∑ k ∈ Finset.range (m + 1), cauchyKernelComplex 1 (higherBoundaryStringRoot γ k)) =
        ((2 / (γ - (m : ℝ) - 1) - 2 / γ : ℝ) : ℂ)
  | 0, hne => by
    rw [Finset.range_one, Finset.sum_singleton]
    have h0 : higherBoundaryStringRoot γ 0 = boundaryRoot γ := by
      rw [higherBoundaryStringRoot_def]
      simp
    rw [h0]
    have hne0 := hne 0 le_rfl
    have h1 := four_pi_mul_cauchyKernelComplex_boundaryRoot
      (by simpa using hne0.1) (by simpa using hne0.2)
    have h2 : -4 * (Real.pi : ℂ) * cauchyKernelComplex 1 (boundaryRoot γ) =
        -(4 * (Real.pi : ℂ) * cauchyKernelComplex 1 (boundaryRoot γ)) := by ring
    rw [h2, h1]
    push_cast
    have hg0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hne0.1)
    have hg1 : (γ : ℂ) - 1 ≠ 0 := by
      intro h
      apply hne0.2
      exact Complex.ofReal_injective (by push_cast at h ⊢; linear_combination h)
    have h1mg : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
      intro h
      apply hne0.2
      exact Complex.ofReal_injective (by push_cast at h ⊢; linear_combination -h)
    field_simp [hg0, hg1, h1mg]
    ring
  | m + 1, hne => by
    rw [Finset.sum_range_succ, mul_add,
      neg_four_pi_sum_higherBoundaryString_energy γ m (fun k hk ↦ hne k (by omega))]
    have hterm : higherBoundaryStringRoot γ (m + 1) = boundaryRoot (γ - ((m + 1 : ℕ) : ℝ)) := by
      rw [higherBoundaryStringRoot_def, boundaryRoot_def, boundaryRoot_def]
      push_cast
      ring
    rw [hterm]
    have hne' := hne (m + 1) le_rfl
    have hne1 : γ - ((m + 1 : ℕ) : ℝ) ≠ 1 := by
      intro heq
      apply hne'.2
      linarith
    have hbase := four_pi_mul_cauchyKernelComplex_boundaryRoot
      (sub_ne_zero.mpr (by exact_mod_cast hne'.1)) hne1
    have hneg : -4 * (Real.pi : ℂ) * cauchyKernelComplex 1 (boundaryRoot (γ - ((m + 1 : ℕ) : ℝ))) =
        -(4 * (Real.pi : ℂ) * cauchyKernelComplex 1 (boundaryRoot (γ - ((m + 1 : ℕ) : ℝ)))) := by
      ring
    rw [hneg, hbase]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_add]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
    rw [hm1]
    have d1 : γ - (m : ℝ) - 1 ≠ 0 := by
      intro h; apply (hne m (by omega)).2; linarith
    have d2 : γ - ((m : ℝ) + 1) - 1 ≠ 0 := by
      intro h; apply hne'.2; linarith
    have d3 : γ - ((m : ℝ) + 1) ≠ 0 := by
      intro h; apply hne'.1; linarith
    have d4 : 1 - (γ - ((m : ℝ) + 1)) ≠ 0 := by
      intro h; apply d2; linarith
    field_simp [d1, d2, d3, d4]
    ring

/-- Digamma recurrence step identity for $\gamma > 0$, $\gamma \ne 1$ (Eq. (766)):
$-E_{\mathrm{str}}(\gamma - 1) - 4\pi K_1^{\mathbb{C}}(i(\gamma - 1/2)) = E_{\mathrm{str}}(\gamma)$,
showing that in the local-moment regime ($\gamma > 3/2$) the boundary-string tower base energy
$E_{\mathrm{BS}}$ coincides identically with $E_{\mathrm{str}}$. -/
theorem stringTowerBaseEnergyBound_step {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    -stringTowerBaseEnergyBound (γ - 1) - 2 / (γ * (1 - γ)) =
      stringTowerBaseEnergyBound γ := by
  rw [stringTowerBaseEnergyBound_def, stringTowerBaseEnergyBound_def]
  have h1 : Real.digamma ((γ + 2) / 2) = Real.digamma (γ / 2) + 1 / (γ / 2) := by
    have heq : (γ + 2) / 2 = γ / 2 + 1 := by ring
    rw [heq]
    refine Real.digamma_apply_add_one fun m hm ↦ ?_
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h2 : Real.digamma ((γ + 1) / 2) = Real.digamma ((γ - 1) / 2) + 1 / ((γ - 1) / 2) := by
    have heq : (γ + 1) / 2 = (γ - 1) / 2 + 1 := by ring
    rw [heq]
    refine Real.digamma_apply_add_one fun m hm ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, neg_zero] at hm
      apply hγ1
      linarith
    · have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hmpos
      linarith
  have h3 : (γ - 1 + 1) / 2 = γ / 2 := by ring
  have h4 : (γ - 1 + 2) / 2 = (γ + 1) / 2 := by ring
  rw [h3, h4, h1, h2]
  have hg0 : γ ≠ 0 := hγ.ne'
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  have h1mg : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
  field_simp [hg0, hgm1, h1mg]
  ring

/-- Boundary-string tower base energy splitting for $\gamma \in (1/2, 3/2)$, $\gamma \ne 1$
(Eq. (773), with the corrected $-4\pi K_1^{\mathbb{C}}(i(\gamma - 1/2))$ sign):
$$-E_{\mathrm{str}}^{\mathrm{Kondo}}(\gamma - 1) - \frac{2}{\gamma(1 - \gamma)} =
E_{\mathrm{str}}(\gamma) - \frac{2\pi}{\sin(\pi\gamma)}.$$ -/
theorem boundaryStringBaseEnergy_mid_eq {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 3 / 2)
    (hγ1 : γ ≠ 1) :
    -stringTowerBaseEnergyKondo (γ - 1) - 2 / (γ * (1 - γ)) =
      stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) := by
  apply Complex.ofReal_injective
  rw [stringTowerBaseEnergyKondo_def, stringTowerBaseEnergyBound_def]
  push_cast
  rw [← Complex.digamma_ofReal, ← Complex.digamma_ofReal, ← Complex.digamma_ofReal,
    ← Complex.digamma_ofReal, ← Complex.digamma_ofReal, ← Complex.digamma_ofReal,
    ← Complex.digamma_ofReal]
  have harg1 : (((1 + (γ - 1)) / 2 : ℝ) : ℂ) = (γ : ℂ) / 2 := by push_cast; ring
  have harg2 : (((2 + (γ - 1)) / 2 : ℝ) : ℂ) = ((γ + 1) / 2 : ℝ) := by push_cast; ring
  have harg3 : (((1 - (γ - 1)) / 2 : ℝ) : ℂ) = 1 - (γ : ℂ) / 2 := by push_cast; ring
  have harg4 : (((2 - (γ - 1)) / 2 : ℝ) : ℂ) = (1 - (γ : ℂ)) / 2 + 1 := by push_cast; ring
  have harg5 : (((γ + 2) / 2 : ℝ) : ℂ) = (γ : ℂ) / 2 + 1 := by push_cast; ring
  have harg6 : (((γ + 1) / 2 : ℝ) : ℂ) = 1 - (1 - (γ : ℂ)) / 2 := by push_cast; ring
  rw [harg1, harg2, harg3, harg4, harg5, harg6]
  have hs1 : ∀ n : ℤ, (γ : ℂ) / 2 ≠ (n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [Complex.div_ofNat_re, Complex.ofReal_re, Complex.intCast_re] at hre
    have hle : (n : ℝ) ≤ 0 ∨ 1 ≤ (n : ℝ) := by
      rcases le_or_gt n 0 with hle0 | hgt0
      · exact Or.inl (Int.cast_nonpos.mpr hle0)
      · exact Or.inr (by exact_mod_cast (by omega : (1 : ℤ) ≤ n))
    rcases hle with h0 | h1 <;> linarith
  have hs2 : ∀ n : ℤ, (1 - (γ : ℂ)) / 2 ≠ (n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.div_ofNat_re,
      Complex.intCast_re] at hre
    rcases lt_trichotomy n 0 with hlt0 | rfl | hgt0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt0
      linarith
    · simp only [Int.cast_zero] at hre
      apply hγ1
      linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      linarith
  have hm1 : ∀ m : ℕ, (1 - (γ : ℂ)) / 2 ≠ -(m : ℂ) := by
    intro m hm
    simpa using hs2 (-(m : ℤ)) (by simpa using hm)
  have hm2 : ∀ m : ℕ, (γ : ℂ) / 2 ≠ -(m : ℂ) := by
    intro m hm
    simpa using hs1 (-(m : ℤ)) (by simpa using hm)
  rw [Complex.digamma_one_sub hs1, Complex.digamma_one_sub hs2,
    Complex.digamma_apply_add_one _ hm1, Complex.digamma_apply_add_one _ hm2]
  have hcot1 : Complex.cot ((Real.pi : ℂ) * ((γ : ℂ) / 2)) =
      Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
        Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) :=
    Complex.cot_eq_cos_div_sin _
  have hcot2 : Complex.cot ((Real.pi : ℂ) * ((1 - (γ : ℂ)) / 2)) =
      Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
        Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) := by
    have hang : (Real.pi : ℂ) * ((1 - (γ : ℂ)) / 2) =
        (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * ((γ : ℂ) / 2) := by ring
    rw [hang, Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub]
  have hsin_prod : 2 * Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
      Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) =
      Complex.sin ((Real.pi : ℂ) * (γ : ℂ)) := by
    have h2x : (Real.pi : ℂ) * (γ : ℂ) = 2 * ((Real.pi : ℂ) * ((γ : ℂ) / 2)) := by ring
    rw [h2x, Complex.sin_two_mul]
  have hang_real : (Real.pi : ℂ) * ((γ : ℂ) / 2) = ((Real.pi * (γ / 2) : ℝ) : ℂ) := by
    push_cast; ring
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ≠ 0 := by
    rw [hang_real, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ≠ 0 := by
    rw [hang_real, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
    intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
    have hk' : Real.pi * (γ / 2 - (2 * (k : ℝ) + 1) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hk' with hpi0 | hγk
    · exact Real.pi_ne_zero hpi0
    · have hγ_eq : γ = 2 * (k : ℝ) + 1 := by linarith
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        linarith
      · apply hγ1
        linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
        linarith
  have hsin_prod_ne : 2 * Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
      Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) hcos_ne
  rw [hcot1, hcot2]
  have htrig : (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
        Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) +
      Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
        Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2))) =
      2 * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ)) := by
    have hid := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * ((γ : ℂ) / 2))
    have hsc : Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
        Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ≠ 0 :=
      mul_ne_zero hsin_ne hcos_ne
    calc (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
          Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) +
        Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) /
          Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)))
      _ = (Real.pi : ℂ) * ((Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ^ 2 +
            Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)) ^ 2) /
          (Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
            Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)))) := by
          rw [div_add_div _ _ hsin_ne hcos_ne]
          congr 1
          ring
      _ = (Real.pi : ℂ) * (1 / (Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
            Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2)))) := by rw [hid]
      _ = 2 * (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) / 2)) *
            Complex.cos ((Real.pi : ℂ) * ((γ : ℂ) / 2))) := by
          field_simp [hsc, hsin_prod_ne]
      _ = 2 * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (γ : ℂ)) := by rw [hsin_prod]
  have hg0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1mg : 1 - (γ : ℂ) ≠ 0 := by
    intro h
    apply hγ1
    exact Complex.ofReal_injective (by push_cast; linear_combination -h)
  have hrat : ((1 - (γ : ℂ)) / 2)⁻¹ - 2 / ((γ : ℂ) * (1 - (γ : ℂ))) =
      -(((γ : ℂ) / 2)⁻¹) := by
    field_simp [hg0, h1mg]
    ring
  push_cast at htrig hrat ⊢
  linear_combination -htrig + hrat

/-- In the ABM phase ($\gamma \in (1/2, 1)$), the boundary-string tower base energy
$E_{\mathrm{BS}} = E_{\mathrm{str}} - \frac{2\pi}{\sin(\pi\gamma)} = E_{\mathrm{str}} - E_\gamma$
lies strictly below $E_{\mathrm{str}}$ (line 776). -/
theorem abm_boundaryStringBaseEnergy_lt {γ : ℝ} (hlo : 1 / 2 < γ) (hhi : γ < 1) :
    stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) =
      stringTowerBaseEnergyBound γ - boundModeGap 1 γ ∧
    stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) <
      stringTowerBaseEnergyBound γ := by
  have hsin : 0 < Real.sin (Real.pi * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  refine ⟨?_, ?_⟩
  · rw [boundModeGap_def, abs_of_pos hsin]
    ring
  · have hpos : 0 < 2 * Real.pi / Real.sin (Real.pi * γ) := by positivity
    linarith

/-- In the FBM phase ($\gamma \in (1, 3/2)$), the boundary-string tower base energy
$E_{\mathrm{BS}} = E_{\mathrm{str}} - \frac{2\pi}{\sin(\pi\gamma)} = E_{\mathrm{str}} + E_\gamma$
lies strictly above $E_{\mathrm{str}}$ (line 776). -/
theorem fbm_boundaryStringBaseEnergy_gt {γ : ℝ} (hlo : 1 < γ) (hhi : γ < 3 / 2) :
    stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) =
      stringTowerBaseEnergyBound γ + boundModeGap 1 γ ∧
    stringTowerBaseEnergyBound γ <
      stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) := by
  have hsin : Real.sin (Real.pi * γ) < 0 := by
    have h1 := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos] : 0 < Real.pi * γ - Real.pi)
      (by nlinarith [Real.pi_pos] : Real.pi * γ - Real.pi < Real.pi)
    rw [Real.sin_sub_pi] at h1
    linarith
  refine ⟨?_, ?_⟩
  · rw [boundModeGap_def, abs_of_neg hsin]
    ring
  · have hneg : 2 * Real.pi / Real.sin (Real.pi * γ) < 0 :=
      div_neg_of_pos_of_neg (by positivity) hsin
    linarith

/-- **Counterexample to the un-negated sign in Eq. (772)**: at $\gamma = 3/4 \in (1/2, 1)$,
$2\pi (G * (K_{2\gamma-1} + K_{3-2\gamma}))(0) + 4\pi K_1^{\mathbb{C}}(i(\gamma - 1/2)) > 0$,
whereas $E_{\mathrm{str}}(\gamma) - \frac{2\pi}{\sin(\pi\gamma)} < 0$. -/
theorem eq772_unnegated_sign_counterexample :
    let γ : ℝ := 3 / 4
    0 < 2 * Real.pi * (sechConvAtZero (2 * γ - 1) + sechConvAtZero (3 - 2 * γ)) +
      2 / (γ * (1 - γ)) ∧
    stringTowerBaseEnergyBound γ - 2 * Real.pi / Real.sin (Real.pi * γ) < 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have h1 : 0 < sechConvAtZero (2 * (3 / 4 : ℝ) - 1) := sechConvAtZero_pos (by norm_num)
    have h2 : 0 < sechConvAtZero (3 - 2 * (3 / 4 : ℝ)) := sechConvAtZero_pos (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · have hbound : stringTowerBaseEnergyBound (3 / 4) < 3 := by
      rw [stringTowerBaseEnergyBound_def, ← integral_sech_exp_diff_eq_digamma (by norm_num)]
      have h1 := integrable_exp_sub_exp_div_one_sub_exp_abs (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (0 : ℝ) < 3 / 4 + 1)
      have h2 := integrable_exp_sub_exp_div_one_sub_exp_abs (by norm_num : (0 : ℝ) < 3 / 4 + 1)
        (by norm_num : (0 : ℝ) < 3 / 4 + 2)
      have hint : Integrable
          (fun ω : ℝ ↦
            (Real.exp (-(3 / 4 : ℝ) * |ω|) - Real.exp (-((3 / 4 : ℝ) + 1) * |ω|)) /
              (1 + Real.exp (-|ω|))) := by
        refine (h1.sub h2).congr ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ω hω
        exact (sech_exp_diff_decomp hω).symm
      have hdom : Integrable (fun ω : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * |ω|)) := by
        have hp : IntegrableOn (fun ω : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * ω)) (Ioi 0) :=
          integrableOn_exp_mul_Ioi (by norm_num) 0
        have hn : IntegrableOn (fun ω : ℝ ↦ Real.exp ((3 / 4 : ℝ) * ω)) (Iic 0) :=
          integrableOn_exp_mul_Iic (by norm_num) 0
        rw [← integrableOn_univ, ← Iic_union_Ioi]
        refine (hn.congr_fun (fun ω hω ↦ ?_) measurableSet_Iic).union
          (hp.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi)
        · rw [abs_of_nonpos hω]; ring_nf
        · rw [abs_of_pos hω]
      have hle_int :
          (∫ ω : ℝ,
            (Real.exp (-(3 / 4 : ℝ) * |ω|) - Real.exp (-((3 / 4 : ℝ) + 1) * |ω|)) /
              (1 + Real.exp (-|ω|))) ≤
          ∫ ω : ℝ, Real.exp (-(3 / 4 : ℝ) * |ω|) := by
        refine integral_mono hint hdom fun ω ↦ ?_
        have hpos_den : 1 ≤ 1 + Real.exp (-|ω|) := le_add_of_nonneg_right (Real.exp_pos _).le
        have hnum_le : Real.exp (-(3 / 4 : ℝ) * |ω|) - Real.exp (-((3 / 4 : ℝ) + 1) * |ω|) ≤
            Real.exp (-(3 / 4 : ℝ) * |ω|) :=
          sub_le_self _ (Real.exp_pos _).le
        exact (div_le_self (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (by nlinarith [abs_nonneg ω]))) hpos_den).trans hnum_le
      have heval : (∫ ω : ℝ, Real.exp (-(3 / 4 : ℝ) * |ω|)) = 8 / 3 := by
        have hsplit : (∫ ω : ℝ, Real.exp (-(3 / 4 : ℝ) * |ω|)) =
            (∫ ω in Iic (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * |ω|)) +
            (∫ ω in Ioi (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * |ω|)) := by
          rw [← setIntegral_univ, ← Iic_union_Ioi,
            setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hdom.integrableOn hdom.integrableOn]
        have hpos_i : (∫ ω in Ioi (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * |ω|)) = 4 / 3 := by
          have hcongr : EqOn (fun ω : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * |ω|))
              (fun ω : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * ω)) (Ioi 0) := by
            intro ω hω
            dsimp only
            rw [abs_of_pos hω]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
            integral_exp_mul_Ioi (by norm_num) 0]
          norm_num
        have hneg_i : (∫ ω in Iic (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * |ω|)) = 4 / 3 := by
          have h0 : (0 : ℝ) = -0 := neg_zero.symm
          rw [h0, ← integral_comp_neg_Ioi]
          convert hpos_i using 2 with ω
          simp [abs_neg]
        rw [hsplit, hneg_i, hpos_i]
        norm_num
      linarith
    have hsin : Real.sin (Real.pi * (3 / 4)) = Real.sqrt 2 / 2 := by
      have harg : Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four]
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d2]
    have hsqrt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [hsin]
    have hdiv_gt : 6 < 2 * Real.pi / (Real.sqrt 2 / 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith

end Papers.arxiv_2508_19334
