module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.PartialDataDecoupling

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mellin Channel Symbols, Analyticity, and Zero-Avoidance for Partial-Data Tomography

This module develops the Mellin-transform symbol calculus for the decoupled broken-ray operators
of Section 4 of `arXiv:2502.05128` under standard Lean axioms:

1. **Channel Mellin symbols and Mellin-product identities**:
   `mellinSymbol θ n α s = (s - 1)⁻¹ + α * mellin (vLineKernel θ n) (s - 1)`,
   Mellin convergence of `vLineKernel θ n` (`mellinConvergent_vLineKernel`), Mellin evaluation of
   the radial tail integral (`intervalIntegral_eq_mellinMulConv_indicator`), and the multiplicative
   channel identity `mellin_channelIntegral` for $\mathrm{Re}(s) > 1$.
2. **Complex analyticity and non-vanishing on $\mathrm{Re}(s) > 1$**:
   `analyticOnNhd_mellinSymbol`, `exists_mellinSymbol_ne_zero` (via asymptotic dominance at the
   critical ratio $a = 1 / \sin\theta > 1$), and `eq_zero_of_mellinSymbol_mul_mellin_eq_zero`
   (injectivity of multiplication by `mellinSymbol θ n α` on Mellin transforms of continuous
   compactly supported radial profiles).

## Source correspondence

From `main.tex` (Section 4, Proof of Theorem
`th: Melin transforms for Fourier coefficients`):
- Mellin convolution and tail properties `(p1)`–`(p2)` applied to `channelIntegral`:
  `mellinSymbol`, `mellinConvergent_vLineKernel`, `intervalIntegral_eq_mellinMulConv_indicator`,
  `mellin_indicator_Ioc_one_sub`, `mellin_channelIntegral`.
- Analyticity, non-degeneracy of the Mellin denominator, and vertical-line injectivity:
  `analyticOnNhd_mellinSymbol`, `exists_mellinSymbol_ne_zero`,
  `eq_zero_of_mellinSymbol_mul_mellin_eq_zero`.

## Formalization notes

See `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`, Item 4) for the
channel-dependent phase weights $\alpha \in \{1, e^{-2i\theta}, e^{2i\theta}\}$ and the removal of
the spurious $e^{i\theta}$ factor in `vLineKernel`.
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section MellinSymbols

/-- Channel Mellin multiplier
$M_{\theta,n,\alpha}(s) = \frac{1}{s - 1} + \alpha\,\mathcal{P}(K_n)(s - 1)$
governing the radial-plus-scattered broken-ray operator `channelIntegral R θ n α`. -/
noncomputable def mellinSymbol (θ : ℝ) (n : ℤ) (α : ℂ) (s : ℂ) : ℂ :=
  (s - 1)⁻¹ + α * mellin (vLineKernel θ n) (s - 1)

lemma mellinSymbol_def (θ : ℝ) (n : ℤ) (α : ℂ) :
    mellinSymbol θ n α = fun s : ℂ ↦
      (s - 1)⁻¹ + α * mellin (vLineKernel θ n) (s - 1) := rfl

@[simp, grind =]
theorem mellinSymbol_apply (θ : ℝ) (n : ℤ) (α : ℂ) (s : ℂ) :
    mellinSymbol θ n α s = (s - 1)⁻¹ + α * mellin (vLineKernel θ n) (s - 1) := rfl

private lemma vLineKernel_eq_zero_of_ge {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {u : ℝ} (hu : (Real.sin θ)⁻¹ ≤ u) :
    vLineKernel θ n u = 0 := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < 1 := by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  rw [vLineKernel_apply]
  split_ifs with h1 h2
  · exfalso; linarith [h1.2]
  · exfalso; linarith [h2.2]
  · rfl

private lemma measurable_vLineKernel (θ : ℝ) (n : ℤ) :
    Measurable (vLineKernel θ n) := by
  have hψ : Measurable (scatterPsi θ) := by
    rw [scatterPsi_def]
    exact (Real.measurable_arcsin.comp (measurable_id.mul_const _)).add_const _
  have hβ : Measurable (branch1Angle θ) := by
    rw [branch1Angle_def]
    exact hψ.const_sub _
  have hq : Measurable (fun u : ℝ ↦ ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((measurable_const.sub ((measurable_id.pow_const 2).mul_const _)).sqrt)
  have ht2_num : Measurable (fun u : ℝ ↦
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u)) :=
    measurable_const.mul (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hψ)))
  have ht1_num : Measurable (fun u : ℝ ↦
      Complex.exp (Complex.I * n * branch1Angle θ u)) :=
    Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hβ))
  have ht2 : Measurable (fun u : ℝ ↦
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) /
        ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)) :=
    ht2_num.div hq
  have ht12 : Measurable (fun u : ℝ ↦
      ((-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
        Complex.exp (Complex.I * n * branch1Angle θ u)) /
        ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)) :=
    (ht2_num.add ht1_num).div hq
  rw [vLineKernel_def]
  refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) ht2
    (Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) ht12 measurable_const)

private lemma norm_vLineKernel_le {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < (Real.sin θ)⁻¹) :
    ‖vLineKernel θ n u‖ ≤ 2 / Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hu₁ hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hq_pos : 0 < Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu₀.le hsin_pos.le
    nlinarith
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (Complex.I * n * x)‖ = 1 := fun x ↦ by
    have hre : (Complex.I * (n : ℂ) * (x : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hn1 : ‖(-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u)‖ = 1 := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hexp_norm]
  rw [vLineKernel_apply]
  split_ifs with h1 h2
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq_pos.le, hn1]
    exact div_le_div_of_nonneg_right one_le_two hq_pos.le
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    calc ‖(-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
            Complex.exp (Complex.I * n * branch1Angle θ u)‖
        ≤ ‖(-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u)‖ +
            ‖Complex.exp (Complex.I * n * branch1Angle θ u)‖ := norm_add_le _ _
      _ = 2 := by rw [hn1, hexp_norm]; norm_num
  · exfalso; exact h2 ⟨not_le.mp (fun hle ↦ h1 ⟨hu₀, hle⟩), hu₁⟩

private lemma integrableOn_inv_sqrt_one_sub_sq_sin {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    IntegrableOn (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2))⁻¹)
      (Set.Ioo 0 (Real.sin θ)⁻¹) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hsin_pos
  have hint_sub : IntegrableOn (fun u : ℝ ↦ (a - u) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 a) := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1 / 2 : ℝ))
      (by norm_num)
    have hcomp := h0.comp_sub_left a
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.1.mono_set Set.Ioo_subset_Ioc_self
  refine (hint_sub.const_mul (Real.sqrt (Real.sin θ))⁻¹).mono'
    (((measurable_const.sub
      ((measurable_id.pow_const 2).mul_const _)).sqrt).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < a * Real.sin θ := mul_lt_mul_of_pos_right hu.2 hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hq2_pos : 0 < 1 - u ^ 2 * Real.sin θ ^ 2 := by
    have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu.1.le hsin_pos.le
    nlinarith
  have hq_pos : 0 < Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hq2_pos
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
  have hlow : Real.sin θ * (a - u) ≤ 1 - u ^ 2 * Real.sin θ ^ 2 := by
    have h1 : Real.sin θ * a = 1 := mul_inv_cancel₀ hsin_pos.ne'
    have h2 : 1 - u ^ 2 * Real.sin θ ^ 2 = Real.sin θ * (a - u) * (1 + u * Real.sin θ) := by
      calc 1 - u ^ 2 * Real.sin θ ^ 2
          = (1 - u * Real.sin θ) * (1 + u * Real.sin θ) := by ring
        _ = (Real.sin θ * a - u * Real.sin θ) * (1 + u * Real.sin θ) := by rw [h1]
        _ = Real.sin θ * (a - u) * (1 + u * Real.sin θ) := by ring
    rw [h2]
    have hnn1 : 0 ≤ Real.sin θ * (a - u) := mul_nonneg hsin_pos.le (sub_nonneg.mpr hu.2.le)
    have hnn2 : 0 ≤ u * Real.sin θ := mul_nonneg hu.1.le hsin_pos.le
    nlinarith
  have hsqrt_low : Real.sqrt (Real.sin θ) * (a - u) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hsin_pos.le]
    exact Real.sqrt_le_sqrt hlow
  have hprod_pos : 0 < Real.sqrt (Real.sin θ) * (a - u) ^ (1 / 2 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hsin_pos) (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  rw [Real.rpow_neg (sub_nonneg.mpr hu.2.le), ← mul_inv]
  exact inv_anti₀ hprod_pos hsqrt_low

/-- For every $\theta \in (0, \pi/2)$, $n \in \mathbb{Z}$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$, the broken-ray kernel `vLineKernel θ n` is Mellin-convergent at
$s - 1$. -/
theorem mellinConvergent_vLineKernel {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (vLineKernel θ n) (s - 1) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hsin_pos
  have hσ_pos : 0 < s.re - 1 := sub_pos.mpr hs
  have hmeas : AEStronglyMeasurable (vLineKernel θ n) (volume.restrict (Set.Ioi 0)) :=
    (measurable_vLineKernel θ n).aestronglyMeasurable
  rw [MellinConvergent,
    mellin_convergent_iff_norm Set.Subset.rfl measurableSet_Ioi hmeas,
    Complex.sub_re, Complex.one_re]
  set m : ℝ := a / 2
  have hm_pos : 0 < m := half_pos ha_pos
  have hm_lt_a : m < a := half_lt_self ha_pos
  have hint_Ioc_m : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1 - 1) * ‖vLineKernel θ n t‖)
      (Set.Ioc 0 m) := by
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1 - 1)) (Set.Ioc 0 m) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m) (r := s.re - 1 - 1)
        (by linarith)).1
    refine (hrpow_int.const_mul (2 / Real.sqrt (3 / 4))).mono'
      (((measurable_id.pow_const _).aestronglyMeasurable.mul
        hmeas.norm).mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (norm_nonneg _))]
    have htsin : t * Real.sin θ ≤ 1 / 2 := calc
      t * Real.sin θ ≤ m * Real.sin θ := mul_le_mul_of_nonneg_right ht.2 hsin_pos.le
      _ = (a * Real.sin θ) / 2 := by dsimp only [m]; ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hsin_pos.ne']
    have hq_ge : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hnn : 0 ≤ t * Real.sin θ := mul_nonneg ht_pos.le hsin_pos.le
      nlinarith
    have hk_le : ‖vLineKernel θ n t‖ ≤ 2 / Real.sqrt (3 / 4) :=
      (norm_vLineKernel_le hθ₀ hθ₁ n ht_pos (ht.2.trans_lt hm_lt_a)).trans
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hq_ge)
    calc t ^ (s.re - 1 - 1) * ‖vLineKernel θ n t‖
        ≤ t ^ (s.re - 1 - 1) * (2 / Real.sqrt (3 / 4)) :=
          mul_le_mul_of_nonneg_left hk_le (Real.rpow_nonneg ht_pos.le _)
      _ = 2 / Real.sqrt (3 / 4) * t ^ (s.re - 1 - 1) := by ring
  have hint_Ioo_ma : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1 - 1) * ‖vLineKernel θ n t‖)
      (Set.Ioo m a) := by
    have hdom : IntegrableOn (fun t : ℝ ↦
        2 * max (m ^ (s.re - 2)) (a ^ (s.re - 2)) * (Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))⁻¹)
        (Set.Ioo 0 a) :=
      (integrableOn_inv_sqrt_one_sub_sq_sin hθ₀ hθ₁).const_mul _
    refine (hdom.mono_set (Set.Ioo_subset_Ioo_left hm_pos.le)).mono'
      (((measurable_id.pow_const _).aestronglyMeasurable.mul hmeas.norm).mono_set
        ((Set.Ioo_subset_Ioo_left hm_pos.le).trans Set.Ioo_subset_Ioi_self)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := hm_pos.trans ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (norm_nonneg _))]
    have hpow_le : t ^ (s.re - 1 - 1) ≤ max (m ^ (s.re - 2)) (a ^ (s.re - 2)) := by
      have hexp : s.re - 1 - 1 = s.re - 2 := by ring
      rw [hexp]
      rcases le_or_gt 2 s.re with hge2 | hlt2
      · exact (Real.rpow_le_rpow ht_pos.le ht.2.le (sub_nonneg.mpr hge2)).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hm_pos ht.1.le (by linarith)).trans (le_max_left _ _)
    have hk_le := norm_vLineKernel_le hθ₀ hθ₁ n ht_pos ht.2
    rw [div_eq_mul_inv] at hk_le
    calc t ^ (s.re - 1 - 1) * ‖vLineKernel θ n t‖
        ≤ max (m ^ (s.re - 2)) (a ^ (s.re - 2)) *
            (2 * (Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))⁻¹) :=
          mul_le_mul hpow_le hk_le (norm_nonneg _)
            (le_trans (Real.rpow_nonneg hm_pos.le _) (le_max_left _ _))
      _ = 2 * max (m ^ (s.re - 2)) (a ^ (s.re - 2)) *
            (Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))⁻¹ := by ring
  have hint_Ici : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1 - 1) * ‖vLineKernel θ n t‖)
      (Set.Ici a) := by
    refine (MeasureTheory.integrableOn_zero (μ := volume) (s := Set.Ici a)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ici
    rw [vLineKernel_eq_zero_of_ge hθ₀ hθ₁ n (Set.mem_Ici.mp ht), norm_zero, mul_zero]
  have hdisj1 : Disjoint (Set.Ioc 0 m) (Set.Ioo m a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, hy.1]
  have hunion1 : Set.Ioc 0 m ∪ Set.Ioo m a = Set.Ioo 0 a := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_lt hm_lt_a⟩
      · exact ⟨hm_pos.trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt t m with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hdisj2 : Disjoint (Set.Ioo 0 a) (Set.Ici a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ici.mp hy]
  have hunion2 : Set.Ioo 0 a ∪ Set.Ici a = Set.Ioi 0 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact ha_pos.trans_le h
    · intro ht
      rcases lt_or_ge t a with hlt | hge
      · exact Or.inl ⟨ht, hlt⟩
      · exact Or.inr hge
  rw [← hunion2, ← hunion1]
  exact (hint_Ioc_m.union hint_Ioo_ma).union hint_Ici

/-- Any continuous profile `u : ℝ → ℂ` vanishing on `[R, ∞)` has `r ↦ (r : ℂ) * u r`
Mellin-convergent at `s - 1` for `Re(s) > 1`, with Mellin transform equal to `mellin u s`. -/
theorem mellin_mul_id_eq_mellin {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun r : ℝ ↦ (r : ℂ) * u r) (s - 1) ∧
      mellin (fun r : ℝ ↦ (r : ℂ) * u r) (s - 1) = mellin u s := by
  have hcont_mul : Continuous (fun r : ℝ ↦ (r : ℂ) * u r) := Complex.continuous_ofReal.mul hu_cont
  have hsupp_mul : ∀ r : ℝ, R ≤ r → (r : ℂ) * u r = 0 := fun r hr ↦ by rw [hu_supp r hr, mul_zero]
  have hbigO_top : (fun r : ℝ ↦ (r : ℂ) * u r) =O[atTop] (fun r : ℝ ↦ r ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    simp [hsupp_mul r hr]
  have hbigO_bot : (fun r : ℝ ↦ (r : ℂ) * u r) =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ (-(0 : ℝ))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mul.continuousOn
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact (hC r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
  have hconv : MellinConvergent (fun r : ℝ ↦ (r : ℂ) * u r) (s - 1) :=
    mellinConvergent_of_isBigO_rpow (hcont_mul.locallyIntegrable.locallyIntegrableOn _)
      hbigO_top (by simp; linarith) hbigO_bot (by simp; linarith)
  refine ⟨hconv, ?_⟩
  rw [mellin, mellin]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hpow : (r : ℂ) ^ (s - 1) = (r : ℂ) ^ (s - 1 - 1) * (r : ℂ) := by
    have h1 : (r : ℂ) ^ (s - 1) = (r : ℂ) ^ ((s - 1 - 1) + 1) := by ring_nf
    rw [h1, Complex.cpow_add _ _ hr_ne, Complex.cpow_one]
  simp only [smul_eq_mul, hpow]
  ring

/-- For `0 < R`, `u` continuous and supported in `(-∞, R]`, and `0 < t`, the radial tail integral
`∫ r in t..R, u r` equals the multiplicative Mellin convolution of `r ↦ (r : ℂ) * u r` with
`Set.indicator (Set.Ioc 0 1) 1` at `t`. -/
theorem intervalIntegral_eq_mellinMulConv_indicator {R : ℝ} {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {t : ℝ} (ht : 0 < t) :
    (∫ r in t..R, u r) =
      MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
        (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) t := by
  rw [MeasureTheory.mellinMulConv_comm (fun r : ℝ ↦ (r : ℂ) * u r)
    (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) ht, MeasureTheory.mellinMulConv_eq_integral]
  have hRHS : (∫ r in Set.Ioi (0 : ℝ),
      (r : ℝ)⁻¹ • (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ) (t / r) * ((r : ℂ) * u r))) =
      ∫ r in Set.Ici t, u r := by
    have hcongr : EqOn
        (fun r : ℝ ↦
          (r : ℝ)⁻¹ • (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ) (t / r) * ((r : ℂ) * u r)))
        (Set.indicator (Set.Ici t) u) (Set.Ioi 0) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      dsimp only
      rw [Complex.real_smul]
      by_cases htr : t ≤ r
      · have hmem : t / r ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos ht hr_pos, (div_le_one hr_pos).mpr htr⟩
        simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul,
          Set.indicator_of_mem (Set.mem_Ici.mpr htr)]
        push_cast
        field_simp [hr_ne]
      · push Not at htr
        have hnot : t / r ∉ Set.Ioc (0 : ℝ) 1 :=
          fun h ↦ not_lt_of_ge ((div_le_one hr_pos).mp h.2) htr
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (Set.notMem_Ici.mpr htr)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr ht)]
  rw [hRHS]
  rcases le_or_gt t R with htR | htR
  · rw [intervalIntegral.integral_of_le htR]
    have hdisj : Disjoint (Set.Ioc t R) (Set.Ioi R) :=
      Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ioi.mp hy]
    have hunion : Set.Ioc t R ∪ Set.Ioi R = Set.Ioi t := by
      ext r; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h)
        · exact h1
        · exact htR.trans_lt h
      · intro hr
        rcases le_or_gt r R with hle | hgt
        · exact Or.inl ⟨hr, hle⟩
        · exact Or.inr hgt
    have hint_Ioc : IntegrableOn u (Set.Ioc t R) :=
      hu_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_Ioi : IntegrableOn u (Set.Ioi R) :=
      (MeasureTheory.integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun
        (fun r hr ↦ (hu_supp r (Set.mem_Ioi.mp hr).le).symm) measurableSet_Ioi
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, ← hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
        hu_supp r (Set.mem_Ioi.mp hr).le, add_zero]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htR.le,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        fun r (hr : r ∈ Set.Ioc R t) ↦ hu_supp r hr.1.le, neg_zero,
      MeasureTheory.integral_Ici_eq_integral_Ioi,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Set.Ioi t) ↦
        hu_supp r (htR.le.trans (Set.mem_Ioi.mp hr).le)]

/-- Mellin transform of the unit step indicator `Set.indicator (Set.Ioc 0 1) 1` at `s - 1` for
`Re(s) > 1`: it is Mellin-convergent and equals `(s - 1)⁻¹`. -/
theorem mellin_indicator_Ioc_one_sub {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) (s - 1) ∧
      mellin (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) (s - 1) = (s - 1)⁻¹ := by
  have hre : 0 < (s - 1).re := by simp [hs]
  have hhas : HasMellin (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) (s - 1)
      (1 / (s - 1)) :=
    hasMellin_one_Ioc hre
  rw [one_div] at hhas
  exact ⟨hhas.1, hhas.2⟩

/-- **Multiplicative Mellin symbol identity for `channelIntegral`**:
for `0 < R`, `0 < θ < π / 2`, continuous `u` supported in `(-∞, R]`, and `Re(s) > 1`,
`channelIntegral R θ n α u` is Mellin-convergent at `s - 1` and its Mellin transform equals
`mellinSymbol θ n α s * mellin u s`. -/
theorem mellin_channelIntegral {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {u : ℝ → ℂ} (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    (n : ℤ) (α : ℂ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (channelIntegral R θ n α u) (s - 1) ∧
      mellin (channelIntegral R θ n α u) (s - 1) =
        mellinSymbol θ n α s * mellin u s := by
  obtain ⟨hconv_mul, hm_mul⟩ := mellin_mul_id_eq_mellin hR hu_cont hu_supp hs
  obtain ⟨hconv_ind, hm_ind⟩ := mellin_indicator_Ioc_one_sub hs
  have hconv_k := mellinConvergent_vLineKernel hθ₀ hθ₁ n hs
  let tail : ℝ → ℂ := fun t ↦ ∫ r in t..R, u r
  let scat : ℝ → ℂ := fun t ↦ α * brokenRayAngularIntegral θ n u t
  have htail_eq : EqOn tail
      (MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
        (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ))) (Set.Ioi 0) :=
    fun t ht ↦ intervalIntegral_eq_mellinMulConv_indicator hu_cont hu_supp ht
  have hscat_eq : EqOn scat
      (fun t ↦ α * MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
        (vLineKernel θ n) t) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only [scat]
    rw [brokenRayAngularIntegral_eq_mellinMulConv hθ₀ hθ₁ n hu_cont.continuousOn hR hu_supp ht]
  have hconv_tail : MellinConvergent tail (s - 1) :=
    (hconv_mul.mellinMulConv hconv_ind).congr_fun
      (fun t ht ↦ by dsimp only; rw [htail_eq ht]) measurableSet_Ioi
  have hconv_scat : MellinConvergent scat (s - 1) := by
    have h1 : IntegrableOn (fun t : ℝ ↦
        α * ((t : ℂ) ^ (s - 1 - 1) • MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
          (vLineKernel θ n) t)) (Set.Ioi 0) :=
      (hconv_mul.mellinMulConv hconv_k).const_mul α
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [hscat_eq ht]
    simp only [smul_eq_mul]
    ring
  have hm_tail : mellin tail (s - 1) = (s - 1)⁻¹ * mellin u s := by
    have hc : mellin tail (s - 1) =
        mellin (MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
          (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ))) (s - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [htail_eq ht]
    rw [hc, MeasureTheory.mellin_mellinMulConv hconv_mul hconv_ind, hm_mul, hm_ind, mul_comm]
  have hm_scat : mellin scat (s - 1) =
      α * (mellin (vLineKernel θ n) (s - 1) * mellin u s) := by
    have hc : mellin scat (s - 1) =
        mellin (fun t : ℝ ↦ α • MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
          (vLineKernel θ n) t) (s - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [hscat_eq ht]
        simp only [smul_eq_mul]
    rw [hc, mellin_const_smul, smul_eq_mul, MeasureTheory.mellin_mellinMulConv hconv_mul hconv_k,
      hm_mul, mul_comm (mellin u s)]
  have hchan_eq : channelIntegral R θ n α u = fun t ↦ tail t + scat t := by
    ext t; simp [channelIntegral_apply, tail, scat]
  rw [hchan_eq]
  refine ⟨(hasMellin_add hconv_tail hconv_scat).1, ?_⟩
  rw [(hasMellin_add hconv_tail hconv_scat).2, hm_tail, hm_scat, mellinSymbol_apply]
  ring

/-- Complex analyticity of `mellinSymbol θ n α` on the open half-plane `{s : ℂ | 1 < s.re}`. -/
theorem analyticOnNhd_mellinSymbol {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) :
    AnalyticOnNhd ℂ (mellinSymbol θ n α) {s : ℂ | 1 < s.re} := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hsin_pos
  have hloc : LocallyIntegrableOn (vLineKernel θ n) (Set.Ioi 0) := by
    rw [MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K hK _
    have hK_sub : K ⊆ Set.Ioo 0 a ∪ Set.Ici a := by
      intro x hx
      rcases lt_or_ge x a with hlt | hge
      · exact Or.inl ⟨hK hx, hlt⟩
      · exact Or.inr hge
    have hint1 : IntegrableOn (vLineKernel θ n) (Set.Ioo 0 a) := by
      refine ((integrableOn_inv_sqrt_one_sub_sq_sin hθ₀ hθ₁).const_mul 2).mono'
        ((measurable_vLineKernel θ n).aestronglyMeasurable.mono_set Set.Ioo_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hk := norm_vLineKernel_le hθ₀ hθ₁ n hu.1 hu.2
      rwa [div_eq_mul_inv] at hk
    have hint2 : IntegrableOn (vLineKernel θ n) (Set.Ici a) :=
      (MeasureTheory.integrableOn_zero (μ := volume) (s := Set.Ici a)).congr_fun
        (fun u hu ↦ (vLineKernel_eq_zero_of_ge hθ₀ hθ₁ n (Set.mem_Ici.mp hu)).symm)
        measurableSet_Ici
    exact (hint1.union hint2).mono_set hK_sub
  have hbigO_bot : vLineKernel θ n =O[𝓝[>] (0 : ℝ)] (fun u : ℝ ↦ u ^ (-(0 : ℝ))) := by
    have hhalf_pos : 0 < a / 2 := half_pos ha_pos
    refine Asymptotics.IsBigO.of_bound (2 / Real.sqrt (3 / 4)) ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with u hu
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    have hua : u < a := hu.2.trans (half_lt_self ha_pos)
    have husin : u * Real.sin θ ≤ 1 / 2 := by
      calc u * Real.sin θ ≤ (a / 2) * Real.sin θ :=
            mul_le_mul_of_nonneg_right hu.2.le hsin_pos.le
        _ = (a * Real.sin θ) / 2 := by ring
        _ = 1 / 2 := by rw [inv_mul_cancel₀ hsin_pos.ne']
    have hq_ge : Real.sqrt (3 / 4) ≤ Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu.1.le hsin_pos.le
      nlinarith
    exact (norm_vLineKernel_le hθ₀ hθ₁ n hu.1 hua).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hq_ge)
  intro s hs
  have hs_re : 1 < s.re := hs
  have hs1_ne : s - 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hbigO_top : vLineKernel θ n =O[atTop] (fun u : ℝ ↦ u ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop a] with u hu
    rw [vLineKernel_eq_zero_of_ge hθ₀ hθ₁ n hu]
    simp
  have han_strip : AnalyticOnNhd ℂ (mellin (vLineKernel θ n))
      (Complex.HadamardThreeLines.verticalStrip 0 (s.re + 1)) :=
    MeasureTheory.analyticOnNhd_mellin_verticalStrip hloc hbigO_top hbigO_bot
  have hs_mem : s - 1 ∈ Complex.HadamardThreeLines.verticalStrip 0 (s.re + 1) := by
    change 0 < (s - 1).re ∧ (s - 1).re < s.re + 1
    simp only [Complex.sub_re, Complex.one_re]
    exact ⟨sub_pos.mpr hs_re, by linarith⟩
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) s := analyticAt_id.sub analyticAt_const
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) s := hsub_an.inv hs1_ne
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ mellin (vLineKernel θ n) (z - 1)) s :=
    AnalyticAt.comp (g := mellin (vLineKernel θ n)) (f := fun z : ℂ ↦ z - 1)
      (han_strip (s - 1) hs_mem) hsub_an
  exact h1.add (analyticAt_const.mul h2)

/-- **Non-vanishing of `mellinSymbol` for large real abscissae**:
for every $\theta \in (0, \pi/2)$, $n \in \mathbb{Z}$, and $\alpha \neq 0$, there exists
$\sigma > 1$ such that `mellinSymbol θ n α (σ : ℂ) ≠ 0`. -/
theorem exists_mellinSymbol_ne_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {α : ℂ} (hα : α ≠ 0) :
    ∃ σ : ℝ, 1 < σ ∧ mellinSymbol θ n α (σ : ℂ) ≠ 0 := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < 1 := by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
    nlinarith [Real.sin_sq_add_cos_sq θ]
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_gt : 1 < a := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt
  let num : ℝ → ℂ := fun u ↦
    (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
      Complex.exp (Complex.I * n * branch1Angle θ u)
  let c₀ : ℂ := (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * ((Real.pi / 2 + θ : ℝ) : ℂ))
  have hc₀_norm : ‖c₀‖ = 1 := by
    have hre : (Complex.I * (n : ℂ) * ((Real.pi / 2 + θ : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    dsimp only [c₀]
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, hre,
      Real.exp_zero]
  have hnum_at_a : num a = 2 * c₀ := by
    have hψa : scatterPsi θ a = Real.pi / 2 + θ := by
      rw [scatterPsi_apply]
      dsimp only [a]
      rw [inv_mul_cancel₀ hsin_pos.ne', Real.arcsin_one]
    have hβa : branch1Angle θ a = (Real.pi / 2 + θ) - Real.pi := by
      rw [branch1Angle_apply, hψa]; ring
    have hexpβ : Complex.exp (Complex.I * n * branch1Angle θ a) = c₀ := by
      rw [hβa, show Complex.I * (n : ℂ) * (((Real.pi / 2 + θ) - Real.pi : ℝ) : ℂ) =
          Complex.I * (n : ℂ) * ((Real.pi / 2 + θ : ℝ) : ℂ) + (n : ℂ) * (-(Real.pi * Complex.I)) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one, mul_comm]
    dsimp only [num]
    rw [hψa, hexpβ]
    change c₀ + c₀ = 2 * c₀
    ring
  have hnum_cont : Continuous num := by
    have hψ_cont : Continuous (scatterPsi θ) := by
      rw [scatterPsi_def]
      exact (Real.continuous_arcsin.comp (continuous_id.mul_const _)).add continuous_const
    have hβ_cont : Continuous (branch1Angle θ) := by
      rw [branch1Angle_def]
      exact continuous_const.sub hψ_cont
    dsimp only [num]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hψ_cont)))).add
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hβ_cont)))
  have hre_at_a : (c₀⁻¹ * num a).re = 2 := by
    rw [hnum_at_a, mul_comm (2 : ℂ) c₀, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mp (by linarith)), one_mul]
    norm_num
  have hcont_re : Continuous (fun u : ℝ ↦ (c₀⁻¹ * num u).re) :=
    Complex.continuous_re.comp (continuous_const.mul hnum_cont)
  have hev : ∀ᶠ u in 𝓝 a, 1 < (c₀⁻¹ * num u).re :=
    hcont_re.continuousAt.eventually (lt_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  set δ : ℝ := max ((1 + a) / 2) (a - ε / 2)
  have h1_lt_δ : 1 < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hδ_lt_a : δ < a := max_lt (by linarith) (by linarith)
  have hδ_pos : 0 < δ := zero_lt_one.trans h1_lt_δ
  have hre_gt : ∀ u ∈ Set.Ioo δ a, 1 ≤ (c₀⁻¹ * num u).re := fun u hu ↦ by
    have hdist : dist u a < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
      have h1 : a - ε / 2 ≤ u := (le_max_right _ _).trans hu.1.le
      linarith
    exact (hε hdist).le
  have hshift : Tendsto (fun σ : ℝ ↦ σ - 1) atTop atTop :=
    Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have h_rpow_zero : ∀ {r : ℝ}, 0 < r → r < 1 →
      Tendsto (fun σ : ℝ ↦ r ^ (σ - 1)) atTop (𝓝 0) := fun {r} hr₀ hr₁ ↦ by
    have heq : (fun σ : ℝ ↦ r ^ (σ - 1)) = fun σ : ℝ ↦ Real.exp ((σ - 1) * Real.log r) := by
      ext σ; rw [Real.rpow_def_of_pos hr₀]; ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (Real.log_neg hr₀ hr₁) hshift))
  have hratio : Tendsto (fun σ : ℝ ↦ (δ / a) ^ (σ - 1)) atTop (𝓝 0) :=
    h_rpow_zero (div_pos hδ_pos ha_pos) ((div_lt_one ha_pos).mpr hδ_lt_a)
  have h_inv_pow : Tendsto (fun σ : ℝ ↦ a ^ (-(σ - 1))) atTop (𝓝 0) := by
    have hinv_eq : (fun σ : ℝ ↦ a ^ (-(σ - 1))) = fun σ : ℝ ↦ (a⁻¹) ^ (σ - 1) := by
      ext σ; rw [Real.rpow_neg ha_pos.le, Real.inv_rpow ha_pos.le]
    rw [hinv_eq]
    exact h_rpow_zero (inv_pos.mpr ha_pos) (inv_lt_one_of_one_lt₀ ha_gt)
  set C₀ : ℝ := 2 * ∫ u in Set.Ioo 0 a, (Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2))⁻¹
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg zero_le_two
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        inv_nonneg.mpr (Real.sqrt_nonneg _))
  set δ' : ℝ := Real.sqrt (δ * a)
  have hδ_lt_δ' : δ < δ' := by
    rw [← Real.sqrt_sq hδ_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith)
  have hδ'_lt_a : δ' < a := by
    rw [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_lt_sqrt (mul_nonneg hδ_pos.le ha_pos.le) (by nlinarith)
  have hδ'_pos : 0 < δ' := hδ_pos.trans hδ_lt_δ'
  have hratio' : Tendsto (fun σ : ℝ ↦ (δ' / a) ^ (σ - 1)) atTop (𝓝 0) :=
    h_rpow_zero (div_pos hδ'_pos ha_pos) ((div_lt_one ha_pos).mpr hδ'_lt_a)
  have hpow_dom : ∀ᶠ σ : ℝ in atTop, σ - 1 ≤ (δ' / δ) ^ (σ - 1) := by
    have hbase : 1 < δ' / δ := (one_lt_div hδ_pos).mpr hδ_lt_δ'
    have hlog_pos : 0 < Real.log (δ' / δ) := Real.log_pos hbase
    have hlog2_pos : 0 < Real.log (δ' / δ) ^ 2 := sq_pos_of_pos hlog_pos
    filter_upwards [eventually_ge_atTop (1 + 4 / Real.log (δ' / δ) ^ 2)] with σ hσ
    set c : ℝ := Real.log (δ' / δ)
    set x : ℝ := σ - 1
    have hx_ge : 4 / c ^ 2 ≤ x := by dsimp only [x, c]; linarith
    have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx_ge
    have hcx2 : 4 * x ≤ (c * x) ^ 2 := by
      calc 4 * x = c ^ 2 * (4 / c ^ 2) * x := by field_simp [hlog_pos.ne']
        _ ≤ c ^ 2 * x * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_ge hlog2_pos.le) hx_nonneg
        _ = (c * x) ^ 2 := by ring
    set y : ℝ := c * x / 2
    have hy_nonneg : 0 ≤ y := by dsimp only [y]; positivity
    have hy2 : x ≤ y ^ 2 := by
      have h1 : (c * x) ^ 2 = 4 * y ^ 2 := by dsimp only [y]; ring
      linarith
    set E : ℝ := Real.exp y
    have hE_nonneg : 0 ≤ E := Real.exp_nonneg y
    have hexp1 : y + 1 ≤ E := Real.add_one_le_exp y
    have hexp_sq : Real.exp (c * x) = E ^ 2 := by
      dsimp only [E, y]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [Real.rpow_def_of_pos (by positivity)]
    change x ≤ Real.exp (c * x)
    rw [hexp_sq]
    nlinarith
  have hsmall : ∀ᶠ σ : ℝ in atTop,
      ‖α‖⁻¹ * a ^ (-(σ - 1)) + (C₀ / δ) * (δ' / a) ^ (σ - 1) + (δ / a) ^ (σ - 1) < 1 := by
    have ht : Tendsto (fun σ : ℝ ↦
        ‖α‖⁻¹ * a ^ (-(σ - 1)) + (C₀ / δ) * (δ' / a) ^ (σ - 1) + (δ / a) ^ (σ - 1))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul h_inv_pow).add
        (tendsto_const_nhds.mul hratio')).add hratio
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp (hsmall.and hpow_dom)
  set σ : ℝ := max σ₀ 2
  have hσ_gt_one : 1 < σ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hσ_ge_two : 2 ≤ σ := le_max_right _ _
  have hσ_pos : 0 < σ - 1 := sub_pos.mpr hσ_gt_one
  obtain ⟨hσ_le, hσ_pow⟩ := hσ₀ σ (le_max_left _ _)
  refine ⟨σ, hσ_gt_one, fun hzero ↦ ?_⟩
  have hconv := mellinConvergent_vLineKernel hθ₀ hθ₁ n (s := (σ : ℂ)) (by simpa using hσ_gt_one)
  have hsym_eq : (c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹) =
      -(c₀⁻¹ * mellin (vLineKernel θ n) ((σ : ℂ) - 1)) := by
    have h1 : α * mellin (vLineKernel θ n) ((σ : ℂ) - 1) = -(((σ : ℂ) - 1)⁻¹) := by
      have h0 := hzero
      rw [mellinSymbol_apply] at h0
      linear_combination h0
    calc (c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)
        = -(c₀⁻¹ * α⁻¹ * (-(((σ : ℂ) - 1)⁻¹))) := by ring
      _ = -(c₀⁻¹ * α⁻¹ * (α * mellin (vLineKernel θ n) ((σ : ℂ) - 1))) := by rw [h1]
      _ = -(c₀⁻¹ * ((α⁻¹ * α) * mellin (vLineKernel θ n) ((σ : ℂ) - 1))) := by ring
      _ = -(c₀⁻¹ * mellin (vLineKernel θ n) ((σ : ℂ) - 1)) := by
          rw [inv_mul_cancel₀ hα, one_mul]
  let g : ℝ → ℂ := fun u ↦ c₀⁻¹ * (((u : ℂ) ^ (((σ : ℂ) - 1) - 1)) * vLineKernel θ n u)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hm : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (((σ : ℂ) - 1) - 1) * vLineKernel θ n u)
        (Set.Ioi 0) := hconv
    exact hm.const_mul c₀⁻¹
  have hg_eq : c₀⁻¹ * mellin (vLineKernel θ n) ((σ : ℂ) - 1) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [mellin, ← MeasureTheory.integral_const_mul]
    rfl
  have hdisj1 : Disjoint (Set.Ioc 0 δ) (Set.Ioi δ) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ioi.mp hy]
  have hunion1 : Set.Ioc 0 δ ∪ Set.Ioi δ = Set.Ioi 0 := by
    ext u; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact hδ_pos.trans h
    · intro hu
      rcases le_or_gt u δ with hle | hgt
      · exact Or.inl ⟨hu, hle⟩
      · exact Or.inr hgt
  have hdisj2 : Disjoint (Set.Ioo δ a) (Set.Ici a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ici.mp hy]
  have hunion2 : Set.Ioo δ a ∪ Set.Ici a = Set.Ioi δ := by
    ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact hδ_lt_a.trans_le h
    · intro hu
      rcases lt_or_ge u a with hlt | hge
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr hge
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 δ) := hg_int.mono_set Set.Ioc_subset_Ioi_self
  have hg_Ioi_δ : IntegrableOn g (Set.Ioi δ) :=
    hg_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)
  have hg_Ioo : IntegrableOn g (Set.Ioo δ a) := hg_Ioi_δ.mono_set Set.Ioo_subset_Ioi_self
  have hg_Ici : IntegrableOn g (Set.Ici a) :=
    hg_Ioi_δ.mono_set (Set.Ici_subset_Ioi.mpr hδ_lt_a)
  have hint_Ici : (∫ u in Set.Ici a, g u) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      dsimp only [g]
      rw [vLineKernel_eq_zero_of_ge hθ₀ hθ₁ n (Set.mem_Ici.mp hu), mul_zero, mul_zero]
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), g u) =
      (∫ u in Set.Ioc 0 δ, g u) + (∫ u in Set.Ioo δ a, g u) := by
    rw [← hunion1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi hg_Ioc hg_Ioi_δ,
      ← hunion2, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ici hg_Ioo hg_Ici,
      hint_Ici, add_zero]
  have hre_Ioo : (a ^ (σ - 1) - δ ^ (σ - 1)) / (σ - 1) ≤
      (∫ u in Set.Ioo δ a, g u).re := by
    have hre_int := Complex.reCLM.integral_comp_comm hg_Ioo
    change (∫ u in Set.Ioo δ a, (g u).re) = (∫ u in Set.Ioo δ a, g u).re at hre_int
    rw [← hre_int]
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (σ - 2)) (Set.Ioo δ a) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := δ) (b := a) (r := σ - 2)
        (by linarith)).1).mono_set Set.Ioo_subset_Ioc_self
    have hval_pow : (∫ u in Set.Ioo δ a, u ^ (σ - 2)) =
        (a ^ (σ - 1) - δ ^ (σ - 1)) / (σ - 1) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hδ_lt_a.le,
        integral_rpow (Or.inl (by linarith))]
      have hexp : σ - 2 + 1 = σ - 1 := by ring
      rw [hexp]
    rw [← hval_pow]
    refine MeasureTheory.setIntegral_mono_on hpow_int (Complex.reCLM.integrable_comp hg_Ioo)
      measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := hδ_pos.trans hu.1
    have h1_lt_u : 1 < u := h1_lt_δ.trans hu.1
    have hcpow : (u : ℂ) ^ (((σ : ℂ) - 1) - 1) = ((u ^ (σ - 2) : ℝ) : ℂ) := by
      rw [show ((σ : ℂ) - 1) - 1 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hu_pos.le]
    have hk_val : vLineKernel θ n u =
        num u / ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
      rw [vLineKernel_apply]
      split_ifs with h1 h2
      · exfalso; linarith [h1.2]
      · rfl
      · exfalso; exact h2 ⟨h1_lt_u, hu.2⟩
    have hlt1 : u * Real.sin θ < 1 := calc
      u * Real.sin θ < a * Real.sin θ := mul_lt_mul_of_pos_right hu.2 hsin_pos
      _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
    have hq_pos : 0 < Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu_pos.le hsin_pos.le
      nlinarith
    have hq_le_one : Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt 1 := by
            refine Real.sqrt_le_sqrt ?_
            have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu_pos.le hsin_pos.le
            nlinarith
        _ = 1 := Real.sqrt_one
    have hgu_eq : g u = ((u ^ (σ - 2) / Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ) *
        (c₀⁻¹ * num u) := by
      dsimp only [g]
      rw [hcpow, hk_val, Complex.ofReal_div]
      ring
    rw [hgu_eq, Complex.re_ofReal_mul]
    have hcoeff_ge : u ^ (σ - 2) ≤ u ^ (σ - 2) / Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) :=
      le_div_self (Real.rpow_nonneg hu_pos.le _) hq_pos hq_le_one
    calc u ^ (σ - 2) = u ^ (σ - 2) * 1 := (mul_one _).symm
      _ ≤ (u ^ (σ - 2) / Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)) * (c₀⁻¹ * num u).re :=
          mul_le_mul hcoeff_ge (hre_gt u hu) zero_le_one
            (div_nonneg (Real.rpow_nonneg hu_pos.le _) hq_pos.le)
  have hnorm_Ioc : ‖∫ u in Set.Ioc 0 δ, g u‖ ≤ (C₀ / δ) * δ ^ (σ - 1) := by
    have hsub : Set.Ioc 0 δ ⊆ Set.Ioo 0 a := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hδ_lt_a⟩
    have hint_dom : IntegrableOn (fun u : ℝ ↦ 2 * (Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2))⁻¹)
        (Set.Ioo 0 a) :=
      (integrableOn_inv_sqrt_one_sub_sq_sin hθ₀ hθ₁).const_mul 2
    have hk_int : IntegrableOn (fun u : ℝ ↦ ‖vLineKernel θ n u‖) (Set.Ioc 0 δ) := by
      refine (hint_dom.mono_set hsub).mono'
        ((measurable_vLineKernel θ n).norm.aestronglyMeasurable.mono_set Set.Ioc_subset_Ioi_self)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hk := norm_vLineKernel_le hθ₀ hθ₁ n hu.1 (hu.2.trans_lt hδ_lt_a)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      rw [div_eq_mul_inv] at hk
      exact hk
    have hk_bound : (∫ u in Set.Ioc 0 δ, ‖vLineKernel θ n u‖) ≤ C₀ := by
      calc (∫ u in Set.Ioc 0 δ, ‖vLineKernel θ n u‖)
          ≤ ∫ u in Set.Ioc 0 δ, 2 * (Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2))⁻¹ := by
            refine MeasureTheory.setIntegral_mono_on hk_int (hint_dom.mono_set hsub)
              measurableSet_Ioc fun u hu ↦ ?_
            have hk := norm_vLineKernel_le hθ₀ hθ₁ n hu.1 (hu.2.trans_lt hδ_lt_a)
            rwa [div_eq_mul_inv] at hk
        _ ≤ ∫ u in Set.Ioo 0 a, 2 * (Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2))⁻¹ :=
            MeasureTheory.setIntegral_mono_set hint_dom
              (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg zero_le_two (inv_nonneg.mpr (Real.sqrt_nonneg _)))
              (Filter.Eventually.of_forall hsub)
        _ = C₀ := MeasureTheory.integral_const_mul _ _
    have h1 : ‖∫ u in Set.Ioc 0 δ, g u‖ ≤
        ∫ u in Set.Ioc 0 δ, δ ^ (σ - 2) * ‖vLineKernel θ n u‖ := by
      refine MeasureTheory.norm_integral_le_of_norm_le (hk_int.const_mul (δ ^ (σ - 2))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      have hcpow_norm : ‖(u : ℂ) ^ (((σ : ℂ) - 1) - 1)‖ = u ^ (σ - 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        congr 1; simp; ring
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_inv, hc₀_norm, inv_one, one_mul, hcpow_norm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hu_pos.le hu.2 (sub_nonneg.mpr hσ_ge_two)) (norm_nonneg _)
    calc ‖∫ u in Set.Ioc 0 δ, g u‖
        ≤ ∫ u in Set.Ioc 0 δ, δ ^ (σ - 2) * ‖vLineKernel θ n u‖ := h1
      _ = δ ^ (σ - 2) * ∫ u in Set.Ioc 0 δ, ‖vLineKernel θ n u‖ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ δ ^ (σ - 2) * C₀ :=
          mul_le_mul_of_nonneg_left hk_bound (Real.rpow_nonneg hδ_pos.le _)
      _ = (C₀ / δ) * δ ^ (σ - 1) := by
          have hrp : δ ^ (σ - 1) = δ ^ (σ - 2) * δ := by
            have hexp : σ - 1 = (σ - 2) + 1 := by ring
            rw [hexp, Real.rpow_add_one hδ_pos.ne']
          rw [hrp]; field_simp [hδ_pos.ne']
  have hre_lhs : -(‖α‖⁻¹ * (σ - 1)⁻¹) ≤ ((c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)).re := by
    have hnorm_lhs : ‖(c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)‖ = ‖α‖⁻¹ * (σ - 1)⁻¹ := by
      have hs1 : (((σ : ℂ) - 1)⁻¹) = (((σ - 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [norm_mul, norm_mul, norm_inv, hc₀_norm, inv_one, one_mul, norm_inv, hs1,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
    have hneg_le : -‖(c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)‖ ≤
        ((c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans
        (neg_abs_le ((c₀⁻¹ * α⁻¹) * (((σ : ℂ) - 1)⁻¹)).re)
    rw [hnorm_lhs] at hneg_le
    exact hneg_le
  have hre_rhs : -(c₀⁻¹ * mellin (vLineKernel θ n) ((σ : ℂ) - 1)).re ≤
      (C₀ / δ) * δ ^ (σ - 1) - (a ^ (σ - 1) - δ ^ (σ - 1)) / (σ - 1) := by
    rw [hg_eq, hsplit, Complex.add_re]
    have hre1 : -((∫ u in Set.Ioc 0 δ, g u).re) ≤ (C₀ / δ) * δ ^ (σ - 1) :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnorm_Ioc)
    linarith
  have hcomb : -(‖α‖⁻¹ * (σ - 1)⁻¹) ≤
      (C₀ / δ) * δ ^ (σ - 1) - (a ^ (σ - 1) - δ ^ (σ - 1)) / (σ - 1) := by
    have hre_eq := congrArg Complex.re hsym_eq
    simp only [Complex.neg_re] at hre_eq
    linarith
  have ha_pow_pos : 0 < a ^ (σ - 1) := Real.rpow_pos_of_pos ha_pos _
  have ha_inv_eq : (a ^ (σ - 1))⁻¹ = a ^ (-(σ - 1)) := (Real.rpow_neg ha_pos.le _).symm
  have hmul_ineq : -(‖α‖⁻¹ * a ^ (-(σ - 1))) ≤
      (C₀ / δ) * (σ - 1) * (δ / a) ^ (σ - 1) + (δ / a) ^ (σ - 1) - 1 := by
    have hpos_scale : 0 < (σ - 1) * (a ^ (σ - 1))⁻¹ := mul_pos hσ_pos (inv_pos.mpr ha_pow_pos)
    have hscaled := mul_le_mul_of_nonneg_left hcomb hpos_scale.le
    have hlhs_s : (σ - 1) * (a ^ (σ - 1))⁻¹ * -(‖α‖⁻¹ * (σ - 1)⁻¹) =
        -(‖α‖⁻¹ * a ^ (-(σ - 1))) := by
      rw [← ha_inv_eq]; field_simp [hσ_pos.ne']
    have hrhs_s : (σ - 1) * (a ^ (σ - 1))⁻¹ *
        ((C₀ / δ) * δ ^ (σ - 1) - (a ^ (σ - 1) - δ ^ (σ - 1)) / (σ - 1)) =
        (C₀ / δ) * (σ - 1) * (δ / a) ^ (σ - 1) + (δ / a) ^ (σ - 1) - 1 := by
      rw [Real.div_rpow hδ_pos.le ha_pos.le, div_eq_mul_inv (δ ^ (σ - 1))]
      field_simp [hσ_pos.ne', ha_pow_pos.ne']
      ring
    linarith
  have hprod_pow : (σ - 1) * (δ / a) ^ (σ - 1) ≤ (δ' / a) ^ (σ - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ_pow
      (Real.rpow_nonneg (div_nonneg hδ_pos.le ha_pos.le) (σ - 1))
    refine h1.trans_eq ?_
    rw [← Real.mul_rpow (div_nonneg hδ'_pos.le hδ_pos.le) (div_nonneg hδ_pos.le ha_pos.le)]
    congr 1
    field_simp [hδ_pos.ne']
  have hfinal : 1 ≤ ‖α‖⁻¹ * a ^ (-(σ - 1)) + (C₀ / δ) * (δ' / a) ^ (σ - 1) + (δ / a) ^ (σ - 1) := by
    have h1 : (C₀ / δ) * (σ - 1) * (δ / a) ^ (σ - 1) ≤ (C₀ / δ) * (δ' / a) ^ (σ - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_pow (div_nonneg hC₀_nn hδ_pos.le)
    linarith
  linarith

/-- **Injectivity of `mellinSymbol` multiplication on compactly supported radial profiles**:
if $\theta \in (0, \pi/2)$, $n \in \mathbb{Z}$, $\alpha \neq 0$, $u : \mathbb{R} \to \mathbb{C}$ is
continuous and vanishes on $[R, \infty)$ ($R > 0$), and
`mellinSymbol θ n α s * mellin u s = 0` for all $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$, then $u(r) = 0$ for all $r \ge 0$. -/
theorem eq_zero_of_mellinSymbol_mul_mellin_eq_zero {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {α : ℂ} (hα : α ≠ 0) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    (hmul : ∀ s : ℂ, 1 < s.re → mellinSymbol θ n α s * mellin u s = 0) :
    ∀ r : ℝ, 0 ≤ r → u r = 0 := by
  have han_sym : AnalyticOnNhd ℂ (mellinSymbol θ n α) {s : ℂ | 1 < s.re} :=
    analyticOnNhd_mellinSymbol hθ₀ hθ₁ n α
  have han_u : AnalyticOnNhd ℂ (mellin u) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hs_re : 1 < s.re := hs
    have hbigO_top : u =O[atTop] (fun r : ℝ ↦ r ^ (-(s.re + 1))) := by
      refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop R] with r hr
      simp [hu_supp r hr]
    have hbigO_bot : u =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ (-(0 : ℝ))) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
      refine Asymptotics.IsBigO.of_bound (max C 0) ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
      exact (hC r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
    have han_strip : AnalyticOnNhd ℂ (mellin u)
        (Complex.HadamardThreeLines.verticalStrip 0 (s.re + 1)) :=
      MeasureTheory.analyticOnNhd_mellin_verticalStrip
        (hu_cont.locallyIntegrable.locallyIntegrableOn _) hbigO_top hbigO_bot
    exact han_strip s ⟨by linarith, by linarith⟩
  obtain ⟨σ₀, hσ₀_gt, hσ₀_ne⟩ := exists_mellinSymbol_ne_zero hθ₀ hθ₁ n hα
  have hopen_hp : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre_hp : IsPreconnected {s : ℂ | 1 < s.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have hσ₀_mem : (σ₀ : ℂ) ∈ {s : ℂ | 1 < s.re} := by simpa using hσ₀_gt
  have hne_nhd : ∀ᶠ s in 𝓝 (σ₀ : ℂ), mellinSymbol θ n α s ≠ 0 :=
    ((han_sym (σ₀ : ℂ) hσ₀_mem).continuousAt.ne_iff_eventually_ne continuousAt_const).mp hσ₀_ne
  have heq_nhd : mellin u =ᶠ[𝓝 (σ₀ : ℂ)] 0 := by
    filter_upwards [hne_nhd, hopen_hp.mem_nhds hσ₀_mem] with s hs_ne hs_mem
    exact (mul_eq_zero.mp (hmul s hs_mem)).resolve_left hs_ne
  have hm_zero : EqOn (mellin u) 0 {s : ℂ | 1 < s.re} :=
    han_u.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hpre_hp hσ₀_mem
      (heq_nhd.filter_mono nhdsWithin_le_nhds).frequently
  have hconv_u : MellinConvergent u (2 : ℝ) := by
    have hbigO_top : u =O[atTop] (fun r : ℝ ↦ r ^ (-(3 : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop R] with r hr
      simp [hu_supp r hr]
    have hbigO_bot : u =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ (-(0 : ℝ))) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
      refine Asymptotics.IsBigO.of_bound (max C 0) ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
      exact (hC r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
    exact mellinConvergent_of_isBigO_rpow (hu_cont.locallyIntegrable.locallyIntegrableOn _)
      hbigO_top (by norm_num) hbigO_bot (by norm_num)
  have hconv_zero : MellinConvergent (0 : ℝ → ℂ) (2 : ℝ) := by
    simp [MellinConvergent, IntegrableOn]
  have heq_Ioi : EqOn u 0 (Set.Ioi 0) :=
    MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hconv_u hconv_zero
      hu_cont.continuousOn continuousOn_const fun y ↦ by
        have hmem : ((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ {s : ℂ | 1 < s.re} := by simp
        have h1 := hm_zero hmem
        simp only [Pi.zero_apply] at h1 ⊢
        rw [h1]
        simp [mellin]
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hlim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
      hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (heq_Ioi hx).symm)
    exact tendsto_nhds_unique hlim hlim0
  · exact heq_Ioi hr_pos

end MellinSymbols

end Papers.arxiv_2502_05128
