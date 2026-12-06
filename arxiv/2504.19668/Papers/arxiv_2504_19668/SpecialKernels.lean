module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_19668.Kernels
public import Papers.arxiv_2504_19668.Voronovskaja

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mellin–Fejér and Mellin–Jackson Kernels and Source Discrepancy Witnesses

This module formalizes Subsections 4.2 and 4.3 of Satyaranjan Pradhan and Madan Mohan Soren,
*"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"*
(`arXiv:2504.19668v1`, Section 4), together with compiling counterexamples, non-vacuity
instantiations, and formula discrepancy witnesses for `README.md#formalization-notes`:

1. **Mellin–Fejér kernel (Subsection 4.2)**: `mellinFejerKernel`, discrete moments up to order `2`
   (`hasFiniteDiscreteMoment_mellinFejerKernel_zero`), strict positivity on `[1, e]` for
   `0 < β < 2 * π` (`kernelIccInf_mellinFejerKernel_pos`), and uniform weighted convergence
   (`tendsto_weightedNorm_maxProdKantorovich_mellinFejerKernel`).
2. **Mellin–Jackson kernel (Subsection 4.3)**: `mellinJacksonNormInv`, `mellinJacksonKernel`,
   unit Mellin Haar integral (`integral_mellinJacksonKernel_div`), discrete moments up to order
   `2 * n` (`hasFiniteDiscreteMoment_mellinJacksonKernel_zero`), strict positivity on `[1, e]`
   (`kernelIccInf_mellinJacksonKernel_pos`), and uniform weighted convergence and rate bounds
   (`tendsto_weightedNorm_maxProdKantorovich_mellinJacksonKernel`,
   `weightedNorm_maxProdKantorovich_mellinJacksonKernel_sub_le`).
3. **Theorem 3.4 non-vacuity instantiations**: `voronovskaja_maxProdKantorovich_upper` and
   `voronovskaja_linearKantorovich` instantiated on `mellinBSpline 3` and `testFuncTwo`.
4. **Compiling counterexamples for `README.md#formalization-notes`**:
   - Lemma 2.5(1) (omitted left-boundary condition `⌈m * log a⌉ ≤ ⌊m * log z⌋`):
     `errata_lemma25_boundary_counterexample`.
   - Theorem 3.1 (`1 / ζ_ϰ^2` vs `1 / ζ_ϰ` when `ζ_ϰ > 1`):
     `errata_theorem31_inv_zeta_sq_counterexample`.
   - Theorem 3.4 (omitted `l = 0` term and additive splitting of the nonlinear supremum):
     `errata_theorem34_voronovskaja_counterexample` and
     `errata_theorem34_voronovskaja_strict_counterexample` (satisfying `(ϰ₁)`, `(ϰ₂)`, `(ϰ₃)`,
     `h > 0`, and `θ¹ h ∈ 𝓥^w_+(ℝ₊)`).
   - Subsection 4.1 (`n + 1` exponent in `B_n(z)` and `B_3(z)` in `z` with knots `1, 2`):
     `errata_printedMellinBSplineFormula_not_compactSupport`,
     `errata_printedB3Kernel_infimum_neg`.
   - Subsection 4.2 (`sinc(β * π * log z)` vanishing on `[1, e]`):
     `errata_printedMellinFejerKernel_infimum_zero`.
   - Subsection 4.3 (`dz` instead of `dz / z` in `C_{β,n}^{-1}`):
     `errata_printedMellinJacksonNorm_not_integrableOn`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### 1. Mellin–Fejér Kernel (Subsection 4.2) -/

/-- Canonical generalized Mellin–Fejér kernel
$F_\beta^t(z) = \frac{\beta}{2\pi} z^{-t} \mathrm{sinc}\!\left(\frac{\beta \log z}{2\pi}\right)^2$.
-/
@[nolint defsWithUnderscore]
noncomputable def mellinFejerKernel (β t : ℝ) (z : ℝ) : ℝ :=
  (β / (2 * Real.pi)) * z ^ (-t) * normalizedSinc (β * Real.log z / (2 * Real.pi)) ^ 2

theorem mellinFejerKernel_def (β t z : ℝ) :
    mellinFejerKernel β t z =
      (β / (2 * Real.pi)) * z ^ (-t) * normalizedSinc (β * Real.log z / (2 * Real.pi)) ^ 2 := by
  rfl

/-- Specialization of `mellinFejerKernel` at `t = 0`. -/
theorem mellinFejerKernel_zero_t (β z : ℝ) :
    mellinFejerKernel β 0 z =
      (β / (2 * Real.pi)) * normalizedSinc (β * Real.log z / (2 * Real.pi)) ^ 2 := by
  simp [mellinFejerKernel]

/-- `mellinFejerKernel β t` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_mellinFejerKernel (β t : ℝ) : Measurable (mellinFejerKernel β t) := by
  unfold mellinFejerKernel; fun_prop

/-- `mellinFejerKernel β t` is continuous on `(0, ∞)`. -/
theorem continuousOn_mellinFejerKernel (β t : ℝ) :
    ContinuousOn (mellinFejerKernel β t) (Ioi 0) := by
  unfold mellinFejerKernel
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne'
  have hrpow : ContinuousOn (fun z : ℝ ↦ z ^ (-t)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hz ↦ Or.inl (mem_Ioi.mp hz).ne'
  exact (continuousOn_const.mul hrpow).mul
    ((continuous_normalizedSinc.comp_continuousOn
      ((continuousOn_const.mul hlog).div_const _)).pow 2)

/-- Nonnegativity of `mellinFejerKernel β 0` on `ℝ` for `0 ≤ β`. -/
theorem mellinFejerKernel_zero_nonneg {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    0 ≤ mellinFejerKernel β 0 z := by rw [mellinFejerKernel_zero_t]; positivity

/-- Boundedness below of `mellinFejerKernel β 0 '' Icc 1 (Real.exp 1)` for `0 ≤ β`. -/
theorem bddBelow_mellinFejerKernel_zero_Icc {β : ℝ} (hβ : 0 ≤ β) :
    BddBelow (mellinFejerKernel β 0 '' Icc 1 (Real.exp 1)) :=
  ⟨0, forall_mem_image.mpr fun z _ ↦ mellinFejerKernel_zero_nonneg hβ z⟩

/-- Explicit discrete moment bound of order `κ ∈ [0, 2]` for `mellinFejerKernel β 0` (`β > 0`). -/
theorem abs_mellinFejerKernel_zero_mul_rpow_le {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s)
    (j : ℤ) {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₂ : κ ≤ 2) :
    |mellinFejerKernel β 0 (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤
      (β / (2 * Real.pi)) * (2 * Real.pi / β) ^ κ := by
  let a : ℝ := 2 * Real.pi / β
  let x : ℝ := (j : ℝ) - Real.log s
  have harg : β * Real.log (Real.exp (-j) * s) / (2 * Real.pi) = -(x / a) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]
    dsimp [x, a]; field_simp [hβ.ne', Real.pi_ne_zero]; ring
  rw [abs_of_nonneg (mellinFejerKernel_zero_nonneg hβ.le _), mellinFejerKernel_zero_t, harg,
    normalizedSinc_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (normalizedSinc_even_pow_mul_rpow_le (by positivity) (m := 1) le_rfl x hκ₀
      (by norm_num; linarith))
    (by positivity)

/-- Kernel condition `(ϰ₁)` of order `κ ∈ [0, 2]` for `mellinFejerKernel β 0` (`β > 0`). -/
theorem hasFiniteDiscreteMoment_mellinFejerKernel_zero {β : ℝ} (hβ : 0 < β) {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ₂ : κ ≤ 2) :
    HasFiniteDiscreteMoment (mellinFejerKernel β 0) κ :=
  ⟨(β / (2 * Real.pi)) * (2 * Real.pi / β) ^ κ,
    fun _ hs j ↦ abs_mellinFejerKernel_zero_mul_rpow_le hβ hs j hκ₀ hκ₂⟩

/-- Kernel condition `(ϰ₂)` (`0 < kernelIccInf (mellinFejerKernel β 0)`) whenever
`0 < β < 2 * π`. -/
theorem kernelIccInf_mellinFejerKernel_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 2 * Real.pi) :
    0 < kernelIccInf (mellinFejerKernel β 0) :=
  sInf_Icc_one_exp_one_pos (continuousOn_mellinFejerKernel β 0) fun z _ h0 h1 ↦ by
    have habs : |β * Real.log z / (2 * Real.pi)| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hβ₀.le h1)
        (by positivity)).trans_lt ((div_lt_one (by positivity)).mpr hβ₁)
    have hsinc := normalizedSinc_pos_of_abs_lt_one habs
    rw [mellinFejerKernel_zero_t]; positivity

/-- **Theorem 3.2 applied to the Mellin–Fejér kernel** (`0 < β < 2 * π`, `t = 0`). -/
theorem tendsto_weightedNorm_maxProdKantorovich_mellinFejerKernel {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 2 * Real.pi) {h : ℝ → ℝ} (hh : IsWeightedLogUnifContNonneg h) :
    Tendsto (fun m : ℝ ↦
        weightedNorm (fun z : ℝ ↦ maxProdKantorovich (mellinFejerKernel β 0) h m z - h z))
      atTop (𝓝 0) :=
  tendsto_weightedNorm_maxProdKantorovich
    (fun u _ ↦ mellinFejerKernel_zero_nonneg hβ₀.le u)
    (bddBelow_mellinFejerKernel_zero_Icc hβ₀.le)
    (kernelIccInf_mellinFejerKernel_pos hβ₀ hβ₁)
    (hasFiniteDiscreteMoment_mellinFejerKernel_zero hβ₀ le_rfl zero_le_two)
    (hasFiniteDiscreteMoment_mellinFejerKernel_zero hβ₀ zero_le_two le_rfl)
    hh

/-! ### 2. Mellin–Jackson Kernel (Subsection 4.3) -/

/-- Inverse normalization constant $C_{\beta, n}^{-1}$ of the canonical Mellin–Jackson kernel with
respect to the multiplicative Haar measure $\mathrm{d}z / z$ on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def mellinJacksonNormInv (β : ℝ) (n : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ),
    normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) / z

theorem mellinJacksonNormInv_def (β : ℝ) (n : ℕ) :
    mellinJacksonNormInv β n =
      ∫ z in Ioi (0 : ℝ),
        normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) / z := by rfl

private lemma integrable_normalizedSinc_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun u : ℝ ↦ normalizedSinc (u / a) ^ (2 * n)) := by
  have hmaj_int : Integrable (fun u : ℝ ↦ 2 * (1 + (u / a) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div ha.ne').const_mul 2
  have hcont : Continuous (fun u : ℝ ↦ normalizedSinc (u / a) ^ (2 * n)) := by fun_prop
  refine hmaj_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have hnn : 0 ≤ normalizedSinc (u / a) ^ (2 * n) := Even.pow_nonneg (even_two_mul n) _
  rw [Real.norm_of_nonneg hnn]
  rcases le_or_gt |u / a| 1 with hle | hgt
  · have hsq : (u / a) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u / a)]
    have hpow : normalizedSinc (u / a) ^ (2 * n) ≤ 1 := by
      rw [← abs_of_nonneg hnn, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_normalizedSinc_le_one _)
    exact hpow.trans (by rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith)
  · have hne : u / a ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
    have hsinc : |normalizedSinc (u / a)| ≤ |u / a|⁻¹ := by
      calc
        |normalizedSinc (u / a)| ≤ 1 / (Real.pi * |u / a|) :=
          abs_normalizedSinc_le_inv_pi_mul_abs hne
        _ ≤ 1 / (1 * |u / a|) := by gcongr; linarith [Real.two_le_pi]
        _ = |u / a|⁻¹ := by rw [one_mul, one_div]
    have hpow2 : |normalizedSinc (u / a)| ^ (2 * n) ≤ |normalizedSinc (u / a)| ^ 2 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ 2 * n)
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_normalizedSinc_le_one _))
    have hsq_gt : 1 < (u / a) ^ 2 := by rw [← sq_abs]; nlinarith
    calc
      normalizedSinc (u / a) ^ (2 * n) = |normalizedSinc (u / a)| ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg hnn]
      _ ≤ |normalizedSinc (u / a)| ^ 2 := hpow2
      _ ≤ (|u / a|⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsinc 2
      _ = ((u / a) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      _ ≤ 2 * (1 + (u / a) ^ 2)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Integrability of the Mellin–Jackson Haar normalization integrand on `(0, ∞)` for `β > 0` and
`n ≥ 1`. -/
theorem integrableOn_mellinJacksonNormInv {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn
      (fun z : ℝ ↦ normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) / z)
      (Ioi 0) := by
  have ha : 0 < 2 * β * Real.pi * (n : ℝ) := by positivity
  exact IntegrableOn.congr_fun
    ((integrableOn_comp_log_Ioi_zero
      (fun u : ℝ ↦ normalizedSinc (u / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n))).mpr
      (integrable_normalizedSinc_pow ha hn))
    (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Strict positivity `0 < mellinJacksonNormInv β n` for `β > 0` and `n ≥ 1`. -/
theorem mellinJacksonNormInv_pos {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    0 < mellinJacksonNormInv β n := by
  let a : ℝ := 2 * β * Real.pi * (n : ℝ)
  have ha : 0 < a := by positivity
  let g : ℝ → ℝ := fun u ↦ normalizedSinc (u / a) ^ (2 * n)
  have heq : mellinJacksonNormInv β n = ∫ u : ℝ, g u := by
    rw [mellinJacksonNormInv_def, ← integral_comp_log_Ioi_zero g]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [g, a]; ring
  rw [heq]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop)
    (integrable_normalizedSinc_pow ha hn) (fun _ ↦ Even.pow_nonneg (even_two_mul n) _) (by simp [g])

/-- Canonical Mellin–Jackson kernel
$J_{\beta, n}^t(z) = C_{\beta, n} z^{-t}
  \mathrm{sinc}\!\left(\frac{\log z}{2 \beta \pi n}\right)^{2n}$. -/
@[nolint defsWithUnderscore]
noncomputable def mellinJacksonKernel (β t : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (mellinJacksonNormInv β n)⁻¹ * z ^ (-t) *
    normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n)

theorem mellinJacksonKernel_def (β t : ℝ) (n : ℕ) (z : ℝ) :
    mellinJacksonKernel β t n z =
      (mellinJacksonNormInv β n)⁻¹ * z ^ (-t) *
        normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) := by rfl

/-- Specialization of `mellinJacksonKernel` at `t = 0`. -/
theorem mellinJacksonKernel_zero_t (β : ℝ) (n : ℕ) (z : ℝ) :
    mellinJacksonKernel β 0 n z =
      (mellinJacksonNormInv β n)⁻¹ *
        normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) := by
  simp [mellinJacksonKernel]

/-- `mellinJacksonKernel β t n` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_mellinJacksonKernel (β t : ℝ) (n : ℕ) :
    Measurable (mellinJacksonKernel β t n) := by unfold mellinJacksonKernel; fun_prop

/-- `mellinJacksonKernel β t n` is continuous on `(0, ∞)`. -/
theorem continuousOn_mellinJacksonKernel (β t : ℝ) (n : ℕ) :
    ContinuousOn (mellinJacksonKernel β t n) (Ioi 0) := by
  unfold mellinJacksonKernel
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne'
  have hrpow : ContinuousOn (fun z : ℝ ↦ z ^ (-t)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hz ↦ Or.inl (mem_Ioi.mp hz).ne'
  exact (continuousOn_const.mul hrpow).mul
    ((continuous_normalizedSinc.comp_continuousOn (hlog.div_const _)).pow (2 * n))

/-- Nonnegativity of `mellinJacksonKernel β 0 n` on `ℝ` for `β > 0` and `n ≥ 1`. -/
theorem mellinJacksonKernel_zero_nonneg {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    0 ≤ mellinJacksonKernel β 0 n z := by
  rw [mellinJacksonKernel_zero_t]
  exact mul_nonneg (inv_nonneg.mpr (mellinJacksonNormInv_pos hβ hn).le)
    (Even.pow_nonneg (even_two_mul n) _)

/-- Boundedness below of `mellinJacksonKernel β 0 n '' Icc 1 (Real.exp 1)` for `β > 0` and
`n ≥ 1`. -/
theorem bddBelow_mellinJacksonKernel_zero_Icc {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    BddBelow (mellinJacksonKernel β 0 n '' Icc 1 (Real.exp 1)) :=
  ⟨0, forall_mem_image.mpr fun z _ ↦ mellinJacksonKernel_zero_nonneg hβ hn z⟩

/-- Unit Mellin Haar integral `(∫ z in Ioi 0, mellinJacksonKernel β 0 n z / z) = 1` for `β > 0`
and `n ≥ 1`. -/
theorem integral_mellinJacksonKernel_div {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    (∫ z in Ioi (0 : ℝ), mellinJacksonKernel β 0 n z / z) = 1 := by
  have heq : (fun z : ℝ ↦ mellinJacksonKernel β 0 n z / z) =
      fun z : ℝ ↦ (mellinJacksonNormInv β n)⁻¹ *
        (normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n) / z) := by
    ext z; rw [mellinJacksonKernel_zero_t, mul_div_assoc]
  rw [heq, integral_const_mul, ← mellinJacksonNormInv_def]
  exact inv_mul_cancel₀ (mellinJacksonNormInv_pos hβ hn).ne'

/-- Explicit discrete moment bound of order `κ ∈ [0, 2 * n]` for `mellinJacksonKernel β 0 n`
(`β > 0`, `n ≥ 1`). -/
theorem abs_mellinJacksonKernel_zero_mul_rpow_le {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) (j : ℤ) {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκn : κ ≤ (2 * n : ℝ)) :
    |mellinJacksonKernel β 0 n (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤
      (mellinJacksonNormInv β n)⁻¹ * (2 * β * Real.pi * (n : ℝ)) ^ κ := by
  let a : ℝ := 2 * β * Real.pi * (n : ℝ)
  let x : ℝ := (j : ℝ) - Real.log s
  have harg : Real.log (Real.exp (-j) * s) / a = -(x / a) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; dsimp [x]; ring
  rw [abs_of_nonneg (mellinJacksonKernel_zero_nonneg hβ hn _), mellinJacksonKernel_zero_t]
  change (mellinJacksonNormInv β n)⁻¹ *
      normalizedSinc (Real.log (Real.exp (-j) * s) / a) ^ (2 * n) * |x| ^ κ ≤
    (mellinJacksonNormInv β n)⁻¹ * a ^ κ
  rw [harg, normalizedSinc_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (normalizedSinc_even_pow_mul_rpow_le (by positivity) hn x hκ₀ hκn)
    (inv_nonneg.mpr (mellinJacksonNormInv_pos hβ hn).le)

/-- Kernel condition `(ϰ₁)` of every order `0 ≤ κ ≤ 2 * n` for `mellinJacksonKernel β 0 n`
(`β > 0`, `n ≥ 1`). -/
theorem hasFiniteDiscreteMoment_mellinJacksonKernel_zero {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκn : κ ≤ (2 * n : ℝ)) :
    HasFiniteDiscreteMoment (mellinJacksonKernel β 0 n) κ :=
  ⟨(mellinJacksonNormInv β n)⁻¹ * (2 * β * Real.pi * (n : ℝ)) ^ κ,
    fun _ hs j ↦ abs_mellinJacksonKernel_zero_mul_rpow_le hβ hn hs j hκ₀ hκn⟩

/-- Kernel condition `(ϰ₂)` (`0 < kernelIccInf (mellinJacksonKernel β 0 n)`) for `β ≥ 1` and
`n ≥ 1`. -/
theorem kernelIccInf_mellinJacksonKernel_pos {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    0 < kernelIccInf (mellinJacksonKernel β 0 n) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_gt : 1 < 2 * β * Real.pi * (n : ℝ) := by
    have hbp : 2 ≤ β * Real.pi := by nlinarith [Real.two_le_pi]
    nlinarith
  refine sInf_Icc_one_exp_one_pos (continuousOn_mellinJacksonKernel β 0 n) fun z _ h0 h1 ↦ ?_
  have habs : |Real.log z / (2 * β * Real.pi * (n : ℝ))| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one (by linarith)).mpr (h1.trans_lt hden_gt)
  rw [mellinJacksonKernel_zero_t]
  exact mul_pos (inv_pos.mpr (mellinJacksonNormInv_pos hβ_pos hn))
    (pow_pos (normalizedSinc_pos_of_abs_lt_one habs) (2 * n))

/-- **Theorem 3.2 applied to the Mellin–Jackson kernel** (`β ≥ 1`, `n ≥ 1`, `t = 0`). -/
theorem tendsto_weightedNorm_maxProdKantorovich_mellinJacksonKernel {β : ℝ} (hβ : 1 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ} (hh : IsWeightedLogUnifContNonneg h) :
    Tendsto (fun m : ℝ ↦
        weightedNorm (fun z : ℝ ↦ maxProdKantorovich (mellinJacksonKernel β 0 n) h m z - h z))
      atTop (𝓝 0) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact tendsto_weightedNorm_maxProdKantorovich
    (fun u _ ↦ mellinJacksonKernel_zero_nonneg hβ_pos hn u)
    (bddBelow_mellinJacksonKernel_zero_Icc hβ_pos hn)
    (kernelIccInf_mellinJacksonKernel_pos hβ hn)
    (hasFiniteDiscreteMoment_mellinJacksonKernel_zero hβ_pos hn le_rfl (by positivity))
    (hasFiniteDiscreteMoment_mellinJacksonKernel_zero hβ_pos hn zero_le_two (by nlinarith))
    hh

/-- **Theorem 3.3 applied to the Mellin–Jackson kernel** (`β ≥ 1`, `n ≥ 3`, `t = 0`). -/
theorem weightedNorm_maxProdKantorovich_mellinJacksonKernel_sub_le {β : ℝ} (hβ : 1 ≤ β)
    {n : ℕ} (hn : 3 ≤ n) {h : ℝ → ℝ} (hh : IsWeightedLogUnifContNonneg h)
    {m : ℝ} (hm : 1 ≤ m) :
    weightedNorm (fun z : ℝ ↦ maxProdKantorovich (mellinJacksonKernel β 0 n) h m z - h z) ≤
      (256 * weightedLogModulus h (1 / m) / kernelIccInf (mellinJacksonKernel β 0 n)) *
        (discreteAbsMoment (mellinJacksonKernel β 0 n) 0 +
          4 * discreteAbsMoment (mellinJacksonKernel β 0 n) 5) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact weightedNorm_maxProdKantorovich_sub_le_modulus
    (fun u _ ↦ mellinJacksonKernel_zero_nonneg hβ_pos (by omega) u)
    (bddBelow_mellinJacksonKernel_zero_Icc hβ_pos (by omega))
    (kernelIccInf_mellinJacksonKernel_pos hβ (by omega))
    (hasFiniteDiscreteMoment_mellinJacksonKernel_zero hβ_pos (by omega) le_rfl (by positivity))
    (hasFiniteDiscreteMoment_mellinJacksonKernel_zero hβ_pos (by omega) (by norm_num)
      (by nlinarith))
    hh hm

/-! ### 3. Compiling Counterexamples and Formula Discrepancy Witnesses
(`README.md#formalization-notes`) -/

/-- Step kernel $\varkappa(z) = 2 \cdot \mathbf{1}_{[1, e]}(z)$ for the Theorem 3.1 `1 / ζ_ϰ^2`
counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def errataStepKernel (z : ℝ) : ℝ :=
  if 1 ≤ z ∧ z ≤ Real.exp 1 then 2 else 0

/-- **Errata witness 1 (Theorem 3.1, `main.tex` line 264)**: For $\varkappa(z) = 2 \cdot
\mathbf{1}_{[1, e]}(z)$ and $h \equiv 1$ at $m = 10$, $\varkappa$ satisfies all standing and local
assumptions of Theorem 3.1 with $\zeta_\varkappa = 2 > 1$, yet the printed bound with
`1 / ζ_ϰ^2` is strictly smaller than `weightedNorm (maxProdKantorovich ϰ (fun _ ↦ 1) 10) = 1`. -/
theorem errata_theorem31_inv_zeta_sq_counterexample :
    (∀ u > 0, 0 ≤ errataStepKernel u) ∧
      kernelIccInf errataStepKernel = 2 ∧
      HasFiniteDiscreteMoment errataStepKernel 0 ∧
      HasFiniteDiscreteMoment errataStepKernel 2 ∧
      weightedNorm (maxProdKantorovich errataStepKernel (fun _ ↦ 1) 10) = 1 ∧
      (weightedNorm (fun _ : ℝ ↦ 1) / kernelIccInf errataStepKernel ^ 2) *
        ((1 + 1 / (10 : ℝ) + 1 / (3 * (10 : ℝ) ^ 2)) * discreteAbsMoment errataStepKernel 0 +
          (1 / (10 : ℝ) + 1 / (10 : ℝ) ^ 2) * discreteAbsMoment errataStepKernel 1 +
          (1 / (10 : ℝ) ^ 2) * discreteAbsMoment errataStepKernel 2) <
        weightedNorm (maxProdKantorovich errataStepKernel (fun _ ↦ 1) 10) := by
  have hnn : ∀ u : ℝ, 0 ≤ errataStepKernel u := fun u ↦ by
    dsimp only [errataStepKernel]; split_ifs <;> norm_num
  have hle2 : ∀ u : ℝ, errataStepKernel u ≤ 2 := fun u ↦ by
    dsimp only [errataStepKernel]; split_ifs <;> norm_num
  have hζ : kernelIccInf errataStepKernel = 2 :=
    sInf_Icc_one_exp_one_eq ⟨le_rfl, Real.one_le_exp zero_le_one⟩
      (by simp [errataStepKernel, Real.one_le_exp zero_le_one])
      fun z hz ↦ by simp [errataStepKernel, hz.1, hz.2]
  have hbdd : BddBelow (errataStepKernel '' Icc 1 (Real.exp 1)) :=
    ⟨0, forall_mem_image.mpr fun z _ ↦ hnn z⟩
  have hmom_bound : ∀ (κ : ℝ), 0 ≤ κ →
      ∀ s > 0, ∀ j : ℤ,
        |errataStepKernel (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ 2 :=
    fun κ hκ s hs j ↦ by
    dsimp only [errataStepKernel]
    split_ifs with hmem
    · have hlog1 : 0 ≤ Real.log (Real.exp (-j) * s) := Real.log_nonneg hmem.1
      have hlog2 : Real.log (Real.exp (-j) * s) ≤ 1 :=
        (Real.log_le_log (zero_lt_one.trans_le hmem.1) hmem.2).trans_eq (Real.log_exp 1)
      have hlog_eq : Real.log (Real.exp (-j) * s) = Real.log s - (j : ℝ) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
      have habs1 : |(j : ℝ) - Real.log s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_pos zero_lt_two]
      exact (mul_le_of_le_one_right zero_le_two (Real.rpow_le_one (abs_nonneg _) habs1 hκ))
    · simp
  have h0 : HasFiniteDiscreteMoment errataStepKernel 0 := ⟨2, hmom_bound 0 le_rfl⟩
  have h2 : HasFiniteDiscreteMoment errataStepKernel 2 := ⟨2, hmom_bound 2 zero_le_two⟩
  have hm0 : discreteAbsMoment errataStepKernel 0 ≤ 2 := discreteAbsMoment_le (hmom_bound 0 le_rfl)
  have hm1 : discreteAbsMoment errataStepKernel 1 ≤ 2 :=
    discreteAbsMoment_le (hmom_bound 1 zero_le_one)
  have hm2 : discreteAbsMoment errataStepKernel 2 ≤ 2 :=
    discreteAbsMoment_le (hmom_bound 2 zero_le_two)
  have hconst1 : ∀ z > 0, maxProdKantorovich errataStepKernel (fun _ ↦ 1) 10 z = 1 := fun z hz ↦
    maxProdKantorovich_const_one hbdd (by rw [hζ]; norm_num) h0 (by norm_num) hz
  have hnorm1 : weightedNorm (maxProdKantorovich errataStepKernel (fun _ ↦ 1) 10) = 1 := by
    have heq : weightedNorm (maxProdKantorovich errataStepKernel (fun _ ↦ 1) 10) =
        weightedNorm (fun _ : ℝ ↦ 1) := by
      simp only [weightedNorm_def]
      congr 1; ext y; constructor
      · rintro ⟨z, hz, rfl⟩; dsimp only; exact ⟨z, hz, by dsimp only; rw [hconst1 z hz]⟩
      · rintro ⟨z, hz, rfl⟩; dsimp only; exact ⟨z, hz, by dsimp only; rw [hconst1 z hz]⟩
    rw [heq, weightedNorm_const_one]
  refine ⟨fun u _ ↦ hnn u, hζ, h0, h2, hnorm1, ?_⟩
  rw [hnorm1, hζ, weightedNorm_const_one]
  nlinarith [discreteAbsMoment_nonneg errataStepKernel 0,
    discreteAbsMoment_nonneg errataStepKernel 1,
    discreteAbsMoment_nonneg errataStepKernel 2]

/-- Two-step kernel $\varkappa(z) = \mathbf{1}_{[e^{-1/2}, e^{1/2}]}(z) +
\frac{3}{4}\mathbf{1}_{(e^{1/2}, e]}(z)$ for the Theorem 3.4 counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def errataVoronovskajaKernel (z : ℝ) : ℝ :=
  if Real.exp (-1 / 2) ≤ z ∧ z ≤ Real.exp (1 / 2) then 1
  else if Real.exp (1 / 2) < z ∧ z ≤ Real.exp 1 then 3 / 4
  else 0

/-- Test function $h(u) = 3 - \log u$ (with $\theta^1 h(u) = -1 < 0$) for the Theorem 3.4
counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def errataVoronovskajaFunc (u : ℝ) : ℝ := 3 - Real.log u

/-- **Errata witness 2 (Theorem 3.4, `main.tex` lines 488, 496)**: For `errataVoronovskajaKernel`
and `h(u) = 3 - log u` at `z = 1`, `m = 1`, `n = 1` (where `θ^1 h(1) = -1 < 0` and
`θ^1 h` is constant `-1`, so the quantitative remainder vanishes identically), both the printed
`l = 1` formula (`0`) and the `l = 0, 1` formula (`-1 / 2`) fail the two-sided bound because
`1 * (𝓜^ϰ_1(h, 1) - h(1)) = -3 / 8`. -/
theorem errata_theorem34_voronovskaja_counterexample :
    discreteAlgMoment errataVoronovskajaKernel 0 (1 ^ (1 : ℝ)) = 1 ∧
      discreteAlgMoment errataVoronovskajaKernel 1 (1 ^ (1 : ℝ)) = 0 ∧
      eulerHomogOp^[1] errataVoronovskajaFunc 1 = -1 ∧
      maxProdKantorovich errataVoronovskajaKernel errataVoronovskajaFunc 1 1 = 21 / 8 ∧
      (1 : ℝ) * (maxProdKantorovich errataVoronovskajaKernel errataVoronovskajaFunc 1 1 -
        errataVoronovskajaFunc 1) = -3 / 8 := by
  have hk_eval : ∀ j : ℤ, errataVoronovskajaKernel (Real.exp (-j) * 1 ^ (1 : ℝ)) =
      if j = 0 then 1 else if j = -1 then 3 / 4 else 0 := fun j ↦ by
    simp only [Real.one_rpow, mul_one, errataVoronovskajaKernel,
      Real.exp_le_exp, Real.exp_lt_exp]
    by_cases hj0 : j = 0
    · subst hj0; norm_num
    · by_cases hj1 : j = -1
      · subst hj1; norm_num
      · split_ifs with h1 h2
        · rcases h1 with ⟨h1a, h1b⟩
          have hz1 : (-1 : ℤ) ≤ j :=
            Int.cast_le.mp (show ((-1 : ℤ) : ℝ) ≤ (j : ℝ) by push_cast; linarith)
          have hz2 : j ≤ (1 : ℤ) :=
            Int.cast_le.mp (show (j : ℝ) ≤ ((1 : ℤ) : ℝ) by push_cast; linarith)
          interval_cases j <;> simp_all; norm_num at h1a
        · rcases h2 with ⟨h2a, h2b⟩
          have hz1 : (-1 : ℤ) ≤ j :=
            Int.cast_le.mp (show ((-1 : ℤ) : ℝ) ≤ (j : ℝ) by push_cast; linarith)
          have hz2 : j < (0 : ℤ) :=
            Int.cast_lt.mp (show (j : ℝ) < ((0 : ℤ) : ℝ) by push_cast; linarith)
          omega
        · rfl
  have hk_eval' : ∀ j : ℤ, errataVoronovskajaKernel (Real.exp (-j)) =
      if j = 0 then 1 else if j = -1 then 3 / 4 else 0 := fun j ↦ by
    simpa using hk_eval j
  have hA0 : discreteAlgMoment errataVoronovskajaKernel 0 (1 ^ (1 : ℝ)) = 1 := by
    rw [discreteAlgMoment_zero]
    simp_rw [hk_eval]
    refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦ by
      split_ifs <;> norm_num)) ?_
    have hbdd : BddAbove (range fun j : ℤ ↦
        if j = 0 then (1 : ℝ) else if j = -1 then 3 / 4 else 0) :=
      ⟨1, forall_mem_range.mpr fun j ↦ by split_ifs <;> norm_num⟩
    exact (le_csSup hbdd ⟨0, rfl⟩).trans_eq' (by simp)
  have hA1 : discreteAlgMoment errataVoronovskajaKernel 1 (1 ^ (1 : ℝ)) = 0 := by
    rw [discreteAlgMoment_def, Real.one_rpow, Real.log_one]
    simp_rw [mul_one, sub_zero, pow_one, hk_eval']
    refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦ by
      split_ifs <;> simp_all; norm_num)) ?_
    have hbdd : BddAbove (range fun j : ℤ ↦
        (if j = 0 then (1 : ℝ) else if j = -1 then 3 / 4 else 0) * (j : ℝ)) :=
      ⟨0, forall_mem_range.mpr fun j ↦ by split_ifs <;> simp_all; norm_num⟩
    exact (le_csSup hbdd ⟨0, rfl⟩).trans_eq' (by simp)
  have hder1 : eulerHomogOp^[1] errataVoronovskajaFunc 1 = -1 := by
    rw [Function.iterate_one, eulerHomogOp_apply, one_smul]
    change deriv (fun u : ℝ ↦ 3 - Real.log u) 1 = -1
    have hd : HasDerivAt (fun x : ℝ ↦ 3 - Real.log x) (-1) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (3 : ℝ)).sub (Real.hasDerivAt_log one_ne_zero) using 1
      norm_num
    rw [hd.deriv]
  have hint_eval : ∀ j : ℤ,
      (1 : ℝ) * (∫ v in (j : ℝ) / 1..((j : ℝ) + 1) / 1,
        errataVoronovskajaFunc (Real.exp v)) = 5 / 2 - (j : ℝ) := fun j ↦ by
    simp_rw [errataVoronovskajaFunc, Real.log_exp, div_one, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ ↦ 3 * v - v ^ 2 / 2)
      (fun v _ ↦ by
        convert ((hasDerivAt_id' v).const_mul 3).sub
          (((hasDerivAt_id' v).pow 2).div_const 2) using 1
        simp only [Nat.reduceSub, pow_one, mul_one]; ring)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hop : maxProdKantorovich errataVoronovskajaKernel errataVoronovskajaFunc 1 1 = 21 / 8 := by
    rw [maxProdKantorovich_eq]
    have hden : sSup (range fun j : ℤ ↦
        errataVoronovskajaKernel (Real.exp (-j) * 1 ^ (1 : ℝ))) = 1 := by
      simpa [discreteAlgMoment_zero] using hA0
    rw [hden, div_one]
    simp_rw [hint_eval, hk_eval]
    refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦ by
      split_ifs with h0 h1
      · subst h0; norm_num
      · subst h1; norm_num
      · norm_num)) ?_
    have hbdd : BddAbove (range fun j : ℤ ↦
        (if j = 0 then (1 : ℝ) else if j = -1 then 3 / 4 else 0) * (5 / 2 - (j : ℝ))) :=
      ⟨21 / 8, forall_mem_range.mpr fun j ↦ by
        split_ifs with h0 h1
        · subst h0; norm_num
        · subst h1; norm_num
        · norm_num⟩
    exact (le_csSup hbdd ⟨-1, rfl⟩).trans_eq' (by norm_num)
  refine ⟨hA0, hA1, hder1, hop, ?_⟩
  rw [hop, errataVoronovskajaFunc, Real.log_one]; norm_num

/-- The Mellin B-spline expression printed in Subsection 4.1 (`main.tex` line 537) with exponent
`n + 1` in place of `n - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def printedMellinBSplineFormula (n : ℕ) (z : ℝ) : ℝ :=
  (1 / (Nat.factorial (n - 1) : ℝ)) *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * max ((n : ℝ) / 2 + Real.log z - (k : ℝ)) 0 ^ (n + 1)

theorem printedMellinBSplineFormula_def (n : ℕ) (z : ℝ) :
    printedMellinBSplineFormula n z =
      (1 / (Nat.factorial (n - 1) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            max ((n : ℝ) / 2 + Real.log z - (k : ℝ)) 0 ^ (n + 1) := by rfl

/-- **Errata witness 3 (Subsection 4.1, `main.tex` line 537)**: For `z ≥ exp (3 / 2)`,
`printedMellinBSplineFormula 3 z = 12 * log z`, so the printed exponent `n + 1` produces
logarithmic growth at infinity and lacks compact support. -/
theorem errata_printedMellinBSplineFormula_not_compactSupport :
    (∀ z : ℝ, Real.exp (3 / 2) ≤ z → printedMellinBSplineFormula 3 z = 12 * Real.log z) ∧
      Tendsto (printedMellinBSplineFormula 3) atTop atTop ∧
      ¬ HasCompactSupport (printedMellinBSplineFormula 3) := by
  have heval : ∀ z : ℝ, Real.exp (3 / 2) ≤ z →
      printedMellinBSplineFormula 3 z = 12 * Real.log z := fun z hz ↦ by
    have hlog : 3 / 2 ≤ Real.log z := by
      have := Real.log_le_log (Real.exp_pos _) hz; rwa [Real.log_exp] at this
    rw [printedMellinBSplineFormula_def]
    simp only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, pow_one]
    have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
    have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num [Nat.choose]
    rw [hc2, hc3, max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + Real.log z),
      max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + Real.log z - 1),
      max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + Real.log z - 2),
      max_eq_left (by linarith : 0 ≤ (3 : ℝ) / 2 + Real.log z - 3)]; ring
  have htend : Tendsto (printedMellinBSplineFormula 3) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) Real.tendsto_log_atTop).congr'
      (by filter_upwards [eventually_ge_atTop (Real.exp (3 / 2))] with z hz using
        (heval z hz).symm)
  refine ⟨heval, htend, fun hcomp ↦ ?_⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let z₁ : ℝ := max (Real.exp (3 / 2)) (max R 0 + 1)
  have hz₁_ge : Real.exp (3 / 2) ≤ z₁ := le_max_left _ _
  have hz₁_gt : R < z₁ := (le_max_left R 0).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
  have hlog_pos : 0 < Real.log z₁ :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hz₁_ge)
  have hne : printedMellinBSplineFormula 3 z₁ ≠ 0 := by rw [heval z₁ hz₁_ge]; positivity
  have hmem := hR (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith [le_abs_self z₁]

/-- Piecewise formula for $B_3(z)$ printed in Subsection 4.1 (`main.tex` lines 543--548) in $z$
with knots $1, 2$ instead of $\log z$ with knots $1 / 2, 3 / 2$. -/
@[nolint defsWithUnderscore]
noncomputable def printedB3Kernel (z : ℝ) : ℝ :=
  if |z| ≤ 1 then 3 / 4 - z ^ 2 else if |z| ≤ 2 then (1 / 2) * (2 - |z|) ^ 2 else 0

theorem printedB3Kernel_def (z : ℝ) :
    printedB3Kernel z =
      if |z| ≤ 1 then 3 / 4 - z ^ 2 else if |z| ≤ 2 then (1 / 2) * (2 - |z|) ^ 2 else 0 := by rfl

/-- **Errata witness 4 (Subsection 4.1, `main.tex` lines 543--548)**:
`printedB3Kernel 1 = -1 / 4 < 0`, `printedB3Kernel 2 = 0`, and its infimum on `[1, e]` is
`-1 / 4 ≤ 0`. -/
theorem errata_printedB3Kernel_infimum_neg :
    printedB3Kernel 1 = -1 / 4 ∧ printedB3Kernel 2 = 0 ∧
      sInf (printedB3Kernel '' Icc 1 (Real.exp 1)) = -1 / 4 ∧
      sInf (printedB3Kernel '' Icc 1 (Real.exp 1)) ≤ 0 := by
  have h1 : printedB3Kernel 1 = -1 / 4 := by norm_num [printedB3Kernel]
  have h2 : printedB3Kernel 2 = 0 := by norm_num [printedB3Kernel]
  have hinf : sInf (printedB3Kernel '' Icc 1 (Real.exp 1)) = -1 / 4 :=
    sInf_Icc_one_exp_one_eq ⟨le_rfl, Real.one_le_exp zero_le_one⟩ h1 fun z hz ↦ by
      rw [printedB3Kernel_def, abs_of_nonneg (zero_le_one.trans hz.1)]
      split_ifs with hc1
      · have heq : z = 1 := le_antisymm hc1 hz.1; subst heq; norm_num
      · linarith [show 0 ≤ (1 / 2 : ℝ) * (2 - z) ^ 2 by positivity]
      · norm_num
  exact ⟨h1, h2, hinf, by linarith⟩

/-- Mellin–Fejér expression printed in Subsection 4.2 (`main.tex` line 586, `sinc(β * π * log z)`
under the $\pi$-normalized sinc convention). -/
@[nolint defsWithUnderscore]
noncomputable def printedMellinFejerKernel (β t : ℝ) (z : ℝ) : ℝ :=
  (β / (2 * Real.pi * z ^ t)) * normalizedSinc (β * Real.pi * Real.log z) ^ 2

theorem printedMellinFejerKernel_def (β t z : ℝ) :
    printedMellinFejerKernel β t z =
      (β / (2 * Real.pi * z ^ t)) * normalizedSinc (β * Real.pi * Real.log z) ^ 2 := by rfl

/-- **Errata witness 5 (Subsection 4.2, `main.tex` line 586)**: For every `β ≥ 1` and `t : ℝ`,
`z₀ = exp (1 / (β * π)) ∈ [1, e]` satisfies `printedMellinFejerKernel β t z₀ = 0`, so its infimum
on `[1, e]` is `0`. -/
theorem errata_printedMellinFejerKernel_infimum_zero {β : ℝ} (hβ : 1 ≤ β) (t : ℝ) :
    Real.exp (1 / (β * Real.pi)) ∈ Icc 1 (Real.exp 1) ∧
      printedMellinFejerKernel β t (Real.exp (1 / (β * Real.pi))) = 0 ∧
      sInf (printedMellinFejerKernel β t '' Icc 1 (Real.exp 1)) = 0 := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hprod_gt : 1 < β * Real.pi := by nlinarith [Real.two_le_pi]
  have hmem_Icc : Real.exp (1 / (β * Real.pi)) ∈ Icc 1 (Real.exp 1) :=
    ⟨Real.one_le_exp (by positivity),
      Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr hprod_gt.le)⟩
  have hz₀ : printedMellinFejerKernel β t (Real.exp (1 / (β * Real.pi))) = 0 := by
    rw [printedMellinFejerKernel_def, Real.log_exp,
      mul_div_cancel₀ _ (mul_ne_zero hβ_pos.ne' Real.pi_ne_zero), normalizedSinc_one]; ring
  exact ⟨hmem_Icc, hz₀, sInf_Icc_one_exp_one_eq hmem_Icc hz₀ fun z hz ↦ by
    have hz_pos : 0 < z := zero_lt_one.trans_le hz.1
    rw [printedMellinFejerKernel_def]; positivity⟩

/-- **Errata witness 6 (Subsection 4.3, `main.tex` line 628)**: With Lebesgue measure $\mathrm{d}z$
in place of the Mellin Haar measure $\mathrm{d}z / z$, the normalization integral on $(0, \infty)$
is not Lebesgue integrable for any `β ≥ 1` and `n ≥ 1`. -/
theorem errata_printedMellinJacksonNorm_not_integrableOn {β : ℝ} (hβ : 1 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn
      (fun z : ℝ ↦ normalizedSinc (Real.log z / (2 * β * Real.pi * (n : ℝ))) ^ (2 * n))
      (Ioi 0) volume := by
  intro hInt
  let a : ℝ := 2 * β * Real.pi * (n : ℝ)
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have ha : 0 < a := by positivity
  let G : ℝ → ℝ := fun u ↦ Real.exp u * normalizedSinc (u / a) ^ (2 * n)
  have hG_int : Integrable G volume :=
    ((integrable_comp_exp (fun z : ℝ ↦ normalizedSinc (Real.log z / a) ^ (2 * n))).mpr hInt).congr
      (Eventually.of_forall fun u ↦ by simp [G, smul_eq_mul])
  have hG_nn : ∀ u : ℝ, 0 ≤ G u := fun u ↦
    mul_nonneg (Real.exp_pos u).le (Even.pow_nonneg (even_two_mul n) _)
  let M : ℝ := ∫ u : ℝ, G u
  let fac : ℝ := (Nat.factorial (2 * n + 1) : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n + 1))
  let c : ℝ := (a / 2) * (a ^ (2 * n + 1) / (fac * (4 * Real.pi) ^ (2 * n)))
  have hc_pos : 0 < c := by positivity
  have hbound : ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ≤ M := fun k hk ↦ by
    let A : ℝ := a * ((k : ℝ) + 1 / 4)
    let B : ℝ := a * ((k : ℝ) + 3 / 4)
    have hAB : A ≤ B := by dsimp [A, B]; nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlow : ∀ u ∈ Icc A B,
        (a ^ (2 * n + 1) / (fac * (4 * Real.pi) ^ (2 * n))) * (k : ℝ) ≤ G u := fun u hu ↦ by
      let v : ℝ := u / a
      have hv_lo : (k : ℝ) + 1 / 4 ≤ v := by rw [le_div_iff₀ ha]; dsimp [A] at hu; nlinarith [hu.1]
      have hv_hi : v ≤ (k : ℝ) + 3 / 4 := by rw [div_le_iff₀ ha]; dsimp [B] at hu; nlinarith [hu.2]
      have hv_pos : 0 < v := by linarith
      let θ : ℝ := Real.pi * (v - (k : ℝ))
      have hθ_lo : Real.pi / 4 ≤ θ := by dsimp [θ]; nlinarith [Real.pi_pos]
      have hθ_hi : θ ≤ 3 * Real.pi / 4 := by dsimp [θ]; nlinarith [Real.pi_pos]
      have hsin_θ : 1 / 2 ≤ Real.sin θ := by
        rcases le_or_gt θ (Real.pi / 2) with hhalf | hhalf
        · rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf
            (by linarith [Real.pi_pos])
        · rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) (by linarith)
      have hsin_v : 1 / 2 ≤ |Real.sin (Real.pi * v)| := by
        rw [show Real.pi * v = θ + (k : ℝ) * Real.pi by dsimp [θ]; ring, Real.sin_add_nat_mul_pi,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by linarith)]
        exact hsin_θ
      have hden_v : Real.pi * v ≤ 2 * Real.pi * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [Real.pi_pos]
      have hsinc_v : (4 * Real.pi * (k : ℝ))⁻¹ ≤ |normalizedSinc v| := by
        rw [normalizedSinc_of_ne_zero hv_pos.ne', abs_div, abs_of_pos (mul_pos Real.pi_pos hv_pos)]
        calc
          (4 * Real.pi * (k : ℝ))⁻¹ = (1 / 2) / (2 * Real.pi * (k : ℝ)) := by
            field_simp [Real.pi_ne_zero, hk_pos.ne']; ring
          _ ≤ |Real.sin (Real.pi * v)| / (Real.pi * v) :=
            div_le_div₀ (by positivity) hsin_v (mul_pos Real.pi_pos hv_pos) hden_v
      have hpow_v : ((4 * Real.pi * (k : ℝ)) ^ (2 * n))⁻¹ ≤ normalizedSinc v ^ (2 * n) := by
        have habs_eq : |normalizedSinc v| ^ (2 * n) = normalizedSinc v ^ (2 * n) := by
          rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul n) _)]
        rw [← inv_pow, ← habs_eq]; exact pow_le_pow_left₀ (by positivity) hsinc_v (2 * n)
      have hexp_u : (a * (k : ℝ)) ^ (2 * n + 1) / fac ≤ Real.exp u := by
        have hak_le : a * (k : ℝ) ≤ u := by have := hu.1; dsimp [A] at this; nlinarith
        exact (Real.pow_div_factorial_le_exp (x := a * (k : ℝ)) (by positivity) (2 * n + 1)).trans
          (Real.exp_le_exp.mpr hak_le)
      calc
        (a ^ (2 * n + 1) / (fac * (4 * Real.pi) ^ (2 * n))) * (k : ℝ)
            = ((a * (k : ℝ)) ^ (2 * n + 1) / fac) * ((4 * Real.pi * (k : ℝ)) ^ (2 * n))⁻¹ := by
          rw [mul_pow, mul_pow, pow_succ]
          field_simp [hfac_pos.ne', Real.pi_ne_zero, hk_pos.ne']; ring
        _ ≤ Real.exp u * normalizedSinc v ^ (2 * n) :=
          mul_le_mul hexp_u hpow_v (by positivity) (Real.exp_pos u).le
    have hint_le : (∫ u in Icc A B, G u) ≤ M :=
      setIntegral_le_integral hG_int (Eventually.of_forall hG_nn)
    have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hG_int.integrableOn measurableSet_Icc hlow
    have hvol : volume.real (Icc A B) = a / 2 := by
      rw [Real.volume_real_Icc_of_le hAB]; dsimp [A, B]; ring
    rw [setIntegral_const, hvol, smul_eq_mul] at hconst_le; dsimp [c]; linarith
  let k₀ : ℕ := max 1 (⌈(max M 0 + 1) / c⌉₊)
  have hk₀_gt : M + 1 ≤ c * (k₀ : ℝ) := by
    have hceil : (max M 0 + 1) / c ≤ (k₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    linarith [(div_le_iff₀ hc_pos).mp hceil, le_max_left M 0]
  linarith [hbound k₀ (le_max_left _ _)]

/-- Measurability of `errataStepKernel`. -/
@[fun_prop]
theorem measurable_errataStepKernel : Measurable errataStepKernel := by
  unfold errataStepKernel
  exact Measurable.ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))
    measurable_const measurable_const

/-- **Discrepancy witness 7 (Lemma 2.5(1), `main.tex` line 227)**: Without the left-boundary
condition `⌈m * log a⌉ ≤ ⌊m * log z⌋`, Lemma 2.5(1) fails at the left endpoint
`z = a = exp (1 / 2)` on `[a, b] = [exp (1 / 2), exp 2]` (`m = 1`, `ϰ = errataStepKernel`):
`𝕀_1 = {1, 2}` is nonempty and `ϰ` satisfies `(ϰ₁)` and `(ϰ₂)` with `ζ_ϰ = 2`, yet the
supremum over `𝕀_1` is `0 < 2`. -/
theorem errata_lemma25_boundary_counterexample :
    let a : ℝ := Real.exp (1 / 2)
    let b : ℝ := Real.exp 2
    let m : ℝ := 1
    let z : ℝ := a
    0 < a ∧ a < b ∧ z ∈ Icc a b ∧
      ({ j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }).Nonempty ∧
      Measurable errataStepKernel ∧
      (∀ u > 0, 0 ≤ errataStepKernel u) ∧
      HasFiniteDiscreteMoment errataStepKernel 0 ∧
      HasFiniteDiscreteMoment errataStepKernel 2 ∧
      kernelIccInf errataStepKernel = 2 ∧
      sSup ((fun j : ℤ ↦ |errataStepKernel (Real.exp (-j) * z ^ m)|) ''
        { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }) <
        kernelIccInf errataStepKernel := by
  intro a b m z
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by norm_num)
  have hz_mem : z ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hlog_a : m * Real.log a = 1 / 2 := by simp [m, a]
  have hlog_b : m * Real.log b = 2 := by simp [m, b]
  have hceil_a : ⌈m * Real.log a⌉ = 1 := by
    rw [hlog_a]; exact Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfloor_b : ⌊m * Real.log b⌋ = 2 := by
    rw [hlog_b]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hI_ne : ({ j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }).Nonempty :=
    ⟨1, show ⌈m * Real.log a⌉ ≤ 1 ∧ 1 ≤ ⌊m * Real.log b⌋ by rw [hceil_a, hfloor_b]; norm_num⟩
  have hnn : ∀ u : ℝ, 0 ≤ errataStepKernel u := fun u ↦ by
    dsimp only [errataStepKernel]; split_ifs <;> norm_num
  have hmom_bound : ∀ (κ : ℝ), 0 ≤ κ →
      ∀ s > 0, ∀ j : ℤ,
        |errataStepKernel (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ 2 :=
    fun κ hκ s hs j ↦ by
    dsimp only [errataStepKernel]
    split_ifs with hmem
    · have hlog1 : 0 ≤ Real.log (Real.exp (-j) * s) := Real.log_nonneg hmem.1
      have hlog2 : Real.log (Real.exp (-j) * s) ≤ 1 :=
        (Real.log_le_log (zero_lt_one.trans_le hmem.1) hmem.2).trans_eq (Real.log_exp 1)
      have hlog_eq : Real.log (Real.exp (-j) * s) = Real.log s - (j : ℝ) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
      have habs1 : |(j : ℝ) - Real.log s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_pos zero_lt_two]
      exact mul_le_of_le_one_right zero_le_two (Real.rpow_le_one (abs_nonneg _) habs1 hκ)
    · simp
  have hζ : kernelIccInf errataStepKernel = 2 :=
    sInf_Icc_one_exp_one_eq ⟨le_rfl, Real.one_le_exp zero_le_one⟩
      (by simp [errataStepKernel, Real.one_le_exp zero_le_one])
      fun w hw ↦ by simp [errataStepKernel, hw.1, hw.2]
  have hzero : ∀ j ∈ { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ },
      |errataStepKernel (Real.exp (-j) * z ^ m)| = 0 := by
    intro j hj
    have hj1 : (1 : ℤ) ≤ j := hceil_a ▸ hj.1
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hval : Real.exp (-j) * z ^ m = Real.exp (1 / 2 - (j : ℝ)) := by
      simp only [z, a, m, Real.rpow_one, ← Real.exp_add]
      congr 1; ring
    have hlt1 : Real.exp (-j) * z ^ m < 1 := by
      rw [hval, Real.exp_lt_one_iff]; linarith
    simp [errataStepKernel, hlt1.not_ge]
  have hsup0 : sSup ((fun j : ℤ ↦ |errataStepKernel (Real.exp (-j) * z ^ m)|) ''
      { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }) = 0 := by
    refine le_antisymm (csSup_le (hI_ne.image _) ?_) ?_
    · rintro y ⟨j, hj, rfl⟩; exact (hzero j hj).le
    · obtain ⟨j₀, hj₀⟩ := hI_ne
      have hbdd : BddAbove ((fun j : ℤ ↦ |errataStepKernel (Real.exp (-j) * z ^ m)|) ''
          { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }) :=
        ⟨0, forall_mem_image.mpr fun j hj ↦ (hzero j hj).le⟩
      exact (hzero j₀ hj₀).symm.le.trans (le_csSup hbdd ⟨j₀, hj₀, rfl⟩)
  refine ⟨ha_pos, hab, hz_mem, hI_ne, measurable_errataStepKernel, fun u _ ↦ hnn u,
    ⟨2, hmom_bound 0 le_rfl⟩, ⟨2, hmom_bound 2 zero_le_two⟩, hζ, ?_⟩
  rw [hsup0, hζ]; norm_num

/-- Strict-hypotheses counterexample kernel
$\varkappa(z) = \mathbf{1}_{[1, e]}(z) + \frac{1}{4(-\log z)}\mathbf{1}_{[e^{-2}, e^{-1}]}(z)$
satisfying `(ϰ₁)`, `(ϰ₂)`, and `(ϰ₃)` (`𝓐_0(ϰ, s) = 1`, `𝓐_1(ϰ, s) = 1 / 4` independent of `s`).
-/
@[nolint defsWithUnderscore]
noncomputable def errataStrictVoronovskajaKernel (z : ℝ) : ℝ :=
  if 1 ≤ z ∧ z ≤ Real.exp 1 then 1
  else if Real.exp (-2) ≤ z ∧ z ≤ Real.exp (-1) then 1 / (4 * (-Real.log z))
  else 0

/-- Strict-hypotheses counterexample test function $h(u) = 2 + \arctan(\log u)$ satisfying
$h > 0$, $h \in \mathscr{C}^1(\mathbb{R}_+)$, and $\theta^1 h(u) = w(u) \in \mathscr{V}^w_+$. -/
@[nolint defsWithUnderscore]
noncomputable def errataStrictVoronovskajaFunc (u : ℝ) : ℝ :=
  2 + Real.arctan (Real.log u)

/-- **Discrepancy witness 8 (Theorem 3.4 under all standing and local hypotheses,
`main.tex` lines 485--496)**: For `errataStrictVoronovskajaKernel` (satisfying `(ϰ₁)`, `(ϰ₂)`,
and `(ϰ₃)` with `𝓐_0 = 1`, `𝓐_1 = 1 / 4` independent of `s > 0`) and
`errataStrictVoronovskajaFunc` (satisfying `h > 0`, `ContDiffOn ℝ 1 h (Ioi 0)`, and
`θ¹ h ∈ 𝓥^w_+(ℝ₊)`) at `z = 1`, `n = 1`, and `m = 10^7`, both the printed `l = 1` two-sided
Voronovskaja inequality and the `l = 0, 1` two-sided inequality strictly fail. -/
theorem errata_theorem34_voronovskaja_strict_counterexample :
    let ϰ := errataStrictVoronovskajaKernel
    let h := errataStrictVoronovskajaFunc
    let m : ℝ := (10 : ℝ) ^ 7
    let rhs : ℝ :=
      (2 ^ (1 + 5) / (discreteAlgMoment ϰ 0 ((1 : ℝ) ^ m) * m ^ ((1 : ℤ) - 1) *
          (Nat.factorial 1 : ℝ))) *
        (1 + Real.log 1 ^ 2) * weightedLogModulus (eulerHomogOp^[1] h) (1 / m) *
        (discreteAbsMoment ϰ 0 / ((1 : ℝ) + 1) +
          2 ^ 5 * discreteAbsMoment ϰ 0 / ((1 : ℝ) + 6) +
          discreteAbsMoment ϰ 1 +
          2 ^ 5 * discreteAbsMoment ϰ (1 + 5 : ℕ))
    Measurable ϰ ∧
      (∀ u > 0, 0 ≤ ϰ u) ∧
      HasFiniteDiscreteMoment ϰ 0 ∧
      HasFiniteDiscreteMoment ϰ (1 + 5 : ℕ) ∧
      kernelIccInf ϰ = 1 ∧
      (∀ s > 0, discreteAlgMoment ϰ 0 s = 1 ∧ discreteAlgMoment ϰ 1 s = 1 / 4) ∧
      (∀ u > 0, 0 < h u) ∧
      ContDiffOn ℝ 1 h (Ioi 0) ∧
      IsWeightedLogUnifContNonneg (eulerHomogOp^[1] h) ∧
      rhs < |m * (maxProdKantorovich ϰ h m 1 - h 1) -
        (1 / discreteAlgMoment ϰ 0 ((1 : ℝ) ^ m)) *
          ((eulerHomogOp^[1] h 1 / ((Nat.factorial 1 : ℝ) * m ^ (1 - 1))) *
            ((Nat.choose 1 1 : ℝ) * discreteAlgMoment ϰ 1 ((1 : ℝ) ^ m) /
              ((1 - 1 : ℕ) + 1 : ℝ)))| ∧
      rhs < |m * (maxProdKantorovich ϰ h m 1 - h 1) -
        (1 / discreteAlgMoment ϰ 0 ((1 : ℝ) ^ m)) *
          ((eulerHomogOp^[1] h 1 / ((Nat.factorial 1 : ℝ) * m ^ (1 - 1))) *
            ∑ l ∈ Finset.range (1 + 1),
              (Nat.choose 1 l : ℝ) * discreteAlgMoment ϰ l ((1 : ℝ) ^ m) /
                ((1 - l : ℕ) + 1 : ℝ))| := by
  intro ϰ h m rhs
  have hϰ_meas : Measurable ϰ := by
    unfold ϰ errataStrictVoronovskajaKernel
    refine Measurable.ite
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
      measurable_const ?_
    refine Measurable.ite
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
      ?_ measurable_const
    exact measurable_const.div (measurable_const.mul Real.measurable_log.neg)
  have hϰ_bounds : ∀ z : ℝ, 0 ≤ ϰ z ∧ ϰ z ≤ 1 := fun z ↦ by
    dsimp only [ϰ, errataStrictVoronovskajaKernel]
    split_ifs with h1 h2
    · exact ⟨zero_le_one, le_rfl⟩
    · have hz_pos : 0 < z := (Real.exp_pos _).trans_le h2.1
      have hlog_le : Real.log z ≤ -1 :=
        (Real.log_le_log hz_pos h2.2).trans_eq (Real.log_exp (-1))
      have hneg_ge : 1 ≤ -Real.log z := by linarith
      have hden_ge : (4 : ℝ) ≤ 4 * (-Real.log z) := by linarith
      constructor
      · positivity
      · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact ⟨le_rfl, zero_le_one⟩
  have hϰ_supp : ∀ {u : ℝ}, ϰ u ≠ 0 →
      (1 ≤ u ∧ u ≤ Real.exp 1) ∨ (Real.exp (-2) ≤ u ∧ u ≤ Real.exp (-1)) := by
    intro u hu
    dsimp only [ϰ, errataStrictVoronovskajaKernel] at hu
    split_ifs at hu with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hu rfl).elim
  have hmom_bound : ∀ (κ : ℝ), 0 ≤ κ →
      ∀ s > 0, ∀ j : ℤ,
        |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ 2 ^ κ := by
    intro κ hκ s hs j
    by_cases hne : ϰ (Real.exp (-j) * s) = 0
    · rw [hne, abs_zero, zero_mul]; positivity
    · have hpt_pos : 0 < Real.exp (-j) * s := mul_pos (Real.exp_pos _) hs
      have hlog_eq : Real.log (Real.exp (-j) * s) = Real.log s - (j : ℝ) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
      have habs2 : |(j : ℝ) - Real.log s| ≤ 2 := by
        rcases hϰ_supp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl1 : 0 ≤ Real.log (Real.exp (-j) * s) := Real.log_nonneg h1
          have hl2 : Real.log (Real.exp (-j) * s) ≤ 1 :=
            (Real.log_le_log hpt_pos h2).trans_eq (Real.log_exp 1)
          rw [hlog_eq] at hl1 hl2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hl1 : -2 ≤ Real.log (Real.exp (-j) * s) := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-2)) h1
          have hl2 : Real.log (Real.exp (-j) * s) ≤ -1 :=
            (Real.log_le_log hpt_pos h2).trans_eq (Real.log_exp (-1))
          rw [hlog_eq] at hl1 hl2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hle1 : |ϰ (Real.exp (-j) * s)| ≤ 1 := by
        rw [abs_of_nonneg (hϰ_bounds _).1]; exact (hϰ_bounds _).2
      calc
        |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ
            ≤ 1 * |(j : ℝ) - Real.log s| ^ κ :=
              mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |(j : ℝ) - Real.log s| ^ κ := one_mul _
        _ ≤ 2 ^ κ := Real.rpow_le_rpow (abs_nonneg _) habs2 hκ
  have h0 : HasFiniteDiscreteMoment ϰ 0 := ⟨2 ^ (0 : ℝ), hmom_bound 0 le_rfl⟩
  have h1m : HasFiniteDiscreteMoment ϰ 1 := ⟨2 ^ (1 : ℝ), hmom_bound 1 zero_le_one⟩
  have h6m : HasFiniteDiscreteMoment ϰ (1 + 5 : ℕ) :=
    ⟨2 ^ ((6 : ℕ) : ℝ), hmom_bound 6 (by norm_num)⟩
  have hm0_le : discreteAbsMoment ϰ 0 ≤ 1 := discreteAbsMoment_le fun s _ j ↦ by
    rw [Real.rpow_zero, mul_one, abs_of_nonneg (hϰ_bounds _).1]
    exact (hϰ_bounds _).2
  have hm1_le : discreteAbsMoment ϰ 1 ≤ 2 := by
    simpa using discreteAbsMoment_le (hmom_bound 1 zero_le_one)
  have hm6_le : discreteAbsMoment ϰ (1 + 5 : ℕ) ≤ 64 := by
    have h6_eq : (2 : ℝ) ^ (((1 + 5 : ℕ) : ℝ)) = 64 := by norm_num
    exact h6_eq ▸ discreteAbsMoment_le (hmom_bound ((1 + 5 : ℕ) : ℝ) (by positivity))
  have hζ : kernelIccInf ϰ = 1 :=
    sInf_Icc_one_exp_one_eq ⟨le_rfl, Real.one_le_exp zero_le_one⟩
      (by simp [ϰ, errataStrictVoronovskajaKernel, Real.one_le_exp zero_le_one])
      fun w hw ↦ by simp [ϰ, errataStrictVoronovskajaKernel, hw.1, hw.2]
  have hk3 : ∀ s > 0, discreteAlgMoment ϰ 0 s = 1 ∧ discreteAlgMoment ϰ 1 s = 1 / 4 := by
    intro s hs
    have hA0 : discreteAlgMoment ϰ 0 s = 1 := by
      rw [discreteAlgMoment_zero]
      refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦
        (hϰ_bounds _).2)) ?_
      have hbdd : BddAbove (range fun j : ℤ ↦ ϰ (Real.exp (-j) * s)) :=
        ⟨1, forall_mem_range.mpr fun j ↦ (hϰ_bounds _).2⟩
      let j₀ : ℤ := ⌊Real.log s⌋
      have hmem : Real.exp (-j₀) * s ∈ Icc (1 : ℝ) (Real.exp 1) := by
        have hpt_eq : Real.exp (-j₀) * s = Real.exp (Real.log s - (j₀ : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log hs, Real.exp_neg]; ring
        have hfl : (j₀ : ℝ) ≤ Real.log s := Int.floor_le _
        have hlt : Real.log s < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
        rw [hpt_eq]
        exact ⟨Real.one_le_exp (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
      have hval1 : ϰ (Real.exp (-j₀) * s) = 1 := by
        simp [ϰ, errataStrictVoronovskajaKernel, hmem.1, hmem.2]
      exact hval1.symm.le.trans (le_csSup hbdd ⟨j₀, rfl⟩)
    have hA1 : discreteAlgMoment ϰ 1 s = 1 / 4 := by
      rw [discreteAlgMoment_def]
      have hterm_le : ∀ j : ℤ, ϰ (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ 1 ≤ 1 / 4 := by
        intro j
        rw [pow_one]
        dsimp only [ϰ, errataStrictVoronovskajaKernel]
        split_ifs with h1 h2
        · have hpt_pos : 0 < Real.exp (-j) * s := mul_pos (Real.exp_pos _) hs
          have hlog_nn : 0 ≤ Real.log (Real.exp (-j) * s) := Real.log_nonneg h1.1
          rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp] at hlog_nn
          have hj_le : (j : ℝ) - Real.log s ≤ 0 := by linarith
          linarith
        · have hpt_pos : 0 < Real.exp (-j) * s := mul_pos (Real.exp_pos _) hs
          have hlog_eq : -Real.log (Real.exp (-j) * s) = (j : ℝ) - Real.log s := by
            rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
          have hlog_le : Real.log (Real.exp (-j) * s) ≤ -1 :=
            (Real.log_le_log hpt_pos h2.2).trans_eq (Real.log_exp (-1))
          have hu_pos : 0 < (j : ℝ) - Real.log s := by linarith
          rw [hlog_eq]
          have heq : (1 / (4 * ((j : ℝ) - Real.log s))) * ((j : ℝ) - Real.log s) = 1 / 4 := by
            field_simp [hu_pos.ne']
          rw [heq]
        · norm_num
      refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr hterm_le)) ?_
      have hbdd : BddAbove (range fun j : ℤ ↦
          ϰ (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ 1) :=
        ⟨1 / 4, forall_mem_range.mpr hterm_le⟩
      let j₁ : ℤ := ⌈Real.log s + 1⌉
      have hj₁_ge : Real.log s + 1 ≤ (j₁ : ℝ) := Int.le_ceil _
      have hj₁_lt : (j₁ : ℝ) < Real.log s + 2 := by
        have := Int.ceil_lt_add_one (Real.log s + 1); linarith
      have hu_ge : 1 ≤ (j₁ : ℝ) - Real.log s := by linarith
      have hu_le : (j₁ : ℝ) - Real.log s ≤ 2 := by linarith
      have hnot1 : ¬ (1 ≤ Real.exp (-j₁) * s ∧ Real.exp (-j₁) * s ≤ Real.exp 1) := by
        intro h1
        have hpt_pos : 0 < Real.exp (-j₁) * s := mul_pos (Real.exp_pos _) hs
        have hlog_nn := Real.log_nonneg h1.1
        rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp] at hlog_nn
        linarith
      have hmem2 : Real.exp (-2) ≤ Real.exp (-j₁) * s ∧ Real.exp (-j₁) * s ≤ Real.exp (-1) := by
        have hpt_eq : Real.exp (-j₁) * s = Real.exp (Real.log s - (j₁ : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log hs, Real.exp_neg]; ring
        rw [hpt_eq, Real.exp_le_exp, Real.exp_le_exp]
        exact ⟨by linarith, by linarith⟩
      have hval : ϰ (Real.exp (-j₁) * s) * ((j₁ : ℝ) - Real.log s) ^ 1 = 1 / 4 := by
        have hlog_eq : -Real.log (Real.exp (-j₁) * s) = (j₁ : ℝ) - Real.log s := by
          rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]; ring
        dsimp only [ϰ, errataStrictVoronovskajaKernel]
        split_ifs
        rw [pow_one, hlog_eq]; field_simp [(by linarith : 0 < (j₁ : ℝ) - Real.log s).ne']
      exact hval.symm.le.trans (le_csSup hbdd ⟨j₁, rfl⟩)
    exact ⟨hA0, hA1⟩
  have hh_pos : ∀ u > 0, 0 < h u := fun u _ ↦ by
    have hlt := Real.neg_pi_div_two_lt_arctan (Real.log u)
    have hpi := Real.pi_le_four
    dsimp only [h, errataStrictVoronovskajaFunc]
    linarith
  have hh_diff : ContDiffOn ℝ 1 h (Ioi 0) := by
    dsimp only [h, errataStrictVoronovskajaFunc]
    exact contDiffOn_const.add
      (Real.contDiff_arctan.comp_contDiffOn (Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt hx))
  have hh_der : ∀ u > 0, (eulerHomogOp^[1] h) u = logWeight u := fun u hu ↦ by
    rw [Function.iterate_one, eulerHomogOp_apply, smul_eq_mul]
    change u * deriv (fun x : ℝ ↦ 2 + Real.arctan (Real.log x)) u = logWeight u
    have hd : HasDerivAt (fun x : ℝ ↦ 2 + Real.arctan (Real.log x))
        (1 / (1 + Real.log u ^ 2) * u⁻¹) u := by
      have hlogd : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
      exact ((Real.hasDerivAt_arctan (Real.log u)).comp u hlogd).const_add (2 : ℝ)
    rw [hd.deriv, logWeight_apply]
    field_simp [hu.ne']
  have hder_wl : IsWeightedLogUnifContNonneg (eulerHomogOp^[1] h) := by
    have hder_nn : ∀ z > 0, 0 ≤ (eulerHomogOp^[1] h) z := fun z hz ↦ by
      rw [hh_der z hz]; exact (logWeight_pos z).le
    have hcomp_eq : (fun x : ℝ ↦ logWeight (Real.exp x) * (eulerHomogOp^[1] h) (Real.exp x)) =
        fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 := by
      ext x
      rw [hh_der (Real.exp x) (Real.exp_pos x), logWeight_exp]
      field_simp [(by positivity : 0 < 1 + x ^ 2).ne']
    have huc : UniformContinuous (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2) := by
      let g : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2) ^ 2
      have hderiv : ∀ x : ℝ, HasDerivAt g (-4 * x / (1 + x ^ 2) ^ 3) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
          convert (((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)).pow 2 using 1
          simp only [Nat.reduceSub, pow_one, Pi.pow_apply]; ring
        have hpos : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
        convert (h1.inv hpos).const_mul 1 using 1
        · ext t; simp [g]
        · field_simp [(by positivity : 0 < 1 + x ^ 2).ne']; ring
      have hbound : ∀ x : ℝ, ‖-4 * x / (1 + x ^ 2) ^ 3‖ ≤ 4 := fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3),
          div_le_iff₀ (by positivity : 0 < (1 + x ^ 2) ^ 3)]
        have hax : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
        have h13 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by
          calc 1 + x ^ 2 ≤ (1 + x ^ 2) * (1 + x ^ 2) ^ 2 :=
                le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg x])
            _ = (1 + x ^ 2) ^ 3 := by ring
        rw [abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left (hax.trans h13) (by norm_num)
      exact (lipschitzWith_of_nnNorm_deriv_le (C := (4 : NNReal))
        (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv x).deriv]
          exact (hbound x).trans_eq (by norm_num)).uniformContinuous
    have hlog_uc : IsLogUniformContinuous (fun z : ℝ ↦ logWeight z * (eulerHomogOp^[1] h) z) :=
      (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).mpr (hcomp_eq ▸ huc)
    have hbdd : IsBoundedOnPos (fun z : ℝ ↦ logWeight z * (eulerHomogOp^[1] h) z) := by
      refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
      dsimp only
      rw [hh_der z hz, abs_of_nonneg (mul_nonneg (logWeight_pos z).le (logWeight_pos z).le)]
      exact (mul_le_mul_of_nonneg_left (logWeight_le_one z) (logWeight_pos z).le).trans
        ((mul_one _).trans_le (logWeight_le_one z))
    exact ⟨⟨hlog_uc, hbdd⟩, hder_nn⟩
  have hm_pos : 0 < m := by positivity
  have hm_ge1 : 1 ≤ m := by dsimp [m]; norm_num
  have hmod_le : weightedLogModulus (eulerHomogOp^[1] h) (1 / m) ≤ 2 / m := by
    refine csSup_le ⟨0, 1, 1, zero_lt_one, zero_lt_one,
      by simp only [Real.log_one, abs_zero, one_div, inv_nonneg]; positivity, by simp⟩ ?_
    rintro y ⟨z, u, hz, hu, hlog_u, rfl⟩
    have huz : 0 < u * z := mul_pos hu hz
    rw [hh_der (u * z) huz, hh_der z hz, logWeight_apply, logWeight_apply,
      Real.log_mul hu.ne' hz.ne']
    have h1uz : 0 < 1 + (Real.log u + Real.log z) ^ 2 := by positivity
    have h1z : 0 < 1 + Real.log z ^ 2 := by positivity
    have hsub : 1 / (1 + (Real.log u + Real.log z) ^ 2) - 1 / (1 + Real.log z ^ 2) =
        -(Real.log u * (Real.log u + 2 * Real.log z)) /
          ((1 + (Real.log u + Real.log z) ^ 2) * (1 + Real.log z ^ 2)) := by
      field_simp [h1uz.ne', h1z.ne']; ring
    have hdiff : |1 / (1 + (Real.log u + Real.log z) ^ 2) - 1 / (1 + Real.log z ^ 2)| =
        |Real.log u| * |Real.log u + 2 * Real.log z| /
          ((1 + (Real.log u + Real.log z) ^ 2) * (1 + Real.log z ^ 2)) := by
      rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos h1uz h1z)]
    have hlin : |Real.log u + 2 * Real.log z| ≤ 2 * (1 + Real.log z ^ 2) := by
      have hu1 : |Real.log u| ≤ 1 := hlog_u.trans (div_le_one_of_le₀ hm_ge1 hm_pos.le)
      have h2z : 2 * |Real.log z| ≤ 1 + Real.log z ^ 2 := by
        nlinarith [sq_nonneg (|Real.log z| - 1), sq_abs (Real.log z)]
      calc |Real.log u + 2 * Real.log z| ≤ |Real.log u| + |2 * Real.log z| := abs_add_le _ _
        _ = |Real.log u| + 2 * |Real.log z| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ 1 + (1 + Real.log z ^ 2) := add_le_add hu1 h2z
        _ ≤ 2 * (1 + Real.log z ^ 2) := by nlinarith [sq_nonneg (Real.log z)]
    rw [hdiff, div_div]
    have hden_ge : 1 + Real.log z ^ 2 ≤
        (1 + (Real.log u + Real.log z) ^ 2) * (1 + Real.log z ^ 2) *
          ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)) := by
      have h1 : 1 ≤ 1 + (Real.log u + Real.log z) ^ 2 := by nlinarith
      have h23 : 1 ≤ (1 + Real.log z ^ 2) * (1 + Real.log u ^ 2) :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
      have hmul := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1 h23) h1z.le
      linarith
    calc |Real.log u| * |Real.log u + 2 * Real.log z| /
          ((1 + (Real.log u + Real.log z) ^ 2) * (1 + Real.log z ^ 2) *
            ((1 + Real.log z ^ 2) * (1 + Real.log u ^ 2)))
        ≤ |Real.log u| * (2 * (1 + Real.log z ^ 2)) / (1 + Real.log z ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlin (abs_nonneg _)) h1z hden_ge
      _ = 2 * |Real.log u| := by field_simp [h1z.ne']
      _ ≤ 2 * (1 / m) := by gcongr
      _ = 2 / m := by ring
  have hrhs_lt : rhs < 1 / 10 := by
    have hA0_1 : discreteAlgMoment ϰ 0 ((1 : ℝ) ^ m) = 1 := by
      simpa using (hk3 1 zero_lt_one).1
    have hw_nn : 0 ≤ weightedLogModulus (eulerHomogOp^[1] h) (1 / m) :=
      weightedLogModulus_nonneg _ (by positivity)
    have hm0_nn : 0 ≤ discreteAbsMoment ϰ 0 := discreteAbsMoment_nonneg _ _
    have hm1_nn : 0 ≤ discreteAbsMoment ϰ 1 := discreteAbsMoment_nonneg _ _
    have hm6_nn : 0 ≤ discreteAbsMoment ϰ (1 + 5 : ℕ) := discreteAbsMoment_nonneg _ _
    dsimp only [rhs]; rw [hA0_1, Real.log_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self,
      zpow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hsum_le : discreteAbsMoment ϰ 0 / (1 + 1) + 2 ^ 5 * discreteAbsMoment ϰ 0 / (1 + 6) +
        discreteAbsMoment ϰ 1 + 2 ^ 5 * discreteAbsMoment ϰ (1 + 5 : ℕ) ≤ 2100 := by
      calc discreteAbsMoment ϰ 0 / (1 + 1) + 2 ^ 5 * discreteAbsMoment ϰ 0 / (1 + 6) +
            discreteAbsMoment ϰ 1 + 2 ^ 5 * discreteAbsMoment ϰ (1 + 5 : ℕ)
          ≤ 1 / (1 + 1) + 2 ^ 5 * 1 / (1 + 6) + 2 + 2 ^ 5 * 64 := by gcongr
        _ ≤ 2100 := by norm_num
    rw [show (2 : ℝ) ^ (1 + 5) = 64 by norm_num]
    calc 64 * weightedLogModulus (eulerHomogOp^[1] h) (1 / m) *
          (discreteAbsMoment ϰ 0 / (1 + 1) + 2 ^ 5 * discreteAbsMoment ϰ 0 / (1 + 6) +
            discreteAbsMoment ϰ 1 + 2 ^ 5 * discreteAbsMoment ϰ (1 + 5 : ℕ))
        ≤ 64 * (2 / m) * 2100 := by gcongr
      _ < 1 / 10 := by dsimp [m]; norm_num
  have hden_1 : sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * (1 : ℝ) ^ m)) = 1 := by
    simpa [discreteAlgMoment_zero] using (hk3 ((1 : ℝ) ^ m) (Real.rpow_pos_of_pos zero_lt_one m)).1
  have harctan_le : ∀ v : ℝ, 0 ≤ v → Real.arctan v ≤ v := fun v hv ↦ by
    have hmvt := image_sub_le_mul_sub_of_deriv_le Real.differentiable_arctan (C := (1 : ℝ))
      (fun t ↦ by
        rw [(Real.hasDerivAt_arctan t).deriv]
        exact div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity))
      hv
    simpa using hmvt
  have harctan_ge : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → (4 / 5 : ℝ) * v ≤ Real.arctan v :=
      fun v hv0 hv1 ↦ by
    have hint_at : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) volume 0 v :=
      (Continuous.div continuous_const (by fun_prop)
        fun t ↦ by positivity).intervalIntegrable _ _
    have heq : ∫ t in (0 : ℝ)..v, 1 / (1 + t ^ 2) = Real.arctan v :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_arctan t) hint_at).trans (by simp)
    have hmono : ∫ _ in (0 : ℝ)..v, (4 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..v, 1 / (1 + t ^ 2) :=
      intervalIntegral.integral_mono_on hv0 intervalIntegrable_const hint_at fun t ht ↦ by
        have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        rw [le_div_iff₀ (by positivity)]; linarith
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith
  have hint_j0_lb : 2 + 2 / (5 * m) ≤ m * ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) := by
    have hint_c : IntervalIntegrable (fun v : ℝ ↦ (2 : ℝ) + (4 / 5) * v) volume 0 (1 / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_h : IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume 0 (1 / m) :=
      ((hh_diff.continuousOn).comp_continuous Real.continuous_exp
        Real.exp_pos).intervalIntegrable _ _
    have hmono : ∫ v in (0 : ℝ)..1 / m, ((2 : ℝ) + (4 / 5) * v) ≤
        ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) := by
      refine intervalIntegral.integral_mono_on (by positivity) hint_c hint_h fun v hv ↦ ?_
      have hv12 : v ≤ 1 / 2 := hv.2.trans (by dsimp [m]; norm_num)
      dsimp only [h, errataStrictVoronovskajaFunc]; rw [Real.log_exp]
      linarith [harctan_ge v hv.1 hv12]
    have hexact : ∫ v in (0 : ℝ)..1 / m, ((2 : ℝ) + (4 / 5) * v) = 2 / m + 2 / (5 * m ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ ↦ 2 * v + (2 / 5) * v ^ 2)
        (fun v _ ↦ by
          convert ((hasDerivAt_id' v).const_mul 2).add
            (((hasDerivAt_id' v).pow 2).const_mul (2 / 5)) using 1
          simp only [Nat.reduceSub, pow_one]; ring)
        hint_c]
      ring
    rw [hexact] at hmono
    calc
      2 + 2 / (5 * m) = m * (2 / m + 2 / (5 * m ^ 2)) := by field_simp [hm_pos.ne']
      _ ≤ m * ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) :=
            mul_le_mul_of_nonneg_left hmono hm_pos.le
  have hint_j0_ub : m * ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) ≤ 2 + 1 / (2 * m) := by
    have hint_h : IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume 0 (1 / m) :=
      ((hh_diff.continuousOn).comp_continuous Real.continuous_exp
        Real.exp_pos).intervalIntegrable _ _
    have hint_c : IntervalIntegrable (fun v : ℝ ↦ (2 : ℝ) + v) volume 0 (1 / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hmono : ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) ≤
        ∫ v in (0 : ℝ)..1 / m, ((2 : ℝ) + v) := by
      refine intervalIntegral.integral_mono_on (by positivity) hint_h hint_c fun v hv ↦ ?_
      dsimp only [h, errataStrictVoronovskajaFunc]; rw [Real.log_exp]
      linarith [harctan_le v hv.1]
    have hexact : ∫ v in (0 : ℝ)..1 / m, ((2 : ℝ) + v) = 2 / m + 1 / (2 * m ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ ↦ 2 * v + v ^ 2 / 2)
        (fun v _ ↦ by
          convert ((hasDerivAt_id' v).const_mul 2).add
            (((hasDerivAt_id' v).pow 2).div_const 2) using 1
          simp only [Nat.reduceSub, pow_one]; ring)
        hint_c]
      ring
    rw [hexact] at hmono
    calc
      m * ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) ≤ m * (2 / m + 1 / (2 * m ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono hm_pos.le
      _ = 2 + 1 / (2 * m) := by field_simp [hm_pos.ne']
  have hterm_ub : ∀ j : ℤ, ϰ (Real.exp (-j) * (1 : ℝ) ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) ≤ 2 + 1 / (2 * m) := by
    intro j
    have hint_h : IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      ((hh_diff.continuousOn).comp_continuous Real.continuous_exp
        Real.exp_pos).intervalIntegrable _ _
    have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
    by_cases hj0 : j = 0
    · subst hj0
      have hk_1 : ϰ (Real.exp (-(0 : ℤ)) * (1 : ℝ) ^ m) = 1 := by
        simp [ϰ, errataStrictVoronovskajaKernel, Real.one_le_exp zero_le_one]
      rw [hk_1, one_mul]
      simpa using hint_j0_ub
    · by_cases hjm1 : j = -1
      · subst hjm1
        have hk_1 : ϰ (Real.exp (-(-1 : ℤ)) * (1 : ℝ) ^ m) = 1 := by
          simp [ϰ, errataStrictVoronovskajaKernel, Real.one_le_exp zero_le_one]
        have hint_le2 : m * ∫ v in ((-1 : ℤ) : ℝ) / m..(((-1 : ℤ) : ℝ) + 1) / m,
            h (Real.exp v) ≤ 2 := by
          have hmono : ∫ v in (-1 : ℝ) / m..0, h (Real.exp v) ≤ ∫ _ in (-1 : ℝ) / m..0, (2 : ℝ) :=
            intervalIntegral.integral_mono_on (by rw [neg_div]; linarith [one_div_pos.mpr hm_pos])
              (by simpa using hint_h) intervalIntegrable_const fun v hv ↦ by
              dsimp only [h, errataStrictVoronovskajaFunc]; rw [Real.log_exp]
              have : Real.arctan v ≤ 0 := Real.arctan_le_zero.mpr hv.2
              linarith
          have hex2 : ∫ _ in (-1 : ℝ) / m..0, (2 : ℝ) = 2 / m := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hm_le : m * ∫ v in (-1 : ℝ) / m..0, h (Real.exp v) ≤ m * (2 / m) :=
            mul_le_mul_of_nonneg_left (hmono.trans_eq hex2) hm_pos.le
          have hm2 : m * (2 / m) = 2 := by field_simp [hm_pos.ne']
          simpa using hm_le.trans_eq hm2
        rw [hk_1, one_mul]
        exact hint_le2.trans (by linarith [show (0 : ℝ) ≤ 1 / (2 * m) by positivity])
      · by_cases h12 : j = 1 ∨ j = 2
        · have hk_le : ϰ (Real.exp (-j) * (1 : ℝ) ^ m) ≤ 1 / 4 := by
            dsimp only [ϰ, errataStrictVoronovskajaKernel]
            rcases h12 with rfl | rfl
            · have hnot1 : ¬ (1 ≤ Real.exp (-(1 : ℤ)) * (1 : ℝ) ^ m ∧
                  Real.exp (-(1 : ℤ)) * (1 : ℝ) ^ m ≤ Real.exp 1) := by simp
              have hmem2 : Real.exp (-2) ≤ Real.exp (-(1 : ℤ)) * (1 : ℝ) ^ m ∧
                  Real.exp (-(1 : ℤ)) * (1 : ℝ) ^ m ≤ Real.exp (-1) := by simp [Real.exp_le_exp]
              simp only [hnot1, hmem2, ↓reduceIte]
              have : Real.log (Real.exp (-(1 : ℤ)) * (1 : ℝ) ^ m) = -1 := by simp
              rw [this]; norm_num
            · have hnot1 : ¬ (1 ≤ Real.exp (-(2 : ℤ)) * (1 : ℝ) ^ m ∧
                  Real.exp (-(2 : ℤ)) * (1 : ℝ) ^ m ≤ Real.exp 1) := by simp
              have hmem2 : Real.exp (-2) ≤ Real.exp (-(2 : ℤ)) * (1 : ℝ) ^ m ∧
                  Real.exp (-(2 : ℤ)) * (1 : ℝ) ^ m ≤ Real.exp (-1) := by simp [Real.exp_le_exp]
              simp only [hnot1, hmem2, ↓reduceIte]
              have : Real.log (Real.exp (-(2 : ℤ)) * (1 : ℝ) ^ m) = -2 := by simp
              rw [this]; norm_num
          have hint_le4 : m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v) ≤ 4 := by
            have hmono : ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v) ≤
                ∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, (4 : ℝ) :=
              intervalIntegral.integral_mono_on hab hint_h intervalIntegrable_const fun v _ ↦ by
                dsimp only [h, errataStrictVoronovskajaFunc]
                have hlt := Real.arctan_lt_pi_div_two (Real.log (Real.exp v))
                have hpi := Real.pi_le_four
                linarith
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring] at hmono
            calc
              m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v) ≤
                  m * (1 / m * 4) := mul_le_mul_of_nonneg_left hmono hm_pos.le
              _ = 4 := by field_simp [hm_pos.ne']
          have hint_nn : 0 ≤ m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v) := by
            refine mul_nonneg hm_pos.le (intervalIntegral.integral_nonneg hab fun v _ ↦ ?_)
            exact (hh_pos _ (Real.exp_pos v)).le
          nlinarith [show (0 : ℝ) ≤ 1 / (2 * m) by positivity]
        · have hk_0 : ϰ (Real.exp (-j) * (1 : ℝ) ^ m) = 0 := by
            by_contra hne
            rcases hϰ_supp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [Real.one_rpow, mul_one, Real.one_le_exp_iff, Real.exp_le_exp] at h1 h2
              have hj_le : j ≤ 0 := by exact_mod_cast (by linarith : (j : ℝ) ≤ 0)
              have hj_ge : -1 ≤ j := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ (j : ℝ))
              omega
            · simp only [Real.one_rpow, mul_one, Real.exp_le_exp] at h1 h2
              have hj_le : j ≤ 2 := by exact_mod_cast (by linarith : (j : ℝ) ≤ 2)
              have hj_ge : 1 ≤ j := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (j : ℝ))
              omega
          rw [hk_0, zero_mul]; positivity
  have hop_lb : 2 + 2 / (5 * m) ≤ maxProdKantorovich ϰ h m 1 := by
    rw [maxProdKantorovich_eq, hden_1, div_one]
    have hbdd : BddAbove (range fun j : ℤ ↦ ϰ (Real.exp (-j) * (1 : ℝ) ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) :=
      ⟨2 + 1 / (2 * m), forall_mem_range.mpr hterm_ub⟩
    have h0_eq : ϰ (Real.exp (-(0 : ℤ)) * (1 : ℝ) ^ m) *
        (m * ∫ v in ((0 : ℤ) : ℝ) / m..(((0 : ℤ) : ℝ) + 1) / m, h (Real.exp v)) =
        m * ∫ v in (0 : ℝ)..1 / m, h (Real.exp v) := by
      simp [ϰ, errataStrictVoronovskajaKernel, Real.one_le_exp zero_le_one]
    exact (hint_j0_lb.trans_eq h0_eq.symm).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hop_ub : maxProdKantorovich ϰ h m 1 ≤ 2 + 1 / (2 * m) := by
    rw [maxProdKantorovich_eq, hden_1, div_one]
    exact csSup_le (range_nonempty _) (forall_mem_range.mpr hterm_ub)
  have hscaled_lb : 2 / 5 ≤ m * (maxProdKantorovich ϰ h m 1 - h 1) := by
    have hh1 : h 1 = 2 := by simp [h, errataStrictVoronovskajaFunc]
    rw [hh1]
    calc
      2 / 5 = m * (2 + 2 / (5 * m) - 2) := by
        rw [add_sub_cancel_left]; field_simp [hm_pos.ne']
      _ ≤ m * (maxProdKantorovich ϰ h m 1 - 2) := by gcongr
  have hscaled_ub : m * (maxProdKantorovich ϰ h m 1 - h 1) ≤ 1 / 2 := by
    have hh1 : h 1 = 2 := by simp [h, errataStrictVoronovskajaFunc]
    rw [hh1]
    calc
      m * (maxProdKantorovich ϰ h m 1 - 2) ≤ m * (2 + 1 / (2 * m) - 2) := by gcongr
      _ = 1 / 2 := by rw [add_sub_cancel_left]; field_simp [hm_pos.ne']
  have hA0_1 : discreteAlgMoment ϰ 0 ((1 : ℝ) ^ m) = 1 :=
    (hk3 ((1 : ℝ) ^ m) (Real.rpow_pos_of_pos zero_lt_one m)).1
  have hA1_1 : discreteAlgMoment ϰ 1 ((1 : ℝ) ^ m) = 1 / 4 :=
    (hk3 ((1 : ℝ) ^ m) (Real.rpow_pos_of_pos zero_lt_one m)).2
  have hder_1 : eulerHomogOp^[1] h 1 = 1 := by
    rw [hh_der 1 zero_lt_one, logWeight_one]
  refine ⟨hϰ_meas, fun u _ ↦ (hϰ_bounds u).1, h0, h6m, hζ, hk3, hh_pos, hh_diff, hder_wl, ?_, ?_⟩
  · rw [hA0_1, hA1_1, hder_1]
    norm_num
    have hge : (3 / 20 : ℝ) ≤ |m * (maxProdKantorovich ϰ h m 1 - h 1) - 1 / 4| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  · rw [hA0_1, hder_1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, tsub_zero, Nat.reduceSub,
      Nat.reduceAdd, pow_zero, Nat.factorial_one, div_one, one_mul, mul_one]
    rw [hA0_1, hA1_1]
    have hge : (1 / 4 : ℝ) ≤ |m * (maxProdKantorovich ϰ h m 1 - h 1) - (1 / 2 + 1 / 4)| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    linarith

private lemma contDiffOn_testFuncTwo : ContDiffOn ℝ 1 testFuncTwo (Ioi 0) := by
  rw [testFuncTwo_def]
  exact Real.contDiffOn_log.comp (contDiffOn_const.add contDiffOn_id) fun x hx ↦
    (by simp only [mem_Ioi] at hx; linarith : 0 < 1 + x).ne'

private lemma eulerHomogOp_testFuncTwo {x : ℝ} (hx : 0 < x) :
    (eulerHomogOp^[1] testFuncTwo) x = x / (1 + x) := by
  rw [Function.iterate_one, eulerHomogOp_apply, smul_eq_mul, testFuncTwo_def]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log (by linarith : 1 + x ≠ 0)).comp x ((hasDerivAt_id' x).const_add (1 : ℝ))
  rw [hd.deriv]; ring

private lemma isWeightedBounded_eulerHomogOp_testFuncTwo :
    IsWeightedBounded (eulerHomogOp^[1] testFuncTwo) := by
  refine isWeightedBounded_of_isBoundedOnPos ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [eulerHomogOp_testFuncTwo hx, abs_of_nonneg (by positivity)]
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- **Theorem 3.4 non-vacuity instantiation (`voronovskaja_maxProdKantorovich_upper`)**:
jointly inhabits all hypotheses of `voronovskaja_maxProdKantorovich_upper` on `ϰ = mellinBSpline 3`,
`h = testFuncTwo` (`log(1 + z)`), and `n = 1` for every `m ≥ 1` and `z > 0`. -/
theorem voronovskaja_maxProdKantorovich_upper_mellinBSpline_three_testFuncTwo
    {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z) :
    m * (maxProdKantorovich (mellinBSpline 3) testFuncTwo m z - testFuncTwo z) -
      (1 / discreteAlgMoment (mellinBSpline 3) 0 (z ^ m)) *
        ((eulerHomogOp^[1] testFuncTwo z / ((Nat.factorial 1 : ℝ) * m ^ (1 - 1))) *
          ∑ l ∈ Finset.range (1 + 1),
            (Nat.choose 1 l : ℝ) * discreteAlgMoment (mellinBSpline 3) l (z ^ m) /
              ((1 - l : ℕ) + 1 : ℝ)) ≤
      (2 ^ (1 + 5) /
          (discreteAlgMoment (mellinBSpline 3) 0 (z ^ m) * m ^ ((1 : ℤ) - 1) *
            (Nat.factorial 1 : ℝ))) *
        (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[1] testFuncTwo) (1 / m) *
        (discreteAbsMoment (mellinBSpline 3) 0 / ((1 : ℝ) + 1) +
          2 ^ 5 * discreteAbsMoment (mellinBSpline 3) 0 / ((1 : ℝ) + 6) +
          discreteAbsMoment (mellinBSpline 3) 1 +
          2 ^ 5 * discreteAbsMoment (mellinBSpline 3) (1 + 5 : ℕ)) := by
  have hA0_pos : 0 < discreteAlgMoment (mellinBSpline 3) 0 (z ^ m) := by
    rw [discreteAlgMoment_zero]
    have hinf := kernelIccInf_mellinBSpline_three
    have hle := kernelIccInf_le_sSup_univ (bddBelow_mellinBSpline_Icc (n := 3) (by decide))
      (hasFiniteDiscreteMoment_mellinBSpline (n := 3) (by decide) le_rfl) (z := z) (m := m) hz
      (by linarith)
    linarith
  have hder_nn : ∀ r ∈ Finset.Icc 1 1, 0 ≤ (eulerHomogOp^[r] testFuncTwo) z := fun r hr ↦ by
    have hr1 : r = 1 := by have := Finset.mem_Icc.mp hr; omega
    subst hr1; rw [eulerHomogOp_testFuncTwo hz]; positivity
  have hmain := voronovskaja_maxProdKantorovich_upper (n := 1) (by decide)
    (fun u _ ↦ mellinBSpline_nonneg (n := 3) (by decide) u)
    (hasFiniteDiscreteMoment_mellinBSpline (n := 3) (by decide) le_rfl)
    (hasFiniteDiscreteMoment_mellinBSpline (n := 3) (by decide) (by norm_num))
    (fun x hx ↦ testFuncTwo_nonneg hx) contDiffOn_testFuncTwo
    isWeightedBounded_eulerHomogOp_testFuncTwo hm hz hA0_pos hder_nn
  simpa only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] using hmain

/-- **Theorem 3.4 non-vacuity instantiation (`voronovskaja_linearKantorovich`)**:
jointly inhabits all hypotheses of `voronovskaja_linearKantorovich` on `ϰ = mellinBSpline 3`,
`h = testFuncTwo` (`log(1 + z)`), and `n = 1` for every `m ≥ 1` and `z > 0`. -/
theorem voronovskaja_linearKantorovich_mellinBSpline_three_testFuncTwo
    {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z) :
    |m * (linearKantorovich (mellinBSpline 3) testFuncTwo m z - testFuncTwo z) -
      ((eulerHomogOp^[1] testFuncTwo z / ((Nat.factorial 1 : ℝ) * m ^ (1 - 1))) *
        ∑ l ∈ Finset.range (1 + 1),
          (Nat.choose 1 l : ℝ) * linearAlgMoment (mellinBSpline 3) l (z ^ m) /
            ((1 - l : ℕ) + 1 : ℝ))| ≤
      (2 ^ (1 + 5) / (m ^ ((1 : ℤ) - 1) * (Nat.factorial 1 : ℝ))) *
        (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[1] testFuncTwo) (1 / m) *
        (linearAbsMoment (mellinBSpline 3) 0 (z ^ m) / ((1 : ℝ) + 1) +
          2 ^ 5 * linearAbsMoment (mellinBSpline 3) 0 (z ^ m) / ((1 : ℝ) + 6) +
          linearAbsMoment (mellinBSpline 3) 1 (z ^ m) +
          2 ^ 5 * linearAbsMoment (mellinBSpline 3) (1 + 5) (z ^ m)) := by
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hA0_one : linearAlgMoment (mellinBSpline 3) 0 (z ^ m) = 1 := by
    change (∑' j : ℤ, mellinBSpline 3 (Real.exp (-j) * z ^ m) *
      ((j : ℝ) - Real.log (z ^ m)) ^ 0) = 1
    simp only [pow_zero, mul_one]
    exact tsum_mellinBSpline_three hzm
  have hfin_supp : ∀ (g : ℤ → ℝ),
      Summable fun j : ℤ ↦ mellinBSpline 3 (Real.exp (-j) * z ^ m) * g j := fun g ↦ by
    let S : Finset ℤ := Finset.Icc (⌊m * Real.log z⌋ - 2) (⌈m * Real.log z⌉ + 2)
    refine summable_of_ne_finset_zero (s := S) fun j hj ↦ ?_
    have hj_not : ¬ (⌊m * Real.log z⌋ - 2 ≤ j ∧ j ≤ ⌈m * Real.log z⌉ + 2) := by
      simpa [S, Finset.mem_Icc] using hj
    have hlog_eq : Real.log (Real.exp (-j) * z ^ m) = m * Real.log z - (j : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hzm.ne', Real.log_exp, Real.log_rpow hz]; ring
    have hge32 : (3 : ℝ) / 2 ≤ |Real.log (Real.exp (-j) * z ^ m)| := by
      rw [hlog_eq]
      rcases lt_or_ge j (⌊m * Real.log z⌋ - 2) with hlt | hge
      · have hle : (j : ℝ) ≤ (⌊m * Real.log z⌋ : ℝ) - 3 := by
          exact_mod_cast (by omega : j ≤ ⌊m * Real.log z⌋ - 3)
        have hfl : (⌊m * Real.log z⌋ : ℝ) ≤ m * Real.log z := Int.floor_le _
        exact le_abs.mpr (Or.inl (by linarith))
      · have hgt : ⌈m * Real.log z⌉ + 2 < j := by omega
        have hge' : (⌈m * Real.log z⌉ : ℝ) + 3 ≤ (j : ℝ) := by
          exact_mod_cast (by omega : ⌈m * Real.log z⌉ + 3 ≤ j)
        have hce : m * Real.log z ≤ (⌈m * Real.log z⌉ : ℝ) := Int.le_ceil _
        exact le_abs.mpr (Or.inr (by linarith))
    have h0 : mellinBSpline 3 (Real.exp (-j) * z ^ m) = 0 :=
      cardinalBSpline_eq_zero_of_le_abs (n := 3) (by decide) (by simpa using hge32)
    rw [h0, zero_mul]
  have hsumm : ∀ k ≤ 1, Summable fun j : ℤ ↦
      mellinBSpline 3 (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ k := fun k _ ↦
    hfin_supp _
  have hsumm_abs : ∀ k ≤ 1 + 5, Summable fun j : ℤ ↦
      |mellinBSpline 3 (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ k := fun k _ ↦ by
    have h := hfin_supp (fun j ↦ |(j : ℝ) - m * Real.log z| ^ k)
    simpa only [abs_of_nonneg (mellinBSpline_nonneg (n := 3) (by decide) _)] using h
  have hsumm_rem : Summable fun j : ℤ ↦
      mellinBSpline 3 (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
          mellinTaylorRemainder testFuncTwo 1 z (Real.exp v)) :=
    hfin_supp _
  have hmain := voronovskaja_linearKantorovich (n := 1) (by decide)
    (fun u _ ↦ mellinBSpline_nonneg (n := 3) (by decide) u)
    contDiffOn_testFuncTwo isWeightedBounded_eulerHomogOp_testFuncTwo
    hm hz hA0_one hsumm hsumm_abs hsumm_rem
  simpa only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] using hmain

end Papers.arxiv_2504_19668
