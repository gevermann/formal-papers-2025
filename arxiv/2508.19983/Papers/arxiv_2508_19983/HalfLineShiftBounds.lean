module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.HalfLineSpectralGeometry

import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Half-Line Contour-Shift Identities and Uniform Vertical-Line Bounds

This module establishes the Cauchy contour-shift identities and uniform exponential-in-$k, t$
vertical-line bounds needed to derive the Section 5 asymptotic theorems of E. Franco and
J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic proofreading*
(`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceEll_supercrit_gt`: exact three-pole
  evaluation of $\ell_k(t)$ along $\mathrm{Re}(z) = \delta > z_A$ in the supercritical regime.
- `Papers.arxiv_2508_19983.halfLaplaceHExt`,
  `Papers.arxiv_2508_19983.halfLaplaceHExt_eq_halfLaplaceH`: analytic continuation of
  $\hat{h}_k(z)$ across $z_B = -e^\sigma$ with $O(|y|^{-3})$ vertical decay.
- `Papers.arxiv_2508_19983.exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le`,
  `Papers.arxiv_2508_19983.verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero`,
  `Papers.arxiv_2508_19983.verticalLineIntegral_cexp_halfLaplaceHExt_shift_poleS_norm`:
  uniform-in-$(k, t)$ line-integral bounds and residue shifts for $\hat{h}_k$.
- `Papers.arxiv_2508_19983.exists_norm_verticalLineIntegral_cexp_halfLaplaceCExt_le`,
  `Papers.arxiv_2508_19983.verticalLineIntegral_cexp_halfLaplaceCExt_shift_zero_crit`,
  `Papers.arxiv_2508_19983.verticalLineIntegral_cexp_halfLaplaceCExt_shift_poleS_norm`:
  uniform-in-$(k, t)$ line-integral bounds and critical residue evaluation at $z = 0$ (yielding the
  linear-in-$k$ growth term missing in `main.tex`).

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1344–1455,
1508–1637, 1662–1709): Bromwich contour shifting and remainder estimates on $\hat{h}_k$ and
$\hat{n}_k$.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

/-! ### Supercritical Evaluation of $\ell_k(t)$ Right of $z_A$ -/

section EllSupercritGt

private lemma verticalIntegrable_of_strip_decay {f : ℂ → ℂ} {x C : ℝ} (hC : 0 ≤ C)
    (hcont : Continuous fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I))
    (hdecay : ∀ y : ℝ, 1 ≤ |y| → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ 2) :
    Complex.VerticalIntegrable f x := by
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn hne hcont.norm.continuousOn
  set M₀ : ℝ := ‖f ((x : ℂ) + (y₀ : ℂ) * I)‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  refine verticalIntegrable_of_continuous_norm_le_div_one_add_sq hcont (C := max (2 * C) (2 * M₀))
    fun y ↦ ?_
  by_cases hy : 1 ≤ |y|
  · have hy2_ge1 : 1 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact one_le_pow₀ hy
    have h1 : 1 + y ^ 2 ≤ 2 * |y| ^ 2 := by rw [sq_abs]; linarith
    have hy2 : 0 < |y| ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hy)
    calc ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ 2 := hdecay y hy
      _ ≤ (2 * C) / (1 + y ^ 2) := by
          rw [div_le_div_iff₀ hy2 (by positivity)]
          nlinarith
      _ ≤ max (2 * C) (2 * M₀) / (1 + y ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hle1 : |y| ≤ 1 := le_of_not_ge hy
    have hmem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hle1
    have hy2_le1 : y ^ 2 ≤ 1 := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg y, hle1]
    have h1 : 1 + y ^ 2 ≤ 2 := by linarith
    calc ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ M₀ := hy₀ hmem
      _ ≤ (2 * M₀) / (1 + y ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ max (2 * C) (2 * M₀) / (1 + y ^ 2) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_verticalLineIntegral_le_of_mul_inv_add_sq {f : ℂ → ℂ} {x A m : ℝ}
    (hm : 0 < m)
    (hbd : ∀ y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ A / (m ^ 2 + y ^ 2)) :
    ‖verticalLineIntegral x f‖ ≤
      (1 / (2 * Real.pi)) * (A * (m⁻¹ * ∫ u : ℝ, (1 + u ^ 2)⁻¹)) := by
  set I₀ : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hint_sq : Integrable fun y : ℝ ↦ A / (m ^ 2 + y ^ 2) := by
    have h1 : (fun y : ℝ ↦ A / (m ^ 2 + y ^ 2)) =
        fun y : ℝ ↦ (A * m⁻¹ ^ 2) * (1 + (m⁻¹ * y) ^ 2)⁻¹ := by
      ext y; field_simp [hm.ne']
    rw [h1]
    exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hm.ne')).const_mul _
  have hcomp : (∫ y : ℝ, A / (m ^ 2 + y ^ 2)) = A * (m⁻¹ * I₀) := by
    have hsc := MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ (m ^ 2 + y ^ 2)⁻¹) m
    have hl : (fun u : ℝ ↦ (m ^ 2 + (m * u) ^ 2)⁻¹) =
        fun u : ℝ ↦ (m⁻¹ ^ 2) * (1 + u ^ 2)⁻¹ := by
      ext u; field_simp [hm.ne']
    rw [hl, integral_const_mul, abs_of_pos (inv_pos.mpr hm), smul_eq_mul] at hsc
    have hI : (∫ y : ℝ, (m ^ 2 + y ^ 2)⁻¹) = m⁻¹ * I₀ := by
      calc (∫ y : ℝ, (m ^ 2 + y ^ 2)⁻¹)
          = m * (m⁻¹ * ∫ y : ℝ, (m ^ 2 + y ^ 2)⁻¹) := by field_simp [hm.ne']
        _ = m * (m⁻¹ ^ 2 * I₀) := by rw [← hsc]
        _ = m⁻¹ * I₀ := by field_simp [hm.ne']
    simp_rw [div_eq_mul_inv, integral_const_mul, hI]
  rw [verticalLineIntegral_def, norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_integral_le_of_norm_le hint_sq (Eventually.of_forall hbd)).trans_eq hcomp

/-- Exact supercritical evaluation of $\ell_k(t)$ along a Bromwich line $\delta > z_A$
($\Delta > \Delta_c$, $t \ge 0$), picking up all three poles $0$, $z_S$, and $z_A$. -/
theorem bromwichHalfPlaneReal_halfLaplaceEll_supercrit_gt {α E Δ σ δ t : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : critDelta α E σ < Δ) (hAδ : halfPoleA α E Δ σ < δ) (ht : 0 ≤ t)
    (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      Real.exp (-(k : ℝ) * E) * (coeffAZero α E Δ σ * steadySignalFrac E σ +
        Real.exp (halfPoleS E σ * t) *
          ((halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
            ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)) +
        Real.exp (halfPoleA α E Δ σ * t) *
          ((halfPoleA α E Δ σ + Real.exp σ) /
            (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ)))) := by
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set zA : ℝ := halfPoleA α E Δ σ
  set zS : ℝ := halfPoleS E σ
  set δ' : ℝ := zA / 2
  have hδ'0 : 0 < δ' := half_pos hzA_pos
  have hδ'A : δ' < zA := half_lt_self hzA_pos
  have hδ_pos : 0 < δ := hzA_pos.trans hAδ
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
      halfLaplaceSFormula E σ z
  have hF_eq : ∀ z : ℂ,
      (z - (zA : ℂ))⁻¹ * F z = Complex.exp (z * (t : ℂ)) * halfLaplaceEll α E Δ σ k z := by
    intro z; simp only [F, halfLaplaceEll_def, halfCoeffA_def]; ring
  have hF_diff : ∀ z : ℂ, δ' ≤ z.re → z.re ≤ δ → DifferentiableAt ℂ F z := fun z hza _ ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hza; linarith
    have hzS : z ≠ (zS : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith
    have hS_diff : DifferentiableAt ℂ (halfLaplaceSFormula E σ) z := by
      refine (differentiableOn_halfLaplaceSFormula E σ).differentiableAt ?_
      refine (isOpen_compl_iff.mpr (Set.toFinite {0, (zS : ℂ)}).isClosed).mem_nhds ?_
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hz0, hzS⟩
    exact (((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul_const _).mul hS_diff
  have hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, δ' ≤ z.re → z.re ≤ δ → Y ≤ |z.im| → ‖(z - (zA : ℂ))⁻¹ * F z‖ ≤ C / |z.im| ^ 2 := by
    set C : ℝ := Real.exp (δ * t) * Real.exp (-(k : ℝ) * E) * (1 + |zS + Real.exp σ| / δ')
    refine ⟨C, by positivity, 1, le_rfl, fun z hza hzb him ↦ ?_⟩
    have him_pos : 0 < |z.im| ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le him)
    have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (δ * t) := by
      rw [Complex.norm_exp]; simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb ht)
    have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
      rw [Complex.norm_exp]; simp
    have hS_ge : δ' ≤ ‖z - (zS : ℂ)‖ := by
      have hre : δ' ≤ (z - (zS : ℂ)).re := by simp only [sub_re, Complex.ofReal_re]; linarith
      exact hre.trans (Complex.re_le_norm _)
    have hS_pos : 0 < ‖z - (zS : ℂ)‖ := hδ'0.trans_le hS_ge
    have hnum_div : ‖z + Complex.exp (σ : ℂ)‖ / ‖z - (zS : ℂ)‖ ≤
        1 + |zS + Real.exp σ| / δ' := by
      have htri : ‖z + Complex.exp (σ : ℂ)‖ ≤ ‖z - (zS : ℂ)‖ + |zS + Real.exp σ| := by
        calc ‖z + Complex.exp (σ : ℂ)‖
            = ‖(z - (zS : ℂ)) + ((zS + Real.exp σ : ℝ) : ℂ)‖ := by
                congr 1; push_cast [Complex.ofReal_exp]; ring
          _ ≤ ‖z - (zS : ℂ)‖ + ‖((zS + Real.exp σ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖z - (zS : ℂ)‖ + |zS + Real.exp σ| := by rw [Complex.norm_real, Real.norm_eq_abs]
      calc ‖z + Complex.exp (σ : ℂ)‖ / ‖z - (zS : ℂ)‖
          ≤ (‖z - (zS : ℂ)‖ + |zS + Real.exp σ|) / ‖z - (zS : ℂ)‖ :=
            div_le_div_of_nonneg_right htri hS_pos.le
        _ = 1 + |zS + Real.exp σ| / ‖z - (zS : ℂ)‖ := by
            rw [add_div, div_self hS_pos.ne']
        _ ≤ 1 + |zS + Real.exp σ| / δ' := by gcongr
    have hden : |z.im| ^ 2 ≤ ‖z - (zA : ℂ)‖ * ‖z‖ := by
      have h1 : |z.im| ≤ ‖z - (zA : ℂ)‖ := by
        have : (z - (zA : ℂ)).im = z.im := by simp
        exact this ▸ Complex.abs_im_le_norm _
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hz_pos : 0 < ‖z - (zA : ℂ)‖ * ‖z‖ := lt_of_lt_of_le him_pos hden
    rw [norm_mul, norm_inv, show F z = Complex.exp (z * (t : ℂ)) *
        Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
        ((z + Complex.exp (σ : ℂ)) / (z * (z - (zS : ℂ)))) from rfl,
      norm_mul, norm_mul, hexp_E, norm_div, norm_mul]
    calc ‖z - (zA : ℂ)‖⁻¹ * (‖Complex.exp (z * (t : ℂ))‖ * Real.exp (-(k : ℝ) * E) *
            (‖z + Complex.exp (σ : ℂ)‖ / (‖z‖ * ‖z - (zS : ℂ)‖)))
        = ‖Complex.exp (z * (t : ℂ))‖ * Real.exp (-(k : ℝ) * E) *
            (‖z + Complex.exp (σ : ℂ)‖ / ‖z - (zS : ℂ)‖) * (‖z - (zA : ℂ)‖ * ‖z‖)⁻¹ := by
          rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ Real.exp (δ * t) * Real.exp (-(k : ℝ) * E) * (1 + |zS + Real.exp σ| / δ') *
            (|z.im| ^ 2)⁻¹ := by
          gcongr
      _ = C / |z.im| ^ 2 := by simp only [C, div_eq_mul_inv]
  have hint_a : Complex.VerticalIntegrable (fun z ↦ (z - (zA : ℂ))⁻¹ * F z) δ' := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceEll hE hδ'0 hδ'A.ne k
  have hint_b : Complex.VerticalIntegrable (fun z ↦ (z - (zA : ℂ))⁻¹ * F z) δ := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceEll hE hδ_pos hAδ.ne' k
  have hshift := verticalLineIntegral_shift_one_pole (p := (zA : ℂ)) (F := F)
    (by simpa using hδ'A) (by simpa using hAδ) hF_diff hdecay hint_a hint_b
  simp_rw [hF_eq] at hshift
  have hre_shift : bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t -
      bromwichHalfPlaneReal δ' (halfLaplaceEll α E Δ σ k) t = (F (zA : ℂ)).re := by
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def, bromwichHalfPlane_def,
      bromwichHalfPlane_def, ← Complex.sub_re, hshift]
  have hF_re : (F (zA : ℂ)).re = Real.exp (-(k : ℝ) * E) * Real.exp (zA * t) *
      ((zA + Real.exp σ) / (zA * (zA - zS))) := by
    have hc : F (zA : ℂ) = ((Real.exp (-(k : ℝ) * E) * Real.exp (zA * t) *
        ((zA + Real.exp σ) / (zA * (zA - zS))) : ℝ) : ℂ) := by
      simp only [F, halfLaplaceSFormula_def]
      push_cast [Complex.ofReal_exp]; ring
    rw [hc, Complex.ofReal_re]
  have hδ'_val := bromwichHalfPlaneReal_halfLaplaceEll_supercrit hα hE hΔ hδ'0 hδ'A ht k
  linarith [hre_shift, hF_re, hδ'_val]

end EllSupercritGt

/-! ### Analytic Continuation of $\hat{h}_k(z)$ with $O(|y|^{-3})$ Vertical Decay -/

section HalfLaplaceHExtension

/-- Analytic continuation of $\hat{h}_k(z)$ across $z_B = -e^\sigma$:
$$\hat{h}_k^{\mathrm{ext}}(z) = \frac{e^{-k E} \cdot (-\alpha (e^\Delta - 1) (e^E - \varphi(z)))
\varphi(z)^k}{(z - z_A) z (z - z_S)},$$
which is meromorphic on $\mathbb{C} \setminus [z_1^*, z_2]$ with simple poles at $0, z_S, z_A$
and $O(|y|^{-3})$ decay along vertical lines. -/
@[expose] noncomputable def halfLaplaceHExt (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
    (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)) *
    halfPhi α E Δ σ z ^ k /
    ((z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ)))

theorem halfLaplaceHExt_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceHExt α E Δ σ k z =
      Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
        (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
          (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)) *
        halfPhi α E Δ σ z ^ k /
        ((z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ))) := rfl

theorem halfLaplaceHExt_eq_halfLaplaceH {α : ℝ} (hα : 0 < α) {E Δ σ : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzS : z ≠ (halfPoleS E σ : ℂ)) (hzA : z ≠ (halfPoleA α E Δ σ : ℂ))
    (hz : -Real.exp σ < z.re) (k : ℕ) :
    halfLaplaceHExt α E Δ σ k z = halfLaplaceH α E Δ σ k z := by
  have hB := halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ hz
  have hB_id : (1 - halfThetaOne α E Δ σ z) *
      (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z) =
      z + Complex.exp (σ : ℂ) := by
    have hq := halfThetaOne_quadratic hα.ne' E Δ σ z
    rw [halfPhi_def]; rw [halfOmega_def] at hq
    linear_combination hq
  have hratio : (z + Complex.exp (σ : ℂ)) /
      (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ z) =
      1 - halfThetaOne α E Δ σ z := (div_eq_iff hB).mpr hB_id.symm
  have hB_term : (z + Complex.exp (σ : ℂ)) * halfCoeffB α E Δ σ z =
      -(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ z) := by
    rw [halfCoeffB_def, mul_div_left_comm, hratio, halfPhi_def]; ring
  rw [halfLaplaceHExt_def, halfLaplaceH_def, halfCoeffA_def, halfLaplaceSFormula_def, ← hB_term]
  have hD : (z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzA) hz0) (sub_ne_zero.mpr hzS)
  field_simp [sub_ne_zero.mpr hzA, hz0, sub_ne_zero.mpr hzS]

theorem bromwichHalfPlaneReal_halfLaplaceH_eq_HExt {α : ℝ} (hα : 0 < α) {E Δ σ δ t : ℝ}
    (hδ : 0 < δ) (hδA : δ ≠ halfPoleA α E Δ σ) (hE : 0 < E) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ k) t =
      (verticalLineIntegral δ
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def]
  congr 1
  refine verticalLineIntegral_congr fun y ↦ ?_
  set z : ℂ := (δ : ℂ) + (y : ℂ) * I
  have hz_re : z.re = δ := by simp [z]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re; linarith
  have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
    linarith [halfPoleS_neg hE σ]
  have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; exact hδA (hz_re ▸ this)
  have hre : -Real.exp σ < z.re := by linarith [Real.exp_pos σ]
  rw [halfLaplaceHExt_eq_halfLaplaceH hα hz0 hzS hzA hre k]

private lemma differentiableAt_halfOmega_halfSqrtDisc {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {z : ℂ} (hz : halfBranchZ2 α E Δ σ < z.re) :
    DifferentiableAt ℂ (halfOmega α E Δ σ) z ∧
      DifferentiableAt ℂ (halfSqrtDisc α E Δ σ) z := by
  have hnot : z ∉ Complex.ofReal ''
      Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ) := by
    rintro ⟨x, ⟨_, hx2⟩, rfl⟩; simp only [Complex.ofReal_re] at hz; linarith
  have hw_cut : halfRescaledW α E Δ σ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rwa [halfRescaledW_mem_Icc_iff hα E Δ σ z]
  have hd_omega : DifferentiableAt ℂ (halfOmega α E Δ σ) z := by
    rw [show halfOmega α E Δ σ = fun u ↦ u + Complex.exp (σ : ℂ) +
        (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) from
      funext (halfOmega_def α E Δ σ)]
    fun_prop
  have hd_sqrt : DifferentiableAt ℂ (halfSqrtDisc α E Δ σ) z := by
    rw [show halfSqrtDisc α E Δ σ = fun u ↦ 2 * (α : ℂ) *
        Complex.exp (((E + Δ) / 2 : ℝ) : ℂ) * sqrtW2SubOne (halfRescaledW α E Δ σ u) from
      funext (halfSqrtDisc_def α E Δ σ)]
    exact ((differentiableAt_sqrtW2SubOne hw_cut).comp z (hd_omega.div_const _)).const_mul _
  exact ⟨hd_omega, hd_sqrt⟩

theorem differentiableAt_halfPhi {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : halfBranchZ2 α E Δ σ < z.re) : DifferentiableAt ℂ (halfPhi α E Δ σ) z := by
  obtain ⟨hd_omega, hd_sqrt⟩ := differentiableAt_halfOmega_halfSqrtDisc hα E Δ σ hz
  rw [show halfPhi α E Δ σ =
      fun u ↦ (halfOmega α E Δ σ u - halfSqrtDisc α E Δ σ u) / (2 * (α : ℂ)) from
    funext (halfPhi_eq α E Δ σ)]
  exact (hd_omega.sub hd_sqrt).div_const _

theorem differentiableAt_halfPhiTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : halfBranchZ2 α E Δ σ < z.re) : DifferentiableAt ℂ (halfPhiTwo α E Δ σ) z := by
  obtain ⟨hd_omega, hd_sqrt⟩ := differentiableAt_halfOmega_halfSqrtDisc hα E Δ σ hz
  rw [show halfPhiTwo α E Δ σ =
      fun u ↦ (halfOmega α E Δ σ u + halfSqrtDisc α E Δ σ u) / (2 * (α : ℂ)) from
    funext (halfPhiTwo_eq α E Δ σ)]
  exact (hd_omega.add hd_sqrt).div_const _

private lemma exists_strip_decay_cexp_halfLaplaceHExt_full {α : ℝ} (hα : 0 < α)
    (E Δ σ a b t : ℝ) (ha : halfBranchZ2 α E Δ σ < a) (ht : 0 ≤ t) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z‖ ≤ C / |z.im| ^ 2 := by
  set P : ℝ := Real.exp ((E + Δ) / 2)
  set C : ℝ := Real.exp (b * t) * Real.exp (-(k : ℝ) * E) *
    (α * |Real.exp Δ - 1| * (Real.exp E + P)) * P ^ k
  refine ⟨C, by positivity, fun z hza hzb him ↦ ?_⟩
  have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
  have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (b * t) := by
    rw [Complex.norm_exp]; simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb ht)
  have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
    rw [Complex.norm_exp]; simp
  have hphi : ‖halfPhi α E Δ σ z‖ ≤ P := norm_halfPhi_le_exp_half hα E Δ σ hz_z2
  have hphi_pow : ‖halfPhi α E Δ σ z ^ k‖ ≤ P ^ k := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi k
  have hfac : ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
      (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)‖ ≤
      α * |Real.exp Δ - 1| * (Real.exp E + P) := by
    have hD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hE' : ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ z‖ ≤ Real.exp E + P := by
      calc ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ z‖
          ≤ ‖Complex.exp (E : ℂ)‖ + ‖halfPhi α E Δ σ z‖ := norm_sub_le _ _
        _ = Real.exp E + ‖halfPhi α E Δ σ z‖ := by rw [Complex.norm_exp, Complex.ofReal_re]
        _ ≤ Real.exp E + P := by gcongr
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le, hD]
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  have him_pos : 0 < |z.im| := zero_lt_one.trans_le him
  have hden : |z.im| ^ 2 ≤ ‖(z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ))‖ := by
    have hA : |z.im| ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
      have : (z - (halfPoleA α E Δ σ : ℂ)).im = z.im := by simp
      exact this ▸ Complex.abs_im_le_norm _
    have hZ : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hS : |z.im| ≤ ‖z - (halfPoleS E σ : ℂ)‖ := by
      have : (z - (halfPoleS E σ : ℂ)).im = z.im := by simp
      exact this ▸ Complex.abs_im_le_norm _
    have h1 : 1 ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := him.trans hA
    have h2 : |z.im| ^ 2 ≤ ‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖ := by
      rw [sq]; exact mul_le_mul hZ hS (abs_nonneg _) (norm_nonneg _)
    rw [norm_mul, norm_mul]
    calc |z.im| ^ 2 = 1 * |z.im| ^ 2 := (one_mul _).symm
      _ ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) :=
          mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      _ = ‖z - (halfPoleA α E Δ σ : ℂ)‖ * ‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖ := by ring
  rw [norm_mul, halfLaplaceHExt_def, norm_div, norm_mul, norm_mul, hexp_E]
  calc ‖Complex.exp (z * (t : ℂ))‖ *
        (Real.exp (-(k : ℝ) * E) * ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
            (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)‖ * ‖halfPhi α E Δ σ z ^ k‖ /
          ‖(z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ))‖)
      ≤ Real.exp (b * t) * (Real.exp (-(k : ℝ) * E) *
          (α * |Real.exp Δ - 1| * (Real.exp E + P)) * P ^ k / |z.im| ^ 2) := by
          gcongr
    _ = C / |z.im| ^ 2 := by simp only [C]; ring

theorem verticalIntegrable_cexp_halfLaplaceHExt {α : ℝ} (hα : 0 < α) (E Δ σ x t : ℝ)
    (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0) (hxS : x ≠ halfPoleS E σ)
    (hxA : x ≠ halfPoleA α E Δ σ) (ht : 0 ≤ t) (k : ℕ) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z) x := by
  have hline : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I := by fun_prop
  have hcont : Continuous fun y : ℝ ↦ Complex.exp (((x : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
      halfLaplaceHExt α E Δ σ k ((x : ℂ) + (y : ℂ) * I) := by
    refine Continuous.mul ((hline.mul continuous_const).cexp) ?_
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := hz_re ▸ hx
    have hphi := (differentiableAt_halfPhi hα E Δ σ hz_z2).continuousAt
    have hz0 : z ≠ 0 := fun h ↦ hx0 (by simpa [z] using congrArg Complex.re h)
    have hzS : z ≠ (halfPoleS E σ : ℂ) :=
      fun h ↦ hxS (by simpa [z] using congrArg Complex.re h)
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) :=
      fun h ↦ hxA (by simpa [z] using congrArg Complex.re h)
    have hden : (z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzA) hz0) (sub_ne_zero.mpr hzS)
    have hnum_at : ContinuousAt (fun u : ℂ ↦
        Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
          (Complex.exp (E : ℂ) - halfPhi α E Δ σ u)) * halfPhi α E Δ σ u ^ k) z :=
      ((continuousAt_const.mul (continuousAt_const.mul
        (continuousAt_const.sub hphi))).mul (hphi.pow k))
    have hden_at : ContinuousAt (fun u : ℂ ↦
        (u - (halfPoleA α E Δ σ : ℂ)) * u * (u - (halfPoleS E σ : ℂ))) z := by fun_prop
    have hH_at : ContinuousAt (halfLaplaceHExt α E Δ σ k) z := by
      rw [show halfLaplaceHExt α E Δ σ k = fun u : ℂ ↦
          (Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
            (Complex.exp (E : ℂ) - halfPhi α E Δ σ u)) * halfPhi α E Δ σ u ^ k) /
          ((u - (halfPoleA α E Δ σ : ℂ)) * u * (u - (halfPoleS E σ : ℂ))) from
        funext (halfLaplaceHExt_def α E Δ σ k)]
      exact hnum_at.div hden_at hden
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I)
      (g := halfLaplaceHExt α E Δ σ k) hH_at hline.continuousAt
  obtain ⟨C, hC0, hbd⟩ := exists_strip_decay_cexp_halfLaplaceHExt_full hα E Δ σ x x t hx ht k
  refine verticalIntegrable_of_strip_decay hC0 hcont fun y hy ↦ ?_
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  simpa [him] using hbd ((x : ℂ) + (y : ℂ) * I) (by simp) (by simp) (by simpa [him] using hy)

/-- Uniform-in-$(k, t)$ line-integral bound for `halfLaplaceHExt` along $\mathrm{Re}(z) = x$
($x > z_2$, $x \notin \{0, z_S, z_A\}$). -/
theorem exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le {α : ℝ} (hα : 0 < α)
    (E Δ σ x : ℝ) (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0) (hxS : x ≠ halfPoleS E σ)
    (hxA : x ≠ halfPoleA α E Δ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖verticalLineIntegral x
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)‖ ≤
        C * Real.exp (x * t - (k : ℝ) * E) * halfPhiReal α E Δ σ x ^ k := by
  set m : ℝ := min |x| (min |x - halfPoleS E σ| |x - halfPoleA α E Δ σ|)
  have hm : 0 < m := lt_min (abs_pos.mpr hx0)
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr hxS)) (abs_pos.mpr (sub_ne_zero.mpr hxA)))
  set φx : ℝ := halfPhiReal α E Δ σ x
  have hφx_nn : 0 ≤ φx := (halfPhiReal_pos_of_le hα E Δ σ hx.le).le
  set B : ℝ := α * |Real.exp Δ - 1| * (Real.exp E + φx) * m⁻¹
  have hB : 0 ≤ B := by positivity
  set I₀ : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  refine ⟨(1 / (2 * Real.pi)) * (B * (m⁻¹ * I₀)), by positivity, fun k t _ ↦ ?_⟩
  set A : ℝ := Real.exp (x * t - (k : ℝ) * E) * φx ^ k * B
  have hle := norm_verticalLineIntegral_le_of_mul_inv_add_sq (x := x) (A := A) (f := fun z ↦
      Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z) hm fun y ↦ ?_
  · calc _ ≤ (1 / (2 * Real.pi)) * (A * (m⁻¹ * I₀)) := hle
      _ = ((1 / (2 * Real.pi)) * (B * (m⁻¹ * I₀))) *
            Real.exp (x * t - (k : ℝ) * E) * φx ^ k := by simp only [A]; ring
  · set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = y := by simp [z]
    have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (x * t) := by
      rw [Complex.norm_exp]; simp [z]
    have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
      rw [Complex.norm_exp]; simp
    have hphi : ‖halfPhi α E Δ σ z‖ ≤ φx := norm_halfPhi_le_real hα E Δ σ hx y
    have hphi_pow : ‖halfPhi α E Δ σ z ^ k‖ ≤ φx ^ k := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi k
    have hfac : ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
        (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)‖ ≤ α * |Real.exp Δ - 1| * (Real.exp E + φx) := by
      have hD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      have hE' : ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ z‖ ≤ Real.exp E + φx := by
        calc ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ z‖
            ≤ ‖Complex.exp (E : ℂ)‖ + ‖halfPhi α E Δ σ z‖ := norm_sub_le _ _
          _ = Real.exp E + ‖halfPhi α E Δ σ z‖ := by rw [Complex.norm_exp, Complex.ofReal_re]
          _ ≤ Real.exp E + φx := by gcongr
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le, hD]
      exact mul_le_mul_of_nonneg_left hE' (by positivity)
    have hnorm_z : m ^ 2 + y ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, sq, sq]
      have hm1 : m ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ hm.le (min_le_left _ _) 2
      linarith
    have hnorm_S : m ^ 2 + y ^ 2 ≤ ‖z - (halfPoleS E σ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, hz_re, hz_im, sq, sq]
      have hm2 : m ^ 2 ≤ (x - halfPoleS E σ) ^ 2 := by
        rw [← sq_abs (x - halfPoleS E σ)]
        exact pow_le_pow_left₀ hm.le ((min_le_right _ _).trans (min_le_left _ _)) 2
      linarith
    have hnorm_A : m ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
      have hre : m ≤ |(z - (halfPoleA α E Δ σ : ℂ)).re| := by
        simp only [sub_re, Complex.ofReal_re, hz_re]
        exact (min_le_right _ _).trans (min_le_right _ _)
      exact hre.trans (Complex.abs_re_le_norm _)
    have hprod_zS : m ^ 2 + y ^ 2 ≤ ‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖ := by
      have hsq : (m ^ 2 + y ^ 2) ^ 2 ≤ (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) ^ 2 := by
        calc (m ^ 2 + y ^ 2) ^ 2 = (m ^ 2 + y ^ 2) * (m ^ 2 + y ^ 2) := sq _
          _ ≤ ‖z‖ ^ 2 * ‖z - (halfPoleS E σ : ℂ)‖ ^ 2 :=
              mul_le_mul hnorm_z hnorm_S (by positivity) (by positivity)
          _ = (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hden_ge : m * (m ^ 2 + y ^ 2) ≤
        ‖(z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ))‖ := by
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul hnorm_A hprod_zS (by positivity) (norm_nonneg _)
    have hm_pos2 : 0 < m * (m ^ 2 + y ^ 2) := by positivity
    have hexp_comb : Real.exp (x * t) * Real.exp (-(k : ℝ) * E) =
        Real.exp (x * t - (k : ℝ) * E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, hexp_t, halfLaplaceHExt_def, norm_div, norm_mul, norm_mul, hexp_E]
    calc Real.exp (x * t) * (Real.exp (-(k : ℝ) * E) *
            ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
                (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)‖ * ‖halfPhi α E Δ σ z ^ k‖ /
              ‖(z - (halfPoleA α E Δ σ : ℂ)) * z * (z - (halfPoleS E σ : ℂ))‖)
        ≤ Real.exp (x * t) * (Real.exp (-(k : ℝ) * E) *
            (α * |Real.exp Δ - 1| * (Real.exp E + φx)) * φx ^ k / (m * (m ^ 2 + y ^ 2))) := by
            gcongr
      _ = A / (m ^ 2 + y ^ 2) := by
          simp only [A, B]; rw [← hexp_comb]; field_simp [hm.ne']

/-- Shifting `halfLaplaceHExt` across $z = 0$ picks up the residue
$e^{-k E} A(0) B(0) \overline{n}_S \varphi(\sigma)^k$. -/
theorem verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ a b t : ℝ) (ha : halfBranchZ2 α E Δ σ < a) (ha0 : a < 0) (hb0 : 0 < b)
    (hS : halfPoleS E σ ∉ Icc a b) (hA : halfPoleA α E Δ σ ∉ Icc a b) (ht : 0 ≤ t) (k : ℕ) :
    (verticalLineIntegral b
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re =
      (verticalLineIntegral a
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re +
      Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
        steadySignalFrac E σ * phiRate α E Δ σ ^ k := by
  have haS : a ≠ halfPoleS E σ := fun h ↦ hS (h ▸ left_mem_Icc.mpr (ha0.trans hb0).le)
  have hbS : b ≠ halfPoleS E σ := fun h ↦ hS (h ▸ right_mem_Icc.mpr (ha0.trans hb0).le)
  have haA : a ≠ halfPoleA α E Δ σ := fun h ↦ hA (h ▸ left_mem_Icc.mpr (ha0.trans hb0).le)
  have hbA : b ≠ halfPoleA α E Δ σ := fun h ↦ hA (h ▸ right_mem_Icc.mpr (ha0.trans hb0).le)
  have hb_z2 : halfBranchZ2 α E Δ σ < b := ha.trans (ha0.trans hb0)
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
      (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)) *
      halfPhi α E Δ σ z ^ k / ((z - (halfPoleA α E Δ σ : ℂ)) * (z - (halfPoleS E σ : ℂ)))
  have hF_eq : ∀ z : ℂ, (z - 0)⁻¹ * F z =
      Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z := fun z ↦ by
    dsimp only [F]; rw [halfLaplaceHExt_def]
    simp only [sub_zero, div_eq_mul_inv, mul_inv]; ring
  have hF_diff : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z := fun z hza hzb ↦ by
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
    have hphi := differentiableAt_halfPhi hα E Δ σ hz_z2
    have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
      exact hS ⟨hre ▸ hza, hre ▸ hzb⟩
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
      exact hA ⟨hre ▸ hza, hre ▸ hzb⟩
    have hden : (z - (halfPoleA α E Δ σ : ℂ)) * (z - (halfPoleS E σ : ℂ)) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hzA) (sub_ne_zero.mpr hzS)
    have hnum_diff : DifferentiableAt ℂ (fun u : ℂ ↦
        Complex.exp (u * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
          (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ u)) *
          halfPhi α E Δ σ u ^ k) z :=
      ((((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul_const _).mul
        ((differentiableAt_const _).mul ((differentiableAt_const _).sub hphi))).mul (hphi.pow k)
    have hden_diff : DifferentiableAt ℂ (fun u : ℂ ↦
        (u - (halfPoleA α E Δ σ : ℂ)) * (u - (halfPoleS E σ : ℂ))) z :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul
        (differentiableAt_id.sub (differentiableAt_const _))
    exact hnum_diff.div hden_diff hden
  obtain ⟨C, hC0, hbd⟩ :=
    exists_strip_decay_cexp_halfLaplaceHExt_full hα E Δ σ a b t ha ht k
  have hdecay : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖(z - 0)⁻¹ * F z‖ ≤ C' / |z.im| ^ 2 := by
    refine ⟨C, hC0, 1, le_rfl, fun z hza hzb him ↦ ?_⟩
    rw [hF_eq]; exact hbd z hza hzb him
  have hint_a : Complex.VerticalIntegrable (fun z ↦ (z - 0)⁻¹ * F z) a := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceHExt hα E Δ σ a t ha ha0.ne haS haA ht k
  have hint_b : Complex.VerticalIntegrable (fun z ↦ (z - 0)⁻¹ * F z) b := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceHExt hα E Δ σ b t hb_z2 hb0.ne' hbS hbA ht k
  have hshift := verticalLineIntegral_shift_one_pole (p := (0 : ℂ)) (F := F)
    (by simpa using ha0) (by simpa using hb0) hF_diff hdecay hint_a hint_b
  simp_rw [hF_eq] at hshift
  have hre : (verticalLineIntegral b
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re =
      (verticalLineIntegral a
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re + (F 0).re := by
    have hs := congrArg Complex.re hshift
    rw [Complex.sub_re] at hs
    linarith
  rw [hre]; congr 1
  have h0A : (0 : ℂ) ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦
    hA ⟨(by simpa using congrArg Complex.re h) ▸ ha0.le,
        (by simpa using congrArg Complex.re h) ▸ hb0.le⟩
  have h0S : (0 : ℝ) ≠ halfPoleS E σ := (halfPoleS_neg hE σ).ne'
  have h0A_real : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 := by
    intro h
    have hzero : halfPoleA α E Δ σ = 0 := by rw [halfPoleA_def]; linarith
    exact h0A (by simp [hzero])
  have hB0 : Complex.exp (σ : ℂ) * (coeffBZero α E Δ σ : ℂ) =
      -(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ 0) := by
    have hB_denom : (0 : ℂ) + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) -
        (α : ℂ) * halfPhi α E Δ σ 0 ≠ 0 :=
      halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ (by simpa using Real.exp_pos σ)
    have hB_id : (1 - halfThetaOne α E Δ σ 0) * ((0 : ℂ) + Complex.exp (σ : ℂ) +
        (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ 0) =
        (0 : ℂ) + Complex.exp (σ : ℂ) := by
      have hq := halfThetaOne_quadratic hα.ne' E Δ σ 0
      rw [halfPhi_def]; rw [halfOmega_def] at hq
      linear_combination hq
    have hratio : ((0 : ℂ) + Complex.exp (σ : ℂ)) / ((0 : ℂ) + Complex.exp (σ : ℂ) +
        (α : ℂ) * Complex.exp (Δ : ℂ) - (α : ℂ) * halfPhi α E Δ σ 0) =
        1 - halfThetaOne α E Δ σ 0 := (div_eq_iff hB_denom).mpr hB_id.symm
    have hB_term : ((0 : ℂ) + Complex.exp (σ : ℂ)) * halfCoeffB α E Δ σ 0 =
        -(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ 0) := by
      rw [halfCoeffB_def, mul_div_left_comm, hratio, halfPhi_def]; ring
    simpa [halfCoeffB_zero hα E Δ σ] using hB_term
  have hss : (halfPoleS E σ : ℂ) = -Complex.exp (σ : ℂ) / (steadySignalFrac E σ : ℂ) := by
    have h1 := neg_exp_div_halfPoleS hE σ
    have hss0 : steadySignalFrac E σ ≠ 0 := (steadySignalFrac_pos hE σ).ne'
    have hreal : halfPoleS E σ = -Real.exp σ / steadySignalFrac E σ := by
      rw [← h1]; field_simp [h0S]
    rw [hreal]; push_cast [Complex.ofReal_exp]; rfl
  have hzA_c : (halfPoleA α E Δ σ : ℂ) = -(coeffAZero α E Δ σ : ℂ)⁻¹ := by
    rw [coeffAZero_def, halfPoleA_def]; push_cast; rw [inv_inv]; ring
  have hF0_eq : F 0 = ((Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
      steadySignalFrac E σ * phiRate α E Δ σ ^ k : ℝ) : ℂ) := by
    dsimp only [F]
    rw [zero_mul, Complex.exp_zero, one_mul, ← hB0, halfPhi_zero hα, hss, hzA_c]
    have hA_ne : (coeffAZero α E Δ σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero h0A_real)
    have hss_ne : (steadySignalFrac E σ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (steadySignalFrac_pos hE σ).ne'
    have hexp_ne : Complex.exp (σ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    push_cast [Complex.ofReal_exp]
    field_simp [hA_ne, hss_ne, hexp_ne]
    ring
  rw [hF0_eq, Complex.ofReal_re]

/-- Shifting `halfLaplaceHExt` across $z_S$ picks up a residue bounded by
$C_S e^{z_S t - k E} \varphi_{\mathbb{R}}(z_S)^k$ with $C_S$ independent of $k, t$. -/
theorem verticalLineIntegral_cexp_halfLaplaceHExt_shift_poleS_norm {α : ℝ} (hα : 0 < α)
    (E Δ σ a b : ℝ) (ha : halfBranchZ2 α E Δ σ < a) (haS : a < halfPoleS E σ)
    (hbS : halfPoleS E σ < b) (hb0 : b < 0) (hA : halfPoleA α E Δ σ ∉ Icc a b) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖verticalLineIntegral b
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z) -
        verticalLineIntegral a
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)‖ ≤
        C_S * Real.exp (halfPoleS E σ * t - (k : ℝ) * E) *
          halfPhiReal α E Δ σ (halfPoleS E σ) ^ k := by
  set zS : ℝ := halfPoleS E σ
  have hzS_lt0 : zS < 0 := hbS.trans hb0
  have hzS_gt_z2 : halfBranchZ2 α E Δ σ < zS := ha.trans haS
  have hzSA : zS ≠ halfPoleA α E Δ σ := fun h ↦ hA ⟨h ▸ haS.le, h ▸ hbS.le⟩
  have ha0 : a < 0 := haS.trans hzS_lt0
  have haA : a ≠ halfPoleA α E Δ σ := fun h ↦ hA (h ▸ left_mem_Icc.mpr (haS.trans hbS).le)
  have hbA : b ≠ halfPoleA α E Δ σ := fun h ↦ hA (h ▸ right_mem_Icc.mpr (haS.trans hbS).le)
  have hb_z2 : halfBranchZ2 α E Δ σ < b := hzS_gt_z2.trans hbS
  set φS : ℝ := halfPhiReal α E Δ σ zS
  set C_S : ℝ := α * |Real.exp Δ - 1| * (Real.exp E + φS) / (|zS - halfPoleA α E Δ σ| * |zS|)
  have hφS_nn : 0 ≤ φS := (halfPhiReal_pos_of_le hα E Δ σ hzS_gt_z2.le).le
  refine ⟨C_S, by positivity, fun k t ht ↦ ?_⟩
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
      (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ z)) *
      halfPhi α E Δ σ z ^ k / ((z - (halfPoleA α E Δ σ : ℂ)) * z)
  have hF_eq : ∀ z : ℂ, (z - (zS : ℂ))⁻¹ * F z =
      Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z := fun z ↦ by
    dsimp only [F]; rw [halfLaplaceHExt_def]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hF_diff : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z := fun z hza hzb ↦ by
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
    have hphi := differentiableAt_halfPhi hα E Δ σ hz_z2
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzb; linarith
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
      exact hA ⟨hre ▸ hza, hre ▸ hzb⟩
    have hden : (z - (halfPoleA α E Δ σ : ℂ)) * z ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hzA) hz0
    have hnum_diff : DifferentiableAt ℂ (fun u : ℂ ↦
        Complex.exp (u * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) *
          (-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) * (Complex.exp (E : ℂ) - halfPhi α E Δ σ u)) *
          halfPhi α E Δ σ u ^ k) z :=
      ((((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul_const _).mul
        ((differentiableAt_const _).mul ((differentiableAt_const _).sub hphi))).mul (hphi.pow k)
    have hden_diff : DifferentiableAt ℂ (fun u : ℂ ↦ (u - (halfPoleA α E Δ σ : ℂ)) * u) z :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul differentiableAt_id
    exact hnum_diff.div hden_diff hden
  obtain ⟨C, hC0, hbd⟩ :=
    exists_strip_decay_cexp_halfLaplaceHExt_full hα E Δ σ a b t ha ht k
  have hdecay : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖(z - (zS : ℂ))⁻¹ * F z‖ ≤ C' / |z.im| ^ 2 := by
    refine ⟨C, hC0, 1, le_rfl, fun z hza hzb him ↦ ?_⟩
    rw [hF_eq]; exact hbd z hza hzb him
  have hint_a : Complex.VerticalIntegrable (fun z ↦ (z - (zS : ℂ))⁻¹ * F z) a := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceHExt hα E Δ σ a t ha ha0.ne haS.ne haA ht k
  have hint_b : Complex.VerticalIntegrable (fun z ↦ (z - (zS : ℂ))⁻¹ * F z) b := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceHExt hα E Δ σ b t hb_z2 hb0.ne hbS.ne' hbA ht k
  have hshift := verticalLineIntegral_shift_one_pole (p := (zS : ℂ)) (F := F)
    (by simpa using haS) (by simpa using hbS) hF_diff hdecay hint_a hint_b
  simp_rw [hF_eq] at hshift
  rw [hshift]
  have hexp_t : ‖Complex.exp ((zS : ℂ) * (t : ℂ))‖ = Real.exp (zS * t) := by
    rw [Complex.norm_exp]; simp
  have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
    rw [Complex.norm_exp]; simp
  have hphi : ‖halfPhi α E Δ σ (zS : ℂ)‖ ≤ φS := by
    simpa using norm_halfPhi_le_real hα E Δ σ hzS_gt_z2 0
  have hphi_pow : ‖halfPhi α E Δ σ (zS : ℂ) ^ k‖ ≤ φS ^ k := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi k
  have hfac : ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
      (Complex.exp (E : ℂ) - halfPhi α E Δ σ (zS : ℂ))‖ ≤
      α * |Real.exp Δ - 1| * (Real.exp E + φS) := by
    have hD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hE' : ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ (zS : ℂ)‖ ≤ Real.exp E + φS := by
      calc ‖Complex.exp (E : ℂ) - halfPhi α E Δ σ (zS : ℂ)‖
          ≤ ‖Complex.exp (E : ℂ)‖ + ‖halfPhi α E Δ σ (zS : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp E + ‖halfPhi α E Δ σ (zS : ℂ)‖ := by rw [Complex.norm_exp, Complex.ofReal_re]
        _ ≤ Real.exp E + φS := by gcongr
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le, hD]
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  have hden_norm : ‖((zS : ℂ) - (halfPoleA α E Δ σ : ℂ)) * (zS : ℂ)‖ =
      |zS - halfPoleA α E Δ σ| * |zS| := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs]
  have hexp_comb : Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) =
      Real.exp (zS * t - (k : ℝ) * E) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [F]
  rw [norm_div, norm_mul, norm_mul, norm_mul, hexp_t, hexp_E, hden_norm]
  calc Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) *
        ‖-(α : ℂ) * (Complex.exp (Δ : ℂ) - 1) *
            (Complex.exp (E : ℂ) - halfPhi α E Δ σ (zS : ℂ))‖ *
        ‖halfPhi α E Δ σ (zS : ℂ) ^ k‖ / (|zS - halfPoleA α E Δ σ| * |zS|)
      ≤ Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) *
          (α * |Real.exp Δ - 1| * (Real.exp E + φS)) * φS ^ k /
          (|zS - halfPoleA α E Δ σ| * |zS|) := by
          gcongr
    _ = C_S * Real.exp (zS * t - (k : ℝ) * E) * φS ^ k := by
          rw [← hexp_comb]; simp only [C_S]; ring

end HalfLaplaceHExtension

/-! ### Critical Shifts and Bounds for `halfLaplaceCExt` -/

section CriticalCExtShifts

theorem verticalIntegrable_cexp_halfLaplaceCExt {α E Δ : ℝ} (hα : 0 < α) (hED : 0 < E + Δ)
    (σ x t : ℝ) (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0) (hxS : x ≠ halfPoleS E σ)
    (k : ℕ) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z) x := by
  have hline : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I := by fun_prop
  have hcont : Continuous fun y : ℝ ↦ Complex.exp (((x : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
      halfLaplaceCExt α E Δ σ k ((x : ℂ) + (y : ℂ) * I) := by
    refine Continuous.mul ((hline.mul continuous_const).cexp) ?_
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hdiff : DifferentiableAt ℂ (halfLaplaceCExt α E Δ σ k) z := by
      refine (differentiableOn_halfLaplaceCExt hα hED σ k).differentiableAt ?_
      rw [IsOpen.mem_nhds_iff]
      · simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
        refine ⟨⟨fun h ↦ hx0 (by simpa [z] using congrArg Complex.re h),
            fun h ↦ hxS (by simpa [z] using congrArg Complex.re h)⟩, ?_⟩
        rintro ⟨u, ⟨_, hu2⟩, hu⟩
        have hre := congrArg Complex.re hu
        simp only [Complex.ofReal_re, z, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im] at hre
        linarith
      · refine isOpen_compl_iff.mpr ((isClosed_singleton.union isClosed_singleton).union ?_)
        exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    exact hdiff.continuousAt.comp (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) hline.continuousAt
  obtain ⟨C, hC0, hbd⟩ := exists_strip_decay_cexp_halfLaplaceCExt hα hED hx le_rfl t k
  refine verticalIntegrable_of_strip_decay hC0 hcont fun y hy ↦ ?_
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  simpa [him] using hbd ((x : ℂ) + (y : ℂ) * I) (by simp) (by simp) (by simpa [him] using hy)

/-- Uniform-in-$(k, t)$ line-integral bound for `halfLaplaceCExt` along $\mathrm{Re}(z) = x$ with
$z_2 < x \le z_A$ ($x \notin \{0, z_S\}$). -/
theorem exists_norm_verticalLineIntegral_cexp_halfLaplaceCExt_le {α E Δ : ℝ} (hα : 0 < α)
    (hED : 0 < E + Δ) (σ x : ℝ) (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0)
    (hxS : x ≠ halfPoleS E σ) (hxA : x ≤ halfPoleA α E Δ σ) :
    ∃ C_C : ℝ, 0 ≤ C_C ∧ ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖verticalLineIntegral x
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)‖ ≤
        C_C * Real.exp (x * t - (k : ℝ) * E) *
          (1 + ((k : ℝ) + 1) * halfPhiReal α E Δ σ x ^ k) := by
  obtain ⟨c, hc_pos, hc_bd⟩ := exists_norm_one_sub_halfPhiTwo_ge_on_strip hα hED hx le_rfl
  set m : ℝ := min |x| |x - halfPoleS E σ|
  have hm : 0 < m := lt_min (abs_pos.mpr hx0) (abs_pos.mpr (sub_ne_zero.mpr hxS))
  set φx : ℝ := halfPhiReal α E Δ σ x
  have hφx_ge1 : 1 ≤ φx := by
    by_contra! hlt
    exact absurd ((halfPhiReal_lt_one_iff hα hED.le σ hx.le).mp hlt) (not_lt.mpr hxA)
  set K : ℝ := 1 + (|Real.exp Δ - 1| / c) * (1 + Real.exp E)
  have hK : 1 ≤ K := by
    have : 0 ≤ (|Real.exp Δ - 1| / c) * (1 + Real.exp E) := by positivity
    linarith
  set I₀ : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  refine ⟨(1 / (2 * Real.pi)) * (K * (m⁻¹ * I₀)), by positivity, fun k t _ ↦ ?_⟩
  set A : ℝ := Real.exp (x * t - (k : ℝ) * E) * (1 + ((k : ℝ) + 1) * φx ^ k) * K
  have hle := norm_verticalLineIntegral_le_of_mul_inv_add_sq (x := x) (A := A) (f := fun z ↦
      Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z) hm fun y ↦ ?_
  · calc _ ≤ (1 / (2 * Real.pi)) * (A * (m⁻¹ * I₀)) := hle
      _ = ((1 / (2 * Real.pi)) * (K * (m⁻¹ * I₀))) * Real.exp (x * t - (k : ℝ) * E) *
            (1 + ((k : ℝ) + 1) * φx ^ k) := by simp only [A]; ring
  · set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = y := by simp [z]
    have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (x * t) := by
      rw [Complex.norm_exp]; simp [z]
    have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
      rw [Complex.norm_exp]; simp
    have hphi : ‖halfPhi α E Δ σ z‖ ≤ φx := norm_halfPhi_le_real hα E Δ σ hx y
    have hsum1 : ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ ≤
        ((k : ℝ) + 1) * φx ^ k := by
      calc ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖
          ≤ ∑ j ∈ Finset.range (k + 1), ‖halfPhi α E Δ σ z ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), φx ^ k := Finset.sum_le_sum fun j hj ↦ by
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg _) hphi j).trans
              (pow_le_pow_right₀ hφx_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        _ = ((k : ℝ) + 1) * φx ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum0 : ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤ ((k : ℝ) + 1) * φx ^ k := by
      calc ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖
          ≤ ∑ j ∈ Finset.range k, ‖halfPhi α E Δ σ z ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range k, φx ^ k := Finset.sum_le_sum fun j hj ↦ by
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg _) hphi j).trans
              (pow_le_pow_right₀ hφx_ge1 (Finset.mem_range.mp hj).le)
        _ = (k : ℝ) * φx ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) * φx ^ k := by gcongr; linarith
    have hbr : ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
          ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ ≤
        (1 + ((k : ℝ) + 1) * φx ^ k) * K := by
      have hexpD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      have hexpE : ‖Complex.exp (E : ℂ)‖ = Real.exp E := by
        rw [Complex.norm_exp, Complex.ofReal_re]
      have hdiv : ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ ≤
          |Real.exp Δ - 1| / c := by
        rw [norm_div, hexpD]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc_pos (hc_bd z hz_re.ge hz_re.le)
      have hsub : ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤
          ((k : ℝ) + 1) * φx ^ k * (1 + Real.exp E) := by
        calc _ ≤ ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ +
                Real.exp E * ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
              rw [← hexpE, ← norm_mul]; exact norm_sub_le _ _
          _ ≤ ((k : ℝ) + 1) * φx ^ k + Real.exp E * (((k : ℝ) + 1) * φx ^ k) := by gcongr
          _ = ((k : ℝ) + 1) * φx ^ k * (1 + Real.exp E) := by ring
      have hX : 0 ≤ ((k : ℝ) + 1) * φx ^ k := by positivity
      have hY : 0 ≤ (|Real.exp Δ - 1| / c) * (1 + Real.exp E) := by positivity
      calc _ ≤ ‖(1 : ℂ)‖ + ‖((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
              ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ :=
              norm_add_le _ _
        _ = 1 + ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ *
              ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
              rw [norm_one, norm_mul]
        _ ≤ 1 + (|Real.exp Δ - 1| / c) * (((k : ℝ) + 1) * φx ^ k * (1 + Real.exp E)) := by
              gcongr
        _ = 1 + ((k : ℝ) + 1) * φx ^ k * ((|Real.exp Δ - 1| / c) * (1 + Real.exp E)) := by ring
        _ ≤ 1 + ((|Real.exp Δ - 1| / c) * (1 + Real.exp E)) + ((k : ℝ) + 1) * φx ^ k +
              ((k : ℝ) + 1) * φx ^ k * ((|Real.exp Δ - 1| / c) * (1 + Real.exp E)) := by
              linarith
        _ = (1 + ((k : ℝ) + 1) * φx ^ k) * K := by simp only [K]; ring
    have hnorm_z : m ^ 2 + y ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, sq, sq]
      have hm1 : m ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ hm.le (min_le_left _ _) 2
      linarith
    have hnorm_S : m ^ 2 + y ^ 2 ≤ ‖z - (halfPoleS E σ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, hz_re, hz_im, sq, sq]
      have hm2 : m ^ 2 ≤ (x - halfPoleS E σ) ^ 2 := by
        rw [← sq_abs (x - halfPoleS E σ)]
        exact pow_le_pow_left₀ hm.le (min_le_right _ _) 2
      linarith
    have hden_ge : m ^ 2 + y ^ 2 ≤ ‖z * (z - (halfPoleS E σ : ℂ))‖ := by
      have hsq : (m ^ 2 + y ^ 2) ^ 2 ≤ (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) ^ 2 := by
        calc (m ^ 2 + y ^ 2) ^ 2 = (m ^ 2 + y ^ 2) * (m ^ 2 + y ^ 2) := sq _
          _ ≤ ‖z‖ ^ 2 * ‖z - (halfPoleS E σ : ℂ)‖ ^ 2 :=
              mul_le_mul hnorm_z hnorm_S (by positivity) (by positivity)
          _ = (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) ^ 2 := by ring
      rw [norm_mul]; exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hexp_comb : Real.exp (x * t) * Real.exp (-(k : ℝ) * E) =
        Real.exp (x * t - (k : ℝ) * E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, hexp_t, halfLaplaceCExt_def, norm_mul, norm_div, hexp_E]
    calc Real.exp (x * t) * (Real.exp (-(k : ℝ) * E) / ‖z * (z - (halfPoleS E σ : ℂ))‖ *
            ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
              ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖)
        ≤ Real.exp (x * t) * (Real.exp (-(k : ℝ) * E) / (m ^ 2 + y ^ 2) *
            ((1 + ((k : ℝ) + 1) * φx ^ k) * K)) := by gcongr
      _ = A / (m ^ 2 + y ^ 2) := by
          simp only [A]; rw [← hexp_comb]; ring

/-- Critical residue shift of `halfLaplaceCExt` across $z = 0$ when $\Delta = \Delta_c$: the
simple pole residue grows linearly in $k$, giving
$e^{-k E} \overline{n}_S \left(\frac{e^{-\sigma + \Delta_c}(e^E - 1)}{e^{E + \Delta_c} - 1}
+ \frac{k}{\alpha (e^{E + \Delta_c} - 1)}\right)$. -/
theorem verticalLineIntegral_cexp_halfLaplaceCExt_shift_zero_crit {α E Δ σ a b t : ℝ}
    (hα : 0 < α) (hE : 0 < E) (hΔ : Δ = critDelta α E σ) (ha : halfBranchZ2 α E Δ σ < a)
    (ha0 : a < 0) (hb0 : 0 < b) (hS : halfPoleS E σ ∉ Icc a b) (k : ℕ) :
    (verticalLineIntegral b
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re =
      (verticalLineIntegral a
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re +
      Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
        (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1) +
          (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) := by
  have hΔ_pos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ_pos
  have haS : a ≠ halfPoleS E σ := fun h ↦ hS (h ▸ left_mem_Icc.mpr (ha0.trans hb0).le)
  have hbS : b ≠ halfPoleS E σ := fun h ↦ hS (h ▸ right_mem_Icc.mpr (ha0.trans hb0).le)
  have hb_z2 : halfBranchZ2 α E Δ σ < b := ha.trans (ha0.trans hb0)
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) /
      (z - (halfPoleS E σ : ℂ)) *
      (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))
  have hF_eq : ∀ z : ℂ, (z - 0)⁻¹ * F z =
      Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z := fun z ↦ by
    dsimp only [F]; rw [halfLaplaceCExt_def]
    simp only [sub_zero, div_eq_mul_inv, mul_inv]; ring
  have hF_diff : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z := fun z hza hzb ↦ by
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
    have hphi := differentiableAt_halfPhi hα E Δ σ hz_z2
    have hphi2 := differentiableAt_halfPhiTwo hα E Δ σ hz_z2
    have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
      exact hS ⟨hre ▸ hza, hre ▸ hzb⟩
    have hden2 : 1 - halfPhiTwo α E Δ σ z ≠ 0 := one_sub_halfPhiTwo_ne_zero hα hED σ z
    have hd_pref : DifferentiableAt ℂ (fun u : ℂ ↦
        Complex.exp (u * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) /
          (u - (halfPoleS E σ : ℂ))) z :=
      (((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul_const _).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzS)
    have hd_sum : ∀ m : ℕ, DifferentiableAt ℂ
        (fun u : ℂ ↦ ∑ j ∈ Finset.range m, halfPhi α E Δ σ u ^ j) z := fun m ↦
      DifferentiableAt.fun_sum fun j _ ↦ hphi.pow j
    exact hd_pref.mul ((differentiableAt_const 1).add
      (((differentiableAt_const _).div ((differentiableAt_const 1).sub hphi2) hden2).mul
        ((hd_sum (k + 1)).sub ((hd_sum k).const_mul _))))
  obtain ⟨C, hC0, hbd⟩ := exists_strip_decay_cexp_halfLaplaceCExt hα hED ha (ha0.trans hb0).le t k
  have hdecay : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖(z - 0)⁻¹ * F z‖ ≤ C' / |z.im| ^ 2 := by
    refine ⟨C, hC0, 1, le_rfl, fun z hza hzb him ↦ ?_⟩
    rw [hF_eq]; exact hbd z hza hzb him
  have hint_a : Complex.VerticalIntegrable (fun z ↦ (z - 0)⁻¹ * F z) a := by
    simp_rw [hF_eq]; exact verticalIntegrable_cexp_halfLaplaceCExt hα hED σ a t ha ha0.ne haS k
  have hint_b : Complex.VerticalIntegrable (fun z ↦ (z - 0)⁻¹ * F z) b := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceCExt hα hED σ b t hb_z2 hb0.ne' hbS k
  have hshift := verticalLineIntegral_shift_one_pole (p := (0 : ℂ)) (F := F)
    (by simpa using ha0) (by simpa using hb0) hF_diff hdecay hint_a hint_b
  simp_rw [hF_eq] at hshift
  have hre : (verticalLineIntegral b
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re =
      (verticalLineIntegral a
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re + (F 0).re := by
    have hs := congrArg Complex.re hshift
    rw [Complex.sub_re] at hs
    linarith
  rw [hre]; congr 1
  have hphi_rate : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hphi0 : halfPhi α E Δ σ 0 = 1 := by rw [halfPhi_zero hα, hphi_rate, Complex.ofReal_one]
  have hphi2_0 : halfPhiTwo α E Δ σ 0 = Complex.exp ((E + Δ : ℝ) : ℂ) := by
    have hp := halfPhi_mul_halfPhiTwo hα.ne' E Δ σ 0
    rwa [hphi0, one_mul] at hp
  have hexpΔ : Real.exp Δ = 1 + Real.exp σ / (α * (Real.exp E - 1)) := by
    rw [hΔ, exp_critDelta hα hE σ]
  have h0S : halfPoleS E σ ≠ 0 := (halfPoleS_neg hE σ).ne
  have hss_eq : -1 / halfPoleS E σ = steadySignalFrac E σ * Real.exp (-σ) := by
    have h1 := neg_exp_div_halfPoleS hE σ
    rw [← h1, Real.exp_neg]
    field_simp [h0S, (Real.exp_pos σ).ne']
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have hED1 : Real.exp (E + Δ) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hED)).ne'
  have h1m : 1 - Real.exp (E + Δ) ≠ 0 := fun h ↦ hED1 (by linarith)
  have hF0_eq : F 0 = ((Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
      (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1) +
        (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) : ℝ) : ℂ) := by
    dsimp only [F]
    rw [zero_mul, Complex.exp_zero, one_mul, hphi0, hphi2_0, zero_sub]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hbr_id : 1 + ((Real.exp Δ - 1) / (1 - Real.exp (E + Δ))) *
          (((k : ℝ) + 1) - Real.exp E * (k : ℝ)) =
        (Real.exp Δ * (Real.exp E - 1) + (k : ℝ) * (Real.exp Δ - 1) * (Real.exp E - 1)) /
          (Real.exp (E + Δ) - 1) := by
      have h1m_neg : 1 - Real.exp (E + Δ) = -(Real.exp (E + Δ) - 1) := by ring
      rw [h1m_neg, div_neg, neg_mul, ← sub_eq_add_neg, div_mul_eq_mul_div, one_sub_div hED1]
      congr 1; rw [Real.exp_add]; ring
    have hcrit_id : α * Real.exp (-σ) * ((Real.exp Δ - 1) * (Real.exp E - 1)) = 1 := by
      have hΔ_sub : Real.exp Δ - 1 = Real.exp σ / (α * (Real.exp E - 1)) := by linarith [hexpΔ]
      rw [hΔ_sub, Real.exp_neg]
      field_simp [hα.ne', hE1, Real.exp_ne_zero σ]
    have hreal_id : Real.exp (-(k : ℝ) * E) / (-halfPoleS E σ) *
        (1 + ((Real.exp Δ - 1) / (1 - Real.exp (E + Δ))) *
          (((k : ℝ) + 1) - Real.exp E * (k : ℝ))) =
        Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
          (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1) +
            (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) := by
      have hs : (Real.exp (-(k : ℝ) * E) / (-halfPoleS E σ)) =
          Real.exp (-(k : ℝ) * E) * (-1 / halfPoleS E σ) := by ring
      rw [hs, hss_eq, hbr_id]
      calc Real.exp (-(k : ℝ) * E) * (steadySignalFrac E σ * Real.exp (-σ)) *
            ((Real.exp Δ * (Real.exp E - 1) + (k : ℝ) * (Real.exp Δ - 1) * (Real.exp E - 1)) /
              (Real.exp (E + Δ) - 1))
          = Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
              (Real.exp (-σ) * ((Real.exp Δ * (Real.exp E - 1) +
                (k : ℝ) * (Real.exp Δ - 1) * (Real.exp E - 1)) / (Real.exp (E + Δ) - 1))) := by
              ring
        _ = Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
              (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1) +
                (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) := by
              congr 1; field_simp [hα.ne', hED1]; linear_combination (k : ℝ) * hcrit_id
    push_cast [Complex.ofReal_exp]
    exact_mod_cast hreal_id
  rw [hF0_eq, Complex.ofReal_re]

/-- Shifting `halfLaplaceCExt` across $z_S$ picks up a residue bounded by
$C_S e^{z_S t - k E} (1 + (k + 1) \varphi_{\mathbb{R}}(z_S)^k)$ with $C_S$ independent of
$k, t$. -/
theorem verticalLineIntegral_cexp_halfLaplaceCExt_shift_poleS_norm {α E Δ : ℝ} (hα : 0 < α)
    (hED : 0 < E + Δ) (σ a b : ℝ) (ha : halfBranchZ2 α E Δ σ < a) (haS : a < halfPoleS E σ)
    (hbS : halfPoleS E σ < b) (hb0 : b < 0) (hSA : halfPoleS E σ ≤ halfPoleA α E Δ σ) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖verticalLineIntegral b
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z) -
        verticalLineIntegral a
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)‖ ≤
        C_S * Real.exp (halfPoleS E σ * t - (k : ℝ) * E) *
          (1 + ((k : ℝ) + 1) * halfPhiReal α E Δ σ (halfPoleS E σ) ^ k) := by
  set zS : ℝ := halfPoleS E σ
  have hzS_lt0 : zS < 0 := hbS.trans hb0
  have hzS_gt_z2 : halfBranchZ2 α E Δ σ < zS := ha.trans haS
  have ha0 : a < 0 := haS.trans hzS_lt0
  have hb_z2 : halfBranchZ2 α E Δ σ < b := hzS_gt_z2.trans hbS
  set φS : ℝ := halfPhiReal α E Δ σ zS
  have hφS_ge1 : 1 ≤ φS := by
    by_contra! hlt
    exact absurd ((halfPhiReal_lt_one_iff hα hED.le σ hzS_gt_z2.le).mp hlt) (not_lt.mpr hSA)
  set cS : ℝ := ‖1 - halfPhiTwo α E Δ σ (zS : ℂ)‖
  have hcS_pos : 0 < cS := norm_pos_iff.mpr (one_sub_halfPhiTwo_ne_zero hα hED σ (zS : ℂ))
  set K_S : ℝ := (1 + (|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) / |zS|
  have hK_S : 0 ≤ K_S := by positivity
  refine ⟨K_S, hK_S, fun k t _ ↦ ?_⟩
  set F : ℂ → ℂ := fun z ↦
    Complex.exp (z * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / z *
      (1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j))
  have hF_eq : ∀ z : ℂ, (z - (zS : ℂ))⁻¹ * F z =
      Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z := fun z ↦ by
    dsimp only [F]; rw [halfLaplaceCExt_def]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hF_diff : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z := fun z hza hzb ↦ by
    have hz_z2 : halfBranchZ2 α E Δ σ < z.re := ha.trans_le hza
    have hphi := differentiableAt_halfPhi hα E Δ σ hz_z2
    have hphi2 := differentiableAt_halfPhiTwo hα E Δ σ hz_z2
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzb; linarith
    have hden2 : 1 - halfPhiTwo α E Δ σ z ≠ 0 := one_sub_halfPhiTwo_ne_zero hα hED σ z
    have hd_pref : DifferentiableAt ℂ (fun u : ℂ ↦
        Complex.exp (u * (t : ℂ)) * Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / u) z :=
      (((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul_const _).div
        differentiableAt_id hz0
    have hd_sum : ∀ m : ℕ, DifferentiableAt ℂ
        (fun u : ℂ ↦ ∑ j ∈ Finset.range m, halfPhi α E Δ σ u ^ j) z := fun m ↦
      DifferentiableAt.fun_sum fun j _ ↦ hphi.pow j
    exact hd_pref.mul ((differentiableAt_const 1).add
      (((differentiableAt_const _).div ((differentiableAt_const 1).sub hphi2) hden2).mul
        ((hd_sum (k + 1)).sub ((hd_sum k).const_mul _))))
  obtain ⟨C, hC0, hbd⟩ := exists_strip_decay_cexp_halfLaplaceCExt hα hED ha (haS.trans hbS).le t k
  have hdecay : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ Y : ℝ, 1 ≤ Y ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → Y ≤ |z.im| → ‖(z - (zS : ℂ))⁻¹ * F z‖ ≤ C' / |z.im| ^ 2 := by
    refine ⟨C, hC0, 1, le_rfl, fun z hza hzb him ↦ ?_⟩
    rw [hF_eq]; exact hbd z hza hzb him
  have hint_a : Complex.VerticalIntegrable (fun z ↦ (z - (zS : ℂ))⁻¹ * F z) a := by
    simp_rw [hF_eq]; exact verticalIntegrable_cexp_halfLaplaceCExt hα hED σ a t ha ha0.ne haS.ne k
  have hint_b : Complex.VerticalIntegrable (fun z ↦ (z - (zS : ℂ))⁻¹ * F z) b := by
    simp_rw [hF_eq]
    exact verticalIntegrable_cexp_halfLaplaceCExt hα hED σ b t hb_z2 hb0.ne hbS.ne' k
  have hshift := verticalLineIntegral_shift_one_pole (p := (zS : ℂ)) (F := F)
    (by simpa using haS) (by simpa using hbS) hF_diff hdecay hint_a hint_b
  simp_rw [hF_eq] at hshift
  rw [hshift]
  have hexp_t : ‖Complex.exp ((zS : ℂ) * (t : ℂ))‖ = Real.exp (zS * t) := by
    rw [Complex.norm_exp]; simp
  have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
    rw [Complex.norm_exp]; simp
  have hphi : ‖halfPhi α E Δ σ (zS : ℂ)‖ ≤ φS := by
    simpa using norm_halfPhi_le_real hα E Δ σ hzS_gt_z2 0
  have hsum1 : ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j‖ ≤
      ((k : ℝ) + 1) * φS ^ k := by
    calc ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖halfPhi α E Δ σ (zS : ℂ) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), φS ^ k := Finset.sum_le_sum fun j hj ↦ by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) hphi j).trans
            (pow_le_pow_right₀ hφS_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = ((k : ℝ) + 1) * φS ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum0 : ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j‖ ≤
      ((k : ℝ) + 1) * φS ^ k := by
    calc ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j‖
        ≤ ∑ j ∈ Finset.range k, ‖halfPhi α E Δ σ (zS : ℂ) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range k, φS ^ k := Finset.sum_le_sum fun j hj ↦ by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) hphi j).trans
            (pow_le_pow_right₀ hφS_ge1 (Finset.mem_range.mp hj).le)
      _ = (k : ℝ) * φS ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * φS ^ k := by gcongr; linarith
  have hbr : ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ (zS : ℂ))) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j)‖ ≤
      (1 + ((k : ℝ) + 1) * φS ^ k) * (1 + (|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) := by
    have hexpD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hexpE : ‖Complex.exp (E : ℂ)‖ = Real.exp E := by
      rw [Complex.norm_exp, Complex.ofReal_re]
    have hdiv : ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ (zS : ℂ))‖ =
        |Real.exp Δ - 1| / cS := by
      rw [norm_div, hexpD]
    have hsub : ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j‖ ≤
        ((k : ℝ) + 1) * φS ^ k * (1 + Real.exp E) := by
      calc _ ≤ ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j‖ +
              Real.exp E * ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j‖ := by
            rw [← hexpE, ← norm_mul]; exact norm_sub_le _ _
        _ ≤ ((k : ℝ) + 1) * φS ^ k + Real.exp E * (((k : ℝ) + 1) * φS ^ k) := by gcongr
        _ = ((k : ℝ) + 1) * φS ^ k * (1 + Real.exp E) := by ring
    have hX : 0 ≤ ((k : ℝ) + 1) * φS ^ k := by positivity
    have hY : 0 ≤ (|Real.exp Δ - 1| / cS) * (1 + Real.exp E) := by positivity
    calc _ ≤ ‖(1 : ℂ)‖ + ‖((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ (zS : ℂ))) *
            ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j) -
              Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j)‖ :=
            norm_add_le _ _
      _ = 1 + (|Real.exp Δ - 1| / cS) *
            ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j) -
              Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j‖ := by
            rw [norm_one, norm_mul, hdiv]
      _ ≤ 1 + (|Real.exp Δ - 1| / cS) * (((k : ℝ) + 1) * φS ^ k * (1 + Real.exp E)) := by
            gcongr
      _ = 1 + ((k : ℝ) + 1) * φS ^ k * ((|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) := by ring
      _ ≤ 1 + ((|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) + ((k : ℝ) + 1) * φS ^ k +
            ((k : ℝ) + 1) * φS ^ k * ((|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) := by
            linarith
      _ = (1 + ((k : ℝ) + 1) * φS ^ k) * (1 + (|Real.exp Δ - 1| / cS) * (1 + Real.exp E)) := by
            ring
  have hexp_comb : Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) =
      Real.exp (zS * t - (k : ℝ) * E) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [F]
  rw [norm_mul, norm_div, norm_mul, hexp_t, hexp_E, Complex.norm_real, Real.norm_eq_abs]
  calc Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) / |zS| *
        ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ (zS : ℂ))) *
          ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ (zS : ℂ) ^ j) -
            Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ (zS : ℂ) ^ j)‖
      ≤ Real.exp (zS * t) * Real.exp (-(k : ℝ) * E) / |zS| *
          ((1 + ((k : ℝ) + 1) * φS ^ k) * (1 + (|Real.exp Δ - 1| / cS) * (1 + Real.exp E))) := by
          gcongr
    _ = K_S * Real.exp (zS * t - (k : ℝ) * E) * (1 + ((k : ℝ) + 1) * φS ^ k) := by
          rw [← hexp_comb]; simp only [K_S]; ring

end CriticalCExtShifts

end Papers.arxiv_2508_19983
