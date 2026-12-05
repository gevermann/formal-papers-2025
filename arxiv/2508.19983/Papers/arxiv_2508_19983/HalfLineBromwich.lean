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

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import Papers.arxiv_2508_19983.HalfLineLaplaceAnalyticity

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Half-Line Bromwich Inversion and $\hat{\ell}_k + \hat{h}_k$ Decomposition

This module establishes the Bromwich Laplace inversion identity for the Section 5 half-line
kinetic proofreading solution (`halfC_halfLineSol_eq_bromwichHalfPlaneReal`) and defines the
particular/homogeneous Laplace decomposition `halfLaplaceEll` and `halfLaplaceH`, together with
half-plane decay and vertical integrability along $\{\mathrm{Re}(z) = \delta\}$.

## Main declarations

- `Papers.arxiv_2508_19983.halfLaplaceCExt_conj`,
  `Papers.arxiv_2508_19983.hasHalfPlaneDecay_halfLaplaceCExt`,
  `Papers.arxiv_2508_19983.halfC_halfLineSol_eq_bromwichHalfPlaneReal`: Schwarz symmetry,
  half-plane decay, and exact Bromwich inversion for `halfC (halfLineSol α E Δ σ t) k`.
- `Papers.arxiv_2508_19983.halfLaplaceEll`, `Papers.arxiv_2508_19983.halfLaplaceH`,
  `Papers.arxiv_2508_19983.halfLaplaceCExt_eq_add_halfLaplaceH`: splitting
  $\hat{n}_k = \hat{\ell}_k + \hat{h}_k$.
- `Papers.arxiv_2508_19983.hasHalfPlaneDecay_halfLaplaceEll`,
  `Papers.arxiv_2508_19983.hasHalfPlaneDecay_halfLaplaceH`,
  `Papers.arxiv_2508_19983.verticalIntegrable_cexp_halfLaplaceH`,
  `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceCExt_eq_add`: half-plane decay
  and splitting of the Bromwich integral into $\ell_k(t) + h_k(t)$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1327–1342,
1506–1518, 1662–1670):
- Bromwich representation of $n_k(t)$: `halfC_halfLineSol_eq_bromwichHalfPlaneReal`.
- Splitting $\hat{n}_k = \hat{\ell}_k + \hat{h}_k$: `halfLaplaceEll`, `halfLaplaceH`,
  `bromwichHalfPlaneReal_halfLaplaceCExt_eq_add`.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

/-! ### Conjugation Symmetry, Half-Plane Decay, and Bromwich Inversion -/

section BromwichInversion

private lemma halfOmega_conj (α E Δ σ : ℝ) (z : ℂ) :
    halfOmega α E Δ σ (star z) = star (halfOmega α E Δ σ z) := by
  rw [halfOmega_def, halfOmega_def]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  ring

private lemma halfRescaledW_conj (α E Δ σ : ℝ) (z : ℂ) :
    halfRescaledW α E Δ σ (star z) = star (halfRescaledW α E Δ σ z) := by
  rw [halfRescaledW_def, halfRescaledW_def, halfOmega_conj]
  simp only [Complex.star_def, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    ← Complex.exp_conj]

private lemma halfSqrtDisc_conj {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ)) :
    halfSqrtDisc α E Δ σ (star z) = star (halfSqrtDisc α E Δ σ z) := by
  have hw_cut : halfRescaledW α E Δ σ z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rwa [halfRescaledW_mem_Icc_iff hα E Δ σ z]
  rw [halfSqrtDisc_def, halfSqrtDisc_def, halfRescaledW_conj, sqrtW2SubOne_conj hw_cut]
  simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]

private lemma halfPhi_conj {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ)) :
    halfPhi α E Δ σ (star z) = star (halfPhi α E Δ σ z) := by
  rw [halfPhi_eq, halfPhi_eq, halfOmega_conj, halfSqrtDisc_conj hα E Δ σ hz]
  simp only [Complex.star_def, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]

private lemma halfPhiTwo_conj {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ)) :
    halfPhiTwo α E Δ σ (star z) = star (halfPhiTwo α E Δ σ z) := by
  rw [halfPhiTwo_eq, halfPhiTwo_eq, halfOmega_conj, halfSqrtDisc_conj hα E Δ σ hz]
  simp only [Complex.star_def, map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal]

/-- Schwarz conjugation symmetry of `halfLaplaceCExt` away from the branch cut $[z_1^*, z_2]$. -/
theorem halfLaplaceCExt_conj {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (k : ℕ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (halfBranchZ1Star α E Δ σ) (halfBranchZ2 α E Δ σ)) :
    halfLaplaceCExt α E Δ σ k (star z) = star (halfLaplaceCExt α E Δ σ k z) := by
  rw [halfLaplaceCExt_def, halfLaplaceCExt_def, halfPhi_conj hα E Δ σ hz,
    halfPhiTwo_conj hα E Δ σ hz]
  simp only [Complex.star_def, map_mul, map_div₀, map_add, map_sub, map_one, map_pow, map_sum,
    map_neg, map_natCast, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Uniform bound $\|\varphi(z)\| \le e^{(E+\Delta)/2}$ on $\{\mathrm{Re}(z) > z_2\}$. -/
theorem norm_halfPhi_le_exp_half {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : halfBranchZ2 α E Δ σ < z.re) :
    ‖halfPhi α E Δ σ z‖ ≤ Real.exp ((E + Δ) / 2) := by
  have hw1 : 1 < (halfRescaledW α E Δ σ z).re :=
    (one_lt_halfRescaledW_re_iff hα E Δ σ z).mpr hz
  have hge := norm_add_sqrtW2SubOne_ge hw1
  have h1 : 1 ≤ ‖halfRescaledW α E Δ σ z + sqrtW2SubOne (halfRescaledW α E Δ σ z)‖ := by
    linarith [Real.sqrt_nonneg ((halfRescaledW α E Δ σ z).re ^ 2 - 1)]
  rw [halfPhi_eq_exp_div_add_sqrtW2SubOne hα.ne', norm_div, Complex.norm_exp, Complex.ofReal_re]
  exact div_le_self (Real.exp_pos _).le h1

/-- Uniform lower bound $e^E - 1 \le \|1 - \varphi_2(z)\|$ on $\{\mathrm{Re}(z) > -e^\sigma\}$. -/
theorem norm_one_sub_halfPhiTwo_ge {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {z : ℂ}
    (hz : -Real.exp σ < z.re) :
    Real.exp E - 1 ≤ ‖1 - halfPhiTwo α E Δ σ z‖ := by
  have ht2 := one_lt_norm_halfThetaTwo hα E Δ σ hz
  have hphi2 : Real.exp E < ‖halfPhiTwo α E Δ σ z‖ := by
    rw [halfPhiTwo_def, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    exact lt_mul_of_one_lt_right (Real.exp_pos E) ht2
  have hrev := norm_sub_norm_le (halfPhiTwo α E Δ σ z) (1 : ℂ)
  rw [norm_one] at hrev
  rw [norm_sub_rev]
  linarith

private lemma norm_le_norm_sub_halfPoleS {E σ : ℝ} (hE : 0 < E) {z : ℂ} (hz : 0 < z.re) :
    ‖z‖ ≤ ‖z - (halfPoleS E σ : ℂ)‖ := by
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hre_le : z.re ^ 2 ≤ (z.re - halfPoleS E σ) ^ 2 :=
    pow_le_pow_left₀ hz.le (by linarith) 2
  have hns : Complex.normSq z ≤ Complex.normSq (z - (halfPoleS E σ : ℂ)) := by
    simp only [Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero]
    linarith
  calc ‖z‖ = Real.sqrt (Complex.normSq z) := Complex.norm_def z
    _ ≤ Real.sqrt (Complex.normSq (z - (halfPoleS E σ : ℂ))) := Real.sqrt_le_sqrt hns
    _ = ‖z - (halfPoleS E σ : ℂ)‖ := (Complex.norm_def _).symm

/-- Half-plane decay of order $0$ (`1 / (1 + ‖z‖)^2`) on $\{\mathrm{Re}(z) > 0\}$ for
`halfLaplaceCExt`. -/
theorem hasHalfPlaneDecay_halfLaplaceCExt {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hED : 0 < E + Δ)
    (σ : ℝ) (k : ℕ) :
    HasHalfPlaneDecay 0 0 (halfLaplaceCExt α E Δ σ k) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨differentiableOn_halfLaplaceCExt_rightHalfPlane hα hE hED σ k, fun σ₁ hσ₁ ↦ ?_⟩
  set P : ℝ := Real.exp ((E + Δ) / 2)
  set D : ℝ := Real.exp E - 1
  have hD_pos : 0 < D := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  set M : ℝ := Real.exp (-(k : ℝ) * E) * (1 + σ₁⁻¹) ^ 2 *
    (1 + (|Real.exp Δ - 1| / D) *
      ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j))
  refine ⟨M, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.re := hσ₁.trans_le hz
  have hz_z2 : halfBranchZ2 α E Δ σ < z.re := (halfBranchZ2_neg hα.le E Δ σ).trans hz_pos
  have hz_neg : -Real.exp σ < z.re := (neg_lt_zero.mpr (Real.exp_pos σ)).trans hz_pos
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hnorm_le : ‖z‖ ≤ ‖z - (halfPoleS E σ : ℂ)‖ := norm_le_norm_sub_halfPoleS hE hz_pos
  have h1z : 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z‖ := by
    have hσz : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have h1le : 1 ≤ σ₁⁻¹ * ‖z‖ := (le_inv_mul_iff₀ hσ₁).mpr (by rw [mul_one]; exact hσz)
    nlinarith [norm_nonneg z]
  have hden_ge : (1 + ‖z‖) ^ 2 ≤ (1 + σ₁⁻¹) ^ 2 * ‖z * (z - (halfPoleS E σ : ℂ))‖ := by
    calc (1 + ‖z‖) ^ 2
        ≤ ((1 + σ₁⁻¹) * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1z 2
      _ = (1 + σ₁⁻¹) ^ 2 * (‖z‖ * ‖z‖) := by ring
      _ ≤ (1 + σ₁⁻¹) ^ 2 * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) := by gcongr
      _ = (1 + σ₁⁻¹) ^ 2 * ‖z * (z - (halfPoleS E σ : ℂ))‖ := by rw [norm_mul]
  have h1_pos : (0 : ℝ) < (1 + ‖z‖) ^ 2 := by positivity
  have hden_pos : (0 : ℝ) < ‖z * (z - (halfPoleS E σ : ℂ))‖ := by
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
    have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith
    exact norm_pos_iff.mpr (mul_ne_zero hz0 (sub_ne_zero.mpr hzS))
  have hpref : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) / (z * (z - (halfPoleS E σ : ℂ)))‖ ≤
      Real.exp (-(k : ℝ) * E) * (1 + σ₁⁻¹) ^ 2 / (1 + ‖z‖) ^ 2 := by
    rw [norm_div, Complex.norm_exp]
    have hre : (-((k : ℕ) : ℂ) * (E : ℂ)).re = -(k : ℝ) * E := by simp
    rw [hre, div_le_div_iff₀ hden_pos h1_pos]
    calc Real.exp (-(k : ℝ) * E) * (1 + ‖z‖) ^ 2
        ≤ Real.exp (-(k : ℝ) * E) * ((1 + σ₁⁻¹) ^ 2 * ‖z * (z - (halfPoleS E σ : ℂ))‖) :=
          mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos _).le
      _ = Real.exp (-(k : ℝ) * E) * (1 + σ₁⁻¹) ^ 2 * ‖z * (z - (halfPoleS E σ : ℂ))‖ := by ring
  have hphi_bd : ‖halfPhi α E Δ σ z‖ ≤ P := norm_halfPhi_le_exp_half hα E Δ σ hz_z2
  have hdenB : D ≤ ‖1 - halfPhiTwo α E Δ σ z‖ := norm_one_sub_halfPhiTwo_ge hα E Δ σ hz_neg
  have hsum1 : ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ ≤
      ∑ j ∈ Finset.range (k + 1), P ^ j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi_bd j)
  have hsum0 : ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤ ∑ j ∈ Finset.range k, P ^ j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hphi_bd j)
  have hbr : ‖1 + ((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
        ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ ≤
      1 + (|Real.exp Δ - 1| / D) *
        ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j) := by
    have hexpD : ‖Complex.exp (Δ : ℂ) - 1‖ = |Real.exp Δ - 1| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have hexpE : ‖Complex.exp (E : ℂ)‖ = Real.exp E := by
      rw [Complex.norm_exp, Complex.ofReal_re]
    have hdiv : ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ ≤
        |Real.exp Δ - 1| / D := by
      rw [norm_div, hexpD]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hD_pos hdenB
    have hsub : ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
          Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ ≤
        (∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j := by
      calc _ ≤ ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ +
              ‖Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ :=
            norm_sub_le _ _
        _ = ‖∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j‖ +
              Real.exp E * ‖∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
            rw [norm_mul, hexpE]
        _ ≤ (∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j := by
            gcongr
    calc _ ≤ ‖(1 : ℂ)‖ + ‖((Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)) *
              ((∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j)‖ :=
          norm_add_le _ _
      _ = 1 + ‖(Complex.exp (Δ : ℂ) - 1) / (1 - halfPhiTwo α E Δ σ z)‖ *
              ‖(∑ j ∈ Finset.range (k + 1), halfPhi α E Δ σ z ^ j) -
                Complex.exp (E : ℂ) * ∑ j ∈ Finset.range k, halfPhi α E Δ σ z ^ j‖ := by
          rw [norm_one, norm_mul]
      _ ≤ 1 + (|Real.exp Δ - 1| / D) *
              ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j) := by
          gcongr
  rw [halfLaplaceCExt_def, norm_mul]
  calc _ ≤ (Real.exp (-(k : ℝ) * E) * (1 + σ₁⁻¹) ^ 2 / (1 + ‖z‖) ^ 2) *
          (1 + (|Real.exp Δ - 1| / D) *
            ((∑ j ∈ Finset.range (k + 1), P ^ j) + Real.exp E * ∑ j ∈ Finset.range k, P ^ j)) :=
        mul_le_mul hpref hbr (norm_nonneg _) (by positivity)
    _ = M / (1 + ‖z‖) ^ 2 := by simp only [M]; ring

/-- Exact Bromwich Laplace inversion formula for the $k$-th complex coordinate of the half-line
solution: for all $\delta > 0$ and $t \ge 0$,
$$n_k(t) = \frac{1}{2\pi} \mathrm{Re} \int_{-\infty}^{\infty} e^{(\delta + i y) t}
\hat{n}_k(\delta + i y)\,dy.$$ -/
theorem halfC_halfLineSol_eq_bromwichHalfPlaneReal {α E Δ σ δ t : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hED : 0 < E + Δ) (hδ : 0 < δ) (ht : 0 ≤ t) (k : ℕ) :
    halfC (halfLineSol α E Δ σ t) k = bromwichHalfPlaneReal δ (halfLaplaceCExt α E Δ σ k) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [halfLineSol_zero, halfC_halfInit,
      bromwichHalfPlaneReal_eq_zero_of_nonpos (hasHalfPlaneDecay_halfLaplaceCExt hα hE hED σ k)
        hδ le_rfl]
  · have hdec := hasHalfPlaneDecay_halfLaplaceCExt (σ := σ) hα hE hED k
    have hcont_k : Continuous (fun s : ℝ ↦ halfC (halfLineSol α E Δ σ s) k) := by
      simp_rw [halfC_def, ← halfCoordCLM_apply]
      exact (halfCoordCLM (some k)).continuous.comp (continuous_halfLineSol α E Δ σ)
    have hf_cont : ContinuousOn (fun s : ℝ ↦ halfC (halfLineSol α E Δ σ s) k) (Ioi 0) :=
      hcont_k.continuousOn
    have hg_cont : ContinuousOn (bromwichHalfPlaneReal δ (halfLaplaceCExt α E Δ σ k)) (Ioi 0) :=
      (continuous_bromwichHalfPlaneReal hdec hδ).continuousOn
    have hf_int : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(1 * s)) * halfC (halfLineSol α E Δ σ s) k) (Ioi 0) := by
      have hcont : Continuous fun s : ℝ ↦
          Real.exp (-(1 * s)) * halfC (halfLineSol α E Δ σ s) k :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(1 * s))).mul hcont_k
      refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul 1).mono' hcont.aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (halfC_halfLineSol_nonneg hα.le hE (mem_Ioi.mp hs).le k)]
      simpa using mul_le_mul_of_nonneg_left (halfC_halfLineSol_le_one hα.le hE
        (mem_Ioi.mp hs).le k) (Real.exp_pos _).le
    have hg_int : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(1 * s)) * bromwichHalfPlaneReal δ (halfLaplaceCExt α E Δ σ k) s)
        (Ioi 0) := by
      simpa using integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdec hδ zero_lt_one
    have hlap : ∀ r ≥ (1 : ℝ),
        (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * halfC (halfLineSol α E Δ σ s) k) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) *
            bromwichHalfPlaneReal δ (halfLaplaceCExt α E Δ σ k) s := fun r hr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hr_re : 0 < (r : ℂ).re := by simpa using hr_pos
      have hbr_eq := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hδ hr_pos
      have hlhs_re : (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * halfC (halfLineSol α E Δ σ s) k) =
          (halfLaplaceC α E Δ σ k (r : ℂ)).re := by
        rw [halfLaplaceC_def]
        have hcongr : (fun s : ℝ ↦ Complex.exp (-(r : ℂ) * (s : ℂ)) *
              (halfC (halfLineSol α E Δ σ s) k : ℂ)) =
            fun s : ℝ ↦ ((Real.exp (-(r * s)) * halfC (halfLineSol α E Δ σ s) k : ℝ) : ℂ) := by
          ext s; push_cast [Complex.ofReal_exp]; simp
        rw [hcongr]
        have h_of : (∫ s in Ioi (0 : ℝ),
              ((Real.exp (-(r * s)) * halfC (halfLineSol α E Δ σ s) k : ℝ) : ℂ)) =
            ((∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * halfC (halfLineSol α E Δ σ s) k : ℝ) :
              ℂ) := integral_ofReal
        rw [h_of, Complex.ofReal_re]
      rw [hlhs_re, halfLaplaceC_eq_ext hα hE hED k hr_re]
      simpa using hbr_eq.symm
    exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap (mem_Ioi.mpr ht_pos)

end BromwichInversion

/-! ### $\hat{\ell}_k + \hat{h}_k$ Decomposition -/

section EllAndHDecomposition

/-- Particular-pole component $\hat{\ell}_k(z) = e^{-k E} A(z) \hat{n}_S(z)$ of $\hat{n}_k(z)$. -/
@[expose] noncomputable def halfLaplaceEll (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z

theorem halfLaplaceEll_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceEll α E Δ σ k z =
      Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfCoeffA α E Δ σ z *
        halfLaplaceSFormula E σ z := rfl

/-- Boundary-scattering component $\hat{h}_k(z) = e^{-k E} A(z) \hat{n}_S(z) B(z) \varphi(z)^k$
of $\hat{n}_k(z)$. -/
@[expose] noncomputable def halfLaplaceH (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfCoeffA α E Δ σ z * halfLaplaceSFormula E σ z *
    halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k

theorem halfLaplaceH_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceH α E Δ σ k z =
      Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * halfCoeffA α E Δ σ z *
        halfLaplaceSFormula E σ z * halfCoeffB α E Δ σ z * halfPhi α E Δ σ z ^ k := rfl

theorem halfLaplaceCExt_eq_add_halfLaplaceH {α : ℝ} (hα : 0 < α) {E Δ σ : ℝ} (hED : 0 < E + Δ)
    {z : ℂ} (hzA : z ≠ (halfPoleA α E Δ σ : ℂ)) (hz : -Real.exp σ < z.re) (k : ℕ) :
    halfLaplaceCExt α E Δ σ k z =
      halfLaplaceEll α E Δ σ k z + halfLaplaceH α E Δ σ k z := by
  rw [halfLaplaceCExt_eq_formula hα.ne' hzA (halfCoeffB_denom_ne_zero_of_gt_neg_exp hα E Δ σ hz)
    (one_sub_halfPhiTwo_ne_zero hα hED σ z) k, halfLaplaceCFormula_def, halfLaplaceEll_def,
    halfLaplaceH_def]
  ring

theorem differentiableAt_halfLaplaceEll {α E Δ σ : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzS : z ≠ (halfPoleS E σ : ℂ)) (hzA : z ≠ (halfPoleA α E Δ σ : ℂ)) (k : ℕ) :
    DifferentiableAt ℂ (halfLaplaceEll α E Δ σ k) z := by
  rw [show halfLaplaceEll α E Δ σ k = fun u ↦
      Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * (u - (halfPoleA α E Δ σ : ℂ))⁻¹ *
        ((u + Complex.exp (σ : ℂ)) / (u * (u - (halfPoleS E σ : ℂ)))) from
    funext fun u ↦ by rw [halfLaplaceEll_def, halfCoeffA_def, halfLaplaceSFormula_def]]
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (u - (halfPoleA α E Δ σ : ℂ))⁻¹) z :=
    (differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hzA)
  have h2 : DifferentiableAt ℂ
      (fun u : ℂ ↦ (u + Complex.exp (σ : ℂ)) / (u * (u - (halfPoleS E σ : ℂ)))) z :=
    (differentiableAt_id.add (differentiableAt_const _)).div
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _)))
      (mul_ne_zero hz0 (sub_ne_zero.mpr hzS))
  exact ((differentiableAt_const _).mul h1).mul h2

theorem hasHalfPlaneDecay_halfLaplaceEll {α E : ℝ} (hE : 0 < E) (Δ σ : ℝ) (k : ℕ) :
    HasHalfPlaneDecay (max 0 (halfPoleA α E Δ σ)) 0 (halfLaplaceEll α E Δ σ k) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨fun z hz ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hz_pos : 0 < z.re := (le_max_left 0 _).trans_lt hz
    have hz_A : halfPoleA α E Δ σ < z.re := (le_max_right 0 _).trans_lt hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
    have hzS : z ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
      linarith [halfPoleS_neg hE σ]
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this; linarith
    exact (differentiableAt_halfLaplaceEll hz0 hzS hzA k).differentiableWithinAt
  · have hσ₁_pos : 0 < σ₁ := (le_max_left 0 _).trans_lt hσ₁
    set d : ℝ := σ₁ - max 0 (halfPoleA α E Δ σ)
    have hd_pos : 0 < d := sub_pos.mpr hσ₁
    set C : ℝ := Real.exp (-(k : ℝ) * E) * (1 + Real.exp σ * σ₁⁻¹) *
      (1 + σ₁⁻¹) ^ 2 * (1 + |halfPoleA α E Δ σ| * d⁻¹)
    refine ⟨C, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < z.re := hσ₁_pos.trans_le hz
    have hz_norm_ge : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have hz_norm_pos : 0 < ‖z‖ := hσ₁_pos.trans_le hz_norm_ge
    have hnorm_S : ‖z‖ ≤ ‖z - (halfPoleS E σ : ℂ)‖ := norm_le_norm_sub_halfPoleS hE hz_pos
    have hnorm_A_ge : d ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
      have hre : d ≤ (z - (halfPoleA α E Δ σ : ℂ)).re := by
        simp only [sub_re, Complex.ofReal_re, d]
        linarith [le_max_right 0 (halfPoleA α E Δ σ)]
      exact hre.trans (Complex.re_le_norm _)
    have hA_pos : 0 < ‖z - (halfPoleA α E Δ σ : ℂ)‖ := hd_pos.trans_le hnorm_A_ge
    have h1z : 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z‖ := by
      have h1 : 1 ≤ σ₁⁻¹ * ‖z‖ := (le_inv_mul_iff₀ hσ₁_pos).mpr (by rw [mul_one]; exact hz_norm_ge)
      nlinarith [norm_nonneg z]
    have hden_ge : (1 + ‖z‖) ^ 2 ≤
        (1 + σ₁⁻¹) ^ 2 * (1 + |halfPoleA α E Δ σ| * d⁻¹) *
          (‖z - (halfPoleA α E Δ σ : ℂ)‖ * ‖z - (halfPoleS E σ : ℂ)‖) := by
      have hz_le_A : ‖z‖ ≤ (1 + |halfPoleA α E Δ σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
        have h1 : 1 ≤ d⁻¹ * ‖z - (halfPoleA α E Δ σ : ℂ)‖ :=
          (le_inv_mul_iff₀ hd_pos).mpr (by rw [mul_one]; exact hnorm_A_ge)
        have htri : ‖z‖ ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ + |halfPoleA α E Δ σ| := by
          calc ‖z‖ = ‖(z - (halfPoleA α E Δ σ : ℂ)) + (halfPoleA α E Δ σ : ℂ)‖ := by
                congr 1; ring
            _ ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ + ‖(halfPoleA α E Δ σ : ℂ)‖ := norm_add_le _ _
            _ = ‖z - (halfPoleA α E Δ σ : ℂ)‖ + |halfPoleA α E Δ σ| := by
                rw [Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ + |halfPoleA α E Δ σ| * 1 := by
              simpa using htri
          _ ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ +
                |halfPoleA α E Δ σ| * (d⁻¹ * ‖z - (halfPoleA α E Δ σ : ℂ)‖) := by gcongr
          _ = (1 + |halfPoleA α E Δ σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by ring
      have hA1 : 1 + ‖z‖ ≤
          (1 + σ₁⁻¹) * (1 + |halfPoleA α E Δ σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
        calc 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z‖ := h1z
          _ ≤ (1 + σ₁⁻¹) * ((1 + |halfPoleA α E Δ σ| * d⁻¹) *
                ‖z - (halfPoleA α E Δ σ : ℂ)‖) := by gcongr
          _ = (1 + σ₁⁻¹) * (1 + |halfPoleA α E Δ σ| * d⁻¹) *
                ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by ring
      have hS1 : 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z - (halfPoleS E σ : ℂ)‖ :=
        h1z.trans (mul_le_mul_of_nonneg_left hnorm_S (by positivity))
      calc (1 + ‖z‖) ^ 2 = (1 + ‖z‖) * (1 + ‖z‖) := sq _
        _ ≤ ((1 + σ₁⁻¹) * (1 + |halfPoleA α E Δ σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖) *
              ((1 + σ₁⁻¹) * ‖z - (halfPoleS E σ : ℂ)‖) :=
            mul_le_mul hA1 hS1 (by positivity) (by positivity)
        _ = (1 + σ₁⁻¹) ^ 2 * (1 + |halfPoleA α E Δ σ| * d⁻¹) *
              (‖z - (halfPoleA α E Δ σ : ℂ)‖ * ‖z - (halfPoleS E σ : ℂ)‖) := by ring
    have hnum : ‖z + Complex.exp (σ : ℂ)‖ / ‖z‖ ≤ 1 + Real.exp σ * σ₁⁻¹ := by
      have h1 : Real.exp σ ≤ Real.exp σ * σ₁⁻¹ * ‖z‖ := by
        have hle : 1 ≤ σ₁⁻¹ * ‖z‖ :=
          (le_inv_mul_iff₀ hσ₁_pos).mpr (by rw [mul_one]; exact hz_norm_ge)
        nlinarith [Real.exp_pos σ]
      rw [div_le_iff₀ hz_norm_pos]
      calc ‖z + Complex.exp (σ : ℂ)‖ ≤ ‖z‖ + ‖Complex.exp (σ : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + Real.exp σ := by rw [Complex.norm_exp, Complex.ofReal_re]
        _ ≤ ‖z‖ + Real.exp σ * σ₁⁻¹ * ‖z‖ := by gcongr
        _ = (1 + Real.exp σ * σ₁⁻¹) * ‖z‖ := by ring
    have hinv_den : (‖z - (halfPoleA α E Δ σ : ℂ)‖ * ‖z - (halfPoleS E σ : ℂ)‖)⁻¹ ≤
        (1 + σ₁⁻¹) ^ 2 * (1 + |halfPoleA α E Δ σ| * d⁻¹) / (1 + ‖z‖) ^ 2 := by
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀
        (mul_pos hA_pos (hz_norm_pos.trans_le hnorm_S))]
      linarith [hden_ge]
    rw [halfLaplaceEll_def, halfCoeffA_def, halfLaplaceSFormula_def, norm_mul, norm_mul, norm_inv,
      norm_div, Complex.norm_exp, norm_mul]
    have hre : (-((k : ℕ) : ℂ) * (E : ℂ)).re = -(k : ℝ) * E := by simp
    rw [hre]
    calc Real.exp (-(k : ℝ) * E) * ‖z - (halfPoleA α E Δ σ : ℂ)‖⁻¹ *
          (‖z + Complex.exp (σ : ℂ)‖ / (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖))
        = Real.exp (-(k : ℝ) * E) * (‖z + Complex.exp (σ : ℂ)‖ / ‖z‖) *
            (‖z - (halfPoleA α E Δ σ : ℂ)‖ * ‖z - (halfPoleS E σ : ℂ)‖)⁻¹ := by
          rw [mul_inv]; ring
      _ ≤ Real.exp (-(k : ℝ) * E) * (1 + Real.exp σ * σ₁⁻¹) *
            ((1 + σ₁⁻¹) ^ 2 * (1 + |halfPoleA α E Δ σ| * d⁻¹) / (1 + ‖z‖) ^ 2) := by
          gcongr
      _ = C / (1 + ‖z‖) ^ 2 := by simp only [C]; ring

theorem hasHalfPlaneDecay_halfLaplaceH {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hED : 0 < E + Δ)
    (σ : ℝ) (k : ℕ) :
    HasHalfPlaneDecay (max 0 (halfPoleA α E Δ σ)) 0 (halfLaplaceH α E Δ σ k) := by
  have hdiff := ((hasHalfPlaneDecay_halfLaplaceCExt hα hE hED σ k).mono_abscissa
    (le_max_left 0 (halfPoleA α E Δ σ))).sub (hasHalfPlaneDecay_halfLaplaceEll (α := α) hE Δ σ k)
  rw [hasHalfPlaneDecay_iff] at hdiff ⊢
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz_pos : 0 < z.re := (le_max_left 0 _).trans_lt hz
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
      linarith [(le_max_right 0 (halfPoleA α E Δ σ)).trans_lt hz]
    have heq : EqOn (fun u ↦ halfLaplaceCExt α E Δ σ k u - halfLaplaceEll α E Δ σ k u)
        (halfLaplaceH α E Δ σ k) {u : ℂ | max 0 (halfPoleA α E Δ σ) < u.re} := fun u hu ↦ by
      have hu_pos : 0 < u.re := (le_max_left 0 _).trans_lt hu
      have hu_A : u ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
        have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
        linarith [(le_max_right 0 (halfPoleA α E Δ σ)).trans_lt hu]
      have hsum := halfLaplaceCExt_eq_add_halfLaplaceH hα hED hu_A
        ((neg_lt_zero.mpr (Real.exp_pos σ)).trans hu_pos) k
      linear_combination hsum
    exact (hdiff.1 z hz).congr (fun u hu ↦ (heq hu).symm) (heq hz).symm
  · intro σ₁ hσ₁
    obtain ⟨C, hC0, hC⟩ := hdiff.2 σ₁ hσ₁
    refine ⟨C, hC0, fun z hz ↦ ?_⟩
    have hz_lt : max 0 (halfPoleA α E Δ σ) < z.re := hσ₁.trans_le hz
    have hz_pos : 0 < z.re := (le_max_left 0 _).trans_lt hz_lt
    have hzA : z ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.ofReal_re] at this
      linarith [(le_max_right 0 (halfPoleA α E Δ σ)).trans_lt hz_lt]
    have hsum := halfLaplaceCExt_eq_add_halfLaplaceH hα hED hzA
      ((neg_lt_zero.mpr (Real.exp_pos σ)).trans hz_pos) k
    have hsub : halfLaplaceH α E Δ σ k z =
        halfLaplaceCExt α E Δ σ k z - halfLaplaceEll α E Δ σ k z := by
      linear_combination -hsum
    rw [hsub]; exact hC z hz

theorem verticalIntegrable_of_continuous_norm_le_div_one_add_sq {f : ℂ → ℂ} {a C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I))
    (hbd : ∀ y : ℝ, ‖f ((a : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2)) :
    Complex.VerticalIntegrable f a := by
  have hint : Integrable (fun y : ℝ ↦ C / (1 + y ^ 2)) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  exact hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)

theorem verticalIntegrable_cexp_halfLaplaceEll {α E Δ σ δ t : ℝ} (hE : 0 < E) (hδ : 0 < δ)
    (hδA : δ ≠ halfPoleA α E Δ σ) (k : ℕ) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceEll α E Δ σ k z) δ := by
  have hline : Continuous fun y : ℝ ↦ (δ : ℂ) + (y : ℂ) * I := by fun_prop
  have hcont : Continuous fun y : ℝ ↦
      Complex.exp (((δ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        halfLaplaceEll α E Δ σ k ((δ : ℂ) + (y : ℂ) * I) := by
    refine Continuous.mul ((hline.mul continuous_const).cexp) ?_
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hz0 : (δ : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hzS : (δ : ℂ) + (y : ℂ) * I ≠ (halfPoleS E σ : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [halfPoleS_neg hE σ]
    have hzA : (δ : ℂ) + (y : ℂ) * I ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have this := congrArg Complex.re h
      simp only [Complex.ofReal_re] at this
      have hre : ((δ : ℂ) + (y : ℂ) * I).re = δ := by simp
      exact hδA (hre ▸ this)
    have hcomp : ContinuousAt (fun u : ℂ ↦ halfLaplaceEll α E Δ σ k u)
        ((δ : ℂ) + (y : ℂ) * I) := (differentiableAt_halfLaplaceEll hz0 hzS hzA k).continuousAt
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (δ : ℂ) + (u : ℂ) * I)
      (g := halfLaplaceEll α E Δ σ k) hcomp hline.continuousAt
  set d : ℝ := |δ - halfPoleA α E Δ σ|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hδA)
  set C : ℝ := Real.exp (δ * t) * Real.exp (-(k : ℝ) * E) *
    (1 + |δ + Real.exp σ| * d⁻¹) * (1 + δ⁻¹ ^ 2)
  refine verticalIntegrable_of_continuous_norm_le_div_one_add_sq hcont (C := C) fun y ↦ ?_
  set z : ℂ := (δ : ℂ) + (y : ℂ) * I
  have hz_re : z.re = δ := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnorm_sq : ‖z‖ ^ 2 = δ ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, sq, sq]
  have hnorm_S : ‖z‖ ≤ ‖z - (halfPoleS E σ : ℂ)‖ := norm_le_norm_sub_halfPoleS hE (hz_re ▸ hδ)
  have hA_d : d ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
    have h1 : d ≤ |(z - (halfPoleA α E Δ σ : ℂ)).re| := by
      simp only [sub_re, Complex.ofReal_re, hz_re, d]; rfl
    exact h1.trans (Complex.abs_re_le_norm _)
  have hA_y : |y| ≤ ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
    have h1 : |y| = |(z - (halfPoleA α E Δ σ : ℂ)).im| := by simp [z]
    rw [h1]; exact Complex.abs_im_le_norm _
  have hnum_A : ‖z + Complex.exp (σ : ℂ)‖ ≤
      (1 + |δ + Real.exp σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖ := by
    have h1 : ‖z + Complex.exp (σ : ℂ)‖ ≤ |δ + Real.exp σ| + |y| := by
      have hsp : z + Complex.exp (σ : ℂ) =
          ((δ + Real.exp σ : ℝ) : ℂ) + (y : ℂ) * I := by
        simp only [z]; push_cast [Complex.ofReal_exp]; ring
      rw [hsp]
      calc ‖((δ + Real.exp σ : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ ‖((δ + Real.exp σ : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = |δ + Real.exp σ| + |y| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one]
    have h2 : |δ + Real.exp σ| ≤ |δ + Real.exp σ| * (d⁻¹ * ‖z - (halfPoleA α E Δ σ : ℂ)‖) := by
      have hd1 : 1 ≤ d⁻¹ * ‖z - (halfPoleA α E Δ σ : ℂ)‖ :=
        (le_inv_mul_iff₀ hd_pos).mpr (by rw [mul_one]; exact hA_d)
      exact le_mul_of_one_le_right (abs_nonneg _) hd1
    linarith [h1, h2, hA_y]
  have hden_ge : 1 + y ^ 2 ≤ (1 + δ⁻¹ ^ 2) * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖) := by
    have h1 : 1 ≤ δ⁻¹ ^ 2 * (δ ^ 2 + y ^ 2) := by
      have hsq : 1 = δ⁻¹ ^ 2 * δ ^ 2 := by field_simp [hδ.ne']
      nlinarith [sq_nonneg y, sq_nonneg δ⁻¹]
    have hzy : δ ^ 2 + y ^ 2 ≤ ‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖ := by
      rw [← hnorm_sq, sq]
      exact mul_le_mul_of_nonneg_left hnorm_S (norm_nonneg z)
    nlinarith [sq_nonneg δ⁻¹, sq_nonneg y]
  have hexp_t : ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (δ * t) := by
    rw [Complex.norm_exp]; simp [z]
  have hexp_E : ‖Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ))‖ = Real.exp (-(k : ℝ) * E) := by
    rw [Complex.norm_exp]; simp
  have hS_pos : 0 < ‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖ := by
    have hz_pos : 0 < ‖z‖ := hδ.trans_le (hz_re ▸ Complex.re_le_norm z)
    exact mul_pos hz_pos (hz_pos.trans_le hnorm_S)
  have hA_pos : 0 < ‖z - (halfPoleA α E Δ σ : ℂ)‖ := hd_pos.trans_le hA_d
  have hfrac : ‖z + Complex.exp (σ : ℂ)‖ /
        (‖z - (halfPoleA α E Δ σ : ℂ)‖ * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖)) ≤
      (1 + |δ + Real.exp σ| * d⁻¹) * (1 + δ⁻¹ ^ 2) / (1 + y ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hA_pos hS_pos) (by positivity)]
    calc ‖z + Complex.exp (σ : ℂ)‖ * (1 + y ^ 2)
        ≤ ((1 + |δ + Real.exp σ| * d⁻¹) * ‖z - (halfPoleA α E Δ σ : ℂ)‖) *
            ((1 + δ⁻¹ ^ 2) * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖)) :=
          mul_le_mul hnum_A hden_ge (by positivity) (by positivity)
      _ = (1 + |δ + Real.exp σ| * d⁻¹) * (1 + δ⁻¹ ^ 2) *
            (‖z - (halfPoleA α E Δ σ : ℂ)‖ * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖)) := by ring
  rw [norm_mul, hexp_t, halfLaplaceEll_def, halfCoeffA_def, halfLaplaceSFormula_def, norm_mul,
    norm_mul, hexp_E, norm_inv, norm_div, norm_mul]
  calc Real.exp (δ * t) * (Real.exp (-(k : ℝ) * E) * ‖z - (halfPoleA α E Δ σ : ℂ)‖⁻¹ *
          (‖z + Complex.exp (σ : ℂ)‖ / (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖)))
      = Real.exp (δ * t) * Real.exp (-(k : ℝ) * E) *
          (‖z + Complex.exp (σ : ℂ)‖ /
            (‖z - (halfPoleA α E Δ σ : ℂ)‖ * (‖z‖ * ‖z - (halfPoleS E σ : ℂ)‖))) := by
        rw [inv_eq_one_div]; ring
    _ ≤ Real.exp (δ * t) * Real.exp (-(k : ℝ) * E) *
          ((1 + |δ + Real.exp σ| * d⁻¹) * (1 + δ⁻¹ ^ 2) / (1 + y ^ 2)) := by gcongr
    _ = C / (1 + y ^ 2) := by simp only [C]; ring

theorem verticalIntegrable_cexp_halfLaplaceH {α E Δ σ δ t : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hED : 0 < E + Δ) (hδ : 0 < δ) (hδA : δ ≠ halfPoleA α E Δ σ) (k : ℕ) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceH α E Δ σ k z) δ := by
  have h1 := (hasHalfPlaneDecay_halfLaplaceCExt hα hE hED σ k).verticalIntegrable_cexp_mul hδ t
  have h2 := verticalIntegrable_cexp_halfLaplaceEll (α := α) (Δ := Δ) (σ := σ) (t := t) hE hδ hδA k
  refine (h1.sub h2).congr (Eventually.of_forall fun y ↦ ?_)
  have hzA : ((δ : ℂ) + (y : ℂ) * I) ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
    have this := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    have hre' : ((δ : ℂ) + (y : ℂ) * I).re = δ := by simp
    exact hδA (hre' ▸ this)
  have hre : -Real.exp σ < ((δ : ℂ) + (y : ℂ) * I).re := by
    simp; linarith [Real.exp_pos σ]
  have hsum := halfLaplaceCExt_eq_add_halfLaplaceH hα hED hzA hre k
  dsimp only [Pi.sub_apply]
  rw [hsum]; ring

theorem bromwichHalfPlaneReal_halfLaplaceCExt_eq_add {α E Δ σ δ t : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hED : 0 < E + Δ) (hδ : 0 < δ) (hδA : δ ≠ halfPoleA α E Δ σ) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceCExt α E Δ σ k) t =
      bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t +
        bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ k) t := by
  have h1 := verticalIntegrable_cexp_halfLaplaceEll (α := α) (Δ := Δ) (σ := σ) (t := t) hE hδ hδA k
  have h2 := verticalIntegrable_cexp_halfLaplaceH (t := t) hα hE hED hδ hδA k
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def,
    bromwichHalfPlane_def, bromwichHalfPlane_def, bromwichHalfPlane_def]
  have hcongr : verticalLineIntegral δ
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z) =
      verticalLineIntegral δ
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceEll α E Δ σ k z) +
      verticalLineIntegral δ
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceH α E Δ σ k z) := by
    rw [← verticalLineIntegral_add h1 h2]
    refine verticalLineIntegral_congr fun y ↦ ?_
    have hzA : ((δ : ℂ) + (y : ℂ) * I) ≠ (halfPoleA α E Δ σ : ℂ) := fun h ↦ by
      have this := congrArg Complex.re h
      simp only [Complex.ofReal_re] at this
      have hre' : ((δ : ℂ) + (y : ℂ) * I).re = δ := by simp
      exact hδA (hre' ▸ this)
    have hre : -Real.exp σ < ((δ : ℂ) + (y : ℂ) * I).re := by
      simp; linarith [Real.exp_pos σ]
    rw [halfLaplaceCExt_eq_add_halfLaplaceH hα hED hzA hre k]; ring
  rw [hcongr, Complex.add_re]

end EllAndHDecomposition

end Papers.arxiv_2508_19983
