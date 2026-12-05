module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic
public import Papers.arxiv_2509_03439.HansonWrightInterpPrep

import PaperLib.Probability.Concentration.SubWeibullSum
import PaperLib.Probability.Moments.SubGaussianMoments
import PaperLib.Probability.Moments.SubWeibullMomentsExt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2509_03439.HansonWrightBase
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Basic

/-!
# Symmetric Truncation, Centered Diagonal `L^p`, and Herbst `L^q` Bounds (`1 < α < 2`)

This module formalizes symmetric truncation, centered diagonal quadratic-form $L^p$ bounds,
expected $\ell^{\alpha^*}$ norm bounds, Herbst $L^q$ concentration for bounded coordinates, and
exponential tail second-moment bounds for the `1 < α < 2` interpolation regime of Theorem 3.1
(`thm:3.1`, `main.tex:178-183`) of *Concentration Inequalities for Sub-Weibull Random Tensors*
(`arXiv:2509.03439v2`).

## Main definitions

* `truncY`, `truncZ`: symmetric truncation $Y = x \mathbf{1}_{|x| \le M_0}$ and tail
  $Z = x \mathbf{1}_{|x| > M_0}$.
* `cDiagInterp`, `cExpY`, `cTailZ`: explicit $\alpha$-dependent constants.

## Main results

* `trunc_properties`: preservation of independence, symmetry, and unit $\psi_\alpha$-norm under
  odd contraction-bounded maps.
* `diag_centered_lp_bound`: centered diagonal quadratic-form $L^p$ moment bound.
* `expected_lpVecNorm_truncY_le`, `herbst_lp_truncY_le`: expected $\ell^{\alpha^*}$ norm and Herbst
  $L^q$ concentration for bounded independent coordinates.
* `tail_truncZ_expected_sq_le`: exponential second-moment tail bound for `truncZ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix

namespace Papers.arxiv_2509_03439

/-! ### Symmetric Truncation, Centered Diagonal `L^p`, Expected Norm, and Herbst `L^q` Bounds -/

section TruncationAndPrep

/-- Bounded truncation $Y(x) = x \mathbf{1}_{|x| \le M_0}$. -/
noncomputable def truncY (M₀ x : ℝ) : ℝ := if |x| ≤ M₀ then x else 0

/-- Tail truncation $Z(x) = x \mathbf{1}_{|x| > M_0}$. -/
noncomputable def truncZ (M₀ x : ℝ) : ℝ := if M₀ < |x| then x else 0

/-- Exact decomposition `truncY M₀ x + truncZ M₀ x = x`. -/
theorem truncY_add_truncZ (M₀ x : ℝ) : truncY M₀ x + truncZ M₀ x = x := by
  dsimp [truncY, truncZ]; split_ifs <;> linarith

/-- Odd symmetry `truncY M₀ (-x) = -truncY M₀ x`. -/
theorem truncY_odd (M₀ x : ℝ) : truncY M₀ (-x) = -truncY M₀ x := by
  dsimp [truncY]; rw [abs_neg]; split_ifs <;> ring

/-- Odd symmetry `truncZ M₀ (-x) = -truncZ M₀ x`. -/
theorem truncZ_odd (M₀ x : ℝ) : truncZ M₀ (-x) = -truncZ M₀ x := by
  dsimp [truncZ]; rw [abs_neg]; split_ifs <;> ring

/-- Pointwise bound `|truncY M₀ x| ≤ M₀` for `0 ≤ M₀`. -/
theorem abs_truncY_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (x : ℝ) : |truncY M₀ x| ≤ M₀ := by
  dsimp [truncY]; split_ifs with h
  · exact h
  · simpa [abs_zero] using hM₀

/-- Domination `|truncY M₀ x| ≤ |x|`. -/
theorem abs_truncY_le_abs (M₀ x : ℝ) : |truncY M₀ x| ≤ |x| := by
  dsimp [truncY]; split_ifs <;> simp

/-- Domination `|truncZ M₀ x| ≤ |x|`. -/
theorem abs_truncZ_le_abs (M₀ x : ℝ) : |truncZ M₀ x| ≤ |x| := by
  dsimp [truncZ]; split_ifs <;> simp

/-- Measurability of `truncY M₀`. -/
@[fun_prop]
theorem measurable_truncY (M₀ : ℝ) : Measurable (truncY M₀) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

/-- Measurability of `truncZ M₀`. -/
@[fun_prop]
theorem measurable_truncZ (M₀ : ℝ) : Measurable (truncZ M₀) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    measurable_id measurable_const

/-- Odd, contraction-bounded measurable functions preserve independence, symmetry, and unit
$\psi_\alpha$-norm. -/
theorem trunc_properties {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {V : Fin n → Ω → ℝ} (hind : iIndepFun V μ) (hVm : ∀ j, AEStronglyMeasurable (V j) μ)
    (hsym : ∀ j, IdentDistrib (-V j) (V j) μ μ) {α : ℝ} (hα : 0 < α)
    (hmem : ∀ j, MemOrliczPsi α (V j) μ) (hnorm : ∀ j, psiOrliczNorm α (V j) μ ≤ 1)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφodd : ∀ x, φ (-x) = -φ x) (hφabs : ∀ x, |φ x| ≤ |x|) :
    let W : Fin n → Ω → ℝ := fun j ω ↦ φ (V j ω)
    iIndepFun W μ ∧ (∀ j, AEStronglyMeasurable (W j) μ) ∧
      (∀ j, IdentDistrib (-W j) (W j) μ μ) ∧ (∀ j, MemOrliczPsi α (W j) μ) ∧
      (∀ j, psiOrliczNorm α (W j) μ ≤ 1) := by
  intro W; have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  refine ⟨hind.comp (fun _ ↦ φ) (fun _ ↦ hφm),
    fun j ↦ (hφm.comp_aemeasurable (hVm j).aemeasurable).aestronglyMeasurable,
    fun j ↦ ?_, fun j ↦ ne_top_of_le_ne_top (hmem j)
      (eOrliczPsiNorm_mono_ae hα (.of_forall fun ω ↦ hφabs (V j ω))),
    fun j ↦ (psiOrliczNorm_mono_ae hα (hmem j) (.of_forall fun ω ↦ hφabs (V j ω))).trans
      (hnorm j)⟩
  have h1 := (hsym j).comp hφm
  rw [show φ ∘ (-V j) = -W j from funext fun ω ↦ by dsimp [W]; simp [hφodd]] at h1
  exact h1

/-- Constant in `diag_centered_lp_bound`. -/
noncomputable def cDiagInterp (α : ℝ) : ℝ :=
  max (subWeibullSumConst1 (α / 2)) (subWeibullSumConst2 (α / 2)) * sqCenteredScale α

/-- Positivity of `cDiagInterp α` for `0 < α`. -/
theorem cDiagInterp_pos {α : ℝ} (hα0 : 0 < α) : 0 < cDiagInterp α := by
  have := subWeibullSumConst1_pos (half_pos hα0); have := subWeibullSumConst2_pos (half_pos hα0)
  have := sqCenteredScale_pos hα0; dsimp [cDiagInterp]; positivity

/-- Centered diagonal quadratic-form $L^p$ moment bound (`0 < α < 2`, `p ≥ 1`). -/
theorem diag_centered_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {V : Fin n → Ω → ℝ} (hind : iIndepFun V μ) (hVm : ∀ j, AEStronglyMeasurable (V j) μ)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hmem : ∀ j, MemOrliczPsi α (V j) μ)
    (hnorm : ∀ j, psiOrliczNorm α (V j) μ ≤ 1) (G : Matrix (Fin n) (Fin n) ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    let D : Ω → ℝ := fun ω ↦ ∑ j : Fin n, G j j * (V j ω ^ 2 - ∫ ω', V j ω' ^ 2 ∂μ)
    MemLp D (ENNReal.ofReal (p : ℝ)) μ ∧
      (∫ ω, |D ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
        cDiagInterp α * (Real.sqrt (2 * (p : ℝ)) * QuadraticConc.frobeniusNorm G +
          (2 * (p : ℝ)) ^ (2 / α) * ‖G‖) := by
  intro D; have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hβ0 : 0 < α / 2 := half_pos hα0; have hβ1 : α / 2 ≤ 1 := by linarith
  let W : Fin n → Ω → ℝ := fun j ω ↦ V j ω ^ 2 - ∫ ω', V j ω' ^ 2 ∂μ
  have hindW : iIndepFun W μ :=
    hind.comp (fun j x ↦ x ^ 2 - ∫ ω', V j ω' ^ 2 ∂μ) (fun _ ↦ by fun_prop)
  have hWm (j : Fin n) : AEStronglyMeasurable (W j) μ :=
    ((hVm j).pow 2).sub aestronglyMeasurable_const
  have hWmean (j : Fin n) : ∫ ω, W j ω ∂μ = 0 := by
    have hsq := integrable_sq_of_memOrliczPsi hα0 (hVm j) (hmem j)
    simp [W, integral_sub hsq (integrable_const _), integral_const, probReal_univ]
  have hWmem (j : Fin n) :
      MemOrliczPsi (α / 2) (W j) μ ∧ psiOrliczNorm (α / 2) (W j) μ ≤ sqCenteredScale α := by
    simpa only [one_pow, mul_one] using
      memOrliczPsi_sq_sub_integral hα0 hα2.le zero_lt_one (hVm j) (hmem j) (hnorm j)
  set m : ℕ := max ((p + 1) / 2) 1; have hm1 : 1 ≤ m := le_max_right _ _
  have hp_le_2m : (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by have := le_max_left ((p + 1) / 2) 1; omega : p ≤ 2 * m)
  have h2m_le_2p : ((2 * m : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast (by
      have hdiv : (p + 1) / 2 ≤ p := by omega
      have : m ≤ p := max_le hdiv hp
      omega : 2 * m ≤ 2 * p)
  have hD_memLp_2m : MemLp D (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) μ := by
    rw [show D = ∑ j : Fin n, fun ω ↦ G j j * W j ω by ext ω; simp [D, W],
      ENNReal.ofReal_natCast]
    exact memLp_sum_finset Finset.univ fun j _ ↦
      (memLp_nat_of_memOrliczPsi hβ0 (hWm j) (hWmem j).1 (2 * m)).const_mul (G j j)
  refine ⟨hD_memLp_2m.mono_exponent (ENNReal.ofReal_le_ofReal hp_le_2m), ?_⟩
  have hLp_mono := rpow_integral_abs_rpow_le_of_le (by positivity : (0 : ℝ) < (p : ℝ)) hp_le_2m
    hD_memLp_2m
  simp_rw [Real.rpow_natCast] at hLp_mono
  have hmom := rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi hindW hWm hWmean hβ0 hβ1
    (sqCenteredScale_pos hα0).le (fun j ↦ (hWmem j).1) (fun j ↦ (hWmem j).2) (fun j ↦ G j j)
    (norm_nonneg G) (fun j ↦ Matrix.abs_diag_le_l2_opNorm G j) hm1
  have hsqrtG : Real.sqrt (∑ j : Fin n, G j j ^ 2) ≤ QuadraticConc.frobeniusNorm G := by
    rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
    refine Real.sqrt_le_sqrt ?_; rw [← Matrix.sum_diag_sq_add_sum_offDiagPart_sq G]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
  have hcoeff : 4 * Real.exp 1 * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2)) ≤
      max (subWeibullSumConst1 (α / 2)) (subWeibullSumConst2 (α / 2)) := by
    refine le_max_of_le_left ?_; rw [subWeibullSumConst1_def]
    have : Real.exp 1 ≤ 2 * Real.exp 2 := by
      linarith [Real.exp_le_exp.mpr one_le_two, Real.exp_pos 2]
    calc 4 * Real.exp 1 * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2))
        ≤ 4 * (2 * Real.exp 2) * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2)) := by
          gcongr
      _ = 8 * Real.exp 2 * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2)) := by ring
  refine hLp_mono.trans (hmom.trans ?_)
  calc 4 * Real.exp 1 * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2)) *
        sqCenteredScale α * (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt (∑ j : Fin n, G j j ^ 2) +
          ‖G‖ * ((2 * m : ℕ) : ℝ) ^ (1 / (α / 2)))
      ≤ cDiagInterp α * (Real.sqrt (2 * (p : ℝ)) * QuadraticConc.frobeniusNorm G +
          (2 * (p : ℝ)) ^ (2 / α) * ‖G‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (sqCenteredScale_pos hα0).le) ?_
          (by positivity) (cDiagInterp_pos hα0).le
        rw [show 1 / (α / 2) = 2 / α by ring]
        exact add_le_add
          (mul_le_mul (Real.sqrt_le_sqrt h2m_le_2p) hsqrtG (Real.sqrt_nonneg _) (by positivity))
          ((mul_comm ‖G‖ _).le.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) h2m_le_2p (by positivity)) (norm_nonneg G)))

/-- Constant in `expected_lpVecNorm_truncY_le`. -/
noncomputable def cExpY (α : ℝ) : ℝ :=
  let m : ℕ := Nat.ceil (alphaConj α); cLinInterp α * (Real.sqrt (m : ℝ) + (m : ℝ) ^ (1 / α))

/-- Positivity of `cExpY α` for `1 < α`. -/
theorem cExpY_pos {α : ℝ} (hα1 : 1 < α) : 0 < cExpY α := by
  have : (1 : ℝ) ≤ (Nat.ceil (alphaConj α) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (holderConjugate_alphaConj hα1).symm.pos
  have := cLinInterp_pos (α := α); dsimp [cExpY]; positivity

/-- Expectation bound on the $\ell^{\alpha^*}$ norm of `M *ᵥ Y` for symmetric sub-Weibull
independent coordinates (`1 < α < 2`). -/
theorem expected_lpVecNorm_truncY_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hind : iIndepFun Y μ) (hYm : ∀ j, AEStronglyMeasurable (Y j) μ)
    (hsym : ∀ j, IdentDistrib (-Y j) (Y j) μ μ) {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hmem : ∀ j, MemOrliczPsi α (Y j) μ) (hnorm : ∀ j, psiOrliczNorm α (Y j) μ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω)) ∂μ ≤
      cExpY α * QuadraticConc.frobeniusNorm M ^ (2 - 2 / α) * ‖M‖ ^ (2 / α - 1) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hα0 : 0 < α := zero_lt_one.trans hα1
  set r : ℝ := alphaConj α; have hr2 : 2 < r := two_lt_alphaConj hα1 hα2
  have hr0 : 0 < r := by linarith
  set m : ℕ := Nat.ceil r; have hm_ge1 : 1 ≤ m := Nat.ceil_pos.mpr hr0
  have hr_le_m : r ≤ (m : ℝ) := Nat.le_ceil r
  let F (ω : Ω) : ℝ := lpVecNorm r (M *ᵥ (fun j ↦ Y j ω))
  have hrow_aes (i : Fin n) : AEStronglyMeasurable (fun ω ↦ ∑ j : Fin n, M i j * Y j ω) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hYm j).const_mul (M i j)
  have hrow_mem (i : Fin n) : MemLp (fun ω ↦ ∑ j : Fin n, M i j * Y j ω)
      (ENNReal.ofReal (m : ℝ)) μ := by
    rw [show (fun ω ↦ ∑ j : Fin n, M i j * Y j ω) = ∑ j : Fin n, fun ω ↦ M i j * Y j ω by
      ext; simp, ENNReal.ofReal_natCast]
    exact memLp_sum_finset Finset.univ fun j _ ↦
      (memLp_nat_of_memOrliczPsi hα0 (hYm j) (hmem j) m).const_mul (M i j)
  have hrow_int (i : Fin n) : Integrable (fun ω ↦ |∑ j : Fin n, M i j * Y j ω| ^ r) μ :=
    integrable_rpow_of_memLp hr0 ((hrow_mem i).mono_exponent (ENNReal.ofReal_le_ofReal hr_le_m))
  have hF_r_eq (ω : Ω) : F ω ^ r = ∑ i : Fin n, |∑ j : Fin n, M i j * Y j ω| ^ r := by
    dsimp [F]; rw [lpVecNorm_def]; simp only [Matrix.mulVec, dotProduct]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hF_memLp : MemLp F (ENNReal.ofReal r) μ := memLp_of_integrable_rpow hr0
    (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hrow_aes i).norm.aemeasurable.pow_const r).aestronglyMeasurable).aemeasurable.pow_const
        (1 / r)).aestronglyMeasurable)
    (integrable_finsetSum Finset.univ fun i _ ↦ hrow_int i)
    fun ω ↦ by rw [abs_of_nonneg (lpVecNorm_nonneg _ _), hF_r_eq ω]
  have hJ : ∫ ω, F ω ∂μ ≤ (∫ ω, ∑ i : Fin n, |∑ j : Fin n, M i j * Y j ω| ^ r ∂μ) ^ (1 / r) := by
    have hJ0 := rpow_integral_abs_rpow_le_of_le zero_lt_one (by linarith : 1 ≤ r) hF_memLp
    simp only [Real.rpow_one, one_div_one] at hJ0
    have hL : ∫ ω, |F ω| ∂μ = ∫ ω, F ω ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ abs_of_nonneg (lpVecNorm_nonneg r _))
    have hR : ∫ ω, |F ω| ^ r ∂μ = ∫ ω, ∑ i : Fin n, |∑ j : Fin n, M i j * Y j ω| ^ r ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (lpVecNorm_nonneg r _), hF_r_eq ω])
    rwa [hL, hR] at hJ0
  have hrow_rpow (i : Fin n) : (∫ ω, |∑ j : Fin n, M i j * Y j ω| ^ r ∂μ) ^ (1 / r) ≤
      cExpY α * Real.sqrt (∑ j : Fin n, M i j ^ 2) := by
    have h1 := rpow_integral_abs_rpow_le_of_le hr0 hr_le_m (hrow_mem i)
    simp_rw [Real.rpow_natCast] at h1
    have h2 := linear_lp_moment_bound_interp hind hYm hsym hα1 hmem hnorm (fun j ↦ M i j) hm_ge1
    have h3 : lpVecNorm r (fun j ↦ M i j) ≤ Real.sqrt (∑ j : Fin n, M i j ^ 2) :=
      lpVecNorm_le_l2 hr2.le _
    have hcLin := cLinInterp_pos (α := α)
    refine h1.trans (h2.trans ?_)
    calc cLinInterp α * (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin n, M i j ^ 2) +
            (m : ℝ) ^ (1 / α) * lpVecNorm r (fun j ↦ M i j))
        ≤ cLinInterp α * (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin n, M i j ^ 2) +
            (m : ℝ) ^ (1 / α) * Real.sqrt (∑ j : Fin n, M i j ^ 2)) := by gcongr
      _ = cExpY α * Real.sqrt (∑ j : Fin n, M i j ^ 2) := by dsimp [cExpY]; ring
  have hcExp := cExpY_pos hα1
  have hsum_r : ∑ i : Fin n, ∫ ω, |∑ j : Fin n, M i j * Y j ω| ^ r ∂μ ≤
      (cExpY α) ^ r * ‖M‖ ^ (r - 2) * QuadraticConc.frobeniusNormSq M := by
    have hterm (i : Fin n) : ∫ ω, |∑ j : Fin n, M i j * Y j ω| ^ r ∂μ ≤
        (cExpY α) ^ r * ‖M‖ ^ (r - 2) * (∑ j : Fin n, M i j ^ 2) := by
      have hpow := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity) hr0 (hrow_rpow i)
      have hrow_sq := Real.rpow_le_rpow (Real.sqrt_nonneg _) (row_frob_le_opNorm M i)
        (by linarith : 0 ≤ r - 2)
      refine hpow.trans ((Real.mul_rpow hcExp.le (Real.sqrt_nonneg _)).trans_le ?_)
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (M i j)) with
          h0 | hsum_pos
      · rw [← h0, Real.sqrt_zero, Real.zero_rpow hr0.ne', mul_zero, mul_zero]
      · have hS_pos : 0 < Real.sqrt (∑ j : Fin n, M i j ^ 2) := Real.sqrt_pos.mpr hsum_pos
        have hpow_eq : (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ r =
            (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ (r - 2) * (∑ j : Fin n, M i j ^ 2) := by
          calc (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ r
              = (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ ((r - 2) + (2 : ℝ)) := by congr 1; ring
            _ = (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ (r - 2) *
                  (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ (2 : ℝ) := Real.rpow_add hS_pos _ _
            _ = (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ (r - 2) * (∑ j : Fin n, M i j ^ 2) := by
                rw [Real.rpow_two, Real.sq_sqrt hsum_pos.le]
        calc (cExpY α) ^ r * (Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ r
            = (cExpY α) ^ r *
                ((Real.sqrt (∑ j : Fin n, M i j ^ 2)) ^ (r - 2) * (∑ j : Fin n, M i j ^ 2)) := by
              congr 1
          _ ≤ (cExpY α) ^ r * (‖M‖ ^ (r - 2) * ∑ j : Fin n, M i j ^ 2) := by gcongr
          _ = (cExpY α) ^ r * ‖M‖ ^ (r - 2) * (∑ j : Fin n, M i j ^ 2) := by ring
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [← Finset.mul_sum, QuadraticConc.frobeniusNormSq_def])
  rw [integral_finsetSum Finset.univ fun i _ ↦ hrow_int i] at hJ
  refine hJ.trans ((Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
    hsum_r (one_div_nonneg.mpr hr0.le)).trans_eq ?_)
  have hFrob_nn := QuadraticConc.frobeniusNorm_nonneg M
  rw [← QuadraticConc.frobeniusNorm_sq, ← Real.rpow_two (QuadraticConc.frobeniusNorm M),
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hcExp.le _) (Real.rpow_nonneg (norm_nonneg M) _))
      (Real.rpow_nonneg hFrob_nn _),
    Real.mul_rpow (Real.rpow_nonneg hcExp.le _) (Real.rpow_nonneg (norm_nonneg M) _),
    ← Real.rpow_mul hcExp.le, mul_one_div_cancel hr0.ne', Real.rpow_one,
    ← Real.rpow_mul (norm_nonneg M), ← Real.rpow_mul hFrob_nn,
    show (2 : ℝ) * (1 / r) = 2 - 2 / α by
      rw [show 2 / α = 2 * (1 / α) by ring, ← one_sub_inv_alphaConj hα1]
      change 2 * (1 / r) = 2 - 2 * (1 - 1 / r); ring,
    show (r - 2) * (1 / r) = 2 / α - 1 by
      rw [sub_mul, mul_one_div_cancel hr0.ne', show 2 / α = 2 * (1 / α) by ring,
        ← one_sub_inv_alphaConj hα1]
      change 1 - 2 * (1 / r) = 2 * (1 - 1 / r) - 1; ring]
  ring

/-- Herbst $L^q$ upper-tail concentration for `lpVecNorm (alphaConj α) (M *ᵥ Y)` when `|Y j ω| ≤ M₀`
(`1 < α < 2`, `q ≥ 1`). -/
theorem herbst_lp_truncY_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hindY : iIndepFun Y μ) (hYm : ∀ j, AEStronglyMeasurable (Y j) μ)
    {α M₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hM₀ : 0 < M₀) (hYbd : ∀ j ω, |Y j ω| ≤ M₀)
    (M : Matrix (Fin n) (Fin n) ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (∫ ω, (max (lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω)) -
        ∫ ω', lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω')) ∂μ) 0) ^ q ∂μ) ^ (1 / (q : ℝ)) ≤
      2 * Real.exp (1 / 2) * Real.sqrt (q : ℝ) * M₀ * ‖M‖ := by
  have : IsProbabilityMeasure μ := hindY.isProbabilityMeasure
  have hcs0 : 0 < alphaConj α := (holderConjugate_alphaConj hα1).symm.pos
  rcases eq_or_lt_of_le (norm_nonneg M) with hM0 | hM_pos
  · have hMzero : M = 0 := norm_eq_zero.mp hM0.symm
    simp [hMzero, lpVecNorm_zero hcs0.ne', zero_pow (Nat.ne_of_gt hq), one_div,
      Real.zero_rpow (inv_pos.mpr (Nat.cast_pos.mpr hq)).ne']
  · set B : ℝ := 2 * M₀ * ‖M‖; have hB_pos : 0 < B := by positivity
    set R : ℝ := Real.sqrt (n : ℝ) * M₀ * ‖M‖
    let ν : Fin n → Measure ℝ := fun j ↦ μ.map (Y j)
    have hprob (j : Fin n) : IsProbabilityMeasure (ν j) :=
      (Measure.isProbabilityMeasure_map_iff (hYm j).aemeasurable).mpr inferInstance
    let μY : Measure (Fin n → ℝ) := Measure.pi ν
    have hmap : μ.map (fun ω j ↦ Y j ω) = μY :=
      hindY.map_fun_eq_pi_map fun j ↦ (hYm j).aemeasurable
    let Z : (Fin n → ℝ) → ℝ := fClamp α M₀ M
    have hZm : Measurable Z := (continuous_fClamp hα1 M).measurable
    have hZbd (y : Fin n → ℝ) : 0 ≤ Z y ∧ Z y ≤ R := fClamp_bounds hα1 hα2 hM₀.le M y
    have hEnt (lam : ℝ) (hlam : 0 < lam) :
        boxEnt μY (fun y ↦ Real.exp (lam * Z y)) ≤
          (lam ^ 2 * B ^ 2 / 2) * ∫ y, Real.exp (lam * Z y) ∂μY := by
      let T (y : Fin n → ℝ) : ℝ := Real.exp (lam * Z y)
      have hTm : Measurable T := (hZm.const_mul lam).exp
      have hTbd (y : Fin n → ℝ) : 1 ≤ T y ∧ T y ≤ Real.exp (lam * R) :=
        ⟨Real.one_le_exp (mul_nonneg hlam.le (hZbd y).1),
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZbd y).2 hlam.le)⟩
      have hten := boxEnt_pi_le_sum n ν T hTm 1 (Real.exp (lam * R)) zero_lt_one hTbd
      have hcoord (i : Fin n) (y : Fin n → ℝ) :
          boxEnt (ν i) (fun u ↦ T (Function.update y i u)) ≤
            (lam ^ 2 / 2) * ∫ u, T (Function.update y i u) *
              (Z (Function.update y i u) -
                fClampInf α M₀ M i (Function.update y i u)) ^ 2 ∂(ν i) := by
        have hhm : Measurable (fun u ↦ Z (Function.update y i u)) :=
          hZm.comp (measurable_update_coord i y)
        have hinf0 : 0 ≤ fClampInf α M₀ M i y := fClampInf_nonneg M i y
        have hinf_le (u : ℝ) : fClampInf α M₀ M i y ≤ Z (Function.update y i u) := by
          have := (lpVecNorm_sub_inf_sq_sum_le hα1 hα2 hM₀.le M (Function.update y i u)).1 i
          rw [fClampInf_update_eq] at this; linarith
        simpa only [T, fClampInf_update_eq] using
          boxEnt_exp_le_sq_diff (ν := ν i) hhm hlam (fun u ↦ hZbd _) hinf0 hinf_le
      have hG_int (i : Fin n) :
          Integrable (fun y ↦ T y * (Z y - fClampInf α M₀ M i y) ^ 2) μY :=
        Integrable.of_mem_Icc 0 (Real.exp (lam * R) * R ^ 2)
          ((hTm.mul ((hZm.sub (measurable_fClampInf hα1 M i)).pow_const 2)).aemeasurable)
          (.of_forall fun y ↦ ⟨mul_nonneg (Real.exp_pos _).le (sq_nonneg _), by
            have hnn := (lpVecNorm_sub_inf_sq_sum_le hα1 hα2 hM₀.le M y).1 i
            have : 0 ≤ fClampInf α M₀ M i y := fClampInf_nonneg M i y
            exact mul_le_mul (hTbd y).2 (pow_le_pow_left₀ hnn (by linarith [(hZbd y).2]) 2)
              (sq_nonneg _) (Real.exp_pos _).le⟩)
      have hsum_step (i : Fin n) :
          ∫ y, boxEnt (ν i) (fun u ↦ T (Function.update y i u)) ∂μY ≤
            (lam ^ 2 / 2) * ∫ y, T y * (Z y - fClampInf α M₀ M i y) ^ 2 ∂μY := by
        let G (y : Fin n → ℝ) : ℝ := T y * (Z y - fClampInf α M₀ M i y) ^ 2
        have hL_int : Integrable (fun y ↦ boxEnt (ν i) (fun u ↦ T (Function.update y i u))) μY :=
          boxEnt_bounded_integrable (hTm.comp (measurable_prod_update i)) zero_lt_one
            (fun _ ↦ hTbd _)
        have hR_int : Integrable (fun y ↦ (lam ^ 2 / 2) * ∫ u,
          G (Function.update y i u) ∂(ν i)) μY :=
          ((TauCeti.measurePreserving_update_prod_pi ν i).integrable_comp_of_integrable
            (hG_int i)).integral_prod_left.const_mul _
        exact (integral_mono hL_int hR_int (fun y ↦ hcoord i y)).trans_eq
          (by rw [integral_const_mul, TauCeti.integral_integral_update_pi ν i (hG_int i)])
      have hT_int : Integrable T μY :=
        Integrable.of_mem_Icc 1 (Real.exp (lam * R)) hTm.aemeasurable (.of_forall hTbd)
      refine hten.trans ((Finset.sum_le_sum fun i _ ↦ hsum_step i).trans ?_)
      rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hG_int i]
      have hpt_sum (y : Fin n → ℝ) : ∑ i : Fin n, T y * (Z y - fClampInf α M₀ M i y) ^ 2 ≤
          B ^ 2 * T y := by
        rw [← Finset.mul_sum, mul_comm (T y) _]
        exact mul_le_mul_of_nonneg_right (lpVecNorm_sub_inf_sq_sum_le hα1 hα2 hM₀.le M y).2
          (Real.exp_pos _).le
      calc (lam ^ 2 / 2) * ∫ y, ∑ i : Fin n, T y * (Z y - fClampInf α M₀ M i y) ^ 2 ∂μY
          ≤ (lam ^ 2 / 2) * ∫ y, B ^ 2 * T y ∂μY :=
            mul_le_mul_of_nonneg_left (integral_mono
              (integrable_finsetSum Finset.univ fun i _ ↦ hG_int i)
              (hT_int.const_mul _) hpt_sum) (by positivity)
        _ = (lam ^ 2 * B ^ 2 / 2) * ∫ y, T y ∂μY := by rw [integral_const_mul]; ring
    have hherb := herbst_lp_pos_bound hZm hZbd hB_pos hEnt hq
    have hclamp_eq (ω : Ω) : Z (fun j ↦ Y j ω) =
        lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω)) :=
      fClamp_eq_of_abs_le (α := α) M fun j ↦ hYbd j ω
    have hZ_pull : ∫ y, Z y ∂μY = ∫ ω, lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω)) ∂μ := by
      rw [← hmap, integral_map (AEMeasurable.of_eval fun j ↦ (hYm j).aemeasurable)
        hZm.aestronglyMeasurable]
      simp_rw [hclamp_eq]
    have hmax_pull : ∫ y, (max (Z y - ∫ y', Z y' ∂μY) 0) ^ q ∂μY =
        ∫ ω, (max (lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω)) -
          ∫ ω', lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω')) ∂μ) 0) ^ q ∂μ := by
      have hm : Measurable (fun y ↦ (max (Z y -
          ∫ ω', lpVecNorm (alphaConj α) (M *ᵥ (fun j ↦ Y j ω')) ∂μ) 0) ^ q) :=
        ((hZm.sub measurable_const).max measurable_const).pow_const q
      rw [hZ_pull, ← hmap, integral_map (AEMeasurable.of_eval fun j ↦ (hYm j).aemeasurable)
        hm.aestronglyMeasurable]
      simp_rw [hclamp_eq]
    rw [hmax_pull] at hherb; exact hherb.trans_eq (by dsimp [B]; ring)

/-- Constant in `tail_truncZ_expected_sq_le`. -/
noncomputable def cTailZ (α : ℝ) : ℝ :=
  Real.sqrt (2 * (2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α)) ^ 4)

/-- Positivity of `cTailZ α`. -/
theorem cTailZ_pos {α : ℝ} (hα : 0 < α) : 0 < cTailZ α := by dsimp [cTailZ]; positivity

/-- Exponential second-moment bound for the tail truncation `truncZ M₀ (V ·)`. -/
theorem tail_truncZ_expected_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α M₀ : ℝ} (hα : 0 < α) (hM₀ : 0 ≤ M₀) {V : Ω → ℝ}
    (hVm : AEStronglyMeasurable V μ) (hmem : MemOrliczPsi α V μ) (hnorm : psiOrliczNorm α V μ ≤ 1) :
    ∫ ω, (truncZ M₀ (V ω)) ^ 2 ∂μ ≤ cTailZ α * Real.exp (-M₀ ^ α / 2) := by
  set C4 : ℝ := (2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α)) ^ 4; have hC4_pos : 0 < C4 := by positivity
  have hint4 : Integrable (fun ω ↦ |V ω| ^ 4) μ :=
    (integrable_abs_rpow_of_memOrliczPsi hα (by norm_num : (0 : ℝ) ≤ 4) hVm hmem).congr
      (.of_forall fun ω ↦ Real.rpow_ofNat _ 4)
  have h4_le : ∫ ω, |V ω| ^ 4 ∂μ ≤ C4 := by
    have h := rpow_integral_abs_rpow_le_of_memOrliczPsi hα (by norm_num : (1 : ℝ) ≤ 4) hVm hmem
    have hnn := psiOrliczNorm_nonneg α V μ
    have h' : (∫ ω, |V ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤ 2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α) :=
      h.trans (by
        calc 2 * α ^ (-1 / α) * psiOrliczNorm α V μ * (4 : ℝ) ^ (1 / α)
            ≤ 2 * α ^ (-1 / α) * 1 * (4 : ℝ) ^ (1 / α) := by gcongr
          _ = 2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α) := by ring)
    have hp := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity) (by norm_num) h'
    simpa only [Real.rpow_ofNat, C4] using hp
  have htail : μ.real {ω | M₀ < |V ω|} ≤ 2 * Real.exp (-M₀ ^ α) := by
    refine (measureReal_mono (show {ω | M₀ < |V ω|} ⊆ {ω | M₀ ≤ |V ω|} from
      Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt) (measure_ne_top μ _)).trans ?_
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α V μ) with hs0 | hs_pos
    · rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
      · have h1 : μ.real {ω | (0 : ℝ) ≤ |V ω|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
        have h2 : (1 : ℝ) ≤ 2 * Real.exp (-(0 : ℝ) ^ α) := by
          rw [Real.zero_rpow hα.ne', neg_zero, Real.exp_zero]; norm_num
        exact h1.trans h2
      · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero hα hVm hmem hs0.symm hM₀_pos]
        positivity
    · refine (measureReal_abs_ge_le_of_memOrliczPsi hα hVm hmem hs_pos hM₀).trans ?_
      have hdiv : M₀ ≤ M₀ / psiOrliczNorm α V μ :=
        (le_div_iff₀ hs_pos).mpr (mul_le_of_le_one_right hM₀ hnorm)
      have hrpow : M₀ ^ α ≤ (M₀ / psiOrliczNorm α V μ) ^ α :=
        Real.rpow_le_rpow hM₀ hdiv hα.le
      gcongr
  set P : ℝ := 2 * Real.exp (-M₀ ^ α); have hP_pos : 0 < P := by positivity
  set c : ℝ := Real.sqrt (C4 / P); have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hC4_pos hP_pos)
  set V' : Ω → ℝ := hVm.mk V
  have hV'm : Measurable V' := hVm.stronglyMeasurable_mk.measurable
  have hVeq : V =ᵐ[μ] V' := hVm.ae_eq_mk
  set s : Set Ω := {ω | M₀ < |V' ω|}
  have hs_m : MeasurableSet s :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hV'm)
  have hs_ae : s =ᵐ[μ] {ω | M₀ < |V ω|} :=
    hVeq.mono fun ω hω ↦ by simp only [s, Set.mem_ofPred_eq, hω]
  have hs_real : μ.real s = μ.real {ω | M₀ < |V ω|} := by
    rw [measureReal_def, measureReal_def, measure_congr hs_ae]
  have hind_int : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs_m
  have hint4' : Integrable (fun ω ↦ |V' ω| ^ 4) μ := hint4.congr (hVeq.mono fun ω hω ↦ by simp [hω])
  have hintZ : Integrable (fun ω ↦ (truncZ M₀ (V ω)) ^ 2) μ := by
    refine ((integrable_abs_rpow_of_memOrliczPsi hα zero_le_two hVm hmem).congr
      (.of_forall fun ω ↦ Real.rpow_two _)).mono'
      ((((measurable_truncZ M₀).pow_const 2).comp_aemeasurable
        hVm.aemeasurable).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (truncZ M₀ (V ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncZ_le_abs M₀ (V ω)) 2
  have hpt (ω : Ω) : (truncZ M₀ (V' ω)) ^ 2 ≤
      (c / 2) * s.indicator (fun _ ↦ (1 : ℝ)) ω + (1 / (2 * c)) * |V' ω| ^ 4 := by
    by_cases hlt : M₀ < |V' ω|
    · have hind1 : s.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem hlt _
      have htz : truncZ M₀ (V' ω) = V' ω := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
      rw [hind1, htz, mul_one, ← sq_abs (V' ω)]
      calc |V' ω| ^ 2 = (2 * c * |V' ω| ^ 2) / (2 * c) := by field_simp [hc_pos.ne']
        _ ≤ (c ^ 2 + |V' ω| ^ 4) / (2 * c) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (c - |V' ω| ^ 2)]) (by positivity)
        _ = c / 2 + 1 / (2 * c) * |V' ω| ^ 4 := by field_simp [hc_pos.ne']
    · have h0 : truncZ M₀ (V' ω) = 0 := by simp [truncZ, hlt]
      have h_ind_nn : 0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      rw [h0, zero_pow two_ne_zero]; positivity
  have hI_le : ∫ ω, (truncZ M₀ (V ω)) ^ 2 ∂μ ≤ (c / 2) * P + (1 / (2 * c)) * C4 := by
    have hZeq : (fun ω ↦ (truncZ M₀ (V ω)) ^ 2) =ᵐ[μ] fun ω ↦ (truncZ M₀ (V' ω)) ^ 2 :=
      hVeq.mono fun ω hω ↦ by dsimp only; rw [hω]
    have h4eq : (fun ω ↦ |V' ω| ^ 4) =ᵐ[μ] fun ω ↦ |V ω| ^ 4 :=
      hVeq.symm.mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [integral_congr_ae hZeq]
    have hm := integral_mono (hintZ.congr hZeq)
      ((hind_int.const_mul (c / 2)).add (hint4'.const_mul (1 / (2 * c)))) hpt
    rw [Pi.add_def, integral_add (hind_int.const_mul _) (hint4'.const_mul _),
      integral_const_mul, integral_const_mul,
      show (s.indicator fun _ ↦ (1 : ℝ)) = s.indicator 1 from rfl,
      integral_indicator_one hs_m, hs_real, integral_congr_ae h4eq] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
      (mul_le_mul_of_nonneg_left h4_le (by positivity)))
  refine hI_le.trans_eq ?_
  have hc2 : c ^ 2 = C4 / P := Real.sq_sqrt (div_nonneg hC4_pos.le hP_pos.le)
  have hcp : c * P = Real.sqrt (C4 * P) := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    calc C4 * P = (C4 / P) * P ^ 2 := by field_simp [hP_pos.ne']
      _ = c ^ 2 * P ^ 2 := by rw [hc2]
      _ = (c * P) * (c * P) := by ring
  have hcc : C4 / c = Real.sqrt (C4 * P) := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    calc C4 * P = C4 ^ 2 / (C4 / P) := by field_simp [hC4_pos.ne', hP_pos.ne']
      _ = C4 ^ 2 / c ^ 2 := by rw [hc2]
      _ = (C4 / c) * (C4 / c) := by ring
  calc (c / 2) * P + (1 / (2 * c)) * C4 = (c * P + C4 / c) / 2 := by ring
    _ = Real.sqrt (C4 * P) := by rw [hcp, hcc]; ring
    _ = cTailZ α * Real.exp (-M₀ ^ α / 2) := by
        have hexp : Real.sqrt (Real.exp (-M₀ ^ α)) = Real.exp (-M₀ ^ α / 2) := by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]; congr 1; ring
        dsimp [cTailZ, P, C4]
        rw [show (2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α)) ^ 4 * (2 * Real.exp (-M₀ ^ α)) =
            (2 * (2 * α ^ (-1 / α) * (4 : ℝ) ^ (1 / α)) ^ 4) * Real.exp (-M₀ ^ α) by ring,
          Real.sqrt_mul (by positivity), hexp]

end TruncationAndPrep

end Papers.arxiv_2509_03439
