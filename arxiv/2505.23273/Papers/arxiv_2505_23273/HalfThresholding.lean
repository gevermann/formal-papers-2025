module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Half-Thresholding Operators and Separable $\ell_{1/2}$ Regularized Minimization

This module formalizes the half-thresholding operators and optimality characterization for
$\ell_{1/2}$-regularized quadratic minimization over real and complex Euclidean spaces
`EuclideanSpace 𝕜 (Fin p)` (`[RCLike 𝕜]`):

1. **Half-thresholding threshold, trigger, set-valued operator, and single-valued selector**:
   `halfThreshCutoff`, `halfThreshTrigger`, `halfThreshSet`, `halfThresh`, and `halfThreshVec`,
   with membership `halfThresh_mem_halfThreshSet` and the $(4/3)$-norm bound
   `norm_le_four_thirds_mul_of_mem_halfThreshSet`.
2. **Global minimizer characterization**: exact necessary and sufficient condition for
   $\min_{\mathbf{v} \in \mathbb{H}^p} \|\mathbf{v} - \boldsymbol{\xi}\|^2 +
   \mu \|\mathbf{v}\|_{1/2}^{1/2}$ (`isGlobalMin_halfReg_iff`, `isGlobalMin_halfReg_halfThreshVec`).
3. **Boundary orientation disproof**: at the threshold $|t| = \frac{\sqrt[3]{54}}{4}\mu^{2/3}$,
   the unoriented positive value $(\mu/2)^{2/3}$ fails to minimize $v \mapsto |v - t|^2 +
   \mu |v|^{1/2}$ when $t < 0$ (`not_halfThresh_unoriented_tie_minimizer`), whereas the oriented
   root $(t / |t|) (\mu/2)^{2/3}$ is a global minimizer.
4. **Complex versus real-imaginary splitting strict suboptimality**: strict inequality
   $|v|^{1/2} < |\mathcal{R}(v)|^{1/2} + |\mathcal{I}(v)|^{1/2}$ for $\mathcal{R}(v)\mathcal{I}(v)
   \neq 0$ (`sqrt_norm_lt_sqrt_re_add_sqrt_im`), its $\varrho \in [0, 1]$ generalization
   (`rpow_norm_lt_rpow_re_add_rpow_im`, including the $\ell_0$ endpoint $\varrho = 0$ where
   $1 < 1 + 1$), and strict suboptimality of coordinatewise real-imaginary half-thresholding
   (`complex_halfThresh_strictly_better_than_split`).

## Main declarations

* `Papers.«arxiv-2505.23273».halfThreshCutoff`
* `Papers.«arxiv-2505.23273».halfThreshTrigger`
* `Papers.«arxiv-2505.23273».halfThreshSet`
* `Papers.«arxiv-2505.23273».halfThresh`
* `Papers.«arxiv-2505.23273».halfThreshVec`
* `Papers.«arxiv-2505.23273».halfThresh_mem_halfThreshSet`
* `Papers.«arxiv-2505.23273».norm_le_four_thirds_mul_of_mem_halfThreshSet`
* `Papers.«arxiv-2505.23273».isGlobalMin_halfReg_iff`
* `Papers.«arxiv-2505.23273».isGlobalMin_halfReg_halfThreshVec`
* `Papers.«arxiv-2505.23273».not_halfThresh_unoriented_tie_minimizer`
* `Papers.«arxiv-2505.23273».sqrt_norm_lt_sqrt_re_add_sqrt_im`
* `Papers.«arxiv-2505.23273».rpow_norm_lt_rpow_re_add_rpow_im`
* `Papers.«arxiv-2505.23273».complex_halfThresh_strictly_better_than_split`

## Source correspondence

Anchored to `IP2025.tex` (Section 4, lines 793–839, and Section 5.1,
lines 1031–1038):

* `\label{half-solution}` (lines 793–810) and lines 1031–1038: `halfThreshCutoff`,
  `halfThreshTrigger`, `halfThreshSet`, `halfThresh`, `halfThreshVec`, `isGlobalMin_halfReg_iff`,
  `isGlobalMin_halfReg_halfThreshVec`, and `norm_le_four_thirds_mul_of_mem_halfThreshSet`.
* `\label{equi-half}` (lines 814–839): `sqrt_norm_lt_sqrt_re_add_sqrt_im`,
  `rpow_norm_lt_rpow_re_add_rpow_im`, and `complex_halfThresh_strictly_better_than_split`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

namespace Papers.arxiv_2505_23273

/-! ### 1. Half-Thresholding Operators and Basic Properties -/

section HalfThreshDefs

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The half-thresholding cutoff $\frac{\sqrt[3]{54}}{4}\mu^{2/3}$. -/
noncomputable def halfThreshCutoff (μ : ℝ) : ℝ :=
  ((54 : ℝ) ^ (1 / 3 : ℝ) / 4) * μ ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `halfThreshCutoff`. -/
theorem halfThreshCutoff_def (μ : ℝ) :
    halfThreshCutoff μ = ((54 : ℝ) ^ (1 / 3 : ℝ) / 4) * μ ^ (2 / 3 : ℝ) := rfl

/-- Nonzero trigonometric branch of the scalar half-thresholding operator:
$\frac{2}{3}\bigl(1 + \cos\bigl(\frac{2\pi}{3} - \frac{2}{3}\arccos\bigl(\frac{\mu}{8}
(|t|/3)^{-3/2}\bigr)\bigr)\bigr) t$. -/
noncomputable def halfThreshTrigger (μ : ℝ) (t : 𝕜) : 𝕜 :=
  ((2 / 3 : ℝ) * (1 + Real.cos (2 * Real.pi / 3 -
    (2 / 3 : ℝ) * Real.arccos ((μ / 8) * (‖t‖ / 3) ^ (-(3 / 2 : ℝ)))))) • t

/-- Definitional unfolding of `halfThreshTrigger`. -/
theorem halfThreshTrigger_def (μ : ℝ) (t : 𝕜) :
    halfThreshTrigger μ t =
      ((2 / 3 : ℝ) * (1 + Real.cos (2 * Real.pi / 3 -
        (2 / 3 : ℝ) * Real.arccos ((μ / 8) * (‖t‖ / 3) ^ (-(3 / 2 : ℝ)))))) • t := rfl

/-- Set-valued scalar half-thresholding operator $\chi_\mu(t)$ of Lemma `\ref{half-solution}`,
including the orientation factor $t / |t|$ on the tie boundary
$|t| = \frac{\sqrt[3]{54}}{4}\mu^{2/3}$. -/
noncomputable def halfThreshSet (μ : ℝ) (t : 𝕜) : Set 𝕜 :=
  if ‖t‖ < halfThreshCutoff μ then {0}
  else if ‖t‖ = halfThreshCutoff μ then
    {0, (t / (‖t‖ : 𝕜)) * (((μ / 2) ^ (2 / 3 : ℝ) : ℝ) : 𝕜)}
  else {halfThreshTrigger μ t}

/-- Definitional unfolding of `halfThreshSet`. -/
theorem halfThreshSet_def (μ : ℝ) (t : 𝕜) :
    halfThreshSet μ t =
      if ‖t‖ < halfThreshCutoff μ then {0}
      else if ‖t‖ = halfThreshCutoff μ then
        {0, (t / (‖t‖ : 𝕜)) * (((μ / 2) ^ (2 / 3 : ℝ) : ℝ) : 𝕜)}
      else {halfThreshTrigger μ t} := rfl

/-- Single-valued scalar half-thresholding selector choosing `0` on the boundary
`‖t‖ ≤ halfThreshCutoff μ`. -/
noncomputable def halfThresh (μ : ℝ) (t : 𝕜) : 𝕜 :=
  if halfThreshCutoff μ < ‖t‖ then halfThreshTrigger μ t else 0

/-- Definitional unfolding of `halfThresh`. -/
theorem halfThresh_def (μ : ℝ) (t : 𝕜) :
    halfThresh μ t = if halfThreshCutoff μ < ‖t‖ then halfThreshTrigger μ t else 0 := rfl

/-- Componentwise single-valued vector half-thresholding operator
$\mathcal{H}_\mu(\boldsymbol{\xi})$. -/
noncomputable def halfThreshVec {p : ℕ} (μ : ℝ) (ξ : EuclideanSpace 𝕜 (Fin p)) :
    EuclideanSpace 𝕜 (Fin p) :=
  WithLp.toLp 2 fun j ↦ halfThresh μ (ξ j)

/-- Definitional unfolding of `halfThreshVec`. -/
theorem halfThreshVec_def {p : ℕ} (μ : ℝ) (ξ : EuclideanSpace 𝕜 (Fin p)) :
    halfThreshVec μ ξ = WithLp.toLp 2 fun j ↦ halfThresh μ (ξ j) := rfl

@[simp, grind =]
theorem halfThreshVec_apply {p : ℕ} (μ : ℝ) (ξ : EuclideanSpace 𝕜 (Fin p)) (j : Fin p) :
    halfThreshVec μ ξ j = halfThresh μ (ξ j) := rfl

/-- Positivity of `halfThreshCutoff μ` when `0 < μ`. -/
theorem halfThreshCutoff_pos {μ : ℝ} (hμ : 0 < μ) : 0 < halfThreshCutoff μ := by
  rw [halfThreshCutoff_def]
  have h54 : (0 : ℝ) < (54 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hμpow : (0 : ℝ) < μ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  positivity

/-- Characterization of `halfThreshCutoff μ ^ 3` in terms of `μ ^ 2`. -/
theorem halfThreshCutoff_pow_three {μ : ℝ} (hμ : 0 ≤ μ) :
    halfThreshCutoff μ ^ 3 = (27 / 32 : ℝ) * μ ^ 2 := by
  rw [halfThreshCutoff_def, mul_pow, div_pow]
  have h54 : ((54 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 54 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hμpow : (μ ^ (2 / 3 : ℝ)) ^ 3 = μ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ]
    norm_num
  rw [h54, hμpow]
  ring

/-- The single-valued selector `halfThresh μ t` always lies in `halfThreshSet μ t`. -/
theorem halfThresh_mem_halfThreshSet (μ : ℝ) (t : 𝕜) :
    halfThresh μ t ∈ halfThreshSet μ t := by
  rw [halfThresh_def, halfThreshSet_def]
  rcases lt_trichotomy ‖t‖ (halfThreshCutoff μ) with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hlt h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    exact mem_singleton 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq.not_gt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (heq.not_lt h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq))]
    exact mem_insert 0 _
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hgt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_gt hgt h))]
    exact mem_singleton _

/-- Lower and upper bounds on the trigger angle argument and trigger norm when
`halfThreshCutoff μ < ‖t‖` (`0 < μ`). -/
private lemma halfThreshTrigger_norm_bounds {μ : ℝ} (hμ : 0 < μ) {t : 𝕜}
    (ht : halfThreshCutoff μ < ‖t‖) :
    (2 / 3 : ℝ) * ‖t‖ < ‖halfThreshTrigger μ t‖ ∧ ‖halfThreshTrigger μ t‖ < ‖t‖ := by
  set a : ℝ := ‖t‖
  have ha_pos : 0 < a := (halfThreshCutoff_pos hμ).trans ht
  have ha3_pos : 0 < a / 3 := by linarith
  have hcut_cube : (27 / 32 : ℝ) * μ ^ 2 < a ^ 3 := by
    rw [← halfThreshCutoff_pow_three hμ.le]
    exact pow_lt_pow_left₀ ht (halfThreshCutoff_pos hμ).le (by norm_num)
  set z : ℝ := (μ / 8) * (a / 3) ^ (-(3 / 2 : ℝ))
  have hz_pos : 0 < z := mul_pos (by positivity) (Real.rpow_pos_of_pos ha3_pos _)
  have hz_sq : z ^ 2 = (27 / 64 : ℝ) * μ ^ 2 / a ^ 3 := by
    dsimp [z]
    rw [mul_pow, ← Real.rpow_natCast ((a / 3) ^ _), ← Real.rpow_mul ha3_pos.le]
    have hpow : (a / 3) ^ (-(3 / 2 : ℝ) * (2 : ℕ)) = (a / 3) ^ (-3 : ℝ) := by norm_num
    rw [hpow, Real.rpow_neg ha3_pos.le]
    norm_num
    field_simp [ha_pos.ne']
    ring
  have hz_sq_lt : z ^ 2 < 1 / 2 := by
    rw [hz_sq, div_lt_iff₀ (pow_pos ha_pos 3)]
    linarith
  have hz_lt_sqrt2 : z < Real.sqrt 2 / 2 := by
    have hsq : z ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hs2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hz_le_one : z ≤ 1 := by linarith
  set φ : ℝ := Real.arccos z
  have hφ_gt : Real.pi / 4 < φ := by
    have hpi4 : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
      rw [← Real.cos_pi_div_four,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← hpi4]
    exact Real.arccos_lt_arccos (by linarith) hz_lt_sqrt2 (by linarith)
  have hφ_lt : φ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hz_pos hz_le_one
  set θ : ℝ := 2 * Real.pi / 3 - (2 / 3 : ℝ) * φ
  have hθ_gt : Real.pi / 3 < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have hcos_gt : 0 < Real.cos θ := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hθ_lt
  have hcos_lt : Real.cos θ < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hθ_gt
  have hscale_pos : 0 < (2 / 3 : ℝ) * (1 + Real.cos θ) := by linarith
  have hnorm : ‖halfThreshTrigger μ t‖ = (2 / 3 : ℝ) * (1 + Real.cos θ) * a := by
    rw [halfThreshTrigger_def, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
  rw [hnorm]
  constructor <;> nlinarith

/-- Trigonometric cubic root identity: for `0 < μ` and `halfThreshCutoff μ < ‖t‖`, let
`u = Real.sqrt ‖halfThreshTrigger μ t‖`; then `4 * u ^ 3 - 4 * ‖t‖ * u + μ = 0`. -/
private lemma halfThreshTrigger_cubic_root {μ : ℝ} (hμ : 0 < μ) {t : 𝕜}
    (ht : halfThreshCutoff μ < ‖t‖) :
    4 * Real.sqrt ‖halfThreshTrigger μ t‖ ^ 3 -
      4 * ‖t‖ * Real.sqrt ‖halfThreshTrigger μ t‖ + μ = 0 := by
  set a : ℝ := ‖t‖
  have ha_pos : 0 < a := (halfThreshCutoff_pos hμ).trans ht
  have ha3_pos : 0 < a / 3 := by linarith
  have hcut_cube : (27 / 32 : ℝ) * μ ^ 2 < a ^ 3 := by
    rw [← halfThreshCutoff_pow_three hμ.le]
    exact pow_lt_pow_left₀ ht (halfThreshCutoff_pos hμ).le (by norm_num)
  set z : ℝ := (μ / 8) * (a / 3) ^ (-(3 / 2 : ℝ))
  have hz_pos : 0 < z := mul_pos (by positivity) (Real.rpow_pos_of_pos ha3_pos _)
  have hz_sq : z ^ 2 = (27 / 64 : ℝ) * μ ^ 2 / a ^ 3 := by
    dsimp [z]
    rw [mul_pow, ← Real.rpow_natCast ((a / 3) ^ _), ← Real.rpow_mul ha3_pos.le]
    have hpow : (a / 3) ^ (-(3 / 2 : ℝ) * (2 : ℕ)) = (a / 3) ^ (-3 : ℝ) := by norm_num
    rw [hpow, Real.rpow_neg ha3_pos.le]
    norm_num
    field_simp [ha_pos.ne']
    ring
  have hz_le_one : z ≤ 1 := by
    have hz_sq_lt : z ^ 2 < 1 := by
      rw [hz_sq, div_lt_one (pow_pos ha_pos 3)]
      linarith [sq_nonneg μ]
    nlinarith
  set φ : ℝ := Real.arccos z
  have hcos_φ : Real.cos φ = z := Real.cos_arccos (by linarith) hz_le_one
  set θ : ℝ := 2 * Real.pi / 3 - (2 / 3 : ℝ) * φ
  set c : ℝ := Real.cos θ
  have htriple : 4 * c ^ 3 - 3 * c = 2 * z ^ 2 - 1 := by
    have h3θ : 3 * θ = 2 * Real.pi - 2 * φ := by dsimp [θ]; ring
    have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
      simpa [c] using Real.cos_three_mul θ
    have hcos2 : Real.cos (2 * Real.pi - 2 * φ) = 2 * z ^ 2 - 1 := by
      rw [Real.cos_two_pi_sub, Real.cos_two_mul, hcos_φ]
    rw [h3θ] at hcos3
    linarith
  obtain ⟨hlow, hhigh⟩ := halfThreshTrigger_norm_bounds hμ ht
  set r : ℝ := ‖halfThreshTrigger μ t‖
  set u : ℝ := Real.sqrt r
  have hr_pos : 0 < r := lt_trans (by positivity) hlow
  have hu_pos : 0 < u := Real.sqrt_pos.2 hr_pos
  have hu_sq : u ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hscale_pos : 0 < (2 / 3 : ℝ) * (1 + c) := by
    have hr_abs : r = |(2 / 3 : ℝ) * (1 + c)| * a := by
      rw [show r = ‖halfThreshTrigger μ t‖ from rfl, halfThreshTrigger_def, norm_smul,
        Real.norm_eq_abs]
    have hnonneg : 0 ≤ (2 / 3 : ℝ) * (1 + c) :=
      mul_nonneg (by norm_num) (by linarith [Real.neg_one_le_cos θ])
    by_contra hle
    push Not at hle
    have hzero : (2 / 3 : ℝ) * (1 + c) = 0 := le_antisymm hle hnonneg
    have : r = 0 := by rw [hr_abs, hzero, abs_zero, zero_mul]
    linarith
  have hr_eq : r = (2 / 3 : ℝ) * (1 + c) * a := by
    rw [show r = ‖halfThreshTrigger μ t‖ from rfl, halfThreshTrigger_def, norm_smul,
      Real.norm_eq_abs, abs_of_pos hscale_pos]
  have hdiff_neg : 4 * u ^ 3 - 4 * a * u < 0 := by
    have h1 : 4 * u ^ 3 - 4 * a * u = 4 * u * (r - a) := by
      calc 4 * u ^ 3 - 4 * a * u = 4 * u * (u ^ 2 - a) := by ring
        _ = 4 * u * (r - a) := by rw [hu_sq]
    rw [h1]
    nlinarith
  have hdiff_sq : (4 * u ^ 3 - 4 * a * u) ^ 2 = μ ^ 2 := by
    calc (4 * u ^ 3 - 4 * a * u) ^ 2
        = 16 * u ^ 2 * (u ^ 2 - a) ^ 2 := by ring
      _ = 16 * r * (r - a) ^ 2 := by rw [hu_sq]
      _ = 16 * ((2 / 3 : ℝ) * (1 + c) * a) * ((2 / 3 : ℝ) * (1 + c) * a - a) ^ 2 := by
          rw [hr_eq]
      _ = (32 / 27 : ℝ) * a ^ 3 * ((4 * c ^ 3 - 3 * c) + 1) := by ring
      _ = (32 / 27 : ℝ) * a ^ 3 * (2 * z ^ 2) := by rw [htriple]; ring
      _ = (64 / 27 : ℝ) * a ^ 3 * ((27 / 64 : ℝ) * μ ^ 2 / a ^ 3) := by rw [hz_sq]; ring
      _ = μ ^ 2 := by field_simp [ha_pos.ne']
  nlinarith

/-- Any element `v ∈ halfThreshSet μ t` (`0 < μ`) satisfies `‖v‖ ≤ ‖t‖`, and hence
`‖v‖ ≤ (4 / 3) * ‖t‖`. -/
theorem norm_le_norm_of_mem_halfThreshSet {μ : ℝ} (hμ : 0 < μ) {t v : 𝕜}
    (hv : v ∈ halfThreshSet μ t) :
    ‖v‖ ≤ ‖t‖ := by
  rw [halfThreshSet_def] at hv
  split_ifs at hv with hlt heq
  · simp only [mem_singleton_iff] at hv
    subst hv
    simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simp
    · have ht_pos : 0 < ‖t‖ := heq ▸ halfThreshCutoff_pos hμ
      have hr_pos : 0 < (μ / 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hnorm_v : ‖(t / (‖t‖ : 𝕜)) * (((μ / 2) ^ (2 / 3 : ℝ) : ℝ) : 𝕜)‖ =
          (μ / 2) ^ (2 / 3 : ℝ) := by
        rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_pos ht_pos, div_self ht_pos.ne', one_mul, abs_of_pos hr_pos]
      rw [hnorm_v]
      have hcube : ((μ / 2) ^ (2 / 3 : ℝ)) ^ 3 ≤ ‖t‖ ^ 3 := by
        have h1 : ((μ / 2) ^ (2 / 3 : ℝ)) ^ 3 = (μ / 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [h1, heq, halfThreshCutoff_pow_three hμ.le]
        nlinarith [sq_nonneg μ]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg t) hcube
  · simp only [mem_singleton_iff] at hv
    subst hv
    exact (halfThreshTrigger_norm_bounds hμ
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq))).2.le

/-- The $(4/3)$-norm bound (`IP2025.tex` lines 933 and 2090): for `0 < μ` and any
`v : EuclideanSpace 𝕜 (Fin p)` with `∀ j, v j ∈ halfThreshSet μ (ξ j)`,
`‖v‖ ≤ (4 / 3 : ℝ) * ‖ξ‖`. -/
theorem norm_le_four_thirds_mul_of_mem_halfThreshSet {p : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {ξ v : EuclideanSpace 𝕜 (Fin p)} (hv : ∀ j : Fin p, v j ∈ halfThreshSet μ (ξ j)) :
    ‖v‖ ≤ (4 / 3 : ℝ) * ‖ξ‖ := by
  have hv_le_ξ : ‖v‖ ≤ ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    have hj := norm_le_norm_of_mem_halfThreshSet hμ (hv j)
    exact sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  linarith [norm_nonneg ξ]

end HalfThreshDefs

/-! ### 2. Global Minimizer Characterization (Lemma 4.1) -/

section HalfThreshOptimality

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Algebraic collinearity-deficit identity on `[RCLike 𝕜]`:
`‖(‖t‖ : 𝕜) * v - (‖v‖ : 𝕜) * t‖ ^ 2 = ‖t‖ * ‖v‖ * (‖v - t‖ ^ 2 - (‖v‖ - ‖t‖) ^ 2)`. -/
private lemma norm_collinear_deficit_sq (v t : 𝕜) :
    ‖(‖t‖ : 𝕜) * v - (‖v‖ : 𝕜) * t‖ ^ 2 =
      ‖t‖ * ‖v‖ * (‖v - t‖ ^ 2 - (‖v‖ - ‖t‖) ^ 2) := by
  have hnorm_sq : ∀ w : 𝕜, RCLike.re (w * starRingEnd 𝕜 w) = ‖w‖ ^ 2 := fun w ↦ by
    simp [RCLike.mul_conj]
  have hre_smul : ∀ (r : ℝ) (w : 𝕜), RCLike.re ((r : 𝕜) * w) = r * RCLike.re w := fun r w ↦ by
    simp
  have hconj : RCLike.re (t * starRingEnd 𝕜 v) = RCLike.re (v * starRingEnd 𝕜 t) := by
    rw [← RCLike.conj_re (t * starRingEnd 𝕜 v), map_mul, starRingEnd_self_apply, mul_comm]
  rw [← hnorm_sq ((‖t‖ : 𝕜) * v - (‖v‖ : 𝕜) * t), ← hnorm_sq (v - t)]
  simp only [map_sub, map_mul, RCLike.conj_ofReal, sub_mul, mul_sub]
  have hterm1 : RCLike.re ((‖t‖ : 𝕜) * v * ((‖t‖ : 𝕜) * starRingEnd 𝕜 v)) =
      ‖t‖ ^ 2 * ‖v‖ ^ 2 := by
    have : (‖t‖ : 𝕜) * v * ((‖t‖ : 𝕜) * starRingEnd 𝕜 v) =
        ((‖t‖ ^ 2 : ℝ) : 𝕜) * (v * starRingEnd 𝕜 v) := by
      push_cast; ring
    rw [this, hre_smul, hnorm_sq]
  have hterm2 : RCLike.re ((‖v‖ : 𝕜) * t * ((‖t‖ : 𝕜) * starRingEnd 𝕜 v)) =
      ‖v‖ * ‖t‖ * RCLike.re (t * starRingEnd 𝕜 v) := by
    have : (‖v‖ : 𝕜) * t * ((‖t‖ : 𝕜) * starRingEnd 𝕜 v) =
        ((‖v‖ * ‖t‖ : ℝ) : 𝕜) * (t * starRingEnd 𝕜 v) := by
      push_cast; ring
    rw [this, hre_smul]
  have hterm3 : RCLike.re ((‖t‖ : 𝕜) * v * ((‖v‖ : 𝕜) * starRingEnd 𝕜 t)) =
      ‖t‖ * ‖v‖ * RCLike.re (v * starRingEnd 𝕜 t) := by
    have : (‖t‖ : 𝕜) * v * ((‖v‖ : 𝕜) * starRingEnd 𝕜 t) =
        ((‖t‖ * ‖v‖ : ℝ) : 𝕜) * (v * starRingEnd 𝕜 t) := by
      push_cast; ring
    rw [this, hre_smul]
  have hterm4 : RCLike.re ((‖v‖ : 𝕜) * t * ((‖v‖ : 𝕜) * starRingEnd 𝕜 t)) =
      ‖v‖ ^ 2 * ‖t‖ ^ 2 := by
    have : (‖v‖ : 𝕜) * t * ((‖v‖ : 𝕜) * starRingEnd 𝕜 t) =
        ((‖v‖ ^ 2 : ℝ) : 𝕜) * (t * starRingEnd 𝕜 t) := by
      push_cast; ring
    rw [this, hre_smul, hnorm_sq]
  rw [hterm1, hterm2, hterm3, hterm4, hnorm_sq v, hnorm_sq t, hconj]
  ring

/-- Radial lower bound `(‖v‖ - ‖t‖) ^ 2 ≤ ‖v - t‖ ^ 2`, with equality iff `v` and `t` are
nonnegatively collinear (`v = 0 ∨ t = 0 ∨ v = (‖v‖ / ‖t‖ : ℝ) • t`). -/
private lemma norm_sub_sq_eq_sub_norm_sq_iff (v t : 𝕜) :
    ‖v - t‖ ^ 2 = (‖v‖ - ‖t‖) ^ 2 ↔
      v = 0 ∨ t = 0 ∨ v = (‖v‖ / ‖t‖ : ℝ) • t := by
  constructor
  · intro heq
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    by_cases ht0 : t = 0
    · exact Or.inr (Or.inl ht0)
    right; right
    have hzero : ‖(‖t‖ : 𝕜) * v - (‖v‖ : 𝕜) * t‖ ^ 2 = 0 := by
      rw [norm_collinear_deficit_sq, heq, sub_self, mul_zero]
    have hvec : (‖t‖ : 𝕜) * v = (‖v‖ : 𝕜) * t :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
    have ht_norm : (‖t‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ht0)
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div]
    calc v = ((‖t‖ : 𝕜))⁻¹ * ((‖t‖ : 𝕜) * v) := by
              rw [← mul_assoc, inv_mul_cancel₀ ht_norm, one_mul]
      _ = ((‖t‖ : 𝕜))⁻¹ * ((‖v‖ : 𝕜) * t) := by rw [hvec]
      _ = (‖v‖ : 𝕜) / (‖t‖ : 𝕜) * t := by ring
  · rintro (rfl | rfl | hcol)
    · simp
    · simp
    · have ht_nonneg : 0 ≤ ‖v‖ / ‖t‖ := div_nonneg (norm_nonneg v) (norm_nonneg t)
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hnorm_v : ‖(‖v‖ / ‖t‖ : ℝ) • t‖ = ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg,
            div_mul_cancel₀ _ (norm_ne_zero_iff.2 ht0)]
        conv_lhs => rw [hcol]
        have hsub : (‖v‖ / ‖t‖ : ℝ) • t - t = ((‖v‖ / ‖t‖ - 1 : ℝ)) • t := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hdiv : (‖v‖ / ‖t‖ - 1) ^ 2 * ‖t‖ ^ 2 = (‖v‖ - ‖t‖) ^ 2 := by
          field_simp [norm_ne_zero_iff.2 ht0]
        exact hdiv

/-- Radial lower bound `(‖v‖ - ‖t‖) ^ 2 ≤ ‖v - t‖ ^ 2` for any `v, t : 𝕜`. -/
private lemma sub_norm_sq_le_norm_sub_sq (v t : 𝕜) :
    (‖v‖ - ‖t‖) ^ 2 ≤ ‖v - t‖ ^ 2 := by
  have h1 : |‖v‖ - ‖t‖| ≤ ‖v - t‖ := abs_norm_sub_norm_le v t
  calc (‖v‖ - ‖t‖) ^ 2 = |‖v‖ - ‖t‖| ^ 2 := (sq_abs _).symm
    _ ≤ ‖v - t‖ ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_abs])

/-- Exact 1D characterization of global minimizers of `v ↦ ‖v - t‖ ^ 2 + μ * Real.sqrt ‖v‖`
for `0 < μ`. -/
theorem isGlobalMin_scalar_halfReg_iff {μ : ℝ} (hμ : 0 < μ) (t v : 𝕜) :
    (∀ u : 𝕜, ‖v - t‖ ^ 2 + μ * Real.sqrt ‖v‖ ≤ ‖u - t‖ ^ 2 + μ * Real.sqrt ‖u‖) ↔
      v ∈ halfThreshSet μ t := by
  set a : ℝ := ‖t‖
  have ha_nonneg : 0 ≤ a := norm_nonneg t
  let P : ℝ → ℝ := fun u ↦ (u ^ 2 - a) ^ 2 + μ * u
  have hobj_eq : ∀ w : 𝕜,
      ‖w - t‖ ^ 2 + μ * Real.sqrt ‖w‖ =
        (‖w - t‖ ^ 2 - (‖w‖ - a) ^ 2) + P (Real.sqrt ‖w‖) := fun w ↦ by
    dsimp [P]
    rw [Real.sq_sqrt (norm_nonneg w)]
    ring
  have hobj_zero : ‖(0 : 𝕜) - t‖ ^ 2 + μ * Real.sqrt ‖(0 : 𝕜)‖ = P 0 := by
    simp [P, a]
  by_cases hlt : a < halfThreshCutoff μ
  · rw [halfThreshSet_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    have hP_pos : ∀ u : ℝ, 0 < u → P 0 < P u := by
      intro u hu
      rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
      · dsimp [P]
        rw [← ha0]
        nlinarith [pow_pos hu 4]
      · set umin : ℝ := Real.sqrt (2 * a / 3)
        have humin_pos : 0 < umin := Real.sqrt_pos.2 (by linarith)
        have humin_sq : umin ^ 2 = 2 * a / 3 := Real.sq_sqrt (by linarith)
        have humin_cube_lt : 2 * umin ^ 3 < μ := by
          have hcut : a ^ 3 < (27 / 32 : ℝ) * μ ^ 2 := by
            rw [← halfThreshCutoff_pow_three hμ.le]
            exact pow_lt_pow_left₀ hlt ha_nonneg (by norm_num)
          have hsq : (2 * umin ^ 3) ^ 2 < μ ^ 2 := by
            calc (2 * umin ^ 3) ^ 2 = 4 * (umin ^ 2) ^ 3 := by ring
              _ = 4 * (2 * a / 3) ^ 3 := by rw [humin_sq]
              _ = (32 / 27 : ℝ) * a ^ 3 := by ring
              _ < μ ^ 2 := by linarith
          nlinarith [pow_pos humin_pos 3]
        have hfact : P u - P 0 =
            u * ((u - umin) ^ 2 * (u + 2 * umin) + (μ - 2 * umin ^ 3)) := by
          have ha_eq : a = (3 / 2 : ℝ) * umin ^ 2 := by linarith
          dsimp [P]
          rw [ha_eq]
          ring
        have hquad : 0 < (u - umin) ^ 2 * (u + 2 * umin) + (μ - 2 * umin ^ 3) := by
          nlinarith [sq_nonneg (u - umin)]
        have hdiff : 0 < P u - P 0 := by
          rw [hfact]
          exact mul_pos hu hquad
        linarith
    constructor
    · intro hmin
      rw [mem_singleton_iff]
      by_contra hv0
      have hv_pos : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hv0)
      have h0 := hmin 0
      rw [hobj_eq v, hobj_zero] at h0
      have hdef := sub_norm_sq_le_norm_sub_sq v t
      have hPv := hP_pos (Real.sqrt ‖v‖) hv_pos
      linarith
    · rintro rfl u
      rw [hobj_zero, hobj_eq u]
      have hdef := sub_norm_sq_le_norm_sub_sq u t
      rcases eq_or_lt_of_le (Real.sqrt_nonneg ‖u‖) with hu0 | hu_pos
      · rw [← hu0]; linarith
      · linarith [hP_pos (Real.sqrt ‖u‖) hu_pos]
  · by_cases heq : a = halfThreshCutoff μ
    · rw [halfThreshSet_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq))]
      have ha_pos : 0 < a := heq ▸ halfThreshCutoff_pos hμ
      set umin : ℝ := Real.sqrt (2 * a / 3)
      have humin_pos : 0 < umin := Real.sqrt_pos.2 (by linarith)
      have humin_sq : umin ^ 2 = 2 * a / 3 := Real.sq_sqrt (by linarith)
      have humin_cube : 2 * umin ^ 3 = μ := by
        have hcut : a ^ 3 = (27 / 32 : ℝ) * μ ^ 2 := by
          rw [heq, halfThreshCutoff_pow_three hμ.le]
        have hsq : (2 * umin ^ 3) ^ 2 = μ ^ 2 := by
          calc (2 * umin ^ 3) ^ 2 = 4 * (umin ^ 2) ^ 3 := by ring
            _ = 4 * (2 * a / 3) ^ 3 := by rw [humin_sq]
            _ = (32 / 27 : ℝ) * a ^ 3 := by ring
            _ = μ ^ 2 := by rw [hcut]; ring
        nlinarith [pow_pos humin_pos 3]
      have humin_sq_rpow : umin ^ 2 = (μ / 2) ^ (2 / 3 : ℝ) := by
        have hcube : (umin ^ 2) ^ 3 = ((μ / 2) ^ (2 / 3 : ℝ)) ^ 3 := by
          have h1 : ((μ / 2) ^ (2 / 3 : ℝ)) ^ 3 = (μ / 2) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          rw [h1]
          calc (umin ^ 2) ^ 3 = (2 * umin ^ 3) ^ 2 / 4 := by ring
            _ = μ ^ 2 / 4 := by rw [humin_cube]
            _ = (μ / 2) ^ 2 := by ring
        exact Odd.strictMono_pow (by decide : Odd 3) |>.injective hcube
      have hfact : ∀ u : ℝ, P u - P 0 = u * (u - umin) ^ 2 * (u + 2 * umin) := by
        intro u
        have ha_eq : a = (3 / 2 : ℝ) * umin ^ 2 := by linarith
        dsimp [P]
        rw [ha_eq, ← humin_cube]
        ring
      have hP_ge : ∀ u : ℝ, 0 ≤ u → P 0 ≤ P u := fun u hu ↦ by
        have hnonneg : 0 ≤ u * (u - umin) ^ 2 * (u + 2 * umin) :=
          mul_nonneg (mul_nonneg hu (sq_nonneg _)) (by linarith)
        linarith [hfact u]
      have hP_eq_iff : ∀ u : ℝ, 0 ≤ u → (P u = P 0 ↔ u = 0 ∨ u = umin) := fun u hu ↦ by
        rw [← sub_eq_zero, hfact u]
        constructor
        · intro hprod
          rcases mul_eq_zero.1 hprod with h1 | h2
          · rcases mul_eq_zero.1 h1 with rfl | hsq
            · exact Or.inl rfl
            · exact Or.inr (sub_eq_zero.1 (sq_eq_zero_iff.1 hsq))
          · linarith
        · rintro (rfl | rfl) <;> ring
      constructor
      · intro hmin
        rw [mem_insert_iff, mem_singleton_iff]
        have hv0_le := hmin 0
        rw [hobj_eq v, hobj_zero] at hv0_le
        have hdef := sub_norm_sq_le_norm_sub_sq v t
        have hPv := hP_ge (Real.sqrt ‖v‖) (Real.sqrt_nonneg ‖v‖)
        have hdef_eq : ‖v - t‖ ^ 2 = (‖v‖ - a) ^ 2 := by linarith
        have hPv_eq : P (Real.sqrt ‖v‖) = P 0 := by linarith
        rcases (hP_eq_iff (Real.sqrt ‖v‖) (Real.sqrt_nonneg ‖v‖)).1 hPv_eq with hu0 | humin
        · left
          exact norm_eq_zero.1 (Real.sqrt_eq_zero (norm_nonneg v) |>.1 hu0)
        · right
          have hv_norm : ‖v‖ = umin ^ 2 := by
            rw [← humin, Real.sq_sqrt (norm_nonneg v)]
          have ht0 : t ≠ 0 := norm_ne_zero_iff.1 ha_pos.ne'
          rcases (norm_sub_sq_eq_sub_norm_sq_iff v t).1 hdef_eq with rfl | ht_abs | hcol
          · simp at hv_norm; linarith
          · exact False.elim (ht0 ht_abs)
          · rw [hcol, hv_norm, humin_sq_rpow, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div]
            ring
      · rintro (rfl | rfl) u
        · rw [hobj_zero, hobj_eq u]
          linarith [sub_norm_sq_le_norm_sub_sq u t, hP_ge (Real.sqrt ‖u‖) (Real.sqrt_nonneg ‖u‖)]
        · set v0 : 𝕜 := (t / (‖t‖ : 𝕜)) * (((μ / 2) ^ (2 / 3 : ℝ) : ℝ) : 𝕜)
          have hr_pos : 0 < (μ / 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          have hv0_norm : ‖v0‖ = umin ^ 2 := by
            dsimp [v0]
            rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos ha_pos,
              div_self ha_pos.ne', one_mul, abs_of_pos hr_pos, humin_sq_rpow]
          have hv0_col : v0 = (‖v0‖ / ‖t‖ : ℝ) • t := by
            dsimp [v0]
            rw [hv0_norm, humin_sq_rpow, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div]
            ring
          rw [hobj_eq v0, (norm_sub_sq_eq_sub_norm_sq_iff v0 t).2 (Or.inr (Or.inr hv0_col)),
            sub_self, zero_add, hv0_norm, Real.sqrt_sq humin_pos.le,
            (hP_eq_iff umin humin_pos.le).2 (Or.inr rfl), hobj_eq u]
          linarith [sub_norm_sq_le_norm_sub_sq u t, hP_ge (Real.sqrt ‖u‖) (Real.sqrt_nonneg ‖u‖)]
    · have hgt : halfThreshCutoff μ < a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      rw [halfThreshSet_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h))]
      have ha_pos : 0 < a := (halfThreshCutoff_pos hμ).trans hgt
      set vstar : 𝕜 := halfThreshTrigger μ t
      set rstar : ℝ := ‖vstar‖
      set ustar : ℝ := Real.sqrt rstar
      obtain ⟨hlow, hhigh⟩ := halfThreshTrigger_norm_bounds hμ hgt
      have hrstar_pos : 0 < rstar := lt_trans (by positivity) hlow
      have hustar_pos : 0 < ustar := Real.sqrt_pos.2 hrstar_pos
      have hustar_sq : ustar ^ 2 = rstar := Real.sq_sqrt hrstar_pos.le
      have hcubic : 4 * ustar ^ 3 - 4 * a * ustar + μ = 0 :=
        halfThreshTrigger_cubic_root hμ hgt
      have hfact : ∀ u : ℝ,
          P u - P ustar =
            (u - ustar) ^ 2 * (u ^ 2 + 2 * ustar * u + (3 * ustar ^ 2 - 2 * a)) := by
        intro u
        have hμ_eq : μ = 4 * a * ustar - 4 * ustar ^ 3 := by linarith
        dsimp [P]
        rw [hμ_eq]
        ring
      have hquad_pos : ∀ u : ℝ, 0 ≤ u → 0 < u ^ 2 + 2 * ustar * u + (3 * ustar ^ 2 - 2 * a) := by
        intro u hu
        have h3u : 2 * a < 3 * ustar ^ 2 := by rw [hustar_sq]; linarith
        nlinarith
      have hP_ge : ∀ u : ℝ, 0 ≤ u → P ustar ≤ P u := fun u hu ↦ by
        have hnonneg : 0 ≤ (u - ustar) ^ 2 * (u ^ 2 + 2 * ustar * u + (3 * ustar ^ 2 - 2 * a)) :=
          mul_nonneg (sq_nonneg _) (hquad_pos u hu).le
        linarith [hfact u]
      have hP_eq_iff : ∀ u : ℝ, 0 ≤ u → (P u = P ustar ↔ u = ustar) := fun u hu ↦ by
        rw [← sub_eq_zero, hfact u, mul_eq_zero]
        constructor
        · rintro (hsq | hq)
          · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
          · exact False.elim ((hquad_pos u hu).ne' hq)
        · rintro rfl; left; ring
      have hvstar_col : vstar = (‖vstar‖ / ‖t‖ : ℝ) • t := by
        set s : ℝ := (2 / 3 : ℝ) * (1 + Real.cos (2 * Real.pi / 3 -
          (2 / 3 : ℝ) * Real.arccos ((μ / 8) * (‖t‖ / 3) ^ (-(3 / 2 : ℝ)))))
        have hs_pos : 0 < s := by
          have hcos := Real.neg_one_le_cos
            (2 * Real.pi / 3 - (2 / 3 : ℝ) * Real.arccos ((μ / 8) * (‖t‖ / 3) ^ (-(3 / 2 : ℝ))))
          have hnonneg : 0 ≤ s := by dsimp [s]; linarith
          by_contra hle
          push Not at hle
          have hzero : s = 0 := le_antisymm hle hnonneg
          have hr0 : rstar = 0 := by
            dsimp [rstar, vstar, s] at hzero ⊢
            rw [halfThreshTrigger_def, hzero, zero_smul, norm_zero]
          linarith
        have hv_eq : vstar = s • t := rfl
        rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        congr 1
        field_simp [ha_pos.ne']
        exact (div_self ha_pos.ne').symm
      constructor
      · intro hmin
        rw [mem_singleton_iff]
        have hvstar_le := hmin vstar
        rw [hobj_eq v, hobj_eq vstar,
          (norm_sub_sq_eq_sub_norm_sq_iff vstar t).2 (Or.inr (Or.inr hvstar_col)),
          sub_self, zero_add] at hvstar_le
        have hdef := sub_norm_sq_le_norm_sub_sq v t
        have hPv := hP_ge (Real.sqrt ‖v‖) (Real.sqrt_nonneg ‖v‖)
        have hdef_eq : ‖v - t‖ ^ 2 = (‖v‖ - a) ^ 2 := by linarith
        have hPv_eq : P (Real.sqrt ‖v‖) = P ustar := by linarith
        have hu_eq : Real.sqrt ‖v‖ = ustar :=
          (hP_eq_iff (Real.sqrt ‖v‖) (Real.sqrt_nonneg ‖v‖)).1 hPv_eq
        have hv_norm : ‖v‖ = rstar := by
          rw [← hustar_sq, ← hu_eq, Real.sq_sqrt (norm_nonneg v)]
        have ht0 : t ≠ 0 := norm_ne_zero_iff.1 ha_pos.ne'
        rcases (norm_sub_sq_eq_sub_norm_sq_iff v t).1 hdef_eq with rfl | ht_abs | hcol
        · simp at hv_norm; linarith
        · exact False.elim (ht0 ht_abs)
        · rw [hcol, hv_norm, ← hvstar_col]
      · rintro rfl u
        rw [hobj_eq vstar, (norm_sub_sq_eq_sub_norm_sq_iff vstar t).2 (Or.inr (Or.inr hvstar_col)),
          sub_self, zero_add, hobj_eq u]
        linarith [sub_norm_sq_le_norm_sub_sq u t, hP_ge (Real.sqrt ‖u‖) (Real.sqrt_nonneg ‖u‖)]

/-- **Lemma 4.1 (`\label{half-solution}`)**: for `0 < μ`, a vector `v : EuclideanSpace 𝕜 (Fin p)`
is a global minimizer of `w ↦ ‖w - ξ‖ ^ 2 + μ * halfNormPow w` if and only if
`∀ j : Fin p, v j ∈ halfThreshSet μ (ξ j)`. -/
theorem isGlobalMin_halfReg_iff {p : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (ξ v : EuclideanSpace 𝕜 (Fin p)) :
    (∀ w : EuclideanSpace 𝕜 (Fin p),
        ‖v - ξ‖ ^ 2 + μ * halfNormPow v ≤ ‖w - ξ‖ ^ 2 + μ * halfNormPow w) ↔
      ∀ j : Fin p, v j ∈ halfThreshSet μ (ξ j) := by
  have hdecomp : ∀ w : EuclideanSpace 𝕜 (Fin p),
      ‖w - ξ‖ ^ 2 + μ * halfNormPow w =
        ∑ j : Fin p, (‖w j - ξ j‖ ^ 2 + μ * Real.sqrt ‖w j‖) := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq, halfNormPow_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  constructor
  · intro hmin j
    rw [← isGlobalMin_scalar_halfReg_iff hμ]
    intro u
    classical
    let w : EuclideanSpace 𝕜 (Fin p) := WithLp.toLp 2 (Function.update v.ofLp j u)
    have hw_apply : ∀ k : Fin p, w k = if k = j then u else v k := fun k ↦ by
      simp [w, Function.update_apply]
    have hsum := hmin w
    rw [hdecomp v, hdecomp w] at hsum
    have hdiff : ∑ k : Fin p, (‖v k - ξ k‖ ^ 2 + μ * Real.sqrt ‖v k‖) -
        ∑ k : Fin p, (‖w k - ξ k‖ ^ 2 + μ * Real.sqrt ‖w k‖) =
        (‖v j - ξ j‖ ^ 2 + μ * Real.sqrt ‖v j‖) -
        (‖u - ξ j‖ ^ 2 + μ * Real.sqrt ‖u‖) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [hw_apply j]
      · intro k _ hkj
        simp [hw_apply k, hkj]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    linarith
  · intro hv w
    rw [hdecomp v, hdecomp w]
    exact Finset.sum_le_sum fun j _ ↦ (isGlobalMin_scalar_halfReg_iff hμ (ξ j) (v j)).2 (hv j) (w j)

/-- The single-valued vector half-thresholding operator `halfThreshVec μ ξ` is always a global
minimizer of `w ↦ ‖w - ξ‖ ^ 2 + μ * halfNormPow w` (`0 < μ`). -/
theorem isGlobalMin_halfReg_halfThreshVec {p : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (ξ w : EuclideanSpace 𝕜 (Fin p)) :
    ‖halfThreshVec μ ξ - ξ‖ ^ 2 + μ * halfNormPow (halfThreshVec μ ξ) ≤
      ‖w - ξ‖ ^ 2 + μ * halfNormPow w :=
  (isGlobalMin_halfReg_iff hμ ξ (halfThreshVec μ ξ)).2
    (fun j ↦ halfThresh_mem_halfThreshSet μ (ξ j)) w

end HalfThreshOptimality

/-! ### 3. Boundary Orientation Counterexample (Line 806) and Complex Splitting (Remark 4) -/

section ErratumAndRemarkFour

/-- **Source Erratum Counterexample (`IP2025.tex` line 806)**: for `μ = 2` and
`t = -halfThreshCutoff 2 = -3/2 < 0` (`|t| = halfThreshCutoff 2`), the unoriented positive real
branch `(μ / 2) ^ (2 / 3 : ℝ) = 1` printed in line 806 gives objective value `33 / 4 > 9 / 4` and
is NOT a minimizer of `v ↦ ‖v - t‖ ^ 2 + μ * Real.sqrt ‖v‖`, whereas the oriented root
`(t / ‖t‖) * (μ / 2) ^ (2 / 3 : ℝ) = -1` (together with `0`) achieves the global minimum `9 / 4`. -/
theorem not_halfThresh_unoriented_tie_minimizer :
    ∃ (μ t : ℝ), 0 < μ ∧ |t| = halfThreshCutoff μ ∧
      let v_unoriented : ℝ := (μ / 2) ^ (2 / 3 : ℝ)
      let v_oriented : ℝ := (t / ‖t‖) * (μ / 2) ^ (2 / 3 : ℝ)
      ‖v_oriented - t‖ ^ 2 + μ * Real.sqrt ‖v_oriented‖ =
        ‖(0 : ℝ) - t‖ ^ 2 + μ * Real.sqrt ‖(0 : ℝ)‖ ∧
      ‖(0 : ℝ) - t‖ ^ 2 + μ * Real.sqrt ‖(0 : ℝ)‖ <
        ‖v_unoriented - t‖ ^ 2 + μ * Real.sqrt ‖v_unoriented‖ := by
  have hcut2 : halfThreshCutoff 2 = 3 / 2 := by
    have hcube : halfThreshCutoff 2 ^ 3 = (3 / 2 : ℝ) ^ 3 := by
      rw [halfThreshCutoff_pow_three (by norm_num)]
      norm_num
    exact Odd.strictMono_pow (by decide : Odd 3) |>.injective hcube
  refine ⟨2, -(3 / 2 : ℝ), by norm_num, ?_, ?_⟩
  · rw [abs_neg, abs_of_pos (by norm_num), hcut2]
  · dsimp only
    have hr : ((2 : ℝ) / 2) ^ (2 / 3 : ℝ) = 1 := by norm_num
    rw [hr]
    simp only [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_one, Real.sqrt_one, abs_zero, Real.sqrt_zero]
    constructor <;> norm_num

/-- **Remark 4 (`\label{equi-half}`)**: for any complex number `v : ℂ` with `v.re * v.im ≠ 0`,
`Real.sqrt ‖v‖ < Real.sqrt |v.re| + Real.sqrt |v.im|`. -/
theorem sqrt_norm_lt_sqrt_re_add_sqrt_im {v : ℂ} (hv : v.re * v.im ≠ 0) :
    Real.sqrt ‖v‖ < Real.sqrt |v.re| + Real.sqrt |v.im| := by
  have hre_ne : v.re ≠ 0 := left_ne_zero_of_mul hv
  have him_ne : v.im ≠ 0 := right_ne_zero_of_mul hv
  have hre_pos : 0 < |v.re| := abs_pos.2 hre_ne
  have him_pos : 0 < |v.im| := abs_pos.2 him_ne
  have hnorm_lt : ‖v‖ < |v.re| + |v.im| := by
    have hsq : ‖v‖ ^ 2 < (|v.re| + |v.im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre2 : |v.re| ^ 2 = v.re ^ 2 := sq_abs v.re
      have him2 : |v.im| ^ 2 = v.im ^ 2 := sq_abs v.im
      nlinarith [mul_pos hre_pos him_pos]
    nlinarith [norm_nonneg v]
  have hsq_sqrt : (Real.sqrt ‖v‖) ^ 2 < (Real.sqrt |v.re| + Real.sqrt |v.im|) ^ 2 := by
    rw [Real.sq_sqrt (norm_nonneg v)]
    have h1 : (Real.sqrt |v.re| + Real.sqrt |v.im|) ^ 2 =
        |v.re| + |v.im| + 2 * Real.sqrt |v.re| * Real.sqrt |v.im| := by
      calc (Real.sqrt |v.re| + Real.sqrt |v.im|) ^ 2
          = Real.sqrt |v.re| ^ 2 + Real.sqrt |v.im| ^ 2 +
              2 * Real.sqrt |v.re| * Real.sqrt |v.im| := by ring
        _ = |v.re| + |v.im| + 2 * Real.sqrt |v.re| * Real.sqrt |v.im| := by
            rw [Real.sq_sqrt hre_pos.le, Real.sq_sqrt him_pos.le]
    have hprod : 0 < Real.sqrt |v.re| * Real.sqrt |v.im| :=
      mul_pos (Real.sqrt_pos.2 hre_pos) (Real.sqrt_pos.2 him_pos)
    linarith
  nlinarith [Real.sqrt_nonneg ‖v‖, Real.sqrt_nonneg |v.re|, Real.sqrt_nonneg |v.im|]

/-- General $\ell_\varrho$ version of Remark 4 (`\label{equi-half}`): for `0 ≤ ϱ`, `ϱ ≤ 1`, and
`v : ℂ` with `v.re * v.im ≠ 0`, `‖v‖ ^ ϱ < |v.re| ^ ϱ + |v.im| ^ ϱ` (where the `ϱ = 0` endpoint
matches the $\ell_0$ sparsity count `1 < 2` since `x ^ (0 : ℝ) = 1`). -/
theorem rpow_norm_lt_rpow_re_add_rpow_im {ϱ : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) {v : ℂ}
    (hv : v.re * v.im ≠ 0) :
    ‖v‖ ^ ϱ < |v.re| ^ ϱ + |v.im| ^ ϱ := by
  rcases eq_or_lt_of_le hϱ0 with rfl | hϱ0_pos
  · simp only [Real.rpow_zero]
    norm_num
  have hre_pos : 0 < |v.re| := abs_pos.2 (left_ne_zero_of_mul hv)
  have him_pos : 0 < |v.im| := abs_pos.2 (right_ne_zero_of_mul hv)
  set x : ℝ := |v.re|
  set y : ℝ := |v.im|
  set u : ℝ := x ^ ϱ
  set w : ℝ := y ^ ϱ
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hre_pos ϱ
  have hw_pos : 0 < w := Real.rpow_pos_of_pos him_pos ϱ
  set q : ℝ := 2 / ϱ
  have hq_gt : 1 < q := by
    dsimp [q]
    rw [one_lt_div hϱ0_pos]
    linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have huq : u ^ q = x ^ 2 := by
    dsimp [u, q]
    rw [← Real.rpow_mul hre_pos.le]
    have hmul : ϱ * (2 / ϱ) = (2 : ℝ) := by field_simp [hϱ0_pos.ne']
    rw [hmul, Real.rpow_two]
  have hwq : w ^ q = y ^ 2 := by
    dsimp [w, q]
    rw [← Real.rpow_mul him_pos.le]
    have hmul : ϱ * (2 / ϱ) = (2 : ℝ) := by field_simp [hϱ0_pos.ne']
    rw [hmul, Real.rpow_two]
  have hsum_pos : 0 < u + w := add_pos hu_pos hw_pos
  have hu_div_lt : u ^ q / (u + w) ^ q < u / (u + w) := by
    rw [← Real.div_rpow hu_pos.le hsum_pos.le]
    exact Real.rpow_lt_self_of_lt_one (div_pos hu_pos hsum_pos)
      ((div_lt_one hsum_pos).2 (by linarith)) hq_gt
  have hw_div_lt : w ^ q / (u + w) ^ q < w / (u + w) := by
    rw [← Real.div_rpow hw_pos.le hsum_pos.le]
    exact Real.rpow_lt_self_of_lt_one (div_pos hw_pos hsum_pos)
      ((div_lt_one hsum_pos).2 (by linarith)) hq_gt
  have hadd_div : (u ^ q + w ^ q) / (u + w) ^ q < 1 := by
    calc (u ^ q + w ^ q) / (u + w) ^ q
        = u ^ q / (u + w) ^ q + w ^ q / (u + w) ^ q := add_div _ _ _
      _ < u / (u + w) + w / (u + w) := add_lt_add hu_div_lt hw_div_lt
      _ = (u + w) / (u + w) := (add_div _ _ _).symm
      _ = 1 := div_self hsum_pos.ne'
  have hpow_lt : x ^ 2 + y ^ 2 < (u + w) ^ q := by
    rw [← huq, ← hwq]
    exact (div_lt_one (Real.rpow_pos_of_pos hsum_pos q)).1 hadd_div
  have hnorm_sq : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [x, y]
    rw [sq_abs, sq_abs]
    ring
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.2 fun hv0 ↦ hv (by simp [hv0])
  have hpow_rpow : (‖v‖ ^ ϱ) ^ q = ‖v‖ ^ 2 := by
    dsimp [q]
    rw [← Real.rpow_mul hnorm_pos.le]
    have hmul : ϱ * (2 / ϱ) = (2 : ℝ) := by field_simp [hϱ0_pos.ne']
    rw [hmul, Real.rpow_two]
  have hfinal : (‖v‖ ^ ϱ) ^ q < (u + w) ^ q := by linarith
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hnorm_pos.le ϱ) hsum_pos.le hq_pos).1 hfinal

/-- **Remark 4 (`\label{equi-half}`) strict suboptimality inequality**: when `0 < μ`,
`halfThreshCutoff μ < |t.re|`, and `halfThreshCutoff μ < |t.im|`, applying scalar
half-thresholding separately to `t.re` and `t.im` yields a strictly larger complex objective
value than `halfThresh μ t`. -/
theorem complex_halfThresh_strictly_better_than_split {μ : ℝ} (hμ : 0 < μ) {t : ℂ}
    (hre : halfThreshCutoff μ < |t.re|) (him : halfThreshCutoff μ < |t.im|) :
    let w_split : ℂ := ((halfThresh μ t.re : ℝ) : ℂ) + Complex.I * ((halfThresh μ t.im : ℝ) : ℂ)
    ‖halfThresh μ t - t‖ ^ 2 + μ * Real.sqrt ‖halfThresh μ t‖ ≤
      ‖w_split - t‖ ^ 2 + μ * Real.sqrt ‖w_split‖ ∧
    ‖w_split - t‖ ^ 2 + μ * Real.sqrt ‖w_split‖ <
      (halfThresh μ t.re - t.re) ^ 2 + (halfThresh μ t.im - t.im) ^ 2 +
        μ * (Real.sqrt |halfThresh μ t.re| + Real.sqrt |halfThresh μ t.im|) := by
  dsimp only
  set xh : ℝ := halfThresh μ t.re
  set yh : ℝ := halfThresh μ t.im
  set w_split : ℂ := (xh : ℂ) + Complex.I * (yh : ℂ)
  have hw_re : w_split.re = xh := by simp [w_split]
  have hw_im : w_split.im = yh := by simp [w_split]
  have hre_ne : xh ≠ 0 := by
    dsimp [xh]
    have hnorm_re : halfThreshCutoff μ < ‖t.re‖ := by rwa [Real.norm_eq_abs]
    rw [halfThresh_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnorm_re))]
    intro h0
    have hnorm0 : ‖halfThreshTrigger μ t.re‖ = 0 := by rw [h0, norm_zero]
    have hlow := (halfThreshTrigger_norm_bounds hμ hnorm_re).1
    have hpos : 0 < (2 / 3 : ℝ) * ‖t.re‖ :=
      mul_pos (by norm_num) ((halfThreshCutoff_pos hμ).trans hnorm_re)
    linarith
  have him_ne : yh ≠ 0 := by
    dsimp [yh]
    have hnorm_im : halfThreshCutoff μ < ‖t.im‖ := by rwa [Real.norm_eq_abs]
    rw [halfThresh_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnorm_im))]
    intro h0
    have hnorm0 : ‖halfThreshTrigger μ t.im‖ = 0 := by rw [h0, norm_zero]
    have hlow := (halfThreshTrigger_norm_bounds hμ hnorm_im).1
    have hpos : 0 < (2 / 3 : ℝ) * ‖t.im‖ :=
      mul_pos (by norm_num) ((halfThreshCutoff_pos hμ).trans hnorm_im)
    linarith
  have hw_prod : w_split.re * w_split.im ≠ 0 := by
    rw [hw_re, hw_im]
    exact mul_ne_zero hre_ne him_ne
  have hquad_eq : ‖w_split - t‖ ^ 2 = (xh - t.re) ^ 2 + (yh - t.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hw_re, hw_im, sq]
  have hsqrt_lt : Real.sqrt ‖w_split‖ < Real.sqrt |xh| + Real.sqrt |yh| := by
    simpa [hw_re, hw_im] using sqrt_norm_lt_sqrt_re_add_sqrt_im hw_prod
  constructor
  · exact (isGlobalMin_scalar_halfReg_iff hμ t (halfThresh μ t)).2
      (halfThresh_mem_halfThreshSet μ t) w_split
  · rw [hquad_eq]
    linarith [mul_lt_mul_of_pos_left hsqrt_lt hμ]

end ErratumAndRemarkFour

end Papers.arxiv_2505_23273
