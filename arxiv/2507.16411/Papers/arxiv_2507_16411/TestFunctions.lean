module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.WeakFormulation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Smooth Rescaled Korányi–Time Cutoff Test Functions

Constructs the smooth rescaled Korányi spatial cutoffs $\phi_R$ and space-time cutoff test
functions $\psi_{T, R, \ell, m}$ on $\mathbf{H}_n$, establishes their regularity and
admissibility as space-time test functions, and proves the sub-Laplacian and time-derivative
power-absorption estimates needed for the nonlinear capacity method in `arXiv:2507.16411`.

## Main declarations

* `Papers.arxiv_2507_16411.smoothCutoff1D`,
  `Papers.arxiv_2507_16411.koranyiQuartic`,
  `Papers.arxiv_2507_16411.rescaledKoranyiCutoff`,
  `Papers.arxiv_2507_16411.contDiff_leftFieldX_cap1`,
  `Papers.arxiv_2507_16411.contDiff_leftFieldX_cap2`,
  `Papers.arxiv_2507_16411.contDiff_leftFieldY_cap1`,
  `Papers.arxiv_2507_16411.contDiff_leftFieldY_cap2`,
  `Papers.arxiv_2507_16411.subLaplacian_rescaledKoranyiCutoff`,
  `Papers.arxiv_2507_16411.abs_subLaplacian_rescaledKoranyiCutoff_le`.
* `Papers.arxiv_2507_16411.rescaledSpaceTimeCutoff`,
  `Papers.arxiv_2507_16411.isSpaceTimeTestFunOn_rescaledSpaceTimeCutoff`,
  `Papers.arxiv_2507_16411.abs_deriv_rescaledSpaceTimeCutoff_le`,
  `Papers.arxiv_2507_16411.subLaplacian_rescaledSpaceTimeCutoff`,
  `Papers.arxiv_2507_16411.abs_subLaplacian_rescaledSpaceTimeCutoff_le`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 1 (line 265) & Section 4 (`\label{sec4}`, lines 623–644): smooth rescaled Korányi
  cutoff `rescaledKoranyiCutoff`, space-time cutoff `rescaledSpaceTimeCutoff`, and
  power-absorption estimates `abs_deriv_rescaledSpaceTimeCutoff_le` and
  `abs_subLaplacian_rescaledSpaceTimeCutoff_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

private abbrev ProdSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolumeCap (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instIsHaarMeasureVolumeCap (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

/-! ### 1. Smooth Rescaled Korányi–Time Cutoff Test Functions -/

section RescaledCutoffs

/-- Smooth $C^\infty$ one-dimensional cutoff $\chi(r) := \text{smoothTransition}(2 - r)$ equal to
$1$ on $(-\infty, 1]$, supported in $(-\infty, 2]$, and valued in $[0, 1]$. -/
noncomputable def smoothCutoff1D (r : ℝ) : ℝ := Real.smoothTransition (2 - r)

/-- Smoothness of `smoothCutoff1D`. -/
theorem contDiff_smoothCutoff1D : ContDiff ℝ ∞ smoothCutoff1D :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- Nonnegativity of `smoothCutoff1D`. -/
theorem smoothCutoff1D_nonneg (r : ℝ) : 0 ≤ smoothCutoff1D r := Real.smoothTransition.nonneg _

/-- Upper bound `smoothCutoff1D r ≤ 1`. -/
theorem smoothCutoff1D_le_one (r : ℝ) : smoothCutoff1D r ≤ 1 := Real.smoothTransition.le_one _

/-- `smoothCutoff1D r = 1` for $r \le 1$. -/
theorem smoothCutoff1D_eq_one {r : ℝ} (hr : r ≤ 1) : smoothCutoff1D r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `smoothCutoff1D r = 0` for $r \ge 2$. -/
theorem smoothCutoff1D_eq_zero {r : ℝ} (hr : 2 ≤ r) : smoothCutoff1D r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Quartic Korányi polynomial
$\rho(\eta) := (|x|^2 + |y|^2)^2 + \tau^2 = |\eta|_{\mathbf{H}_n}^4$,
which is globally $C^\infty$ on $\mathbf{H}_n$. -/
noncomputable def koranyiQuartic {n : ℕ} (η : HeisenbergGroupN n) : ℝ :=
  (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2

/-- Identity `koranyiQuartic η = koranyiNorm η ^ 4`. -/
theorem koranyiQuartic_eq_koranyiNorm_pow_four {n : ℕ} (η : HeisenbergGroupN n) :
    koranyiQuartic η = koranyiNorm η ^ 4 := (koranyiNorm_pow_four η).symm

/-- Nonnegativity of `koranyiQuartic`. -/
theorem koranyiQuartic_nonneg {n : ℕ} (η : HeisenbergGroupN n) : 0 ≤ koranyiQuartic η := by
  dsimp [koranyiQuartic]; positivity

/-- Dilation homogeneity `koranyiQuartic (dilation r η) = r ^ 4 * koranyiQuartic η`
for $r \ge 0$. -/
theorem koranyiQuartic_dilation {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (η : HeisenbergGroupN n) :
    koranyiQuartic (dilation r η) = r ^ 4 * koranyiQuartic η := by
  rw [koranyiQuartic_eq_koranyiNorm_pow_four, koranyiQuartic_eq_koranyiNorm_pow_four,
    koranyiNorm_dilation r η, abs_of_nonneg hr, mul_pow]

/-- Global $C^\infty$ regularity of `koranyiQuartic` in product coordinates. -/
theorem contDiff_koranyiQuartic {n : ℕ} :
    ContDiff ℝ ∞ (koranyiQuartic ∘ (equivProd (n := n)).symm) := by
  rw [show (koranyiQuartic ∘ (equivProd (n := n)).symm : ProdSpace n → ℝ) =
      fun p ↦ (inner ℝ p.1 p.1 + inner ℝ p.2.1 p.2.1) ^ 2 + p.2.2 ^ 2 by
    ext p; simp [koranyiQuartic]]
  have hidE : ContDiff ℝ ∞ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    contDiff_id
  exact (((ContDiff.inner ℝ hidE hidE).comp contDiff_fst).add
    ((ContDiff.inner ℝ hidE hidE).comp (contDiff_fst.comp contDiff_snd))).pow 2 |>.add
    ((contDiff_snd.comp contDiff_snd).pow 2)

/-- Smooth rescaled spatial Korányi cutoff
$\phi_R(\eta) := \chi(|\eta|_{\mathbf{H}_n}^4 / R^4)^m$. -/
noncomputable def rescaledKoranyiCutoff {n : ℕ} (R : ℝ) (m : ℕ) (η : HeisenbergGroupN n) : ℝ :=
  (smoothCutoff1D (koranyiQuartic η / R ^ 4)) ^ m

/-- Global $C^\infty$ regularity of `rescaledKoranyiCutoff R m`. -/
theorem contDiff_rescaledKoranyiCutoff {n : ℕ} (R : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ ((rescaledKoranyiCutoff R m) ∘ (equivProd (n := n)).symm) := by
  rw [show (rescaledKoranyiCutoff R m) ∘ (equivProd (n := n)).symm = fun p : ProdSpace n ↦
      (smoothCutoff1D ((koranyiQuartic ∘ (equivProd (n := n)).symm) p * (R ^ 4)⁻¹)) ^ m by
    ext p; simp [rescaledKoranyiCutoff, div_eq_mul_inv]]
  exact (contDiff_smoothCutoff1D.comp
    ((contDiff_koranyiQuartic (n := n)).mul contDiff_const)).pow m

/-- Nonnegativity of `rescaledKoranyiCutoff`. -/
theorem rescaledKoranyiCutoff_nonneg {n : ℕ} (R : ℝ) (m : ℕ) (η : HeisenbergGroupN n) :
    0 ≤ rescaledKoranyiCutoff R m η := pow_nonneg (smoothCutoff1D_nonneg _) m

/-- Upper bound `rescaledKoranyiCutoff R m η ≤ 1`. -/
theorem rescaledKoranyiCutoff_le_one {n : ℕ} (R : ℝ) (m : ℕ) (η : HeisenbergGroupN n) :
    rescaledKoranyiCutoff R m η ≤ 1 :=
  pow_le_one₀ (smoothCutoff1D_nonneg _) (smoothCutoff1D_le_one _)

/-- `rescaledKoranyiCutoff R m η = 1` on the Korányi ball $|\eta|_{\mathbf{H}_n} \le R$. -/
theorem rescaledKoranyiCutoff_eq_one {n : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ}
    {η : HeisenbergGroupN n} (hη : koranyiNorm η ≤ R) :
    rescaledKoranyiCutoff R m η = 1 := by
  have hq : koranyiQuartic η / R ^ 4 ≤ 1 := by
    rw [div_le_one (pow_pos hR 4), koranyiQuartic_eq_koranyiNorm_pow_four]
    exact pow_le_pow_left₀ (koranyiNorm_nonneg η) hη 4
  simp [rescaledKoranyiCutoff, smoothCutoff1D_eq_one hq]

/-- `rescaledKoranyiCutoff R m η = 0` outside $|\eta|_{\mathbf{H}_n} \ge 2^{1/4} R$
($m \ge 1$). -/
theorem rescaledKoranyiCutoff_eq_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m)
    {η : HeisenbergGroupN n} (hη : (2 : ℝ) ^ (1 / 4 : ℝ) * R ≤ koranyiNorm η) :
    rescaledKoranyiCutoff R m η = 0 := by
  have h2_pow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hq : 2 ≤ koranyiQuartic η / R ^ 4 := by
    rw [le_div_iff₀ (pow_pos hR 4), koranyiQuartic_eq_koranyiNorm_pow_four]
    calc 2 * R ^ 4 = ((2 : ℝ) ^ (1 / 4 : ℝ) * R) ^ 4 := by rw [mul_pow, h2_pow]
      _ ≤ koranyiNorm η ^ 4 := pow_le_pow_left₀ (by positivity) hη 4
  simp [rescaledKoranyiCutoff, smoothCutoff1D_eq_zero hq, zero_pow (by omega : m ≠ 0)]

/-- Exact dilation identity
`rescaledKoranyiCutoff R m (dilation R η) = rescaledKoranyiCutoff 1 m η` for $R > 0$. -/
theorem rescaledKoranyiCutoff_dilation {n : ℕ} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (η : HeisenbergGroupN n) :
    rescaledKoranyiCutoff R m (dilation R η) = rescaledKoranyiCutoff 1 m η := by
  have hR4 : R ^ 4 ≠ 0 := (pow_pos hR 4).ne'
  simp only [rescaledKoranyiCutoff, koranyiQuartic_dilation hR.le η, one_pow, div_one]
  congr 2; field_simp [hR4]

/-- Exact sub-Laplacian dilation scaling
$\Delta_{\mathrm{H}} \phi_R(\eta) = R^{-2} (\Delta_{\mathrm{H}} \phi_1)(\delta_{1/R} \eta)$
for $R > 0$. -/
theorem subLaplacian_rescaledKoranyiCutoff {n : ℕ} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (η : HeisenbergGroupN n) :
    subLaplacian (rescaledKoranyiCutoff R m) η =
      R ^ (-2 : ℝ) * subLaplacian (rescaledKoranyiCutoff 1 m) (dilation R⁻¹ η) := by
  have hfn : rescaledKoranyiCutoff R m =
      fun ζ : HeisenbergGroupN n ↦ rescaledKoranyiCutoff 1 m (dilation R⁻¹ ζ) := by
    ext ζ; have hR4 : R ^ 4 ≠ 0 := (pow_pos hR 4).ne'
    simp only [rescaledKoranyiCutoff, koranyiQuartic_dilation (inv_pos.mpr hR).le ζ,
      one_pow, div_one, inv_pow]; congr 2; field_simp [hR4]
  rw [hfn, subLaplacian_comp_dilation R⁻¹ (rescaledKoranyiCutoff 1 m) η,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]

private theorem pow_le_rpow_one_div_pow {a p : ℝ} {k m : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (_hp : 1 < p) (hexp : (m : ℝ) / p ≤ (k : ℝ)) :
    a ^ k ≤ (a ^ m) ^ (1 / p) := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [zero_pow (by omega)]; exact Real.rpow_nonneg (pow_nonneg le_rfl m) _
  · calc a ^ k = a ^ (k : ℝ) := (Real.rpow_natCast a k).symm
      _ ≤ a ^ ((m : ℝ) / p) := Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hexp
      _ = (a ^ (m : ℝ)) ^ (1 / p) := by rw [← Real.rpow_mul ha0, div_eq_mul_one_div]
      _ = (a ^ m) ^ (1 / p) := by rw [Real.rpow_natCast]

private theorem hasDerivAt_leftFieldX {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    HasDerivAt (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩))
      (leftFieldX j f η) 0 := by
  have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ inner ℝ η.y (s • EuclideanSpace.single j 1)) :=
    (innerSL ℝ η.y).contDiff.comp (contDiff_id.smul contDiff_const)
  have hcurve : ContDiff ℝ 1
      (fun s : ℝ ↦ equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) := by
    rw [show (fun s : ℝ ↦ equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
          η.τ + 2 * (inner ℝ η.x 0 - inner ℝ η.y (s • EuclideanSpace.single j 1))) by
      ext s <;> simp [equivProd_apply, mul_x, mul_y, mul_τ, real_inner_comm η.y]]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk (contDiff_const.prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_const.sub hlin))))
  have hd_comp : HasDerivAt ((f ∘ equivProd.symm) ∘
      fun s : ℝ ↦ equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩))
      (deriv ((f ∘ equivProd.symm) ∘
        fun s : ℝ ↦ equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0) 0 :=
    ((hf.contDiffAt.differentiableAt one_ne_zero).comp (0 : ℝ)
      (hcurve.contDiffAt.differentiableAt one_ne_zero)).hasDerivAt
  rw [leftFieldX_def]; simpa only [Function.comp_def, equivProd.symm_apply_apply] using hd_comp

private theorem hasDerivAt_leftFieldY {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    HasDerivAt (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩))
      (leftFieldY j f η) 0 := by
  have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ inner ℝ η.x (s • EuclideanSpace.single j 1)) :=
    (innerSL ℝ η.x).contDiff.comp (contDiff_id.smul contDiff_const)
  have hcurve : ContDiff ℝ 1
      (fun s : ℝ ↦ equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) := by
    rw [show (fun s : ℝ ↦ equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
          η.τ + 2 * (inner ℝ η.x (s • EuclideanSpace.single j 1) - inner ℝ 0 η.y)) by
      ext s <;> simp [equivProd_apply, mul_x, mul_y, mul_τ]]
    exact contDiff_const.prodMk ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_const.mul (hlin.sub contDiff_const))))
  have hd_comp : HasDerivAt ((f ∘ equivProd.symm) ∘
      fun s : ℝ ↦ equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩))
      (deriv ((f ∘ equivProd.symm) ∘
        fun s : ℝ ↦ equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0) 0 :=
    ((hf.contDiffAt.differentiableAt one_ne_zero).comp (0 : ℝ)
      (hcurve.contDiffAt.differentiableAt one_ne_zero)).hasDerivAt
  rw [leftFieldY_def]; simpa only [Function.comp_def, equivProd.symm_apply_apply] using hd_comp

/-- $C^1$ regularity of `leftFieldX j f` for $C^2$ functions `f` in product coordinates. -/
theorem contDiff_leftFieldX_cap1 {n : ℕ} (j : Fin n)
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldX j f) ∘ equivProd.symm) := by
  rw [show (leftFieldX j f) ∘ equivProd.symm = fun p : ProdSpace n ↦
      fderiv ℝ (f ∘ equivProd.symm) p (EuclideanSpace.single j 1, 0, -2 * p.2.1 j) by
    ext p
    have hd : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd (equivProd.symm p)) := by
      rw [equivProd.apply_symm_apply]; exact hf.contDiffAt.differentiableAt two_ne_zero
    rw [Function.comp_apply, leftFieldX_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
      equivProd.apply_symm_apply, equivProd_symm_apply,
      show (EuclideanSpace.single j 1, (0 : EuclideanSpace ℝ (Fin n)), -2 * p.2.1 j) =
        (EuclideanSpace.single j 1, 0, 0) + (-2 * p.2.1 j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]; ring]
  exact (hf.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_const.mul ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd)))))

/-- $C^2$ regularity of `leftFieldX j f` for $C^3$ functions `f` in product coordinates. -/
theorem contDiff_leftFieldX_cap2 {n : ℕ} (j : Fin n)
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ 3 (f ∘ equivProd.symm)) :
    ContDiff ℝ 2 ((leftFieldX j f) ∘ equivProd.symm) := by
  rw [show (leftFieldX j f) ∘ equivProd.symm = fun p : ProdSpace n ↦
      fderiv ℝ (f ∘ equivProd.symm) p (EuclideanSpace.single j 1, 0, -2 * p.2.1 j) by
    ext p
    have hd : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd (equivProd.symm p)) := by
      rw [equivProd.apply_symm_apply]
      exact (hf.of_le (by norm_num)).contDiffAt.differentiableAt two_ne_zero
    rw [Function.comp_apply, leftFieldX_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
      equivProd.apply_symm_apply, equivProd_symm_apply,
      show (EuclideanSpace.single j 1, (0 : EuclideanSpace ℝ (Fin n)), -2 * p.2.1 j) =
        (EuclideanSpace.single j 1, 0, 0) + (-2 * p.2.1 j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]; ring]
  exact (hf.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_const.mul ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd)))))

/-- $C^1$ regularity of `leftFieldY j f` for $C^2$ functions `f` in product coordinates. -/
theorem contDiff_leftFieldY_cap1 {n : ℕ} (j : Fin n)
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldY j f) ∘ equivProd.symm) := by
  rw [show (leftFieldY j f) ∘ equivProd.symm = fun p : ProdSpace n ↦
      fderiv ℝ (f ∘ equivProd.symm) p (0, EuclideanSpace.single j 1, 2 * p.1 j) by
    ext p
    have hd : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd (equivProd.symm p)) := by
      rw [equivProd.apply_symm_apply]; exact hf.contDiffAt.differentiableAt two_ne_zero
    rw [Function.comp_apply, leftFieldY_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
      equivProd.apply_symm_apply, equivProd_symm_apply,
      show ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1, 2 * p.1 j) =
        (0, EuclideanSpace.single j 1, 0) + (2 * p.1 j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]]
  exact (hf.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_const.mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst))))

/-- $C^2$ regularity of `leftFieldY j f` for $C^3$ functions `f` in product coordinates. -/
theorem contDiff_leftFieldY_cap2 {n : ℕ} (j : Fin n)
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ 3 (f ∘ equivProd.symm)) :
    ContDiff ℝ 2 ((leftFieldY j f) ∘ equivProd.symm) := by
  rw [show (leftFieldY j f) ∘ equivProd.symm = fun p : ProdSpace n ↦
      fderiv ℝ (f ∘ equivProd.symm) p (0, EuclideanSpace.single j 1, 2 * p.1 j) by
    ext p
    have hd : DifferentiableAt ℝ (f ∘ equivProd.symm) (equivProd (equivProd.symm p)) := by
      rw [equivProd.apply_symm_apply]
      exact (hf.of_le (by norm_num)).contDiffAt.differentiableAt two_ne_zero
    rw [Function.comp_apply, leftFieldY_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
      equivProd.apply_symm_apply, equivProd_symm_apply,
      show ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1, 2 * p.1 j) =
        (0, EuclideanSpace.single j 1, 0) + (2 * p.1 j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]]
  exact (hf.fderiv_right le_rfl).clm_apply (contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_const.mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst))))

private theorem leftFieldX_sq_pow {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 2 (g ∘ equivProd.symm)) {m : ℕ} (hm : 2 ≤ m) (η : HeisenbergGroupN n) :
    leftFieldX j (leftFieldX j fun w ↦ g w ^ m) η =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * g η ^ (m - 2) * leftFieldX j g η ^ 2 +
        (m : ℝ) * g η ^ (m - 1) * leftFieldX j (leftFieldX j g) η := by
  have hg1 := hg.of_le one_le_two
  have h0 : (⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN n) = 1 := by
    ext <;> simp
  have h1 : leftFieldX j (fun w ↦ g w ^ m) =
      fun w ↦ (m : ℝ) * g w ^ (m - 1) * leftFieldX j g w := by
    ext w; rw [leftFieldX_def]
    have hd1 := ((hasDerivAt_leftFieldX j hg1 w).pow m).deriv
    simp only [h0, mul_one] at hd1
    exact hd1.trans (by ring)
  rw [h1, leftFieldX_def]
  have hp := (hasDerivAt_leftFieldX j hg1 η).pow (m - 1)
  rw [show m - 1 - 1 = m - 2 by omega] at hp
  have hd2 := ((hp.const_mul (m : ℝ)).mul
    (hasDerivAt_leftFieldX j (contDiff_leftFieldX_cap1 j hg) η)).deriv
  simp only [Pi.pow_apply, h0, mul_one] at hd2
  exact hd2.trans (by ring)

private theorem leftFieldY_sq_pow {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 2 (g ∘ equivProd.symm)) {m : ℕ} (hm : 2 ≤ m) (η : HeisenbergGroupN n) :
    leftFieldY j (leftFieldY j fun w ↦ g w ^ m) η =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * g η ^ (m - 2) * leftFieldY j g η ^ 2 +
        (m : ℝ) * g η ^ (m - 1) * leftFieldY j (leftFieldY j g) η := by
  have hg1 := hg.of_le one_le_two
  have h0 : (⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN n) = 1 := by
    ext <;> simp
  have h1 : leftFieldY j (fun w ↦ g w ^ m) =
      fun w ↦ (m : ℝ) * g w ^ (m - 1) * leftFieldY j g w := by
    ext w; rw [leftFieldY_def]
    have hd1 := ((hasDerivAt_leftFieldY j hg1 w).pow m).deriv
    simp only [h0, mul_one] at hd1
    exact hd1.trans (by ring)
  rw [h1, leftFieldY_def]
  have hp := (hasDerivAt_leftFieldY j hg1 η).pow (m - 1)
  rw [show m - 1 - 1 = m - 2 by omega] at hp
  have hd2 := ((hp.const_mul (m : ℝ)).mul
    (hasDerivAt_leftFieldY j (contDiff_leftFieldY_cap1 j hg) η)).deriv
  simp only [Pi.pow_apply, h0, mul_one] at hd2
  exact hd2.trans (by ring)

private theorem leftFieldXY_eq_zero_of_eventuallyEq_zero {n : ℕ} (j : Fin n)
    {w : HeisenbergGroupN n} {f : HeisenbergGroupN n → ℝ} (hf : f =ᶠ[𝓝 w] (fun _ ↦ (0 : ℝ))) :
    leftFieldX j f w = 0 ∧ leftFieldY j f w = 0 := by
  have hcx : Continuous (fun s : ℝ ↦
      (⟨s • EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)⟩ :
        HeisenbergGroupN n)) := homeomorphProd.symm.continuous.comp
    ((continuous_id.smul continuous_const).prodMk (continuous_const.prodMk continuous_const))
  have hcy : Continuous (fun s : ℝ ↦
      (⟨(0 : EuclideanSpace ℝ (Fin n)), s • EuclideanSpace.single j (1 : ℝ), (0 : ℝ)⟩ :
        HeisenbergGroupN n)) := homeomorphProd.symm.continuous.comp
    (continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const))
  have h01 : (⟨0, 0, 0⟩ : HeisenbergGroupN n) = 1 := by ext <;> simp
  have hmulx : Continuous (fun s : ℝ ↦
      w * (⟨s • EuclideanSpace.single j (1 : ℝ), 0, 0⟩ : HeisenbergGroupN n)) :=
    continuous_const.mul hcx
  have hmuly : Continuous (fun s : ℝ ↦
      w * (⟨0, s • EuclideanSpace.single j (1 : ℝ), 0⟩ : HeisenbergGroupN n)) :=
    continuous_const.mul hcy
  refine ⟨?_, ?_⟩
  · have htm : Tendsto (fun s : ℝ ↦
        w * (⟨s • EuclideanSpace.single j (1 : ℝ), 0, 0⟩ : HeisenbergGroupN n))
        (𝓝 0) (𝓝 w) := by
      simpa [h01] using (hmulx.continuousAt (x := (0 : ℝ))).tendsto
    have hev : (fun s : ℝ ↦
        f (w * ⟨s • EuclideanSpace.single j (1 : ℝ), 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      hf.comp_tendsto htm
    rw [leftFieldX_def, hev.deriv_eq]; simp
  · have htm : Tendsto (fun s : ℝ ↦
        w * (⟨0, s • EuclideanSpace.single j (1 : ℝ), 0⟩ : HeisenbergGroupN n))
        (𝓝 0) (𝓝 w) := by
      simpa [h01] using (hmuly.continuousAt (x := (0 : ℝ))).tendsto
    have hev : (fun s : ℝ ↦
        f (w * ⟨0, s • EuclideanSpace.single j (1 : ℝ), 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      hf.comp_tendsto htm
    rw [leftFieldY_def, hev.deriv_eq]; simp

/-- Power-absorption estimate for the sub-Laplacian of `rescaledKoranyiCutoff R m`: for $m \ge 2$
there exists $C \ge 0$ (depending only on $n, m$) such that for all $R > 0$, $p > 1$ with
$2p \le m(p - 1)$, and $\eta \in \mathbf{H}_n$,
$$|\Delta_{\mathrm{H}} \phi_R(\eta)| \le C R^{-2} \phi_R(\eta)^{1/p}.$$ -/
theorem abs_subLaplacian_rescaledKoranyiCutoff_le {n : ℕ} {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R p : ℝ}, 0 < R → 1 < p → 2 * p ≤ (m : ℝ) * (p - 1) →
      ∀ η : HeisenbergGroupN n,
        |subLaplacian (rescaledKoranyiCutoff R m) η| ≤
          C * R ^ (-2 : ℝ) * (rescaledKoranyiCutoff R m η) ^ (1 / p) := by
  have hm_ne : m ≠ 0 := by omega
  let g : HeisenbergGroupN n → ℝ := fun ζ ↦ smoothCutoff1D (koranyiQuartic ζ)
  have hg_inf : ContDiff ℝ ∞ (g ∘ (equivProd (n := n)).symm) :=
    contDiff_smoothCutoff1D.comp contDiff_koranyiQuartic
  have hg_c2 : ContDiff ℝ 2 (g ∘ (equivProd (n := n)).symm) := hg_inf.of_le (by norm_num)
  have hg_c3 : ContDiff ℝ 3 (g ∘ (equivProd (n := n)).symm) := hg_inf.of_le (by norm_num)
  let B2 : Set (HeisenbergGroupN n) := closedBall 1 2
  have hdir_bd : ∀ {u1 u2 : HeisenbergGroupN n → ℝ} {M1 M2 : ℝ},
      0 ≤ M1 → 0 ≤ M2 → (∀ ζ ∈ B2, |u1 ζ| ≤ M1) → (∀ ζ ∈ B2, |u2 ζ| ≤ M2) → ∀ ζ ∈ B2,
      |(m : ℝ) * ((m - 1 : ℕ) : ℝ) * g ζ ^ (m - 2) * u1 ζ ^ 2 +
        (m : ℝ) * g ζ ^ (m - 1) * u2 ζ| ≤
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * M1 ^ 2 + (m : ℝ) * M2) * g ζ ^ (m - 2) := by
    intro u1 u2 M1 M2 hM1 hM2 hu1 hu2 ζ hζ
    have hg0 : 0 ≤ g ζ := smoothCutoff1D_nonneg _
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm10 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg (m - 1)
    have hpow_le : g ζ ^ (m - 1) ≤ g ζ ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hg0 _) (smoothCutoff1D_le_one _)
    calc _ ≤ |(m : ℝ) * ((m - 1 : ℕ) : ℝ) * g ζ ^ (m - 2) * u1 ζ ^ 2| +
            |(m : ℝ) * g ζ ^ (m - 1) * u2 ζ| := abs_add_le _ _
      _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * g ζ ^ (m - 2) * |u1 ζ| ^ 2 +
            (m : ℝ) * g ζ ^ (m - 1) * |u2 ζ| := by
          simp only [abs_mul, abs_pow, abs_of_nonneg hm0, abs_of_nonneg hm10, abs_of_nonneg hg0]
      _ ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) * g ζ ^ (m - 2) * M1 ^ 2 +
            (m : ℝ) * g ζ ^ (m - 2) * M2 := by
          refine add_le_add (by gcongr; exact hu1 ζ hζ) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le (hu2 ζ hζ) (abs_nonneg _) (pow_nonneg hg0 _)) hm0
      _ = ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * M1 ^ 2 + (m : ℝ) * M2) * g ζ ^ (m - 2) := by ring
  have hball_bd : ∀ {f : HeisenbergGroupN n → ℝ}, ContDiff ℝ 1 (f ∘ equivProd.symm) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ B2, |f ζ| ≤ M := fun {f} hf ↦ by
    have hfc : Continuous f :=
      (funext fun ζ ↦ congrArg f (equivProd.symm_apply_apply ζ).symm :
        f = (f ∘ equivProd.symm) ∘ homeomorphProd) ▸ hf.continuous.comp homeomorphProd.continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall_one 2).exists_bound_of_continuousOn hfc.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ζ hζ ↦
      (by simpa [Real.norm_eq_abs] using hM ζ hζ : |f ζ| ≤ M).trans (le_max_left _ _)⟩
  have hterm_bd : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ ζ : HeisenbergGroupN n,
      |leftFieldX j (leftFieldX j fun w ↦ g w ^ m) ζ +
        leftFieldY j (leftFieldY j fun w ↦ g w ^ m) ζ| ≤ Cj * g ζ ^ (m - 2) := fun j ↦ by
    obtain ⟨Mx1, hMx1_nn, hMx1⟩ := hball_bd (contDiff_leftFieldX_cap1 j hg_c2)
    obtain ⟨Mx2, hMx2_nn, hMx2⟩ :=
      hball_bd (contDiff_leftFieldX_cap1 j (contDiff_leftFieldX_cap2 j hg_c3))
    obtain ⟨My1, hMy1_nn, hMy1⟩ := hball_bd (contDiff_leftFieldY_cap1 j hg_c2)
    obtain ⟨My2, hMy2_nn, hMy2⟩ :=
      hball_bd (contDiff_leftFieldY_cap1 j (contDiff_leftFieldY_cap2 j hg_c3))
    let Cj : ℝ := (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Mx1 ^ 2 + My1 ^ 2) + (m : ℝ) * (Mx2 + My2)
    refine ⟨Cj, by dsimp [Cj]; positivity, fun ζ ↦ ?_⟩
    by_cases hζ : ζ ∈ B2
    · rw [leftFieldX_sq_pow j hg_c2 hm ζ, leftFieldY_sq_pow j hg_c2 hm ζ]
      exact ((abs_add_le _ _).trans (add_le_add (hdir_bd hMx1_nn hMx2_nn hMx1 hMx2 ζ hζ)
        (hdir_bd hMy1_nn hMy2_nn hMy1 hMy2 ζ hζ))).trans_eq (by dsimp [Cj]; ring)
    · have hgt : 2 < koranyiNorm ζ := by
        simpa [B2, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hζ
      have hev0 : (fun w ↦ g w ^ m) =ᶠ[𝓝 ζ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards
          [(isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds hgt] with w hw
        have hq : 2 ≤ koranyiQuartic w := by
          rw [koranyiQuartic_eq_koranyiNorm_pow_four]
          linarith [pow_lt_pow_left₀ hw zero_le_two (by norm_num : 4 ≠ 0)]
        simp [g, smoothCutoff1D_eq_zero hq, zero_pow hm_ne]
      obtain ⟨U, hU, hU_sub⟩ := Filter.eventuallyEq_iff_exists_mem.mp hev0
      obtain ⟨V, hV_sub, hV_open, hζV⟩ := _root_.mem_nhds_iff.mp hU
      have hV_ev : ∀ w ∈ V, (fun z ↦ g z ^ m) =ᶠ[𝓝 w] (fun _ ↦ (0 : ℝ)) := fun w hw ↦
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨V, hV_open.mem_nhds hw, fun z hz ↦ hU_sub (hV_sub hz)⟩
      rw [(leftFieldXY_eq_zero_of_eventuallyEq_zero j (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨V, hV_open.mem_nhds hζV, fun w hw ↦ (leftFieldXY_eq_zero_of_eventuallyEq_zero j
              (hV_ev w hw)).1⟩)).1,
        (leftFieldXY_eq_zero_of_eventuallyEq_zero j (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨V, hV_open.mem_nhds hζV, fun w hw ↦ (leftFieldXY_eq_zero_of_eventuallyEq_zero j
              (hV_ev w hw)).2⟩)).2, add_zero, abs_zero]
      exact mul_nonneg (by dsimp [Cj]; positivity) (pow_nonneg (smoothCutoff1D_nonneg _) _)
  choose Cj hCj_nn hCj using hterm_bd
  refine ⟨∑ j : Fin n, Cj j, Finset.sum_nonneg fun j _ ↦ hCj_nn j, fun {R p} hR hp hmp η ↦ ?_⟩
  have hunit : |subLaplacian (rescaledKoranyiCutoff 1 m) (dilation R⁻¹ η)| ≤
      (∑ j : Fin n, Cj j) * g (dilation R⁻¹ η) ^ (m - 2) := by
    rw [subLaplacian_def, show rescaledKoranyiCutoff 1 m = fun w ↦ g w ^ m by
      ext w; simp [rescaledKoranyiCutoff, g]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hCj j _).trans_eq (Finset.sum_mul _ _ _).symm)
  have hg_arg : g (dilation R⁻¹ η) ^ (m - 2) ≤ (rescaledKoranyiCutoff R m η) ^ (1 / p) := by
    have heq_a : g (dilation R⁻¹ η) = smoothCutoff1D (koranyiQuartic η / R ^ 4) := by
      have hR4 : R ^ 4 ≠ 0 := (pow_pos hR 4).ne'
      simp only [g, koranyiQuartic_dilation (inv_pos.mpr hR).le η, inv_pow]
      congr 1; field_simp [hR4]
    have hm3 : 3 ≤ m := by
      by_contra h
      have : m = 2 := by omega
      subst this; push_cast at hmp; linarith
    rw [heq_a, rescaledKoranyiCutoff]
    refine pow_le_rpow_one_div_pow (smoothCutoff1D_nonneg _) (smoothCutoff1D_le_one _)
      (by omega) hp ?_
    rw [div_le_iff₀ (zero_lt_one.trans hp), Nat.cast_sub hm]; push_cast; linarith
  rw [subLaplacian_rescaledKoranyiCutoff hR m η, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  calc R ^ (-2 : ℝ) * |subLaplacian (rescaledKoranyiCutoff 1 m) (dilation R⁻¹ η)|
      ≤ R ^ (-2 : ℝ) * ((∑ j : Fin n, Cj j) * (rescaledKoranyiCutoff R m η) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (hunit.trans
          (mul_le_mul_of_nonneg_left hg_arg (Finset.sum_nonneg fun j _ ↦ hCj_nn j)))
          (Real.rpow_nonneg hR.le _)
    _ = (∑ j : Fin n, Cj j) * R ^ (-2 : ℝ) * (rescaledKoranyiCutoff R m η) ^ (1 / p) := by ring

/-- Space-time rescaled cutoff test function
$\psi_{T, R, \ell, m}(t, \eta) := (1 - t / T)^\ell \phi_R(\eta)$. -/
noncomputable def rescaledSpaceTimeCutoff {n : ℕ} (T R : ℝ) (ℓ m : ℕ)
    (t : ℝ) (η : HeisenbergGroupN n) : ℝ :=
  (1 - t / T) ^ ℓ * rescaledKoranyiCutoff R m η

/-- Definitional unfolding of `rescaledSpaceTimeCutoff`. -/
theorem rescaledSpaceTimeCutoff_def {n : ℕ} (T R : ℝ) (ℓ m : ℕ) :
    rescaledSpaceTimeCutoff (n := n) T R ℓ m =
      fun t η ↦ (1 - t / T) ^ ℓ * rescaledKoranyiCutoff R m η := by
  unfold rescaledSpaceTimeCutoff; rfl

/-- Pointwise evaluation of `rescaledSpaceTimeCutoff`. -/
@[simp, grind =]
theorem rescaledSpaceTimeCutoff_apply {n : ℕ} (T R : ℝ) (ℓ m : ℕ)
    (t : ℝ) (η : HeisenbergGroupN n) :
    rescaledSpaceTimeCutoff T R ℓ m t η =
      (1 - t / T) ^ ℓ * rescaledKoranyiCutoff R m η := by
  unfold rescaledSpaceTimeCutoff; rfl

/-- Nonnegativity of `rescaledSpaceTimeCutoff T R ℓ m t η` for $t \in [0, T]$. -/
theorem rescaledSpaceTimeCutoff_nonneg {n : ℕ} {T R : ℝ} (hT : 0 < T) (ℓ m : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (η : HeisenbergGroupN n) :
    0 ≤ rescaledSpaceTimeCutoff T R ℓ m t η :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr ht.2)) ℓ)
    (rescaledKoranyiCutoff_nonneg R m η)

/-- At $t = 0$ and $|\eta|_{\mathbf{H}_n} \le R$, `rescaledSpaceTimeCutoff T R ℓ m 0 η = 1`. -/
theorem rescaledSpaceTimeCutoff_eq_one_at_zero {n : ℕ} {T R : ℝ} (hR : 0 < R) (ℓ m : ℕ)
    {η : HeisenbergGroupN n} (hη : koranyiNorm η ≤ R) :
    rescaledSpaceTimeCutoff T R ℓ m 0 η = 1 := by
  simp [rescaledSpaceTimeCutoff_apply, rescaledKoranyiCutoff_eq_one hR hη]

/-- `rescaledSpaceTimeCutoff T R ℓ m` is an admissible space-time test function on $[0, T]$
for $T, R > 0$ and $\ell, m \ge 1$. -/
theorem isSpaceTimeTestFunOn_rescaledSpaceTimeCutoff {n : ℕ} {T R : ℝ} (hT : 0 < T)
    (hR : 0 < R) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    IsSpaceTimeTestFunOn T (rescaledSpaceTimeCutoff (n := n) T R ℓ m) := by
  refine ⟨?_, ⟨(2 : ℝ) ^ (1 / 4 : ℝ) * R, by positivity, fun t _ η hη ↦ ?_⟩, fun η ↦ ?_⟩
  · exact (((contDiff_const.sub (contDiff_fst.div_const T)).pow ℓ).mul
      ((contDiff_rescaledKoranyiCutoff (n := n) R m).comp contDiff_snd)).of_le (by norm_num)
  · simp [rescaledSpaceTimeCutoff_apply, rescaledKoranyiCutoff_eq_zero hR hm hη.le]
  · simp [rescaledSpaceTimeCutoff_apply, div_self hT.ne', zero_pow (by omega : ℓ ≠ 0)]

/-- Power-absorption estimate for polynomial cutoff weights $(1 - t / T)^k \varphi$. -/
theorem rpow_cutoff_weight_le {T α p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {k : ℕ} (hk : 1 ≤ k) (_hα : 0 ≤ α) (hkp : α / p ≤ (k : ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    (1 - t / T) ^ k * φ ≤ ((1 - t / T) ^ α * φ) ^ (1 / p) := by
  set b : ℝ := 1 - t / T
  have hb0 : 0 ≤ b := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
  have hb1 : b ≤ 1 := sub_le_self 1 (div_nonneg ht.1 hT.le)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb_le : b ^ k ≤ (b ^ α) ^ (1 / p) := by
    rcases hb0.eq_or_lt with hb0_eq | hb_pos
    · rw [← hb0_eq, zero_pow (by omega)]; exact Real.rpow_nonneg (Real.rpow_nonneg le_rfl _) _
    · calc b ^ k = b ^ (k : ℝ) := (Real.rpow_natCast b k).symm
        _ ≤ b ^ (α / p) := Real.rpow_le_rpow_of_exponent_ge hb_pos hb1 hkp
        _ = (b ^ α) ^ (1 / p) := by rw [← Real.rpow_mul hb0, div_eq_mul_one_div]
  have hφ_le : φ ≤ φ ^ (1 / p) := by
    simpa using pow_le_rpow_one_div_pow (m := 1) (k := 1) hφ0 hφ1 le_rfl hp
      (by rw [Nat.cast_one, one_div_le hp0 zero_lt_one]; linarith)
  exact (mul_le_mul hb_le hφ_le hφ0 (Real.rpow_nonneg (Real.rpow_nonneg hb0 _) _)).trans_eq
    (Real.mul_rpow (Real.rpow_nonneg hb0 α) hφ0).symm

/-- Time-derivative power-absorption bound for `rescaledSpaceTimeCutoff`. -/
theorem abs_deriv_rescaledSpaceTimeCutoff_le {n : ℕ} {T R : ℝ} (hT : 0 < T)
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp : 1 < p) (hℓp : p ≤ (ℓ : ℝ) * (p - 1))
    {t : ℝ} (ht : t ∈ Icc 0 T) (η : HeisenbergGroupN n) :
    |deriv (fun s ↦ rescaledSpaceTimeCutoff T R ℓ m s η) t| ≤
      (ℓ : ℝ) * T⁻¹ * (rescaledSpaceTimeCutoff T R ℓ m t η) ^ (1 / p) := by
  simp_rw [rescaledSpaceTimeCutoff_apply]
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const T⁻¹).const_sub (1 : ℝ)
  have hd := ((h1.pow ℓ).mul_const (rescaledKoranyiCutoff R m η)).deriv
  dsimp only [Pi.pow_apply] at hd
  rw [hd, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg ℓ),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr ht.2)) _),
    abs_of_nonneg (inv_nonneg.mpr hT.le), abs_of_nonneg (rescaledKoranyiCutoff_nonneg R m η)]
  have hkp : (ℓ : ℝ) / p ≤ ((ℓ - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (zero_lt_one.trans hp), Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; linarith
  calc (ℓ : ℝ) * (1 - t / T) ^ (ℓ - 1) * T⁻¹ * rescaledKoranyiCutoff R m η
      = (ℓ : ℝ) * T⁻¹ * ((1 - t / T) ^ (ℓ - 1) * rescaledKoranyiCutoff R m η) := by ring
    _ ≤ (ℓ : ℝ) * T⁻¹ * ((1 - t / T) ^ (ℓ : ℝ) * rescaledKoranyiCutoff R m η) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left (rpow_cutoff_weight_le hT hp (by omega)
          (Nat.cast_nonneg ℓ) hkp ht _ (rescaledKoranyiCutoff_nonneg R m η)
          (rescaledKoranyiCutoff_le_one R m η)) (by positivity)
    _ = (ℓ : ℝ) * T⁻¹ * ((1 - t / T) ^ ℓ * rescaledKoranyiCutoff R m η) ^ (1 / p) := by
        simp [Real.rpow_natCast]

/-- Spatial sub-Laplacian factorization of `rescaledSpaceTimeCutoff`. -/
theorem subLaplacian_rescaledSpaceTimeCutoff {n : ℕ} (T R : ℝ) (ℓ m : ℕ)
    (t : ℝ) (η : HeisenbergGroupN n) :
    subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η =
      (1 - t / T) ^ ℓ * subLaplacian (rescaledKoranyiCutoff R m) η := by
  set c : ℝ := (1 - t / T) ^ ℓ
  have hφ2 : ContDiff ℝ 2 ((rescaledKoranyiCutoff R m) ∘ equivProd.symm) :=
    (contDiff_rescaledKoranyiCutoff (n := n) R m).of_le (by norm_num)
  have hX1 : ∀ j : Fin n, leftFieldX j (rescaledSpaceTimeCutoff T R ℓ m t) =
      fun w ↦ c * leftFieldX j (rescaledKoranyiCutoff R m) w := fun j ↦ by
    ext w; rw [leftFieldX_def]; simp_rw [rescaledSpaceTimeCutoff_apply]
    exact ((hasDerivAt_leftFieldX j (hφ2.of_le one_le_two) w).const_mul c).deriv
  have hY1 : ∀ j : Fin n, leftFieldY j (rescaledSpaceTimeCutoff T R ℓ m t) =
      fun w ↦ c * leftFieldY j (rescaledKoranyiCutoff R m) w := fun j ↦ by
    ext w; rw [leftFieldY_def]; simp_rw [rescaledSpaceTimeCutoff_apply]
    exact ((hasDerivAt_leftFieldY j (hφ2.of_le one_le_two) w).const_mul c).deriv
  rw [subLaplacian_def, subLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX1 j, hY1 j, leftFieldX_def, leftFieldY_def,
    ((hasDerivAt_leftFieldX j (contDiff_leftFieldX_cap1 j hφ2) η).const_mul c).deriv,
    ((hasDerivAt_leftFieldY j (contDiff_leftFieldY_cap1 j hφ2) η).const_mul c).deriv]; ring

/-- Sub-Laplacian power-absorption bound for `rescaledSpaceTimeCutoff`. -/
theorem abs_subLaplacian_rescaledSpaceTimeCutoff_le {n : ℕ} {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T R p : ℝ} (ℓ : ℕ), 0 < T → 0 < R → 1 < p →
      2 * p ≤ (m : ℝ) * (p - 1) → ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
        |subLaplacian (rescaledSpaceTimeCutoff T R ℓ m t) η| ≤
          C * R ^ (-2 : ℝ) * (rescaledSpaceTimeCutoff T R ℓ m t η) ^ (1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := abs_subLaplacian_rescaledKoranyiCutoff_le (n := n) hm
  refine ⟨C, hC_nn, fun {T R p} ℓ hT hR hp hmp t ht η ↦ ?_⟩
  set c : ℝ := (1 - t / T) ^ ℓ
  have hc0 : 0 ≤ c := pow_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr ht.2)) ℓ
  have hc1 : c ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ((div_le_one hT).mpr ht.2))
    (sub_le_self 1 (div_nonneg ht.1 hT.le))
  have hc_pow : c ≤ c ^ (1 / p) := by
    simpa using pow_le_rpow_one_div_pow (m := 1) (k := 1) hc0 hc1 le_rfl hp
      (by rw [Nat.cast_one, one_div_le (zero_lt_one.trans hp) zero_lt_one]; linarith)
  rw [subLaplacian_rescaledSpaceTimeCutoff, abs_mul, abs_of_nonneg hc0]
  calc c * |subLaplacian (rescaledKoranyiCutoff R m) η|
      ≤ c ^ (1 / p) * (C * R ^ (-2 : ℝ) * (rescaledKoranyiCutoff R m η) ^ (1 / p)) :=
        mul_le_mul hc_pow (hC hR hp hmp η) (abs_nonneg _) (Real.rpow_nonneg hc0 _)
    _ = C * R ^ (-2 : ℝ) * (rescaledSpaceTimeCutoff T R ℓ m t η) ^ (1 / p) := by
        dsimp [c]; rw [rescaledSpaceTimeCutoff_apply,
          Real.mul_rpow hc0 (rescaledKoranyiCutoff_nonneg R m η)]; ring

end RescaledCutoffs


end Papers.arxiv_2507_16411
