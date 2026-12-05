module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20902.UniversalOracle
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Non-Hölder Curvature Example and Quadratic Form Spectral Bounds

Formalizes two central concrete examples from Nesterov's paper:
1. `ex-Cons` (`SelfGMArXiv.tex:206–215`): $f(x) = \frac{1}{2} x^2 + \frac{2}{3} |x|^{3/2}$ is the
   sum of a $C^{1,1}(\mathbb{R})$ function and a $C^{1,1/2}(\mathbb{R})$ function that lies
   outside $\bigcup_{\nu \in [0,1]} C^{1,\nu}(\mathbb{R})$, yet satisfies `HasGlobalCurvatureDom`.
2. `ex-Quad` (`SelfGMArXiv.tex:569–588`): for a self-adjoint linear operator $T$ (and symmetric
   real matrix $A = A^T$), $f(x) = \frac{1}{2} \langle T x, x \rangle$ satisfies
   $\hat{\mu}_f(r) = \frac{1}{2} L r^2$, $\hat{\sigma}_f(r) = \frac{1}{4} L r^2$,
   $\delta_f^+(r) = 0$, and $L_f(r) = L$ with $L = \max\{\lambda_{\max}(A), -\lambda_{\min}(A)\}$.

## Main declarations

- **Non-Hölder sum example (`ex-Cons`)**:
  `Papers.«arxiv-2509.20902».exConsLeft`, `Papers.«arxiv-2509.20902».exConsRight`,
  `Papers.«arxiv-2509.20902».exConsRightDeriv`, `Papers.«arxiv-2509.20902».exConsObj`,
  `Papers.«arxiv-2509.20902».exConsLeft_def`, `Papers.«arxiv-2509.20902».exConsRight_def`,
  `Papers.«arxiv-2509.20902».exConsRightDeriv_def`, `Papers.«arxiv-2509.20902».exConsObj_def`,
  `Papers.«arxiv-2509.20902».hasHolderGradOn_exConsLeft`,
  `Papers.«arxiv-2509.20902».hasDerivAt_exConsRight`,
  `Papers.«arxiv-2509.20902».hasHolderGradOn_exConsRight`,
  `Papers.«arxiv-2509.20902».not_holderGrad_exConsObj`,
  `Papers.«arxiv-2509.20902».convexOn_exConsObj`,
  `Papers.«arxiv-2509.20902».hasGlobalCurvatureDom_exConsRight`,
  `Papers.«arxiv-2509.20902».hasGlobalCurvatureDom_exConsObj`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_exConsObj_one_pos`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_exConsRight_one_pos`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_exConsRight_smul`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_exConsRight_smul`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_exConsRight_one_pos`.
- **Self-adjoint quadratic forms and matrices (`ex-Quad`)**:
  `Papers.«arxiv-2509.20902».quadForm_secant_identity`,
  `Papers.«arxiv-2509.20902».hasFDerivAt_quadForm`,
  `Papers.«arxiv-2509.20902».hasGlobalCurvatureDom_quadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_quadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_quadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureDelta_quadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureScale_quadForm`,
  `Papers.«arxiv-2509.20902».abs_bregmanDivergence_quadForm_le`,
  `Papers.«arxiv-2509.20902».opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues`,
  `Papers.«arxiv-2509.20902».opNorm_matrix_eq_iSup_abs_eigenvalues`,
  `Papers.«arxiv-2509.20902».iSup_abs_eigenvalues_eq_max`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_matrixQuadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_matrixQuadForm_max`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_matrixQuadForm_max`,
  `Papers.«arxiv-2509.20902».globalCurvatureDelta_matrixQuadForm`,
  `Papers.«arxiv-2509.20902».globalCurvatureScale_matrixQuadForm_max`,
  `Papers.«arxiv-2509.20902».abs_bregmanDivergence_matrixQuadForm_le`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 1 (`lines 206–215`): `\label{ex-Cons}`.
- Section 2 (`\label{sc-Mod}`, lines 569–588): `\label{ex-Quad}`.
-/

public section

noncomputable section

open Filter MeasureTheory Optimization Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2509_20902

/-! ### Example `ex-Cons`: sum outside every Hölder gradient class `C^{1,ν}(ℝ)` -/

section ExCons

/-- First term $f_1(x) = \frac{1}{2} x^2$ in Nesterov's non-Hölder sum example. -/
def exConsLeft (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

/-- Second term $f_2(x) = \frac{2}{3} |x|^{3/2}$ in Nesterov's non-Hölder sum example. -/
def exConsRight (x : ℝ) : ℝ := (2 / 3 : ℝ) * |x| ^ (3 / 2 : ℝ)

/-- Derivative $\mathrm{sgn}(x) |x|^{1/2}$ of `exConsRight`. -/
def exConsRightDeriv (x : ℝ) : ℝ := if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

/-- Composite example $f(x) = \frac{1}{2} x^2 + \frac{2}{3} |x|^{3/2}$. -/
def exConsObj (x : ℝ) : ℝ := exConsLeft x + exConsRight x

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».exConsLeft`. -/
theorem exConsLeft_def (x : ℝ) : exConsLeft x = (1 / 2 : ℝ) * x ^ 2 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».exConsRight`. -/
theorem exConsRight_def (x : ℝ) : exConsRight x = (2 / 3 : ℝ) * |x| ^ (3 / 2 : ℝ) := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».exConsRightDeriv`. -/
theorem exConsRightDeriv_def (x : ℝ) :
    exConsRightDeriv x = if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x) := by
  rfl

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».exConsObj`. -/
theorem exConsObj_def (x : ℝ) : exConsObj x = exConsLeft x + exConsRight x := by rfl

@[simp, grind =]
theorem exConsLeft_apply (x : ℝ) : exConsLeft x = (1 / 2 : ℝ) * x ^ 2 := by rfl

@[simp, grind =]
theorem exConsRight_apply (x : ℝ) : exConsRight x = (2 / 3 : ℝ) * |x| ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem exConsObj_apply (x : ℝ) :
    exConsObj x = (1 / 2 : ℝ) * x ^ 2 + (2 / 3 : ℝ) * |x| ^ (3 / 2 : ℝ) := by
  rfl

private lemma exConsRightDeriv_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exConsRightDeriv x = Real.sqrt x := by
  rw [exConsRightDeriv_def]; split_ifs; rfl

private lemma exConsRightDeriv_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    exConsRightDeriv x = -Real.sqrt (-x) := by
  rw [exConsRightDeriv_def]; split_ifs with h
  · have hx0 : x = 0 := le_antisymm hx h; subst hx0; simp
  · rfl

private lemma hasDerivAt_exConsLeft (x : ℝ) : HasDerivAt exConsLeft x x :=
  ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)

/-- `exConsLeft` is globally `1`-smooth (`HasHolderGradOn 1 1 exConsLeft id univ`). -/
theorem hasHolderGradOn_exConsLeft : HasHolderGradOn 1 1 exConsLeft id univ := by
  refine ⟨zero_le_one, le_rfl, zero_le_one, fun x _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩
  exact (hasDerivAt_exConsLeft x).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])

/-- Everywhere differentiability of `exConsRight` with derivative `exConsRightDeriv`. -/
theorem hasDerivAt_exConsRight (x : ℝ) : HasDerivAt exConsRight (exConsRightDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hneg := ((Real.hasDerivAt_rpow_const (x := -x) (p := (3 / 2 : ℝ))
      (Or.inl (neg_pos.2 hx).ne')).comp x (hasDerivAt_neg x)).const_mul (2 / 3 : ℝ)
    rw [exConsRightDeriv_of_nonpos hx.le]
    exact (hneg.congr_deriv (by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with t ht; simp [abs_of_neg ht])
  · subst hx
    rw [exConsRightDeriv_of_nonneg le_rfl, Real.sqrt_zero, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |t|) 0).tendsto).mono_left
        nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [exConsRight_apply, zero_add, abs_zero, Real.zero_rpow
      (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show |t| ^ (3 / 2 : ℝ) = |t| * Real.sqrt |t| by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (abs_nonneg t) (by norm_num)]; ring_nf,
      abs_abs, abs_of_nonneg (Real.sqrt_nonneg |t|)]
    have heq : |t|⁻¹ * (2 / 3 * (|t| * Real.sqrt |t|)) = 2 / 3 * Real.sqrt |t| := by
      calc |t|⁻¹ * (2 / 3 * (|t| * Real.sqrt |t|)) = 2 / 3 * Real.sqrt |t| * (|t|⁻¹ * |t|) := by
            ring
        _ = 2 / 3 * Real.sqrt |t| := by rw [inv_mul_cancel₀ (abs_ne_zero.2 ht), mul_one]
    exact heq.le
  · have hpos := (Real.hasDerivAt_rpow_const (x := x) (p := (3 / 2 : ℝ))
      (Or.inl hx.ne')).const_mul (2 / 3 : ℝ)
    rw [exConsRightDeriv_of_nonneg hx.le]
    exact (hpos.congr_deriv (by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; simp [abs_of_pos ht])

private lemma sqrt_sub_sqrt_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [show (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 by ring,
      abs_sub_comm]; exact this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.2 hba)]
  have hprod : b ≤ Real.sqrt a * Real.sqrt b :=
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma abs_exConsRightDeriv_sub_le (x y : ℝ) :
    |exConsRightDeriv x - exConsRightDeriv y| ≤ Real.sqrt 2 * |x - y| ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two,
    ← Real.sqrt_sq (abs_nonneg (exConsRightDeriv x - exConsRightDeriv y))]
  refine Real.sqrt_le_sqrt ?_; rw [sq_abs]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [exConsRightDeriv_of_nonneg hx, exConsRightDeriv_of_nonneg hy]
    exact (sqrt_sub_sqrt_sq_le hx hy).trans (by linarith [abs_nonneg (x - y)])
  · rw [exConsRightDeriv_of_nonneg hx, exConsRightDeriv_of_nonpos hy, abs_of_nonneg (by linarith)]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (neg_nonneg.2 hy),
      sq_nonneg (Real.sqrt x - Real.sqrt (-y))]
  · rw [exConsRightDeriv_of_nonpos hx, exConsRightDeriv_of_nonneg hy, abs_of_nonpos (by linarith)]
    nlinarith [Real.sq_sqrt (neg_nonneg.2 hx), Real.sq_sqrt hy,
      sq_nonneg (Real.sqrt (-x) - Real.sqrt y)]
  · rw [exConsRightDeriv_of_nonpos hx, exConsRightDeriv_of_nonpos hy,
      show (-Real.sqrt (-x) - -Real.sqrt (-y)) ^ 2 = (Real.sqrt (-x) - Real.sqrt (-y)) ^ 2 by ring]
    have h := sqrt_sub_sqrt_sq_le (neg_nonneg.2 hx) (neg_nonneg.2 hy)
    rw [show -x - -y = -(x - y) by ring, abs_neg] at h; linarith [abs_nonneg (x - y)]

/-- `exConsRight` has `(1 / 2)`-Hölder continuous derivative with constant `√2`. -/
theorem hasHolderGradOn_exConsRight :
    HasHolderGradOn (1 / 2) (Real.sqrt 2) exConsRight exConsRightDeriv univ := by
  refine ⟨by norm_num, by norm_num, Real.sqrt_nonneg 2, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · exact (hasDerivAt_exConsRight x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  · simpa [Real.norm_eq_abs] using abs_exConsRightDeriv_sub_le y x

private lemma hasDerivAt_exConsObj (x : ℝ) : HasDerivAt exConsObj (x + exConsRightDeriv x) x :=
  (hasDerivAt_exConsLeft x).add (hasDerivAt_exConsRight x)

/-- `exConsObj` does not belong to any Hölder gradient class `C^{1, ν}(ℝ)` (`ex-Cons`). -/
theorem not_holderGrad_exConsObj :
    ∀ ν ∈ Icc (0 : ℝ) 1, ∀ L ≥ 0,
      ∃ x y : ℝ, L * |x - y| ^ ν < |deriv exConsObj x - deriv exConsObj y| := by
  intro ν hν L hL
  have h0 : deriv exConsObj 0 = 0 := by
    simpa [exConsRightDeriv_def] using (hasDerivAt_exConsObj 0).deriv
  have hpos_d : ∀ h : ℝ, 0 < h → deriv exConsObj h = h + Real.sqrt h := fun h hh ↦ by
    simpa [exConsRightDeriv_def, hh.le] using (hasDerivAt_exConsObj h).deriv
  rcases hν.2.eq_or_lt with rfl | hν_lt
  · set h : ℝ := 1 / (L + 1) ^ 2; have hL1 : 0 < L + 1 := by linarith
    refine ⟨h, 0, ?_⟩
    rw [sub_zero, abs_of_pos (by positivity), Real.rpow_one, h0, sub_zero,
      hpos_d h (by positivity), abs_of_pos (by positivity)]
    have hsqrt : Real.sqrt h = 1 / (L + 1) := by
      dsimp only [h]; rw [one_div, Real.sqrt_inv, Real.sqrt_sq hL1.le, one_div]
    have h1 : L / (L + 1) ^ 2 < (L + 1) / (L + 1) ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hL1)
    have h2 : (L + 1) / (L + 1) ^ 2 = 1 / (L + 1) := by field_simp [hL1.ne']
    have hL_lt : L * h < Real.sqrt h := by
      rw [hsqrt]; dsimp only [h]
      linarith [show L * (1 / (L + 1) ^ 2) = L / (L + 1) ^ 2 by ring]
    linarith [show (0 : ℝ) ≤ h from by positivity]
  · have h1mν : 0 < 1 - ν := sub_pos.2 hν_lt
    set h : ℝ := (L + 1) ^ (1 / (1 - ν)) + 1; have hL1 : 0 < L + 1 := by linarith
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    refine ⟨h, 0, ?_⟩
    rw [sub_zero, abs_of_pos hh_pos, h0, sub_zero, hpos_d h hh_pos, abs_of_pos (by positivity)]
    have hpow : L + 1 < h ^ (1 - ν) := by
      have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hL1.le _)
        (by dsimp only [h]; linarith : (L + 1) ^ (1 / (1 - ν)) < h) h1mν
      rwa [← Real.rpow_mul hL1.le, one_div_mul_cancel h1mν.ne', Real.rpow_one] at h3
    have hmul : L * h ^ ν < h := by
      have hmul' := mul_lt_mul_of_pos_right (by linarith : L < h ^ (1 - ν))
        (Real.rpow_pos_of_pos hh_pos ν)
      rwa [← Real.rpow_add hh_pos, sub_add_cancel, Real.rpow_one] at hmul'
    linarith [Real.sqrt_nonneg h]

/-- Convexity of `exConsObj` on `ℝ`. -/
theorem convexOn_exConsObj : ConvexOn ℝ univ exConsObj := by
  have hcont : Continuous exConsObj := by
    rw [show exConsObj = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + (2 / 3 : ℝ) * |x| ^ (3 / 2 : ℝ) by
      ext x; exact exConsObj_apply x]; fun_prop
  have hmono : Monotone (deriv exConsObj) := by
    rw [show deriv exConsObj = fun x : ℝ ↦ x + exConsRightDeriv x from
      funext fun x ↦ (hasDerivAt_exConsObj x).deriv]
    intro x y hle
    have hright : exConsRightDeriv x ≤ exConsRightDeriv y := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [exConsRightDeriv_of_nonneg hx, exConsRightDeriv_of_nonneg hy]
        exact Real.sqrt_le_sqrt hle
      · obtain ⟨rfl, rfl⟩ := show x = 0 ∧ y = 0 from ⟨by linarith, by linarith⟩; exact le_rfl
      · rw [exConsRightDeriv_of_nonpos hx, exConsRightDeriv_of_nonneg hy]
        linarith [Real.sqrt_nonneg (-x), Real.sqrt_nonneg y]
      · rw [exConsRightDeriv_of_nonpos hx, exConsRightDeriv_of_nonpos hy]
        exact neg_le_neg (Real.sqrt_le_sqrt (neg_le_neg hle))
    linarith
  exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ hcont.continuousOn
    (fun x _ ↦ (hasDerivAt_exConsObj x).differentiableAt.differentiableWithinAt)

private lemma hasGlobalCurvatureDom_of_holderGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν M : ℝ} {f : E → ℝ} {g : E → E} {D : Set E}
    (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty) (h : HasHolderGradOn ν M f g D)
    (hreg : 0 < ν ∨ M = 0) : HasGlobalCurvatureDom f D := by
  refine hasGlobalCurvatureDom_of_holderGrad hD_conv hD_ne
    (fun x hx ↦ (h.hasFDerivAt hx).hasFDerivWithinAt) h.nu_nonneg h.nonneg
    (fun x hx y hy ↦ ?_) hreg
  rw [← map_sub, innerSL_apply_norm]; simpa [norm_sub_rev] using h.norm_sub_le hy hx

/-- `HasGlobalCurvatureDom exConsRight univ`. -/
theorem hasGlobalCurvatureDom_exConsRight : HasGlobalCurvatureDom exConsRight univ :=
  hasGlobalCurvatureDom_of_holderGradOn convex_univ univ_nonempty
    hasHolderGradOn_exConsRight (Or.inl (by norm_num))

/-- `HasGlobalCurvatureDom exConsObj univ`. -/
theorem hasGlobalCurvatureDom_exConsObj : HasGlobalCurvatureDom exConsObj univ := by
  have h1 := hasGlobalCurvatureDom_of_holderGradOn convex_univ univ_nonempty
    hasHolderGradOn_exConsLeft (Or.inl zero_lt_one)
  rw [show exConsObj = exConsLeft + exConsRight from rfl]
  exact hasGlobalCurvatureDom_add h1 hasGlobalCurvatureDom_exConsRight

/-- Non-affineness of `exConsObj`: `0 < globalCurvatureBound exConsObj univ 1`. -/
theorem globalCurvatureBound_exConsObj_one_pos : 0 < globalCurvatureBound exConsObj univ 1 := by
  have hle := le_globalCurvatureBound (hasGlobalCurvatureDom_exConsObj.bddAbove_univ 1)
    (mem_univ (1 / 2 : ℝ)) (mem_univ (-1 / 2 : ℝ))
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) (by norm_num)
  have hp : 0 < exConsObj (1 / 2 : ℝ) := by rw [exConsObj_apply]; positivity
  have hm : 0 < exConsObj (-1 / 2 : ℝ) := by rw [exConsObj_apply]; positivity
  have hq : 0 < |(1 / 2 : ℝ) * exConsObj (1 / 2) + (1 - 1 / 2 : ℝ) * exConsObj (-1 / 2) -
      exConsObj ((1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) • (-1 / 2 : ℝ))| /
      ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
    rw [show (1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) • (-1 / 2 : ℝ) = 0 by norm_num,
      show exConsObj 0 = 0 by simp [Real.zero_rpow], sub_zero, abs_of_pos (by linarith)]
    positivity
  exact hq.trans_le hle

/-- Non-affineness of `exConsRight`: `0 < globalCurvatureBound exConsRight univ 1`. -/
theorem globalCurvatureBound_exConsRight_one_pos :
    0 < globalCurvatureBound exConsRight univ 1 := by
  have hle := le_globalCurvatureBound (hasGlobalCurvatureDom_exConsRight.bddAbove_univ 1)
    (mem_univ (1 / 2 : ℝ)) (mem_univ (-1 / 2 : ℝ))
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) (by norm_num)
  have hp : 0 < exConsRight (1 / 2 : ℝ) := by rw [exConsRight_apply]; positivity
  have hm : 0 < exConsRight (-1 / 2 : ℝ) := by rw [exConsRight_apply]; positivity
  have hq : 0 < |(1 / 2 : ℝ) * exConsRight (1 / 2) + (1 - 1 / 2 : ℝ) * exConsRight (-1 / 2) -
      exConsRight ((1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) • (-1 / 2 : ℝ))| /
      ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
    rw [show (1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 - 1 / 2 : ℝ) • (-1 / 2 : ℝ) = 0 by norm_num,
      show exConsRight 0 = 0 by simp [Real.zero_rpow], sub_zero, abs_of_pos (by linarith)]
    positivity
  exact hq.trans_le hle

/-- Positive `(3 / 2)`-homogeneity of the Global Curvature Bound of `exConsRight`. -/
theorem globalCurvatureBound_exConsRight_smul {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    globalCurvatureBound exConsRight univ (c * t) =
      c ^ (3 / 2 : ℝ) * globalCurvatureBound exConsRight univ t := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hscale : (fun x : ℝ ↦ exConsRight (c * x)) = fun x : ℝ ↦ c ^ (3 / 2 : ℝ) * exConsRight x :=
      funext fun x ↦ by
        rw [exConsRight_apply, exConsRight_apply, abs_mul, abs_of_nonneg hc_pos.le,
          Real.mul_rpow hc_pos.le (abs_nonneg x)]; ring
    have hset : globalCurvatureSet exConsRight univ (c * t) =
        globalCurvatureSet (fun x : ℝ ↦ exConsRight (c * x)) univ t := by
      ext d; constructor
      · rintro ⟨x, _, y, _, α, hα, hxy, rfl⟩
        refine ⟨x / c, mem_univ _, y / c, mem_univ _, α, hα, ?_, ?_⟩
        · rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
          simpa [Real.norm_eq_abs, mul_comm c t] using hxy
        · simp only [smul_eq_mul, mul_div_cancel₀ _ hc_pos.ne']
          rw [show c * (α * (x / c) + (1 - α) * (y / c)) = α * x + (1 - α) * y by
            field_simp [hc_pos.ne']]
      · rintro ⟨x, _, y, _, α, hα, hxy, rfl⟩
        refine ⟨c * x, mem_univ _, c * y, mem_univ _, α, hα, ?_, ?_⟩
        · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_pos.le]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hxy) hc_pos.le
        · simp only [smul_eq_mul]
          rw [show c * (α * x + (1 - α) * y) = α * (c * x) + (1 - α) * (c * y) by ring]
    rw [globalCurvatureBound_def, hset, ← globalCurvatureBound_def, hscale,
      globalCurvatureBound_const_mul (Real.rpow_nonneg hc_pos.le _)]

/-- Positive `(3 / 2)`-homogeneity of the integrated curvature bound of `exConsRight`. -/
theorem globalCurvatureIntegral_exConsRight_smul {c r : ℝ} (hc : 0 ≤ c) :
    globalCurvatureIntegral exConsRight univ (c * r) =
      c ^ (3 / 2 : ℝ) * globalCurvatureIntegral exConsRight univ r := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [globalCurvatureIntegral_def, globalCurvatureIntegral_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ globalCurvatureBound exConsRight univ τ / τ) hc_pos.ne' (a := (0 : ℝ)) (b := r)
    rw [mul_zero] at hcomp
    have hscaled : ∫ τ in (0 : ℝ)..c * r, globalCurvatureBound exConsRight univ τ / τ =
        c * ∫ x in (0 : ℝ)..r, globalCurvatureBound exConsRight univ (c * x) / (c * x) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    have hcongr : ∫ x in (0 : ℝ)..r, globalCurvatureBound exConsRight univ (c * x) / (c * x) =
        ∫ x in (0 : ℝ)..r,
          (c ^ (3 / 2 : ℝ) / c) * (globalCurvatureBound exConsRight univ x / x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rcases le_or_gt 0 x with hx | hx
      · rw [globalCurvatureBound_exConsRight_smul hc_pos.le x]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · field_simp [hc_pos.ne', hx0]
      · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hx.le
        have h0_fn : ∀ t ≤ 0, globalCurvatureBound exConsRight univ t = 0 := fun t ht ↦
          le_antisymm ((globalCurvatureBound_mono
            (hasGlobalCurvatureDom_exConsRight.bddAbove_univ 0) ht).trans_eq
            (globalCurvatureBound_zero _ _)) (globalCurvatureBound_nonneg _ _ _)
        rw [h0_fn _ hcx, h0_fn _ hx.le]
        simp
    rw [hscaled, hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_div_cancel₀ _ hc_pos.ne']

/-- Positivity of `globalCurvatureIntegral exConsRight univ 1`. -/
theorem globalCurvatureIntegral_exConsRight_one_pos :
    0 < globalCurvatureIntegral exConsRight univ 1 := by
  have h1 := globalCurvatureBound_le_two_mul_globalCurvatureIntegral
    hasGlobalCurvatureDom_exConsRight
    (mem_curvatureDomain_univ_of_pos globalCurvatureBound_exConsRight_one_pos zero_le_one)
  linarith [globalCurvatureBound_exConsRight_one_pos]

end ExCons

/-! ### Example `ex-Quad`: self-adjoint quadratic forms and symmetric matrices -/

section ExQuad

section InnerProductSpaceQuad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact secant-midpoint identity for symmetric quadratic forms
$f(x) = \frac{1}{2} \langle T x, x \rangle$. -/
theorem quadForm_secant_identity {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (x y : H) (α : ℝ) :
    α * ((1 / 2 : ℝ) * ⟪T x, x⟫_ℝ) + (1 - α) * ((1 / 2 : ℝ) * ⟪T y, y⟫_ℝ) -
        (1 / 2 : ℝ) * ⟪T (α • x + (1 - α) • y), α • x + (1 - α) • y⟫_ℝ =
      (1 / 2 : ℝ) * (α * (1 - α)) * ⟪T (x - y), x - y⟫_ℝ := by
  have hsym : ⟪T x, y⟫_ℝ = ⟪T y, x⟫_ℝ := (hT x y).trans (real_inner_comm _ _)
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
  rw [hsym]; ring

/-- Fréchet derivative of $x \mapsto \frac{1}{2} \langle T x, x \rangle$ for symmetric `T`. -/
theorem hasFDerivAt_quadForm {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (x : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) (innerSL ℝ (T x)) x := by
  have h1 := ((T.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply, id_eq]
  have hsym : ⟪T v, x⟫_ℝ = ⟪T x, v⟫_ℝ := (hT v x).trans (real_inner_comm _ _)
  rw [hsym]; ring

/-- `HasGlobalCurvatureDom` for symmetric quadratic forms on `Set.univ`. -/
theorem hasGlobalCurvatureDom_quadForm {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) :
    HasGlobalCurvatureDom (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ := by
  refine hasGlobalCurvatureDom_of_holderGrad convex_univ univ_nonempty
    (fun z _ ↦ (hasFDerivAt_quadForm hT z).hasFDerivWithinAt) zero_le_one (norm_nonneg T)
    (fun x _ y _ ↦ ?_) (Or.inl zero_lt_one)
  rw [Real.rpow_one, ← map_sub, innerSL_apply_norm, ← map_sub]; exact T.le_opNorm (x - y)

private lemma opNorm_le_of_abs_inner_le {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    {s : ℝ} (hs : 0 ≤ s) (hbd : ∀ w : H, |⟪T w, w⟫_ℝ| ≤ s * ‖w‖ ^ 2) : ‖T‖ ≤ s := by
  refine T.opNorm_le_bound hs fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]; exact mul_nonneg hs (norm_nonneg u)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 fun h0 ↦ hTu (by simp [h0])
    have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.2 hTu
    let a : H := (‖u‖⁻¹) • u; let b : H := (‖T u‖⁻¹) • T u
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hb : ‖b‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hTu_pos.le), inv_mul_cancel₀ hTu_pos.ne']
    have hpol : 4 * ⟪T a, b⟫_ℝ = ⟪T (a + b), a + b⟫_ℝ - ⟪T (a - b), a - b⟫_ℝ := by
      have hsym : ⟪T b, a⟫_ℝ = ⟪T a, b⟫_ℝ := (hT b a).trans (real_inner_comm _ _)
      simp only [map_add, map_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right]; rw [hsym]; ring
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
      rw [parallelogram_law_with_norm ℝ a b, ha, hb]; norm_num
    have h4 : 4 * |⟪T a, b⟫_ℝ| ≤ 4 * s := by
      calc 4 * |⟪T a, b⟫_ℝ|
          = |4 * ⟪T a, b⟫_ℝ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |⟪T (a + b), a + b⟫_ℝ - ⟪T (a - b), a - b⟫_ℝ| := by rw [hpol]
        _ ≤ |⟪T (a + b), a + b⟫_ℝ| + |⟪T (a - b), a - b⟫_ℝ| := abs_sub _ _
        _ ≤ s * ‖a + b‖ ^ 2 + s * ‖a - b‖ ^ 2 := add_le_add (hbd (a + b)) (hbd (a - b))
        _ = 4 * s := by rw [← mul_add, hpar, mul_comm]
    have hab_le : ⟪T a, b⟫_ℝ ≤ s := (le_abs_self _).trans (by linarith)
    have hval : ⟪T a, b⟫_ℝ = ‖T u‖ / ‖u‖ := by
      dsimp only [a, b]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hu_pos.ne', hTu_pos.ne']
    rwa [hval, div_le_iff₀ hu_pos] at hab_le

private lemma globalCurvatureBound_quadForm_of_isSymmetric {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureBound (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r =
      (1 / 2 : ℝ) * ‖T‖ * r ^ 2 := by
  have hmem_le : ∀ d ∈ globalCurvatureSet (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r,
      d ≤ (1 / 2 : ℝ) * ‖T‖ * r ^ 2 := by
    rintro d ⟨x, _, y, _, α, hα, hxy, rfl⟩
    have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
    rw [quadForm_secant_identity hT x y α, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg hprod.le, mul_assoc, mul_comm (α * (1 - α)), ← mul_assoc, mul_div_assoc,
      div_self hprod.ne', mul_one]
    have hcs : |⟪T (x - y), x - y⟫_ℝ| ≤ ‖T‖ * ‖x - y‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (T.le_opNorm (x - y))
          (norm_nonneg (x - y)))
    nlinarith [norm_nonneg T, sq_le_sq' (by linarith [norm_nonneg (x - y)]) hxy]
  have hbdd : BddAbove (globalCurvatureSet (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r) :=
    ⟨(1 / 2 : ℝ) * ‖T‖ * r ^ 2, hmem_le⟩
  refine le_antisymm ?_ ?_
  · rw [globalCurvatureBound_def]; exact Real.sSup_le hmem_le (by positivity)
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · set M : ℝ := globalCurvatureBound (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r
    have hM_nn : 0 ≤ M := globalCurvatureBound_nonneg _ _ _
    have hquad_le : ∀ w : H, |⟪T w, w⟫_ℝ| ≤ (2 * M / r ^ 2) * ‖w‖ ^ 2 := fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw; let x₀ : H := (r / ‖w‖) • w
        have hx₀_norm : ‖x₀ - 0‖ ≤ r := by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hw_pos.le),
            div_mul_cancel₀ _ hw_pos.ne']
        have hmem := le_globalCurvatureBound hbdd (mem_univ x₀) (mem_univ (0 : H))
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) hx₀_norm
        rw [quadForm_secant_identity hT x₀ 0 (1 / 2), sub_zero, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 2 * (1 - 1 / 2))),
          show (1 / 2 * (1 / 2 * (1 - 1 / 2)) * |⟪T x₀, x₀⟫_ℝ|) / (1 / 2 * (1 - 1 / 2)) =
            (1 / 2 : ℝ) * |⟪T x₀, x₀⟫_ℝ| by ring] at hmem
        have hx₀_val : |⟪T x₀, x₀⟫_ℝ| = (r / ‖w‖) ^ 2 * |⟪T w, w⟫_ℝ| := by
          dsimp only [x₀]
          rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, abs_mul, abs_mul,
            abs_of_nonneg (div_nonneg hr_pos.le hw_pos.le)]; ring
        rw [hx₀_val] at hmem
        have h1 : |⟪T w, w⟫_ℝ| * r ^ 2 ≤ 2 * M * ‖w‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hmem (by positivity : 0 ≤ 2 * ‖w‖ ^ 2)
          have hlhs : (1 / 2 : ℝ) * ((r / ‖w‖) ^ 2 * |⟪T w, w⟫_ℝ|) * (2 * ‖w‖ ^ 2) =
              |⟪T w, w⟫_ℝ| * r ^ 2 := by field_simp [(sq_pos_of_pos hw_pos).ne']
          linarith
        rw [← le_div_iff₀ (sq_pos_of_pos hr_pos)] at h1; exact h1.trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_right (opNorm_le_of_abs_inner_le hT (by positivity) hquad_le)
      (sq_pos_of_pos hr_pos).le
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne'] at h1; linarith

/-- Global Curvature Bound of a self-adjoint quadratic form (`ex-Quad`). -/
theorem globalCurvatureBound_quadForm [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureBound (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r =
      (1 / 2 : ℝ) * ‖T‖ * r ^ 2 :=
  globalCurvatureBound_quadForm_of_isSymmetric hT.isSymmetric hr

/-- Integrated curvature characteristic of a self-adjoint quadratic form (`ex-Quad`). -/
theorem globalCurvatureIntegral_quadForm [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureIntegral (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r =
      (1 / 4 : ℝ) * ‖T‖ * r ^ 2 := by
  rw [globalCurvatureIntegral_def]
  have hcongr : ∫ τ in (0 : ℝ)..r,
      globalCurvatureBound (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ τ / τ =
      ∫ τ in (0 : ℝ)..r, ((1 / 2 : ℝ) * ‖T‖) * τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr] at hτ; rw [globalCurvatureBound_quadForm hT hτ.1]
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · field_simp [hτ0]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_id]; ring

/-- Vanishing inexactness offset for a self-adjoint quadratic form (`ex-Quad`). -/
theorem globalCurvatureDelta_quadForm [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureDelta (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r = 0 := by
  rw [globalCurvatureDelta_def, globalCurvatureIntegral_quadForm hT hr,
    globalCurvatureBound_quadForm hT hr]; ring

/-- Constant curvature Lipschitz scale `globalCurvatureScale f Set.univ r = ‖T‖` (`ex-Quad`). -/
theorem globalCurvatureScale_quadForm [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 < r) :
    globalCurvatureScale (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) univ r = ‖T‖ := by
  rw [globalCurvatureScale_def, globalCurvatureBound_quadForm hT hr.le]
  field_simp [(pow_ne_zero 2 hr.ne')]

/-- Exact quadratic Bregman bound for a self-adjoint quadratic form (`ex-Quad`). -/
theorem abs_bregmanDivergence_quadForm_le [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (x y : H) :
    |bregmanDivergence (fun z : H ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) y x| ≤
      (1 / 2 : ℝ) * ‖T‖ * ‖y - x‖ ^ 2 := by
  rw [(hasFDerivAt_quadForm hT.isSymmetric x).bregmanDivergence_eq y, innerSL_apply_apply]
  have hid : (1 / 2 : ℝ) * ⟪T y, y⟫_ℝ - (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ - ⟪T x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪T (y - x), y - x⟫_ℝ := by
    have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := (hT.isSymmetric y x).trans (real_inner_comm _ _)
    simp only [map_sub, inner_sub_left, inner_sub_right]; rw [hsym]; ring
  rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |⟪T (y - x), y - x⟫_ℝ| ≤ ‖T (y - x)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖y - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm (y - x)) (norm_nonneg _)
    _ = ‖T‖ * ‖y - x‖ ^ 2 := by ring

end InnerProductSpaceQuad

section MatrixQuad

variable {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]

omit [Nonempty ι] in
private lemma isSelfAdjoint_toEuclideanCLM {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) := by
  change star (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A
  rw [← map_star]; exact congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) hA

omit [Nonempty ι] in
private lemma matrixQuadForm_eq_inner {A : Matrix ι ι ℝ} :
    (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) =
      fun x : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x, x⟫_ℝ := by
  ext x; rw [real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- Operator norm of `Matrix.toEuclideanCLM A` equals `⨆ i, |hA.eigenvalues i|`. -/
theorem opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ = ⨆ i, |hA.eigenvalues i| := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A; let b := hA.eigenvectorBasis
  let M : ℝ := ⨆ i, |hA.eigenvalues i|
  have hM_nn : 0 ≤ M := le_ciSup_of_le (Finite.bddAbove_range _) (Classical.arbitrary ι)
    (abs_nonneg _)
  have hTb : ∀ j : ι, T (b j) = hA.eigenvalues j • b j := fun j ↦ by
    apply WithLp.ofLp_injective
    simpa [T, Matrix.ofLp_toEuclideanCLM] using hA.mulVec_eigenvectorBasis j
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound hM_nn fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))).1 ?_
    have hTx : T x = ∑ i, (hA.eigenvalues i * ⟪b i, x⟫_ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, hTb i, smul_comm, smul_smul, mul_comm]
    have hnorm_Tx : ‖T x‖ ^ 2 = ∑ i, (hA.eigenvalues i * ⟪b i, x⟫_ℝ) ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (T x)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hTx, inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, mul_boole,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    have hnorm_x : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_Tx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ⟪b i, x⟫_ℝ)
    rw [← sq_abs (hA.eigenvalues i)]
    exact sq_le_sq' (by linarith [abs_nonneg (hA.eigenvalues i)])
      (le_ciSup (Finite.bddAbove_range (fun j ↦ |hA.eigenvalues j|)) i)
  · refine ciSup_le fun i ↦ ?_; have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    calc |hA.eigenvalues i| = ‖T (b i)‖ := by
          rw [hTb i, norm_smul, Real.norm_eq_abs, hbi, mul_one]
      _ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm (b i)
      _ = ‖T‖ := by rw [hbi, mul_one]

open scoped Matrix.Norms.L2Operator in
/-- L2 operator norm of a real symmetric matrix `A` equals `⨆ i, |hA.eigenvalues i|` (`ex-Quad`). -/
theorem opNorm_matrix_eq_iSup_abs_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ‖A‖ = ⨆ i, |hA.eigenvalues i| := by
  rw [Matrix.cstar_norm_def, opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues hA]

/-- Equivalence `⨆ i, |hA.eigenvalues i| = max (⨆ i, hA.eigenvalues i) (-⨅ i, hA.eigenvalues i)`. -/
theorem iSup_abs_eigenvalues_eq_max {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (⨆ i, |hA.eigenvalues i|) = max (⨆ i, hA.eigenvalues i) (-(⨅ i, hA.eigenvalues i)) := by
  refine le_antisymm (ciSup_le fun i ↦ abs_le.2 ⟨?_, ?_⟩) (max_le (ciSup_le fun i ↦ ?_) ?_)
  · linarith [ciInf_le (Finite.bddBelow_range hA.eigenvalues) i,
      le_max_right (⨆ j, hA.eigenvalues j) (-(⨅ j, hA.eigenvalues j))]
  · exact (le_ciSup (Finite.bddAbove_range hA.eigenvalues) i).trans (le_max_left _ _)
  · exact (le_abs_self _).trans (le_ciSup (Finite.bddAbove_range (fun j ↦ |hA.eigenvalues j|)) i)
  · refine neg_le.1 (le_ciInf fun i ↦ ?_)
    linarith [neg_abs_le (hA.eigenvalues i),
      le_ciSup (Finite.bddAbove_range (fun j ↦ |hA.eigenvalues j|)) i]

/-- Global Curvature Bound of $x \mapsto \frac{1}{2} \langle x, A x \rangle$ on
`EuclideanSpace ℝ ι` (`ex-Quad`). -/
theorem globalCurvatureBound_matrixQuadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 ≤ r) :
    globalCurvatureBound
        (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) univ r =
      (1 / 2 : ℝ) * (⨆ i, |hA.eigenvalues i|) * r ^ 2 := by
  rw [matrixQuadForm_eq_inner, globalCurvatureBound_quadForm (isSelfAdjoint_toEuclideanCLM hA) hr,
    opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues hA]

/-- Explicit `max {λ_max(A), -λ_min(A)}` Global Curvature Bound for a symmetric matrix quadratic
form (`ex-Quad`). -/
theorem globalCurvatureBound_matrixQuadForm_max {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 ≤ r) :
    globalCurvatureBound
        (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) univ r =
      (1 / 2 : ℝ) * max (⨆ i, hA.eigenvalues i) (-(⨅ i, hA.eigenvalues i)) * r ^ 2 := by
  rw [globalCurvatureBound_matrixQuadForm hA hr, iSup_abs_eigenvalues_eq_max hA]

/-- Integrated curvature characteristic of a symmetric matrix quadratic form (`ex-Quad`). -/
theorem globalCurvatureIntegral_matrixQuadForm_max {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 ≤ r) :
    globalCurvatureIntegral
        (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) univ r =
      (1 / 4 : ℝ) * max (⨆ i, hA.eigenvalues i) (-(⨅ i, hA.eigenvalues i)) * r ^ 2 := by
  rw [matrixQuadForm_eq_inner,
    globalCurvatureIntegral_quadForm (isSelfAdjoint_toEuclideanCLM hA) hr,
    opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues hA, iSup_abs_eigenvalues_eq_max hA]

omit [Nonempty ι] [DecidableEq ι] in
/-- Vanishing inexactness offset for a symmetric matrix quadratic form (`ex-Quad`). -/
theorem globalCurvatureDelta_matrixQuadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 ≤ r) :
    globalCurvatureDelta
        (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) univ r = 0 := by
  classical
  rw [matrixQuadForm_eq_inner, globalCurvatureDelta_quadForm (isSelfAdjoint_toEuclideanCLM hA) hr]

/-- Constant curvature Lipschitz scale `globalCurvatureScale f univ r = max λ_max (-λ_min)` for
a symmetric matrix quadratic form (`ex-Quad`). -/
theorem globalCurvatureScale_matrixQuadForm_max {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr : 0 < r) :
    globalCurvatureScale
        (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)) univ r =
      max (⨆ i, hA.eigenvalues i) (-(⨅ i, hA.eigenvalues i)) := by
  rw [matrixQuadForm_eq_inner, globalCurvatureScale_quadForm (isSelfAdjoint_toEuclideanCLM hA) hr,
    opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues hA, iSup_abs_eigenvalues_eq_max hA]

/-- Exact quadratic Bregman bound for a symmetric matrix quadratic form (`ex-Quad`). -/
theorem abs_bregmanDivergence_matrixQuadForm_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    |bregmanDivergence
        (fun z : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ A.mulVec z.ofLp)) y x| ≤
      (1 / 2 : ℝ) * max (⨆ i, hA.eigenvalues i) (-(⨅ i, hA.eigenvalues i)) * ‖y - x‖ ^ 2 := by
  rw [matrixQuadForm_eq_inner, ← iSup_abs_eigenvalues_eq_max hA,
    ← opNorm_toEuclideanCLM_eq_iSup_abs_eigenvalues hA]
  exact abs_bregmanDivergence_quadForm_le (isSelfAdjoint_toEuclideanCLM hA) x y

end MatrixQuad

end ExQuad

end Papers.arxiv_2509_20902

end
