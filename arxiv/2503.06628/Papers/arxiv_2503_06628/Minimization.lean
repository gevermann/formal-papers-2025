module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vasin, Valery Krivchenko, Dmitry
   Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita
   Kornilov, Alexander Gasnikov, "On Solving Minimization and Min-Max Problems by First-Order
   Methods with Relative Error in Gradients", arXiv:2503.06628,
   https://arxiv.org/abs/2503.06628. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06628.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convergence Analysis of RE-AGM for Minimization with Relative Gradient Error

This module formalizes Section 2 and Appendix A of Vasin et al.,
*On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in
Gradients* (`arXiv:2503.06628`), proving the linear convergence guarantees of Algorithm 1
(RE-AGM) under standard Lean axioms.

## Main results

* `psi_comb`, `conv_lemma`, `lower_bound_psi`: quadratic estimating-sequence calculus
  (Lemmas A.1–A.3), together with `lower_bound_psi_sharpened` at a global minimizer.
* `reAgmA_counterexample_large_alpha`, `reAgmA_counterexample_eq_mu_L`, `reAgmA_quad_eq`,
  `reAgmA_pos`, `reAgmA_lt_one`, `reAgmA_ge_sqrt`, `reAgmA_ge_rpow`: counterexamples to the
  unstated `α < 1/2` and `μ < L` hypotheses in Lemma A.4 together with the repaired parameter
  bounds.
* `gd_step_alpha`: one-step descent of an inexact gradient step (Lemma A.5).
* `reAgmLambda`, `reAgmPsi`, `reAgm_c_ge_f`, `reAgm_psi_upper_bound`: estimating-sequence
  invariants for RE-AGM (Lemmas A.6–A.7).
* `nesterov_acc_corrected_convergence` (Theorem 1) and
  `nesterov_acc_corrected_convergence_tau` (Theorem 2), with specializations
  `nesterov_conv_tau_remark_zero` and `nesterov_conv_tau_remark_half` (Remark 2).
* `minimization_nonvacuity_witness`: explicit anisotropic quadratic witness on
  `EuclideanSpace ℝ (Fin 2)` inhabiting all hypotheses of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2503_06628

open scoped RealInnerProductSpace
open Set

/-! ### Auxiliary inequalities and monotonicity -/

private theorem inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 < β) (u v : E) :
    ⟪u, v⟫ ≤ 1 / (2 * β) * ‖u‖ ^ 2 + β / 2 * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖u - β • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hβ,
    mul_pow] at hsq
  rw [show 1 / (2 * β) * ‖u‖ ^ 2 + β / 2 * ‖v‖ ^ 2 = (‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2) / (2 * β) by
    field_simp]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real]; rw [norm_sub_sq_real] at h1; linarith

private theorem norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real]; rw [norm_add_sq_real] at h1; linarith

private theorem sqrt_quarter_eq_half : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem isSmoothStronglyConvex_mono_mu {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ₁ μ₂ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : μ₁ ≤ μ₂) (hf : IsSmoothStronglyConvex μ₂ L f g) :
    IsSmoothStronglyConvex μ₁ L f g where
  hasGrad := hf.hasGrad
  strongConvex x y := by have := hf.strongConvex x y; nlinarith [sq_nonneg ‖y - x‖]
  smooth := hf.smooth

/-! ### Lemmas A.1, A.2, and A.3: Quadratic estimating-sequence calculus -/

/-- Lemma A.1 (`psi comb`): any linear combination `η₁ ψ₁ + η₂ ψ₂` of two quadratic functions
`ψ₁, ψ₂ ∈ Ψ` with nonzero total curvature `κ₃ = η₁ ψ₁.κ + η₂ ψ₂.κ ≠ 0` belongs to `Ψ` with
explicit parameters `(c₃, κ₃, w)`. -/
theorem psi_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ₁ ψ₂ : QuadFunc E) (η₁ η₂ : ℝ) (hκ : η₁ * ψ₁.κ + η₂ * ψ₂.κ ≠ 0) :
    let κ₃ := η₁ * ψ₁.κ + η₂ * ψ₂.κ
    let c₃ := η₁ * ψ₁.c + η₂ * ψ₂.c +
      (η₁ * η₂ * ψ₁.κ * ψ₂.κ) / (2 * κ₃) * ‖ψ₁.u - ψ₂.u‖ ^ 2
    let w := κ₃⁻¹ • ((η₁ * ψ₁.κ) • ψ₁.u + (η₂ * ψ₂.κ) • ψ₂.u)
    ∀ x : E, η₁ * ψ₁.eval x + η₂ * ψ₂.eval x = (QuadFunc.mk c₃ κ₃ w).eval x := by
  intro κ₃ c₃ w x
  simp only [QuadFunc.eval_apply]
  set a : ℝ := η₁ * ψ₁.κ
  set b : ℝ := η₂ * ψ₂.κ
  set p : E := x - ψ₁.u
  set q : E := x - ψ₂.u
  have hxw : x - w = κ₃⁻¹ • (a • p + b • q) := by
    have h2 : κ₃ • (x - w) = a • p + b • q := by
      have hκw : κ₃ • w = a • ψ₁.u + b • ψ₂.u := by
        change κ₃ • (κ₃⁻¹ • (a • ψ₁.u + b • ψ₂.u)) = _
        rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
      rw [smul_sub, hκw, show κ₃ • x = (a + b) • x from rfl, add_smul]
      simp only [p, q, smul_sub]
      abel
    rw [← h2, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have hnorm_w : ‖x - w‖ ^ 2 = (κ₃ ^ 2)⁻¹ * ‖a • p + b • q‖ ^ 2 := by
    rw [hxw, norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs]
  have hnorm_ab : ‖a • p + b • q‖ ^ 2 =
      a ^ 2 * ‖p‖ ^ 2 + 2 * a * b * ⟪p, q⟫ + b ^ 2 * ‖q‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hinner : 2 * ⟪p, q⟫ = ‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖ψ₁.u - ψ₂.u‖ ^ 2 := by
    have hsub : p - q = -(ψ₁.u - ψ₂.u) := by simp only [p, q]; abel
    rw [show ‖ψ₁.u - ψ₂.u‖ ^ 2 = ‖p - q‖ ^ 2 by rw [hsub, norm_neg], norm_sub_sq_real p q]
    linarith
  have hkey : ‖a • p + b • q‖ ^ 2 =
      κ₃ * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) - a * b * ‖ψ₁.u - ψ₂.u‖ ^ 2 := by
    rw [hnorm_ab, show κ₃ = a + b from rfl]
    nlinarith [hinner]
  rw [hnorm_w, hkey]
  have hprod : η₁ * η₂ * ψ₁.κ * ψ₂.κ = a * b := by simp only [a, b]; ring
  have hκ3 : κ₃ ≠ 0 := hκ
  simp only [c₃, hprod]
  field_simp [hκ3]
  simp only [a, b, p, q]
  ring

/-- Lemma A.2 (`conv lemma`): if `0 ≤ ψ.κ`, `f z ≤ ψ.c`, and
`ψ(x) ≤ λ ψ₀(x) + (1 - λ) f(x)` everywhere, then `f(z) - f(x*) ≤ λ (ψ₀(x*) - f(x*))`. -/
theorem conv_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (ψ₀ ψ : QuadFunc E) (f : E → ℝ) (z xStar : E)
    (hκ : 0 ≤ ψ.κ) (hfz : f z ≤ ψ.c)
    (hψ : ∀ x : E, ψ.eval x ≤ lam * ψ₀.eval x + (1 - lam) * f x) :
    f z - f xStar ≤ lam * (ψ₀.eval xStar - f xStar) := by
  linarith [QuadFunc.c_le_eval hκ xStar, hψ xStar]

/-- Quadratic lower bound `φ_z ∈ Ψ` constructed in Lemma A.3 (`lower bound`). -/
noncomputable def lowerBoundQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (μ α : ℝ) (z : E) : QuadFunc E where
  c := f z - ((1 + α) ^ 2 + α ^ 2) / (2 * μ) * ‖g z‖ ^ 2
  κ := μ
  u := z - μ⁻¹ • gTilde z

/-- Unfolding identity for `lowerBoundQuad`. -/
theorem lowerBoundQuad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (μ α : ℝ) (z : E) :
    lowerBoundQuad f g gTilde μ α z =
      QuadFunc.mk (f z - ((1 + α) ^ 2 + α ^ 2) / (2 * μ) * ‖g z‖ ^ 2)
        μ (z - μ⁻¹ • gTilde z) := by rfl

/-- Constant term of `lowerBoundQuad`. -/
@[simp]
theorem lowerBoundQuad_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (μ α : ℝ) (z : E) :
    (lowerBoundQuad f g gTilde μ α z).c =
      f z - ((1 + α) ^ 2 + α ^ 2) / (2 * μ) * ‖g z‖ ^ 2 := by rfl

/-- Curvature parameter of `lowerBoundQuad`. -/
@[simp]
theorem lowerBoundQuad_κ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (μ α : ℝ) (z : E) :
    (lowerBoundQuad f g gTilde μ α z).κ = μ := by rfl

/-- Center of `lowerBoundQuad`. -/
@[simp]
theorem lowerBoundQuad_u {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (μ α : ℝ) (z : E) :
    (lowerBoundQuad f g gTilde μ α z).u = z - μ⁻¹ • gTilde z := by rfl

/-- Lemma A.3 (`lower bound`): if `f` is `2 μ`-strongly convex (`0 < μ`) and `gTilde` has
relative error `α ∈ [0, 1)`, then `lowerBoundQuad f g gTilde μ α z` lower-bounds `f` globally. -/
theorem lower_bound_psi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {μ α : ℝ}
    (hμ : 0 < μ)
    (hconv : ∀ x y : E, (2 * μ) / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫)
    (herr : HasRelativeError α g gTilde) :
    ∀ z x : E, (lowerBoundQuad f g gTilde μ α z).eval x ≤ f x := by
  intro z x
  simp only [QuadFunc.eval_apply, lowerBoundQuad_c, lowerBoundQuad_κ, lowerBoundQuad_u]
  rw [show x - (z - μ⁻¹ • gTilde z) = (x - z) + μ⁻¹ • gTilde z by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hμ, mul_pow]
  have hinner_split : ⟪x - z, gTilde z⟫ = ⟪g z, x - z⟫ + ⟪gTilde z - g z, x - z⟫ := by
    rw [real_inner_comm (gTilde z) (x - z), ← inner_add_left]
    congr 1; abel
  have hyoung := inner_le_young hμ (gTilde z - g z) (x - z)
  have herr_sq : ‖gTilde z - g z‖ ^ 2 ≤ α ^ 2 * ‖g z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (herr.rel_bound z) 2
  have hup : ‖gTilde z‖ ^ 2 ≤ (1 + α) ^ 2 * ‖g z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (growth_condition herr z).2.1 2
  have hμne : μ ≠ 0 := ne_of_gt hμ
  rw [show μ / 2 * (‖x - z‖ ^ 2 + 2 * (μ⁻¹ * ⟪x - z, gTilde z⟫) +
        (μ⁻¹) ^ 2 * ‖gTilde z‖ ^ 2) =
      μ / 2 * ‖x - z‖ ^ 2 + ⟪x - z, gTilde z⟫ + 1 / (2 * μ) * ‖gTilde z‖ ^ 2 by
        field_simp [hμne], hinner_split]
  have hpos : 0 ≤ 1 / (2 * μ) := by positivity
  have hc1 := mul_le_mul_of_nonneg_left herr_sq hpos
  have hc2 := mul_le_mul_of_nonneg_left hup hpos
  have hfrac : ((1 + α) ^ 2 + α ^ 2) / (2 * μ) * ‖g z‖ ^ 2 =
      1 / (2 * μ) * ((1 + α) ^ 2 * ‖g z‖ ^ 2) + 1 / (2 * μ) * (α ^ 2 * ‖g z‖ ^ 2) := by ring
  linarith [hconv z x]

/-- Sharpened version of Lemma A.3 at a global minimizer `xStar` with curvature `μ / 2`,
retaining a negative quadratic term in `‖y - xStar‖ ^ 2`. -/
theorem lower_bound_psi_sharpened {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {xStar : E}
    (hμ : 0 < μ) (hf : IsSmoothStronglyConvex μ L f g)
    (hmin : IsMinOn f univ xStar) (herr : HasRelativeError α g gTilde) (y : E) :
    f y - f xStar + (μ / 2) / 2 * ‖xStar - (y - (μ / 2)⁻¹ • gTilde y)‖ ^ 2 ≤
      (1 + α) ^ 2 / (2 * (μ / 2)) * ‖g y‖ ^ 2 - (1 + 3 * α) * μ / 4 * ‖y - xStar‖ ^ 2 := by
  set d : E := y - xStar
  set e : E := gTilde y - g y
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hinv : (μ / 2)⁻¹ = 2 / μ := by field_simp [hμne]
  have hvec : xStar - (y - (μ / 2)⁻¹ • gTilde y) = -((d - (2 / μ) • g y) - (2 / μ) • e) := by
    rw [hinv]; simp only [d, e, smul_sub]; abel
  have hnorm_exp : ‖xStar - (y - (μ / 2)⁻¹ • gTilde y)‖ ^ 2 =
      ‖d‖ ^ 2 - 4 / μ * ⟪g y, d⟫ + 4 / μ ^ 2 * ‖g y‖ ^ 2 +
      4 / μ * ⟪e, (2 / μ) • g y - d⟫ + 4 / μ ^ 2 * ‖e‖ ^ 2 := by
    rw [hvec, norm_neg, norm_sub_sq_real, norm_sub_sq_real,
      inner_smul_right, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hμ), real_inner_comm d (g y),
      show ⟪d - (2 / μ) • g y, e⟫ = -⟪e, (2 / μ) • g y - d⟫ by
        rw [real_inner_comm, ← inner_neg_right]; congr 1; abel]
    ring
  have hsc : f y - f xStar ≤ ⟪g y, d⟫ - μ / 2 * ‖d‖ ^ 2 := by
    have h := hf.strongConvex y xStar
    rw [show xStar - y = -d by simp only [d]; abel, norm_neg, inner_neg_right] at h
    linarith
  have he_sq : ‖e‖ ^ 2 ≤ α ^ 2 * ‖g y‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (herr.rel_bound y) 2
  have hcross : ⟪e, (2 / μ) • g y - d⟫ ≤ 2 * α / μ * ‖g y‖ ^ 2 - 3 * α * μ / 4 * ‖d‖ ^ 2 := by
    rcases eq_or_lt_of_le herr.alpha_nonneg with hα0 | hαpos
    · have he0 : e = 0 := by
        have h := herr.rel_bound y; rw [← hα0, zero_mul] at h; exact norm_le_zero_iff.mp h
      rw [he0, ← hα0]; simp
    · have hmon := hf.mul_norm_sq_le_inner_of_isMin hmin y
      have hv_sq : ‖(2 / μ) • g y - d‖ ^ 2 ≤ 4 / μ ^ 2 * ‖g y‖ ^ 2 - 3 * ‖d‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by norm_num) hμ), inner_smul_left]
        simp only [conj_trivial]
        have h4 : 4 * ‖d‖ ^ 2 ≤ 4 / μ * ⟪g y, d⟫ := by
          have := mul_le_mul_of_nonneg_left hmon (by positivity : 0 ≤ 4 / μ)
          rwa [show 4 / μ * (μ * ‖d‖ ^ 2) = 4 * ‖d‖ ^ 2 by field_simp [hμne]] at this
        have hsq2 : (2 / μ * ‖g y‖) ^ 2 = 4 / μ ^ 2 * ‖g y‖ ^ 2 := by ring
        have h2mul : 2 * (2 / μ * ⟪g y, d⟫) = 4 / μ * ⟪g y, d⟫ := by ring
        linarith
      have hy := inner_le_young (by positivity : 0 < α * μ / 2) e ((2 / μ) • g y - d)
      have h1 : 1 / (2 * (α * μ / 2)) * ‖e‖ ^ 2 ≤ α / μ * ‖g y‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 1 / (2 * (α * μ / 2)))
        rwa [show 1 / (2 * (α * μ / 2)) * (α ^ 2 * ‖g y‖ ^ 2) = α / μ * ‖g y‖ ^ 2 by
          field_simp [ne_of_gt hαpos, hμne]] at this
      have h2 : (α * μ / 2) / 2 * ‖(2 / μ) • g y - d‖ ^ 2 ≤
          α / μ * ‖g y‖ ^ 2 - 3 * α * μ / 4 * ‖d‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ (α * μ / 2) / 2)
        rwa [show (α * μ / 2) / 2 * (4 / μ ^ 2 * ‖g y‖ ^ 2 - 3 * ‖d‖ ^ 2) =
            α / μ * ‖g y‖ ^ 2 - 3 * α * μ / 4 * ‖d‖ ^ 2 by field_simp [hμne]; ring] at this
      have hsum : α / μ * ‖g y‖ ^ 2 + α / μ * ‖g y‖ ^ 2 = 2 * α / μ * ‖g y‖ ^ 2 := by ring
      linarith
  have hterm : (μ / 2) / 2 * ‖xStar - (y - (μ / 2)⁻¹ • gTilde y)‖ ^ 2 =
      μ / 4 * ‖d‖ ^ 2 - ⟪g y, d⟫ + 1 / μ * ‖g y‖ ^ 2 +
      ⟪e, (2 / μ) • g y - d⟫ + 1 / μ * ‖e‖ ^ 2 := by
    rw [hnorm_exp]; field_simp [hμne]; ring
  have he_term : 1 / μ * ‖e‖ ^ 2 ≤ α ^ 2 / μ * ‖g y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 1 / μ)
    rwa [show 1 / μ * (α ^ 2 * ‖g y‖ ^ 2) = α ^ 2 / μ * ‖g y‖ ^ 2 by ring] at this
  have hrhs : (1 + α) ^ 2 / (2 * (μ / 2)) * ‖g y‖ ^ 2 =
      (1 / μ + 2 * α / μ + α ^ 2 / μ) * ‖g y‖ ^ 2 := by
    field_simp [hμne]; ring
  rw [hterm, hrhs]
  linarith

/-! ### Lemma A.4: Counterexamples and repaired bounds for `a_k` -/

/-- Counterexample showing that Lemma A.4 fails without `α < 1 / 2`: for `α = 3 / 4`, `μ = 1 / 2`,
`L = 1`, we have `m = -1 / 2 < 0` and the quadratic `m a² + (s - m) a - q = 0` has a root
`a > 1`. -/
theorem reAgmA_counterexample_large_alpha :
    reAgmM (3 / 4) < 0 ∧
      ∃ a : ℝ, 1 < a ∧
        reAgmM (3 / 4) * a ^ 2 + (reAgmS (3 / 4) - reAgmM (3 / 4)) * a -
          reAgmQ 1 (1 / 2) (3 / 4) = 0 := by
  have hm : reAgmM (3 / 4) = -1 / 2 := by rw [reAgmM_def]; norm_num
  have hs : reAgmS (3 / 4) = 29 / 8 := by rw [reAgmS_def]; norm_num
  have hq : reAgmQ 1 (1 / 2) (3 / 4) = 1 / 224 := by
    rw [reAgmQ_def, reAgmLHat_def]; norm_num
  refine ⟨by linarith, (33 + Real.sqrt (7619 / 7)) / 8, ?_, ?_⟩
  · have hsq : (1 : ℝ) < Real.sqrt (7619 / 7) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [hm, hs, hq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7619 / 7)]

/-- Counterexample showing that Lemma A.4's strict bound `a_k < 1` fails at `μ = L`: for
`α = 0, μ = 1, L = 1`, `reAgmA 1 1 0 = 1`. -/
theorem reAgmA_counterexample_eq_mu_L :
    reAgmA 1 1 0 = 1 ∧ ¬ reAgmA 1 1 0 < 1 := by
  have ha : reAgmA 1 1 0 = 1 := by
    rw [reAgmA_def, reAgmM_def, reAgmS_def, reAgmQ_def, reAgmLHat_def]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨ha, by linarith⟩

private theorem reAgmQ_eq_ratio {L μ α : ℝ} (hL : L ≠ 0) (hα : 1 + α ≠ 0) :
    reAgmQ L μ α = μ / L * ((1 - α) ^ 3 / (1 + α)) := by
  rw [reAgmQ_def, reAgmLHat_def]; field_simp [hL, hα]

private theorem reAgmQ_pos {L μ α : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < reAgmQ L μ α := by
  rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]
  have : 0 < 1 - α := by linarith
  have : 0 < 1 + α := by linarith
  positivity

/-- Under `0 < L`, `0 < μ`, `0 ≤ α < 1 / 2`, `reAgmA L μ α` solves the quadratic equation
`m a² + (s - m) a - q = 0` (Lemma A.4, equation (4)). -/
theorem reAgmA_quad_eq {L μ α : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    reAgmM α * (reAgmA L μ α) ^ 2 + (reAgmS α - reAgmM α) * reAgmA L μ α -
      reAgmQ L μ α = 0 := by
  rw [reAgmA_def]
  set m := reAgmM α; set s := reAgmS α; set q := reAgmQ L μ α
  set d := Real.sqrt ((s - m) ^ 2 + 4 * m * q)
  have hm : 0 < m := by simp only [m, reAgmM_def]; linarith
  have hq : 0 < q := reAgmQ_pos hL hμ hα0 (by linarith)
  have hsq : d ^ 2 = (s - m) ^ 2 + 4 * m * q := Real.sq_sqrt (by positivity)
  field_simp [ne_of_gt hm]
  nlinarith [hsq]

/-- Positivity of the step-weight `reAgmA L μ α` under `0 < L`, `0 < μ`, `0 ≤ α < 1 / 2`. -/
theorem reAgmA_pos {L μ α : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) : 0 < reAgmA L μ α := by
  rw [reAgmA_def]
  set m := reAgmM α; set s := reAgmS α; set q := reAgmQ L μ α
  have hm : 0 < m := by simp only [m, reAgmM_def]; linarith
  have hsm : 0 ≤ s - m := by simp only [s, m, reAgmS_def, reAgmM_def]; nlinarith
  have hq : 0 < q := reAgmQ_pos hL hμ hα0 (by linarith)
  have hgt : s - m < Real.sqrt ((s - m) ^ 2 + 4 * m * q) := by
    calc s - m = Real.sqrt ((s - m) ^ 2) := (Real.sqrt_sq hsm).symm
      _ < Real.sqrt ((s - m) ^ 2 + 4 * m * q) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  exact div_pos (by linarith) (by linarith)

private theorem reAgmA_ge_of_quad_le {L μ α a0 : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2)
    (hquad : reAgmM α * a0 ^ 2 + (reAgmS α - reAgmM α) * a0 ≤ reAgmQ L μ α) :
    a0 ≤ reAgmA L μ α := by
  by_contra hlt; push Not at hlt
  have ha_pos := reAgmA_pos hL hμ hα0 hα
  have hm : 0 < reAgmM α := by rw [reAgmM_def]; linarith
  have hsm : 0 ≤ reAgmS α - reAgmM α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have heq := reAgmA_quad_eq hL hμ hα0 hα
  have hsq : (reAgmA L μ α) ^ 2 < a0 ^ 2 := by nlinarith
  nlinarith

private theorem reAgmA_lt_of_quad_gt {L μ α a0 : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) (ha0 : 0 ≤ a0)
    (hquad : reAgmQ L μ α < reAgmM α * a0 ^ 2 + (reAgmS α - reAgmM α) * a0) :
    reAgmA L μ α < a0 := by
  by_contra hge; push Not at hge
  have hm : 0 < reAgmM α := by rw [reAgmM_def]; linarith
  have hsm : 0 ≤ reAgmS α - reAgmM α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have heq := reAgmA_quad_eq hL hμ hα0 hα
  have hsq : a0 ^ 2 ≤ (reAgmA L μ α) ^ 2 := by nlinarith
  nlinarith

private theorem ratio_factor_ge {α c : ℝ} (hα0 : 0 ≤ α) (hαc : α ≤ c) (hc : c < 1) :
    (1 - c) ^ 3 / (1 + c) ≤ (1 - α) ^ 3 / (1 + α) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hcub : (1 - c) ^ 3 ≤ (1 - α) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h1c : 0 ≤ (1 - c) ^ 3 := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  nlinarith

private theorem reAgm_tau_params {L μ τ α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    0 < L ∧ 0 < μ / L ∧ μ / L ≤ 1 ∧ 0 ≤ α ∧ α ≤ 1 / 3 ∧ α < 1 / 2 ∧
      ((μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 = (μ / L) * (μ / L) ^ (2 * τ) ∧
      (μ / L) ^ ((1 : ℝ) / 2 - τ) * (μ / L) ^ ((1 : ℝ) / 2 + τ) = μ / L ∧
      (μ / L) ^ (2 * τ) ≤ 1 := by
  have hL : 0 < L := by linarith
  have hr_pos : 0 < μ / L := div_pos hμ hL
  have hr_le : μ / L ≤ 1 := (div_le_one hL).mpr hμL
  have hpow1_le : (μ / L) ^ ((1 : ℝ) / 2 - τ) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hr_pos) hr_le (by linarith)
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα_le : α ≤ 1 / 3 := by rw [hα]; linarith
  have hpow_sq : ((μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 = (μ / L) * (μ / L) ^ (2 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos),
      show ((1 : ℝ) / 2 + τ) * (2 : ℕ) = 1 + 2 * τ by push_cast; ring,
      Real.rpow_add hr_pos, Real.rpow_one]
  have hpow_prod : (μ / L) ^ ((1 : ℝ) / 2 - τ) * (μ / L) ^ ((1 : ℝ) / 2 + τ) = μ / L := by
    rw [← Real.rpow_add hr_pos, show ((1 : ℝ) / 2 - τ) + ((1 : ℝ) / 2 + τ) = 1 by ring,
      Real.rpow_one]
  exact ⟨hL, hr_pos, hr_le, hα0, hα_le, by linarith, hpow_sq, hpow_prod,
    Real.rpow_le_one (le_of_lt hr_pos) hr_le (by linarith)⟩

/-- Repaired Lemma A.4 (`a_k correctness`): under `0 < μ < L` and `0 ≤ α < 1 / 2`, we have
`reAgmA L μ α < 1`. -/
theorem reAgmA_lt_one {L μ α : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) : reAgmA L μ α < 1 := by
  have hL : 0 < L := by linarith
  apply reAgmA_lt_of_quad_gt hL hμ hα0 hα (by norm_num)
  have hq : reAgmQ L μ α < 1 := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]
    have h1 : μ / L < 1 := (div_lt_one hL).mpr hμL
    have h2 : (1 - α) ^ 3 / (1 + α) ≤ 1 := by
      rw [div_le_one (by linarith)]; nlinarith [sq_nonneg α]
    have h3 : 0 < μ / L := div_pos hμ hL
    have h4 : 0 < (1 - α) ^ 3 / (1 + α) := by
      have : 0 < 1 - α := by linarith
      have : 0 < 1 + α := by linarith
      positivity
    nlinarith
  have hs : 1 ≤ reAgmS α := by rw [reAgmS_def]; nlinarith
  linarith

/-- Lemma A.4, Item 1: if `0 < μ ≤ L` and `0 ≤ α ≤ (√2 - 1) / 18 * √(μ / L)`, then
`1 / 10 * √(μ / L) ≤ reAgmA L μ α`. -/
theorem reAgmA_ge_sqrt {L μ α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 ≤ α) (hα : α ≤ (Real.sqrt 2 - 1) / 18 * Real.sqrt (μ / L)) :
    1 / 10 * Real.sqrt (μ / L) ≤ reAgmA L μ α := by
  have hL : 0 < L := by linarith
  have hr_pos : 0 < μ / L := div_pos hμ hL
  have hsqrt_le : Real.sqrt (μ / L) ≤ 1 := by
    calc Real.sqrt (μ / L) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_one hL).mpr hμL)
      _ = 1 := Real.sqrt_one
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_small : α ≤ 1 / 36 := by
    have : 0 ≤ Real.sqrt (μ / L) := Real.sqrt_nonneg _
    nlinarith
  apply reAgmA_ge_of_quad_le hL hμ hα0 (by linarith)
  have hq : 1 / 2 * (μ / L) ≤ reAgmQ L μ α := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]
    have hfac := ratio_factor_ge hα0 hα_small (by norm_num : (1 : ℝ) / 36 < 1)
    have hnum : (1 : ℝ) / 2 ≤ (1 - 1 / 36) ^ 3 / (1 + 1 / 36) := by norm_num
    nlinarith
  have hm : reAgmM α ≤ 1 := by rw [reAgmM_def]; linarith
  have hsm : reAgmS α - reAgmM α ≤ 5 * α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have hsr_nn : 0 ≤ Real.sqrt (μ / L) := Real.sqrt_nonneg _
  have hα_sr : α ≤ 1 / 36 * Real.sqrt (μ / L) := by nlinarith
  have hsq : Real.sqrt (μ / L) ^ 2 = μ / L := Real.sq_sqrt (le_of_lt hr_pos)
  nlinarith [sq_nonneg (Real.sqrt (μ / L))]

/-- Lemma A.4, Item 2: if `0 < μ ≤ L`, `0 ≤ τ ≤ 1 / 2`, and `α = (1 / 3) * (μ / L) ^ (1 / 2 - τ)`,
then `1 / 10 * (μ / L) ^ (1 / 2 + τ) ≤ reAgmA L μ α`. -/
theorem reAgmA_ge_rpow {L μ τ α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ) ≤ reAgmA L μ α := by
  obtain ⟨hL, hr_pos, _, hα0, hα_le, hα_half, hpow_sq, hpow_prod, hpow2_le⟩ :=
    reAgm_tau_params hμ hμL hτ0 hτ1 hα
  apply reAgmA_ge_of_quad_le hL hμ hα0 hα_half
  have hq : 2 / 9 * (μ / L) ≤ reAgmQ L μ α := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]
    have hfac := ratio_factor_ge hα0 hα_le (by norm_num : (1 : ℝ) / 3 < 1)
    have hnum : (2 : ℝ) / 9 ≤ (1 - 1 / 3) ^ 3 / (1 + 1 / 3) := by norm_num
    nlinarith
  have hm : reAgmM α ≤ 1 := by rw [reAgmM_def]; linarith
  have hsm : reAgmS α - reAgmM α ≤ 6 * α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have hterm1 : reAgmM α * (1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤ 1 / 100 * (μ / L) := by
    rw [mul_pow, hpow_sq]
    have hnn : 0 ≤ (μ / L) * (μ / L) ^ (2 * τ) := by positivity
    nlinarith
  have hterm2 : (reAgmS α - reAgmM α) * (1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ≤
      1 / 5 * (μ / L) := by
    have h1 := mul_le_mul_of_nonneg_right hsm
      (by positivity : 0 ≤ 1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ))
    have h2 : 6 * α * (1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) = 1 / 5 * (μ / L) := by
      rw [hα]
      calc 6 * (1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) * (1 / 10 * (μ / L) ^ ((1 : ℝ) / 2 + τ))
          = 1 / 5 * ((μ / L) ^ ((1 : ℝ) / 2 - τ) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) := by ring
        _ = 1 / 5 * (μ / L) := by rw [hpow_prod]
    linarith
  linarith

/-! ### Lemma A.5: One-step descent of an inexact gradient step -/

private theorem reAgmH_eq_sqrt (L : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    reAgmH L α = (1 - α) * Real.sqrt (1 - α ^ 2) / (L * (1 + α) ^ 2) := by
  rw [reAgmH_def]
  have h1ma : 0 < 1 - α := by linarith
  have h1pa : 0 < 1 + α := by linarith
  have hu_pos : 0 < (1 - α) / (1 + α) := div_pos h1ma h1pa
  have hpow : ((1 - α) / (1 + α)) ^ ((3 : ℝ) / 2) =
      (1 - α) * Real.sqrt (1 - α ^ 2) / (1 + α) ^ 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hL2 : (((1 - α) / (1 + α)) ^ ((3 : ℝ) / 2)) ^ 2 = ((1 - α) / (1 + α)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]; norm_num
    rw [hL2, div_pow, div_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [ne_of_gt h1pa]; ring
  rw [hpow, div_mul_div_comm, one_mul]

/-- Lemma A.5 (`gd step alpha`): an inexact gradient step with stepsize `reAgmH L α` decreases an
`L`-smooth objective by at least `(1 / (2 * reAgmLHat L α)) ‖g x‖²`. -/
theorem gd_step_alpha {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {L α : ℝ}
    (hL : 0 < L)
    (hsmooth : ∀ x y : E, f y - f x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2)
    (herr : HasRelativeError α g gTilde) (x : E) :
    f (x - reAgmH L α • gTilde x) ≤ f x - 1 / (2 * reAgmLHat L α) * ‖g x‖ ^ 2 := by
  have hα0 := herr.alpha_nonneg
  have hα1 := herr.alpha_lt_one
  have hh_eq := reAgmH_eq_sqrt L hα0 hα1
  have hh_nn : 0 ≤ reAgmH L α := by
    rw [hh_eq]
    have h1 : 0 ≤ 1 - α := by linarith
    have h2 : 0 < 1 + α := by linarith
    positivity
  have hstep := hsmooth x (x - reAgmH L α • gTilde x)
  rw [show x - reAgmH L α • gTilde x - x = -(reAgmH L α • gTilde x) by abel,
    inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hh_nn, mul_pow] at hstep
  obtain ⟨hlow, hup, hang⟩ := growth_condition herr x
  have hinner : (1 - α) * Real.sqrt (1 - α ^ 2) * ‖g x‖ ^ 2 ≤ ⟪g x, gTilde x⟫ := by
    rw [real_inner_comm]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg (1 - α ^ 2))) (norm_nonneg (g x))
    linarith [h1, hang]
  have hup_sq : ‖gTilde x‖ ^ 2 ≤ (1 + α) ^ 2 * ‖g x‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hup 2
  have hterm1 := mul_le_mul_of_nonneg_left hinner hh_nn
  have hterm2 := mul_le_mul_of_nonneg_left hup_sq (by positivity : 0 ≤ L / 2 * reAgmH L α ^ 2)
  have halg : -(reAgmH L α * ((1 - α) * Real.sqrt (1 - α ^ 2) * ‖g x‖ ^ 2)) +
      L / 2 * reAgmH L α ^ 2 * ((1 + α) ^ 2 * ‖g x‖ ^ 2) =
      -(1 / (2 * reAgmLHat L α) * ‖g x‖ ^ 2) := by
    rw [hh_eq, reAgmLHat_def]
    have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
    field_simp [show 1 - α ≠ 0 by linarith, show 1 + α ≠ 0 by linarith, ne_of_gt hL]
    nlinarith [hsq]
  linarith

/-! ### Estimating sequence `(ψ^k, λ_k)` and Lemmas A.6–A.7 -/

/-- Weight sequence `λ_k = (1 - a)^k` for the RE-AGM estimating sequence. -/
noncomputable def reAgmLambda (L μ α : ℝ) (k : ℕ) : ℝ :=
  (1 - reAgmA L μ α) ^ k

/-- Unfolding identity for `reAgmLambda`. -/
theorem reAgmLambda_def (L μ α : ℝ) :
    reAgmLambda L μ α = fun k ↦ (1 - reAgmA L μ α) ^ k := by rfl

/-- Initial value `λ_0 = 1`. -/
@[simp]
theorem reAgmLambda_zero (L μ α : ℝ) : reAgmLambda L μ α 0 = 1 := by simp [reAgmLambda]

/-- Recurrence `λ_{k+1} = (1 - a) λ_k`. -/
@[simp]
theorem reAgmLambda_succ (L μ α : ℝ) (k : ℕ) :
    reAgmLambda L μ α (k + 1) = (1 - reAgmA L μ α) * reAgmLambda L μ α k := by
  simp [reAgmLambda, pow_succ']

/-- Quadratic estimating sequence `ψ^k ∈ Ψ` associated with Algorithm 1 (RE-AGM). -/
noncomputable def reAgmPsi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (L μ : ℝ) (x₀ : E) (α : ℝ) : ℕ → QuadFunc E
  | 0 => QuadFunc.mk (f x₀) μ x₀
  | k + 1 =>
    let ψk := reAgmPsi f g gTilde L μ x₀ α k
    let a := reAgmA L μ α
    let φ := lowerBoundQuad f g gTilde μ α (reAgmY L μ x₀ α gTilde k)
    let κ₃ := (1 - a) * ψk.κ + a * φ.κ
    let c₃ := (1 - a) * ψk.c + a * φ.c +
      ((1 - a) * a * ψk.κ * φ.κ) / (2 * κ₃) * ‖ψk.u - φ.u‖ ^ 2
    let w := κ₃⁻¹ • (((1 - a) * ψk.κ) • ψk.u + (a * φ.κ) • φ.u)
    QuadFunc.mk c₃ κ₃ w

/-- Initial estimating function `ψ^0 = ⟨f x₀, μ, x₀⟩`. -/
@[simp]
theorem reAgmPsi_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (L μ : ℝ) (x₀ : E) (α : ℝ) :
    reAgmPsi f g gTilde L μ x₀ α 0 = QuadFunc.mk (f x₀) μ x₀ := by rfl

/-- Curvature invariance `(reAgmPsi ... k).κ = μ` for all `k`. -/
theorem reAgmPsi_κ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) (L μ : ℝ) (x₀ : E) (α : ℝ) (k : ℕ) :
    (reAgmPsi f g gTilde L μ x₀ α k).κ = μ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (1 - reAgmA L μ α) * (reAgmPsi f g gTilde L μ x₀ α k).κ +
      reAgmA L μ α * (lowerBoundQuad f g gTilde μ α (reAgmY L μ x₀ α gTilde k)).κ = μ
    rw [ih, lowerBoundQuad_κ]; ring

/-- Center alignment `(reAgmPsi ... k).u = reAgmU L μ x₀ α gTilde k` for all `k` when `μ ≠ 0`. -/
theorem reAgmPsi_u_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) {L μ : ℝ} (hμ : μ ≠ 0) (x₀ : E) (α : ℝ) (k : ℕ) :
    (reAgmPsi f g gTilde L μ x₀ α k).u = reAgmU L μ x₀ α gTilde k := by
  induction k with
  | zero => rw [reAgmPsi_zero, reAgmU_zero]
  | succ k ih =>
    set ψk := reAgmPsi f g gTilde L μ x₀ α k
    set a := reAgmA L μ α
    set yk := reAgmY L μ x₀ α gTilde k
    have hκ : (1 - a) * ψk.κ + a * (lowerBoundQuad f g gTilde μ α yk).κ = μ := by
      rw [reAgmPsi_κ_eq, lowerBoundQuad_κ]; ring
    change ((1 - a) * ψk.κ + a * (lowerBoundQuad f g gTilde μ α yk).κ)⁻¹ •
      (((1 - a) * ψk.κ) • ψk.u +
        (a * (lowerBoundQuad f g gTilde μ α yk).κ) • (lowerBoundQuad f g gTilde μ α yk).u) =
      reAgmU L μ x₀ α gTilde (k + 1)
    rw [hκ, reAgmPsi_κ_eq, lowerBoundQuad_κ, lowerBoundQuad_u, ih, reAgmU_succ,
      smul_add, smul_smul, smul_smul, smul_sub, smul_smul,
      show μ⁻¹ * ((1 - a) * μ) = 1 - a by field_simp [hμ],
      show μ⁻¹ * (a * μ) = a by field_simp [hμ], show a * μ⁻¹ = a / μ by ring]
    abel

/-- Pointwise recurrence for `reAgmPsi`: `ψ^{k+1}(x) = (1 - a) ψ^k(x) + a φ_{y^k}(x)`. -/
theorem reAgmPsi_eval_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g gTilde : E → E) {L μ : ℝ} (hμ : μ ≠ 0) (x₀ : E) (α : ℝ) (k : ℕ) (x : E) :
    (reAgmPsi f g gTilde L μ x₀ α (k + 1)).eval x =
      (1 - reAgmA L μ α) * (reAgmPsi f g gTilde L μ x₀ α k).eval x +
      reAgmA L μ α * (lowerBoundQuad f g gTilde μ α (reAgmY L μ x₀ α gTilde k)).eval x := by
  set ψk := reAgmPsi f g gTilde L μ x₀ α k
  set a := reAgmA L μ α
  set φ := lowerBoundQuad f g gTilde μ α (reAgmY L μ x₀ α gTilde k)
  have hκ : (1 - a) * ψk.κ + a * φ.κ ≠ 0 := by
    rw [reAgmPsi_κ_eq, lowerBoundQuad_κ, show (1 - a) * μ + a * μ = μ by ring]; exact hμ
  exact (psi_comb ψk φ (1 - a) a hκ x).symm

private theorem reAgm_norm_inexact_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g gTilde : E → E} {μ α : ℝ} (hμ : 0 < μ) (herr : HasRelativeError α g gTilde) (u y : E) :
    2 * ⟪g y, u - y⟫ + reAgmM α / μ * ‖g y‖ ^ 2 ≤
      μ * ‖y - u - μ⁻¹ • gTilde y‖ ^ 2 := by
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hsplit : ⟪y - u, gTilde y⟫ = -⟪g y, u - y⟫ - ⟪gTilde y - g y, u - y⟫ := by
    rw [← neg_sub u y, inner_neg_left, real_inner_comm (gTilde y) (u - y)]
    have h1 : ⟪gTilde y, u - y⟫ = ⟪g y, u - y⟫ + ⟪gTilde y - g y, u - y⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hexp : μ * ‖y - u - μ⁻¹ • gTilde y‖ ^ 2 =
      μ * ‖u - y‖ ^ 2 + 2 * ⟪g y, u - y⟫ +
      2 * ⟪gTilde y - g y, u - y⟫ + 1 / μ * ‖gTilde y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hμ, mul_pow, norm_sub_rev y u, hsplit]
    field_simp [hμne]; ring
  have hyoung : -(1 / (2 * μ) * ‖gTilde y - g y‖ ^ 2 + μ / 2 * ‖u - y‖ ^ 2) ≤
      ⟪gTilde y - g y, u - y⟫ := by
    have h := inner_le_young hμ (-(gTilde y - g y)) (u - y)
    rw [inner_neg_left, norm_neg] at h; linarith
  have herr_sq : ‖gTilde y - g y‖ ^ 2 ≤ α ^ 2 * ‖g y‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (herr.rel_bound y) 2
  have hlow_sq : (1 - α) ^ 2 * ‖g y‖ ^ 2 ≤ ‖gTilde y‖ ^ 2 := by
    have hnn : 0 ≤ (1 - α) * ‖g y‖ := mul_nonneg (by linarith [herr.alpha_lt_one]) (norm_nonneg _)
    simpa [mul_pow] using pow_le_pow_left₀ hnn (growth_condition herr y).1 2
  have h1 : -(α ^ 2 / μ * ‖g y‖ ^ 2) - μ * ‖u - y‖ ^ 2 ≤ 2 * ⟪gTilde y - g y, u - y⟫ := by
    have hstep := mul_le_mul_of_nonneg_left herr_sq (by positivity : 0 ≤ 1 / (2 * μ))
    have hsimp : 2 * (1 / (2 * μ) * (α ^ 2 * ‖g y‖ ^ 2)) = α ^ 2 / μ * ‖g y‖ ^ 2 := by
      field_simp [hμne]
    linarith
  have h2 : (1 - α) ^ 2 / μ * ‖g y‖ ^ 2 ≤ 1 / μ * ‖gTilde y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlow_sq (by positivity : 0 ≤ 1 / μ)
    rwa [show 1 / μ * ((1 - α) ^ 2 * ‖g y‖ ^ 2) = (1 - α) ^ 2 / μ * ‖g y‖ ^ 2 by ring] at this
  rw [hexp, show reAgmM α / μ = (1 - α) ^ 2 / μ - α ^ 2 / μ by rw [reAgmM_def]; ring]
  linarith

private theorem reAgmY_combo_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) (ha : 1 + reAgmA L μ α ≠ 0) :
    (reAgmX L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k) +
      reAgmA L μ α • (reAgmU L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k) = 0 := by
  set a := reAgmA L μ α
  set xk := reAgmX L μ x₀ α gTilde k
  set uk := reAgmU L μ x₀ α gTilde k
  set yk := reAgmY L μ x₀ α gTilde k
  have hy : (1 + a) • yk = a • uk + xk := by
    rw [show yk = (1 + a)⁻¹ • (a • uk + xk) from reAgmY_apply L μ x₀ α gTilde k,
      smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [show (xk - yk) + a • (uk - yk) = (a • uk + xk) - (1 + a) • yk by
    rw [smul_sub, add_smul, one_smul]; abel, hy, sub_self]

private theorem reAgmY_inner_cancel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (g gTilde : E → E) (k : ℕ) (ha : 1 + reAgmA L μ α ≠ 0) :
    (1 - reAgmA L μ α) * ⟪g (reAgmY L μ x₀ α gTilde k),
        reAgmX L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k⟫ +
      reAgmA L μ α * (1 - reAgmA L μ α) * ⟪g (reAgmY L μ x₀ α gTilde k),
        reAgmU L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k⟫ = 0 := by
  have h0 : ⟪g (reAgmY L μ x₀ α gTilde k),
      (reAgmX L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k) +
        reAgmA L μ α • (reAgmU L μ x₀ α gTilde k - reAgmY L μ x₀ α gTilde k)⟫ = 0 := by
    rw [reAgmY_combo_zero L μ x₀ α gTilde k ha, inner_zero_right]
  rw [inner_add_right, inner_smul_right] at h0
  linear_combination (1 - reAgmA L μ α) * h0

private theorem reAgm_quad_cancel {L μ α : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    -(reAgmA L μ α * (reAgmS α / (2 * μ))) +
      reAgmA L μ α * (1 - reAgmA L μ α) / 2 * (reAgmM α / μ) =
      -(1 / (2 * reAgmLHat L α)) := by
  set a := reAgmA L μ α
  have hLHat_pos : 0 < reAgmLHat L α := by
    rw [reAgmLHat_def]
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 1 + α := by linarith
    positivity
  have hLHat_ne : reAgmLHat L α ≠ 0 := ne_of_gt hLHat_pos
  have hquad := reAgmA_quad_eq hL hμ hα0 hα
  rw [reAgmQ_def] at hquad
  have hmul : (reAgmM α * a ^ 2 + (reAgmS α - reAgmM α) * a) * reAgmLHat L α = μ :=
    (eq_div_iff hLHat_ne).mp (by linarith)
  field_simp [ne_of_gt hμ, hLHat_ne]
  linarith [show a * (-reAgmS α + (1 - a) * reAgmM α) * reAgmLHat L α =
    -((reAgmM α * a ^ 2 + (reAgmS α - reAgmM α) * a) * reAgmLHat L α) by ring, hmul]

/-- Lemma A.6 (`c > f lemma`): for `0 < μ < L`, `L`-smooth `μ`-strongly convex `f`, and relative
error `α ∈ [0, 1 / 2)`, the minimal value `(reAgmPsi ... k).c` upper-bounds `f (x^k)` for all
`k`. -/
theorem reAgm_c_ge_f {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {L μ α : ℝ} (x₀ : E)
    (hμ : 0 < μ) (hμL : μ < L) (hα : α < 1 / 2)
    (hf : IsSmoothStronglyConvex μ L f g)
    (herr : HasRelativeError α g gTilde) :
    ∀ k : ℕ, f (reAgmX L μ x₀ α gTilde k) ≤ (reAgmPsi f g gTilde L μ x₀ α k).c := by
  have hL : 0 < L := by linarith
  have ha_pos := reAgmA_pos hL hμ herr.alpha_nonneg hα
  have ha_lt1 := reAgmA_lt_one hμ hμL herr.alpha_nonneg hα
  intro k
  induction k with
  | zero => rw [reAgmX_zero, reAgmPsi_zero]
  | succ k ih =>
    set a := reAgmA L μ α
    set ψk := reAgmPsi f g gTilde L μ x₀ α k
    set xk := reAgmX L μ x₀ α gTilde k
    set uk := reAgmU L μ x₀ α gTilde k
    set yk := reAgmY L μ x₀ α gTilde k
    set φ := lowerBoundQuad f g gTilde μ α yk
    have hμne : μ ≠ 0 := ne_of_gt hμ
    have hc_eq : (reAgmPsi f g gTilde L μ x₀ α (k + 1)).c =
        (1 - a) * ψk.c + a * (f yk - reAgmS α / (2 * μ) * ‖g yk‖ ^ 2) +
        a * (1 - a) / 2 * (μ * ‖yk - uk - μ⁻¹ • gTilde yk‖ ^ 2) := by
      change (1 - a) * ψk.c + a * φ.c +
        ((1 - a) * a * ψk.κ * φ.κ) / (2 * ((1 - a) * ψk.κ + a * φ.κ)) * ‖ψk.u - φ.u‖ ^ 2 = _
      rw [reAgmPsi_κ_eq, lowerBoundQuad_κ, show (1 - a) * μ + a * μ = μ by ring,
        lowerBoundQuad_c, lowerBoundQuad_u, reAgmPsi_u_eq f g gTilde hμne x₀ α k,
        show (1 + α) ^ 2 + α ^ 2 = reAgmS α by rw [reAgmS_def]; ring,
        show ‖uk - (yk - μ⁻¹ • gTilde yk)‖ = ‖yk - uk - μ⁻¹ • gTilde yk‖ by
          rw [show uk - (yk - μ⁻¹ • gTilde yk) = -(yk - uk - μ⁻¹ • gTilde yk) by abel, norm_neg]]
      field_simp [hμne]
    have hconv : f yk + ⟪g yk, xk - yk⟫ ≤ ψk.c :=
      (hf.convex_ineq (le_of_lt hμ) yk xk).trans ih
    have h1 := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 1 - a)
    have h2 := mul_le_mul_of_nonneg_left (reAgm_norm_inexact_lower hμ herr uk yk)
      (by nlinarith : 0 ≤ a * (1 - a) / 2)
    have hlin := reAgmY_inner_cancel L μ x₀ α g gTilde k (by linarith)
    have hq := reAgm_quad_cancel hL hμ herr.alpha_nonneg hα
    have hcoef : (1 - a) * (f yk + ⟪g yk, xk - yk⟫) +
        a * (f yk - reAgmS α / (2 * μ) * ‖g yk‖ ^ 2) +
        a * (1 - a) / 2 * (2 * ⟪g yk, uk - yk⟫ + reAgmM α / μ * ‖g yk‖ ^ 2) =
        f yk - 1 / (2 * reAgmLHat L α) * ‖g yk‖ ^ 2 := by
      calc _ = f yk + ((1 - a) * ⟪g yk, xk - yk⟫ + a * (1 - a) * ⟪g yk, uk - yk⟫) +
            (-(a * (reAgmS α / (2 * μ))) + a * (1 - a) / 2 * (reAgmM α / μ)) * ‖g yk‖ ^ 2 := by
            ring
        _ = f yk - 1 / (2 * reAgmLHat L α) * ‖g yk‖ ^ 2 := by rw [hlin, hq]; ring
    have hgd : f (reAgmX L μ x₀ α gTilde (k + 1)) ≤
        f yk - 1 / (2 * reAgmLHat L α) * ‖g yk‖ ^ 2 := by
      rw [reAgmX_succ]; exact gd_step_alpha hL hf.smooth herr yk
    linarith [hc_eq, h1, h2, hcoef, hgd]

/-- Lemma A.7 (`upper bound for lemma`): for `2 μ`-strongly convex `f`, `0 < μ < L`, and relative
error `α ∈ [0, 1 / 2)`, `ψ^k(x) ≤ λ_k ψ^0(x) + (1 - λ_k) f(x)` for all `k` and `x`. -/
theorem reAgm_psi_upper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {L μ α : ℝ} (x₀ : E)
    (hμ : 0 < μ) (hμL : μ < L) (hα : α < 1 / 2)
    (hconv : ∀ x y : E, (2 * μ) / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫)
    (herr : HasRelativeError α g gTilde) :
    ∀ k : ℕ, ∀ x : E,
      (reAgmPsi f g gTilde L μ x₀ α k).eval x ≤
        reAgmLambda L μ α k * (reAgmPsi f g gTilde L μ x₀ α 0).eval x +
        (1 - reAgmLambda L μ α k) * f x := by
  have hL : 0 < L := by linarith
  have ha_pos := reAgmA_pos hL hμ herr.alpha_nonneg hα
  have ha_lt1 := reAgmA_lt_one hμ hμL herr.alpha_nonneg hα
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [reAgmPsi_eval_succ f g gTilde (ne_of_gt hμ) x₀ α k x, reAgmLambda_succ]
    have h1 := mul_le_mul_of_nonneg_left (ih x) (by linarith : 0 ≤ 1 - reAgmA L μ α)
    have h2 := mul_le_mul_of_nonneg_left
      (lower_bound_psi hμ hconv herr (reAgmY L μ x₀ α gTilde k) x) (le_of_lt ha_pos)
    linarith

/-! ### Theorem 1: Optimal accelerated rate under small relative error -/

private theorem reAgm_estimating_seq_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g gTilde : E → E} {μ L α ρ : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα : α < 1 / 2)
    (hf : IsSmoothStronglyConvex μ L f g) (hmin : IsMinOn f univ xStar)
    (herr : HasRelativeError α g gTilde) (hρ : ρ ≤ reAgmA L (μ / 2) α) (N : ℕ) :
    f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 * (1 - ρ) ^ N := by
  have hμ' : 0 < μ / 2 := by linarith
  have hμ'L : μ / 2 < L := by linarith
  have hconv2 : ∀ x y : E, (2 * (μ / 2)) / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫ := by
    intro x y; simpa [show (2 * (μ / 2)) / 2 = μ / 2 by ring] using hf.strongConvex x y
  have hcf := reAgm_c_ge_f x₀ hμ' hμ'L hα (isSmoothStronglyConvex_mono_mu (by linarith) hf) herr N
  have hup := reAgm_psi_upper_bound x₀ hμ' hμ'L hα hconv2 herr N
  have hκ : 0 ≤ (reAgmPsi f g gTilde L (μ / 2) x₀ α N).κ := by
    rw [reAgmPsi_κ_eq]; linarith
  have hmain := conv_lemma (reAgmLambda L (μ / 2) α N)
    (reAgmPsi f g gTilde L (μ / 2) x₀ α 0) (reAgmPsi f g gTilde L (μ / 2) x₀ α N)
    f (reAgmX L (μ / 2) x₀ α gTilde N) xStar hκ hcf hup
  have hψ0 : (reAgmPsi f g gTilde L (μ / 2) x₀ α 0).eval xStar - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 := by
    simp only [reAgmPsi_zero, QuadFunc.eval_apply]
    rw [norm_sub_rev xStar x₀]
    nlinarith [hf.sub_le_half_mul_norm_sq_of_isMin hmin x₀, sq_nonneg ‖x₀ - xStar‖]
  have h1ma_nn : 0 ≤ 1 - reAgmA L (μ / 2) α := by
    linarith [reAgmA_lt_one hμ' hμ'L herr.alpha_nonneg hα]
  have hlam_nn : 0 ≤ reAgmLambda L (μ / 2) α N := by
    rw [reAgmLambda_def]; exact pow_nonneg h1ma_nn N
  have hlam_le : reAgmLambda L (μ / 2) α N ≤ (1 - ρ) ^ N := by
    rw [reAgmLambda_def]; exact pow_le_pow_left₀ h1ma_nn (by linarith) N
  have hR_nn : 0 ≤ L * ‖x₀ - xStar‖ ^ 2 := by
    have hL : 0 < L := by linarith
    positivity
  calc f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar
      ≤ reAgmLambda L (μ / 2) α N *
          ((reAgmPsi f g gTilde L (μ / 2) x₀ α 0).eval xStar - f xStar) := hmain
    _ ≤ reAgmLambda L (μ / 2) α N * (L * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hψ0 hlam_nn
    _ ≤ (1 - ρ) ^ N * (L * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_le hR_nn
    _ = L * ‖x₀ - xStar‖ ^ 2 * (1 - ρ) ^ N := by ring

/-- Theorem 1 (`nesterov acc corrected convergence`): if `f` is `L`-smooth and `μ`-strongly
convex (`0 < μ ≤ L`), `xStar` minimizes `f`, and `gTilde` has relative error
`α < (√2 - 1) / (18 √2) * √(μ / L)`, then Algorithm 1 with parameters `(L, μ / 2, x₀, α)`
satisfies `f(x^N) - f(x*) ≤ L ‖x₀ - x*‖² (1 - 1 / (10 √2) √(μ / L))^N`. -/
theorem nesterov_acc_corrected_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsSmoothStronglyConvex μ L f g)
    (hmin : IsMinOn f univ xStar) (herr : HasRelativeError α g gTilde)
    (hα : α < (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) * Real.sqrt (μ / L)) (N : ℕ) :
    f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 * (1 - 1 / (10 * Real.sqrt 2) * Real.sqrt (μ / L)) ^ N := by
  have hL : 0 < L := by linarith
  have hsqrt_div : Real.sqrt ((μ / 2) / L) = Real.sqrt (μ / L) / Real.sqrt 2 := by
    rw [show (μ / 2) / L = (μ / L) / 2 by ring, Real.sqrt_div (le_of_lt (div_pos hμ hL))]
  have hα_le : α ≤ (Real.sqrt 2 - 1) / 18 * Real.sqrt ((μ / 2) / L) := by
    rw [hsqrt_div]; linarith [show (Real.sqrt 2 - 1) / 18 * (Real.sqrt (μ / L) / Real.sqrt 2) =
      (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) * Real.sqrt (μ / L) by ring]
  have ha_ge : 1 / (10 * Real.sqrt 2) * Real.sqrt (μ / L) ≤ reAgmA L (μ / 2) α := by
    have h := reAgmA_ge_sqrt (by linarith) (by linarith) herr.alpha_nonneg hα_le
    rw [hsqrt_div] at h
    linarith [show 1 / 10 * (Real.sqrt (μ / L) / Real.sqrt 2) =
      1 / (10 * Real.sqrt 2) * Real.sqrt (μ / L) by ring]
  have hα_half : α < 1 / 2 := by
    have hsqrt_le : Real.sqrt (μ / L) ≤ 1 := by
      calc Real.sqrt (μ / L) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_one hL).mpr hμL)
        _ = 1 := Real.sqrt_one
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h3 : 0 ≤ (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) := by
      have : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      positivity
    nlinarith [Real.sqrt_nonneg (μ / L)]
  exact reAgm_estimating_seq_bound hμ hμL hα_half hf hmin herr ha_ge N

/-! ### Theorem 2: Interpolated rate for `α = (1 / 3) (μ / L)^(1 / 2 - τ)` -/

private theorem reAgmA_half_ge_seven_hundredths {L μ τ α : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ) ≤ reAgmA L (μ / 2) α := by
  obtain ⟨hL, hr_pos, _, hα0, hα_le, hα_half, hpow_sq, hpow_prod, hpow2_le⟩ :=
    reAgm_tau_params hμ hμL hτ0 hτ1 hα
  apply reAgmA_ge_of_quad_le hL (by linarith) hα0 hα_half
  have hsm : reAgmS α - reAgmM α ≤ 14 / 3 * α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have hterm2 : (reAgmS α - reAgmM α) * (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ≤
      49 / 450 * (μ / L) := by
    have h1 := mul_le_mul_of_nonneg_right hsm
      (by positivity : 0 ≤ 7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ))
    have h2 : 14 / 3 * α * (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) = 49 / 450 * (μ / L) := by
      rw [hα]
      calc 14 / 3 * (1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) *
              (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ))
          = 49 / 450 * ((μ / L) ^ ((1 : ℝ) / 2 - τ) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) := by ring
        _ = 49 / 450 * (μ / L) := by rw [hpow_prod]
    linarith
  have hsq_le : (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤ 49 / 10000 * (μ / L) := by
    rw [mul_pow, hpow_sq]; nlinarith
  have hq_eq : reAgmQ L (μ / 2) α = (μ / L) / 2 * ((1 - α) ^ 3 / (1 + α)) := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]; ring
  have hm_pos : 0 < reAgmM α := by rw [reAgmM_def]; linarith
  rcases le_or_gt α (3 / 10) with hα3 | hα3
  · have hq : 343 / 2600 * (μ / L) ≤ reAgmQ L (μ / 2) α := by
      rw [hq_eq]
      have hfac := ratio_factor_ge hα0 hα3 (by norm_num : (3 : ℝ) / 10 < 1)
      have hnum : (343 : ℝ) / 1300 ≤ (1 - 3 / 10) ^ 3 / (1 + 3 / 10) := by norm_num
      nlinarith
    have hm : reAgmM α ≤ 1 := by rw [reAgmM_def]; linarith
    have ht1 : reAgmM α * (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤ 49 / 10000 * (μ / L) :=
      calc _ ≤ 1 * (49 / 10000 * (μ / L)) := mul_le_mul hm hsq_le (sq_nonneg _) zero_le_one
        _ = 49 / 10000 * (μ / L) := one_mul _
    linarith
  · have hq : 1 / 9 * (μ / L) ≤ reAgmQ L (μ / 2) α := by
      rw [hq_eq]
      have hfac := ratio_factor_ge hα0 hα_le (by norm_num : (1 : ℝ) / 3 < 1)
      have hnum : (2 : ℝ) / 9 ≤ (1 - 1 / 3) ^ 3 / (1 + 1 / 3) := by norm_num
      nlinarith
    have hm : reAgmM α ≤ 2 / 5 := by rw [reAgmM_def]; linarith
    have ht1 : reAgmM α * (7 / 100 * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤
        2 / 5 * (49 / 10000 * (μ / L)) :=
      mul_le_mul hm hsq_le (sq_nonneg _) (by norm_num)
    linarith

private theorem reAgmA_half_ge_target_of_le_quarter {L μ τ α : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hr4 : μ / L ≤ 1 / 4) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ) ≤ reAgmA L (μ / 2) α := by
  obtain ⟨hL, hr_pos, _, hα0, hα_le, hα_half, hpow_sq, hpow_prod, hpow2_le⟩ :=
    reAgm_tau_params hμ hμL hτ0 hτ1 hα
  apply reAgmA_ge_of_quad_le hL (by linarith) hα0 hα_half
  have hc_sq : (1 / (10 * Real.sqrt 2)) ^ 2 = 1 / 200 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc_lt : 1 / (10 * Real.sqrt 2) < 70711 / 1000000 := by
    have hsq2 : (100000 : ℝ) / 70711 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hsm : reAgmS α - reAgmM α ≤ 14 / 3 * α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have hterm2 : (reAgmS α - reAgmM α) *
      (1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ≤
      14 / 9 * (70711 / 1000000) * (μ / L) := by
    have h1 := mul_le_mul_of_nonneg_right hsm
      (by positivity : 0 ≤ 1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ))
    have h2 : 14 / 3 * α * (1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) =
        14 / 9 * (1 / (10 * Real.sqrt 2)) * (μ / L) := by
      rw [hα]
      calc 14 / 3 * (1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) *
              (1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ))
          = 14 / 9 * (1 / (10 * Real.sqrt 2)) *
              ((μ / L) ^ ((1 : ℝ) / 2 - τ) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) := by ring
        _ = 14 / 9 * (1 / (10 * Real.sqrt 2)) * (μ / L) := by rw [hpow_prod]
    nlinarith
  have hq_eq : reAgmQ L (μ / 2) α = (μ / L) / 2 * ((1 - α) ^ 3 / (1 + α)) := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]; ring
  rcases le_or_gt α (1 / 4) with hα4 | hα4
  · have hq : 27 / 160 * (μ / L) ≤ reAgmQ L (μ / 2) α := by
      rw [hq_eq]
      have hfac := ratio_factor_ge hα0 hα4 (by norm_num : (1 : ℝ) / 4 < 1)
      have hnum : (27 : ℝ) / 80 ≤ (1 - 1 / 4) ^ 3 / (1 + 1 / 4) := by norm_num
      nlinarith
    have hm : reAgmM α ≤ 1 := by rw [reAgmM_def]; linarith
    have hsq_le : (1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤
        1 / 200 * (μ / L) := by rw [mul_pow, hc_sq, hpow_sq]; nlinarith
    have ht1 := mul_le_mul hm hsq_le (sq_nonneg _) zero_le_one
    linarith
  · have hq : 1 / 9 * (μ / L) ≤ reAgmQ L (μ / 2) α := by
      rw [hq_eq]
      have hfac := ratio_factor_ge hα0 hα_le (by norm_num : (1 : ℝ) / 3 < 1)
      have hnum : (2 : ℝ) / 9 ≤ (1 - 1 / 3) ^ 3 / (1 + 1 / 3) := by norm_num
      nlinarith
    have hm : reAgmM α ≤ 1 / 2 := by rw [reAgmM_def]; linarith
    have hpow1_gt : 3 / 4 < (μ / L) ^ ((1 : ℝ) / 2 - τ) := by linarith
    have hpow1_sq_gt : 9 / 16 < (μ / L) ^ (1 - 2 * τ) := by
      have hsq : ((μ / L) ^ ((1 : ℝ) / 2 - τ)) ^ 2 = (μ / L) ^ (1 - 2 * τ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
        congr 1; push_cast; ring
      rw [← hsq]; nlinarith
    have hpow2_lt : (μ / L) ^ (2 * τ) < 4 / 9 := by
      have hsplit : (μ / L) ^ (2 * τ) * (μ / L) ^ (1 - 2 * τ) = μ / L := by
        rw [← Real.rpow_add hr_pos, show 2 * τ + (1 - 2 * τ) = 1 by ring, Real.rpow_one]
      have hnn : 0 ≤ (μ / L) ^ (2 * τ) := by positivity
      nlinarith
    have hsq_le : (1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ 2 ≤
        1 / 200 * (4 / 9 * (μ / L)) := by rw [mul_pow, hc_sq, hpow_sq]; nlinarith
    have ht1 := mul_le_mul hm hsq_le (sq_nonneg _) (by norm_num)
    linarith

private theorem reAgmA_half_lt_fifth_of_ge_quarter {L μ τ α : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hr4 : 1 / 4 ≤ μ / L) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    reAgmA L (μ / 2) α < 1 / 5 := by
  obtain ⟨hL, hr_pos, hr_le, hα0, hα_le, hα_half, _, _, _⟩ :=
    reAgm_tau_params hμ hμL hτ0 hτ1 hα
  have hsqrt_le : Real.sqrt (μ / L) ≤ (μ / L) ^ ((1 : ℝ) / 2 - τ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le (by linarith)
  have hhalf_le : 1 / 2 ≤ Real.sqrt (μ / L) := by
    rw [← sqrt_quarter_eq_half]; exact Real.sqrt_le_sqrt hr4
  have hα_ge : 1 / 6 ≤ α := by rw [hα]; linarith
  have hr_le_sq : μ / L ≤ 9 * α ^ 2 := by
    have h1 : Real.sqrt (μ / L) ≤ 3 * α := by rw [hα]; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (le_of_lt hr_pos)] at h2; linarith
  apply reAgmA_lt_of_quad_gt hL (by linarith) hα0 hα_half (by norm_num)
  have hfac : (1 - α) ^ 3 / (1 + α) ≤ 125 / 252 := by
    have h1 := ratio_factor_ge (by norm_num : (0 : ℝ) ≤ 1 / 6) hα_ge (by linarith)
    have hnum : (1 - (1 : ℝ) / 6) ^ 3 / (1 + 1 / 6) = 125 / 252 := by norm_num
    linarith
  have hq : reAgmQ L (μ / 2) α ≤ 125 / 168 * α := by
    rw [reAgmQ_eq_ratio (ne_of_gt hL) (by linarith)]
    have hfac_nn : 0 ≤ (1 - α) ^ 3 / (1 + α) := by
      have h1 : 0 < 1 - α := by linarith
      have h2 : 0 < 1 + α := by linarith
      positivity
    calc (μ / 2) / L * ((1 - α) ^ 3 / (1 + α))
        = (μ / L) / 2 * ((1 - α) ^ 3 / (1 + α)) := by ring
      _ ≤ 9 / 2 * α ^ 2 * (125 / 252) :=
          mul_le_mul (by linarith) hfac hfac_nn (by positivity)
      _ ≤ 9 / 2 * (1 / 3 * α) * (125 / 252) := by
          have : α ^ 2 ≤ 1 / 3 * α := by nlinarith
          nlinarith
      _ = 125 / 168 * α := by ring
  have hm_pos : 0 < reAgmM α := by rw [reAgmM_def]; linarith
  have hsm_ge : 4 * α ≤ reAgmS α - reAgmM α := by rw [reAgmS_def, reAgmM_def]; nlinarith
  have hα_pos : 0 < α := by linarith
  linarith [show 0 < reAgmM α * (1 / 5 : ℝ) ^ 2 by positivity,
    show 125 / 168 * α < 4 * α * (1 / 5 : ℝ) by linarith,
    show 4 * α * (1 / 5 : ℝ) ≤ (reAgmS α - reAgmM α) * (1 / 5 : ℝ) by linarith]

private theorem reAgm_lyapunov_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα : α < 1 / 2)
    (hf : IsSmoothStronglyConvex μ L f g) (hmin : IsMinOn f univ xStar)
    (herr : HasRelativeError α g gTilde) (k : ℕ) :
    let μ' := μ / 2
    let a := reAgmA L μ' α
    let x := reAgmX L μ' x₀ α gTilde k
    let u := reAgmU L μ' x₀ α gTilde k
    let y := reAgmY L μ' x₀ α gTilde k
    let xN := reAgmX L μ' x₀ α gTilde (k + 1)
    let uN := reAgmU L μ' x₀ α gTilde (k + 1)
    (f xN - f xStar + μ' / 2 * ‖uN - xStar‖ ^ 2) ≤
      (1 - a) * (f x - f xStar + μ' / 2 * ‖u - xStar‖ ^ 2) -
      a * (μ / 4) * ‖y - xStar‖ ^ 2 - (1 - a) * (μ / 2) * ‖x - y‖ ^ 2 := by
  intro μ' a x u y xN uN
  have hL : 0 < L := by linarith
  have hμ' : 0 < μ' := by dsimp only [μ']; linarith
  have hμ'L : μ' < L := by dsimp only [μ']; linarith
  have hμ'ne : μ' ≠ 0 := ne_of_gt hμ'
  have ha_pos : 0 < a := reAgmA_pos hL hμ' herr.alpha_nonneg hα
  have ha_lt1 : a < 1 := reAgmA_lt_one hμ' hμ'L herr.alpha_nonneg hα
  have h1ma : 0 < 1 - a := by linarith
  set w : E := y - μ'⁻¹ • gTilde y
  have huN_norm : μ' / 2 * ‖uN - xStar‖ ^ 2 =
      (1 - a) * (μ' / 2 * ‖u - xStar‖ ^ 2) +
      a * (μ' / 2 * ‖w - xStar‖ ^ 2) -
      a * (1 - a) / 2 * (μ' * ‖y - u - μ'⁻¹ • gTilde y‖ ^ 2) := by
    have huN_eq : uN = (1 - a) • u + a • w := by
      simp only [uN, u, y, a, w, reAgmU_succ, smul_sub, smul_smul, show a * μ'⁻¹ = a / μ' by ring]
      abel
    have hpsi := psi_comb (QuadFunc.mk 0 μ' u) (QuadFunc.mk 0 μ' w) (1 - a) a (by
      simp only; rw [show (1 - a) * μ' + a * μ' = μ' by ring]; exact hμ'ne) xStar
    simp only [QuadFunc.eval_apply, zero_add, mul_zero] at hpsi
    have hκ3 : (1 - a) * μ' + a * μ' = μ' := by ring
    have hw3 : ((1 - a) * μ' + a * μ')⁻¹ • (((1 - a) * μ') • u + (a * μ') • w) = uN := by
      rw [hκ3, huN_eq, smul_add, smul_smul, smul_smul,
        show μ'⁻¹ * ((1 - a) * μ') = 1 - a by field_simp [hμ'ne],
        show μ'⁻¹ * (a * μ') = a by field_simp [hμ'ne]]
    rw [hw3, hκ3, norm_sub_rev xStar u, norm_sub_rev xStar w, norm_sub_rev xStar uN,
      show ‖u - w‖ = ‖y - u - μ'⁻¹ • gTilde y‖ by
        rw [show u - w = -(y - u - μ'⁻¹ • gTilde y) by simp only [w]; abel, norm_neg],
      show (1 - a) * a * μ' * μ' / (2 * μ') = a * (1 - a) / 2 * μ' by field_simp [hμ'ne]] at hpsi
    linarith
  have hgd : f xN - f xStar ≤ (f y - f xStar) - 1 / (2 * reAgmLHat L α) * ‖g y‖ ^ 2 := by
    have h := gd_step_alpha hL hf.smooth herr y
    rw [show xN = y - reAgmH L α • gTilde y from reAgmX_succ L μ' x₀ α gTilde k]; linarith
  have hsc_xy : f y - f xStar ≤ (f x - f xStar) - ⟪g y, x - y⟫ - μ / 2 * ‖x - y‖ ^ 2 := by
    linarith [hf.strongConvex y x]
  have hsharp' : f y - f xStar + μ' / 2 * ‖w - xStar‖ ^ 2 ≤
      reAgmS α / (2 * μ') * ‖g y‖ ^ 2 - μ / 4 * ‖y - xStar‖ ^ 2 := by
    have hsharp : f y - f xStar + μ' / 2 * ‖xStar - w‖ ^ 2 ≤
        (1 + α) ^ 2 / (2 * μ') * ‖g y‖ ^ 2 - (1 + 3 * α) * μ / 4 * ‖y - xStar‖ ^ 2 :=
      lower_bound_psi_sharpened hμ hf hmin herr y
    have hα2 : (1 + α) ^ 2 ≤ reAgmS α := by rw [reAgmS_def]; nlinarith [herr.alpha_nonneg]
    have h1 : (1 + α) ^ 2 / (2 * μ') * ‖g y‖ ^ 2 ≤ reAgmS α / (2 * μ') * ‖g y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα2 (by positivity)) (sq_nonneg _)
    have h2 : μ / 4 * ‖y - xStar‖ ^ 2 ≤ (1 + 3 * α) * μ / 4 * ‖y - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [herr.alpha_nonneg]) (sq_nonneg _)
    rw [norm_sub_rev w xStar]
    linarith [hsharp, h1, h2]
  have hstep2 := mul_le_mul_of_nonneg_left hsc_xy (le_of_lt h1ma)
  have hstep3 := mul_le_mul_of_nonneg_left hsharp' (le_of_lt ha_pos)
  have hstep4 := mul_le_mul_of_nonneg_left (reAgm_norm_inexact_lower hμ' herr u y)
    (by nlinarith : 0 ≤ a * (1 - a) / 2)
  have hlin := reAgmY_inner_cancel L μ' x₀ α g gTilde k (by linarith)
  have hq := reAgm_quad_cancel hL hμ' herr.alpha_nonneg hα
  have hcomb : (1 - a) * (f x - f xStar - ⟪g y, x - y⟫ - μ / 2 * ‖x - y‖ ^ 2) +
      a * (reAgmS α / (2 * μ') * ‖g y‖ ^ 2 - μ / 4 * ‖y - xStar‖ ^ 2) -
      1 / (2 * reAgmLHat L α) * ‖g y‖ ^ 2 +
      (1 - a) * (μ' / 2 * ‖u - xStar‖ ^ 2) -
      a * (1 - a) / 2 * (2 * ⟪g y, u - y⟫ + reAgmM α / μ' * ‖g y‖ ^ 2) =
      (1 - a) * (f x - f xStar + μ' / 2 * ‖u - xStar‖ ^ 2) -
      a * (μ / 4) * ‖y - xStar‖ ^ 2 - (1 - a) * (μ / 2) * ‖x - y‖ ^ 2 := by
    calc _ = (1 - a) * (f x - f xStar + μ' / 2 * ‖u - xStar‖ ^ 2) -
          a * (μ / 4) * ‖y - xStar‖ ^ 2 - (1 - a) * (μ / 2) * ‖x - y‖ ^ 2 -
          ((1 - a) * ⟪g y, x - y⟫ + a * (1 - a) * ⟪g y, u - y⟫) -
          (-(a * (reAgmS α / (2 * μ'))) + a * (1 - a) / 2 * (reAgmM α / μ') +
            1 / (2 * reAgmLHat L α)) * ‖g y‖ ^ 2 := by ring
      _ = _ := by rw [hlin, hq]; ring
  linarith [huN_norm, hgd, hstep2, hstep3, hstep4, hcomb]

private theorem reAgm_lyapunov_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα : α < 1 / 2)
    (hf : IsSmoothStronglyConvex μ L f g) (hmin : IsMinOn f univ xStar)
    (herr : HasRelativeError α g gTilde) (k : ℕ) :
    let μ' := μ / 2
    let a := reAgmA L μ' α
    let x := reAgmX L μ' x₀ α gTilde k
    let u := reAgmU L μ' x₀ α gTilde k
    let y := reAgmY L μ' x₀ α gTilde k
    f x - f xStar + μ' / 2 * ‖u - xStar‖ ^ 2 ≤
      (L + μ / 2) * ‖y - xStar‖ ^ 2 + (L + μ / (2 * a ^ 2)) * ‖x - y‖ ^ 2 := by
  intro μ' a x u y
  have hL : 0 < L := by linarith
  have hμ' : 0 < μ' := by dsimp only [μ']; linarith
  have ha_pos : 0 < a := reAgmA_pos hL hμ' herr.alpha_nonneg hα
  have hane : a ≠ 0 := ne_of_gt ha_pos
  have hx_bound : f x - f xStar ≤ L * ‖y - xStar‖ ^ 2 + L * ‖x - y‖ ^ 2 := by
    have h2 := norm_add_sq_le_two_mul (y - xStar) (x - y)
    rw [show (y - xStar) + (x - y) = x - xStar by abel] at h2
    linarith [hf.sub_le_half_mul_norm_sq_of_isMin hmin x,
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L / 2)]
  have hu_eq : u - xStar = (y - xStar) - a⁻¹ • (x - y) := by
    have h1 : a • (u - y) = -(x - y) :=
      eq_neg_of_add_eq_zero_right (reAgmY_combo_zero L μ' x₀ α gTilde k (by linarith))
    have h2 : u - y = -(a⁻¹ • (x - y)) := by
      have h3 := congrArg (fun v ↦ a⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hane, one_smul, smul_neg] at h3
      exact h3
    rw [show u - xStar = (y - xStar) + (u - y) by abel, h2, ← sub_eq_add_neg]
  have hu_bound : μ' / 2 * ‖u - xStar‖ ^ 2 ≤
      μ / 2 * ‖y - xStar‖ ^ 2 + μ / (2 * a ^ 2) * ‖x - y‖ ^ 2 := by
    have h1 := norm_sub_sq_le_two_mul (y - xStar) (a⁻¹ • (x - y))
    rw [← hu_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos, mul_pow] at h1
    have hstep := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ μ' / 2)
    have hsimp : μ' / 2 * (2 * ‖y - xStar‖ ^ 2 + 2 * ((a⁻¹) ^ 2 * ‖x - y‖ ^ 2)) =
        μ / 2 * ‖y - xStar‖ ^ 2 + μ / (2 * a ^ 2) * ‖x - y‖ ^ 2 := by
      change (μ / 2) / 2 * _ = _; field_simp [hane]
    linarith
  linarith

private theorem reAgm_tau_lyapunov_coeffs {L μ τ α : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hr4 : 1 / 4 < μ / L) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) :
    let a := reAgmA L (μ / 2) α
    let p := (μ / L) ^ ((1 : ℝ) / 2 + τ)
    let δ := 49 / 66000 * p
    0 ≤ δ ∧
      δ * (L + μ / 2) ≤ a * (μ / 4) ∧
      δ * (L + μ / (2 * a ^ 2)) ≤ (1 - a) * (μ / 2) ∧
      1 / (10 * Real.sqrt 2) * p ≤ a + δ ∧
      0 ≤ 1 - (a + δ) := by
  intro a p δ
  obtain ⟨hL, hr_pos, hr_le, hα0, _, hα_half, _, _, _⟩ :=
    reAgm_tau_params hμ hμL hτ0 hτ1 hα
  set r := μ / L
  have ha_ge : 7 / 100 * p ≤ a := reAgmA_half_ge_seven_hundredths hμ hμL hτ0 hτ1 hα
  have ha_lt5 : a < 1 / 5 := reAgmA_half_lt_fifth_of_ge_quarter hμ hμL (le_of_lt hr4) hτ0 hτ1 hα
  have ha_pos : 0 < a := reAgmA_pos hL (by linarith) hα0 hα_half
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hr_pos _
  have hp_ge_r : r ≤ p := by
    have h1 : r ^ (1 : ℝ) ≤ r ^ ((1 : ℝ) / 2 + τ) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le (by linarith)
    rwa [Real.rpow_one] at h1
  have hp_le1 : p ≤ 1 := Real.rpow_le_one (le_of_lt hr_pos) hr_le (by linarith)
  have hδ_nn : 0 ≤ δ := by positivity
  have hμ_eq : μ = r * L := by simp only [r]; field_simp [ne_of_gt hL]
  have hcoef_y : δ * (L + μ / 2) ≤ a * (μ / 4) := by
    rw [hμ_eq]
    have h1 : δ * (L + r * L / 2) ≤ δ * (3 / 2 * L) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ_nn
    have h2 : 7 / 1600 * p * L ≤ a * (r * L / 4) :=
      calc 7 / 1600 * p * L = (7 / 100 * p) * (1 / 16 * L) := by ring
        _ ≤ a * (r * L / 4) := mul_le_mul ha_ge (by nlinarith) (by positivity) (le_of_lt ha_pos)
    have h3 : δ * (3 / 2 * L) ≤ 7 / 1600 * p * L := by
      change 49 / 66000 * p * (3 / 2 * L) ≤ _; nlinarith
    linarith
  have hcoef_xy : δ * (L + μ / (2 * a ^ 2)) ≤ (1 - a) * (μ / 2) := by
    rw [hμ_eq, show δ * (L + r * L / (2 * a ^ 2)) = δ * L * (2 * a ^ 2 + r) / (2 * a ^ 2) by
      field_simp [ne_of_gt ha_pos], div_le_iff₀ (by positivity)]
    have h2a2_le : 2 * a ^ 2 + r ≤ 33 / 25 * r := by nlinarith
    have hLHS : δ * L * (2 * a ^ 2 + r) ≤ 49 / 50000 * p * r * L :=
      calc δ * L * (2 * a ^ 2 + r) ≤ δ * L * (33 / 25 * r) :=
            mul_le_mul_of_nonneg_left h2a2_le (by positivity)
        _ = 49 / 50000 * p * r * L := by change 49 / 66000 * p * L * (33 / 25 * r) = _; ring
    have hsq_ge : 49 / 40000 * p ≤ a ^ 2 := by
      have : 7 / 400 ≤ a := by nlinarith
      calc 49 / 40000 * p = (7 / 400) * (7 / 100 * p) := by ring
        _ ≤ a * a := mul_le_mul this ha_ge (by positivity) (le_of_lt ha_pos)
        _ = a ^ 2 := (sq a).symm
    have hRHS : 49 / 50000 * p * r * L ≤ (1 - a) * (r * L / 2) * (2 * a ^ 2) :=
      calc 49 / 50000 * p * r * L = (4 / 5 * (49 / 40000 * p)) * (r * L) := by ring
        _ ≤ ((1 - a) * a ^ 2) * (r * L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hsq_ge (by positivity) (by linarith)) (by positivity)
        _ = (1 - a) * (r * L / 2) * (2 * a ^ 2) := by ring
    linarith
  have hrate : 1 / (10 * Real.sqrt 2) * p ≤ a + δ := by
    have hnum : 1 / (10 * Real.sqrt 2) ≤ 4669 / 66000 := by
      have hsq2 : (6600 : ℝ) / 4669 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_iff₀ (by positivity)]; linarith
    have hsum : 4669 / 66000 * p ≤ a + δ := by change _ ≤ a + 49 / 66000 * p; linarith
    nlinarith
  have h1mad_nn : 0 ≤ 1 - (a + δ) := by change 0 ≤ 1 - (a + 49 / 66000 * p); nlinarith
  exact ⟨hδ_nn, hcoef_y, hcoef_xy, hrate, h1mad_nn⟩

/-- Theorem 2 (`nesterov acc corrected convergence tau`): if `f` is `L`-smooth and `μ`-strongly
convex (`0 < μ ≤ L`), `xStar` minimizes `f`, `0 ≤ τ ≤ 1 / 2`, and `gTilde` has relative error
`α = (1 / 3) (μ / L)^(1 / 2 - τ)`, then Algorithm 1 with parameters `(L, μ / 2, x₀, α)` satisfies
`f(x^N) - f(x*) ≤ L ‖x₀ - x*‖² (1 - 1 / (10 √2) (μ / L)^(1 / 2 + τ))^N`. -/
theorem nesterov_acc_corrected_convergence_tau {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g gTilde : E → E} {μ L τ α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsSmoothStronglyConvex μ L f g)
    (hmin : IsMinOn f univ xStar) (herr : HasRelativeError α g gTilde)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hα : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - τ)) (N : ℕ) :
    f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 *
        (1 - 1 / (10 * Real.sqrt 2) * (μ / L) ^ ((1 : ℝ) / 2 + τ)) ^ N := by
  obtain ⟨_, _, _, _, _, hα_half, _, _, _⟩ := reAgm_tau_params hμ hμL hτ0 hτ1 hα
  rcases le_or_gt (μ / L) (1 / 4) with hr4 | hr4
  · exact reAgm_estimating_seq_bound hμ hμL hα_half hf hmin herr
      (reAgmA_half_ge_target_of_le_quarter hμ hμL hr4 hτ0 hτ1 hα) N
  · set a := reAgmA L (μ / 2) α
    set p := (μ / L) ^ ((1 : ℝ) / 2 + τ)
    set δ := 49 / 66000 * p
    let V : ℕ → ℝ := fun k ↦
      f (reAgmX L (μ / 2) x₀ α gTilde k) - f xStar +
      (μ / 2) / 2 * ‖reAgmU L (μ / 2) x₀ α gTilde k - xStar‖ ^ 2
    obtain ⟨hδ_nn, hcoef_y, hcoef_xy, hrate, h1mad_nn⟩ :
        0 ≤ δ ∧ δ * (L + μ / 2) ≤ a * (μ / 4) ∧
          δ * (L + μ / (2 * a ^ 2)) ≤ (1 - a) * (μ / 2) ∧
          1 / (10 * Real.sqrt 2) * p ≤ a + δ ∧ 0 ≤ 1 - (a + δ) :=
      reAgm_tau_lyapunov_coeffs hμ hμL hr4 hτ0 hτ1 hα
    have hV_step : ∀ k : ℕ, V (k + 1) ≤ (1 - (a + δ)) * V k := by
      intro k
      have hs : V (k + 1) ≤ (1 - a) * V k -
          a * (μ / 4) * ‖reAgmY L (μ / 2) x₀ α gTilde k - xStar‖ ^ 2 -
          (1 - a) * (μ / 2) *
            ‖reAgmX L (μ / 2) x₀ α gTilde k - reAgmY L (μ / 2) x₀ α gTilde k‖ ^ 2 :=
        reAgm_lyapunov_step (x₀ := x₀) hμ hμL hα_half hf hmin herr k
      have hu : V k ≤ (L + μ / 2) * ‖reAgmY L (μ / 2) x₀ α gTilde k - xStar‖ ^ 2 +
          (L + μ / (2 * a ^ 2)) *
            ‖reAgmX L (μ / 2) x₀ α gTilde k - reAgmY L (μ / 2) x₀ α gTilde k‖ ^ 2 :=
        reAgm_lyapunov_upper (x₀ := x₀) hμ hμL hα_half hf hmin herr k
      have hδV : δ * V k ≤ a * (μ / 4) * ‖reAgmY L (μ / 2) x₀ α gTilde k - xStar‖ ^ 2 +
          (1 - a) * (μ / 2) *
            ‖reAgmX L (μ / 2) x₀ α gTilde k - reAgmY L (μ / 2) x₀ α gTilde k‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu hδ_nn
        have hy := mul_le_mul_of_nonneg_right hcoef_y
          (sq_nonneg ‖reAgmY L (μ / 2) x₀ α gTilde k - xStar‖)
        have hxy := mul_le_mul_of_nonneg_right hcoef_xy
          (sq_nonneg ‖reAgmX L (μ / 2) x₀ α gTilde k - reAgmY L (μ / 2) x₀ α gTilde k‖)
        linarith
      linarith
    have hV_ind : ∀ n : ℕ, V n ≤ (1 - (a + δ)) ^ n * V 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc V (n + 1) ≤ (1 - (a + δ)) * V n := hV_step n
          _ ≤ (1 - (a + δ)) * ((1 - (a + δ)) ^ n * V 0) :=
              mul_le_mul_of_nonneg_left ih h1mad_nn
          _ = (1 - (a + δ)) ^ (n + 1) * V 0 := by ring
    have hV0 : V 0 ≤ L * ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [V]; rw [reAgmX_zero, reAgmU_zero]
      nlinarith [hf.sub_le_half_mul_norm_sq_of_isMin hmin x₀, sq_nonneg ‖x₀ - xStar‖]
    have hV0_nn : 0 ≤ V 0 := by
      dsimp only [V]; rw [reAgmX_zero, reAgmU_zero]
      have : f xStar ≤ f x₀ := hmin (mem_univ _)
      have : 0 ≤ (μ / 2) / 2 * ‖x₀ - xStar‖ ^ 2 := by positivity
      linarith
    have hVN_ge : f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤ V N := by
      dsimp only [V]
      have : 0 ≤ (μ / 2) / 2 * ‖reAgmU L (μ / 2) x₀ α gTilde N - xStar‖ ^ 2 := by positivity
      linarith
    have hpow_le : (1 - (a + δ)) ^ N ≤ (1 - 1 / (10 * Real.sqrt 2) * p) ^ N :=
      pow_le_pow_left₀ h1mad_nn (by linarith) N
    calc f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar
        ≤ V N := hVN_ge
      _ ≤ (1 - (a + δ)) ^ N * V 0 := hV_ind N
      _ ≤ (1 - 1 / (10 * Real.sqrt 2) * p) ^ N * V 0 :=
          mul_le_mul_of_nonneg_right hpow_le hV0_nn
      _ ≤ (1 - 1 / (10 * Real.sqrt 2) * p) ^ N * (L * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV0 (pow_nonneg (by linarith) N)
      _ = L * ‖x₀ - xStar‖ ^ 2 * (1 - 1 / (10 * Real.sqrt 2) * p) ^ N := mul_comm _ _

/-! ### Remark 2: Endpoint specializations `τ = 0` and `τ = 1 / 2` -/

/-- Remark 2, Item 1 (`nesterov conv tau remark` at `τ = 0`): for `α = (1 / 3) √(μ / L)`,
Algorithm 1 achieves the optimal accelerated rate `1 - 1 / (10 √2) √(μ / L)`. -/
theorem nesterov_conv_tau_remark_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsSmoothStronglyConvex μ L f g)
    (hmin : IsMinOn f univ xStar) (herr : HasRelativeError α g gTilde)
    (hα : α = 1 / 3 * Real.sqrt (μ / L)) (N : ℕ) :
    f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 * (1 - 1 / (10 * Real.sqrt 2) * Real.sqrt (μ / L)) ^ N := by
  have hα' : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - 0) := by
    rw [hα, sub_zero, ← Real.sqrt_eq_rpow]
  have h := nesterov_acc_corrected_convergence_tau (x₀ := x₀) hμ hμL hf hmin herr
    (le_refl 0) (by norm_num) hα' N
  rwa [add_zero, ← Real.sqrt_eq_rpow] at h

/-- Remark 2, Item 2 (`nesterov conv tau remark` at `τ = 1 / 2`): for `α = 1 / 3`, Algorithm 1
maintains linear convergence with gradient-descent rate `1 - 1 / (10 √2) (μ / L)`. -/
theorem nesterov_conv_tau_remark_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g gTilde : E → E} {μ L α : ℝ} {x₀ xStar : E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsSmoothStronglyConvex μ L f g)
    (hmin : IsMinOn f univ xStar) (herr : HasRelativeError α g gTilde)
    (hα : α = 1 / 3) (N : ℕ) :
    f (reAgmX L (μ / 2) x₀ α gTilde N) - f xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 * (1 - 1 / (10 * Real.sqrt 2) * (μ / L)) ^ N := by
  have hα' : α = 1 / 3 * (μ / L) ^ ((1 : ℝ) / 2 - 1 / 2) := by
    rw [hα, sub_self, Real.rpow_zero, mul_one]
  have h := nesterov_acc_corrected_convergence_tau (x₀ := x₀) hμ hμL hf hmin herr
    (by norm_num) (le_refl (1 / 2)) hα' N
  rwa [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one] at h

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-vacuity witness for Theorems 1 and 2: the anisotropic quadratic
`f(x) = 2 (x 0)² + (1 / 2) (x 1)²` on `EuclideanSpace ℝ (Fin 2)` is `1`-strongly convex and
`4`-smooth with unique minimizer `0`, and admits nontrivial relative-error oracles satisfying all
hypotheses of both Theorem 1 (`α₁ = 1 / 200`) and Theorem 2 (`τ = 1 / 4`). -/
theorem minimization_nonvacuity_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g gTilde₁ gTilde₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α₁ α₂ : ℝ),
      IsSmoothStronglyConvex 1 4 f g ∧
      IsMinOn f univ 0 ∧
      HasRelativeError α₁ g gTilde₁ ∧
      α₁ < (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) * Real.sqrt (1 / 4) ∧
      HasRelativeError α₂ g gTilde₂ ∧
      α₂ = 1 / 3 * ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2 - 1 / 4) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * (x 0) ^ 2 + 1 / 2 * (x 1) ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![4 * x 0, x 1]
  let α₁ : ℝ := 1 / 200
  let α₂ : ℝ := 1 / 3 * ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2 - 1 / 4)
  let gTilde₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 + α₁) • g x
  let gTilde₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 + α₂) • g x
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪g x, y⟫ = 4 * x 0 * y 0 + x 1 * y 1 := by
    intro x y; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [g, dotProduct, Fin.sum_univ_two]; ring
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hquad_id : ∀ x y : EuclideanSpace ℝ (Fin 2),
      f y - f x - ⟪g x, y - x⟫ = 2 * (y 0 - x 0) ^ 2 + 1 / 2 * (y 1 - x 1) ^ 2 := by
    intro x y; rw [hinner]; simp only [f, PiLp.sub_apply]; ring
  have hhasGrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (g x)) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : EuclideanSpace ℝ (Fin 2),
        ‖f (x + h) - f x - (innerSL ℝ (g x)) h‖ ≤ 2 * ‖h‖ ^ 2 := by
      intro h
      have h1 : f (x + h) - f x - (innerSL ℝ (g x)) h =
          2 * (h 0) ^ 2 + 1 / 2 * (h 1) ^ 2 := by
        simp only [innerSL_apply_apply]
        have hq := hquad_id x (x + h)
        simp only [add_sub_cancel_left, PiLp.add_apply] at hq
        exact hq
      rw [h1, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm_sq]
      nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (div_pos hc (by norm_num : (0 : ℝ) < 2))] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    calc ‖f (x + h) - f x - (innerSL ℝ (g x)) h‖
        ≤ 2 * ‖h‖ ^ 2 := hrem h
      _ = (2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
          (by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hh]) (norm_nonneg _)
  have hf : IsSmoothStronglyConvex 1 4 f g := by
    refine ⟨hhasGrad, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [hquad_id, hnorm_sq]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    · rw [hquad_id, hnorm_sq]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  have hmin : IsMinOn f univ 0 :=
    isMinOn_iff.mpr fun x _ ↦ by
      simp only [f, WithLp.ofLp_zero, Pi.zero_apply]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have herr1 : HasRelativeError α₁ g gTilde₁ := by
    refine ⟨by norm_num [α₁], by norm_num [α₁], fun x ↦ ?_⟩
    rw [show gTilde₁ x - g x = α₁ • g x by simp only [gTilde₁, add_smul, one_smul,
      add_sub_cancel_left], norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num [α₁])]
  have hα1_lt : α₁ < (Real.sqrt 2 - 1) / (18 * Real.sqrt 2) * Real.sqrt (1 / 4) := by
    rw [sqrt_quarter_eq_half]
    have hsq2_gt : (200 : ℝ) / 164 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    simp only [α₁]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  have hα2_nn : 0 ≤ α₂ := by simp only [α₂]; positivity
  have hα2_lt : α₂ < 1 := by
    have hpow : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2 - 1 / 4) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    simp only [α₂]; linarith
  have herr2 : HasRelativeError α₂ g gTilde₂ := by
    refine ⟨hα2_nn, hα2_lt, fun x ↦ ?_⟩
    rw [show gTilde₂ x - g x = α₂ • g x by simp only [gTilde₂, add_smul, one_smul,
      add_sub_cancel_left], norm_smul, Real.norm_eq_abs, abs_of_nonneg hα2_nn]
  exact ⟨f, g, gTilde₁, gTilde₂, α₁, α₂, hf, hmin, herr1, hα1_lt, herr2, rfl⟩

end Papers.arxiv_2503_06628

end
