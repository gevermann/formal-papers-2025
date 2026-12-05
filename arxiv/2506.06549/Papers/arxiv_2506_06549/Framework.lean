module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ConditionalProbability

/-!
# GeoClip Framework, Coordinate Transformations, and Clipping Distortion Bounds

Formalization of the GeoClip empirical-risk setup, geometry-aware clipping and coordinate
transformation operators, special-case reductions to AdaClip and standard DP-SGD, and the
algebraic decomposition, distortion, scale-factor, and Markov clipping-probability bounds used
in the convergence analysis of GeoClip.

## Main declarations

- `Papers.arxiv_2506_06549.empiricalLoss` and `Papers.arxiv_2506_06549.empiricalGrad`:
  finite-sample empirical risk $f(\theta) = \frac{1}{N} \sum_{k=1}^N f_k(\theta)$ and empirical
  gradient $\nabla f(\theta) = \frac{1}{N} \sum_{k=1}^N \nabla f_k(\theta)$, together with
  Fréchet differentiability (`hasFDerivAt_empiricalLoss`), $L$-smoothness inheritance
  (`hasLipschitzGrad_empiricalLoss`), uniform norm bound (`norm_empiricalGrad_le`), and uniform
  mini-batch expectation and variance identities (`integral_uniformFinMeasure_grad`,
  `integral_uniformFinMeasure_grad_sub_sq`, `integral_uniformFinMeasure_grad_sub_sq_eq_sub`,
  `integral_uniformFinMeasure_grad_sub_sq_le`).
- `Papers.arxiv_2506_06549.clipUnit`: Euclidean unit-ball clipping operator
  $\omega \mapsto \omega / \max(1, \|\omega\|)$, with unit-norm, identity, sphere-projection,
  continuity, and Borel measurability properties (`norm_clipUnit_le_one`,
  `clipUnit_of_norm_le_one`, `norm_clipUnit_of_one_le_norm`, `clipUnit_zero`,
  `continuous_clipUnit`, `measurable_clipUnit`).
- `Papers.arxiv_2506_06549.geoClipForward`, `Papers.arxiv_2506_06549.geoClipNoisy`,
  `Papers.arxiv_2506_06549.geoClipGrad`, `Papers.arxiv_2506_06549.geoClipStep`,
  `Papers.arxiv_2506_06549.clipAnchorResidual`, and `Papers.arxiv_2506_06549.clipDistortion`:
  the transformed gradient $\omega_t = M_t(g_t - a_t)$, noisy clipped transformed gradient
  $\tilde{\omega}_t$, back-transformed privatized gradient $\tilde{g}_t$, parameter update
  $\theta_{t+1} = \theta_t - \eta \tilde{g}_t$, clipped centered residual $c_t$, and clipping
  distortion $\Delta_t = c_t - (g_t - a_t)$, plus diagonal (AdaClip) and isotropic zero-anchor
  (DP-SGD) specializations (`geoClipGrad_diagonal`, `geoClipGrad_scalar_zero`).
- `Papers.arxiv_2506_06549.geoClipGrad_eq_clipAnchorResidual_add` and
  `Papers.arxiv_2506_06549.geoClipGrad_eq_add_clipDistortion_add`: exact decomposition of
  $\tilde{g}_t$ in terms of $c_t$ and $\Delta_t$ when $M_t^{-1} M_t = I_d$.
- `Papers.arxiv_2506_06549.norm_clipDistortion_le_sub`,
  `Papers.arxiv_2506_06549.norm_clipDistortion_le`,
  `Papers.arxiv_2506_06549.norm_clipDistortion_le_mul_sq`,
  `Papers.arxiv_2506_06549.norm_clipDistortion_sq_le_mul_sq`,
  `Papers.arxiv_2506_06549.condExp_norm_clipDistortion_le`, and
  `Papers.arxiv_2506_06549.condExp_norm_clipDistortion_sq_le`: deterministic and conditional
  upper bounds on $\|\Delta_t\|$ and $\|\Delta_t\|^2$.
- `Papers.arxiv_2506_06549.betaScale`, `Papers.arxiv_2506_06549.betaScale_nonneg`, and
  `Papers.arxiv_2506_06549.betaScale_le_of_norm_le`: the clipping-error scale factor $\beta(a)$
  and its bound $\beta(a) \leq 2 G^2 (1 + 3 L \eta)$ when $\|a\| \leq G$.
- `Papers.arxiv_2506_06549.prob_norm_gt_one_le_condExp_sq`,
  `Papers.arxiv_2506_06549.prob_norm_gt_one_le_integral_sq`, and
  `Papers.arxiv_2506_06549.integral_norm_clipDistortion_eq_prob_mul_cond`: conditional and
  unconditional Markov bounds on the clipping probability $\Pr(\|\omega\| > 1)$ and conditional
  event factorization of clipping distortion.

## Source correspondence

- `neurips_2025.tex`:
  - Section 2: empirical loss Eq. (1), GeoClip update and transforms
    Eqs. (2)–(5), Remark 1 (AdaClip and DP-SGD reductions), scale factor
    $\beta(a_t)$ Eqs. (7)–(8), and Markov clipping-probability bound Eq. (9).
  - Appendix A: back-transformed gradient expansion Eq. (21),
    clipped residual $c_t$ Eq. (23), clipping distortion $\Delta_t$ Eq. (24), distortion
    substitution Eq. (29), norm bound Eq. (34), and first-
    and second-moment clipping distortion bounds Eqs. (36)–(37).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2506_06549

/-! ### 1. Empirical Risk and Uniform Mini-Batch Sampling -/

/-- Empirical risk objective $f(\theta) = \frac{1}{N} \sum_{k=1}^N f_k(\theta)$ over $N$
per-sample loss functions on $\mathbb{R}^d$. -/
noncomputable def empiricalLoss {d N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, f k θ

theorem empiricalLoss_def {d N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss f θ = (N : ℝ)⁻¹ * ∑ k : Fin N, f k θ :=
  rfl

@[simp, grind =]
theorem empiricalLoss_apply {d N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss f θ = (N : ℝ)⁻¹ * ∑ k : Fin N, f k θ :=
  rfl

/-- Empirical gradient $\nabla f(\theta) = \frac{1}{N} \sum_{k=1}^N \nabla f_k(\theta)$ over $N$
per-sample gradient fields on $\mathbb{R}^d$. -/
noncomputable def empiricalGrad {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, gradF k θ

theorem empiricalGrad_def {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalGrad gradF θ = (N : ℝ)⁻¹ • ∑ k : Fin N, gradF k θ :=
  rfl

@[simp, grind =]
theorem empiricalGrad_apply {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalGrad gradF θ = (N : ℝ)⁻¹ • ∑ k : Fin N, gradF k θ :=
  rfl

/-- If each per-sample loss $f_k$ has Fréchet gradient `gradF k θ` at `θ`, then `empiricalLoss f`
has Fréchet gradient `empiricalGrad gradF θ` at `θ`. -/
theorem hasFDerivAt_empiricalLoss {d N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin N, HasFDerivAt (f k) (innerSL ℝ (gradF k θ)) θ) :
    HasFDerivAt (empiricalLoss f) (innerSL ℝ (empiricalGrad gradF θ)) θ := by
  have hsum : HasFDerivAt (fun θ' ↦ ∑ k : Fin N, f k θ')
      (∑ k ∈ Finset.univ, innerSL ℝ (gradF k θ)) θ :=
    HasFDerivAt.fun_sum fun k _ ↦ hf k
  have hsmul : HasFDerivAt (fun θ' ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, f k θ')
      ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ, innerSL ℝ (gradF k θ)) θ :=
    hsum.const_smul (N : ℝ)⁻¹
  have hlin : ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ, innerSL ℝ (gradF k θ)) =
      innerSL ℝ (empiricalGrad gradF θ) := by
    ext y
    simp [empiricalGrad_apply]
  rw [hlin] at hsmul
  exact hsmul

/-- If every per-sample loss $f_k$ has an $L$-Lipschitz continuous gradient on a nonempty dataset
(`NeZero N`), then `empiricalLoss f` has $L$-Lipschitz continuous gradient `empiricalGrad gradF`. -/
theorem hasLipschitzGrad_empiricalLoss {d N : ℕ} [NeZero N] {L : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin N, TauCeti.HasLipschitzGrad L (f k) (gradF k)) :
    TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF) := by
  refine ⟨(h ⟨0, NeZero.pos N⟩).nonneg, fun θ ↦ hasFDerivAt_empiricalLoss fun k ↦
    (h k).hasFDerivAt θ, fun θ₁ θ₂ ↦ ?_⟩
  rw [empiricalGrad_apply, empiricalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (gradF k θ₁ - gradF k θ₂)‖
    _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ₁ - gradF k θ₂‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, L * ‖θ₁ - θ₂‖ := by
      gcongr
      exact (h _).lipschitz θ₁ θ₂
    _ = L * ‖θ₁ - θ₂‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- If every per-sample gradient at `θ` has norm at most `G` on a nonempty dataset (`NeZero N`),
then `‖empiricalGrad gradF θ‖ ≤ G`. -/
theorem norm_empiricalGrad_le {d N : ℕ} [NeZero N]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hG : ∀ k : Fin N, ‖gradF k θ‖ ≤ G) :
    ‖empiricalGrad gradF θ‖ ≤ G := by
  rw [empiricalGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, gradF k θ‖
    _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, G := by
      gcongr
      exact hG _
    _ = G := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- Expectation of a uniformly sampled per-sample gradient `k ↦ gradF k θ` under
`ProbabilityTheory.uniformFinMeasure N hN` equals `empiricalGrad gradF θ`. -/
theorem integral_uniformFinMeasure_grad {d N : ℕ} (hN : 1 ≤ N)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ k, gradF k θ ∂(ProbabilityTheory.uniformFinMeasure N hN) =
      empiricalGrad gradF θ := by
  rw [ProbabilityTheory.uniformFinMeasure_def, PMF.integral_eq_sum, empiricalGrad_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Expected squared deviation of a uniformly sampled per-sample gradient from `empiricalGrad`
under `ProbabilityTheory.uniformFinMeasure N hN`. -/
theorem integral_uniformFinMeasure_grad_sub_sq {d N : ℕ} (hN : 1 ≤ N)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ k, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ∂(ProbabilityTheory.uniformFinMeasure N hN) =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 :=
  ProbabilityTheory.integral_uniformFinMeasure N hN
    (fun k ↦ ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2)

/-- Second-moment minus squared-mean identity for the uniform per-sample gradient variance. -/
theorem integral_uniformFinMeasure_grad_sub_sq_eq_sub {d N : ℕ} (hN : 1 ≤ N)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ k, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ∂(ProbabilityTheory.uniformFinMeasure N hN) =
      ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ‖ ^ 2) - ‖empiricalGrad gradF θ‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : ∑ k : Fin N, gradF k θ = (N : ℝ) • empiricalGrad gradF θ := by
    rw [empiricalGrad_apply, smul_smul, mul_inv_cancel₀ hN0, one_smul]
  have hexp : ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 =
      (∑ k : Fin N, ‖gradF k θ‖ ^ 2) - (N : ℝ) * ‖empiricalGrad gradF θ‖ ^ 2 := by
    have hterm : ∀ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 =
        ‖gradF k θ‖ ^ 2 - 2 * ⟪gradF k θ, empiricalGrad gradF θ⟫ +
          ‖empiricalGrad gradF θ‖ ^ 2 := fun k ↦ by
      rw [norm_sub_sq_real]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hsum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [integral_uniformFinMeasure_grad_sub_sq hN, hexp, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hN0, one_mul]

/-- Uniform per-sample gradient norm bound `‖gradF k θ‖ ≤ G` implies stochastic gradient variance
at most `G ^ 2`. -/
theorem integral_uniformFinMeasure_grad_sub_sq_le {d N : ℕ} (hN : 1 ≤ N)
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d)} {G : ℝ} (hG : ∀ k : Fin N, ‖gradF k θ‖ ≤ G) :
    ∫ k, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ∂(ProbabilityTheory.uniformFinMeasure N hN) ≤
      G ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ‖ ^ 2 ≤ G ^ 2 := by
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ‖ ^ 2
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, G ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hG k) 2)
          (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = G ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN0, one_mul]
  rw [integral_uniformFinMeasure_grad_sub_sq_eq_sub hN]
  linarith [sq_nonneg ‖empiricalGrad gradF θ‖]

/-! ### 2. GeoClip Clipping and Coordinate Transformation Operators -/

/-- Euclidean unit-ball clipping operator $\omega \mapsto \omega / \max(1, \|\omega\|)$. -/
noncomputable def clipUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : E) : E :=
  (max (1 : ℝ) ‖ω‖)⁻¹ • ω

theorem clipUnit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : E) :
    clipUnit ω = (max (1 : ℝ) ‖ω‖)⁻¹ • ω :=
  rfl

@[simp, grind =]
theorem clipUnit_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : E) :
    clipUnit ω = (max (1 : ℝ) ‖ω‖)⁻¹ • ω :=
  rfl

/-- Every clipped vector `clipUnit ω` lies in the closed unit ball (`‖clipUnit ω‖ ≤ 1`). -/
theorem norm_clipUnit_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : E) :
    ‖clipUnit ω‖ ≤ 1 := by
  have hpos : 0 < max (1 : ℝ) ‖ω‖ := zero_lt_one.trans_le (le_max_left 1 ‖ω‖)
  rw [clipUnit_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_one₀ hpos]
  exact le_max_right 1 ‖ω‖

/-- Inside the closed unit ball (`‖ω‖ ≤ 1`), `clipUnit` acts as the identity. -/
theorem clipUnit_of_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : E}
    (hω : ‖ω‖ ≤ 1) :
    clipUnit ω = ω := by
  rw [clipUnit_apply, max_eq_left hω, inv_one, one_smul]

/-- Outside the open unit ball (`1 ≤ ‖ω‖`), `clipUnit ω` has unit norm (`‖clipUnit ω‖ = 1`). -/
theorem norm_clipUnit_of_one_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : E}
    (hω : 1 ≤ ‖ω‖) :
    ‖clipUnit ω‖ = 1 := by
  have hpos : 0 < ‖ω‖ := zero_lt_one.trans_le hω
  rw [clipUnit_apply, max_eq_right hω, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Clipping the zero vector returns zero. -/
theorem clipUnit_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    clipUnit (0 : E) = 0 := by
  simp [clipUnit_apply]

/-- Continuity of the unit-ball clipping operator `clipUnit`. -/
theorem continuous_clipUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (clipUnit : E → E) := by
  have hden : Continuous fun ω : E ↦ max (1 : ℝ) ‖ω‖ := continuous_const.max continuous_norm
  have hinv : Continuous fun ω : E ↦ (max (1 : ℝ) ‖ω‖)⁻¹ :=
    hden.inv₀ fun ω ↦ (zero_lt_one.trans_le (le_max_left 1 ‖ω‖)).ne'
  exact hinv.smul continuous_id

/-- Borel measurability of the unit-ball clipping operator `clipUnit`. -/
theorem measurable_clipUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (clipUnit : E → E) :=
  continuous_clipUnit.measurable

/-- GeoClip forward centering and basis transformation $\omega = M(g - a)$. -/
noncomputable def geoClipForward {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M.toEuclideanLin (g - a)

theorem geoClipForward_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    geoClipForward M a g = M.toEuclideanLin (g - a) :=
  rfl

@[simp, grind =]
theorem geoClipForward_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    geoClipForward M a g = M.toEuclideanLin (g - a) :=
  rfl

/-- Unit-norm clipped and noise-perturbed gradient $\tilde{\omega} = \mathrm{clipUnit}(\omega) + N$
in transformed coordinates. -/
noncomputable def geoClipNoisy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  clipUnit (geoClipForward M a g) + noise

theorem geoClipNoisy_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipNoisy M a g noise = clipUnit (geoClipForward M a g) + noise :=
  rfl

@[simp, grind =]
theorem geoClipNoisy_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipNoisy M a g noise = clipUnit (geoClipForward M a g) + noise :=
  rfl

/-- Back-transformed privatized GeoClip gradient $\tilde{g} = M^{-1} \tilde{\omega} + a$. -/
noncomputable def geoClipGrad {d : ℕ} (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M_inv.toEuclideanLin (geoClipNoisy M a g noise) + a

theorem geoClipGrad_def {d : ℕ} (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipGrad M_inv M a g noise = M_inv.toEuclideanLin (geoClipNoisy M a g noise) + a :=
  rfl

@[simp, grind =]
theorem geoClipGrad_apply {d : ℕ} (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipGrad M_inv M a g noise = M_inv.toEuclideanLin (geoClipNoisy M a g noise) + a :=
  rfl

/-- One GeoClip parameter update step $\theta_{t+1} = \theta_t - \eta \tilde{g}_t$. -/
noncomputable def geoClipStep {d : ℕ} (η : ℝ) (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ - η • geoClipGrad M_inv M a g noise

theorem geoClipStep_def {d : ℕ} (η : ℝ) (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise θ : EuclideanSpace ℝ (Fin d)) :
    geoClipStep η M_inv M a g noise θ = θ - η • geoClipGrad M_inv M a g noise :=
  rfl

@[simp, grind =]
theorem geoClipStep_apply {d : ℕ} (η : ℝ) (M_inv M : Matrix (Fin d) (Fin d) ℝ)
    (a g noise θ : EuclideanSpace ℝ (Fin d)) :
    geoClipStep η M_inv M a g noise θ = θ - η • geoClipGrad M_inv M a g noise :=
  rfl

/-- Clipped centered gradient $c_t = (g_t - a_t) / \max\{\|M_t(g_t - a_t)\|, 1\}$. -/
noncomputable def clipAnchorResidual {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (max ‖geoClipForward M a g‖ 1)⁻¹ • (g - a)

theorem clipAnchorResidual_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    clipAnchorResidual M a g = (max ‖geoClipForward M a g‖ 1)⁻¹ • (g - a) :=
  rfl

@[simp, grind =]
theorem clipAnchorResidual_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    clipAnchorResidual M a g = (max ‖geoClipForward M a g‖ 1)⁻¹ • (g - a) :=
  rfl

/-- Clipping distortion $\Delta_t = c_t - (g_t - a_t)$. -/
noncomputable def clipDistortion {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  clipAnchorResidual M a g - (g - a)

theorem clipDistortion_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    clipDistortion M a g = clipAnchorResidual M a g - (g - a) :=
  rfl

@[simp, grind =]
theorem clipDistortion_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    clipDistortion M a g = clipAnchorResidual M a g - (g - a) :=
  rfl

/-! ### 3. Algebraic Decomposition and Special-Case Reductions -/

/-- When $M^{-1} M = I_d$, the back-transformed privatized gradient decomposes as
$\tilde{g} = c + M^{-1} N + a$. -/
theorem geoClipGrad_eq_clipAnchorResidual_add {d : ℕ}
    {M_inv M : Matrix (Fin d) (Fin d) ℝ} (hM : M_inv * M = 1)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipGrad M_inv M a g noise =
      clipAnchorResidual M a g + M_inv.toEuclideanLin noise + a := by
  have hcomp : M_inv.toEuclideanLin (M.toEuclideanLin (g - a)) = g - a := by
    have hmul : (M_inv * M).toEuclideanLin (g - a) =
        M_inv.toEuclideanLin (M.toEuclideanLin (g - a)) :=
      congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 M_inv M)) (g - a)
    rw [← hmul, hM, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [geoClipGrad_apply, geoClipNoisy_apply, map_add, clipUnit_apply, map_smul,
    geoClipForward_apply, hcomp, clipAnchorResidual_apply, geoClipForward_apply, max_comm]

/-- When $M^{-1} M = I_d$, the back-transformed privatized gradient decomposes as
$\tilde{g} = g + \Delta + M^{-1} N$. -/
theorem geoClipGrad_eq_add_clipDistortion_add {d : ℕ}
    {M_inv M : Matrix (Fin d) (Fin d) ℝ} (hM : M_inv * M = 1)
    (a g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipGrad M_inv M a g noise =
      g + clipDistortion M a g + M_inv.toEuclideanLin noise := by
  rw [geoClipGrad_eq_clipAnchorResidual_add hM, clipDistortion_apply]
  abel

private lemma toEuclideanLin_diagonal_apply {d : ℕ} (m : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((Matrix.diagonal m).toEuclideanLin v) i = m i * v i := by
  change (Matrix.diagonal m *ᵥ WithLp.ofLp v) i = m i * WithLp.ofLp v i
  rw [Matrix.mulVec_diagonal]

private lemma norm_geoClipForward_diagonal {d : ℕ} (m : Fin d → ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    ‖geoClipForward (Matrix.diagonal m) a g‖ =
      Real.sqrt (∑ j : Fin d, (m j * (g j - a j)) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, geoClipForward_apply, toEuclideanLin_diagonal_apply, PiLp.sub_apply]

/-- Diagonal-matrix specialization (AdaClip): when $M = \mathrm{diag}(m)$ with $m_i \neq 0$ and
$M^{-1} = \mathrm{diag}(m_i^{-1})$, the $i$-th coordinate of $\tilde{g}$ is
$(g_i - a_i) / \max(1, \sqrt{\sum_j (m_j(g_j - a_j))^2}) + m_i^{-1} N_i + a_i$. -/
theorem geoClipGrad_diagonal {d : ℕ} {m : Fin d → ℝ} (hm : ∀ i : Fin d, m i ≠ 0)
    (a g noise : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    geoClipGrad (Matrix.diagonal (fun j ↦ (m j)⁻¹)) (Matrix.diagonal m) a g noise i =
      (max (1 : ℝ) (Real.sqrt (∑ j : Fin d, (m j * (g j - a j)) ^ 2)))⁻¹ * (g i - a i) +
        (m i)⁻¹ * noise i + a i := by
  have hdiag_inv : Matrix.diagonal (fun j ↦ (m j)⁻¹) * Matrix.diagonal m = 1 := by
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp [inv_mul_cancel₀ (hm r)]
    · simp [hrs]
  rw [geoClipGrad_eq_clipAnchorResidual_add hdiag_inv, PiLp.add_apply, PiLp.add_apply,
    clipAnchorResidual_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    toEuclideanLin_diagonal_apply, max_comm, norm_geoClipForward_diagonal]

/-- Isotropic zero-anchor specialization (standard DP-SGD): when $M = c I_d$ ($c > 0$),
$M^{-1} = c^{-1} I_d$, and $a = 0$, GeoClip reduces to
$\tilde{g} = g / \max(1, c \|g\|) + c^{-1} N$ with effective clipping threshold $c^{-1}$. -/
theorem geoClipGrad_scalar_zero {d : ℕ} {c : ℝ} (hc : 0 < c)
    (g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipGrad (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
      (c • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 g noise =
      (max (1 : ℝ) (c * ‖g‖))⁻¹ • g + c⁻¹ • noise := by
  have hsmul_lin : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (r • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = r • v := by
    intro r v
    rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
  have hM_inv :
      (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, mul_one]
  have hnorm : ‖geoClipForward (c • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 g‖ = c * ‖g‖ := by
    rw [geoClipForward_apply, sub_zero, hsmul_lin, norm_smul, Real.norm_of_nonneg hc.le]
  rw [geoClipGrad_eq_clipAnchorResidual_add hM_inv, clipAnchorResidual_apply, hnorm,
    sub_zero, max_comm, hsmul_lin, add_zero]

/-! ### 4. Clipping Distortion Bounds, Scale Factor, and Markov Inequality -/

private lemma clipDistortion_eq_sub_one_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a g : EuclideanSpace ℝ (Fin d)) :
    clipDistortion M a g = ((max ‖geoClipForward M a g‖ 1)⁻¹ - 1) • (g - a) := by
  rw [clipDistortion_apply, clipAnchorResidual_apply, sub_smul, one_smul]

/-- When `‖M(g - a)‖ ≤ 1`, no clipping occurs and the clipping distortion vanishes. -/
theorem clipDistortion_eq_zero_of_norm_le_one {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d))
    (hω : ‖geoClipForward M a g‖ ≤ 1) :
    clipDistortion M a g = 0 := by
  rw [clipDistortion_eq_sub_one_smul, max_eq_right hω, inv_one, sub_self, zero_smul]

/-- The clipping distortion has strictly positive norm if and only if `1 < ‖M(g - a)‖`. -/
theorem norm_clipDistortion_pos_iff {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) :
    0 < ‖clipDistortion M a g‖ ↔ 1 < ‖geoClipForward M a g‖ := by
  constructor
  · intro hpos
    by_contra hle
    rw [clipDistortion_eq_zero_of_norm_le_one M a g (not_lt.mp hle), norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hgt
    have hga : g - a ≠ 0 := by
      intro h0
      have hω0 : geoClipForward M a g = 0 := by rw [geoClipForward_apply, h0, map_zero]
      rw [hω0, norm_zero] at hgt
      linarith
    have hmax : max ‖geoClipForward M a g‖ 1 = ‖geoClipForward M a g‖ := max_eq_left hgt.le
    have hcoeff_pos : 0 < 1 - ‖geoClipForward M a g‖⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)
    rw [clipDistortion_eq_sub_one_smul, hmax, norm_smul, Real.norm_of_nonpos (by linarith),
      neg_sub]
    exact mul_pos hcoeff_pos (norm_pos_iff.mpr hga)

/-- The clipping distortion norm never exceeds `‖g - a‖`. -/
theorem norm_clipDistortion_le_sub {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) :
    ‖clipDistortion M a g‖ ≤ ‖g - a‖ := by
  have hmax_ge : (1 : ℝ) ≤ max ‖geoClipForward M a g‖ 1 := le_max_right _ _
  have hmax_pos : 0 < max ‖geoClipForward M a g‖ 1 := zero_lt_one.trans_le hmax_ge
  have hinv_le : (max ‖geoClipForward M a g‖ 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmax_ge
  have hinv_nonneg : 0 ≤ (max ‖geoClipForward M a g‖ 1)⁻¹ := inv_nonneg.mpr hmax_pos.le
  rw [clipDistortion_eq_sub_one_smul, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hinv_le),
    neg_sub]
  calc (1 - (max ‖geoClipForward M a g‖ 1)⁻¹) * ‖g - a‖
    _ ≤ 1 * ‖g - a‖ := by
      gcongr
      linarith
    _ = ‖g - a‖ := one_mul _

/-- Under `‖g‖ ≤ G`, the clipping distortion satisfies `‖Δ‖ ≤ G + ‖a‖`. -/
theorem norm_clipDistortion_le {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hG : ‖g‖ ≤ G) :
    ‖clipDistortion M a g‖ ≤ G + ‖a‖ :=
  (norm_clipDistortion_le_sub M a g).trans (by linarith [norm_sub_le g a])

/-- Pointwise quadratic-indicator upper bound `‖Δ‖ ≤ ‖g - a‖ * ‖M(g - a)‖ ^ 2`. -/
theorem norm_clipDistortion_le_sub_mul_sq {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) :
    ‖clipDistortion M a g‖ ≤ ‖g - a‖ * ‖geoClipForward M a g‖ ^ 2 := by
  by_cases hω : ‖geoClipForward M a g‖ ≤ 1
  · rw [clipDistortion_eq_zero_of_norm_le_one M a g hω, norm_zero]
    positivity
  · push Not at hω
    calc ‖clipDistortion M a g‖
      _ ≤ ‖g - a‖ := norm_clipDistortion_le_sub M a g
      _ = ‖g - a‖ * 1 := (mul_one _).symm
      _ ≤ ‖g - a‖ * ‖geoClipForward M a g‖ ^ 2 := by
        gcongr
        nlinarith

/-- Under `‖g‖ ≤ G`, the clipping distortion satisfies `‖Δ‖ ≤ (G + ‖a‖) * ‖M(g - a)‖ ^ 2`. -/
theorem norm_clipDistortion_le_mul_sq {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hG : ‖g‖ ≤ G) :
    ‖clipDistortion M a g‖ ≤ (G + ‖a‖) * ‖geoClipForward M a g‖ ^ 2 :=
  (norm_clipDistortion_le_sub_mul_sq M a g).trans
    (mul_le_mul_of_nonneg_right (by linarith [norm_sub_le g a]) (sq_nonneg _))

/-- Under `‖g‖ ≤ G`, the squared clipping distortion satisfies
`‖Δ‖ ^ 2 ≤ (G + ‖a‖) ^ 2 * ‖M(g - a)‖ ^ 2`. -/
theorem norm_clipDistortion_sq_le_mul_sq {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a g : EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hG : ‖g‖ ≤ G) :
    ‖clipDistortion M a g‖ ^ 2 ≤ (G + ‖a‖) ^ 2 * ‖geoClipForward M a g‖ ^ 2 := by
  have hGa : 0 ≤ G + ‖a‖ := add_nonneg ((norm_nonneg g).trans hG) (norm_nonneg a)
  by_cases hω : ‖geoClipForward M a g‖ ≤ 1
  · rw [clipDistortion_eq_zero_of_norm_le_one M a g hω, norm_zero, zero_pow two_ne_zero]
    positivity
  · push Not at hω
    calc ‖clipDistortion M a g‖ ^ 2
      _ ≤ (G + ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_clipDistortion_le M a g hG) 2
      _ = (G + ‖a‖) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (G + ‖a‖) ^ 2 * ‖geoClipForward M a g‖ ^ 2 := by
        gcongr
        nlinarith

/-- Clipping-error scale factor $\beta(a) = (G + \|a\|)(G + \frac{3L\eta}{2}(G + \|a\|))$. -/
noncomputable def betaScale (G L η : ℝ) {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (G + ‖a‖) * (G + (3 * L * η / 2) * (G + ‖a‖))

theorem betaScale_def (G L η : ℝ) {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    betaScale G L η a = (G + ‖a‖) * (G + (3 * L * η / 2) * (G + ‖a‖)) :=
  rfl

@[simp, grind =]
theorem betaScale_apply (G L η : ℝ) {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    betaScale G L η a = (G + ‖a‖) * (G + (3 * L * η / 2) * (G + ‖a‖)) :=
  rfl

/-- Nonnegativity of `betaScale G L η a` for `0 ≤ G`, `0 ≤ L`, and `0 ≤ η`. -/
theorem betaScale_nonneg {G L η : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hη : 0 ≤ η)
    {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ betaScale G L η a := by
  rw [betaScale_apply]
  positivity

/-- Anchor-norm bound `‖a‖ ≤ G` implies `betaScale G L η a ≤ 2 * G ^ 2 * (1 + 3 * L * η)`. -/
theorem betaScale_le_of_norm_le {G L η : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hη : 0 ≤ η)
    {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ ≤ G) :
    betaScale G L η a ≤ 2 * G ^ 2 * (1 + 3 * L * η) := by
  have h1 : 0 ≤ G + ‖a‖ := by positivity
  have h2 : G + ‖a‖ ≤ 2 * G := by linarith
  have h3 : G + (3 * L * η / 2) * (G + ‖a‖) ≤ G * (1 + 3 * L * η) := by
    have hmul : (3 * L * η / 2) * (G + ‖a‖) ≤ (3 * L * η / 2) * (2 * G) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  rw [betaScale_apply]
  calc (G + ‖a‖) * (G + (3 * L * η / 2) * (G + ‖a‖))
    _ ≤ (2 * G) * (G * (1 + 3 * L * η)) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = 2 * G ^ 2 * (1 + 3 * L * η) := by ring

private lemma indicator_norm_gt_one_le_sq {Ω : Type*} {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Set.indicator {ω | 1 < ‖X ω‖} (1 : Ω → ℝ) ω ≤ ‖X ω‖ ^ 2 := by
  by_cases hω : 1 < ‖X ω‖
  · rw [Set.indicator_of_mem hω, Pi.one_apply]
    nlinarith
  · rw [Set.indicator_of_notMem hω]
    exact sq_nonneg _

/-- Conditional Markov bound for the clipping event: the conditional probability
$\Pr(\|X\| > 1 \mid m)$ is bounded almost surely by $\mathbb{E}[\|X\|^2 \mid m]$. -/
theorem prob_norm_gt_one_le_condExp_sq {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    P[Set.indicator {ω | 1 < ‖X ω‖} (1 : Ω → ℝ) | m] ≤ᵐ[P]
      P[fun ω ↦ ‖X ω‖ ^ 2 | m] :=
  condExp_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hX.norm))
    hX2 (Eventually.of_forall (indicator_norm_gt_one_le_sq X))

/-- Unconditional Markov bound for the clipping event:
$P(\{\omega \mid 1 < \|X(\omega)\|\}) \leq \mathbb{E}[\|X\|^2]$. -/
theorem prob_norm_gt_one_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    P.real {ω | 1 < ‖X ω‖} ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have hs : MeasurableSet {ω | 1 < ‖X ω‖} := measurableSet_lt measurable_const hX.norm
  rw [← integral_indicator_one hs]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hs) hX2
    (indicator_norm_gt_one_le_sq X)

/-- Event-conditioned factorization of expected clipping distortion norm via
`ProbabilityTheory.cond`:
$\mathbb{E}[\|\Delta\|] =
  P(\{\|M(g - a)\| > 1\}) \, \mathbb{E}[\|\Delta\| \mid \|M(g - a)\| > 1]$. -/
theorem integral_norm_clipDistortion_eq_prob_mul_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (a : EuclideanSpace ℝ (Fin d))
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    ∫ ω, ‖clipDistortion M a (g ω)‖ ∂P =
      P.real {ω | 1 < ‖geoClipForward M a (g ω)‖} *
        ∫ ω, ‖clipDistortion M a (g ω)‖ ∂(P[|{ω | 1 < ‖geoClipForward M a (g ω)‖}]) := by
  set s : Set Ω := {ω | 1 < ‖geoClipForward M a (g ω)‖}
  have hω_meas : Measurable fun ω ↦ geoClipForward M a (g ω) :=
    M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp (hg.sub measurable_const)
  have hs : MeasurableSet s := measurableSet_lt measurable_const hω_meas.norm
  have hsupp : ∀ ω ∉ s, ‖clipDistortion M a (g ω)‖ = 0 := by
    intro ω hω
    rw [clipDistortion_eq_zero_of_norm_le_one M a (g ω) (not_lt.mp hω), norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← P.toNNReal_smul_integral_cond_eq_setIntegral s (fun ω ↦ ‖clipDistortion M a (g ω)‖)
      (measure_ne_top P s),
    NNReal.smul_def, smul_eq_mul, measureReal_def]
  rfl

private lemma measurable_clipDistortion_comp {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : Measurable[m] a)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable fun ω ↦ clipDistortion (M ω) (a ω) (g ω) := by
  have ha' : Measurable a := ha.mono hm le_rfl
  have hM' : Measurable M := hM.mono hm le_rfl
  have hlin : Measurable fun ω ↦ (M ω).toEuclideanLin (g ω - a ω) := by
    have hv : Measurable fun ω ↦ WithLp.ofLp (g ω - a ω) :=
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (hg.sub ha')
    have hcoord : Measurable fun ω (i : Fin d) ↦
        ∑ j : Fin d, M ω i j * WithLp.ofLp (g ω - a ω) j :=
      measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        hM'.eval_matrix.mul (measurable_pi_iff.mp hv j)
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hcoord
  have hden : Measurable fun ω ↦ (max ‖(M ω).toEuclideanLin (g ω - a ω)‖ (1 : ℝ))⁻¹ :=
    (hlin.norm.max measurable_const).inv
  exact (hden.smul (hg.sub ha')).sub (hg.sub ha')

/-- Conditional first-moment clipping distortion bound for adapted `(M, a)`:
$\mathbb{E}[\|\Delta\| \mid m] \leq (G + \|a\|) \, \mathbb{E}[\|M(g - a)\|^2 \mid m]$ a.s. -/
theorem condExp_norm_clipDistortion_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : Measurable[m] a)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    {G : ℝ} (hgG : ∀ ω, ‖g ω‖ ≤ G)
    (h_int1 : Integrable (fun ω ↦ ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2) P)
    (h_int2 : Integrable
      (fun ω ↦ (G + ‖a ω‖) * ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2) P) :
    P[fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ | m] ≤ᵐ[P]
      fun ω ↦ (G + ‖a ω‖) * P[fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2 | m] ω := by
  have hclip_meas : AEStronglyMeasurable (fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖) P :=
    (measurable_clipDistortion_comp hm hM ha hg).norm.aestronglyMeasurable
  have hclip_int : Integrable (fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖) P := by
    refine h_int2.mono' hclip_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_clipDistortion_le_mul_sq (M ω) (a ω) (g ω) (hgG ω)
  have hsm : StronglyMeasurable[m] (fun ω ↦ G + ‖a ω‖) :=
    (measurable_const.add (continuous_norm.measurable.comp ha)).stronglyMeasurable
  calc P[fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ | m]
    _ ≤ᵐ[P] P[fun ω ↦ (G + ‖a ω‖) * ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2 | m] :=
      condExp_mono hclip_int h_int2
        (Eventually.of_forall fun ω ↦ norm_clipDistortion_le_mul_sq (M ω) (a ω) (g ω) (hgG ω))
    _ =ᵐ[P] fun ω ↦ (G + ‖a ω‖) * P[fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2 | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hsm h_int2 h_int1

/-- Conditional second-moment clipping distortion bound for adapted `(M, a)`:
$\mathbb{E}[\|\Delta\|^2 \mid m] \leq (G + \|a\|)^2 \, \mathbb{E}[\|M(g - a)\|^2 \mid m]$ a.s. -/
theorem condExp_norm_clipDistortion_sq_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : Measurable[m] a)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    {G : ℝ} (hgG : ∀ ω, ‖g ω‖ ≤ G)
    (h_int1 : Integrable (fun ω ↦ ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2) P)
    (h_int2 : Integrable
      (fun ω ↦ (G + ‖a ω‖) ^ 2 * ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2) P) :
    P[fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ (G + ‖a ω‖) ^ 2 *
        P[fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2 | m] ω := by
  have hclip_meas : AEStronglyMeasurable (fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ ^ 2) P :=
    ((measurable_clipDistortion_comp hm hM ha hg).norm.pow_const 2).aestronglyMeasurable
  have hclip_int : Integrable (fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ ^ 2) P := by
    refine h_int2.mono' hclip_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_clipDistortion_sq_le_mul_sq (M ω) (a ω) (g ω) (hgG ω)
  have hsm : StronglyMeasurable[m] (fun ω ↦ (G + ‖a ω‖) ^ 2) :=
    ((measurable_const.add (continuous_norm.measurable.comp ha)).pow_const 2).stronglyMeasurable
  calc P[fun ω ↦ ‖clipDistortion (M ω) (a ω) (g ω)‖ ^ 2 | m]
    _ ≤ᵐ[P] P[fun ω ↦ (G + ‖a ω‖) ^ 2 * ‖geoClipForward (M ω) (a ω) (g ω)‖ ^ 2 | m] :=
      condExp_mono hclip_int h_int2
        (Eventually.of_forall fun ω ↦ norm_clipDistortion_sq_le_mul_sq (M ω) (a ω) (g ω) (hgG ω))
    _ =ᵐ[P] fun ω ↦ (G + ‖a ω‖) ^ 2 *
        P[fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2 | m] ω :=
      condExp_mul_of_stronglyMeasurable_left hsm h_int2 h_int1

end Papers.arxiv_2506_06549
