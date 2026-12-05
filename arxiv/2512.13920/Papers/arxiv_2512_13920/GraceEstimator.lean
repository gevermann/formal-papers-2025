module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2512_13920.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.SampleMean

/-!
# GRACE Gradient Estimator, Table 3 Specializations, and Moment Bounds

Formalization of the unified probabilistic accelerated gradient estimator **GRACE**, its
first-order Taylor approximation via partial second-order corrections, exact hyperparameter
specializations recovering Table 3 schemes, the Algorithm 4 **DAMA** mini-batch / large-batch
update, and one-step Bochner expectation contraction and increment bounds in Euclidean spaces.

## Main declarations

* `gradDiff`, `hessianCorr`, `jointDerivCLM`, `norm_gradDiff_sub_hessianCorr_le`: gradient
  increment `q(z_prev, z_curr; ξ)`, second-order directional correction `h(z_prev, z_curr; ξ)`,
  and exact first-order Taylor remainder bound
  `(L₂ / 2) * (‖xPrev - xCurr‖ ^ 2 + ‖yPrev - yCurr‖ ^ 2)` under an `L₂`-Lipschitz Fréchet
  derivative on `WithLp 2 (LocalVec d₁ × LocalVec d₂)`.
* `batchAvg`, `stormSingleSampleUpdate`, `momentumUpdate`, `looplessSarahUpdate`, `graceStep`,
  `damaGraceStep`, `damaInitGrad`, `damaBlockGraceStep`: batch averaging, momentum schemes,
  loopless variance reduction, the unified **GRACE** update, and Algorithm 4 **DAMA** local and
  network-stacked updates.
* `graceStep_dama_eq`, `graceStep_fullGda_true`, `graceStep_fullGda_false`, `graceStep_sgda`,
  `graceStep_heavyBall`, `graceStep_storm`, `graceStep_hessianCorrected`,
  `graceStep_looplessSarah`: exact algebraic reduction to Algorithm 4 and all Table 3 strategies.
* `barBeta`, `betaPrime`, `betaPrime_le_two_mul_barBeta`, `one_sub_barBeta_eq`,
  `norm_sum_sq_eq_sum_norm_sq_of_integral_inner_eq_zero`, `integral_norm_if_bernoulli_sq`:
  variance-reduction contraction factors, pairwise-orthogonal Euclidean expectation identity, and
  independent Bernoulli switching decomposition.
* `integral_norm_centroid_damaGraceStep_sub_sq_le`, `integral_norm_damaGraceStep_sub_sq_le`,
  `integral_norm_damaGraceStep_sub_prev_sq_le`: one-step Bochner expectation bounds for centroid
  estimator error, network-averaged per-agent estimator error, and estimator increments under both
  online (`I_online = 1`) and offline finite-sum (`I_online = 0`) sampling regimes.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Sections 2.2 and 2.3, and Section 3.3 parameter
  definitions): equations `\eqref{775}`–`\eqref{main:sec2.2:hessiancorrect}`,
  `\eqref{main:STORMexpression}`, `\eqref{main:unifiedmomentum}`, `\eqref{main:looplesssarah}`,
  `\eqref{main:GRACE}`, Table 3, Algorithm 4
  (`\label{alg:sample}`, `\eqref{main:DAMA:largebatch}`–`\eqref{main:DAMA:minibatch}`,
  `\eqref{1050}`), and `\eqref{1646}` (`\bar{\beta}, \beta^\prime`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Gradient Increment, Second-Order Correction & Taylor Bound -/

/-- Gradient increment `q(z_prev, z_curr; ξ) = ∇Q(x_prev, y_prev; ξ) - ∇Q(x_curr, y_curr; ξ)`
evaluating the change of a local stochastic gradient across consecutive iterates (`\eqref{775}`). -/
def gradDiff {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) : LocalVec d :=
  gradQ xPrev yPrev ξ - gradQ xCurr yCurr ξ

theorem gradDiff_def {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) :
    gradDiff gradQ xPrev xCurr yPrev yCurr ξ = gradQ xPrev yPrev ξ - gradQ xCurr yCurr ξ := rfl

@[simp, grind =] theorem gradDiff_self {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (x : LocalVec d₁) (y : LocalVec d₂) (ξ : Ξ) :
    gradDiff gradQ x x y y ξ = 0 := sub_self _

/-- Partial second-order directional correction
`h(z_prev, z_curr; ξ) = H_x(x_curr, y_curr; ξ)(x_prev - x_curr) +
H_y(x_curr, y_curr; ξ)(y_prev - y_curr)` (`\eqref{780}`). -/
def hessianCorr {d₁ d₂ d : ℕ} {Ξ : Type*}
    (Hxx : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁ →L[ℝ] LocalVec d)
    (Hxy : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂ →L[ℝ] LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) : LocalVec d :=
  Hxx xCurr yCurr ξ (xPrev - xCurr) + Hxy xCurr yCurr ξ (yPrev - yCurr)

theorem hessianCorr_def {d₁ d₂ d : ℕ} {Ξ : Type*}
    (Hxx : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁ →L[ℝ] LocalVec d)
    (Hxy : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂ →L[ℝ] LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) :
    hessianCorr Hxx Hxy xPrev xCurr yPrev yCurr ξ =
      Hxx xCurr yCurr ξ (xPrev - xCurr) + Hxy xCurr yCurr ξ (yPrev - yCurr) := rfl

@[simp, grind =] theorem hessianCorr_self {d₁ d₂ d : ℕ} {Ξ : Type*}
    (Hxx : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁ →L[ℝ] LocalVec d)
    (Hxy : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂ →L[ℝ] LocalVec d)
    (x : LocalVec d₁) (y : LocalVec d₂) (ξ : Ξ) :
    hessianCorr Hxx Hxy x x y y ξ = 0 := by simp [hessianCorr]

/-- Continuous linear map lifting partial derivative operators `(Hxx, Hxy)` to the joint Euclidean
product space `WithLp 2 (LocalVec d₁ × LocalVec d₂)`. -/
def jointDerivCLM {d₁ d₂ d : ℕ}
    (Ax : LocalVec d₁ →L[ℝ] LocalVec d) (Ay : LocalVec d₂ →L[ℝ] LocalVec d) :
    WithLp 2 (LocalVec d₁ × LocalVec d₂) →L[ℝ] LocalVec d :=
  (Ax.coprod Ay).comp (WithLp.linearEquiv 2 ℝ (LocalVec d₁ × LocalVec d₂)).toContinuousLinearMap

@[simp, grind =] theorem jointDerivCLM_apply {d₁ d₂ d : ℕ}
    (Ax : LocalVec d₁ →L[ℝ] LocalVec d) (Ay : LocalVec d₂ →L[ℝ] LocalVec d)
    (z : WithLp 2 (LocalVec d₁ × LocalVec d₂)) :
    jointDerivCLM Ax Ay z = Ax z.ofLp.1 + Ay z.ofLp.2 := rfl

/-- First-order Taylor remainder bound for `gradDiff` against `hessianCorr`
(`\eqref{main:sec2.2:hessiancorrect}`): if `z ↦ gradQ z.1 z.2 ξ` has Fréchet derivative
`jointDerivCLM (Hxx z.1 z.2 ξ) (Hxy z.1 z.2 ξ)` everywhere on
`WithLp 2 (LocalVec d₁ × LocalVec d₂)` and this derivative is `L₂`-Lipschitz, then
`‖gradDiff gradQ xPrev xCurr yPrev yCurr ξ - hessianCorr Hxx Hxy xPrev xCurr yPrev yCurr ξ‖ ≤
(L₂ / 2) * (‖xPrev - xCurr‖ ^ 2 + ‖yPrev - yCurr‖ ^ 2)`. -/
theorem norm_gradDiff_sub_hessianCorr_le {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (Hxx : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁ →L[ℝ] LocalVec d)
    (Hxy : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂ →L[ℝ] LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) {L₂ : ℝ}
    (hFDeriv : ∀ z : WithLp 2 (LocalVec d₁ × LocalVec d₂),
      HasFDerivAt (fun w : WithLp 2 (LocalVec d₁ × LocalVec d₂) ↦ gradQ w.ofLp.1 w.ofLp.2 ξ)
        (jointDerivCLM (Hxx z.ofLp.1 z.ofLp.2 ξ) (Hxy z.ofLp.1 z.ofLp.2 ξ)) z)
    (hLip : ∀ z₁ z₂ : WithLp 2 (LocalVec d₁ × LocalVec d₂),
      ‖jointDerivCLM (Hxx z₁.ofLp.1 z₁.ofLp.2 ξ) (Hxy z₁.ofLp.1 z₁.ofLp.2 ξ) -
        jointDerivCLM (Hxx z₂.ofLp.1 z₂.ofLp.2 ξ) (Hxy z₂.ofLp.1 z₂.ofLp.2 ξ)‖ ≤
        L₂ * ‖z₁ - z₂‖) :
    ‖gradDiff gradQ xPrev xCurr yPrev yCurr ξ -
        hessianCorr Hxx Hxy xPrev xCurr yPrev yCurr ξ‖ ≤
      (L₂ / 2) * (‖xPrev - xCurr‖ ^ 2 + ‖yPrev - yCurr‖ ^ 2) := by
  let zCurr : WithLp 2 (LocalVec d₁ × LocalVec d₂) := WithLp.toLp 2 (xCurr, yCurr)
  let zPrev : WithLp 2 (LocalVec d₁ × LocalVec d₂) := WithLp.toLp 2 (xPrev, yPrev)
  let dz : WithLp 2 (LocalVec d₁ × LocalVec d₂) := zPrev - zCurr
  let D : WithLp 2 (LocalVec d₁ × LocalVec d₂) →
      WithLp 2 (LocalVec d₁ × LocalVec d₂) →L[ℝ] LocalVec d :=
    fun z ↦ jointDerivCLM (Hxx z.ofLp.1 z.ofLp.2 ξ) (Hxy z.ofLp.1 z.ofLp.2 ξ)
  let φ : ℝ → LocalVec d := fun t ↦
    gradQ (zCurr + t • dz).ofLp.1 (zCurr + t • dz).ofLp.2 ξ -
      gradQ xCurr yCurr ξ - t • D zCurr dz
  let φ' : ℝ → LocalVec d := fun t ↦ (D (zCurr + t • dz) - D zCurr) dz
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ zCurr + s • dz) dz t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const dz).const_add zCurr
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := HasFDerivAt.comp_hasDerivAt t (hFDeriv (zCurr + t • dz)) (hpath t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • D zCurr dz) (D zCurr dz) t := by
      simpa using (hasDerivAt_id t).smul_const (D zCurr dz)
    have h3 : HasDerivAt (fun s : ℝ ↦
        gradQ (zCurr + s • dz).ofLp.1 (zCurr + s • dz).ofLp.2 ξ -
          gradQ xCurr yCurr ξ - s • D zCurr dz)
        (D (zCurr + t • dz) dz - D zCurr dz) t :=
      (h1.sub_const (gradQ xCurr yCurr ξ)).sub h2
    exact h3
  let B : ℝ → ℝ := fun t ↦ (L₂ / 2) * ‖dz‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L₂ * ‖dz‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hmul := hsq.const_mul ((L₂ / 2) * ‖dz‖ ^ 2)
    have hval : (L₂ / 2) * ‖dz‖ ^ 2 * (2 * t) = B' t := by dsimp [B']; ring
    rwa [hval] at hmul
  have hderiv_le : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have h1 : ‖(D (zCurr + t • dz) - D zCurr) dz‖ ≤
        ‖D (zCurr + t • dz) - D zCurr‖ * ‖dz‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖D (zCurr + t • dz) - D zCurr‖ ≤ L₂ * ‖(zCurr + t • dz) - zCurr‖ :=
      hLip (zCurr + t • dz) zCurr
    have h3 : (zCurr + t • dz) - zCurr = t • dz := add_sub_cancel_left zCurr (t • dz)
    rw [h3, norm_smul, Real.norm_of_nonneg ht.1] at h2
    calc ‖φ' t‖ ≤ ‖D (zCurr + t • dz) - D zCurr‖ * ‖dz‖ := h1
      _ ≤ (L₂ * (t * ‖dz‖)) * ‖dz‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg dz)
      _ = B' t := by dsimp [B']; ring
  have h0 : ‖φ 0‖ ≤ B 0 := by simp [φ, B, zCurr]
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) h0 hB hderiv_le (Set.right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = gradDiff gradQ xPrev xCurr yPrev yCurr ξ -
      hessianCorr Hxx Hxy xPrev xCurr yPrev yCurr ξ := by
    have hz1 : zCurr + dz = zPrev := add_sub_cancel zCurr zPrev
    simp only [φ, one_smul, hz1, gradDiff_def, hessianCorr_def, D, jointDerivCLM_apply]
    rfl
  have hdz_sq : ‖dz‖ ^ 2 = ‖xPrev - xCurr‖ ^ 2 + ‖yPrev - yCurr‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hB1 : B 1 = (L₂ / 2) * (‖xPrev - xCurr‖ ^ 2 + ‖yPrev - yCurr‖ ^ 2) := by
    simp [B, hdz_sq]
  rwa [hφ1, hB1] at hmain

/-! ### 2. Batch Averaging, Momentum, Loopless Variance Reduction & GRACE -/

/-- Uniform empirical average `m⁻¹ ∑_{s=1}^m v_s` of a batch of `m` local vectors in `ℝ^d`. -/
def batchAvg {m d : ℕ} (vals : Fin m → LocalVec d) : LocalVec d :=
  (m : ℝ)⁻¹ • ∑ s : Fin m, vals s

theorem batchAvg_def {m d : ℕ} (vals : Fin m → LocalVec d) :
    batchAvg vals = (m : ℝ)⁻¹ • ∑ s : Fin m, vals s := rfl

@[simp] theorem batchAvg_zero {m d : ℕ} :
    batchAvg (fun _ : Fin m ↦ (0 : LocalVec d)) = 0 := by simp [batchAvg]

@[simp] theorem batchAvg_const {m d : ℕ} [NeZero m] (v : LocalVec d) :
    batchAvg (fun _ : Fin m ↦ v) = v := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [batchAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm, one_smul]

@[simp] theorem batchAvg_add {m d : ℕ} (u v : Fin m → LocalVec d) :
    batchAvg (fun s ↦ u s + v s) = batchAvg u + batchAvg v := by
  simp [batchAvg, Finset.sum_add_distrib, smul_add]

@[simp] theorem batchAvg_sub {m d : ℕ} (u v : Fin m → LocalVec d) :
    batchAvg (fun s ↦ u s - v s) = batchAvg u - batchAvg v := by
  simp [batchAvg, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem batchAvg_smul {m d : ℕ} (c : ℝ) (u : Fin m → LocalVec d) :
    batchAvg (fun s ↦ c • u s) = c • batchAvg u := by
  simp only [batchAvg, ← Finset.smul_sum, smul_smul]; rw [mul_comm]

@[simp] theorem batchAvg_fin_one {d : ℕ} (vals : Fin 1 → LocalVec d) :
    batchAvg vals = vals 0 := by simp [batchAvg]

/-- Single-sample accelerated momentum update (`\eqref{main:STORMexpression}`):
`m_curr = (1 - β) (m_prev - γ₁ q(z_prev, z_curr; ξ)) + β ∇Q(x_curr, y_curr; ξ)`. -/
def stormSingleSampleUpdate {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) : LocalVec d :=
  (1 - β) • (gPrev - γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr ξ) +
    β • gradQ xCurr yCurr ξ

theorem stormSingleSampleUpdate_def {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) :
    stormSingleSampleUpdate gradQ β γ₁ gPrev xPrev xCurr yPrev yCurr ξ =
      (1 - β) • (gPrev - γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr ξ) +
        β • gradQ xCurr yCurr ξ := rfl

/-- Generic single-sample unified momentum update (`\eqref{main:unifiedmomentum}`):
`m_curr = (1 - β) (m_prev - γ₁ q - γ₂ h) + β ∇Q`. -/
def momentumUpdate {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) : LocalVec d :=
  (1 - β) • (gPrev - γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr ξ -
      γ₂ • hCorr xPrev xCurr yPrev yCurr ξ) +
    β • gradQ xCurr yCurr ξ

theorem momentumUpdate_def {d₁ d₂ d : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂) (ξ : Ξ) :
    momentumUpdate gradQ hCorr β γ₁ γ₂ gPrev xPrev xCurr yPrev yCurr ξ =
      (1 - β) • (gPrev - γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr ξ -
          γ₂ • hCorr xPrev xCurr yPrev yCurr ξ) +
        β • gradQ xCurr yCurr ξ := rfl

/-- Loopless SARAH / PAGE variance-reduced gradient update (`\eqref{main:looplesssarah}`):
switches via `π` between a `B`-sample large batch average and a `b`-sample SARAH recursion. -/
def looplessSarahUpdate {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) : LocalVec d :=
  if π then
    batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
  else
    gPrev - batchAvg (fun s : Fin b ↦ gradDiff gradQ xPrev xCurr yPrev yCurr (miniBatch s))

theorem looplessSarahUpdate_def {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    looplessSarahUpdate gradQ π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      if π then
        batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
      else
        gPrev - batchAvg (fun s : Fin b ↦ gradDiff gradQ xPrev xCurr yPrev yCurr (miniBatch s)) :=
  rfl

/-- Unified probabilistic accelerated gradient estimator **GRACE** (`\eqref{main:GRACE}`):
for `π = true` computes a `B`-batch stochastic gradient; for `π = false` applies a mini-batch
momentum update combining gradient-difference (`γ₁`) and Hessian-correction (`γ₂`) terms. -/
def graceStep {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) : LocalVec d :=
  if π then
    batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
  else
    (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦
        γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr (miniBatch s) +
        γ₂ • hCorr xPrev xCurr yPrev yCurr (miniBatch s))) +
      β • batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s))

theorem graceStep_def {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr β γ₁ γ₂ π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      if π then
        batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
      else
        (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦
            γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr (miniBatch s) +
            γ₂ • hCorr xPrev xCurr yPrev yCurr (miniBatch s))) +
          β • batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := rfl

@[simp] theorem graceStep_true {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr β γ₁ γ₂ true gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s)) := rfl

@[simp] theorem graceStep_false {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β γ₁ γ₂ : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr β γ₁ γ₂ false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦
          γ₁ • gradDiff gradQ xPrev xCurr yPrev yCurr (miniBatch s) +
          γ₂ • hCorr xPrev xCurr yPrev yCurr (miniBatch s))) +
        β • batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := rfl

/-- Algorithm 4 **DAMA** local **GRACE** update (`γ₁ = 1, γ₂ = 0`,
`\eqref{main:DAMA:largebatch}`–`\eqref{main:DAMA:minibatch}`). -/
def damaGraceStep {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) : LocalVec d :=
  if π then
    batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
  else
    (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦ gradQ xPrev yPrev (miniBatch s))) +
      batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s))

theorem damaGraceStep_def {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      if π then
        batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s))
      else
        (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦ gradQ xPrev yPrev (miniBatch s))) +
          batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := rfl

@[simp] theorem damaGraceStep_true {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β true gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s)) := rfl

@[simp] theorem damaGraceStep_false {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      (1 - β) • (gPrev - batchAvg (fun s : Fin b ↦ gradQ xPrev yPrev (miniBatch s))) +
        batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := rfl

/-- Initial `b₀`-minibatch gradient estimate `m_{k,0}` of Algorithm 4 (`\eqref{1050}`). -/
def damaInitGrad {d₁ d₂ d b₀ : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (x₀ : LocalVec d₁) (y₀ : LocalVec d₂) (initBatch : Fin b₀ → Ξ) : LocalVec d :=
  batchAvg (fun s : Fin b₀ ↦ gradQ x₀ y₀ (initBatch s))

theorem damaInitGrad_def {d₁ d₂ d b₀ : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (x₀ : LocalVec d₁) (y₀ : LocalVec d₂) (initBatch : Fin b₀ → Ξ) :
    damaInitGrad gradQ x₀ y₀ initBatch = batchAvg (fun s : Fin b₀ ↦ gradQ x₀ y₀ (initBatch s)) :=
  rfl

/-- Network-stacked **DAMA** **GRACE** update `M_{i+1} = col{m_{1,i+1}, …, m_{K,i+1}}` sharing the
Bernoulli switch `π` across all `K` agents. -/
def damaBlockGraceStep {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (MPrev : BlockVec K d)
    (XPrev XCurr : BlockVec K d₁) (YPrev YCurr : BlockVec K d₂)
    (largeBatch : Fin K → Fin B → Ξ) (miniBatch : Fin K → Fin b → Ξ) : BlockVec K d :=
  blockCol fun k ↦
    damaGraceStep (gradQ k) β π (blockSlice MPrev k)
      (blockSlice XPrev k) (blockSlice XCurr k) (blockSlice YPrev k) (blockSlice YCurr k)
      (largeBatch k) (miniBatch k)

theorem damaBlockGraceStep_def {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (MPrev : BlockVec K d)
    (XPrev XCurr : BlockVec K d₁) (YPrev YCurr : BlockVec K d₂)
    (largeBatch : Fin K → Fin B → Ξ) (miniBatch : Fin K → Fin b → Ξ) :
    damaBlockGraceStep gradQ β π MPrev XPrev XCurr YPrev YCurr largeBatch miniBatch =
      blockCol fun k ↦
        damaGraceStep (gradQ k) β π (blockSlice MPrev k)
          (blockSlice XPrev k) (blockSlice XCurr k) (blockSlice YPrev k) (blockSlice YCurr k)
          (largeBatch k) (miniBatch k) := rfl

@[simp, grind =] theorem blockSlice_damaBlockGraceStep {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (MPrev : BlockVec K d)
    (XPrev XCurr : BlockVec K d₁) (YPrev YCurr : BlockVec K d₂)
    (largeBatch : Fin K → Fin B → Ξ) (miniBatch : Fin K → Fin b → Ξ) (k : Fin K) :
    blockSlice (damaBlockGraceStep gradQ β π MPrev XPrev XCurr YPrev YCurr largeBatch miniBatch) k =
      damaGraceStep (gradQ k) β π (blockSlice MPrev k)
        (blockSlice XPrev k) (blockSlice XCurr k) (blockSlice YPrev k) (blockSlice YCurr k)
        (largeBatch k) (miniBatch k) := by
  simp [damaBlockGraceStep_def]

/-! ### 3. Algorithm 4 Reduction & Table 3 Exact Specializations -/

/-- Exact equivalence between **GRACE** (`\eqref{main:GRACE}`) with `γ₁ = 1, γ₂ = 0` and the
Algorithm 4 **DAMA** update (`\eqref{main:DAMA:largebatch}`–`\eqref{main:DAMA:minibatch}`). -/
theorem graceStep_dama_eq {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (π : Bool) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr β 1 0 π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      damaGraceStep gradQ β π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch := by
  cases π with
  | true => rfl
  | false =>
    simp only [graceStep_false, damaGraceStep_false, one_smul, zero_smul, add_zero, gradDiff_def,
      batchAvg_sub]
    module

/-- Table 3, Row 1 (Full-batch GDA with `π = true, B = N`): recovers the full-batch gradient. -/
theorem graceStep_fullGda_true {d₁ d₂ d N b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (fullSamples : Fin N → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr 0 0 0 true gPrev xPrev xCurr yPrev yCurr fullSamples miniBatch =
      batchAvg (fun s : Fin N ↦ gradQ xCurr yCurr (fullSamples s)) := rfl

/-- Table 3, Row 2 (Full-batch GDA with `π = false, γ₁ = 0, γ₂ = 0, β = 1, b = N`): recovers the
full-batch gradient. -/
theorem graceStep_fullGda_false {d₁ d₂ d B N : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (fullSamples : Fin N → Ξ) :
    graceStep gradQ hCorr 1 0 0 false gPrev xPrev xCurr yPrev yCurr largeBatch fullSamples =
      batchAvg (fun s : Fin N ↦ gradQ xCurr yCurr (fullSamples s)) := by
  simp [graceStep_false]

/-- Table 3, Row 3 (Stochastic-GDA with `π = false, γ₁ = 0, γ₂ = 0, β = 1`): recovers the
`b`-minibatch stochastic gradient. -/
theorem graceStep_sgda {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr 1 0 0 false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := by
  simp [graceStep_false]

/-- Table 3, Row 4 (Heavy-Ball Momentum with `π = false, γ₁ = 0, γ₂ = 0`): recovers exponential
moving average `(1 - β) • gPrev + β • batchAvg (∇Q)`. -/
theorem graceStep_heavyBall {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr β 0 0 false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      (1 - β) • gPrev + β • batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) := by
  simp [graceStep_false]

/-- Table 3, Row 5 (STORM with `π = false, γ₁ = 1, γ₂ = 0, b = 1`): recovers
`stormSingleSampleUpdate` (`\eqref{main:STORMexpression}`). -/
theorem graceStep_storm {d₁ d₂ d B : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin 1 → Ξ) :
    graceStep gradQ hCorr β 1 0 false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      stormSingleSampleUpdate gradQ β 1 gPrev xPrev xCurr yPrev yCurr (miniBatch 0) := by
  simp [graceStep_false, stormSingleSampleUpdate_def]

/-- Table 3, Row 6 (Hessian-Corrected Momentum with `π = false, γ₁ = 0, γ₂ = 1, b = 1`): recovers
`momentumUpdate` (`\eqref{main:unifiedmomentum}`) with `γ₁ = 0, γ₂ = 1`. -/
theorem graceStep_hessianCorrected {d₁ d₂ d B : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin 1 → Ξ) :
    graceStep gradQ hCorr β 0 1 false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      momentumUpdate gradQ hCorr β 0 1 gPrev xPrev xCurr yPrev yCurr (miniBatch 0) := by
  simp [graceStep_false, momentumUpdate_def]

/-- Table 3, Rows 7–8 (Loopless SARAH / PAGE with `γ₁ = 1, γ₂ = 0, β = 0`): recovers
`looplessSarahUpdate` (`\eqref{main:looplesssarah}`). -/
theorem graceStep_looplessSarah {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (hCorr : LocalVec d₁ → LocalVec d₁ → LocalVec d₂ → LocalVec d₂ → Ξ → LocalVec d)
    (π : Bool) (gPrev : LocalVec d) (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    graceStep gradQ hCorr 0 1 0 π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch =
      looplessSarahUpdate gradQ π gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch := by
  cases π <;> simp [graceStep_def, looplessSarahUpdate_def]

/-! ### 4. Contraction Factors & Euclidean Expectation Identities -/

/-- Effective contraction parameter `β̄ = p + β - p β = 1 - (1 - p)(1 - β)` (`\eqref{1646}`). -/
def barBeta (p β : ℝ) : ℝ := p + β - p * β

theorem barBeta_def (p β : ℝ) : barBeta p β = p + β - p * β := rfl

/-- Increment variance factor `β' = p + β^2` (`\eqref{1646}`). -/
def betaPrime (p β : ℝ) : ℝ := p + β ^ 2

theorem betaPrime_def (p β : ℝ) : betaPrime p β = p + β ^ 2 := rfl

/-- Factorization `1 - barBeta p β = (1 - p) * (1 - β)`. -/
theorem one_sub_barBeta_eq (p β : ℝ) : 1 - barBeta p β = (1 - p) * (1 - β) := by
  rw [barBeta_def]; ring

/-- Nonnegativity and upper bound `barBeta p β ∈ [0, 1]` for `p, β ∈ [0, 1]`. -/
theorem barBeta_mem_Icc {p β : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    barBeta p β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [barBeta_def]
  exact ⟨by nlinarith [hp.1, hp.2, hβ.1, hβ.2], by nlinarith [hp.1, hp.2, hβ.1, hβ.2]⟩

/-- Comparison inequality `betaPrime p β ≤ 2 * barBeta p β` for `p, β ∈ [0, 1]`. -/
theorem betaPrime_le_two_mul_barBeta {p β : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    betaPrime p β ≤ 2 * barBeta p β := by
  rw [betaPrime_def, barBeta_def]
  have h1 : β ^ 2 ≤ β := by nlinarith [hβ.1, hβ.2]
  have h2 : 0 ≤ (1 - β) * p := mul_nonneg (sub_nonneg.2 hβ.2) hp.1
  have h3 : 0 ≤ (1 - p) * β := mul_nonneg (sub_nonneg.2 hp.2) hβ.1
  nlinarith

/-- Pairwise-orthogonal Euclidean expectation identity: if `Z : ι → Ω → E` has integrable pairwise
inner products and `∫ ⟪Z i ω, Z j ω⟫ ∂μ = 0` for `i ≠ j`, then
`∫ ‖∑ i, Z i ω‖^2 ∂μ = ∑ i, ∫ ‖Z i ω‖^2 ∂μ`. -/
theorem norm_sum_sq_eq_sum_norm_sq_of_integral_inner_eq_zero
    {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ι → Ω → E}
    (hint : ∀ i j : ι, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫) μ)
    (horth : ∀ i j : ι, i ≠ j → ∫ ω, ⟪Z i ω, Z j ω⟫ ∂μ = 0) :
    ∫ ω, ‖∑ i : ι, Z i ω‖ ^ 2 ∂μ = ∑ i : ι, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ :=
  TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i _ j _ ↦ hint i j) (fun i _ j _ hij ↦ horth i j hij)

/-- Two-term orthogonal expectation identity: if `U, V ∈ L²(μ)` satisfy `∫ ⟪U ω, V ω⟫ ∂μ = 0`, then
`∫ ‖U ω + V ω‖^2 ∂μ = ∫ ‖U ω‖^2 ∂μ + ∫ ‖V ω‖^2 ∂μ`. -/
theorem integral_norm_add_sq_of_integral_inner_eq_zero
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Ω → E} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (horth : ∫ ω, ⟪U ω, V ω⟫ ∂μ = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU2 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hV2 : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hUV : Integrable (fun ω ↦ ⟪U ω, V ω⟫) μ := hU.integrable_inner hV
  have h12 : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫) μ := hU2.add (hUV.const_mul 2)
  have hexp : (fun ω ↦ ‖U ω + V ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫) + ‖V ω‖ ^ 2 := by
    ext ω; rw [norm_add_sq_real]
  rw [hexp, integral_add h12 hV2, integral_add hU2 (hUV.const_mul 2), integral_const_mul,
    horth, mul_zero, add_zero]

/-- Elementary two-term squared-norm upper bound in Bochner expectation:
`∫ ‖U ω + V ω‖^2 ∂μ ≤ 2 * ∫ ‖U ω‖^2 ∂μ + 2 * ∫ ‖V ω‖^2 ∂μ`. -/
private lemma integral_norm_add_sq_le_two_mul
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Ω → E} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖U ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU2 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hV2 : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hUV : MemLp (fun ω ↦ U ω + V ω) 2 μ := hU.add hV
  have hUV2 : Integrable (fun ω ↦ ‖U ω + V ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hUV.aestronglyMeasurable).mp hUV
  have hpt : ∀ ω, ‖U ω + V ω‖ ^ 2 ≤ 2 * ‖U ω‖ ^ 2 + 2 * ‖V ω‖ ^ 2 := fun ω ↦ by
    have hpar := norm_add_sq_real (U ω) (V ω)
    have hsub := norm_sub_sq_real (U ω) (V ω)
    linarith [sq_nonneg ‖U ω - V ω‖]
  calc ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖U ω‖ ^ 2 + 2 * ‖V ω‖ ^ 2) ∂μ :=
        integral_mono hUV2 ((hU2.const_mul 2).add (hV2.const_mul 2)) hpt
    _ = 2 * ∫ ω, ‖U ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
        rw [integral_add (hU2.const_mul 2) (hV2.const_mul 2), integral_const_mul,
          integral_const_mul]

/-- Independent Bernoulli switching expectation formula: if `π : Ω → Bool` is independent of both
`fTrue` and `fFalse` with `μ.real {ω | π ω = true} = p` and `μ.real {ω | π ω = false} = 1 - p`,
then `∫ ‖if π ω then fTrue ω else fFalse ω‖^2 ∂μ` splits as
`p * ∫ ‖fTrue ω‖^2 ∂μ + (1 - p) * ∫ ‖fFalse ω‖^2 ∂μ`. -/
theorem integral_norm_if_bernoulli_sq
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E]
    {π : Ω → Bool} {fTrue fFalse : Ω → E} {p : ℝ}
    (hπ : Measurable π)
    (hpTrue : μ.real {ω | π ω = true} = p)
    (hpFalse : μ.real {ω | π ω = false} = 1 - p)
    (hTrue : MemLp fTrue 2 μ) (hFalse : MemLp fFalse 2 μ)
    (hIndTrue : IndepFun π (fun ω ↦ ‖fTrue ω‖ ^ 2) μ)
    (hIndFalse : IndepFun π (fun ω ↦ ‖fFalse ω‖ ^ 2) μ) :
    ∫ ω, ‖if π ω then fTrue ω else fFalse ω‖ ^ 2 ∂μ =
      p * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ + (1 - p) * ∫ ω, ‖fFalse ω‖ ^ 2 ∂μ := by
  let indT : Bool → ℝ := fun b ↦ if b then 1 else 0
  let indF : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hindT_m : Measurable indT := measurable_of_finite indT
  have hindF_m : Measurable indF := measurable_of_finite indF
  have hT2 : Integrable (fun ω ↦ ‖fTrue ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hTrue.aestronglyMeasurable).mp hTrue
  have hF2 : Integrable (fun ω ↦ ‖fFalse ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hFalse.aestronglyMeasurable).mp hFalse
  have hIndT_ind : IndepFun (indT ∘ π) (fun ω ↦ ‖fTrue ω‖ ^ 2) μ :=
    hIndTrue.comp hindT_m measurable_id
  have hIndF_ind : IndepFun (indF ∘ π) (fun ω ↦ ‖fFalse ω‖ ^ 2) μ :=
    hIndFalse.comp hindF_m measurable_id
  have hSetT : MeasurableSet {ω | π ω = true} := hπ (MeasurableSet.singleton true)
  have hSetF : MeasurableSet {ω | π ω = false} := hπ (MeasurableSet.singleton false)
  have hIndT_eq : (indT ∘ π) = Set.indicator {ω | π ω = true} (1 : Ω → ℝ) := by
    ext ω; cases h : π ω <;> simp [indT, Set.indicator, h]
  have hIndF_eq : (indF ∘ π) = Set.indicator {ω | π ω = false} (1 : Ω → ℝ) := by
    ext ω; cases h : π ω <;> simp [indF, Set.indicator, h]
  have hIndT_int : Integrable (indT ∘ π) μ := by
    rw [hIndT_eq]; exact (integrable_const (1 : ℝ)).indicator hSetT
  have hIndF_int : Integrable (indF ∘ π) μ := by
    rw [hIndF_eq]; exact (integrable_const (1 : ℝ)).indicator hSetF
  have hMulT_int : Integrable (fun ω ↦ (indT ∘ π) ω * ‖fTrue ω‖ ^ 2) μ :=
    hIndT_ind.integrable_mul hIndT_int hT2
  have hMulF_int : Integrable (fun ω ↦ (indF ∘ π) ω * ‖fFalse ω‖ ^ 2) μ :=
    hIndF_ind.integrable_mul hIndF_int hF2
  have hsplit : (fun ω ↦ ‖if π ω then fTrue ω else fFalse ω‖ ^ 2) =
      fun ω ↦ (indT ∘ π) ω * ‖fTrue ω‖ ^ 2 + (indF ∘ π) ω * ‖fFalse ω‖ ^ 2 := by
    ext ω; cases h : π ω <;> simp [indT, indF, h]
  have hIntT : ∫ ω, (indT ∘ π) ω ∂μ = p := by
    rw [hIndT_eq, integral_indicator_one hSetT, hpTrue]
  have hIntF : ∫ ω, (indF ∘ π) ω ∂μ = 1 - p := by
    rw [hIndF_eq, integral_indicator_one hSetF, hpFalse]
  rw [hsplit, integral_add hMulT_int hMulF_int,
    hIndT_ind.integral_fun_mul_eq_mul_integral hIndT_int.aestronglyMeasurable
      hT2.aestronglyMeasurable,
    hIndF_ind.integral_fun_mul_eq_mul_integral hIndF_int.aestronglyMeasurable
      hF2.aestronglyMeasurable,
    hIntT, hIntF]

/-! ### 5. One-Step GRACE Variance Contraction & Increment Bounds -/

/-- Centroid decomposition helper for `damaBlockGraceStep` on the `π = false` branch. -/
private lemma centroid_damaGrace_false_sub_eq {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d)
    (β : ℝ) (MPrev : BlockVec K d)
    (XPrev XCurr : BlockVec K d₁) (YPrev YCurr : BlockVec K d₂)
    (largeBatch : Fin K → Fin B → Ξ) (miniBatch : Fin K → Fin b → Ξ) :
    centroid (damaBlockGraceStep gradQ β false MPrev XPrev XCurr YPrev YCurr largeBatch miniBatch -
        blockCol fun k ↦ gradJ k (blockSlice XCurr k) (blockSlice YCurr k)) =
      (1 - β) • centroid (MPrev -
          blockCol fun k ↦ gradJ k (blockSlice XPrev k) (blockSlice YPrev k)) +
        ((1 - β) • ((K : ℝ)⁻¹ • ∑ k : Fin K,
            (batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice XCurr k) (blockSlice YCurr k) (miniBatch k s) -
                  gradQ k (blockSlice XPrev k) (blockSlice YPrev k) (miniBatch k s)) -
              (gradJ k (blockSlice XCurr k) (blockSlice YCurr k) -
                gradJ k (blockSlice XPrev k) (blockSlice YPrev k)))) +
          β • ((K : ℝ)⁻¹ • ∑ k : Fin K,
            (batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice XCurr k) (blockSlice YCurr k) (miniBatch k s)) -
              gradJ k (blockSlice XCurr k) (blockSlice YCurr k)))) := by
  simp only [centroid_def, blockSlice_sub, blockSlice_damaBlockGraceStep, blockSlice_blockCol,
    damaGraceStep_false, batchAvg_sub]
  rw [smul_comm (1 - β) (K : ℝ)⁻¹, smul_comm (1 - β) (K : ℝ)⁻¹, smul_comm β (K : ℝ)⁻¹,
    ← smul_add, ← smul_add]
  congr 1
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  module

/-- Agent-wise decomposition helper for `damaGraceStep` on the `π = false` branch. -/
private lemma damaGraceStep_false_sub_eq {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch -
        gradJ xCurr yCurr =
      (1 - β) • (gPrev - gradJ xPrev yPrev) +
        ((1 - β) • (batchAvg (fun s : Fin b ↦
              gradQ xCurr yCurr (miniBatch s) - gradQ xPrev yPrev (miniBatch s)) -
            (gradJ xCurr yCurr - gradJ xPrev yPrev)) +
          β • (batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) -
            gradJ xCurr yCurr)) := by
  simp only [damaGraceStep_false, batchAvg_sub]
  module

/-- Agent-wise increment decomposition helper on the `π = false` branch. -/
private lemma damaGraceStep_false_increment_decomp {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β false gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch - gPrev =
      ((-β) • (gPrev - gradJ xPrev yPrev) + (gradJ xCurr yCurr - gradJ xPrev yPrev)) +
        ((1 - β) • (batchAvg (fun s : Fin b ↦
              gradQ xCurr yCurr (miniBatch s) - gradQ xPrev yPrev (miniBatch s)) -
            (gradJ xCurr yCurr - gradJ xPrev yPrev)) +
          β • (batchAvg (fun s : Fin b ↦ gradQ xCurr yCurr (miniBatch s)) -
            gradJ xCurr yCurr)) := by
  simp only [damaGraceStep_false, batchAvg_sub]
  module

/-- Agent-wise increment decomposition helper on the `π = true` branch. -/
private lemma damaGraceStep_true_increment_decomp {d₁ d₂ d B b : ℕ} {Ξ : Type*}
    (gradQ : LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : LocalVec d₁ → LocalVec d₂ → LocalVec d)
    (β : ℝ) (gPrev : LocalVec d)
    (xPrev xCurr : LocalVec d₁) (yPrev yCurr : LocalVec d₂)
    (largeBatch : Fin B → Ξ) (miniBatch : Fin b → Ξ) :
    damaGraceStep gradQ β true gPrev xPrev xCurr yPrev yCurr largeBatch miniBatch - gPrev =
      (-(gPrev - gradJ xPrev yPrev) + (gradJ xCurr yCurr - gradJ xPrev yPrev)) +
        (batchAvg (fun s : Fin B ↦ gradQ xCurr yCurr (largeBatch s)) - gradJ xCurr yCurr) := by
  simp only [damaGraceStep_true]
  module

/-- Core Euclidean contraction estimate for a weighted GRACE error decomposition
`f = (1 - β) • errPrev + ((1 - β) • nDiff + β • nGrad)` under Bernoulli switching `π`. -/
private lemma grace_error_contraction_core
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p β c vLarge vGrad vDiff : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    {π : Ω → Bool} {fTrue fFalse errPrev nDiff nGrad : Ω → E}
    (hπ : Measurable π)
    (hpTrue : μ.real {ω | π ω = true} = p)
    (hpFalse : μ.real {ω | π ω = false} = 1 - p)
    (hTrue_L2 : MemLp fTrue 2 μ) (hErr_L2 : MemLp errPrev 2 μ)
    (hDiff_L2 : MemLp nDiff 2 μ) (hGrad_L2 : MemLp nGrad 2 μ)
    (hfFalse_eq : fFalse = fun ω ↦ (1 - β) • errPrev ω + ((1 - β) • nDiff ω + β • nGrad ω))
    (hIndTrue : IndepFun π (fun ω ↦ ‖fTrue ω‖ ^ 2) μ)
    (hIndFalse : IndepFun π (fun ω ↦ ‖fFalse ω‖ ^ 2) μ)
    (hOrthDiff : ∫ ω, ⟪errPrev ω, nDiff ω⟫ ∂μ = 0)
    (hOrthGrad : ∫ ω, ⟪errPrev ω, nGrad ω⟫ ∂μ = 0)
    (hLarge : c * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ ≤ vLarge)
    (hGrad : c * ∫ ω, ‖nGrad ω‖ ^ 2 ∂μ ≤ vGrad)
    (hDiff : c * ∫ ω, ‖nDiff ω‖ ^ 2 ∂μ ≤ vDiff) :
    c * ∫ ω, ‖if π ω then fTrue ω else fFalse ω‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * (c * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) +
        p * vLarge + (1 - p) * (2 * β ^ 2 * vGrad + 2 * (1 - β) ^ 2 * vDiff) := by
  have hU_L2 : MemLp (fun ω ↦ (1 - β) • errPrev ω) 2 μ := hErr_L2.const_smul (1 - β)
  have hV1_L2 : MemLp (fun ω ↦ (1 - β) • nDiff ω) 2 μ := hDiff_L2.const_smul (1 - β)
  have hV2_L2 : MemLp (fun ω ↦ β • nGrad ω) 2 μ := hGrad_L2.const_smul β
  have hV_L2 : MemLp (fun ω ↦ (1 - β) • nDiff ω + β • nGrad ω) 2 μ := hV1_L2.add hV2_L2
  have hFalse_L2 : MemLp fFalse 2 μ := by rw [hfFalse_eq]; exact hU_L2.add hV_L2
  rw [integral_norm_if_bernoulli_sq hπ hpTrue hpFalse hTrue_L2 hFalse_L2 hIndTrue hIndFalse]
  have hOrth : ∫ ω, ⟪(1 - β) • errPrev ω, (1 - β) • nDiff ω + β • nGrad ω⟫ ∂μ = 0 := by
    have h1 : Integrable (fun ω ↦ (1 - β) * ((1 - β) * ⟪errPrev ω, nDiff ω⟫)) μ :=
      ((hErr_L2.integrable_inner hDiff_L2).const_mul (1 - β)).const_mul (1 - β)
    have h2 : Integrable (fun ω ↦ (1 - β) * (β * ⟪errPrev ω, nGrad ω⟫)) μ :=
      ((hErr_L2.integrable_inner hGrad_L2).const_mul β).const_mul (1 - β)
    have heq : (fun ω ↦ ⟪(1 - β) • errPrev ω, (1 - β) • nDiff ω + β • nGrad ω⟫) =
        fun ω ↦ (1 - β) * ((1 - β) * ⟪errPrev ω, nDiff ω⟫) +
          (1 - β) * (β * ⟪errPrev ω, nGrad ω⟫) := by
      ext ω
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hOrthDiff, hOrthGrad]
    ring
  have hFalse_le : c * ∫ ω, ‖fFalse ω‖ ^ 2 ∂μ ≤
      (1 - β) * (c * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) +
        (2 * β ^ 2 * vGrad + 2 * (1 - β) ^ 2 * vDiff) := by
    rw [hfFalse_eq, integral_norm_add_sq_of_integral_inner_eq_zero hU_L2 hV_L2 hOrth]
    have hU_sq : ∫ ω, ‖(1 - β) • errPrev ω‖ ^ 2 ∂μ = (1 - β) ^ 2 * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have hV1_sq : ∫ ω, ‖(1 - β) • nDiff ω‖ ^ 2 ∂μ = (1 - β) ^ 2 * ∫ ω, ‖nDiff ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have hV2_sq : ∫ ω, ‖β • nGrad ω‖ ^ 2 ∂μ = β ^ 2 * ∫ ω, ‖nGrad ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have hV_le := mul_le_mul_of_nonneg_left (integral_norm_add_sq_le_two_mul hV1_L2 hV2_L2) hc
    rw [hV1_sq, hV2_sq] at hV_le
    have h1sub : (1 - β) ^ 2 ≤ 1 - β := by nlinarith [hβ.1, hβ.2]
    have herr_nn : 0 ≤ c * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ :=
      mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _)
    have hU_le : (1 - β) ^ 2 * (c * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) ≤
        (1 - β) * (c * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) := mul_le_mul_of_nonneg_right h1sub herr_nn
    have hD_le := mul_le_mul_of_nonneg_left hDiff (sq_nonneg (1 - β))
    have hG_le := mul_le_mul_of_nonneg_left hGrad (sq_nonneg β)
    rw [hU_sq]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hLarge hp.1
  have h2 := mul_le_mul_of_nonneg_left hFalse_le (sub_nonneg.2 hp.2)
  rw [one_sub_barBeta_eq]
  linarith

/-- **One-step centroid GRACE error contraction** (`γ₁ = 1, γ₂ = 0`, online `onlineVarTerm = σ^2`
or offline finite-sum `onlineVarTerm = 0`): under independent Bernoulli switching `π ~ Ber(p)`,
orthogonality of the previous centroid error against the zero-mean mini-batch noise, and
per-sample mini-batch variance/smoothness bounds, the expected squared centroid error contracts by
`1 - barBeta p β` without Young-inequality inflation. -/
theorem integral_norm_centroid_damaGraceStep_sub_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K d₁ d₂ d B b : ℕ}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d)
    {p β onlineVarTerm σ L_f : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (π : Ω → Bool) (MPrev : Ω → BlockVec K d)
    (XPrev XCurr : Ω → BlockVec K d₁) (YPrev YCurr : Ω → BlockVec K d₂)
    (largeBatch : Ω → Fin K → Fin B → Ξ) (miniBatch : Ω → Fin K → Fin b → Ξ)
    (hπ : Measurable π)
    (hpTrue : μ.real {ω | π ω = true} = p) (hpFalse : μ.real {ω | π ω = false} = 1 - p)
    (hErrPrev_L2 : MemLp (fun ω ↦ centroid (MPrev ω -
      blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))) 2 μ)
    (hLargeErr_L2 : MemLp (fun ω ↦ centroid (blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))) 2 μ)
    (hMiniDiff_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)))) 2 μ)
    (hMiniGrad_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))) 2 μ)
    (hIndTrue : IndepFun π (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2) μ)
    (hIndFalse : IndepFun π (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2) μ)
    (hOrthDiff : ∫ ω, ⟪centroid (MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)),
        (K : ℝ)⁻¹ • ∑ k : Fin K,
          (batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
                gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
            (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
              gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)))⟫ ∂μ = 0)
    (hOrthGrad : ∫ ω, ⟪centroid (MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)),
        (K : ℝ)⁻¹ • ∑ k : Fin K,
          (batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
            gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))⟫ ∂μ = 0)
    (hLargeBound : ∫ ω, ‖centroid (blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2 ∂μ ≤
      onlineVarTerm / ((K : ℝ) * (B : ℝ)))
    (hMiniGradBound : ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (b : ℝ)))
    (hMiniDiffBound : ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / ((K : ℝ) * (b : ℝ)) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) :
    ∫ ω, ‖centroid (damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
        blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * ∫ ω, ‖centroid (MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))‖ ^ 2 ∂μ +
        p * (onlineVarTerm / ((K : ℝ) * (B : ℝ))) +
        (1 - p) * (2 * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) *
            ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) := by
  let fTrue : Ω → LocalVec d := fun ω ↦
    centroid (damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))
  let fFalse : Ω → LocalVec d := fun ω ↦
    centroid (damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))
  have hfTrue_eq : fTrue = fun ω ↦ centroid (blockCol (fun k ↦
      batchAvg (fun s : Fin B ↦
        gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)) := by
    ext ω j; rfl
  have hfFalse_eq : fFalse = fun ω ↦
      (1 - β) • centroid (MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) +
        ((1 - β) • ((K : ℝ)⁻¹ • ∑ k : Fin K,
            (batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
                  gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
              (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
                gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)))) +
          β • ((K : ℝ)⁻¹ • ∑ k : Fin K,
            (batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
              gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)))) := by
    funext ω
    exact centroid_damaGrace_false_sub_eq gradQ gradJ β (MPrev ω) (XPrev ω) (XCurr ω)
      (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω)
  have hstep_if : (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
        blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2) =
      fun ω ↦ ‖if π ω then fTrue ω else fFalse ω‖ ^ 2 := by
    ext ω; cases π ω <;> simp [fTrue, fFalse]
  have hfTrue_L2 : MemLp fTrue 2 μ := by rw [hfTrue_eq]; exact hLargeErr_L2
  have hfTrue_le : 1 * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ ≤ onlineVarTerm / ((K : ℝ) * (B : ℝ)) := by
    rw [one_mul, hfTrue_eq]; exact hLargeBound
  have hGrad_le : 1 * ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (b : ℝ)) := by
    rw [one_mul]; exact hMiniGradBound
  have hDiff_le : 1 * ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / ((K : ℝ) * (b : ℝ)) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ) := by
    rw [one_mul]; exact hMiniDiffBound
  have hcore := grace_error_contraction_core (fTrue := fTrue) (fFalse := fFalse) (c := 1)
    hp hβ zero_le_one hπ hpTrue hpFalse hfTrue_L2 hErrPrev_L2 hMiniDiff_L2 hMiniGrad_L2
    hfFalse_eq hIndTrue hIndFalse hOrthDiff hOrthGrad hfTrue_le hGrad_le hDiff_le
  rw [hstep_if]
  simpa only [one_mul, mul_assoc] using hcore

/-- **One-step network-averaged per-agent GRACE error contraction** (`γ₁ = 1, γ₂ = 0`): bounds
`(K : ℝ)⁻¹ * ∫ ‖M_{i+1} - ∇J_{i+1}‖^2 ∂μ` with exact contraction factor `1 - barBeta p β` and
online/offline large-batch variance `onlineVarTerm / B`. -/
theorem integral_norm_damaGraceStep_sub_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K d₁ d₂ d B b : ℕ}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d)
    {p β onlineVarTerm σ L_f : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (π : Ω → Bool) (MPrev : Ω → BlockVec K d)
    (XPrev XCurr : Ω → BlockVec K d₁) (YPrev YCurr : Ω → BlockVec K d₂)
    (largeBatch : Ω → Fin K → Fin B → Ξ) (miniBatch : Ω → Fin K → Fin b → Ξ)
    (hπ : Measurable π)
    (hpTrue : μ.real {ω | π ω = true} = p) (hpFalse : μ.real {ω | π ω = false} = 1 - p)
    (hErrPrev_L2 : MemLp (fun ω ↦ MPrev ω -
      blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) 2 μ)
    (hLargeErr_L2 : MemLp (fun ω ↦ blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)) 2 μ)
    (hMiniDiff_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))) 2 μ)
    (hMiniGrad_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)) 2 μ)
    (hIndTrue : IndepFun π (fun ω ↦ ‖damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2) μ)
    (hIndFalse : IndepFun π (fun ω ↦ ‖damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2) μ)
    (hOrthDiff : ∫ ω, ⟪MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k),
        blockCol fun k ↦
          batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
                gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
            (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
              gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))⟫ ∂μ = 0)
    (hOrthGrad : ∫ ω, ⟪MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k),
        blockCol fun k ↦
          batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
            gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)⟫ ∂μ = 0)
    (hLargeBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2 ∂μ ≤
      onlineVarTerm / (B : ℝ))
    (hMiniGradBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2 ∂μ ≤
      σ ^ 2 / (b : ℝ))
    (hMiniDiffBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / (b : ℝ) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
        blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * ((K : ℝ)⁻¹ * ∫ ω, ‖MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)‖ ^ 2 ∂μ) +
        p * (onlineVarTerm / (B : ℝ)) +
        (1 - p) * (2 * β ^ 2 * (σ ^ 2 / (b : ℝ)) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) *
            ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) := by
  let fTrue : Ω → BlockVec K d := fun ω ↦
    damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)
  let fFalse : Ω → BlockVec K d := fun ω ↦
    damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)
  have hfTrue_eq : fTrue = fun ω ↦ blockCol (fun k ↦
      batchAvg (fun s : Fin B ↦
        gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) := by
    ext ω p'; rfl
  have hfFalse_eq : fFalse = fun ω ↦
      (1 - β) • (MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) +
        ((1 - β) • (blockCol fun k ↦
            batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
                  gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
              (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
                gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))) +
          β • (blockCol fun k ↦
            batchAvg (fun s : Fin b ↦
                gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
              gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k))) := by
    funext ω
    apply blockVec_ext
    intro k
    simp only [fFalse, blockSlice_sub, blockSlice_add, blockSlice_smul,
      blockSlice_damaBlockGraceStep, blockSlice_blockCol]
    exact damaGraceStep_false_sub_eq (gradQ k) (gradJ k) β (blockSlice (MPrev ω) k)
      (blockSlice (XPrev ω) k) (blockSlice (XCurr ω) k) (blockSlice (YPrev ω) k)
      (blockSlice (YCurr ω) k) (largeBatch ω k) (miniBatch ω k)
  have hstep_if : (fun ω ↦ ‖damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) -
        blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2) =
      fun ω ↦ ‖if π ω then fTrue ω else fFalse ω‖ ^ 2 := by
    ext ω; cases π ω <;> simp [fTrue, fFalse]
  have hfTrue_L2 : MemLp fTrue 2 μ := by rw [hfTrue_eq]; exact hLargeErr_L2
  have hfTrue_le : (K : ℝ)⁻¹ * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ ≤ onlineVarTerm / (B : ℝ) := by
    rw [hfTrue_eq]; exact hLargeBound
  have hcore := grace_error_contraction_core (fTrue := fTrue) (fFalse := fFalse) (c := (K : ℝ)⁻¹)
    hp hβ (inv_nonneg.2 (Nat.cast_nonneg K)) hπ hpTrue hpFalse hfTrue_L2 hErrPrev_L2
    hMiniDiff_L2 hMiniGrad_L2 hfFalse_eq hIndTrue hIndFalse hOrthDiff hOrthGrad hfTrue_le
    hMiniGradBound hMiniDiffBound
  rw [hstep_if]
  simpa only [mul_assoc] using hcore

/-- **One-step GRACE estimator increment bound** (`γ₁ = 1, γ₂ = 0`): bounds the network-averaged
expected squared increment `(K : ℝ)⁻¹ * ∫ ‖M_{i+1} - M_i‖^2 ∂μ` in terms of
`betaPrime p β * S_i`, large-batch and mini-batch noise variances, and the true/stochastic gradient
smoothness increments `(K : ℝ)⁻¹ * ∫ (‖X_{i+1} - X_i‖^2 + ‖Y_{i+1} - Y_i‖^2) ∂μ`. -/
theorem integral_norm_damaGraceStep_sub_prev_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K d₁ d₂ d B b : ℕ}
    (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d)
    {p β onlineVarTerm σ L_f : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (π : Ω → Bool) (MPrev : Ω → BlockVec K d)
    (XPrev XCurr : Ω → BlockVec K d₁) (YPrev YCurr : Ω → BlockVec K d₂)
    (largeBatch : Ω → Fin K → Fin B → Ξ) (miniBatch : Ω → Fin K → Fin b → Ξ)
    (hπ : Measurable π)
    (hpTrue : μ.real {ω | π ω = true} = p) (hpFalse : μ.real {ω | π ω = false} = 1 - p)
    (hErrPrev_L2 : MemLp (fun ω ↦ MPrev ω -
      blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) 2 μ)
    (hTrueDiff_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
        gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) 2 μ)
    (hLargeErr_L2 : MemLp (fun ω ↦ blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)) 2 μ)
    (hMiniDiff_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))) 2 μ)
    (hMiniGrad_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)) 2 μ)
    (hIndTrue : IndepFun π (fun ω ↦ ‖damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω‖ ^ 2) μ)
    (hIndFalse : IndepFun π (fun ω ↦ ‖damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω‖ ^ 2) μ)
    (hOrthLarge : ∫ ω, ⟪-(MPrev ω -
            blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) +
          blockCol (fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
            gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)),
        blockCol (fun k ↦ batchAvg (fun s : Fin B ↦
            gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
          blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)⟫ ∂μ = 0)
    (hOrthMiniDiff : ∫ ω, ⟪(-β) • (MPrev ω -
            blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) +
          blockCol (fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
            gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)),
        blockCol fun k ↦
          batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
                gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
            (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
              gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))⟫ ∂μ = 0)
    (hOrthMiniGrad : ∫ ω, ⟪(-β) • (MPrev ω -
            blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)) +
          blockCol (fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
            gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)),
        blockCol fun k ↦
          batchAvg (fun s : Fin b ↦
              gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
            gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)⟫ ∂μ = 0)
    (hTrueDiffBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
        gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ))
    (hLargeBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol (fun k ↦
        batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
      blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2 ∂μ ≤
      onlineVarTerm / (B : ℝ))
    (hMiniGradBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
        gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)‖ ^ 2 ∂μ ≤
      σ ^ 2 / (b : ℝ))
    (hMiniDiffBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      batchAvg (fun s : Fin b ↦
          gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
            gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
        (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
          gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / (b : ℝ) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω‖ ^ 2 ∂μ ≤
      2 * betaPrime p β * ((K : ℝ)⁻¹ * ∫ ω, ‖MPrev ω -
          blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)‖ ^ 2 ∂μ) +
        (p * (onlineVarTerm / (B : ℝ)) + 2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
        (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ) := by
  let fTrue : Ω → BlockVec K d := fun ω ↦
    damaBlockGraceStep gradQ β true (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω
  let fFalse : Ω → BlockVec K d := fun ω ↦
    damaBlockGraceStep gradQ β false (MPrev ω)
      (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω
  let errPrev : Ω → BlockVec K d := fun ω ↦
    MPrev ω - blockCol fun k ↦ gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)
  let tDiff : Ω → BlockVec K d := fun ω ↦ blockCol fun k ↦
    gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
      gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k)
  let nLarge : Ω → BlockVec K d := fun ω ↦ blockCol (fun k ↦
      batchAvg (fun s : Fin B ↦
        gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (largeBatch ω k s))) -
    blockCol fun k ↦ gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)
  let nDiff : Ω → BlockVec K d := fun ω ↦ blockCol fun k ↦
    batchAvg (fun s : Fin b ↦
        gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s) -
          gradQ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k) (miniBatch ω k s)) -
      (gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) -
        gradJ k (blockSlice (XPrev ω) k) (blockSlice (YPrev ω) k))
  let nGrad : Ω → BlockVec K d := fun ω ↦ blockCol fun k ↦
    batchAvg (fun s : Fin b ↦
        gradQ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k) (miniBatch ω k s)) -
      gradJ k (blockSlice (XCurr ω) k) (blockSlice (YCurr ω) k)
  have hfTrue_eq : fTrue = fun ω ↦ (-errPrev ω + tDiff ω) + nLarge ω := by
    funext ω; apply blockVec_ext; intro k
    simp only [fTrue, errPrev, tDiff, nLarge, blockSlice_sub, blockSlice_add, blockSlice_neg,
      blockSlice_damaBlockGraceStep, blockSlice_blockCol]
    exact damaGraceStep_true_increment_decomp (gradQ k) (gradJ k) β (blockSlice (MPrev ω) k)
      (blockSlice (XPrev ω) k) (blockSlice (XCurr ω) k) (blockSlice (YPrev ω) k)
      (blockSlice (YCurr ω) k) (largeBatch ω k) (miniBatch ω k)
  have hfFalse_eq : fFalse = fun ω ↦ ((-β) • errPrev ω + tDiff ω) +
      ((1 - β) • nDiff ω + β • nGrad ω) := by
    funext ω; apply blockVec_ext; intro k
    simp only [fFalse, errPrev, tDiff, nDiff, nGrad, blockSlice_sub, blockSlice_add,
      blockSlice_smul, blockSlice_damaBlockGraceStep, blockSlice_blockCol]
    exact damaGraceStep_false_increment_decomp (gradQ k) (gradJ k) β (blockSlice (MPrev ω) k)
      (blockSlice (XPrev ω) k) (blockSlice (XCurr ω) k) (blockSlice (YPrev ω) k)
      (blockSlice (YCurr ω) k) (largeBatch ω k) (miniBatch ω k)
  have hNegErr_L2 : MemLp (fun ω ↦ -errPrev ω) 2 μ := hErrPrev_L2.neg
  have hBetaErr_L2 : MemLp (fun ω ↦ (-β) • errPrev ω) 2 μ := hErrPrev_L2.const_smul (-β)
  have hDetT_L2 : MemLp (fun ω ↦ -errPrev ω + tDiff ω) 2 μ := hNegErr_L2.add hTrueDiff_L2
  have hfTrue_L2 : MemLp fTrue 2 μ := by rw [hfTrue_eq]; exact hDetT_L2.add hLargeErr_L2
  have hDetF_L2 : MemLp (fun ω ↦ (-β) • errPrev ω + tDiff ω) 2 μ := hBetaErr_L2.add hTrueDiff_L2
  have hV1_L2 : MemLp (fun ω ↦ (1 - β) • nDiff ω) 2 μ := hMiniDiff_L2.const_smul (1 - β)
  have hV2_L2 : MemLp (fun ω ↦ β • nGrad ω) 2 μ := hMiniGrad_L2.const_smul β
  have hV_L2 : MemLp (fun ω ↦ (1 - β) • nDiff ω + β • nGrad ω) 2 μ := hV1_L2.add hV2_L2
  have hfFalse_L2 : MemLp fFalse 2 μ := by rw [hfFalse_eq]; exact hDetF_L2.add hV_L2
  have hstep_if : (fun ω ↦ ‖damaBlockGraceStep gradQ β (π ω) (MPrev ω)
        (XPrev ω) (XCurr ω) (YPrev ω) (YCurr ω) (largeBatch ω) (miniBatch ω) - MPrev ω‖ ^ 2) =
      fun ω ↦ ‖if π ω then fTrue ω else fFalse ω‖ ^ 2 := by
    ext ω; cases π ω <;> simp [fTrue, fFalse]
  rw [hstep_if, integral_norm_if_bernoulli_sq hπ hpTrue hpFalse hfTrue_L2 hfFalse_L2
    hIndTrue hIndFalse]
  have hKinv_nn : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg K)
  have hTrue_le : (K : ℝ)⁻¹ * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ ≤
      2 * ((K : ℝ)⁻¹ * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) +
        2 * (L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) +
        onlineVarTerm / (B : ℝ) := by
    rw [hfTrue_eq, integral_norm_add_sq_of_integral_inner_eq_zero hDetT_L2 hLargeErr_L2 hOrthLarge]
    have hDetT_le := mul_le_mul_of_nonneg_left
      (integral_norm_add_sq_le_two_mul hNegErr_L2 hTrueDiff_L2) hKinv_nn
    have hneg_norm : ∫ ω, ‖-errPrev ω‖ ^ 2 ∂μ = ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ := by
      simp only [norm_neg]
    rw [hneg_norm] at hDetT_le
    linarith [hDetT_le, hTrueDiffBound, hLargeBound]
  have hOrthF : ∫ ω, ⟪(-β) • errPrev ω + tDiff ω, (1 - β) • nDiff ω + β • nGrad ω⟫ ∂μ = 0 := by
    have h1 : Integrable (fun ω ↦ (1 - β) * ⟪(-β) • errPrev ω + tDiff ω, nDiff ω⟫) μ :=
      (hDetF_L2.integrable_inner hMiniDiff_L2).const_mul (1 - β)
    have h2 : Integrable (fun ω ↦ β * ⟪(-β) • errPrev ω + tDiff ω, nGrad ω⟫) μ :=
      (hDetF_L2.integrable_inner hMiniGrad_L2).const_mul β
    have heq : (fun ω ↦ ⟪(-β) • errPrev ω + tDiff ω, (1 - β) • nDiff ω + β • nGrad ω⟫) =
        fun ω ↦ (1 - β) * ⟪(-β) • errPrev ω + tDiff ω, nDiff ω⟫ +
          β * ⟪(-β) • errPrev ω + tDiff ω, nGrad ω⟫ := by
      ext ω
      simp only [inner_add_right, real_inner_smul_right]
    rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul, hOrthMiniDiff,
      hOrthMiniGrad]
    ring
  have hFalse_le : (K : ℝ)⁻¹ * ∫ ω, ‖fFalse ω‖ ^ 2 ∂μ ≤
      2 * β ^ 2 * ((K : ℝ)⁻¹ * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) +
        2 * (L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) +
        2 * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ) *
          ((K : ℝ)⁻¹ * ∫ ω, (‖XCurr ω - XPrev ω‖ ^ 2 + ‖YCurr ω - YPrev ω‖ ^ 2) ∂μ)) +
        2 * β ^ 2 * (σ ^ 2 / (b : ℝ)) := by
    rw [hfFalse_eq, integral_norm_add_sq_of_integral_inner_eq_zero hDetF_L2 hV_L2 hOrthF]
    have hDetF_le := mul_le_mul_of_nonneg_left
      (integral_norm_add_sq_le_two_mul hBetaErr_L2 hTrueDiff_L2) hKinv_nn
    have hNegBeta : ∫ ω, ‖(-β) • errPrev ω‖ ^ 2 ∂μ = β ^ 2 * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, integral_const_mul]
    rw [hNegBeta] at hDetF_le
    have hV_le := mul_le_mul_of_nonneg_left (integral_norm_add_sq_le_two_mul hV1_L2 hV2_L2) hKinv_nn
    have hV1_sq : ∫ ω, ‖(1 - β) • nDiff ω‖ ^ 2 ∂μ = (1 - β) ^ 2 * ∫ ω, ‖nDiff ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have hV2_sq : ∫ ω, ‖β • nGrad ω‖ ^ 2 ∂μ = β ^ 2 * ∫ ω, ‖nGrad ω‖ ^ 2 ∂μ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    rw [hV1_sq, hV2_sq] at hV_le
    have hD_le := mul_le_mul_of_nonneg_left hMiniDiffBound (sq_nonneg (1 - β))
    have hG_le := mul_le_mul_of_nonneg_left hMiniGradBound (sq_nonneg β)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hTrue_le hp.1
  have h2 := mul_le_mul_of_nonneg_left hFalse_le (sub_nonneg.2 hp.2)
  have herr_nn : 0 ≤ (K : ℝ)⁻¹ * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ :=
    mul_nonneg hKinv_nn (integral_nonneg fun _ ↦ sq_nonneg _)
  have hβp_le : p + (1 - p) * β ^ 2 ≤ betaPrime p β := by
    rw [betaPrime_def]; nlinarith [hp.1, sq_nonneg β]
  have hErr_drop : 2 * (p + (1 - p) * β ^ 2) * ((K : ℝ)⁻¹ * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) ≤
      2 * betaPrime p β * ((K : ℝ)⁻¹ * ∫ ω, ‖errPrev ω‖ ^ 2 ∂μ) := by
    nlinarith [hβp_le, herr_nn]
  have hstep_comb : (K : ℝ)⁻¹ * (p * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ + (1 - p) * ∫ ω, ‖fFalse ω‖ ^ 2 ∂μ) =
      p * ((K : ℝ)⁻¹ * ∫ ω, ‖fTrue ω‖ ^ 2 ∂μ) +
        (1 - p) * ((K : ℝ)⁻¹ * ∫ ω, ‖fFalse ω‖ ^ 2 ∂μ) := by ring
  rw [hstep_comb]
  have hdiv_rw : (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 =
      2 * (p + (1 - p)) * L_f ^ 2 + 2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) := by ring
  rw [hdiv_rw]
  linarith [h1, h2, hErr_drop]

end

end Papers.arxiv_2512_13920
