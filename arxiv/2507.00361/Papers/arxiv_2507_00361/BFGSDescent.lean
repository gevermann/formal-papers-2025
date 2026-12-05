module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2507_00361.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Line Search, BFGS Potential Descent, Suboptimality Product, and Log-Bisection

Formalization of the descent and potential-function foundations from `arXiv:2507.00361v2`:

1. **Lemma B.1 (`lemma_line_search`)**: step and trajectory Armijo–Wolfe lower bounds
   `pHat ≥ α` and `nHat ≥ 1 - β` along BFGS directions (`lemma_line_search_step_unweighted`,
   `lemma_line_search_step`, `lemma_line_search_trajectory`).
2. **Proposition B.2 (`lemma_BFGS`)**: exact log-determinant potential identities
   (`potentialPsi_weightedBFGSMat_bfgsUpdate_eq`,
   `potentialPsi_weightedBFGSMat_bfgsUpdate_eq_rhoVal`), upper bounds
   (`potentialPsi_weightedBFGSMat_bfgsUpdate_le`,
   `potentialPsi_weightedBFGSMat_bfgsUpdate_le_rhoVal`), and telescoping sum of logs
   (`sum_log_cosThetaSq_div_mHat_ge`).
3. **Proposition B.6 (`lemma_bound`)**: step-level algebraic cancellation, weighted AM–GM
   product bound (`prod_le_one_sub_geom_mean_pow`), convex stationarity
   (`eq_of_gradient_eq_zero_of_convex`), and suboptimality bound
   (`suboptimality_ratio_le_geom_mean_product`).
4. **Algorithm 1 (`algo_wolfe`)**: log-bisection weak-Wolfe state machine (`LogBisectionState`,
   `logBisectionStep`, `logBisectionSeq`, `logBisectionStopIdx`, `logBisectionCount`),
   Phase-1 prefix laws, bracket invariants, and Phase-2 log-width halving.

All results hold under standard Lean axioms.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 0. Vector and Weighted Pairing Helpers -/

section VectorHelpers

private lemma ofLp_ne_zero {ι : Type*} {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : v.ofLp ≠ 0 :=
  fun h0 ↦ hv ((WithLp.ofLp_eq_zero _).mp h0)

private lemma dotProduct_self_pos' {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hw

private lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w := by
  simpa only [star_trivial] using dotProduct_self_star_nonneg w

private lemma dotProduct_sq_le_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  classical
  simpa only [Matrix.one_mulVec] using
    Optimization.sq_dotProduct_mulVec_le_of_posDef (Matrix.PosDef.one (n := ι) (R := ℝ)) u v

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma traj_step {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} (htraj : IsArmijoWolfeBFGS f α β x B η) (t : ℕ) :
    0 < η t ∧ x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
      B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
        (gradient f (x (t + 1)) - gradient f (x t)).ofLp := by
  rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def] at htraj; exact htraj.1 t

private lemma traj_wolfe {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} (htraj : IsArmijoWolfeBFGS f α β x B η) (t : ℕ) :
    SatisfiesArmijoWolfeStep f α β (x t) (qnDir f (B t) (x t)) (η t) := by
  rw [isArmijoWolfeBFGS_def] at htraj; exact htraj.2 t

private lemma sqrt_mul_inv_one {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma inv_mul_sqrt_one {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma dotProduct_grad_step {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hx_next : x_next = x + η • qnDir f B x) :
    (gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp = η * ⟪gradient f x, qnDir f B x⟫_ℝ := by
  rw [hx_next, add_sub_cancel_left, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Nonzero Euclidean vectors map to nonzero `P`-weighted step vectors when `P.PosDef`. -/
theorem weightedStep_ne_zero {P : Matrix ι ι ℝ} (hP : P.PosDef) {s : EuclideanSpace ℝ ι}
    (hs : s ≠ 0) : weightedStep P s ≠ 0 := fun h0 ↦ ofLp_ne_zero hs <| by
  have h := congrArg ((CFC.sqrt P)⁻¹ *ᵥ ·) h0
  rwa [weightedStep_def, Matrix.mulVec_mulVec, inv_mul_sqrt_one hP, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h

/-- Strict positivity of `‖ŝ‖²` when `P.PosDef` and `s ≠ 0`. -/
theorem weightedStep_dotProduct_pos {P : Matrix ι ι ℝ} (hP : P.PosDef) {s : EuclideanSpace ℝ ι}
    (hs : s ≠ 0) : 0 < weightedStep P s ⬝ᵥ weightedStep P s :=
  dotProduct_self_pos' (weightedStep_ne_zero hP hs)

/-- Nonzero Euclidean vectors map to nonzero `P`-weighted gradients when `P.PosDef`. -/
theorem weightedGrad_ne_zero {P : Matrix ι ι ℝ} (hP : P.PosDef) {g : EuclideanSpace ℝ ι}
    (hg : g ≠ 0) : weightedGrad P g ≠ 0 := fun h0 ↦ ofLp_ne_zero hg <| by
  have h := congrArg (CFC.sqrt P *ᵥ ·) h0
  rwa [weightedGrad_def, Matrix.mulVec_mulVec, sqrt_mul_inv_one hP, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h

/-- Strict positivity of `‖ĝ‖²` when `P.PosDef` and `g ≠ 0`. -/
theorem weightedGrad_dotProduct_pos {P : Matrix ι ι ℝ} (hP : P.PosDef) {g : EuclideanSpace ℝ ι}
    (hg : g ≠ 0) : 0 < weightedGrad P g ⬝ᵥ weightedGrad P g :=
  dotProduct_self_pos' (weightedGrad_ne_zero hP hg)

/-- Strict descent along the quasi-Newton direction `-B⁻¹ ∇f(x)` when `B.PosDef` and `∇f(x) ≠ 0`. -/
theorem dotProduct_neg_gradient_qnDir_pos {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hB : B.PosDef) (hg : gradient f x ≠ 0) :
    0 < -⟪gradient f x, qnDir f B x⟫_ℝ := by
  have hlt : ⟪gradient f x, qnDir f B x⟫_ℝ < 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, qnDir_ofLp, dotProduct_comm]
    exact Optimization.dotProduct_neg_inv_mulVec_lt_zero hB (ofLp_ne_zero hg)
  linarith

/-- Strict descent pairing `0 < -(∇f(x)ᵀ (x_next - x))` for `x_next = x + η • qnDir f B x`
with `η > 0`, `B.PosDef`, and `∇f(x) ≠ 0`. -/
theorem dotProduct_neg_gradient_step_pos {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    0 < -((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) := by
  rw [dotProduct_grad_step hx_next, neg_mul_eq_mul_neg]
  exact mul_pos hη (dotProduct_neg_gradient_qnDir_pos hB hg)

end VectorHelpers

/-! ### 1. Lemma B.1: Line-Search Inequalities -/

section LemmaLineSearch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma B.1 (unweighted step form, `main.tex:542`)**: Armijo–Wolfe step bounds on
`f(x_next) ≤ f(x)`, `(f(x) - f(x_next)) / (-∇f(x)ᵀ s) ≥ α`, and
`(yᵀ s) / (-∇f(x)ᵀ s) ≥ 1 - β`. -/
theorem lemma_line_search_step_unweighted {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    {α β : ℝ} {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hB : B.PosDef)
    (hstep : SatisfiesArmijoWolfeStep f α β x (qnDir f B x) η) (hα : 0 ≤ α) (hβ1 : β < 1)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    0 < -((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) ∧
      0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp ∧
      f x_next ≤ f x ∧
      α ≤ (f x - f x_next) / (-((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp)) ∧
      1 - β ≤ ((gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) /
        (-((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp)) := by
  rw [satisfiesArmijoWolfeStep_iff] at hstep
  rcases hstep with ⟨⟨hη, harm⟩, hcurv⟩
  have hgd := dotProduct_neg_gradient_qnDir_pos hB hg
  have hgs_eq : -((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) =
      η * (-⟪gradient f x, qnDir f B x⟫_ℝ) := by rw [dotProduct_grad_step hx_next]; ring
  have hgs_pos : 0 < -((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) := by
    rw [hgs_eq]; exact mul_pos hη hgd
  have hinner : (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp =
      η * (⟪gradient f (x + η • qnDir f B x), qnDir f B x⟫_ℝ -
        ⟪gradient f x, qnDir f B x⟫_ℝ) := by
    rw [hx_next, add_sub_cancel_left, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
      WithLp.ofLp_sub, sub_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
      dotProduct_comm _ (gradient f (x + η • qnDir f B x)).ofLp,
      dotProduct_comm _ (gradient f x).ofLp]
  have hys_ge : (1 - β) * (-((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp)) ≤
      (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp := by
    rw [hinner, hgs_eq]; nlinarith
  have hys_pos := lt_of_lt_of_le (mul_pos (sub_pos.mpr hβ1) hgs_pos) hys_ge
  have harm_ge : α * (-((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp)) ≤ f x - f x_next := by
    rw [hgs_eq, ← hx_next] at *; linarith
  exact ⟨hgs_pos, hys_pos, by nlinarith [mul_nonneg hα hgs_pos.le],
    (le_div_iff₀ hgs_pos).mpr harm_ge, (le_div_iff₀ hgs_pos).mpr hys_ge⟩

/-- **Lemma B.1**: weighted step bounds `α ≤ pHat` and
`1 - β ≤ nHat` for any `P.PosDef`. -/
theorem lemma_line_search_step {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ} {α β : ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hB : B.PosDef)
    (hstep : SatisfiesArmijoWolfeStep f α β x (qnDir f B x) η) (hα : 0 ≤ α) (hβ1 : β < 1)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    0 < -((gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) ∧
      0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp ∧
      f x_next ≤ f x ∧
      α ≤ pHat f P x x_next ∧
      1 - β ≤ nHat f P x x_next := by
  obtain ⟨hgs, hys, hfx, hp, hn⟩ :=
    lemma_line_search_step_unweighted hB hstep hα hβ1 hg hx_next
  exact ⟨hgs, hys, hfx,
    by simpa only [pHat_def, dotProduct_weightedGrad_weightedStep hP] using hp,
    by simpa only [nHat_def, dotProduct_weightedGradDiff_weightedStep hP,
      dotProduct_weightedGrad_weightedStep hP] using hn⟩

/-- **Lemma B.1 (trajectory form)**: Armijo–Wolfe step bounds and strict positivity of weighted
pairings and norms along an `IsArmijoWolfeBFGS` trajectory whenever `∇f(x_t) ≠ 0`. -/
theorem lemma_line_search_trajectory {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) {t : ℕ} (hg : gradient f (x t) ≠ 0) :
    f (x (t + 1)) ≤ f (x t) ∧
      α ≤ pHat f P (x t) (x (t + 1)) ∧
      1 - β ≤ nHat f P (x t) (x (t + 1)) ∧
      0 < -(weightedGrad P (gradient f (x t)) ⬝ᵥ weightedStep P (x (t + 1) - x t)) ∧
      0 < weightedGradDiff P (gradient f (x (t + 1)) - gradient f (x t)) ⬝ᵥ
        weightedStep P (x (t + 1) - x t) ∧
      (x (t + 1) - x t).ofLp ≠ 0 ∧
      0 < weightedStep P (x (t + 1) - x t) ⬝ᵥ weightedStep P (x (t + 1) - x t) ∧
      0 < weightedGrad P (gradient f (x t)) ⬝ᵥ weightedGrad P (gradient f (x t)) ∧
      0 < (gradient f (x t)).ofLp ⬝ᵥ (gradient f (x t)).ofLp := by
  obtain ⟨hgs, hys, hfx, hp, hn⟩ := lemma_line_search_step (htraj.posDef_B hβ1 hB0 t)
    (traj_wolfe htraj t) hα hβ1 hg (traj_step htraj t).2.1 P hP
  have hs_ne : x (t + 1) - x t ≠ 0 := fun h0 ↦ by
    rw [h0, WithLp.ofLp_zero, dotProduct_zero, neg_zero] at hgs; exact lt_irrefl 0 hgs
  exact ⟨hfx, hp, hn, by rwa [dotProduct_weightedGrad_weightedStep hP],
    by rwa [dotProduct_weightedGradDiff_weightedStep hP], ofLp_ne_zero hs_ne,
    weightedStep_dotProduct_pos hP hs_ne, weightedGrad_dotProduct_pos hP hg,
    dotProduct_self_pos' (ofLp_ne_zero hg)⟩

end LemmaLineSearch

/-! ### 2. Proposition B.2: Potential Decrease and Sum of Logs -/

section PropositionBFGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact action `B̂ ŝ = -η ĝ` along the BFGS update step `x_next = x + η d`. -/
theorem weightedBFGSMat_mulVec_weightedStep {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef)
    (hx_next : x_next = x + η • qnDir f B x) :
    weightedBFGSMat P B *ᵥ weightedStep P (x_next - x) =
      (-η) • weightedGrad P (gradient f x) := by
  have hB_det : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hmul_sqrt := inv_mul_sqrt_one hP
  rw [weightedBFGSMat_def, weightedStep_def, weightedGrad_def, hx_next, add_sub_cancel_left,
    WithLp.ofLp_smul, qnDir_ofLp, smul_neg, ← neg_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1; rw [Matrix.mulVec_mulVec]
  have h1 : (CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹ * CFC.sqrt P = (CFC.sqrt P)⁻¹ * B := by
    rw [Matrix.mul_assoc, hmul_sqrt, Matrix.mul_one]
  rw [h1, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_det, Matrix.mul_one]

private lemma weightedStep_ne_zero_of_step {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    weightedStep P (x_next - x) ≠ 0 :=
  weightedStep_ne_zero hP fun h0 ↦ by
    have hgs := dotProduct_neg_gradient_step_pos hB hη hg hx_next
    rw [h0, WithLp.ofLp_zero, dotProduct_zero, neg_zero] at hgs; exact lt_irrefl 0 hgs

/-- Positivity of `ŝᵀ B̂ ŝ` along a nonstationary BFGS step. -/
theorem weightedStep_dotProduct_weightedBFGSMat_pos {f : EuclideanSpace ℝ ι → ℝ}
    {P B : Matrix ι ι ℝ} {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef)
    (hη : 0 < η) (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    0 < weightedStep P (x_next - x) ⬝ᵥ
      (weightedBFGSMat P B *ᵥ weightedStep P (x_next - x)) := by
  simpa only [star_trivial] using (posDef_weightedBFGSMat hP hB).dotProduct_mulVec_pos
    (weightedStep_ne_zero_of_step hP hB hη hg hx_next)

/-- Positivity of `‖B̂ ŝ‖²` along a nonstationary BFGS step. -/
theorem weightedBFGSMat_mulVec_weightedStep_dotProduct_pos {f : EuclideanSpace ℝ ι → ℝ}
    {P B : Matrix ι ι ℝ} {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef)
    (hη : 0 < η) (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    0 < (weightedBFGSMat P B *ᵥ weightedStep P (x_next - x)) ⬝ᵥ
      (weightedBFGSMat P B *ᵥ weightedStep P (x_next - x)) := by
  rw [weightedBFGSMat_mulVec_weightedStep hP hB hx_next, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, neg_mul_neg, ← sq]
  exact mul_pos (sq_pos_of_pos hη) (weightedGrad_dotProduct_pos hP hg)

/-- Unconditional nonnegativity `0 ≤ cos²(θ̂)`. -/
theorem cosThetaSq_nonneg (P : Matrix ι ι ℝ) (g s : EuclideanSpace ℝ ι) :
    0 ≤ cosThetaSq P g s := by
  rw [cosThetaSq_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (dotProduct_self_nonneg' _) (dotProduct_self_nonneg' _))

/-- Unconditional Cauchy–Schwarz upper bound `cos²(θ̂) ≤ 1`. -/
theorem cosThetaSq_le_one (P : Matrix ι ι ℝ) (g s : EuclideanSpace ℝ ι) :
    cosThetaSq P g s ≤ 1 := by
  rw [cosThetaSq_def, neg_sq]
  set wg := weightedGrad P g; set ws := weightedStep P s
  by_cases hden : (wg ⬝ᵥ wg) * (ws ⬝ᵥ ws) = 0
  · rw [hden, div_zero]; exact zero_le_one
  · have hpos : 0 < (wg ⬝ᵥ wg) * (ws ⬝ᵥ ws) := lt_of_le_of_ne
      (mul_nonneg (dotProduct_self_nonneg' _) (dotProduct_self_nonneg' _)) (Ne.symm hden)
    exact (div_le_one hpos).mpr (dotProduct_sq_le_mul wg ws)

/-- Strict positivity of `cos²(θ̂)` along a nonstationary BFGS step. -/
theorem cosThetaSq_pos {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) :
    0 < cosThetaSq P (gradient f x) (x_next - x) := by
  rw [cosThetaSq_def]
  have hgs : 0 < -(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x)) := by
    rw [dotProduct_weightedGrad_weightedStep hP]
    exact dotProduct_neg_gradient_step_pos hB hη hg hx_next
  exact div_pos (sq_pos_of_pos hgs) (mul_pos (weightedGrad_dotProduct_pos hP hg)
    (dotProduct_self_pos' (weightedStep_ne_zero_of_step hP hB hη hg hx_next)))

/-- Equivalence of `cos²(θ̂)` with `(ŝᵀ B̂ ŝ)² / (‖B̂ ŝ‖² ‖ŝ‖²)`. -/
theorem cosThetaSq_eq_weightedBFGSMat {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hx_next : x_next = x + η • qnDir f B x) :
    cosThetaSq P (gradient f x) (x_next - x) =
      (weightedStep P (x_next - x) ⬝ᵥ
        (weightedBFGSMat P B *ᵥ weightedStep P (x_next - x))) ^ 2 /
      (((weightedBFGSMat P B *ᵥ weightedStep P (x_next - x)) ⬝ᵥ
        (weightedBFGSMat P B *ᵥ weightedStep P (x_next - x))) *
        (weightedStep P (x_next - x) ⬝ᵥ weightedStep P (x_next - x))) := by
  rw [cosThetaSq_def, neg_sq, weightedBFGSMat_mulVec_weightedStep hP hB hx_next, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (weightedStep P (x_next - x)) (weightedGrad P (gradient f x))]
  field_simp [hη.ne']

/-- Positivity of `mHat` along a BFGS step satisfying positive secant curvature `yᵀ s > 0`. -/
theorem mHat_pos {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    0 < mHat f P x x_next := by
  rw [mHat_def, dotProduct_weightedGradDiff_weightedStep hP]
  exact div_pos hys (dotProduct_self_pos' (weightedStep_ne_zero_of_step hP hB hη hg hx_next))

/-- **Proposition B.2 (exact potential identity)**: exact one-step change of `Ψ(B̂)` for the
reweighted BFGS update. -/
theorem potentialPsi_weightedBFGSMat_bfgsUpdate_eq {f : EuclideanSpace ℝ ι → ℝ}
    {P B : Matrix ι ι ℝ} {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef)
    (hη : 0 < η) (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    let B_hat := weightedBFGSMat P B
    let B_hat_next := weightedBFGSMat P
      (Optimization.bfgsUpdate B (x_next - x).ofLp (gradient f x_next - gradient f x).ofLp)
    let w_s := weightedStep P (x_next - x)
    let w_y := weightedGradDiff P (gradient f x_next - gradient f x)
    potentialPsi B_hat_next - potentialPsi B_hat =
      (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) - 1 +
        Real.log (cosThetaSq P (gradient f x) (x_next - x) / mHat f P x x_next) -
        Conic.nesterovOmega (((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)) - 1) := by
  intro B_hat B_hat_next w_s w_y
  have hB_hat := posDef_weightedBFGSMat hP hB
  have hws_ne := weightedStep_ne_zero_of_step hP hB hη hg hx_next
  have hws2_ne : w_s ⬝ᵥ w_s ≠ 0 := (dotProduct_self_pos' hws_ne).ne'
  have hsBs_pos := weightedStep_dotProduct_weightedBFGSMat_pos hP hB hη hg hx_next
  have hBs2_pos := weightedBFGSMat_mulVec_weightedStep_dotProduct_pos hP hB hη hg hx_next
  have hwys_pos : 0 < w_y ⬝ᵥ w_s := by rwa [dotProduct_weightedGradDiff_weightedStep hP]
  have hup : B_hat_next = Optimization.bfgsUpdate B_hat w_s w_y :=
    weightedBFGSMat_bfgsUpdate hP (x_next - x) (gradient f x_next - gradient f x)
  have htr : B_hat_next.trace - B_hat.trace =
      (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) -
        ((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)) := by
    rw [hup, Optimization.trace_bfgsUpdate]; ring
  have hlog_det : Real.log B_hat_next.det - Real.log B_hat.det =
      Real.log ((w_y ⬝ᵥ w_s) / (w_s ⬝ᵥ (B_hat *ᵥ w_s))) := by
    rw [hup, Optimization.det_bfgsUpdate hB_hat hws_ne hwys_pos.ne',
      Real.log_mul (div_pos hwys_pos hsBs_pos).ne' hB_hat.det_pos.ne']; ring
  set r : ℝ := ((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s))
  have hr_pos : 0 < r := div_pos hBs2_pos hsBs_pos
  have hω : Conic.nesterovOmega (r - 1) = r - 1 - Real.log r := by
    rw [Conic.nesterovOmega_def, show 1 + (r - 1) = r by ring]
  have hcm : cosThetaSq P (gradient f x) (x_next - x) / mHat f P x x_next =
      (1 / r) / ((w_y ⬝ᵥ w_s) / (w_s ⬝ᵥ (B_hat *ᵥ w_s))) := by
    rw [cosThetaSq_eq_weightedBFGSMat hP hB hη hx_next, mHat_def]
    change ((w_s ⬝ᵥ (B_hat *ᵥ w_s)) ^ 2 / (((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) * (w_s ⬝ᵥ w_s))) /
        ((w_y ⬝ᵥ w_s) / (w_s ⬝ᵥ w_s)) =
      (1 / (((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)))) /
        ((w_y ⬝ᵥ w_s) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)))
    field_simp [hws2_ne, hsBs_pos.ne', hBs2_pos.ne', hwys_pos.ne']
  have hlog_cm : Real.log (cosThetaSq P (gradient f x) (x_next - x) / mHat f P x x_next) =
      -Real.log r - Real.log ((w_y ⬝ᵥ w_s) / (w_s ⬝ᵥ (B_hat *ᵥ w_s))) := by
    rw [hcm, Real.log_div (one_div_pos.mpr hr_pos).ne' (div_pos hwys_pos hsBs_pos).ne',
      one_div, Real.log_inv]
  rw [potentialPsi_def, potentialPsi_def]; linarith [htr, hlog_det, hω, hlog_cm]

/-- **Proposition B.2**: one-step upper bound on `Ψ(B̂⁺)`. -/
theorem potentialPsi_weightedBFGSMat_bfgsUpdate_le {f : EuclideanSpace ℝ ι → ℝ}
    {P B : Matrix ι ι ℝ} {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef)
    (hη : 0 < η) (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    let B_hat := weightedBFGSMat P B
    let B_hat_next := weightedBFGSMat P
      (Optimization.bfgsUpdate B (x_next - x).ofLp (gradient f x_next - gradient f x).ofLp)
    let w_s := weightedStep P (x_next - x)
    let w_y := weightedGradDiff P (gradient f x_next - gradient f x)
    potentialPsi B_hat_next ≤
      potentialPsi B_hat + (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) - 1 +
        Real.log (cosThetaSq P (gradient f x) (x_next - x) / mHat f P x x_next) := by
  intro B_hat B_hat_next w_s w_y
  have hω := Conic.nesterovOmega_nonneg (by
    linarith [div_pos (weightedBFGSMat_mulVec_weightedStep_dotProduct_pos hP hB hη hg hx_next)
      (weightedStep_dotProduct_weightedBFGSMat_pos hP hB hη hg hx_next)] :
    -1 < ((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)) - 1)
  linarith [potentialPsi_weightedBFGSMat_bfgsUpdate_eq hP hB hη hg hx_next hys]

/-- Identification of `(ŝᵀ B̂ ŝ) / ‖ŝ‖²` with `ρ` when `P = ∇²f(x_*)`. -/
theorem weightedStep_dotProduct_weightedBFGSMat_div_eq_rhoVal {f : EuclideanSpace ℝ ι → ℝ}
    {B : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι} {η : ℝ}
    (hP : (Optimization.hessianMat f x_star).PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hx_next : x_next = x + η • qnDir f B x) :
    let P := Optimization.hessianMat f x_star
    let B_hat := weightedBFGSMat P B
    let w_s := weightedStep P (x_next - x)
    (w_s ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ w_s) = rhoVal f B x_star x := by
  intro P B_hat w_s
  have hws_eq : w_s = η • tildeDir f x_star (qnDir f B x) := by
    rw [show w_s = weightedStep P (x_next - x) from rfl, weightedStep_def, hx_next,
      add_sub_cancel_left, WithLp.ofLp_smul, Matrix.mulVec_smul, tildeDir_def, weightedDir_def]
  have hnum : w_s ⬝ᵥ (B_hat *ᵥ w_s) = η ^ 2 * (-⟪gradient f x, qnDir f B x⟫_ℝ) := by
    rw [show B_hat *ᵥ w_s = (-η) • weightedGrad P (gradient f x) from
        weightedBFGSMat_mulVec_weightedStep hP hB hx_next,
      dotProduct_smul, smul_eq_mul, dotProduct_comm, dotProduct_weightedGrad_weightedStep hP,
      dotProduct_grad_step hx_next]; ring
  have hden : w_s ⬝ᵥ w_s =
      η ^ 2 * (tildeDir f x_star (qnDir f B x) ⬝ᵥ tildeDir f x_star (qnDir f B x)) := by
    rw [hws_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [hnum, hden, rhoVal_def, mul_div_mul_left _ _ (pow_ne_zero 2 hη.ne')]

/-- Positivity of `rhoVal f B x_star x` when `(∇²f(x_*)).PosDef`, `B.PosDef`, and `∇f(x) ≠ 0`. -/
theorem rhoVal_pos {f : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    {x_star x : EuclideanSpace ℝ ι} (hP : (Optimization.hessianMat f x_star).PosDef)
    (hB : B.PosDef) (hg : gradient f x ≠ 0) : 0 < rhoVal f B x_star x := by
  rw [rhoVal_def]
  have hnum := dotProduct_neg_gradient_qnDir_pos hB hg
  have hd_ne : qnDir f B x ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right, neg_zero] at hnum; exact lt_irrefl 0 hnum
  rw [tildeDir_def, weightedDir_def, ← weightedStep_def]
  exact div_pos hnum (weightedStep_dotProduct_pos hP hd_ne)

/-- Exact superlinear potential identity for `P = ∇²f(x_*)` in terms of `ρ` and `cos²(θ̂)`. -/
theorem potentialPsi_weightedBFGSMat_bfgsUpdate_eq_rhoVal {f : EuclideanSpace ℝ ι → ℝ}
    {B : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι} {η : ℝ}
    (hP : (Optimization.hessianMat f x_star).PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    let P := Optimization.hessianMat f x_star
    let B_hat := weightedBFGSMat P B
    let B_hat_next := weightedBFGSMat P
      (Optimization.bfgsUpdate B (x_next - x).ofLp (gradient f x_next - gradient f x).ofLp)
    let w_s := weightedStep P (x_next - x)
    let w_y := weightedGradDiff P (gradient f x_next - gradient f x)
    potentialPsi B_hat_next - potentialPsi B_hat =
      (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) - 1 - Real.log (mHat f P x x_next) -
        Conic.nesterovOmega (rhoVal f B x_star x - 1) -
        rhoVal f B x_star x * (1 / cosThetaSq P (gradient f x) (x_next - x) - 1) := by
  intro P B_hat B_hat_next w_s w_y
  have h_eq := potentialPsi_weightedBFGSMat_bfgsUpdate_eq hP hB hη hg hx_next hys
  have hws2_ne : w_s ⬝ᵥ w_s ≠ 0 :=
    (dotProduct_self_pos' (weightedStep_ne_zero_of_step hP hB hη hg hx_next)).ne'
  have hsBs_pos := weightedStep_dotProduct_weightedBFGSMat_pos hP hB hη hg hx_next
  have hBs2_pos := weightedBFGSMat_mulVec_weightedStep_dotProduct_pos hP hB hη hg hx_next
  set r : ℝ := ((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s))
  set ρ : ℝ := rhoVal f B x_star x
  set c : ℝ := cosThetaSq P (gradient f x) (x_next - x)
  have hr_pos : 0 < r := div_pos hBs2_pos hsBs_pos
  have hρ_pos : 0 < ρ := rhoVal_pos hP hB hg
  have hm_pos := mHat_pos hP hB hη hg hx_next hys
  have hρ_eq : (w_s ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ w_s) = ρ :=
    weightedStep_dotProduct_weightedBFGSMat_div_eq_rhoVal hP hB hη hx_next
  have hc_eq : c = ρ / r := by
    rw [show c = cosThetaSq P (gradient f x) (x_next - x) from rfl,
      cosThetaSq_eq_weightedBFGSMat hP hB hη hx_next, ← hρ_eq]
    change (w_s ⬝ᵥ (B_hat *ᵥ w_s)) ^ 2 / (((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) * (w_s ⬝ᵥ w_s)) =
      ((w_s ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ w_s)) /
        (((B_hat *ᵥ w_s) ⬝ᵥ (B_hat *ᵥ w_s)) / (w_s ⬝ᵥ (B_hat *ᵥ w_s)))
    field_simp [hws2_ne, hsBs_pos.ne', hBs2_pos.ne']
  have hω_r : Conic.nesterovOmega (r - 1) = r - 1 - Real.log r := by
    rw [Conic.nesterovOmega_def, show 1 + (r - 1) = r by ring]
  have hω_ρ : Conic.nesterovOmega (ρ - 1) = ρ - 1 - Real.log ρ := by
    rw [Conic.nesterovOmega_def, show 1 + (ρ - 1) = ρ by ring]
  have hlog_cm : Real.log (c / mHat f P x x_next) =
      Real.log ρ - Real.log r - Real.log (mHat f P x x_next) := by
    rw [hc_eq, Real.log_div (div_pos hρ_pos hr_pos).ne' hm_pos.ne',
      Real.log_div hρ_pos.ne' hr_pos.ne']
  have hr_sub : ρ * (1 / c - 1) = r - ρ := by
    rw [hc_eq]; field_simp [hρ_pos.ne', hr_pos.ne']
  change potentialPsi B_hat_next - potentialPsi B_hat =
    (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) - 1 - Real.log (mHat f P x x_next) -
      Conic.nesterovOmega (ρ - 1) - ρ * (1 / c - 1)
  linarith [h_eq, hω_r, hω_ρ, hlog_cm, hr_sub]

/-- Superlinear potential inequality for `P = ∇²f(x_*)`: drops `-ρ (cos⁻² θ̂ - 1) ≤ 0`. -/
theorem potentialPsi_weightedBFGSMat_bfgsUpdate_le_rhoVal {f : EuclideanSpace ℝ ι → ℝ}
    {B : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι} {η : ℝ}
    (hP : (Optimization.hessianMat f x_star).PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    let P := Optimization.hessianMat f x_star
    let B_hat := weightedBFGSMat P B
    let B_hat_next := weightedBFGSMat P
      (Optimization.bfgsUpdate B (x_next - x).ofLp (gradient f x_next - gradient f x).ofLp)
    let w_s := weightedStep P (x_next - x)
    let w_y := weightedGradDiff P (gradient f x_next - gradient f x)
    potentialPsi B_hat_next - potentialPsi B_hat ≤
      (w_y ⬝ᵥ w_y) / (w_y ⬝ᵥ w_s) - 1 - Real.log (mHat f P x x_next) -
        Conic.nesterovOmega (rhoVal f B x_star x - 1) := by
  intro P B_hat B_hat_next w_s w_y
  have hnonneg := mul_nonneg (rhoVal_pos hP hB hg).le (sub_nonneg.mpr
    ((one_le_div (cosThetaSq_pos hP hB hη hg hx_next)).mpr (cosThetaSq_le_one P _ _)))
  linarith [potentialPsi_weightedBFGSMat_bfgsUpdate_eq_rhoVal hP hB hη hg hx_next hys]

/-- **Proposition B.2**: telescoping sum-of-logs lower bound over
`i ∈ Finset.range t`. -/
theorem sum_log_cosThetaSq_div_mHat_ge {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (t : ℕ) (hg : ∀ i < t, gradient f (x i) ≠ 0) :
    ∑ i ∈ Finset.range t,
        Real.log (cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
          mHat f P (x i) (x (i + 1))) ≥
      -potentialPsi (weightedBFGSMat P (B 0)) +
        ∑ i ∈ Finset.range t,
          (1 - (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
              weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
            (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
              weightedStep P (x (i + 1) - x i))) := by
  let wy : ℕ → ι → ℝ := fun i ↦ weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))
  let ws : ℕ → ι → ℝ := fun i ↦ weightedStep P (x (i + 1) - x i)
  have hstep_le : ∀ i ∈ Finset.range t,
      potentialPsi (weightedBFGSMat P (B (i + 1))) - potentialPsi (weightedBFGSMat P (B i)) ≤
        (wy i ⬝ᵥ wy i) / (wy i ⬝ᵥ ws i) - 1 + Real.log
          (cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) / mHat f P (x i) (x (i + 1))) :=
    fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hys : 0 < (gradient f (x (i + 1)) - gradient f (x i)).ofLp ⬝ᵥ
          (x (i + 1) - x i).ofLp := by
        rw [← dotProduct_weightedGradDiff_weightedStep hP]
        exact (lemma_line_search_trajectory htraj hα hβ1 hB0 P hP (hg i hi_lt)).2.2.2.2.1
      have hst := traj_step htraj i
      have hpot := potentialPsi_weightedBFGSMat_bfgsUpdate_le hP (htraj.posDef_B hβ1 hB0 i) hst.1
        (hg i hi_lt) hst.2.1 hys
      rw [← hst.2.2] at hpot; linarith
  have hsum := Finset.sum_le_sum hstep_le
  rw [Finset.sum_range_sub (fun k ↦ potentialPsi (weightedBFGSMat P (B k))),
    Finset.sum_add_distrib] at hsum
  have hpsi_t := potentialPsi_nonneg (posDef_weightedBFGSMat hP (htraj.posDef_B hβ1 hB0 t))
  have hneg : ∑ i ∈ Finset.range t, (1 - (wy i ⬝ᵥ wy i) / (wy i ⬝ᵥ ws i)) =
      -∑ i ∈ Finset.range t, ((wy i ⬝ᵥ wy i) / (wy i ⬝ᵥ ws i) - 1) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change -potentialPsi (weightedBFGSMat P (B 0)) +
      ∑ i ∈ Finset.range t, (1 - (wy i ⬝ᵥ wy i) / (wy i ⬝ᵥ ws i)) ≤ _
  linarith

end PropositionBFGS

/-! ### 3. Proposition B.6: Suboptimality Ratio via AM–GM -/

section PropositionBound

variable {ι : Type*} [Fintype ι]

/-- First-order convexity inequality `f(x) + ⟪∇f(x), y - x⟫ ≤ f(y)`. -/
theorem convexOn_sub_le_inner_gradient {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ Set.univ f) (x y : EuclideanSpace ℝ ι) :
    ⟪gradient f x, y - x⟫_ℝ ≤ f y - f x := by
  let φ : ℝ → ℝ := fun s ↦ f (x + s • (y - x))
  have hderiv : HasDerivAt φ ⟪gradient f x, y - x⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_line_inner_gradient hf x (y - x) 0
  have htend : Tendsto (fun s : ℝ ↦ (φ s - φ 0) / s) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by
    have h0 := hderiv.tendsto_slope_zero
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div] at h0
    exact h0.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (φ s - φ 0) / s ≤ f y - f x := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have hpt : x + s • (y - x) = (1 - s) • x + s • y := by rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hs.2) hs.1.le (by ring)
    simp only [smul_eq_mul] at hcv
    have hle : φ s - φ 0 ≤ s * (f y - f x) := by
      change f (x + s • (y - x)) - f (x + (0 : ℝ) • (y - x)) ≤ s * (f y - f x)
      rw [zero_smul, add_zero, hpt]; linarith
    exact (div_le_iff₀ hs.1).mpr (by linarith)
  exact le_of_tendsto htend hbound

/-- For a differentiable convex function with global minimizer `x_*`,
`∇f(x) = 0 → f(x) = f(x_*)`. -/
theorem eq_of_gradient_eq_zero_of_convex {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ Set.univ f) {x_star x : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) (hg : gradient f x = 0) : f x = f x_star := by
  have hsub := convexOn_sub_le_inner_gradient hf hconv x x_star
  rw [hg, inner_zero_left] at hsub
  exact le_antisymm (by linarith) (hx_star (mem_univ x))

/-- Weighted AM–GM helper: for `t ≥ 1` and `b i ∈ [0, 1]`,
`∏ i < t, b i ≤ (1 - (∏ i < t, (1 - b i)) ^ (1 / t)) ^ t`. -/
theorem prod_le_one_sub_geom_mean_pow {t : ℕ} (ht : 1 ≤ t) {b : ℕ → ℝ}
    (hb : ∀ i < t, b i ∈ Set.Icc 0 1) :
    ∏ i ∈ Finset.range t, b i ≤
      (1 - (∏ i ∈ Finset.range t, (1 - b i)) ^ ((t : ℝ)⁻¹)) ^ t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  let s : Finset ℕ := Finset.range t
  let w : ℕ → ℝ := fun _ ↦ (t : ℝ)⁻¹
  have hw : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr ht_pos.le
  have hw' : ∑ i ∈ s, w i = 1 := by
    simp only [s, w, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ ht_ne]
  have hb0 : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ (hb i (Finset.mem_range.mp hi)).1
  have hb1 : ∀ i ∈ s, 0 ≤ 1 - b i := fun i hi ↦ sub_nonneg.mpr (hb i (Finset.mem_range.mp hi)).2
  have hsum1 : ∑ i ∈ s, w i * (1 - b i) = 1 - ∑ i ∈ s, w i * b i := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw']
  have hle_root : (∏ i ∈ s, b i) ^ ((t : ℝ)⁻¹) ≤ 1 - (∏ i ∈ s, (1 - b i)) ^ ((t : ℝ)⁻¹) := by
    linarith [Real.geom_mean_le_arith_mean_weighted s w (fun i ↦ 1 - b i) hw hw' hb1,
      Real.finsetProd_rpow s (fun i ↦ 1 - b i) hb1 ((t : ℝ)⁻¹), hsum1,
      Real.geom_mean_le_arith_mean_weighted s w b hw hw' hb0,
      Real.finsetProd_rpow s b hb0 ((t : ℝ)⁻¹)]
  have hprod_nn : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg hb0
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hle_root t
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ ht_ne, Real.rpow_one] at hpow

variable [DecidableEq ι]

/-- Nonnegativity of `pHat` when `f x_next ≤ f x` and `-gᵀ s > 0`. -/
theorem pHat_nonneg {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x) (hfx : f x_next ≤ f x) :
    0 ≤ pHat f P x x_next := by
  rw [pHat_def, dotProduct_weightedGrad_weightedStep hP]
  exact div_nonneg (sub_nonneg.mpr hfx) (dotProduct_neg_gradient_step_pos hB hη hg hx_next).le

/-- Strict positivity of `qHat` when `P.PosDef`, `∇f(x) ≠ 0`, and `f(x_*) < f(x)`. -/
theorem qHat_pos {f : EuclideanSpace ℝ ι → ℝ} {P : Matrix ι ι ℝ} {x_star x : EuclideanSpace ℝ ι}
    (hP : P.PosDef) (hg : gradient f x ≠ 0) (hf_pos : f x_star < f x) :
    0 < qHat f P x_star x := by
  rw [qHat_def]; exact div_pos (weightedGrad_dotProduct_pos hP hg) (sub_pos.mpr hf_pos)

/-- Strict positivity of `nHat` when `0 < yᵀ s` and `0 < -gᵀ s`. -/
theorem nHat_pos {f : EuclideanSpace ℝ ι → ℝ} {P B : Matrix ι ι ℝ}
    {x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef) (hB : B.PosDef) (hη : 0 < η)
    (hg : gradient f x ≠ 0) (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    0 < nHat f P x x_next := by
  rw [nHat_def, dotProduct_weightedGradDiff_weightedStep hP,
    dotProduct_weightedGrad_weightedStep hP]
  exact div_pos hys (dotProduct_neg_gradient_step_pos hB hη hg hx_next)

/-- Exact step-level algebraic cancellation:
`p̂_t q̂_t n̂_t cos²(θ̂_t) / m̂_t = (f(x_t) - f(x_{t+1})) / (f(x_t) - f(x_*))`. -/
theorem pHat_mul_qHat_mul_nHat_mul_cosThetaSq_div_mHat {f : EuclideanSpace ℝ ι → ℝ}
    {P B : Matrix ι ι ℝ} {x_star x x_next : EuclideanSpace ℝ ι} {η : ℝ} (hP : P.PosDef)
    (hB : B.PosDef) (hη : 0 < η) (hg : gradient f x ≠ 0) (hf_pos : f x_star < f x)
    (hx_next : x_next = x + η • qnDir f B x)
    (hys : 0 < (gradient f x_next - gradient f x).ofLp ⬝ᵥ (x_next - x).ofLp) :
    pHat f P x x_next * qHat f P x_star x * nHat f P x x_next *
        cosThetaSq P (gradient f x) (x_next - x) / mHat f P x x_next =
      (f x - f x_next) / (f x - f x_star) := by
  rw [pHat_def, qHat_def, nHat_def, cosThetaSq_def, mHat_def]
  have ha : -(weightedGrad P (gradient f x) ⬝ᵥ weightedStep P (x_next - x)) ≠ 0 := by
    rw [dotProduct_weightedGrad_weightedStep hP]
    exact (dotProduct_neg_gradient_step_pos hB hη hg hx_next).ne'
  have hc := (dotProduct_self_pos' (weightedStep_ne_zero_of_step hP hB hη hg hx_next)).ne'
  have hd : weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
      weightedStep P (x_next - x) ≠ 0 := by
    rw [dotProduct_weightedGradDiff_weightedStep hP]; exact hys.ne'
  field_simp [ha, neg_ne_zero.mp ha, (weightedGrad_dotProduct_pos hP hg).ne', hc, hd,
    (sub_pos.mpr hf_pos).ne']

/-- **Proposition B.6**: geometric-mean
suboptimality bound over `t ≥ 1` BFGS iterations. -/
theorem suboptimality_ratio_le_geom_mean_product {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ Set.univ f) {x_star : EuclideanSpace ℝ ι}
    (hx_star : IsMinOn f Set.univ x_star) {t : ℕ} (ht : 1 ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - (∏ i ∈ Finset.range t,
          pHat f P (x i) (x (i + 1)) * qHat f P x_star (x i) * nHat f P (x i) (x (i + 1)) *
            cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
            mHat f P (x i) (x (i + 1))) ^ ((t : ℝ)⁻¹)) ^ t := by
  let fac : ℕ → ℝ := fun i ↦ pHat f P (x i) (x (i + 1)) * qHat f P x_star (x i) *
    nHat f P (x i) (x (i + 1)) * cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
    mHat f P (x i) (x (i + 1))
  change (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
    (1 - (∏ i ∈ Finset.range t, fac i) ^ ((t : ℝ)⁻¹)) ^ t
  by_cases hnz : ∀ i < t, gradient f (x i) ≠ 0
  · have hf_gt : ∀ i < t, f x_star < f (x i) := fun i hi ↦
      lt_of_le_of_ne (hx_star (mem_univ _)) fun h_eq ↦ hnz i hi
        (gradient_eq_zero_of_isMinOn fun y hy ↦ by rw [← h_eq]; exact hx_star hy)
    let b : ℕ → ℝ := fun i ↦ (f (x (i + 1)) - f x_star) / (f (x i) - f x_star)
    have hb_mem : ∀ i < t, b i ∈ Set.Icc 0 1 := fun i hi ↦ by
      have hden := sub_pos.mpr (hf_gt i hi)
      have hle := htraj.apply_succ_le hα hβ1 hB0 i
      exact ⟨div_nonneg (sub_nonneg.mpr (hx_star (mem_univ _))) hden.le,
        (div_le_one hden).mpr (by linarith)⟩
    have h_one_sub : ∀ i ∈ Finset.range t, 1 - b i = fac i := fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      have hys : 0 < (gradient f (x (i + 1)) - gradient f (x i)).ofLp ⬝ᵥ
          (x (i + 1) - x i).ofLp := by
        rw [← dotProduct_weightedGradDiff_weightedStep hP]
        exact (lemma_line_search_trajectory htraj hα hβ1 hB0 P hP (hnz i hi_lt)).2.2.2.2.1
      have hst := traj_step htraj i
      have hfac := pHat_mul_qHat_mul_nHat_mul_cosThetaSq_div_mHat hP (htraj.posDef_B hβ1 hB0 i)
        hst.1 (hnz i hi_lt) (hf_gt i hi_lt) hst.2.1 hys
      dsimp only [b, fac]; rw [hfac, one_sub_div (sub_pos.mpr (hf_gt i hi_lt)).ne']; ring
    have htelesc : ∏ i ∈ Finset.range t, b i = (f (x t) - f x_star) / (f (x 0) - f x_star) := by
      have haux : ∀ k ≤ t,
          ∏ i ∈ Finset.range k, b i = (f (x k) - f x_star) / (f (x 0) - f x_star) := by
        intro k hk; induction k with
        | zero => simp [(div_self (sub_pos.mpr (hf_gt 0 (by omega))).ne').symm]
        | succ m ih =>
          rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk)]
          dsimp only [b]; field_simp [(sub_pos.mpr (hf_gt m (by omega))).ne']
      exact haux t le_rfl
    have ham := prod_le_one_sub_geom_mean_pow ht hb_mem
    rwa [htelesc, Finset.prod_congr rfl h_one_sub] at ham
  · push Not at hnz; rcases hnz with ⟨i₀, hi₀, hg0⟩
    have hfx_t : f (x t) = f x_star := by
      have hfx_i₀ := eq_of_gradient_eq_zero_of_convex hf hconv hx_star hg0
      have hle := htraj.apply_le_of_le hα hβ1 hB0 hi₀.le
      exact le_antisymm (by linarith) (hx_star (mem_univ _))
    have hfac0 : fac i₀ = 0 := by
      have hx_eq : x (i₀ + 1) - x i₀ = 0 := by
        rw [(traj_step htraj i₀).2.1, add_sub_cancel_left]
        have hq : qnDir f (B i₀) (x i₀) = 0 := by ext j; simp [qnDir_def, hg0]
        rw [hq, smul_zero]
      dsimp only [fac]
      rw [pHat_def, hx_eq, weightedStep_def, WithLp.ofLp_zero, Matrix.mulVec_zero,
        dotProduct_zero, neg_zero, div_zero, zero_mul, zero_mul, zero_mul, zero_div]
    rw [hfx_t, sub_self, zero_div, Finset.prod_eq_zero (Finset.mem_range.mpr hi₀) hfac0,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))), sub_zero, one_pow]
    exact zero_le_one

end PropositionBound

/-! ### 4. Algorithm 1: Log-Bisection Weak-Wolfe State Machine -/

section LogBisection

variable {ι : Type*} [Fintype ι]

/-- State of Algorithm 1: trial `η`, lower `η_min`, upper `η_max`. -/
@[ext]
structure LogBisectionState where
  /-- Current trial step size `η^{(i)}`. -/
  eta : ℝ
  /-- Current lower bracket bound `η^{(i)}_{min} ≥ 0`. -/
  etaMin : ℝ
  /-- Current upper bracket bound `η^{(i)}_{max} ∈ ℝ ∪ {+∞}`. -/
  etaMax : WithTop ℝ

/-- Initial state `⟨1, 0, ⊤⟩` of Algorithm 1 (`main.tex:1162`). -/
def logBisectionInit : LogBisectionState := ⟨1, 0, ⊤⟩

theorem logBisectionInit_def : logBisectionInit = ⟨1, 0, ⊤⟩ := by rfl
@[simp] theorem logBisectionInit_eta : logBisectionInit.eta = 1 := by rfl
@[simp] theorem logBisectionInit_etaMin : logBisectionInit.etaMin = 0 := by rfl
@[simp] theorem logBisectionInit_etaMax : logBisectionInit.etaMax = ⊤ := by rfl

/-- One iteration of Algorithm 1 (`main.tex:1163–1182`) at loop index `i : ℕ`. -/
noncomputable def logBisectionStep (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (i : ℕ) (st : LogBisectionState) : LogBisectionState := by
  classical
  exact if SatisfiesArmijoStep f α x d st.eta then
    if SatisfiesCurvatureStep f β x d st.eta then st
    else { eta := WithTop.recTopCoe ((2 : ℝ) ^ (2 ^ (i + 1) - 1))
             (fun m ↦ Real.sqrt (m * st.eta)) st.etaMax,
           etaMin := st.eta, etaMax := st.etaMax }
  else { eta := if st.etaMin = 0 then (1 / 2 : ℝ) ^ (2 ^ (i + 1) - 1)
           else Real.sqrt (st.eta * st.etaMin),
         etaMin := st.etaMin, etaMax := (st.eta : WithTop ℝ) }

theorem logBisectionStep_of_not_armijo_zero {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) {st : LogBisectionState}
    (h : ¬ SatisfiesArmijoStep f α x d st.eta) (h0 : st.etaMin = 0) :
    logBisectionStep f α β x d i st =
      { eta := (1 / 2 : ℝ) ^ (2 ^ (i + 1) - 1), etaMin := 0, etaMax := (st.eta : WithTop ℝ) } := by
  classical
  change (if SatisfiesArmijoStep f α x d st.eta then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]; simp [h0]

theorem logBisectionStep_of_not_armijo_ne_zero {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) {st : LogBisectionState}
    (h : ¬ SatisfiesArmijoStep f α x d st.eta) (h0 : st.etaMin ≠ 0) :
    logBisectionStep f α β x d i st =
      { eta := Real.sqrt (st.eta * st.etaMin), etaMin := st.etaMin,
        etaMax := (st.eta : WithTop ℝ) } := by
  classical
  change (if SatisfiesArmijoStep f α x d st.eta then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]; simp [h0]

theorem logBisectionStep_of_armijo_not_curvature_top {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) {st : LogBisectionState}
    (h1 : SatisfiesArmijoStep f α x d st.eta) (h2 : ¬ SatisfiesCurvatureStep f β x d st.eta)
    (htop : st.etaMax = ⊤) :
    logBisectionStep f α β x d i st =
      { eta := (2 : ℝ) ^ (2 ^ (i + 1) - 1), etaMin := st.eta, etaMax := ⊤ } := by
  classical
  change (if SatisfiesArmijoStep f α x d st.eta then _ else _) = _
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim, ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim, htop]
  rfl

theorem logBisectionStep_of_armijo_not_curvature_coe {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) {st : LogBisectionState} {m : ℝ}
    (h1 : SatisfiesArmijoStep f α x d st.eta) (h2 : ¬ SatisfiesCurvatureStep f β x d st.eta)
    (hcoe : st.etaMax = (m : WithTop ℝ)) :
    logBisectionStep f α β x d i st =
      { eta := Real.sqrt (m * st.eta), etaMin := st.eta, etaMax := (m : WithTop ℝ) } := by
  classical
  change (if SatisfiesArmijoStep f α x d st.eta then _ else _) = _
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim, ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim, hcoe]
  rfl

private lemma wolfe_mk {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι}
    {η : ℝ} (h1 : SatisfiesArmijoStep f α x d η) (h2 : SatisfiesCurvatureStep f β x d η) :
    SatisfiesArmijoWolfeStep f α β x d η := by rw [satisfiesArmijoWolfeStep_def]; exact ⟨h1, h2⟩

private lemma wolfe_elim {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x d : EuclideanSpace ℝ ι}
    {η : ℝ} (h : SatisfiesArmijoWolfeStep f α β x d η) :
    SatisfiesArmijoStep f α x d η ∧ SatisfiesCurvatureStep f β x d η := by
  rwa [satisfiesArmijoWolfeStep_def] at h

theorem logBisectionStep_of_wolfe {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) {st : LogBisectionState}
    (h : SatisfiesArmijoWolfeStep f α β x d st.eta) :
    logBisectionStep f α β x d i st = st := by
  classical
  obtain ⟨h1, h2⟩ := wolfe_elim h
  change (if SatisfiesArmijoStep f α x d st.eta then _ else _) = _
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim, ite_eq_left_iff.mpr fun hc ↦ (hc h2).elim]

/-- Sequence of states generated by Algorithm 1 starting from `⟨1, 0, ⊤⟩`. -/
noncomputable def logBisectionSeq (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) : ℕ → LogBisectionState
  | 0 => logBisectionInit
  | i + 1 => logBisectionStep f α β x d i (logBisectionSeq f α β x d i)

@[simp] theorem logBisectionSeq_zero (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) : logBisectionSeq f α β x d 0 = logBisectionInit := by rfl

@[simp] theorem logBisectionSeq_succ (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (i : ℕ) :
    logBisectionSeq f α β x d (i + 1) =
      logBisectionStep f α β x d i (logBisectionSeq f α β x d i) := by rfl

/-- Zero-based stopping loop index `i_stop` in Algorithm 1. -/
noncomputable def logBisectionStopIdx (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) : ℕ :=
  sInf {i : ℕ | SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d i).eta}

theorem logBisectionStopIdx_def (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) :
    logBisectionStopIdx f α β x d =
      sInf {i : ℕ | SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d i).eta} := by rfl

/-- One-based loop-iteration count `λ_t = i_stop + 1` of Algorithm 1 (`main.tex:1187`). -/
noncomputable def logBisectionCount (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) : ℕ := logBisectionStopIdx f α β x d + 1

theorem logBisectionCount_eq_stopIdx_add_one (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) :
    logBisectionCount f α β x d = logBisectionStopIdx f α β x d + 1 := by rfl

/-- When Algorithm 1 terminates, `logBisectionStopIdx` satisfies the Armijo–Wolfe conditions. -/
theorem satisfiesArmijoWolfeStep_logBisectionStopIdx {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι}
    (hterm : ∃ i : ℕ, SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d i).eta) :
    SatisfiesArmijoWolfeStep f α β x d
      (logBisectionSeq f α β x d (logBisectionStopIdx f α β x d)).eta :=
  Nat.sInf_mem (s := {i : ℕ | SatisfiesArmijoWolfeStep f α β x d
    (logBisectionSeq f α β x d i).eta}) hterm

/-- Every index strictly below `logBisectionStopIdx` fails the Armijo–Wolfe conditions. -/
theorem not_satisfiesArmijoWolfeStep_lt_stopIdx {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {j : ℕ} (hj : j < logBisectionStopIdx f α β x d) :
    ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta :=
  Nat.notMem_of_lt_sInf hj

/-- **Phase-1 Armijo-fail prefix**: `seq i = ⟨(1/2)^(2^i - 1), 0, (1/2)^(2^(i-1) - 1)⟩`. -/
theorem logBisectionSeq_of_forall_not_armijo {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} (hi : 1 ≤ i)
    (hfail : ∀ j < i, ¬ SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta) :
    logBisectionSeq f α β x d i =
      ⟨(1 / 2 : ℝ) ^ (2 ^ i - 1), 0, WithTop.some ((1 / 2 : ℝ) ^ (2 ^ (i - 1) - 1))⟩ := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero 0 (hfail 0 Nat.zero_lt_one)
      (by simp), logBisectionSeq_zero]; simp
  | succ k hk ih =>
    have h_prev := ih fun j hj ↦ hfail j (Nat.lt_succ_of_lt hj)
    rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero k
      (hfail k (Nat.lt_succ_self k)) (by rw [h_prev]), h_prev]
    simp only [Nat.add_sub_cancel]

/-- **Phase-1 curvature-fail prefix**: `seq i = ⟨2^(2^i - 1), 2^(2^(i-1) - 1), ⊤⟩`. -/
theorem logBisectionSeq_of_forall_not_curvature {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} (hi : 1 ≤ i)
    (hfail : ∀ j < i,
      SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta ∧
        ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d j).eta) :
    logBisectionSeq f α β x d i =
      ⟨(2 : ℝ) ^ (2 ^ i - 1), (2 : ℝ) ^ (2 ^ (i - 1) - 1), ⊤⟩ := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h0 := hfail 0 Nat.zero_lt_one
    rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_top 0 h0.1 h0.2
      logBisectionInit_etaMax, logBisectionSeq_zero]; simp
  | succ k hk ih =>
    have h_prev := ih fun j hj ↦ hfail j (Nat.lt_succ_of_lt hj)
    have hk_fail := hfail k (Nat.lt_succ_self k)
    rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_top k hk_fail.1 hk_fail.2
      (by rw [h_prev]), h_prev]
    simp only [Nat.add_sub_cancel]

private lemma lt_sqrt_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) : a < Real.sqrt (b * a) := by
  nth_rw 1 [← Real.sqrt_sq ha.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

private lemma sqrt_mul_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    Real.sqrt (b * a) < b := by
  nth_rw 2 [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt (mul_pos hb ha).le (by nlinarith)

private lemma two_pow_sub_one_lt {k : ℕ} : 2 ^ k - 1 < 2 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  omega

private lemma logBisectionSeq_bracket_invariant {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} (i : ℕ) :
    let st := logBisectionSeq f α β x d i
    0 < st.eta ∧ 0 ≤ st.etaMin ∧
      (st.etaMin = 0 →
        (∀ j < i, ¬ SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta) ∨
          SatisfiesArmijoWolfeStep f α β x d st.eta) ∧
      (st.etaMax = ⊤ →
        (∀ j < i, SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d j).eta ∧
          ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d j).eta) ∨
          SatisfiesArmijoWolfeStep f α β x d st.eta) ∧
      (0 < st.etaMin → SatisfiesArmijoStep f α x d st.etaMin ∧
        ¬ SatisfiesCurvatureStep f β x d st.etaMin ∧ st.etaMin < st.eta) ∧
      (∀ m : ℝ, st.etaMax = (m : WithTop ℝ) →
        0 < m ∧ ¬ SatisfiesArmijoStep f α x d m ∧ st.eta < m) ∧
      (∀ m : ℝ, 0 < st.etaMin → st.etaMax = (m : WithTop ℝ) →
        st.eta = Real.sqrt (m * st.etaMin)) := by
  induction i with
  | zero =>
    simp only [logBisectionSeq_zero, logBisectionInit_eta, logBisectionInit_etaMin,
      logBisectionInit_etaMax]
    exact ⟨zero_lt_one, le_rfl, fun _ ↦ Or.inl fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      fun _ ↦ Or.inl fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      fun h ↦ (lt_irrefl 0 h).elim, fun _ hm ↦ (WithTop.top_ne_coe hm).elim,
      fun _ h ↦ (lt_irrefl 0 h).elim⟩
  | succ k ih =>
    rcases ih with ⟨heta, hmin_nn, hmin0, hmax_top, hmin_pos, hmax_coe, hsqrt⟩
    set st := logBisectionSeq f α β x d k
    by_cases harm : SatisfiesArmijoStep f α x d st.eta
    · by_cases hcurv : SatisfiesCurvatureStep f β x d st.eta
      · have hwolfe := wolfe_mk harm hcurv
        rw [logBisectionSeq_succ, logBisectionStep_of_wolfe k hwolfe]
        exact ⟨heta, hmin_nn, fun _ ↦ Or.inr hwolfe, fun _ ↦ Or.inr hwolfe,
          hmin_pos, hmax_coe, hsqrt⟩
      · cases hmax_eq : st.etaMax with
        | top =>
          rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_top k harm hcurv
            hmax_eq]
          have hpre := (hmax_top hmax_eq).resolve_right fun hw ↦ hcurv (wolfe_elim hw).2
          have heta_eq : st.eta = (2 : ℝ) ^ (2 ^ k - 1) := by
            rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
            · simp [st]
            · exact congrArg LogBisectionState.eta
                (logBisectionSeq_of_forall_not_curvature hk_pos hpre)
          exact ⟨by positivity, heta.le, fun h0 ↦ (heta.ne' h0).elim,
            fun _ ↦ Or.inl fun j hj ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hpre j) (fun h ↦ h ▸ ⟨harm, hcurv⟩),
            fun _ ↦ ⟨harm, hcurv, heta_eq ▸ pow_lt_pow_right₀ one_lt_two two_pow_sub_one_lt⟩,
            fun _ hm ↦ (WithTop.top_ne_coe hm).elim, fun _ _ hm ↦ (WithTop.top_ne_coe hm).elim⟩
        | coe m =>
          rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_coe k harm hcurv
            hmax_eq]
          obtain ⟨hm_pos, hm_not_arm, heta_lt_m⟩ := hmax_coe m hmax_eq
          refine ⟨Real.sqrt_pos.mpr (mul_pos hm_pos heta), heta.le,
            fun h0 ↦ (heta.ne' h0).elim, fun htop ↦ (WithTop.coe_ne_top htop).elim,
            fun _ ↦ ⟨harm, hcurv, lt_sqrt_mul heta heta_lt_m⟩, fun m' hm' ↦ ?_,
            fun m' _ hm' ↦ ?_⟩
          · obtain rfl : m' = m := WithTop.coe_injective hm'.symm
            exact ⟨hm_pos, hm_not_arm, sqrt_mul_lt heta hm_pos heta_lt_m⟩
          · obtain rfl : m' = m := WithTop.coe_injective hm'.symm; rfl
    · by_cases h0 : st.etaMin = 0
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero k harm h0]
        have hpre := (hmin0 h0).resolve_right fun hw ↦ harm (wolfe_elim hw).1
        have heta_eq : st.eta = (1 / 2 : ℝ) ^ (2 ^ k - 1) := by
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · simp [st]
          · exact congrArg LogBisectionState.eta (logBisectionSeq_of_forall_not_armijo hk_pos hpre)
        refine ⟨by positivity, le_rfl, fun _ ↦ Or.inl fun j hj ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hpre j) (fun h ↦ h ▸ harm),
          fun htop ↦ (WithTop.coe_ne_top htop).elim, fun hpos ↦ (lt_irrefl 0 hpos).elim,
          fun m hm ↦ ?_, fun _ hpos _ ↦ (lt_irrefl 0 hpos).elim⟩
        obtain rfl : m = st.eta := WithTop.coe_injective hm.symm
        exact ⟨heta, harm, heta_eq ▸
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) two_pow_sub_one_lt⟩
      · rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_ne_zero k harm h0]
        have hpos : 0 < st.etaMin := lt_of_le_of_ne hmin_nn (Ne.symm h0)
        obtain ⟨hmin_arm, hmin_ncurv, hmin_lt_eta⟩ := hmin_pos hpos
        refine ⟨Real.sqrt_pos.mpr (mul_pos heta hpos), hmin_nn, fun h0' ↦ (h0 h0').elim,
          fun htop ↦ (WithTop.coe_ne_top htop).elim,
          fun _ ↦ ⟨hmin_arm, hmin_ncurv, lt_sqrt_mul hpos hmin_lt_eta⟩, fun m hm ↦ ?_,
          fun m _ hm ↦ ?_⟩
        · obtain rfl : m = st.eta := WithTop.coe_injective hm.symm
          exact ⟨heta, harm, sqrt_mul_lt hpos heta hmin_lt_eta⟩
        · obtain rfl : m = st.eta := WithTop.coe_injective hm.symm; rfl

/-- Positivity `0 < (seq i).eta` at every iteration. -/
theorem logBisectionSeq_eta_pos (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (i : ℕ) : 0 < (logBisectionSeq f α β x d i).eta :=
  (logBisectionSeq_bracket_invariant i).1

/-- Nonnegativity `0 ≤ (seq i).etaMin` at every iteration. -/
theorem logBisectionSeq_etaMin_nonneg (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (x d : EuclideanSpace ℝ ι) (i : ℕ) : 0 ≤ (logBisectionSeq f α β x d i).etaMin :=
  (logBisectionSeq_bracket_invariant i).2.1

/-- Whenever `(seq i).etaMin > 0`, `η_min` satisfies Armijo and fails curvature. -/
theorem logBisectionSeq_etaMin_spec {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} (h : 0 < (logBisectionSeq f α β x d i).etaMin) :
    SatisfiesArmijoStep f α x d (logBisectionSeq f α β x d i).etaMin ∧
      ¬ SatisfiesCurvatureStep f β x d (logBisectionSeq f α β x d i).etaMin :=
  let hspec := (logBisectionSeq_bracket_invariant i).2.2.2.2.1 h
  ⟨hspec.1, hspec.2.1⟩

/-- Whenever `(seq i).etaMax = (m : WithTop ℝ)`, `0 < m`, `m` fails Armijo, and `η < m`. -/
theorem logBisectionSeq_etaMax_spec {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} {m : ℝ}
    (hm : (logBisectionSeq f α β x d i).etaMax = (m : WithTop ℝ)) :
    0 < m ∧ ¬ SatisfiesArmijoStep f α x d m ∧ (logBisectionSeq f α β x d i).eta < m :=
  (logBisectionSeq_bracket_invariant i).2.2.2.2.2.1 m hm

/-- Whenever `(seq i).etaMin > 0`, `(seq i).etaMin < (seq i).eta`. -/
theorem logBisectionSeq_etaMin_lt_eta {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} (h : 0 < (logBisectionSeq f α β x d i).etaMin) :
    (logBisectionSeq f α β x d i).etaMin < (logBisectionSeq f α β x d i).eta :=
  ((logBisectionSeq_bracket_invariant i).2.2.2.2.1 h).2.2

/-- Whenever `0 < η_min` and `η_max = m`, `0 < η_min < η < m` and `η = √(m * η_min)`. -/
theorem logBisectionSeq_eta_eq_sqrt {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {i : ℕ} {m : ℝ}
    (hmin : 0 < (logBisectionSeq f α β x d i).etaMin)
    (hmax : (logBisectionSeq f α β x d i).etaMax = (m : WithTop ℝ)) :
    0 < (logBisectionSeq f α β x d i).etaMin ∧
      (logBisectionSeq f α β x d i).etaMin < (logBisectionSeq f α β x d i).eta ∧
      (logBisectionSeq f α β x d i).eta < m ∧
      (logBisectionSeq f α β x d i).eta =
        Real.sqrt (m * (logBisectionSeq f α β x d i).etaMin) :=
  ⟨hmin, logBisectionSeq_etaMin_lt_eta hmin, (logBisectionSeq_etaMax_spec hmax).2.2,
    (logBisectionSeq_bracket_invariant i).2.2.2.2.2.2 m hmin hmax⟩

private lemma phase2_one_step {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {j : ℕ} {m : ℝ}
    (hmin : 0 < (logBisectionSeq f α β x d j).etaMin)
    (hmax : (logBisectionSeq f α β x d j).etaMax = (m : WithTop ℝ))
    (hnot : ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta) :
    ∃ m' : ℝ, (logBisectionSeq f α β x d (j + 1)).etaMax = (m' : WithTop ℝ) ∧
      0 < (logBisectionSeq f α β x d (j + 1)).etaMin ∧
      (logBisectionSeq f α β x d (j + 1)).etaMin < m' ∧
      Real.log (m' / (logBisectionSeq f α β x d (j + 1)).etaMin) =
        Real.log (m / (logBisectionSeq f α β x d j).etaMin) / 2 := by
  obtain ⟨_, hmin_lt, heta_lt, hsqrt⟩ := logBisectionSeq_eta_eq_sqrt hmin hmax
  set seq := logBisectionSeq f α β x d
  have hm_pos := hmin.trans (hmin_lt.trans heta_lt)
  have hrat_pos := div_pos hm_pos hmin
  by_cases harm : SatisfiesArmijoStep f α x d (seq j).eta
  · have hcurv : ¬ SatisfiesCurvatureStep f β x d (seq j).eta := fun hc ↦ hnot (wolfe_mk harm hc)
    have hstep : seq (j + 1) =
        { eta := Real.sqrt (m * (seq j).eta), etaMin := (seq j).eta, etaMax := (m : WithTop ℝ) } :=
      (logBisectionSeq_succ f α β x d j).trans
        (logBisectionStep_of_armijo_not_curvature_coe j harm hcurv hmax)
    refine ⟨m, by rw [hstep], by rw [hstep]; exact hmin.trans hmin_lt,
      by rw [hstep]; exact heta_lt, ?_⟩
    rw [hstep]; dsimp only
    have hdiv : m / Real.sqrt (m * (seq j).etaMin) = Real.sqrt (m / (seq j).etaMin) := by
      rw [Real.sqrt_mul hm_pos.le,
        show m / (Real.sqrt m * Real.sqrt (seq j).etaMin) =
          (m / Real.sqrt m) / Real.sqrt (seq j).etaMin by ring,
        Real.div_sqrt, Real.sqrt_div hm_pos.le]
    rw [hsqrt, hdiv, Real.sqrt_eq_rpow, Real.log_rpow hrat_pos]; ring
  · have hstep : seq (j + 1) =
        { eta := Real.sqrt ((seq j).eta * (seq j).etaMin), etaMin := (seq j).etaMin,
          etaMax := ((seq j).eta : WithTop ℝ) } :=
      (logBisectionSeq_succ f α β x d j).trans
        (logBisectionStep_of_not_armijo_ne_zero j harm hmin.ne')
    refine ⟨(seq j).eta, by rw [hstep], by rw [hstep]; exact hmin,
      by rw [hstep]; exact hmin_lt, ?_⟩
    rw [hstep]; dsimp only
    have hdiv : Real.sqrt (m * (seq j).etaMin) / (seq j).etaMin =
        Real.sqrt (m / (seq j).etaMin) := by
      rw [Real.sqrt_mul hm_pos.le, Real.sqrt_div hm_pos.le]
      field_simp [(Real.sqrt_pos.mpr hmin).ne']; rw [Real.sq_sqrt hmin.le]
    rw [hsqrt, hdiv, Real.sqrt_eq_rpow, Real.log_rpow hrat_pos]; ring

/-- **Phase-2 log-width halving**: starting from a finite positive bracket at step `k`, `n`
unterminated iterations halve `log (η_max / η_min)` (and `logb 2 (η_max / η_min)`) `n` times. -/
theorem logBisectionSeq_phase2_log_ratio {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {k : ℕ} (n : ℕ) {m : ℝ}
    (hmin : 0 < (logBisectionSeq f α β x d k).etaMin)
    (hmax : (logBisectionSeq f α β x d k).etaMax = (m : WithTop ℝ))
    (hnot : ∀ j, k ≤ j → j < k + n →
      ¬ SatisfiesArmijoWolfeStep f α β x d (logBisectionSeq f α β x d j).eta) :
    ∃ m_kn : ℝ,
      (logBisectionSeq f α β x d (k + n)).etaMax = (m_kn : WithTop ℝ) ∧
        0 < (logBisectionSeq f α β x d (k + n)).etaMin ∧
        (logBisectionSeq f α β x d (k + n)).etaMin < m_kn ∧
        Real.log (m_kn / (logBisectionSeq f α β x d (k + n)).etaMin) =
          Real.log (m / (logBisectionSeq f α β x d k).etaMin) / 2 ^ n ∧
        Real.logb 2 (m_kn / (logBisectionSeq f α β x d (k + n)).etaMin) =
          Real.logb 2 (m / (logBisectionSeq f α β x d k).etaMin) / 2 ^ n := by
  induction n with
  | zero =>
    exact ⟨m, hmax, hmin, (logBisectionSeq_etaMin_lt_eta hmin).trans
      (logBisectionSeq_etaMax_spec hmax).2.2, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨m_kr, hmax_kr, hmin_kr, _, hlog_kr, _⟩ :=
      ih fun j h1 h2 ↦ hnot j h1 (Nat.lt_succ_of_lt h2)
    obtain ⟨m_next, hmax_next, hmin_next, hlt_next, hlog_next⟩ :=
      phase2_one_step hmin_kr hmax_kr (hnot (k + r) (Nat.le_add_right k r) (by omega))
    have hlog_eq : Real.log (m_next / (logBisectionSeq f α β x d (k + (r + 1))).etaMin) =
        Real.log (m / (logBisectionSeq f α β x d k).etaMin) / 2 ^ (r + 1) := by
      rw [show k + (r + 1) = k + r + 1 by omega, hlog_next, hlog_kr, pow_succ]; ring
    exact ⟨m_next, by simpa only [Nat.add_assoc] using hmax_next,
      by simpa only [Nat.add_assoc] using hmin_next,
      by simpa only [Nat.add_assoc] using hlt_next, hlog_eq,
      by rw [Real.logb, Real.logb, hlog_eq]; ring⟩

private lemma two_pow_div_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ (2 ^ r - 1) / (2 : ℝ) ^ (2 ^ (r - 1) - 1) = (2 : ℝ) ^ (2 ^ (r - 1)) := by
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
    conv_lhs => rw [show r = r - 1 + 1 by omega, Nat.pow_succ]
  have hle : 2 ^ (r - 1) - 1 ≤ 2 ^ r - 1 := by omega
  rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hle, show (2 ^ r - 1) - (2 ^ (r - 1) - 1) =
    2 ^ (r - 1) by omega]

/-- **Phase-1 to Phase-2 entry ratio**: at the first iteration `k` with both `0 < η_min` and
`η_max = m`, we have `2 ≤ k` and `m / η_min = 2 ^ (2 ^ (k - 2))`. -/
theorem logBisectionSeq_phase2_entry_ratio {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x d : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k) {m : ℝ}
    (hmin : 0 < (logBisectionSeq f α β x d k).etaMin)
    (hmax : (logBisectionSeq f α β x d k).etaMax = (m : WithTop ℝ))
    (hprev : (logBisectionSeq f α β x d (k - 1)).etaMin = 0 ∨
      (logBisectionSeq f α β x d (k - 1)).etaMax = ⊤) :
    2 ≤ k ∧ m / (logBisectionSeq f α β x d k).etaMin = (2 : ℝ) ^ (2 ^ (k - 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  let seq := logBisectionSeq f α β x d
  rcases hprev with hmin0_prev | hmaxtop_prev
  · have harm_prev : SatisfiesArmijoStep f α x d (seq r).eta := by
      by_contra hna
      rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero r hna hmin0_prev] at hmin
      exact lt_irrefl 0 hmin
    have hcurv_prev : ¬ SatisfiesCurvatureStep f β x d (seq r).eta := fun hc ↦ by
      rw [logBisectionSeq_succ, logBisectionStep_of_wolfe r (wolfe_mk harm_prev hc),
        hmin0_prev] at hmin
      exact lt_irrefl 0 hmin
    have hmax_prev : (seq r).etaMax = (m : WithTop ℝ) := by
      cases hmr : (seq r).etaMax with
      | top =>
        rw [logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_top r harm_prev hcurv_prev hmr] at hmax
        exact absurd hmax WithTop.top_ne_coe
      | coe u =>
        rw [logBisectionSeq_succ,
          logBisectionStep_of_armijo_not_curvature_coe r harm_prev hcurv_prev hmr] at hmax
        exact hmax
    have hstep := logBisectionSeq_succ f α β x d r ▸
      logBisectionStep_of_armijo_not_curvature_coe r harm_prev hcurv_prev hmax_prev
    have hr_pos : 1 ≤ r := by
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
      · simp [seq] at hmax_prev
      · exact hr
    have hpre := ((logBisectionSeq_bracket_invariant r).2.2.1 hmin0_prev).resolve_right
      fun hw ↦ hcurv_prev (wolfe_elim hw).2
    have hseq_r := logBisectionSeq_of_forall_not_armijo hr_pos hpre
    have hm_r : m = (1 / 2 : ℝ) ^ (2 ^ (r - 1) - 1) :=
      WithTop.coe_injective (hmax_prev.symm.trans (congrArg LogBisectionState.etaMax hseq_r))
    have hmin_eq : (seq (r + 1)).etaMin = (1 / 2 : ℝ) ^ (2 ^ r - 1) := by
      rw [show seq (r + 1) = _ from hstep]; exact congrArg LogBisectionState.eta hseq_r
    refine ⟨by omega, ?_⟩
    rw [show (logBisectionSeq f α β x d (r + 1)).etaMin = (seq (r + 1)).etaMin from rfl,
      hmin_eq, hm_r, show r + 1 - 2 = r - 1 by omega, one_div, inv_pow, inv_pow, inv_div_inv]
    exact two_pow_div_two_pow_sub_one hr_pos
  · have harm_prev : ¬ SatisfiesArmijoStep f α x d (seq r).eta := fun ha ↦ by
      by_cases hc : SatisfiesCurvatureStep f β x d (seq r).eta
      · rw [logBisectionSeq_succ, logBisectionStep_of_wolfe r (wolfe_mk ha hc),
          hmaxtop_prev] at hmax
        exact WithTop.top_ne_coe hmax
      · rw [logBisectionSeq_succ, logBisectionStep_of_armijo_not_curvature_top r ha hc
          hmaxtop_prev] at hmax
        exact WithTop.top_ne_coe hmax
    have hmin_ne : (seq r).etaMin ≠ 0 := fun h0 ↦ by
      rw [logBisectionSeq_succ, logBisectionStep_of_not_armijo_zero r harm_prev h0] at hmin
      exact lt_irrefl 0 hmin
    have hstep := logBisectionSeq_succ f α β x d r ▸
      logBisectionStep_of_not_armijo_ne_zero r harm_prev hmin_ne
    rw [show logBisectionSeq f α β x d (r + 1) = _ from hstep] at hmax hmin
    have hr_pos : 1 ≤ r := by
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
      · simp [seq] at hmin
      · exact hr
    have hpre := ((logBisectionSeq_bracket_invariant r).2.2.2.1 hmaxtop_prev).resolve_right
      fun hw ↦ harm_prev (wolfe_elim hw).1
    have hseq_r := logBisectionSeq_of_forall_not_curvature hr_pos hpre
    refine ⟨by omega, ?_⟩
    rw [show (logBisectionSeq f α β x d (r + 1)).etaMin = (seq r).etaMin by rw [hstep],
      WithTop.coe_injective hmax.symm, congrArg LogBisectionState.eta hseq_r,
      congrArg LogBisectionState.etaMin hseq_r, show r + 1 - 2 = r - 1 by omega]
    exact two_pow_div_two_pow_sub_one hr_pos

end LogBisection

end Papers.arxiv_2507_00361
