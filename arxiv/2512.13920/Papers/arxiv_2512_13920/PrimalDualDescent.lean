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

public import Papers.arxiv_2512_13920.AssumptionsAndSpectral
public import Papers.arxiv_2512_13920.GraceEstimator

/-!
# Primal-Dual PL Descent, Two-Time-Scale Potential, and Contraction Telescoping

Deterministic one-step primal maximum-envelope descent, one-step dual Polyak–Łojasiewicz (PL)
suboptimality contraction, combined two-time-scale primal-dual potential step inequalities, and
finite-horizon contraction telescoping bounds driving Theorem 1 of **DAMA**.

## Main declarations

* `envelopeGap`, `dualSuboptGap`, `centroidGradErrX`, `centroidGradErrY`,
  `norm_centroid_stackedGrad_sub_global_sq_le`, `norm_centroid_stackedGradY_sub_global_sq_le`,
  `norm_global_sub_centroid_mx_sq_le`, `norm_global_sub_centroid_my_sq_le`: primal/dual optimality
  gaps, centroid **GRACE** errors, and consensus gradient drift bounds.
* `envelopeGap_step_le`, `dualSuboptGap_step_le`, `primalDualPotential_step_le`,
  `primalDualPotential_step_le_of_le`, `sum_grad_sq_le_of_primalDual_trajectory`: one-step primal
  envelope descent, dual PL contraction, two-time-scale Lyapunov step, and `T`-step telescope.
* `sum_contraction_le`, `sum_contraction_range_pred_le`, `sum_contraction_succ_le`,
  `norm_add_sq_le_of_norm_le_mul`, `norm_matAct_add_sq_le`, `sum_geom_contraction_le`,
  `sum_geom_contraction_succ_le`, `sum_grace_centroid_error_le`, `sum_grace_agent_error_le`,
  `sum_grace_increment_le`: contraction, geometric Young, and **GRACE** telescoping bounds.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Sections 3.1–3.3 and Appendix A.2):
  `\label{main:assumption:costfunction}`, `\label{main:theorem:main}` (lines 1623–1663), and
  Appendix A.2 centroid error recursions (lines 2987–2988, `\eqref{eq:x_finalrecursion}`–
  `\eqref{eq:ey_finalrecursion}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Primal & Dual Optimality Gaps and Centroid Gradient Drift -/

/-- Primal envelope optimality gap `G_p(x) = P(x) - P^\star`. -/
def envelopeGap {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁) : ℝ :=
  maxEnvelope J x - optEnvelopeVal J

/-- Defining formula for `envelopeGap`. -/
theorem envelopeGap_def {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁) :
    envelopeGap J x = maxEnvelope J x - optEnvelopeVal J := by rfl

/-- Nonnegativity `0 ≤ envelopeGap J x` under Assumption 1 (`CostFunctionAssumption`). -/
theorem envelopeGap_nonneg {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (x : LocalVec d₁) :
    0 ≤ envelopeGap J x := by
  rw [envelopeGap_def, maxEnvelope_def]
  exact sub_nonneg.2
    (optEnvelopeVal_le ((costFunctionAssumption_iff J gx gy ν).1 hCost).2.2.2.2.2 x)

/-- Difference of `envelopeGap` values cancels `optEnvelopeVal J`. -/
theorem envelopeGap_sub_envelopeGap {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ)
    (x₁ x₂ : LocalVec d₁) :
    envelopeGap J x₁ - envelopeGap J x₂ = maxEnvelope J x₁ - maxEnvelope J x₂ := by
  rw [envelopeGap_def, envelopeGap_def]; ring

/-- Dual suboptimality gap `Δ_c(x, y) = P(x) - J(x, y)`. -/
def dualSuboptGap {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁)
    (y : LocalVec d₂) : ℝ := maxEnvelope J x - J x y

/-- Defining formula for `dualSuboptGap`. -/
theorem dualSuboptGap_def {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁)
    (y : LocalVec d₂) : dualSuboptGap J x y = maxEnvelope J x - J x y := by rfl

/-- Nonnegativity `0 ≤ dualSuboptGap J x y` under Assumption 1 (`CostFunctionAssumption`). -/
theorem dualSuboptGap_nonneg {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (x : LocalVec d₁) (y : LocalVec d₂) :
    0 ≤ dualSuboptGap J x y := by
  rw [dualSuboptGap_def, maxEnvelope_def]
  exact sub_nonneg.2
    (Optimization.le_plMaxEnvelope (((costFunctionAssumption_iff J gx gy ν).1 hCost).2.2.2.1 x) y)

/-- One-sided `ν`-PL inequality `2 * ν * dualSuboptGap J x y ≤ ‖gy x y‖ ^ 2` under Assumption 1. -/
theorem two_mul_dualSuboptGap_le_norm_sq {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (x : LocalVec d₁) (y : LocalVec d₂) :
    2 * ν * dualSuboptGap J x y ≤ ‖gy x y‖ ^ 2 := by
  rw [dualSuboptGap_def, maxEnvelope_def]
  exact ((costFunctionAssumption_iff J gx gy ν).1 hCost).2.2.2.2.1 x y

/-- Centroid primal gradient error `s^x_c = centroid (Mx - stackedGradX gradXJ X Y)` (line 2987). -/
def centroidGradErrX {K d₁ d₂ : ℕ} (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (Mx X : BlockVec K d₁) (Y : BlockVec K d₂) : LocalVec d₁ :=
  centroid (Mx - stackedGradX gradXJ X Y)

/-- Defining formula for `centroidGradErrX`. -/
theorem centroidGradErrX_def {K d₁ d₂ : ℕ}
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁) (Mx X : BlockVec K d₁)
    (Y : BlockVec K d₂) :
    centroidGradErrX gradXJ Mx X Y = centroid (Mx - stackedGradX gradXJ X Y) := by rfl

/-- Decomposition `centroid Mx = centroid (stackedGradX gradXJ X Y) + centroidGradErrX`. -/
theorem centroid_eq_add_centroidGradErrX {K d₁ d₂ : ℕ}
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁) (Mx X : BlockVec K d₁)
    (Y : BlockVec K d₂) :
    centroid Mx = centroid (stackedGradX gradXJ X Y) + centroidGradErrX gradXJ Mx X Y := by
  rw [centroidGradErrX_def, centroid_sub]; abel

/-- Centroid dual gradient error `s^y_c = centroid (My - stackedGradY gradYJ X Y)` (line 2988). -/
def centroidGradErrY {K d₁ d₂ : ℕ} (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (My : BlockVec K d₂) (X : BlockVec K d₁) (Y : BlockVec K d₂) : LocalVec d₂ :=
  centroid (My - stackedGradY gradYJ X Y)

/-- Defining formula for `centroidGradErrY`. -/
theorem centroidGradErrY_def {K d₁ d₂ : ℕ}
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (My : BlockVec K d₂)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    centroidGradErrY gradYJ My X Y = centroid (My - stackedGradY gradYJ X Y) := by rfl

/-- Decomposition `centroid My = centroid (stackedGradY gradYJ X Y) + centroidGradErrY`. -/
theorem centroid_eq_add_centroidGradErrY {K d₁ d₂ : ℕ}
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (My : BlockVec K d₂)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    centroid My = centroid (stackedGradY gradYJ X Y) + centroidGradErrY gradYJ My X Y := by
  rw [centroidGradErrY_def, centroid_sub]; abel

private lemma norm_add_sq_le_two_mul_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [hsq, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_centroid_blockCol_sub_avg_sq_le {K d₁ d₂ d : ℕ} [NeZero K] {L_f : ℝ}
    {gLoc : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    {gAvg : LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hgAvg : ∀ x y, gAvg x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gLoc k x y)
    (hlip : ∀ k x₁ x₂ y₁ y₂,
      ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖centroid (blockCol fun k ↦ gLoc k (blockSlice X k) (blockSlice Y k)) -
        gAvg (centroid X) (centroid Y)‖ ^ 2 ≤ L_f ^ 2 * ((K : ℝ)⁻¹ *
      (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  let diff : Fin K → LocalVec d := fun k ↦
    gLoc k (blockSlice X k) (blockSlice Y k) - gLoc k (centroid X) (centroid Y)
  have hsub : centroid (blockCol fun k ↦ gLoc k (blockSlice X k) (blockSlice Y k)) -
      gAvg (centroid X) (centroid Y) = (K : ℝ)⁻¹ • ∑ k : Fin K, diff k := by
    rw [centroid_def, hgAvg (centroid X) (centroid Y), ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [blockSlice_blockCol, diff]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
  have hcs : (∑ k : Fin K, ‖diff k‖) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, ‖diff k‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin K ↦ (1 : ℝ)) (fun k : Fin K ↦ ‖diff k‖)
  calc ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K, diff k‖ ^ 2
      ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K, ‖diff k‖ ^ 2) := mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs) (by positivity)
    _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖diff k‖ ^ 2 := by field_simp [hKpos.ne']
    _ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
          (L_f ^ 2 * (‖blockSlice X k - centroid X‖ ^ 2 + ‖blockSlice Y k - centroid Y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          hlip k (blockSlice X k) (centroid X) (blockSlice Y k) (centroid Y)) (by positivity)
    _ = L_f ^ 2 * ((K : ℝ)⁻¹ *
          (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) := by
        rw [norm_sub_consensusVec_centroid_sq, norm_sub_consensusVec_centroid_sq,
          ← Finset.mul_sum, Finset.sum_add_distrib]; ring

/-- **Primal consensus gradient drift bound**: bounds squared centroid gradient drift by `L_f² K⁻¹`
times total network consensus disagreement. -/
theorem norm_centroid_stackedGrad_sub_global_sq_le {K d₁ d₂ : ℕ} [NeZero K] {L_f : ℝ}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gradXJ k x y)
    (hlip_x : ∀ k x₁ x₂ y₁ y₂,
      ‖gradXJ k x₁ y₁ - gradXJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖centroid (stackedGradX gradXJ X Y) - gx (centroid X) (centroid Y)‖ ^ 2 ≤ L_f ^ 2 * ((K : ℝ)⁻¹ *
      (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) := by
  rw [stackedGradX_def]; exact norm_centroid_blockCol_sub_avg_sq_le hgx hlip_x X Y

/-- **Dual consensus gradient drift bound**: `y`-player counterpart of
`norm_centroid_stackedGrad_sub_global_sq_le`. -/
theorem norm_centroid_stackedGradY_sub_global_sq_le {K d₁ d₂ : ℕ} [NeZero K] {L_f : ℝ}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gradYJ k x y)
    (hlip_y : ∀ k x₁ x₂ y₁ y₂,
      ‖gradYJ k x₁ y₁ - gradYJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖centroid (stackedGradY gradYJ X Y) - gy (centroid X) (centroid Y)‖ ^ 2 ≤ L_f ^ 2 * ((K : ℝ)⁻¹ *
      (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) := by
  rw [stackedGradY_def]; exact norm_centroid_blockCol_sub_avg_sq_le hgy hlip_y X Y

private lemma norm_sub_add_sq_le_of_drift {E : Type*} [SeminormedAddCommGroup E] {B : ℝ}
    {g c s : E} (hdrift : ‖c - g‖ ^ 2 ≤ B) : ‖g - (c + s)‖ ^ 2 ≤ 2 * B + 2 * ‖s‖ ^ 2 := by
  have h := norm_add_sq_le_two_mul_sq (g - c) (-s)
  rw [show (g - c) + (-s) = g - (c + s) by abel, norm_sub_rev g c, norm_neg] at h
  linarith only [hdrift, h]

/-- Full squared primal centroid direction error `‖gx (centroid X) (centroid Y) - centroid Mx‖²`
bounded by consensus disagreement plus `2 * ‖centroidGradErrX gradXJ Mx X Y‖²`. -/
theorem norm_global_sub_centroid_mx_sq_le {K d₁ d₂ : ℕ} [NeZero K] {L_f : ℝ}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gradXJ k x y)
    (hlip_x : ∀ k x₁ x₂ y₁ y₂,
      ‖gradXJ k x₁ y₁ - gradXJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (Mx X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖gx (centroid X) (centroid Y) - centroid Mx‖ ^ 2 ≤ 2 * L_f ^ 2 * ((K : ℝ)⁻¹ *
      (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) +
      2 * ‖centroidGradErrX gradXJ Mx X Y‖ ^ 2 := by
  rw [centroid_eq_add_centroidGradErrX gradXJ Mx X Y, mul_assoc]
  exact norm_sub_add_sq_le_of_drift (norm_centroid_stackedGrad_sub_global_sq_le hgx hlip_x X Y)

/-- Full squared dual centroid direction error `‖gy (centroid X) (centroid Y) - centroid My‖²`
bounded by consensus disagreement plus `2 * ‖centroidGradErrY gradYJ My X Y‖²`. -/
theorem norm_global_sub_centroid_my_sq_le {K d₁ d₂ : ℕ} [NeZero K] {L_f : ℝ}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gradYJ k x y)
    (hlip_y : ∀ k x₁ x₂ y₁ y₂,
      ‖gradYJ k x₁ y₁ - gradYJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (My : BlockVec K d₂) (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖gy (centroid X) (centroid Y) - centroid My‖ ^ 2 ≤ 2 * L_f ^ 2 * ((K : ℝ)⁻¹ *
      (‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2)) +
      2 * ‖centroidGradErrY gradYJ My X Y‖ ^ 2 := by
  rw [centroid_eq_add_centroidGradErrY gradYJ My X Y, mul_assoc]
  exact norm_sub_add_sq_le_of_drift (norm_centroid_stackedGradY_sub_global_sq_le hgy hlip_y X Y)

/-! ### 2. One-Step Deterministic Primal Envelope Descent -/

private lemma smooth_descent_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hs : TauCeti.HasLipschitzGrad L f g)
    (hμ : 0 ≤ μ) (hLμ : L * μ ≤ 1 / 2) (x m : E) :
    f (x - μ • m) - f x ≤ -(μ / 2) * ‖g x‖ ^ 2 - (μ / 4) * ‖m‖ ^ 2 + (μ / 2) * ‖g x - m‖ ^ 2 := by
  have hupp := hs.apply_le_add_inner_add_div_norm_sq x (x - μ • m)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hμ, mul_pow] at hupp
  have hpol : -μ * ⟪g x, m⟫ = -(μ / 2) * ‖g x‖ ^ 2 - (μ / 2) * ‖m‖ ^ 2 + (μ / 2) * ‖g x - m‖ ^ 2 :=
    by linear_combination -(μ / 2) * norm_sub_sq_real (g x) m
  have hquad : L / 2 * (μ ^ 2 * ‖m‖ ^ 2) ≤ (μ / 4) * ‖m‖ ^ 2 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hμ, hLμ]) (sq_nonneg ‖m‖)
  linarith only [hupp, hpol, hquad]

private lemma envelopeGap_step_le_of_mul_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx : 0 ≤ μx) (hμx_le : (L_f + conditionNumber L_f ν * L_f) * μx ≤ 1 / 2)
    (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) :
    envelopeGap J (x - μx • mx) - envelopeGap J x ≤ -(μx / 4) * ‖gx x y‖ ^ 2 - (μx / 4) * ‖mx‖ ^ 2 +
      3 * μx * conditionNumber L_f ν * L_f * dualSuboptGap J x y + μx * ‖gx x y - mx‖ ^ 2 := by
  obtain ⟨yOpt, hyOpt, -⟩ := exists_maxEnvelope_maximizer hCost hLf hlip_y
  have hdesc := smooth_descent_step_le
    (hasLipschitzGrad_maxEnvelope hCost hLf hlip_x hlip_y hyOpt) hμx hμx_le x mx
  have hgx_split : ‖gx x y‖ ^ 2 ≤ 2 * ‖gx x (yOpt x)‖ ^ 2 + 2 * ‖gx x (yOpt x) - gx x y‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_sq (gx x (yOpt x)) (gx x y - gx x (yOpt x))
    rwa [add_sub_cancel, norm_sub_rev (gx x y) (gx x (yOpt x))] at h
  have herr_split :
      ‖gx x (yOpt x) - mx‖ ^ 2 ≤ 2 * ‖gx x (yOpt x) - gx x y‖ ^ 2 + 2 * ‖gx x y - mx‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_sq (gx x (yOpt x) - gx x y) (gx x y - mx)
    rwa [sub_add_sub_cancel] at h
  have hgrad_err := norm_grad_maxEnvelope_sub_sq_le hCost hLf hlip_x hlip_y (hyOpt x) y
  rw [← maxEnvelope_def, ← dualSuboptGap_def] at hgrad_err
  have h1 := mul_le_mul_of_nonneg_left hgx_split (div_nonneg hμx (by norm_num : (0 : ℝ) ≤ 4))
  have h2 := mul_le_mul_of_nonneg_left herr_split (div_nonneg hμx zero_le_two)
  have h3 := mul_le_mul_of_nonneg_left hgrad_err (show 0 ≤ 3 * μx / 2 by positivity)
  rw [envelopeGap_sub_envelopeGap, maxEnvelope_def, maxEnvelope_def]
  linarith only [hdesc, h1, h2, h3]

/-- **One-step deterministic primal envelope descent** (`0 ≤ L_f`, `0 < μx`,
`μx ≤ 1 / (2 * (L_f + κ L_f))`): bounds `envelopeGap J (x - μx • mx) - envelopeGap J x` by
gradient dissipation, step-direction dissipation, dual suboptimality coupling, and error. -/
theorem envelopeGap_step_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμx_le : μx ≤ 1 / (2 * (L_f + conditionNumber L_f ν * L_f)))
    (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) :
    envelopeGap J (x - μx • mx) - envelopeGap J x ≤ -(μx / 4) * ‖gx x y‖ ^ 2 - (μx / 4) * ‖mx‖ ^ 2 +
      3 * μx * conditionNumber L_f ν * L_f * dualSuboptGap J x y + μx * ‖gx x y - mx‖ ^ 2 := by
  have hLμx : (L_f + conditionNumber L_f ν * L_f) * μx ≤ 1 / 2 := by
    rcases hLf.eq_or_lt with rfl | hLf_pos
    · simp
    · have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
      have hκ : 0 < conditionNumber L_f ν := conditionNumber_pos hLf_pos hν
      have h2L :=
        (le_div_iff₀' (by positivity : 0 < 2 * (L_f + conditionNumber L_f ν * L_f))).1 hμx_le
      linarith only [h2L]
  exact envelopeGap_step_le_of_mul_le hCost hLf hlip_x hlip_y hμx_pos.le hLμx x y mx

/-! ### 3. One-Step Deterministic Dual Suboptimality Contraction -/

private lemma hasLipschitzGrad_of_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hL : 0 ≤ L) (hd : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ z₁ z₂, ‖g z₁ - g z₂‖ ^ 2 ≤ L ^ 2 * ‖z₁ - z₂‖ ^ 2) :
    TauCeti.HasLipschitzGrad L f g := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨hL, hd, fun z₁ z₂ ↦ ?_⟩
  have hsq := hlip z₁ z₂; rw [← mul_pow] at hsq
  nlinarith only [hsq, norm_nonneg (g z₁ - g z₂), mul_nonneg hL (norm_nonneg (z₁ - z₂))]

private lemma hasLipschitzGrad_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x - f₂ x) (fun x ↦ g₁ x - g₂ x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [map_sub]; exact (h₁.hasFDerivAt x).sub (h₂.hasFDerivAt x)
  · rw [show (g₁ x - g₂ x) - (g₁ y - g₂ y) = (g₁ x - g₁ y) - (g₂ x - g₂ y) by abel]
    exact (norm_sub_le _ _).trans
      ((add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)).trans_eq (by ring))

private lemma inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (u v : E) : ⟪u, v⟫ ≤ (η / 2) * ‖u‖ ^ 2 + (1 / (2 * η)) * ‖v‖ ^ 2 := by
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (by positivity : 0 ≤ 2 * η)
  have hsq : 2 * η * (‖u‖ * ‖v‖) ≤ η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith only [sq_nonneg (η * ‖u‖ - ‖v‖)]
  have hrhs : (2 * η) * ((η / 2) * ‖u‖ ^ 2 + (1 / (2 * η)) * ‖v‖ ^ 2) =
      η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by field_simp [hη.ne']
  exact le_of_mul_le_mul_left (by linarith only [hcs, hsq, hrhs]) (mul_pos two_pos hη)

/-- **One-step deterministic dual suboptimality contraction**: under Assumption 1, `0 < L_f`,
`L_f`-Lipschitzness of `gx, gy`, and `0 < μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν))`, one simultaneous
primal-dual step contracts `dualSuboptGap J` at rate `3 * μy * ν / 8` up to direction error and
`O(κ² μx² / μy)` primal step perturbation. -/
theorem dualSuboptGap_step_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μy : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (μx : ℝ) (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) (my : LocalVec d₂) :
    let L : ℝ := L_f + conditionNumber L_f ν * L_f
    dualSuboptGap J (x - μx • mx) (y + μy • my) - dualSuboptGap J x y ≤
      -(3 * μy * ν / 8) * dualSuboptGap J x y - (μy / 4) * ‖gy x y‖ ^ 2 - (μy / 8) * ‖my‖ ^ 2 +
        (μy / 2) * ‖gy x y - my‖ ^ 2 +
        ((8 * conditionNumber L_f ν ^ 2 / μy) + (L + L_f) / 2) * μx ^ 2 * ‖mx‖ ^ 2 := by
  dsimp only; set κ : ℝ := conditionNumber L_f ν; set L : ℝ := L_f + κ * L_f
  set x' : LocalVec d₁ := x - μx • mx; set y' : LocalVec d₂ := y + μy • my
  have hCost' := (costFunctionAssumption_iff J gx gy ν).1 hCost
  have hν : 0 < ν := hCost'.1; have hκ_pos : 0 < κ := conditionNumber_pos hLf hν
  have hμy_Lf : L_f * μy ≤ 1 / 4 := by
    have h := (le_div_iff₀' (by positivity : 0 < 4 * L_f)).1 (hμy_le.trans (min_le_left _ _))
    linarith only [h]
  have hμy_ν : μy * ν ≤ 1 / 4 := by
    have h := (le_div_iff₀' (by positivity : 0 < 4 * ν)).1 (hμy_le.trans (min_le_right _ _))
    linarith only [h]
  have hs_negJ := (hasLipschitzGrad_of_sq hLf.le (fun z ↦ hCost'.2.2.1 x z)
    (fun z₁ z₂ ↦ by simpa using hlip_y x x z₁ z₂)).neg
  have hasc : J x y - J x y' ≤
      -(μy / 2) * ‖gy x y‖ ^ 2 - (μy / 4) * ‖my‖ ^ 2 + (μy / 2) * ‖gy x y - my‖ ^ 2 := by
    have hstep := smooth_descent_step_le hs_negJ hμy_pos.le (by linarith only [hμy_Lf]) y (-my)
    simp only [Pi.neg_apply, smul_neg, sub_neg_eq_add, show y + μy • my = y' from rfl,
      show -gy x y + my = -(gy x y - my) by abel, norm_neg] at hstep
    linarith only [hstep]
  have hpl_mul := mul_le_mul_of_nonneg_left (two_mul_dualSuboptGap_le_norm_sq hCost x y)
    (show 0 ≤ μy / 4 by positivity)
  obtain ⟨yOpt, hyOpt, -⟩ := exists_maxEnvelope_maximizer hCost hLf.le hlip_y
  have hsP := hasLipschitzGrad_maxEnvelope hCost hLf.le hlip_x hlip_y hyOpt
  have hsJx := hasLipschitzGrad_of_sq hLf.le (fun z ↦ hCost'.2.1 z y')
    (fun z₁ z₂ ↦ by simpa using hlip_x z₁ z₂ y' y')
  have hg_upp := (hasLipschitzGrad_sub hsP hsJx).apply_le_add_inner_add_div_norm_sq x x'
  have hv_norm : ‖-(μx • mx)‖ ^ 2 = μx ^ 2 * ‖mx‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sub_sub_cancel_left x (μx • mx), hv_norm] at hg_upp
  set η : ℝ := μy * ν / (16 * κ * L_f)
  have hyoung := inner_le_young (by positivity : 0 < η) (gx x (yOpt x) - gx x y') (-(μx • mx))
  have hinv_η : 1 / (2 * η) = 8 * κ ^ 2 / μy := by
    dsimp only [η, κ]; rw [conditionNumber_def]; field_simp [hμy_pos.ne', hν.ne', hLf.ne']; ring
  rw [hv_norm, hinv_η] at hyoung
  have hgrad_split : ‖gx x (yOpt x) - gx x y'‖ ^ 2 ≤
      2 * ‖gx x (yOpt x) - gx x y‖ ^ 2 + 2 * ‖gx x y - gx x y'‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_sq (gx x (yOpt x) - gx x y) (gx x y - gx x y')
    rwa [sub_add_sub_cancel] at h
  have hgrad_opt : ‖gx x (yOpt x) - gx x y‖ ^ 2 ≤ 2 * κ * L_f * dualSuboptGap J x y := by
    simpa only [← maxEnvelope_def, ← dualSuboptGap_def] using
      norm_grad_maxEnvelope_sub_sq_le hCost hLf.le hlip_x hlip_y (hyOpt x) y
  have hgrad_yy' : ‖gx x y - gx x y'‖ ^ 2 ≤ L_f ^ 2 * (μy ^ 2 * ‖my‖ ^ 2) := by
    have hyy' : ‖y - y'‖ ^ 2 = μy ^ 2 * ‖my‖ ^ 2 := by
      rw [show y - y' = -(μy • my) by simp [y'], norm_neg, norm_smul,
        Real.norm_of_nonneg hμy_pos.le, mul_pow]
    simpa [hyy'] using hlip_x x x y y'
  have hη_tot := mul_le_mul_of_nonneg_left
    (show ‖gx x (yOpt x) - gx x y'‖ ^ 2 ≤ 4 * κ * L_f * dualSuboptGap J x y +
      2 * L_f ^ 2 * μy ^ 2 * ‖my‖ ^ 2 by linarith only [hgrad_split, hgrad_opt, hgrad_yy'])
    (show 0 ≤ η / 2 by positivity)
  have hη_gap_eq : (η / 2) * (4 * κ * L_f * dualSuboptGap J x y) =
      (μy * ν / 8) * dualSuboptGap J x y := by
    dsimp only [η]; field_simp [hκ_pos.ne', hLf.ne']; ring
  have hη_my_eq : (η / 2) * (2 * L_f ^ 2 * μy ^ 2 * ‖my‖ ^ 2) =
      (μy * (μy * ν) ^ 2 / 16) * ‖my‖ ^ 2 := by
    dsimp only [η, κ]; rw [conditionNumber_def]; field_simp [hν.ne', hLf.ne']
  have hsq_ν : (μy * ν) ^ 2 ≤ 1 := by nlinarith only [hμy_ν, mul_nonneg hμy_pos.le hν.le]
  have hη_my_le := mul_le_mul_of_nonneg_right
    (show μy * (μy * ν) ^ 2 / 16 ≤ μy / 8 by nlinarith only [hμy_pos, hsq_ν]) (sq_nonneg ‖my‖)
  have hη_sum : η / 2 * (4 * κ * L_f * dualSuboptGap J x y + 2 * L_f ^ 2 * μy ^ 2 * ‖my‖ ^ 2) =
      (η / 2) * (4 * κ * L_f * dualSuboptGap J x y) +
        (η / 2) * (2 * L_f ^ 2 * μy ^ 2 * ‖my‖ ^ 2) := by ring
  have hmul_comb : 8 * κ ^ 2 / μy * (μx ^ 2 * ‖mx‖ ^ 2) + (L + L_f) / 2 * (μx ^ 2 * ‖mx‖ ^ 2) =
      ((8 * κ ^ 2 / μy) + (L + L_f) / 2) * μx ^ 2 * ‖mx‖ ^ 2 := by ring
  have hdecomp : dualSuboptGap J x' y' - dualSuboptGap J x y = (J x y - J x y') +
      ((Optimization.plMaxEnvelope J x' - J x' y') - (Optimization.plMaxEnvelope J x - J x y')) :=
    by rw [dualSuboptGap_def, dualSuboptGap_def, maxEnvelope_def, maxEnvelope_def]; ring
  linarith only [hdecomp, hasc, hpl_mul, hg_upp, hyoung, hη_tot, hη_sum, hη_gap_eq, hη_my_eq,
    hη_my_le, hmul_comb]

/-! ### 4. Two-Time-Scale Primal-Dual Potential Step & Trajectory Telescoping -/

private lemma primalDualPotential_step_core {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx μy C α : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hC_pos : 0 < C) (hκ2_le : conditionNumber L_f ν ^ 2 ≤ C)
    (h1pκ : 1 + conditionNumber L_f ν ≤ 2 * C) (h2pκ : 2 + conditionNumber L_f ν ≤ 3 * C)
    (hμx_le : μx ≤ μy / (32 * C)) (hα_pos : 0 < α) (hα_le : α ≤ 3 / 8)
    (hα_lb1 : μx ≤ α * μy) (hα_lb12 : 12 * conditionNumber L_f ν ^ 2 * μx ≤ α * μy)
    (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) (my : LocalVec d₂) :
    (envelopeGap J (x - μx • mx) + α * dualSuboptGap J (x - μx • mx) (y + μy • my)) -
        (envelopeGap J x + α * dualSuboptGap J x y) ≤
      -(μx / 4) * (‖gx x y‖ ^ 2 + ‖gy x y‖ ^ 2) - (μx / 8) * ‖mx‖ ^ 2 - (α * μy / 8) * ‖my‖ ^ 2 +
        μx * ‖gx x y - mx‖ ^ 2 + (α * μy / 2) * ‖gy x y - my‖ ^ 2 := by
  set κ : ℝ := conditionNumber L_f ν; set L : ℝ := L_f + κ * L_f
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  have hκ_pos : 0 < κ := conditionNumber_pos hLf hν
  have hμy_Lf : L_f * μy ≤ 1 / 4 := by
    have h := (le_div_iff₀' (by positivity : 0 < 4 * L_f)).1 (hμy_le.trans (min_le_left _ _))
    linarith only [h]
  have h32 : 32 * C * μx ≤ μy := (le_div_iff₀' (by positivity : 0 < 32 * C)).1 hμx_le
  have hLμx : L * μx ≤ 1 / 2 := by
    have h1k_μx : (1 + κ) * μx ≤ μy / 16 := by nlinarith only [h1pκ, h32, hμx_pos]
    have h1 : L * μx = L_f * ((1 + κ) * μx) := by dsimp [L]; ring
    nlinarith only [h1, hLf, h1k_μx, hμy_Lf]
  have hp_step := envelopeGap_step_le_of_mul_le hCost hLf.le hlip_x hlip_y hμx_pos.le hLμx x y mx
  have hd_step := dualSuboptGap_step_le hCost hLf hlip_x hlip_y hμy_pos hμy_le μx x y mx my
  dsimp only at hd_step
  change _ ≤ _ + 3 * μx * κ * L_f * dualSuboptGap J x y + _ at hp_step
  change _ ≤ _ + ((8 * κ ^ 2 / μy) + (L + L_f) / 2) * μx ^ 2 * ‖mx‖ ^ 2 at hd_step
  have hd_mul := mul_le_mul_of_nonneg_left hd_step hα_pos.le
  have hκ2ν : κ ^ 2 * ν = κ * L_f := by dsimp [κ]; rw [conditionNumber_def]; field_simp [hν.ne']
  have hgap_coeff : 3 * μx * κ * L_f - α * (3 * μy * ν / 8) ≤ 0 := by
    have hmulν := mul_le_mul_of_nonneg_right hα_lb12 (show 0 ≤ 3 * ν / 8 by positivity)
    have h92 : (12 * κ ^ 2 * μx) * (3 * ν / 8) = (9 / 2) * μx * (κ * L_f) := by
      rw [show (12 * κ ^ 2 * μx) * (3 * ν / 8) = (9 / 2) * μx * (κ ^ 2 * ν) by ring, hκ2ν]
    have hα_eq : (α * μy) * (3 * ν / 8) = α * (3 * μy * ν / 8) := by ring
    linarith only [hmulν, h92, hα_eq, mul_pos hμx_pos (mul_pos hκ_pos hLf)]
  have hgap_term := mul_nonpos_of_nonpos_of_nonneg hgap_coeff (dualSuboptGap_nonneg hCost x y)
  have hgy_term : -(α * (μy / 4)) * ‖gy x y‖ ^ 2 ≤ -(μx / 4) * ‖gy x y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hα_lb1]) (sq_nonneg ‖gy x y‖)
  have hpart1 : α * (8 * κ ^ 2 / μy) * μx ≤ 3 / 32 := by
    have h8 : (8 * κ ^ 2 / μy) * μx ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hμy_pos]; nlinarith only [hμx_pos, hκ2_le, h32]
    rw [mul_assoc]; nlinarith only [hα_pos, hα_le, h8]
  have hpart2 : α * ((L + L_f) / 2) * μx ≤ 9 / 2048 := by
    have h2k_μx : (2 + κ) * μx ≤ 3 * μy / 32 := by nlinarith only [h2pκ, h32, hμx_pos]
    have h1 : ((L + L_f) / 2) * μx = L_f * ((2 + κ) * μx) / 2 := by dsimp [L]; ring
    have hLLf : ((L + L_f) / 2) * μx ≤ 3 / 256 := by nlinarith only [h1, hLf, h2k_μx, hμy_Lf]
    rw [mul_assoc]; nlinarith only [hα_pos, hα_le, hLLf, (by positivity : 0 ≤ ((L + L_f) / 2) * μx)]
  have hsum : α * ((8 * κ ^ 2 / μy) + (L + L_f) / 2) * μx ≤ 1 / 8 := by
    linarith only [hpart1, hpart2]
  have hmx_term := mul_le_mul_of_nonneg_right
    (show -(μx / 4) + α * ((8 * κ ^ 2 / μy) + (L + L_f) / 2) * μx ^ 2 ≤ -(μx / 8) by
      nlinarith only [hsum, hμx_pos]) (sq_nonneg ‖mx‖)
  have hd_expand : α * (-(3 * μy * ν / 8) * dualSuboptGap J x y - μy / 4 * ‖gy x y‖ ^ 2 -
        μy / 8 * ‖my‖ ^ 2 + μy / 2 * ‖gy x y - my‖ ^ 2 +
        (8 * κ ^ 2 / μy + (L + L_f) / 2) * μx ^ 2 * ‖mx‖ ^ 2) =
      -(α * (3 * μy * ν / 8)) * dualSuboptGap J x y + (-(α * (μy / 4)) * ‖gy x y‖ ^ 2) -
        (α * μy / 8) * ‖my‖ ^ 2 + (α * μy / 2) * ‖gy x y - my‖ ^ 2 +
        (α * ((8 * κ ^ 2 / μy) + (L + L_f) / 2) * μx ^ 2) * ‖mx‖ ^ 2 := by ring
  rw [hd_expand] at hd_mul
  linarith only [hp_step, hd_mul, hgap_term, hgy_term, hmx_term]

/-- **Combined two-time-scale primal-dual potential step** (unconditional in `κ = L_f / ν`): with
`α = (1 + 12 * κ²) * (μx / μy)`, `0 < μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν))`, and
`0 < μx ≤ μy / (32 * (1 + κ²))`, `envelopeGap J x + α * dualSuboptGap J x y` decreases by
`(μx / 4) * (‖gx x y‖² + ‖gy x y‖²)` plus step-direction dissipation up to estimation errors. -/
theorem primalDualPotential_step_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx μy : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * (1 + conditionNumber L_f ν ^ 2)))
    (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) (my : LocalVec d₂) :
    let α : ℝ := (1 + 12 * conditionNumber L_f ν ^ 2) * (μx / μy)
    (envelopeGap J (x - μx • mx) + α * dualSuboptGap J (x - μx • mx) (y + μy • my)) -
        (envelopeGap J x + α * dualSuboptGap J x y) ≤
      -(μx / 4) * (‖gx x y‖ ^ 2 + ‖gy x y‖ ^ 2) - (μx / 8) * ‖mx‖ ^ 2 - (α * μy / 8) * ‖my‖ ^ 2 +
        μx * ‖gx x y - mx‖ ^ 2 + (α * μy / 2) * ‖gy x y - my‖ ^ 2 := by
  dsimp only; set κ : ℝ := conditionNumber L_f ν
  have hκ2_nn : 0 ≤ κ ^ 2 := sq_nonneg κ; have h1mκ_sq : 0 ≤ (1 - κ) ^ 2 := sq_nonneg (1 - κ)
  have hα_μy : ((1 + 12 * κ ^ 2) * (μx / μy)) * μy = (1 + 12 * κ ^ 2) * μx := by
    field_simp [hμy_pos.ne']
  have h32 := (le_div_iff₀' (by positivity : 0 < 32 * (1 + κ ^ 2))).1 hμx_le
  have hα_le : (1 + 12 * κ ^ 2) * (μx / μy) ≤ 3 / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hμy_pos]; nlinarith only [hμx_pos, hκ2_nn, h32]
  exact primalDualPotential_step_core hCost hLf hlip_x hlip_y hμx_pos hμy_pos hμy_le
    (by positivity) (by linarith only) (by nlinarith only [h1mκ_sq]) (by nlinarith only [h1mκ_sq])
    hμx_le (by positivity) hα_le (by rw [hα_μy]; nlinarith only [hκ2_nn, hμx_pos])
    (by rw [hα_μy]; linarith only [hμx_pos]) x y mx my

/-- **Two-time-scale primal-dual potential step under `ν ≤ L_f`** (`κ ≥ 1`): specializes the
Lyapunov weight to `α = 12 * κ² * (μx / μy)` under `0 < μx ≤ μy / (32 * κ²)`. -/
theorem primalDualPotential_step_le_of_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx μy : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f) (hνLf : ν ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (x : LocalVec d₁) (y : LocalVec d₂) (mx : LocalVec d₁) (my : LocalVec d₂) :
    let α : ℝ := 12 * conditionNumber L_f ν ^ 2 * (μx / μy)
    (envelopeGap J (x - μx • mx) + α * dualSuboptGap J (x - μx • mx) (y + μy • my)) -
        (envelopeGap J x + α * dualSuboptGap J x y) ≤
      -(μx / 4) * (‖gx x y‖ ^ 2 + ‖gy x y‖ ^ 2) - (μx / 8) * ‖mx‖ ^ 2 - (α * μy / 8) * ‖my‖ ^ 2 +
        μx * ‖gx x y - mx‖ ^ 2 + (α * μy / 2) * ‖gy x y - my‖ ^ 2 := by
  dsimp only; set κ : ℝ := conditionNumber L_f ν
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  have hκ1 : 1 ≤ κ := by dsimp [κ]; rw [conditionNumber_def, one_le_div hν]; exact hνLf
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith only [hκ1]
  have hα_μy : (12 * κ ^ 2 * (μx / μy)) * μy = 12 * κ ^ 2 * μx := by field_simp [hμy_pos.ne']
  have h32 := (le_div_iff₀' (by positivity : 0 < 32 * κ ^ 2)).1 hμx_le
  have hα_le : 12 * κ ^ 2 * (μx / μy) ≤ 3 / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hμy_pos]; nlinarith only [h32]
  exact primalDualPotential_step_core hCost hLf hlip_x hlip_y hμx_pos hμy_pos hμy_le
    (by positivity) le_rfl (by nlinarith only [hκ1]) (by nlinarith only [hκ1]) hμx_le
    (by positivity) hα_le (by rw [hα_μy]; nlinarith only [hκ2, hμx_pos]) (by rw [hα_μy]) x y mx my

/-- **`T`-step telescoped primal-dual trajectory bound**: summing `primalDualPotential_step_le`
over `Finset.range T` bounds cumulative squared gradient norms and step-direction norms. -/
theorem sum_grad_sq_le_of_primalDual_trajectory {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx μy : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * (1 + conditionNumber L_f ν ^ 2)))
    {xSeq : ℕ → LocalVec d₁} {ySeq : ℕ → LocalVec d₂}
    {mxSeq : ℕ → LocalVec d₁} {mySeq : ℕ → LocalVec d₂} {T : ℕ}
    (hx_step : ∀ i < T, xSeq (i + 1) = xSeq i - μx • mxSeq i)
    (hy_step : ∀ i < T, ySeq (i + 1) = ySeq i + μy • mySeq i) :
    let α : ℝ := (1 + 12 * conditionNumber L_f ν ^ 2) * (μx / μy)
    (μx / 4) * ∑ i ∈ Finset.range T, (‖gx (xSeq i) (ySeq i)‖ ^ 2 + ‖gy (xSeq i) (ySeq i)‖ ^ 2) +
        (μx / 8) * ∑ i ∈ Finset.range T, ‖mxSeq i‖ ^ 2 +
        (α * μy / 8) * ∑ i ∈ Finset.range T, ‖mySeq i‖ ^ 2 ≤
      envelopeGap J (xSeq 0) + α * dualSuboptGap J (xSeq 0) (ySeq 0) +
        μx * ∑ i ∈ Finset.range T, ‖gx (xSeq i) (ySeq i) - mxSeq i‖ ^ 2 +
        (α * μy / 2) * ∑ i ∈ Finset.range T, ‖gy (xSeq i) (ySeq i) - mySeq i‖ ^ 2 := by
  dsimp only; set α : ℝ := (1 + 12 * conditionNumber L_f ν ^ 2) * (μx / μy)
  let Φ : ℕ → ℝ := fun i ↦ envelopeGap J (xSeq i) + α * dualSuboptGap J (xSeq i) (ySeq i)
  let G : ℕ → ℝ := fun i ↦ ‖gx (xSeq i) (ySeq i)‖ ^ 2 + ‖gy (xSeq i) (ySeq i)‖ ^ 2
  have hΦT_nn : 0 ≤ Φ T := add_nonneg (envelopeGap_nonneg hCost (xSeq T))
    (mul_nonneg (by positivity) (dualSuboptGap_nonneg hCost (xSeq T) (ySeq T)))
  have hpt : ∀ i ∈ Finset.range T, Φ (i + 1) - Φ i ≤ -(μx / 4) * G i - (μx / 8) * ‖mxSeq i‖ ^ 2 -
      (α * μy / 8) * ‖mySeq i‖ ^ 2 + μx * ‖gx (xSeq i) (ySeq i) - mxSeq i‖ ^ 2 +
      (α * μy / 2) * ‖gy (xSeq i) (ySeq i) - mySeq i‖ ^ 2 := fun i hi ↦ by
    have hiT : i < T := Finset.mem_range.1 hi
    dsimp only [Φ, G]; rw [hx_step i hiT, hy_step i hiT]
    exact primalDualPotential_step_le hCost hLf hlip_x hlip_y hμx_pos hμy_pos hμy_le hμx_le
      (xSeq i) (ySeq i) (mxSeq i) (mySeq i)
  have hsum := Finset.sum_le_sum hpt; rw [Finset.sum_range_sub Φ T] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  dsimp only [Φ] at hsum hΦT_nn; change (μx / 4) * ∑ i ∈ Finset.range T, G i + _ + _ ≤ _
  linarith only [hsum, hΦT_nn]

/-! ### 5. Contraction Telescoping, Geometric Transition & GRACE Sum Bounds -/

/-- **Finite-horizon linear contraction telescoping**: if `u (i + 1) ≤ (1 - γ) * u i + r i` for all
`i < T` with `0 < γ` and `0 ≤ u T`, bounds `∑ u i` by `u 0 / γ + (1 / γ) * ∑ r i`. -/
theorem sum_contraction_le {γ : ℝ} (hγ : 0 < γ) {u r : ℕ → ℝ} {T : ℕ}
    (huT : 0 ≤ u T) (hstep : ∀ i < T, u (i + 1) ≤ (1 - γ) * u i + r i) :
    ∑ i ∈ Finset.range T, u i ≤ u 0 / γ + (1 / γ) * ∑ i ∈ Finset.range T, r i := by
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range T) ↦
    show (u (i + 1) - u i) + γ * u i ≤ r i by linarith [hstep i (Finset.mem_range.1 hi)]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub u T, ← Finset.mul_sum] at hsum
  have hrhs : γ * (u 0 / γ + (1 / γ) * ∑ i ∈ Finset.range T, r i) =
      u 0 + ∑ i ∈ Finset.range T, r i := by field_simp [hγ.ne']
  exact le_of_mul_le_mul_left (by linarith only [hsum, huT, hrhs]) hγ

/-- **Sharpened `Finset.range (T - 1)` contraction telescoping**: when `0 < γ ≤ 1`, `0 ≤ u 0`, and
`0 ≤ u (T - 1)`, `∑ i ∈ Finset.range T, u i` depends on perturbations only up to `T - 1`. -/
theorem sum_contraction_range_pred_le {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) {u r : ℕ → ℝ}
    {T : ℕ} (hu0 : 0 ≤ u 0) (hu_pred : 0 ≤ u (T - 1))
    (hstep : ∀ i < T - 1, u (i + 1) ≤ (1 - γ) * u i + r i) :
    ∑ i ∈ Finset.range T, u i ≤ u 0 / γ + (1 / γ) * ∑ i ∈ Finset.range (T - 1), r i := by
  cases T with
  | zero => simp [div_nonneg hu0 hγ_pos.le]
  | succ m =>
    simp only [Nat.add_sub_cancel] at hu_pred hstep ⊢
    have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) ↦
      show (u (i + 1) - u i) + γ * u i ≤ r i by linarith [hstep i (Finset.mem_range.1 hi)]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub u m, ← Finset.mul_sum] at hsum
    have htot : γ * ∑ i ∈ Finset.range (m + 1), u i ≤ u 0 + ∑ i ∈ Finset.range m, r i := by
      rw [Finset.sum_range_succ, mul_add]; nlinarith only [hsum, hγ_le, hu_pred]
    have hrhs : γ * (u 0 / γ + (1 / γ) * ∑ i ∈ Finset.range m, r i) =
        u 0 + ∑ i ∈ Finset.range m, r i := by field_simp [hγ_pos.ne']
    exact le_of_mul_le_mul_left (by linarith only [htot, hrhs]) hγ_pos

/-- **Shifted-index contraction telescoping**: when `0 < γ ≤ 1` and `0 ≤ u T`,
`∑ i ∈ Finset.range T, u (i + 1) ≤ (1 - γ) / γ * u 0 + (1 / γ) * ∑ i ∈ Finset.range T, r i`. -/
theorem sum_contraction_succ_le {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) {u r : ℕ → ℝ} {T : ℕ}
    (huT : 0 ≤ u T) (hstep : ∀ i < T, u (i + 1) ≤ (1 - γ) * u i + r i) :
    ∑ i ∈ Finset.range T, u (i + 1) ≤ (1 - γ) / γ * u 0 + (1 / γ) * ∑ i ∈ Finset.range T, r i := by
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range T) ↦
    show (u (i + 1) - u i) + γ * u i ≤ r i by linarith [hstep i (Finset.mem_range.1 hi)]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub u T, ← Finset.mul_sum] at hsum
  have hsub := Finset.sum_range_sub u T; rw [Finset.sum_sub_distrib] at hsub
  have htot : γ * ∑ i ∈ Finset.range T, u (i + 1) ≤ (1 - γ) * u 0 + ∑ i ∈ Finset.range T, r i := by
    nlinarith only [hγ_pos, hsum, hsub, mul_nonneg (sub_nonneg.2 hγ_le) huT]
  have hrhs : γ * ((1 - γ) / γ * u 0 + (1 / γ) * ∑ i ∈ Finset.range T, r i) =
      (1 - γ) * u 0 + ∑ i ∈ Finset.range T, r i := by field_simp [hγ_pos.ne']
  exact le_of_mul_le_mul_left (by linarith only [htot, hrhs]) hγ_pos

/-- **Young contraction inequality for `ρ`-contractive transitions**: for `0 ≤ ρ < 1` and
`‖w‖ ≤ ρ * ‖u‖`, `‖w + v‖ ^ 2 ≤ ((1 + ρ) / 2) * ‖u‖ ^ 2 + (2 / (1 - ρ)) * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_of_norm_le_mul {E : Type*} [SeminormedAddCommGroup E]
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) {u w v : E} (hw : ‖w‖ ≤ ρ * ‖u‖) :
    ‖w + v‖ ^ 2 ≤ ((1 + ρ) / 2) * ‖u‖ ^ 2 + (2 / (1 - ρ)) * ‖v‖ ^ 2 := by
  set a : ℝ := ‖u‖; set b : ℝ := ‖v‖; have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ_lt
  have hsq : ‖w + v‖ ^ 2 ≤ (ρ * a + b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le w v).trans (add_le_add hw le_rfl)) 2
  have hsos : 2 * (1 - ρ) * (ρ * a + b) ^ 2 ≤ (1 - ρ ^ 2) * a ^ 2 + 4 * b ^ 2 := by
    have hid : ((1 - ρ ^ 2) * a ^ 2 + 4 * b ^ 2) - 2 * (1 - ρ) * (ρ * a + b) ^ 2 =
        ((1 - ρ) * a - 2 * ρ * b) ^ 2 + 2 * ρ * (1 - ρ) ^ 2 * a ^ 2 +
          2 * (1 - ρ) * (1 + 2 * ρ) * b ^ 2 := by ring
    linarith only [hid, (by positivity : 0 ≤ ((1 - ρ) * a - 2 * ρ * b) ^ 2 +
      2 * ρ * (1 - ρ) ^ 2 * a ^ 2 + 2 * (1 - ρ) * (1 + 2 * ρ) * b ^ 2)]
  have hrhs : 2 * (1 - ρ) * (((1 + ρ) / 2) * a ^ 2 + (2 / (1 - ρ)) * b ^ 2) =
      (1 - ρ ^ 2) * a ^ 2 + 4 * b ^ 2 := by field_simp [h1mρ.ne']; ring
  exact le_of_mul_le_mul_left (by nlinarith only [h1mρ, hsq, hsos, hrhs]) (mul_pos two_pos h1mρ)

/-- **Matrix-action Young contraction inequality**: if `‖T_mat‖ ≤ ρ` with `0 ≤ ρ < 1`, then
`‖matAct T_mat u + v‖ ^ 2 ≤ ((1 + ρ) / 2) * ‖u‖ ^ 2 + (2 / (1 - ρ)) * ‖v‖ ^ 2`. -/
theorem norm_matAct_add_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T_mat : Matrix ι ι ℝ)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hT : ‖T_mat‖ ≤ ρ) (u v : EuclideanSpace ℝ ι) :
    ‖matAct T_mat u + v‖ ^ 2 ≤ ((1 + ρ) / 2) * ‖u‖ ^ 2 + (2 / (1 - ρ)) * ‖v‖ ^ 2 :=
  norm_add_sq_le_of_norm_le_mul hρ_nn hρ_lt
    ((norm_matAct_le T_mat u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg u)))

/-- **Telescoped geometric Young contraction bound**: for `ρ < 1` and `0 ≤ u T`, bounds `∑ u i`
by `(2 / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ w i`. -/
theorem sum_geom_contraction_le {ρ : ℝ} (hρ_lt : ρ < 1) {u w : ℕ → ℝ} {T : ℕ} (huT : 0 ≤ u T)
    (hstep : ∀ i < T, u (i + 1) ≤ ((1 + ρ) / 2) * u i + (2 / (1 - ρ)) * w i) :
    ∑ i ∈ Finset.range T, u i ≤
      (2 / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ i ∈ Finset.range T, w i := by
  have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ_lt
  have htel := sum_contraction_le (r := fun i ↦ (2 / (1 - ρ)) * w i) (half_pos h1mρ) huT
    fun i hi ↦ by linarith [hstep i hi]
  rw [← Finset.mul_sum] at htel
  have hrhs : u 0 / ((1 - ρ) / 2) + (1 / ((1 - ρ) / 2)) * ((2 / (1 - ρ)) *
      ∑ i ∈ Finset.range T, w i) =
      (2 / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ i ∈ Finset.range T, w i := by
    field_simp [h1mρ.ne']; ring
  linarith only [htel, hrhs]

/-- **Shifted-index telescoped geometric Young contraction bound**: for `0 ≤ ρ < 1` and `0 ≤ u T`,
bounds `∑ u (i + 1)` by `((1 + ρ) / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ w i`. -/
theorem sum_geom_contraction_succ_le {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) {u w : ℕ → ℝ} {T : ℕ}
    (huT : 0 ≤ u T) (hstep : ∀ i < T, u (i + 1) ≤ ((1 + ρ) / 2) * u i + (2 / (1 - ρ)) * w i) :
    ∑ i ∈ Finset.range T, u (i + 1) ≤
      ((1 + ρ) / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ i ∈ Finset.range T, w i := by
  have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ_lt
  have htel := sum_contraction_succ_le (r := fun i ↦ (2 / (1 - ρ)) * w i) (half_pos h1mρ)
    (by linarith) huT fun i hi ↦ by linarith [hstep i hi]
  rw [← Finset.mul_sum] at htel
  have hrhs : (1 - (1 - ρ) / 2) / ((1 - ρ) / 2) * u 0 +
      (1 / ((1 - ρ) / 2)) * ((2 / (1 - ρ)) * ∑ i ∈ Finset.range T, w i) =
      ((1 + ρ) / (1 - ρ)) * u 0 + (4 / (1 - ρ) ^ 2) * ∑ i ∈ Finset.range T, w i := by
    field_simp [h1mρ.ne']; ring
  linarith only [htel, hrhs]

private lemma sum_barBeta_contraction_le {T : ℕ} {p β vLarge vGrad cDiff : ℝ} {u ΔXY : ℕ → ℝ}
    (hbar : 0 < barBeta p β) (huT : 0 ≤ u T)
    (hstep : ∀ i < T, u (i + 1) ≤ (1 - barBeta p β) * u i + p * vLarge +
      (1 - p) * (2 * β ^ 2 * vGrad + 2 * (1 - β) ^ 2 * cDiff * ΔXY i)) :
    ∑ i ∈ Finset.range T, u i ≤
      u 0 / barBeta p β + ((T : ℝ) / barBeta p β) * (p * vLarge + 2 * (1 - p) * β ^ 2 * vGrad) +
        (2 * (1 - p) * (1 - β) ^ 2 * cDiff / barBeta p β) * ∑ i ∈ Finset.range T, ΔXY i := by
  let c₀ : ℝ := p * vLarge + 2 * (1 - p) * β ^ 2 * vGrad
  let c₁ : ℝ := 2 * (1 - p) * (1 - β) ^ 2 * cDiff
  have htel := sum_contraction_le (r := fun i ↦ c₀ + c₁ * ΔXY i) hbar huT
    fun i hi ↦ by dsimp only [c₀, c₁]; linarith [hstep i hi]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at htel
  have hrhs : u 0 / barBeta p β +
      (1 / barBeta p β) * ((T : ℝ) * c₀ + c₁ * ∑ i ∈ Finset.range T, ΔXY i) =
      u 0 / barBeta p β + ((T : ℝ) / barBeta p β) * c₀ +
        (c₁ / barBeta p β) * ∑ i ∈ Finset.range T, ΔXY i := by field_simp [hbar.ne']; ring
  linarith only [htel, hrhs]

/-- **`T`-step telescoped centroid GRACE error sum bound**: telescopes the one-step centroid
contraction recurrence produced by `integral_norm_centroid_damaGraceStep_sub_sq_le`. -/
theorem sum_grace_centroid_error_le {K B b T : ℕ} {p β onlineVarTerm σ L_f : ℝ}
    {sBar ΔXY : ℕ → ℝ} (hbar : 0 < barBeta p β) (hsT : 0 ≤ sBar T)
    (hstep : ∀ i < T, sBar (i + 1) ≤ (1 - barBeta p β) * sBar i +
      p * (onlineVarTerm / ((K : ℝ) * (B : ℝ))) + (1 - p) *
        (2 * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) * ΔXY i)) :
    ∑ i ∈ Finset.range T, sBar i ≤ sBar 0 / barBeta p β +
      ((T : ℝ) / barBeta p β) * (p * (onlineVarTerm / ((K : ℝ) * (B : ℝ))) +
        2 * (1 - p) * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ)))) +
      (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) / barBeta p β) *
        ∑ i ∈ Finset.range T, ΔXY i :=
  sum_barBeta_contraction_le hbar hsT hstep

/-- **`T`-step telescoped network-averaged per-agent GRACE error sum bound**: telescopes the
one-step recurrence produced by `integral_norm_damaGraceStep_sub_sq_le` over `Finset.range T`. -/
theorem sum_grace_agent_error_le {B b T : ℕ} {p β onlineVarTerm σ L_f : ℝ}
    {S ΔXY : ℕ → ℝ} (hbar : 0 < barBeta p β) (hST : 0 ≤ S T)
    (hstep : ∀ i < T, S (i + 1) ≤ (1 - barBeta p β) * S i + p * (onlineVarTerm / (B : ℝ)) +
      (1 - p) * (2 * β ^ 2 * (σ ^ 2 / (b : ℝ)) + 2 * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) * ΔXY i)) :
    ∑ i ∈ Finset.range T, S i ≤ S 0 / barBeta p β + ((T : ℝ) / barBeta p β) *
      (p * (onlineVarTerm / (B : ℝ)) + 2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
      (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) / barBeta p β) *
        ∑ i ∈ Finset.range T, ΔXY i :=
  sum_barBeta_contraction_le hbar hST hstep

/-- **`T`-step telescoped GRACE estimator increment sum bound**: combines the one-step increment
bound from `integral_norm_damaGraceStep_sub_prev_sq_le` with `sum_grace_agent_error_le` and
`betaPrime_le_two_mul_barBeta` (`2 * betaPrime p β / barBeta p β ≤ 4`). -/
theorem sum_grace_increment_le {B b T : ℕ} {p β onlineVarTerm σ L_f : ℝ} {S D ΔXY : ℕ → ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hbar : 0 < barBeta p β) (hST : 0 ≤ S T) (hOnline : 0 ≤ onlineVarTerm)
    (hΔXY : ∀ i < T, 0 ≤ ΔXY i)
    (hS_step : ∀ i < T, S (i + 1) ≤ (1 - barBeta p β) * S i + p * (onlineVarTerm / (B : ℝ)) +
      (1 - p) * (2 * β ^ 2 * (σ ^ 2 / (b : ℝ)) + 2 * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) * ΔXY i))
    (hD_step : ∀ i < T, D i ≤ 2 * betaPrime p β * S i +
      (p * (onlineVarTerm / (B : ℝ)) + 2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
      (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 * ΔXY i) :
    ∑ i ∈ Finset.range T, D i ≤ (2 * betaPrime p β / barBeta p β) * S 0 +
      5 * (T : ℝ) * (p * (onlineVarTerm / (B : ℝ)) + 2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
      (2 + 10 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 * ∑ i ∈ Finset.range T, ΔXY i := by
  set V : ℝ := p * (onlineVarTerm / (B : ℝ)) + 2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))
  set SumΔ : ℝ := ∑ i ∈ Finset.range T, ΔXY i; have hp1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have hV_nn : 0 ≤ V := add_nonneg (mul_nonneg hp.1 (div_nonneg hOnline (Nat.cast_nonneg B)))
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp1) (sq_nonneg β))
      (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg b)))
  have hβp_nn : 0 ≤ betaPrime p β := by rw [betaPrime_def]; exact add_nonneg hp.1 (sq_nonneg β)
  have h2βp_le : betaPrime p β ≤ 2 * barBeta p β := betaPrime_le_two_mul_barBeta hp hβ
  have hSumΔ_nn : 0 ≤ SumΔ := Finset.sum_nonneg fun i hi ↦ hΔXY i (Finset.mem_range.1 hi)
  have hscale : ∀ {X : ℝ}, 0 ≤ X → 2 * betaPrime p β * (X / barBeta p β) ≤ 4 * X := fun {X} hX ↦ by
    have hmul : 2 * betaPrime p β * (X / barBeta p β) ≤ (4 * barBeta p β) * (X / barBeta p β) :=
      mul_le_mul_of_nonneg_right (by linarith only [h2βp_le]) (div_nonneg hX hbar.le)
    rwa [show (4 * barBeta p β) * (X / barBeta p β) = 4 * X by field_simp [hbar.ne']] at hmul
  have hD_sum : ∑ i ∈ Finset.range T, D i ≤ 2 * betaPrime p β * ∑ i ∈ Finset.range T, S i +
      (T : ℝ) * V + (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 * SumΔ := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, SumΔ] using Finset.sum_le_sum fun i hi ↦ hD_step i (Finset.mem_range.1 hi)
  have hS_sum := mul_le_mul_of_nonneg_left
    (sum_grace_agent_error_le hbar hST hS_step) (mul_nonneg zero_le_two hβp_nn)
  have hTV := hscale (mul_nonneg (Nat.cast_nonneg T) hV_nn)
  have hW := hscale (X := 2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) * SumΔ) (by positivity)
  have hrew : 2 * betaPrime p β * (S 0 / barBeta p β + ((T : ℝ) / barBeta p β) * V +
      (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) / barBeta p β) * SumΔ) =
      (2 * betaPrime p β / barBeta p β) * S 0 +
        2 * betaPrime p β * (((T : ℝ) * V) / barBeta p β) + 2 * betaPrime p β *
          ((2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) * SumΔ) / barBeta p β) := by ring
  have hcomb : 4 * (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / (b : ℝ)) * SumΔ) +
      (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 * SumΔ =
      (2 + 10 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 * SumΔ := by ring
  linarith only [hD_sum, hS_sum, hrew, hTV, hW, hcomb]

end

end Papers.arxiv_2512_13920
