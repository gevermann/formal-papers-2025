module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_08146.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# BDF Multi-Step Mixing, Truncation Error, and Inner Contraction

Formalization in Lean under standard Lean axioms of Section 3 (`bdf_system.tex`) and Section 4.1
(`quadratic.tex`) of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods*
(`arXiv:2501.08146v1`).

## Main declarations

* `bdfMethodOfWeights`, `bdf4`, `bdfMethodOfWeights_one_eq_bdf1`–`bdfMethodOfWeights_three_eq_bdf3`:
  link from `Defs.lean`'s BDF history weights (`bdf1Weights`–`bdf4Weights`) to `LinearMultistep`.
* `isConsistentOfOrder_bdf4`, `errorConstant_five_bdf4`, `bdfTruncationError`,
  `norm_bdfTruncationError_le_of_isConsistentOfOrder`, `norm_bdfTruncationError_le_bdf1`–`bdf4`:
  order-`4` consistency of BDF4 and `O(α ^ τ)` truncation-error bounds.
* `proxGradSubstep`, `proxGradIterate`: inner proximal gradient updates approximating `proxOp`.
* `sub_sub_inner_le_of_lipschitz_grad`, `norm_grad_sub_sq_le_mul_inner_of_convexOn`,
  `norm_proxGradSubstep_sub_le`, `norm_proxGradIterate_sub_le`,
  `isApproxProxContractive_proxGradIterate`, `isInexactMultiStepPPM_proxGradIterate`:
  Baillon–Haddad co-coercivity and `(1 - 1/(βL+1))^m` inner contraction rate.
* `counterexample_proxGrad_nonconvex_f`, `counterexample_proxGrad_beta_h_vs_alpha_h`,
  `counterexample_proxGrad_init_xStar`: counterexamples verifying sharpness on
  `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

* `bdf_system.tex` (`\label{sec:implicit_discr}`, Table 1):
  `multistepMix`, `bdf1Weights`–`bdf4Weights`, `bdfTruncationError`,
  `norm_bdfTruncationError_le_of_isConsistentOfOrder`.
* `quadratic.tex` (Section 4.1):
  `proxOp`, `IsApproxProxContractive`, `isApproxProxContractive_proxGradIterate`,
  `isInexactMultiStepPPM_proxGradIterate`.

## Formalization Notes

* Section 4.1 (`quadratic.tex`, lines 34–43) on `EuclideanSpace ℝ (Fin 1)`: omits convexity of `f`
  (`counterexample_proxGrad_nonconvex_f`), writes `\mathrm{prox}_{\beta h}` and `\nabla F`
  instead of `\mathrm{prox}_{\alpha h}` and `\nabla f`
  (`counterexample_proxGrad_beta_h_vs_alpha_h`), and initializes at `x_*^{(k)}` instead of
  `\tilde{x}^{(k)}` (`counterexample_proxGrad_init_xStar`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2501_08146

/-! ### Section 3: Multi-Step Mixing, BDF Table, and Order Consistency -/
section MultistepMixing
/-- Normalized `τ`-step BDF linear multistep method induced by step scale and weights. -/
def bdfMethodOfWeights (τ : ℕ) (stepScale : ℝ) (ξ : Fin τ → ℝ) : LinearMultistep τ where
  alpha := fun i ↦ if h : i.1 < τ then -ξ ⟨i.1, h⟩ else 1
  beta := fun i ↦ if i.1 < τ then 0 else stepScale
/-- History coefficient of `bdfMethodOfWeights` at `i.castSucc`. -/
@[simp] lemma bdfMethodOfWeights_alpha_castSucc (τ : ℕ) (s : ℝ) (ξ : Fin τ → ℝ) (i : Fin τ) :
    (bdfMethodOfWeights τ s ξ).alpha i.castSucc = -ξ i := by simp [bdfMethodOfWeights]
/-- Leading coefficient of `bdfMethodOfWeights` at `Fin.last τ`. -/
@[simp] lemma bdfMethodOfWeights_alpha_last (τ : ℕ) (s : ℝ) (ξ : Fin τ → ℝ) :
    (bdfMethodOfWeights τ s ξ).alpha (Fin.last τ) = 1 := by simp [bdfMethodOfWeights]
/-- Implicit derivative weight of `bdfMethodOfWeights` vanishes on past steps. -/
@[simp] lemma bdfMethodOfWeights_beta_castSucc (τ : ℕ) (s : ℝ) (ξ : Fin τ → ℝ) (i : Fin τ) :
    (bdfMethodOfWeights τ s ξ).beta i.castSucc = 0 := by simp [bdfMethodOfWeights]
/-- Implicit derivative weight of `bdfMethodOfWeights` at the new step. -/
@[simp] lemma bdfMethodOfWeights_beta_last (τ : ℕ) (s : ℝ) (ξ : Fin τ → ℝ) :
    (bdfMethodOfWeights τ s ξ).beta (Fin.last τ) = s := by simp [bdfMethodOfWeights]
/-- Every `bdfMethodOfWeights` realization is normalized. -/
lemma isNormalized_bdfMethodOfWeights (τ : ℕ) (s : ℝ) (ξ : Fin τ → ℝ) :
    (bdfMethodOfWeights τ s ξ).IsNormalized := bdfMethodOfWeights_alpha_last τ s ξ
/-- Normalized 4-step Backward Differentiation Formula (BDF4). -/
noncomputable def bdf4 : LinearMultistep 4 := bdfMethodOfWeights 4 bdf4StepScale bdf4Weights
lemma bdf4_def : bdf4 = bdfMethodOfWeights 4 bdf4StepScale bdf4Weights := by rfl
/-- Equivalence between `bdfMethodOfWeights` for order `1` and `LinearMultistep.bdf1`. -/
lemma bdfMethodOfWeights_one_eq_bdf1 : bdfMethodOfWeights 1 bdf1StepScale bdf1Weights =
    LinearMultistep.bdf1 := by
  rw [bdf1StepScale_def, bdf1Weights_def]; ext i <;> fin_cases i <;> rfl
/-- Equivalence between `bdfMethodOfWeights` for order `2` and `LinearMultistep.bdf2`. -/
lemma bdfMethodOfWeights_two_eq_bdf2 :
    bdfMethodOfWeights 2 bdf2StepScale bdf2Weights = LinearMultistep.bdf2 := by
  rw [bdf2StepScale_def, bdf2Weights_def]
  ext i <;> fin_cases i <;> (try rfl) <;> simp only [bdfMethodOfWeights,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Nat.reduceAdd, Fin.val_zero,
    Fin.val_one, Nat.reduceLT, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num <;> (try rw [← neg_div]) <;> rfl
/-- Equivalence between `bdfMethodOfWeights` for order `3` and `LinearMultistep.bdf3`. -/
lemma bdfMethodOfWeights_three_eq_bdf3 :
    bdfMethodOfWeights 3 bdf3StepScale bdf3Weights = LinearMultistep.bdf3 := by
  rw [bdf3StepScale_def, bdf3Weights_def]
  ext i <;> fin_cases i <;> (try rfl) <;> simp only [bdfMethodOfWeights,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.reduceAdd,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceDIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> norm_num <;> (try rw [← neg_div]) <;> rfl
/-- BDF4 is normalized (`α₄ = 1`). -/
lemma isNormalized_bdf4 : bdf4.IsNormalized := isNormalized_bdfMethodOfWeights _ _ _
/-- BDF4 is consistent of order `4`. -/
theorem isConsistentOfOrder_bdf4 : bdf4.IsConsistentOfOrder 4 := fun q hq ↦ by
  rw [bdf4_def, bdf4StepScale_def, bdf4Weights_def]
  interval_cases q <;> (simp [bdfMethodOfWeights, Fin.sum_univ_five, Nat.factorial]; norm_num)
/-- Leading fifth-order error constant `C₅ = -12 / 125` of BDF4. -/
theorem errorConstant_five_bdf4 : bdf4.errorConstant 5 = -12 / 125 := by
  rw [bdf4_def, bdf4StepScale_def, bdf4Weights_def]
  simp [bdfMethodOfWeights, Fin.sum_univ_five, Nat.factorial]; norm_num
/-- Local truncation error of a weighted multi-step BDF discretization of `x' = -F(x)`. -/
noncomputable def bdfTruncationError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℕ}
    (stepScale : ℝ) (ξ : Fin τ → ℝ) (F : E → E) (x : ℝ → E) (t α : ℝ) : E :=
  α⁻¹ • (x (t + (τ : ℝ) * α) - bdfMixWindow ξ (fun i ↦ x (t + (i.1 : ℝ) * α)) +
    (α * stepScale) • F (x (t + (τ : ℝ) * α)))
lemma bdfTruncationError_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℕ}
    (stepScale : ℝ) (ξ : Fin τ → ℝ) (F : E → E) (x : ℝ → E) (t α : ℝ) :
    bdfTruncationError stepScale ξ F x t α =
      α⁻¹ • (x (t + (τ : ℝ) * α) - bdfMixWindow ξ (fun i ↦ x (t + (i.1 : ℝ) * α)) +
        (α * stepScale) • F (x (t + (τ : ℝ) * α))) := by rfl
/-- Expresses `bdfTruncationError` via `LinearMultistep.multistepDefect`. -/
theorem bdfTruncationError_eq_smul_multistepDefect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℕ} (stepScale : ℝ) (ξ : Fin τ → ℝ) (F : E → E) (x : ℝ → E) (t α : ℝ) :
    bdfTruncationError stepScale ξ F x t α =
      α⁻¹ • (bdfMethodOfWeights τ stepScale ξ).multistepDefect x (fun s ↦ -F (x s)) t α := by
  rw [bdfTruncationError, LinearMultistep.multistepDefect_apply, Fin.sum_univ_castSucc]; congr 1
  simp only [Fin.val_castSucc, bdfMethodOfWeights_alpha_castSucc, bdfMethodOfWeights_beta_castSucc,
    mul_zero, zero_smul, neg_smul, Fin.val_last, bdfMethodOfWeights_alpha_last, one_smul,
    bdfMethodOfWeights_beta_last, smul_neg, sub_neg_eq_add, bdfMixWindow_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; abel_nf
/-- Order-`τ` truncation error bound `O(α ^ τ)` for any order-`τ` consistent BDF method. -/
theorem norm_bdfTruncationError_le_of_isConsistentOfOrder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ : ℕ} (hτ : 1 ≤ τ) (stepScale : ℝ) (ξ : Fin τ → ℝ)
    (hcons : (bdfMethodOfWeights τ stepScale ξ).IsConsistentOfOrder τ) {F : E → E} {x : ℝ → E}
    (hx : ContDiff ℝ (τ + 1 : ℕ) x) (hode : ∀ s, deriv x s = -F (x s)) {t α M_bound : ℝ}
    (hα : 0 < α) (hx_bound : ∀ s ∈ Set.Icc t (t + (τ : ℝ) * α), ‖iteratedDeriv (τ + 1) x s‖ ≤
      M_bound) : ‖bdfTruncationError stepScale ξ F x t α‖ ≤ M_bound * α ^ τ * ∑ j : Fin (τ + 1),
      ((((j : ℕ) : ℝ) ^ (τ + 1) / ((τ + 1).factorial : ℝ)) *
        |(bdfMethodOfWeights τ stepScale ξ).alpha j| +
        (((j : ℕ) : ℝ) ^ τ / (τ.factorial : ℝ)) * |(bdfMethodOfWeights τ stepScale ξ).beta j|) := by
  have hfun : (fun s ↦ -F (x s)) = deriv x := funext fun s ↦ (hode s).symm
  rw [bdfTruncationError_eq_smul_multistepDefect, hfun, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hα.le)]
  have hmul := mul_le_mul_of_nonneg_left ((bdfMethodOfWeights τ stepScale
    ξ).norm_multistepDefect_le_of_isConsistentOfOrder hτ hcons hx hα.le hx_bound)
    (inv_nonneg.2 hα.le)
  have hpow : α⁻¹ * (M_bound * α ^ (τ + 1)) = M_bound * α ^ τ := by rw [pow_succ]; field_simp
  exact hmul.trans_eq (by rw [← mul_assoc, hpow])
/-- First-order `O(α)` local truncation error bound for BDF1. -/
theorem norm_bdfTruncationError_le_bdf1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x : ℝ → E} (hx : ContDiff ℝ 2 x)
    (hode : ∀ s, deriv x s = -F (x s)) {t α M_bound : ℝ} (hα : 0 < α) (hx_bound : ∀ s ∈
    Set.Icc t (t + α), ‖iteratedDeriv 2 x s‖ ≤ M_bound) : ‖bdfTruncationError bdf1StepScale
    bdf1Weights F x t α‖ ≤ M_bound * α ^ 1 * ∑ j : Fin 2, ((((j : ℕ) : ℝ) ^ 2 /
    ((2 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf1.alpha j| + (((j : ℕ) : ℝ) ^ 1 /
    ((1 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf1.beta j|) := by
  simpa [bdfMethodOfWeights_one_eq_bdf1] using norm_bdfTruncationError_le_of_isConsistentOfOrder
    (τ := 1) le_rfl bdf1StepScale bdf1Weights (bdfMethodOfWeights_one_eq_bdf1.symm ▸
    LinearMultistep.isConsistentOfOrder_bdf1) hx hode hα (by simpa using hx_bound)
/-- Second-order `O(α ^ 2)` local truncation error bound for BDF2. -/
theorem norm_bdfTruncationError_le_bdf2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x : ℝ → E} (hx : ContDiff ℝ 3 x)
    (hode : ∀ s, deriv x s = -F (x s)) {t α M_bound : ℝ} (hα : 0 < α) (hx_bound : ∀ s ∈
    Set.Icc t (t + 2 * α), ‖iteratedDeriv 3 x s‖ ≤ M_bound) : ‖bdfTruncationError bdf2StepScale
    bdf2Weights F x t α‖ ≤ M_bound * α ^ 2 * ∑ j : Fin 3, ((((j : ℕ) : ℝ) ^ 3 /
    ((3 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf2.alpha j| + (((j : ℕ) : ℝ) ^ 2 /
    ((2 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf2.beta j|) := by
  simpa [bdfMethodOfWeights_two_eq_bdf2] using norm_bdfTruncationError_le_of_isConsistentOfOrder
    (τ := 2) (by omega) bdf2StepScale bdf2Weights (bdfMethodOfWeights_two_eq_bdf2.symm ▸
    LinearMultistep.isConsistentOfOrder_bdf2) hx hode hα (by simpa using hx_bound)
/-- Third-order `O(α ^ 3)` local truncation error bound for BDF3. -/
theorem norm_bdfTruncationError_le_bdf3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x : ℝ → E} (hx : ContDiff ℝ 4 x)
    (hode : ∀ s, deriv x s = -F (x s)) {t α M_bound : ℝ} (hα : 0 < α) (hx_bound : ∀ s ∈
    Set.Icc t (t + 3 * α), ‖iteratedDeriv 4 x s‖ ≤ M_bound) : ‖bdfTruncationError bdf3StepScale
    bdf3Weights F x t α‖ ≤ M_bound * α ^ 3 * ∑ j : Fin 4, ((((j : ℕ) : ℝ) ^ 4 /
    ((4 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf3.alpha j| + (((j : ℕ) : ℝ) ^ 3 /
    ((3 : ℕ).factorial : ℝ)) * |LinearMultistep.bdf3.beta j|) := by
  simpa [bdfMethodOfWeights_three_eq_bdf3] using norm_bdfTruncationError_le_of_isConsistentOfOrder
    (τ := 3) (by omega) bdf3StepScale bdf3Weights (bdfMethodOfWeights_three_eq_bdf3.symm ▸
    LinearMultistep.isConsistentOfOrder_bdf3) hx hode hα (by simpa using hx_bound)
/-- Fourth-order `O(α ^ 4)` local truncation error bound for BDF4. -/
theorem norm_bdfTruncationError_le_bdf4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x : ℝ → E} (hx : ContDiff ℝ 5 x)
    (hode : ∀ s, deriv x s = -F (x s)) {t α M_bound : ℝ} (hα : 0 < α) (hx_bound : ∀ s ∈
    Set.Icc t (t + 4 * α), ‖iteratedDeriv 5 x s‖ ≤ M_bound) : ‖bdfTruncationError bdf4StepScale
    bdf4Weights F x t α‖ ≤ M_bound * α ^ 4 * ∑ j : Fin 5, ((((j : ℕ) : ℝ) ^ 5 /
    ((5 : ℕ).factorial : ℝ)) * |bdf4.alpha j| + (((j : ℕ) : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) *
    |bdf4.beta j|) := norm_bdfTruncationError_le_of_isConsistentOfOrder (τ := 4) (by omega)
  bdf4StepScale bdf4Weights isConsistentOfOrder_bdf4 hx hode hα (by simpa using hx_bound)
end MultistepMixing
/-! ### Section 4.1: Approximate Proximal Steps and $m$-Step Proximal Gradient Contraction -/
section ApproxProximal
/-- Gradient of `(1 / 2) * ‖L z - b‖ ^ 2` via the adjoint `Ladj`. -/
lemma hasGradientAt_half_norm_sq_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (Ladj : F →L[ℝ] E) (hadj : ∀ u v, ⟪L u, v⟫ = ⟪u, Ladj v⟫)
    (b : F) (x : E) : HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖L z - b‖ ^ 2) (Ladj (L x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasStrictFDerivAt_norm_sq (L x - b)).hasFDerivAt.comp x
    (L.hasFDerivAt.sub_const b)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
  linarith [hadj v (L x - b), real_inner_comm (L x - b) (L v), real_inner_comm (Ladj (L x - b)) v]
/-- Global convexity of `(1 / 2) * ‖L z - b‖ ^ 2`. -/
lemma convexOn_half_norm_sq_comp {E F : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (b : F) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * ‖L z - b‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩; simp only [smul_eq_mul]
  have haff : L (a • u + b₀ • v) - b = a • (L u - b) + b₀ • (L v - b) := by
    rw [map_add, map_smul, map_smul]; conv_lhs => rw [← one_smul ℝ b, ← hab, add_smul]
    module
  rw [haff]
  have htri : ‖a • (L u - b) + b₀ • (L v - b)‖ ≤ a * ‖L u - b‖ + b₀ * ‖L v - b‖ :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb₀])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [mul_nonneg ha hb₀, sq_nonneg (‖L u - b‖ - ‖L v - b‖)]
section SmoothConvexCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Right directional derivative slope limit along `H` from `HasGradientAt`. -/
lemma tendsto_slope_hasGradientAt {φ : E → ℝ} {g p : E} (hφ : HasGradientAt φ g p) (H : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (p + t • H) - φ p)) (𝓝[>] 0) (𝓝 ⟪g, H⟫) := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add p
  have hgp : HasGradientAt φ g (p + (0 : ℝ) • H) := by rwa [zero_smul, add_zero]
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, zero_add,
    zero_smul, add_zero, smul_eq_mul] using
    (hgp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
/-- First-order supporting hyperplane inequality for differentiable convex functions. -/
lemma inner_sub_le_of_convexOn_hasGradientAt {φ : E → ℝ} {gφ : E → E}
    (hconv : ConvexOn ℝ Set.univ φ) (hgrad : ∀ z, HasGradientAt φ (gφ z) z) (x y : E) :
    φ x + ⟪gφ x, y - x⟫ ≤ φ y := by
  refine le_of_tendsto (tendsto_const_nhds.add (tendsto_slope_hasGradientAt (hgrad x) (y - x))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hsec := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
  simp only [smul_eq_mul, show (1 - t) • x + t • y = x + t • (y - x) by module] at hsec
  linarith [(inv_mul_le_iff₀ ht.1).2 (by linarith : φ (x + t • (y - x)) - φ x ≤ t * (φ y - φ x))]
/-- Quadratic descent upper bound for functions with `L`-Lipschitz gradient. -/
lemma sub_sub_inner_le_of_lipschitz_grad {f : E → ℝ} {gradF : E → E} {L : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gradF z) z) (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖)
    (x y : E) : f y - f x - ⟪gradF x, y - x⟫ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  have hwc := NonsmoothOptimization.isWeaklyConcave_of_lipschitz_grad hgrad hlip
  rw [NonsmoothOptimization.isWeaklyConcave_iff, NonsmoothOptimization.isWeaklyConvex_iff] at hwc
  have hgradψ (z : E) :
      HasGradientAt (fun w ↦ (-f) w + (L / 2) * ‖w‖ ^ 2) (-gradF z + L • z) z := by
    have h1 : HasFDerivAt (-f) (InnerProductSpace.toDual ℝ E (-gradF z)) z := by
      simpa [map_neg] using (hgrad z).hasFDerivAt.neg
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact h1.add (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (L / 2)).congr_fderiv
      (by ext u; simp [InnerProductSpace.toDual_apply_apply]; ring))
  have hle := inner_sub_le_of_convexOn_hasGradientAt hwc hgradψ x y
  simp only [Pi.neg_apply, inner_add_left, inner_neg_left, real_inner_smul_left] at hle
  have hsq : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫ = ‖y - x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
  linarith [show (L / 2) * ‖y‖ ^ 2 - (L / 2) * ‖x‖ ^ 2 - L * ⟪x, y - x⟫ =
    (L / 2) * ‖y - x‖ ^ 2 by rw [← hsq]; ring]
/-- Baillon–Haddad co-coercivity inequality `‖∇f x - ∇f y‖ ^ 2 ≤ L ⟪∇f x - ∇f y, x - y⟫`. -/
theorem norm_grad_sub_sq_le_mul_inner_of_convexOn {f : E → ℝ} {gradF : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hgrad : ∀ z, HasGradientAt f (gradF z) z)
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (x y : E) :
    ‖gradF x - gradF y‖ ^ 2 ≤ L * ⟪gradF x - gradF y, x - y⟫ := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [show gradF x - gradF y = 0 by simpa using hlip x y]
  have bh_one (a b : E) : (2 * L)⁻¹ * ‖gradF b - gradF a‖ ^ 2 ≤ f b - f a - ⟪gradF a, b - a⟫ := by
    let φ : E → ℝ := fun z ↦ f z - ⟪gradF a, z⟫
    have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ by
      have hf := hconv.2 (Set.mem_univ u) (Set.mem_univ v) hs ht hst
      simp only [φ, smul_eq_mul, inner_add_right, real_inner_smul_right] at hf ⊢; linarith⟩
    have hφ_grad (z : E) : HasGradientAt φ (gradF z - gradF a) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact (hgrad z).hasFDerivAt.sub
        (ContinuousLinearMap.hasFDerivAt (InnerProductSpace.toDual ℝ E (gradF a)))
    have hmin : φ a ≤ φ (b - L⁻¹ • (gradF b - gradF a)) := by
      simpa using inner_sub_le_of_convexOn_hasGradientAt hφ_conv hφ_grad a _
    have hdesc := sub_sub_inner_le_of_lipschitz_grad hφ_grad
      (fun u v ↦ by simpa [sub_sub_sub_cancel_right] using hlip u v) b
      (b - L⁻¹ • (gradF b - gradF a))
    rw [show (b - L⁻¹ • (gradF b - gradF a)) - b = -(L⁻¹ • (gradF b - gradF a)) by abel,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow] at hdesc
    have halg : -(L⁻¹ * ‖gradF b - gradF a‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖gradF b - gradF a‖ ^ 2) =
        -(2 * L)⁻¹ * ‖gradF b - gradF a‖ ^ 2 := by field_simp; ring
    have hdiff : φ b - φ a = f b - f a - ⟪gradF a, b - a⟫ := by simp only [φ, inner_sub_right]; ring
    linarith
  have h1 := bh_one x y; have h2 := bh_one y x; rw [norm_sub_rev (gradF y) (gradF x)] at h1
  have hin : ⟪gradF x, y - x⟫ + ⟪gradF y, x - y⟫ = -⟪gradF x - gradF y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  have hsum : L⁻¹ * ‖gradF x - gradF y‖ ^ 2 ≤ ⟪gradF x - gradF y, x - y⟫ := by
    linarith [show (2 * L)⁻¹ * ‖gradF x - gradF y‖ ^ 2 + (2 * L)⁻¹ * ‖gradF x - gradF y‖ ^ 2 =
      L⁻¹ * ‖gradF x - gradF y‖ ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left hsum hL_pos.le).trans_eq'
    (by rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul])
end SmoothConvexCalculus
/-- Inner proximal gradient substep minimizing `f + h + (1 / (2β)) ‖· - xTilde‖ ^ 2`. -/
noncomputable def proxGradSubstep {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (α β : ℝ) (gradF : E → E) (h : E → EReal) (xTilde u : E) : E :=
  TauCeti.proximalMap h α.toNNReal (u - α • gradF u - (α / β) • (u - xTilde))
/-- Definitional unfolding of `proxGradSubstep`. -/
lemma proxGradSubstep_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (α β : ℝ) (gradF : E → E) (h : E → EReal) (xTilde u : E) :
    proxGradSubstep α β gradF h xTilde u =
      TauCeti.proximalMap h α.toNNReal (u - α • gradF u - (α / β) • (u - xTilde)) := by rfl
/-- Result of `m` inner proximal gradient substeps from initial point `u₀`. -/
noncomputable def proxGradIterate {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (m : ℕ) (α β : ℝ) (gradF : E → E) (h : E → EReal) (xTilde u₀ : E) : E :=
  (proxGradSubstep α β gradF h xTilde)^[m] u₀
/-- Definitional unfolding of `proxGradIterate`. -/
lemma proxGradIterate_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (m : ℕ) (α β : ℝ) (gradF : E → E) (h : E → EReal) (xTilde u₀ : E) :
    proxGradIterate m α β gradF h xTilde u₀ =
      (proxGradSubstep α β gradF h xTilde)^[m] u₀ := by rfl
/-- Sum of a finite real-valued function and a proper `EReal` function is proper. -/
lemma isProper_add_coe {E : Type*} {f : E → ℝ} {h : E → EReal}
    (hh : TauCeti.IsProper h) : TauCeti.IsProper (fun z ↦ (f z : EReal) + h z) := by
  rw [TauCeti.isProper_iff]; obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top; exact ⟨fun z hbot ↦
    (EReal.add_eq_bot_iff.1 hbot).elim (EReal.coe_ne_bot _) (hh.ne_bot z), z₀,
    EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩
/-- Convexity of the epigraph of `(f z : EReal) + h z` for convex `f` and `h`. -/
lemma convex_epigraph_add_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    {h : E → EReal} (hf : ConvexOn ℝ Set.univ f) (hh : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) + h p.1 ≤ p.2} := by
  have hiff (x : E) (r : ℝ) : (f x : EReal) + h x ≤ r ↔ h x ≤ ((r - f x : ℝ) : EReal) := by
    cases h x with
    | bot => simp
    | top => rw [EReal.coe_add_top]; simp only [top_le_iff, EReal.coe_ne_top]
    | coe v =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun hv ↦ by linarith, fun hv ↦ by linarith⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hc := hh (x := (p₁.1, p₁.2 - f p₁.1)) (y := (p₂.1, p₂.2 - f p₂.1))
    ((hiff p₁.1 p₁.2).1 hp₁) ((hiff p₂.1 p₂.2).1 hp₂) ha hb hab
  have hfc := hf.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hc hfc
  exact (hiff _ _).2 (hc.trans (EReal.coe_le_coe_iff.2 (by linarith)))
/-- Lower semicontinuity of `(f z : EReal) + h z` for continuous `f` and LSC `h`. -/
lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    {h : E → EReal} (hf : Continuous f) (hh : LowerSemicontinuous h) :
    LowerSemicontinuous (fun z ↦ (f z : EReal) + h z) := by
  intro x c hc; obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hfx_lt : ((r - f x : ℝ) : EReal) < h x := by
    dsimp only at hr; cases hx : h x with
    | bot => rw [hx, EReal.add_bot] at hr; exact absurd hr not_lt_bot
    | top => exact EReal.coe_lt_top _
    | coe v =>
      rw [hx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
      exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨δ, hδ_lt, hδ⟩ := EReal.lt_iff_exists_real_btwn.1 hfx_lt
  let ε : ℝ := (δ - (r - f x)) / 2
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds (by
    dsimp [ε]; linarith [EReal.coe_lt_coe_iff.1 hδ_lt] : f x - ε < f x)), hh x δ hδ] with z hfz hhz
  have hle_rz : (r : EReal) ≤ (f z : EReal) + (δ : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp [ε] at hfz ⊢
    linarith [EReal.coe_lt_coe_iff.1 hδ_lt]
  refine hcr.trans_le (hle_rz.trans (le_of_lt ?_))
  cases hz : h z with
  | bot => rw [hz] at hhz; exact absurd hhz not_lt_bot
  | top => rw [EReal.coe_add_top]; exact EReal.coe_lt_top _
  | coe v =>
    rw [hz] at hhz; have hhz' := EReal.coe_lt_coe_iff.1 hhz
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
private lemma sub_smul_grad_mem_subdifferential_of_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {gradF : E → E} {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) {β : ℝ}
    (hβ : 0 < β) (hgrad : ∀ z, HasGradientAt f (gradF z) z) (xTilde : E) {p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal) + h z) β.toNNReal xTilde) :
    -(gradF p + β⁻¹ • (p - xTilde)) ∈ TauCeti.subdifferential (innerₗ E) h p := by
  have hβ_coe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ.le
  have hmin (z : E) : ((f p : EReal) + h p) + ((‖xTilde - p‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤
      ((f z : EReal) + h z) + ((‖xTilde - z‖ ^ 2 / (2 * β) : ℝ) : EReal) := by
    simpa [hβ_coe, dist_eq_norm] using
      TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hβ) hp z
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have hp_top : h p ≠ ⊤ := fun hpt ↦ by
    have hz := hmin z₀; rw [hpt, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hz
    exact (EReal.add_lt_top (EReal.add_ne_top (EReal.coe_ne_top _) hz₀) (EReal.coe_ne_top _)).ne hz
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨hh_prop.ne_bot p, hp_top, fun z ↦ ?_⟩
  rcases eq_or_ne (h z) ⊤ with hzt | hzt; · exact hzt ▸ le_top
  let φ : E → ℝ := fun w ↦ f w + (1 / (2 * β)) * ‖w - xTilde‖ ^ 2
  have hφ_grad : HasGradientAt φ (gradF p + β⁻¹ • (p - xTilde)) p := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact (hgrad p).hasFDerivAt.add
      ((((hasStrictFDerivAt_norm_sq (p - xTilde)).hasFDerivAt.comp p
        ((hasFDerivAt_id p).sub_const xTilde)).const_mul (1 / (2 * β))).congr_fderiv
        (by ext u; simp; field_simp))
  have hreal_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(t⁻¹ * (φ (p + t • (z - p)) - φ p)) ≤ (h z).toReal - (h p).toReal := by
    intro t ht; have hwt := hmin (p + t • (z - p))
    have hepi : h (p + t • (z - p)) ≤
        (((1 - t) * (h p).toReal + t * (h z).toReal : ℝ) : EReal) := by
      rw [show p + t • (z - p) = (1 - t) • p + t • z by module]
      exact hh_conv (x := (p, (h p).toReal)) (y := (z, (h z).toReal))
        (EReal.le_coe_toReal hp_top) (EReal.le_coe_toReal hzt)
        (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    have htop_wt : h (p + t • (z - p)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hepi
    have hepi_real : (h (p + t • (z - p))).toReal ≤ (1 - t) * (h p).toReal + t * (h z).toReal := by
      rwa [← EReal.coe_toReal htop_wt (hh_prop.ne_bot _), EReal.coe_le_coe_iff] at hepi
    rw [← EReal.coe_toReal hp_top (hh_prop.ne_bot p), ← EReal.coe_toReal htop_wt (hh_prop.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hwt
    have hdiv (w : E) : 1 / (2 * β) * ‖w - xTilde‖ ^ 2 = ‖xTilde - w‖ ^ 2 / (2 * β) := by
      rw [norm_sub_rev]; ring
    have hwt' : φ p + (h p).toReal ≤ φ (p + t • (z - p)) + (h (p + t • (z - p))).toReal := by
      simp only [φ, hdiv]; linarith
    linarith [(inv_mul_le_iff₀ ht.1).2
      (by linarith : φ p - φ (p + t • (z - p)) ≤ t * ((h z).toReal - (h p).toReal))]
  have hle_lim := le_of_tendsto (tendsto_slope_hasGradientAt hφ_grad (z - p)).neg
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hreal_bound)
  rw [← EReal.coe_toReal hp_top (hh_prop.ne_bot p), ← EReal.coe_toReal hzt (hh_prop.ne_bot z),
    ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm, inner_neg_left]
  linarith
private lemma proxGradSubstep_fixed_of_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {gradF : E → E} {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgrad : ∀ z, HasGradientAt f (gradF z) z) (xTilde : E)
    {p : E} (hp : p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal) + h z) β.toNNReal
      xTilde) : proxGradSubstep α β gradF h xTilde p = p := by
  have hα_pos : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hh_prop hh_conv hh_lsc
    hα_pos).2 ?_).symm
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hh_prop hh_conv hα_pos,
    Real.coe_toNNReal α hα.le]
  convert sub_smul_grad_mem_subdifferential_of_minimizer hh_prop hh_conv hβ hgrad xTilde hp using 2
  rw [div_eq_mul_inv, mul_smul, show p - α • gradF p - α • β⁻¹ • (p - xTilde) - p =
    -(α • (gradF p + β⁻¹ • (p - xTilde))) by module, smul_neg, inv_smul_smul₀ hα.ne']
/-- Single-substep contraction factor `1 - 1 / (β * L + 1)` toward exact composite `prox`. -/
theorem norm_proxGradSubstep_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gradF : E → E} {h : E → EReal} (hf_conv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ z, HasGradientAt f (gradF z) z) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h) {β : ℝ}
    (hβ : 0 < β) (xTilde u : E) : let α := β / (β * L + 1)
    let xStar := TauCeti.proximalMap (fun z ↦ (f z : EReal) + h z) β.toNNReal xTilde
    ‖proxGradSubstep α β gradF h xTilde u - xStar‖ ≤ (1 - 1 / (β * L + 1)) * ‖u - xStar‖ := by
  intro α xStar; have hα : 0 < α := div_pos hβ (by positivity)
  have hfix := proxGradSubstep_fixed_of_minimizer hh_prop hh_conv hh_lsc hα hβ hgrad xTilde
    (TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_add_coe hh_prop)
      (convex_epigraph_add_coe hf_conv hh_conv) (lowerSemicontinuous_add_coe
        (continuous_iff_continuousAt.2 fun z ↦ (hgrad z).differentiableAt.continuousAt) hh_lsc)
      (Real.toNNReal_pos.2 hβ) xTilde)
  have hnonexp := (TauCeti.lipschitzWith_proximalMap hh_prop hh_conv hh_lsc
    (Real.toNNReal_pos.2 hα)).dist_le_mul (u - α • gradF u - (α / β) • (u - xTilde))
    (xStar - α • gradF xStar - (α / β) • (xStar - xTilde))
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
  have hstep_le := (le_of_eq_of_le (congrArg (‖proxGradSubstep α β gradF h xTilde u - ·‖)
      hfix.symm) hnonexp).trans_eq (by congr 1; simp only [sub_smul, smul_sub, one_smul]; abel :
      ‖(u - α • gradF u - (α / β) • (u - xTilde)) -
        (xStar - α • gradF xStar - (α / β) • (xStar - xTilde))‖ =
      ‖(1 - α / β) • (u - xStar) - α • (gradF u - gradF xStar)‖)
  refine hstep_le.trans ?_; let d := u - xStar; let g := gradF u - gradF xStar
  have h1αβ : 1 - α / β = α * L := by dsimp [α]; field_simp; ring
  have h1_val : 1 - α / β = 1 - 1 / (β * L + 1) := by dsimp [α]; field_simp
  have h1_nn : 0 ≤ 1 - 1 / (β * L + 1) := by rw [← h1_val, h1αβ]; positivity
  have hbh := norm_grad_sub_sq_le_mul_inner_of_convexOn hf_conv hgrad hlip hL u xStar
  have hsq : ‖(1 - α / β) • d - α • g‖ ^ 2 ≤ ((1 - 1 / (β * L + 1)) * ‖d‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (h1_val ▸ h1_nn),
      Real.norm_of_nonneg hα.le, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      ← h1_val, real_inner_comm g d]
    have h2 : 2 * ((1 - α / β) * (α * ⟪g, d⟫)) = 2 * α ^ 2 * (L * ⟪g, d⟫) := by
      rw [h1αβ]; ring
    nlinarith [sq_nonneg α, sq_nonneg ‖g‖]
  exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg h1_nn (norm_nonneg d))).2
/-- Contraction rate `(1 - 1 / (β * L + 1)) ^ m` after `m` inner proximal gradient steps. -/
theorem norm_proxGradIterate_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gradF : E → E} {h : E → EReal} (hf_conv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ z, HasGradientAt f (gradF z) z) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h) {β : ℝ}
    (hβ : 0 < β) (xTilde u₀ : E) (m : ℕ) : let α := β / (β * L + 1)
    let xStar := TauCeti.proximalMap (fun z ↦ (f z : EReal) + h z) β.toNNReal xTilde
    ‖proxGradIterate m α β gradF h xTilde u₀ - xStar‖ ≤
      (1 - 1 / (β * L + 1)) ^ m * ‖u₀ - xStar‖ := by
  intro α xStar; have hfac_nn : 0 ≤ 1 - 1 / (β * L + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith [mul_nonneg hβ.le hL]
  induction m with
  | zero => simp [proxGradIterate]
  | succ m ih =>
    rw [proxGradIterate, Function.iterate_succ_apply']
    exact (norm_proxGradSubstep_sub_le hf_conv hgrad hL hlip hh_prop hh_conv hh_lsc hβ xTilde
      ((proxGradSubstep α β gradF h xTilde)^[m] u₀)).trans
      ((mul_le_mul_of_nonneg_left ih hfac_nn).trans_eq (by rw [pow_succ', mul_assoc]))
/-- `m` inner proximal gradient steps initialized at `xTilde` satisfy `γ`-contractivity. -/
theorem isApproxProxContractive_proxGradIterate {n : ℕ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L β : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hgrad : ∀ z, HasGradientAt f (gradF z) z) (hL : 0 ≤ L)
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) (hh_conv : ConvexOn ℝ Set.univ h)
    (hβ : 0 < β) (xTilde : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    IsApproxProxContractive (fun z ↦ f z + h z) β ((1 - 1 / (β * L + 1)) ^ m) xTilde
      (proxGradIterate m (β / (β * L + 1)) β gradF (fun z ↦ (h z : EReal)) xTilde xTilde) := by
  rw [isApproxProxContractive_iff, proxOp_def]
  simpa [EReal.coe_add] using
    norm_proxGradIterate_sub_le hf_conv hgrad hL hlip (TauCeti.isProper_coe h)
      (fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
        have hc := hh_conv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
        simp only [smul_eq_mul] at hc; nlinarith)
      (continuous_coe_real_ereal.comp
        hh_conv.locallyLipschitz.continuous).lowerSemicontinuous hβ xTilde xTilde m
/-- Multi-step sequence generated by `m` inner proximal gradient substeps satisfies
`IsInexactMultiStepPPM` with `γ = (1 - 1 / (β * L + 1)) ^ m`. -/
theorem isInexactMultiStepPPM_proxGradIterate {n τ : ℕ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L β : ℝ} {ξ : Fin τ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hgrad : ∀ z, HasGradientAt f (gradF z) z) (hL : 0 ≤ L)
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) (hh_conv : ConvexOn ℝ Set.univ h)
    (hβ : 0 < β) (m : ℕ) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, τ - 1 ≤ k → x (k + 1) = proxGradIterate m (β / (β * L + 1)) β gradF
      (fun z ↦ (h z : EReal)) (multistepMix ξ x k) (multistepMix ξ x k)) :
    IsInexactMultiStepPPM (fun z ↦ f z + h z) β ((1 - 1 / (β * L + 1)) ^ m) ξ x := by
  rw [isInexactMultiStepPPM_iff]
  exact fun k hk ↦ hx k hk ▸ isApproxProxContractive_proxGradIterate hf_conv hgrad hL hlip hh_conv
    hβ (multistepMix ξ x k) m
section Section41Counterexamples
private lemma eq_vec1 (z : EuclideanSpace ℝ (Fin 1)) : z = vec1 (z 0) := by
  ext i; fin_cases i; simp [vec1_apply]
private lemma hasGradientAt_quad1 (c k : ℝ) (hk : k = 2 * c) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * (z 0) ^ 2) (vec1 (k * x 0)) x := by
  subst hk; rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * (z 0) ^ 2) = fun z ↦ c * ‖z‖ ^ 2 by
    ext z; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one], hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).congr_fderiv ?_
  ext u; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]; ring
private lemma convexOn_quad1 (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ c * (z 0) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h1 : (a + b) * (a * (u 0) ^ 2 + b * (v 0) ^ 2) - (a * u 0 + b * v 0) ^ 2 =
      a * b * (u 0 - v 0) ^ 2 := by ring
  rw [hab, one_mul] at h1
  nlinarith [mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0)))]
private lemma lipschitz_vec1 (k L : ℝ) (hk : |k| ≤ L) (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖vec1 (k * u 0) - vec1 (k * v 0)‖ ≤ L * ‖u - v‖ := by
  rw [vec1_sub, norm_vec1, show u - v = vec1 (u 0 - v 0) by
    ext i; fin_cases i; simp [vec1_apply], norm_vec1, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
/-- Unique global minimizer characterizes `TauCeti.proximalMap` for real objectives. -/
lemma proximalMap_eq_of_isMinOn_real {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 < β) {xTilde p : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ z, F p + ‖xTilde - p‖ ^ 2 / (2 * β) ≤ F z + ‖xTilde - z‖ ^ 2 / (2 * β))
    (huniq : ∀ z, F z + ‖xTilde - z‖ ^ 2 / (2 * β) ≤ F p + ‖xTilde - p‖ ^ 2 / (2 * β) → z = p) :
    TauCeti.proximalMap (fun z ↦ (F z : EReal)) β.toNNReal xTilde = p := by
  have hβ_pos : 0 < β.toNNReal := Real.toNNReal_pos.2 hβ
  have hβ_coe : (β.toNNReal : ℝ) = β := Real.coe_toNNReal β hβ.le
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) β.toNNReal xTilde := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ_pos,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ_pos, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hβ_coe]; exact hmin z
  have hq_le := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hβ_pos
    (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_mem⟩) p
  rw [dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    hβ_coe] at hq_le; exact huniq _ hq_le
/-- Quadratic lower-bound certificate identifying a 1D `TauCeti.proximalMap`. -/
lemma proximalMap_vec1_of_sq {F : EuclideanSpace ℝ (Fin 1) → ℝ} {β c p : ℝ} (hβ : 0 < β)
    (k : ℝ) (hk : 0 < k) (hid : ∀ t : ℝ, (F (vec1 t) + (c - t) ^ 2 / (2 * β)) -
      (F (vec1 p) + (c - p) ^ 2 / (2 * β)) ≥ k * (t - p) ^ 2) :
    TauCeti.proximalMap (fun z ↦ (F z : EReal)) β.toNNReal (vec1 c) = vec1 p := by
  refine proximalMap_eq_of_isMinOn_real hβ (fun z ↦ ?_) (fun z hz ↦ ?_)
  · rw [eq_vec1 z, vec1_sub, vec1_sub, norm_vec1, norm_vec1, sq_abs, sq_abs]
    linarith [hid (z 0), mul_nonneg hk.le (sq_nonneg (z 0 - p))]
  · rw [eq_vec1 z, vec1_sub, vec1_sub, norm_vec1, norm_vec1, sq_abs, sq_abs] at hz
    have hsq : k * (z 0 - p) ^ 2 ≤ 0 := by linarith [hid (z 0)]
    have hz0 : (z 0 - p) ^ 2 ≤ 0 := le_of_mul_le_mul_left (by nlinarith) hk
    ext i; fin_cases i; exact (by nlinarith [sq_nonneg (z 0 - p)] : z 0 = p)
private lemma proximalMap_zero_eq_self {n : ℕ} {α : ℝ} (hα : 0 < α)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (fun _ ↦ (0 : EReal)) α.toNNReal y = y := by
  refine proximalMap_eq_of_isMinOn_real (F := fun _ ↦ 0) hα
    (fun z ↦ by simp [div_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * α)]) fun z hz ↦ ?_
  simp only [zero_add, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hz
  have hzn : ‖y - z‖ ^ 2 ≤ 0 :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)).1 hz).trans_eq (zero_mul _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hzn (sq_nonneg _))))).symm
/-- Counterexample showing inner proximal gradient contraction fails if `f` is nonconvex. -/
theorem counterexample_proxGrad_nonconvex_f : ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L β : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin 1)), 0 ≤ L ∧ 0 < β ∧ (∀ z, HasGradientAt f (gradF z) z) ∧
    (∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) ∧
    ¬ IsApproxProxContractive f β ((1 - 1 / (β * L + 1)) ^ 1) xTilde
      (proxGradIterate 1 (β / (β * L + 1)) β gradF (fun _ ↦ (0 : EReal)) xTilde xTilde) := by
  refine ⟨fun z ↦ -(1 / 4 : ℝ) * (z 0) ^ 2, fun z ↦ vec1 (-(1 / 2 : ℝ) * z 0), 1 / 2, 1, vec1 1,
    by norm_num, by norm_num, fun z ↦ hasGradientAt_quad1 _ _ (by norm_num) z,
    lipschitz_vec1 (-(1 / 2)) (1 / 2) (by norm_num), ?_⟩
  have hxStar : proxOp (fun z ↦ -(1 / 4 : ℝ) * (z 0) ^ 2) 1 (vec1 1) = vec1 2 :=
    proximalMap_vec1_of_sq (by norm_num) (1 / 4) (by norm_num) fun t ↦ by simp; nlinarith
  have hiter : proxGradIterate 1 ((1 : ℝ) / ((1 : ℝ) * (1 / 2) + 1)) 1 (fun z ↦
      vec1 (-(1 / 2 : ℝ) * z 0)) (fun _ ↦ (0 : EReal)) (vec1 1) (vec1 1) = vec1 (4 / 3) := by
    rw [proxGradIterate, Function.iterate_one, proxGradSubstep,
      show (1 : ℝ) / (1 * (1 / 2) + 1) = 2 / 3 by norm_num, proximalMap_zero_eq_self (by norm_num)]
    ext i; fin_cases i; simp [vec1_apply]; norm_num
  rw [isApproxProxContractive_iff, hxStar, hiter, vec1_sub, vec1_sub, norm_vec1, norm_vec1]
  norm_num
/-- Counterexample showing `prox_{β h}` in place of `prox_{α h}` breaks inner contraction. -/
theorem counterexample_proxGrad_beta_h_vs_alpha_h : ∃ (f h : EuclideanSpace ℝ (Fin 1) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L β : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin 1)), ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ h ∧ 0 ≤ L ∧
    0 < β ∧ (∀ z, HasGradientAt f (gradF z) z) ∧ (∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) ∧
    let α := β / (β * L + 1)
    let badStep : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦
      TauCeti.proximalMap (fun z ↦ (h z : EReal)) β.toNNReal
        (u - α • gradF u - (α / β) • (u - xTilde))
    ¬ IsApproxProxContractive (fun z ↦ f z + h z) β ((1 - 1 / (β * L + 1)) ^ 2) xTilde
      ((badStep)^[2] xTilde) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ |z 0|
  refine ⟨f, h, id, 1, 1, vec1 2, convexOn_quad1 (1 / 2) (by norm_num),
    ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [h, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩,
    by norm_num, by norm_num, fun z ↦ by
      convert hasGradientAt_quad1 (1 / 2 : ℝ) 1 (by norm_num) z using 1
      ext i; fin_cases i; simp [vec1_apply], fun _ _ ↦ by simp, ?_⟩
  intro α badStep; have hα : α = 1 / 2 := by dsimp [α]; norm_num
  have hxStar : proxOp (fun z ↦ f z + h z) 1 (vec1 2) = vec1 (1 / 2) :=
    proximalMap_vec1_of_sq (by norm_num) 1 (by norm_num) fun t ↦ by
      simp only [f, h, vec1_apply, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [le_abs_self t]
  have hprox1 : TauCeti.proximalMap (fun z ↦ (h z : EReal)) (1 : ℝ).toNNReal (vec1 1) =
      vec1 0 := proximalMap_vec1_of_sq (by norm_num) (1 / 2) (by norm_num) fun t ↦ by
    simp only [h, vec1_apply, abs_zero]; nlinarith [le_abs_self t]
  have hbad_const (u : EuclideanSpace ℝ (Fin 1)) : badStep u = vec1 0 := by
    have hinp : u - α • u - (α / 1) • (u - vec1 2) = vec1 1 := by
      ext i; fin_cases i; simp [hα, vec1_apply]; ring
    dsimp [badStep]; rw [hinp, hprox1]
  rw [isApproxProxContractive_iff, hxStar, show (badStep)^[2] (vec1 2) = vec1 0 from by
    rw [Function.iterate_succ_apply', hbad_const], vec1_sub, vec1_sub, norm_vec1, norm_vec1]
  norm_num
/-- Counterexample showing initialization at `x*` instead of `xTilde` breaks `γ`-contractivity. -/
theorem counterexample_proxGrad_init_xStar : ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L β : ℝ)
    (xTilde xStarPrev : EuclideanSpace ℝ (Fin 1)), ConvexOn ℝ Set.univ f ∧ 0 ≤ L ∧ 0 < β ∧
    (∀ z, HasGradientAt f (gradF z) z) ∧ (∀ u v, ‖gradF u - gradF v‖ ≤ L * ‖u - v‖) ∧
    ¬ IsApproxProxContractive f β ((1 - 1 / (β * L + 1)) ^ 1) xTilde
      (proxGradIterate 1 (β / (β * L + 1)) β gradF (fun _ ↦ (0 : EReal)) xTilde xStarPrev) := by
  refine ⟨fun z ↦ (1 / 4 : ℝ) * (z 0) ^ 2, fun z ↦ vec1 ((1 / 2 : ℝ) * z 0), 1, 1, vec1 0,
    vec1 1, convexOn_quad1 (1 / 4) (by norm_num), by norm_num, by norm_num,
    fun z ↦ hasGradientAt_quad1 _ _ (by norm_num) z, lipschitz_vec1 (1 / 2) 1 (by norm_num), ?_⟩
  have hxStar : proxOp (fun z ↦ (1 / 4 : ℝ) * (z 0) ^ 2) 1 (vec1 0) = vec1 0 :=
    proximalMap_vec1_of_sq (by norm_num) (3 / 4) (by norm_num) fun t ↦ by simp; nlinarith
  have hiter : proxGradIterate 1 ((1 : ℝ) / ((1 : ℝ) * 1 + 1)) 1 (fun z ↦
      vec1 ((1 / 2 : ℝ) * z 0)) (fun _ ↦ (0 : EReal)) (vec1 0) (vec1 1) = vec1 (1 / 4) := by
    rw [proxGradIterate, Function.iterate_one, proxGradSubstep,
      show (1 : ℝ) / (1 * 1 + 1) = 1 / 2 by norm_num, proximalMap_zero_eq_self (by norm_num)]
    ext i; fin_cases i; simp [vec1_apply]; norm_num
  rw [isApproxProxContractive_iff, hxStar, hiter, vec1_sub, vec1_sub, norm_vec1, norm_vec1]
  norm_num
end Section41Counterexamples
end ApproxProximal

end Papers.arxiv_2501_08146
