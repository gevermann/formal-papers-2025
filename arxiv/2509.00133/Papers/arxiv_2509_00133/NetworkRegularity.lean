module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2509_00133.NetworkDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Regularity, Forward Bounds, Integral Differentiation, and Gradient Bounds

Formalizes Assumption 3.1 (`ass:reg`), `populationRisk` Lipschitz continuity
(`lem:lipschitz-forward`) without global Lipschitz loss, integral differentiation
(`hasFDerivAt_populationRisk`), Lemma B.1 (`lem:grad-bound`), single-layer `C¹` / locally
Lipschitz gradient regularity, and `networkRegularity_witness` for `arXiv:2509.00133v1`.
-/

namespace Papers.arxiv_2509_00133
public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.Frobenius NNReal ENNReal Topology

-- Bridges `Pi.normedAddCommGroup` and `fderiv`'s `ContinuousLinearMap` type.
section WeightTupleCLMInstances
private abbrev WeightFderivCLM {L : ℕ} (dims : Fin (L + 1) → ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  @ContinuousLinearMap ℝ ℝ (@Field.toSemifield ℝ _).toSemiring (@Field.toSemifield ℝ _).toSemiring
    (RingHom.id ℝ) (WeightTuple dims) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ Pi.normedAddCommGroup))))
    (@NormedAddCommGroup.toAddCommGroup _ Pi.normedAddCommGroup).toAddCommMonoid F _ _
    (@NormedSpace.toModule _ _ _ _ Pi.normedSpace) _

/-- Normed additive group structure on continuous linear maps from `WeightTuple dims`. -/
scoped instance instNormedAddCommGroupWeightTupleCLM {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (WeightTuple dims →L[ℝ] F) := @ContinuousLinearMap.toNormedAddCommGroup
  ℝ ℝ (WeightTuple dims) F Pi.normedAddCommGroup _ _ _ Pi.normedSpace _ (RingHom.id ℝ) _

/-- Normed `ℝ`-space structure on continuous linear maps from `WeightTuple dims`. -/
scoped instance instNormedSpaceWeightTupleCLM {L : ℕ} {dims : Fin (L + 1) → ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (WeightTuple dims →L[ℝ] F) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (WeightTuple dims) F Pi.seminormedAddCommGroup _ _ _
    Pi.normedSpace _ (RingHom.id ℝ) _ ℝ _ _ _

/-- Normed additive group structure on the explicit `fderiv` CLM type from `WeightTuple dims`. -/
scoped instance instNormedAddCommGroupWeightTupleFderivCLM {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup
    (@ContinuousLinearMap ℝ ℝ (@Field.toSemifield ℝ _).toSemiring
      (@Field.toSemifield ℝ _).toSemiring
      (RingHom.id ℝ) (WeightTuple dims) (@UniformSpace.toTopologicalSpace _
        (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _ Pi.normedAddCommGroup))))
      (@NormedAddCommGroup.toAddCommGroup _ Pi.normedAddCommGroup).toAddCommMonoid F _ _
      (@NormedSpace.toModule _ _ _ _ Pi.normedSpace) _) := @ContinuousLinearMap.toNormedAddCommGroup
  ℝ ℝ (WeightTuple dims) F Pi.normedAddCommGroup _ _ _ Pi.normedSpace _ (RingHom.id ℝ) _

/-- Normed `ℝ`-space structure on the explicit `fderiv` CLM type from `WeightTuple dims`. -/
scoped instance instNormedSpaceWeightTupleFderivCLM {L : ℕ} {dims : Fin (L + 1) → ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (@ContinuousLinearMap ℝ ℝ
      (@Field.toSemifield ℝ _).toSemiring (@Field.toSemifield ℝ _).toSemiring (RingHom.id ℝ)
      (WeightTuple dims) (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _ Pi.normedAddCommGroup))))
      (@NormedAddCommGroup.toAddCommGroup _ Pi.normedAddCommGroup).toAddCommMonoid F _ _
      (@NormedSpace.toModule _ _ _ _ Pi.normedSpace) _) := @ContinuousLinearMap.toNormedSpace ℝ ℝ
  (WeightTuple dims) F Pi.seminormedAddCommGroup _ _ _ Pi.normedSpace _ (RingHom.id ℝ) _ ℝ _ _ _
end WeightTupleCLMInstances

open scoped Papers.arxiv_2509_00133

/-! ### Assumption 3.1: Regularity and boundedness (`ass:reg`) -/

/-- Standing regularity and boundedness hypotheses `(R1)`–`(R5)` of Assumption 3.1 (`ass:reg`,
`main.tex` lines 354–363). -/
structure AssReg {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (δ : ℝ) (σ : ActivationTuple L) (Mstar : ℝ) where
  /-- Data distribution `π` is a probability measure. -/
  isProb : IsProbabilityMeasure π
  /-- Compact-support max-norm radius `R` for data `(X, Y)` in `(R1)`. -/
  R : ℝ
  /-- Nonnegativity of `R`. -/
  hR : 0 ≤ R
  /-- Almost-sure max-norm support bound `(R1)`. -/
  ae_support : ∀ᵐ p ∂π, vecMaxNorm p.1 ≤ R ∧ vecMaxNorm p.2 ≤ R
  /-- Twice continuous differentiability of the loss `(R2)`. -/
  loss_contDiff : ContDiff ℝ 2 (Function.uncurry loss)
  /-- Linear growth constant `L₁` for the loss gradient `(R2)`. -/
  L1 : ℝ
  /-- Nonnegativity of `L₁`. -/
  hL1 : 0 ≤ L1
  /-- Uniform Hessian operator-norm bound `L₂` for the loss `(R2)`. -/
  L2 : ℝ
  /-- Nonnegativity of `L₂`. -/
  hL2 : 0 ≤ L2
  /-- Global Hessian bound `‖∇²ℓ‖ ≤ L₂` in `(R2)`. -/
  loss_hessian_le : ∀ p, ‖iteratedFDeriv ℝ 2 (Function.uncurry loss) p‖ ≤ L2
  /-- Linear gradient growth `‖∇₁ℓ(u, y)‖ ≤ L₁ (1 + ‖u‖)` in `(R2)`. -/
  loss_grad_le : ∀ u y, ‖fderiv ℝ (fun u' ↦ loss u' y) u‖ ≤ L1 * (1 + ‖u‖)
  /-- Twice continuous differentiability of each layer activation `(R3)`. -/
  act_contDiff : ∀ ℓ, ContDiff ℝ 2 (σ ℓ)
  /-- Linear growth constants `A_ℓ` for activations `(R3)`. -/
  A : Fin L → ℝ
  /-- Nonnegativity of `A_ℓ`. -/
  hA : ∀ ℓ, 0 ≤ A ℓ
  /-- First-derivative bounds `C_ℓ` for activations `(R3)`. -/
  C : Fin L → ℝ
  /-- Nonnegativity of `C_ℓ`. -/
  hC : ∀ ℓ, 0 ≤ C ℓ
  /-- Second-derivative bounds `D_ℓ` for activations `(R3)`. -/
  D : Fin L → ℝ
  /-- Nonnegativity of `D_ℓ`. -/
  hD : ∀ ℓ, 0 ≤ D ℓ
  /-- Uniform first-derivative bound `|(σ^{(ℓ)})'(z)| ≤ C_ℓ` in `(R3)`. -/
  act_deriv_le : ∀ ℓ z, |deriv (σ ℓ) z| ≤ C ℓ
  /-- Uniform second-derivative bound `|(σ^{(ℓ)})''(z)| ≤ D_ℓ` in `(R3)`. -/
  act_deriv2_le : ∀ ℓ z, |deriv (deriv (σ ℓ)) z| ≤ D ℓ
  /-- Linear growth bound `|σ^{(ℓ)}(z)| ≤ A_ℓ (1 + |z|)` in `(R3)`. -/
  act_growth_le : ∀ ℓ z, |σ ℓ z| ≤ A ℓ * (1 + |z|)
  /-- Nonnegativity of the compact weight-box radius `M_★` in `(R4)`. -/
  hMstar : 0 ≤ Mstar
  /-- Smoothing parameter range `ε ∈ (0, 1]` in `(R5)`. -/
  hε : ε ∈ Set.Ioc (0 : ℝ) 1
  /-- Clipping margin range `δ ∈ (0, 1)` in `(R5)`. -/
  hδ : δ ∈ Set.Ioo (0 : ℝ) 1

section AssRegHelpers
variable {L : ℕ} {dims : Fin (L + 1) → ℕ}
  {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
  {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
    EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
  {ε δ : ℝ} {σ : ActivationTuple L} {Mstar : ℝ}

private lemma AssReg.act_lipschitz (hreg : AssReg π loss ε δ σ Mstar) (ℓ : Fin L) (z z' : ℝ) :
    |σ ℓ z - σ ℓ z'| ≤ hreg.C ℓ * |z - z'| := by
  have hlip : LipschitzWith (Real.toNNReal (hreg.C ℓ)) (σ ℓ) :=
    lipschitzWith_of_nnNorm_deriv_le ((hreg.act_contDiff ℓ).differentiable (by decide)) fun w ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (hreg.hC ℓ)]
      exact hreg.act_deriv_le ℓ w
  simpa [Real.coe_toNNReal _ (hreg.hC ℓ), Real.dist_eq] using hlip.dist_le_mul z z'

private lemma AssReg.loss_diff_first (hreg : AssReg π loss ε δ σ Mstar)
    (y : EuclideanSpace ℝ (Fin (dims (Fin.last L)))) : Differentiable ℝ (fun u ↦ loss u y) :=
  (hreg.loss_contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide)

private lemma AssReg.abs_loss_sub_le_of_ball (hreg : AssReg π loss ε δ σ Mstar) {B : ℝ}
    {u u' y : EuclideanSpace ℝ (Fin (dims (Fin.last L)))} (hu : ‖u‖ ≤ B) (hu' : ‖u'‖ ≤ B) :
    |loss u y - loss u' y| ≤ hreg.L1 * (1 + B) * ‖u - u'‖ := by
  simpa only [Real.norm_eq_abs] using (convex_closedBall (0 : EuclideanSpace ℝ
    (Fin (dims (Fin.last L)))) B).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ (hreg.loss_diff_first y).differentiableAt) (fun w hw ↦ (hreg.loss_grad_le w y).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by simpa [dist_zero_right] using hw))
        hreg.hL1)) (by simpa using hu') (by simpa using hu)
end AssRegHelpers

/-! ### Uniform forward `L²` bounds and continuity in input -/

/-- Uniform Euclidean `L²` output bound for a single smoothed BitLinear layer on the compact box
`maxEntryNorm W ≤ M_★`, independent of the input vector `x`. -/
theorem norm_smoothedBitLinearLayer_le {n m : ℕ} [NeZero n] [NeZero m]
    (ε : ℝ) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ℝ → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hσ : ∀ z, |σ z| ≤ A * (1 + |z|))
    {Mstar : ℝ} {W : Matrix (Fin n) (Fin m) ℝ} (hW : maxEntryNorm W ≤ Mstar)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖smoothedBitLinearLayer ε b δ σ W x‖ ≤ A * (√(n : ℝ) +
      √((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) * (√(m : ℝ) * quantRange b)) := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    ((smoothL1Scale ε W • smoothedQuantWeight ε W).mulVec (smoothActQuant ε b δ x).ofLp)
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let absU : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |u i|
  have ha : ‖a‖ = √(n : ℝ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Real.sq_sqrt (Nat.cast_nonneg n)]; simp [a]
  have habsU : ‖absU‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [absU]
  have hlayer : ‖smoothedBitLinearLayer ε b δ σ W x‖ ≤ ‖A • (a + absU)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [smoothedBitLinearLayer_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← sq_abs (σ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [a, absU, WithLp.ofLp_toLp] using hσ _) 2
  have hu : ‖u‖ ≤ √((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) * (√(m : ℝ) * quantRange b) := by
    refine (norm_toLp_mulVec_le_frobenius _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (smoothL1Scale_nonneg ε W)]
    have hβ := smoothL1Scale_le_of_maxEntryNorm_le ε hW; have hWt := norm_smoothedQuantWeight_le ε W
    have hq := norm_smoothActQuant_le ε b hδ x
    have : 0 ≤ √(m : ℝ) * quantRange b := mul_nonneg (Real.sqrt_nonneg _) (quantRange_pos b).le
    gcongr
  refine hlayer.trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA0]; exact
    (mul_le_mul_of_nonneg_left (norm_add_le a absU) hA0).trans (by
      rw [ha, habsU]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hA0))

/-- Uniform `L²` output bound on `networkForward ε b δ σ W x` for `W ∈ CompactWeightBox dims M_★`
and all `x` with `vecMaxNorm x ≤ R`. -/
theorem exists_bound_networkForward {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    (ε : ℝ) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ActivationTuple L} {A : Fin L → ℝ} (hA0 : ∀ ℓ, 0 ≤ A ℓ)
    (hσ : ∀ ℓ z, |σ ℓ z| ≤ A ℓ * (1 + |z|)) (Mstar R : ℝ) (hR : 0 ≤ R) :
    ∃ Bfwd : ℝ, 0 ≤ Bfwd ∧ ∀ {x : EuclideanSpace ℝ (Fin (dims 0))}, vecMaxNorm x ≤ R →
      ∀ {W : WeightTuple dims}, W ∈ CompactWeightBox dims Mstar →
        ‖networkForward ε b δ σ W x‖ ≤ Bfwd := by
  cases L with
  | zero => exact ⟨√(dims 0 : ℝ) * R, mul_nonneg (Real.sqrt_nonneg _) hR, fun {x} hx _ _ ↦
      (norm_le_sqrt_mul_vecMaxNorm x).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))⟩
  | succ k =>
    let ℓ : Fin (k + 1) := Fin.last k; have hq : 0 ≤ quantRange b := (quantRange_pos b).le
    refine ⟨A ℓ * (√(dims ℓ.succ : ℝ) + √((2 * Mstar) ^ 2 + ε ^ 2) *
      √(dims ℓ.succ * dims ℓ.castSucc : ℝ) * (√(dims ℓ.castSucc : ℝ) * quantRange b)),
      mul_nonneg (hA0 ℓ) (by positivity), fun {x} _ {W} hW ↦ ?_⟩
    rw [networkForward_def, show Fin.last (k + 1) = ℓ.succ from rfl, prefixForward_succ]
    exact norm_smoothedBitLinearLayer_le ε b hδ (hA0 ℓ) (hσ ℓ) (hW ℓ) _

private lemma continuous_networkForward_input {L : ℕ} {dims : Fin (L + 1) → ℕ} {ε : ℝ} (hε : 0 < ε)
    (b : ℕ) (δ : ℝ) {σ : ActivationTuple L} (hσ : ∀ ℓ, Continuous (σ ℓ)) (W : WeightTuple dims) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (dims 0)) ↦ networkForward ε b δ σ W x) := by
  have hprefix : ∀ k : Fin (L + 1), Continuous (prefixForward ε b δ σ W k) :=
    Fin.induction continuous_id fun ℓ ih ↦ by
      have hq := (lipschitzWith_smoothActQuant (dims ℓ.castSucc) hε b δ).continuous
      have hlayer : Continuous (smoothedBitLinearLayer ε b δ (σ ℓ) (W ℓ)) := by
        have hfun : smoothedBitLinearLayer ε b δ (σ ℓ) (W ℓ) = fun y ↦
            WithLp.toLp 2 fun i ↦ σ ℓ (((smoothL1Scale ε (W ℓ) •
              smoothedQuantWeight ε (W ℓ)).mulVec (smoothActQuant ε b δ y).ofLp) i) :=
          funext fun y ↦ by ext i; exact smoothedBitLinearLayer_apply ε b δ (σ ℓ) (W ℓ) y i
        rw [hfun]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hσ ℓ).comp ?_)
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hq)
      exact (hlayer.comp ih).congr fun x ↦ (prefixForward_succ ε b δ σ W ℓ x).symm
  simpa only [networkForward_def] using hprefix (Fin.last L)

/-! ### Integrability and risk Lipschitz continuity under Assumption 3.1 -/

/-- Under `AssReg`, `p ↦ loss (networkForward ε b δ σ W p.1) p.2` is Bochner integrable with
respect to `π` for every `W ∈ CompactWeightBox dims M_★`. -/
theorem integrable_loss_networkForward {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {ε : ℝ} (b : ℕ) {δ : ℝ} {σ : ActivationTuple L} {Mstar : ℝ}
    (hreg : AssReg π loss ε δ σ Mstar) {W : WeightTuple dims}
    (hW : W ∈ CompactWeightBox dims Mstar) :
    Integrable (fun p ↦ loss (networkForward ε b δ σ W p.1) p.2) π := by
  have := hreg.isProb
  obtain ⟨Bfwd, _, hBfwd⟩ := exists_bound_networkForward (dims := dims) ε b hreg.hδ hreg.hA
    hreg.act_growth_le Mstar hreg.R hreg.hR
  obtain ⟨Mloss, hMloss⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ
    (Fin (dims (Fin.last L))) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))
    (max Bfwd (√(dims (Fin.last L) : ℝ) * hreg.R))).image_of_continuousOn
    hreg.loss_contDiff.continuous.abs.continuousOn).bddAbove
  refine Integrable.of_bound (hreg.loss_contDiff.continuous.comp (((continuous_networkForward_input
    hreg.hε.1 b δ (fun ℓ ↦ (hreg.act_contDiff ℓ).continuous) W).comp continuous_fst).prodMk
    continuous_snd)).aestronglyMeasurable Mloss (hreg.ae_support.mono fun p hp ↦
      hMloss ⟨(networkForward ε b δ σ W p.1, p.2), ?_, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (le_trans (hBfwd hp.1 hW) (le_max_left _ _)) (le_trans
    ((norm_le_sqrt_mul_vecMaxNorm p.2).trans (mul_le_mul_of_nonneg_left hp.2 (Real.sqrt_nonneg _)))
    (le_max_right _ _))

/-- Population-risk Lipschitz estimate on `CompactWeightBox dims M_★` under Assumption 3.1
(`lem:lipschitz-forward`, `main.tex:373-379`), without assuming a globally Lipschitz loss. -/
theorem abs_populationRisk_sub_le_of_assReg {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {ε : ℝ} (b : ℕ) {δ : ℝ} {σ : ActivationTuple L} {Mstar : ℝ}
    (hreg : AssReg π loss ε δ σ Mstar) :
    ∃ Lrisk : ℝ, 0 ≤ Lrisk ∧ ∀ {W W' : WeightTuple dims},
      W ∈ CompactWeightBox dims Mstar → W' ∈ CompactWeightBox dims Mstar →
      |populationRisk π loss ε b δ σ W - populationRisk π loss ε b δ σ W'| ≤
        Lrisk * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := by
  have := hreg.isProb
  obtain ⟨Lfwd, hLfwd0, hfwd⟩ := exists_lipschitz_networkForward (dims := dims)
    hreg.hε.1 b hreg.hδ hreg.hC hreg.act_lipschitz Mstar
  obtain ⟨Bfwd, _, hBfwd⟩ := exists_bound_networkForward (dims := dims) ε b hreg.hδ hreg.hA
    hreg.act_growth_le Mstar hreg.R hreg.hR
  have hLloss0 : 0 ≤ hreg.L1 * (1 + Bfwd) := mul_nonneg hreg.hL1 (by linarith)
  refine ⟨hreg.L1 * (1 + Bfwd) * Lfwd, mul_nonneg hLloss0 hLfwd0, fun {W W'} hW hW' ↦ ?_⟩
  have hint := integrable_loss_networkForward b hreg hW
  have hint' := integrable_loss_networkForward b hreg hW'
  rw [populationRisk_def, populationRisk_def, ← integral_sub hint hint']
  have hbound : ∀ᵐ p ∂π, ‖loss (networkForward ε b δ σ W p.1) p.2 -
      loss (networkForward ε b δ σ W' p.1) p.2‖ ≤
      hreg.L1 * (1 + Bfwd) * Lfwd * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ :=
    hreg.ae_support.mono fun p hp ↦ by
      rw [Real.norm_eq_abs]
      exact (hreg.abs_loss_sub_le_of_ball (hBfwd hp.1 hW) (hBfwd hp.1 hW')).trans
        ((mul_le_mul_of_nonneg_left (hfwd p.1 hW hW') hLloss0).trans_eq (by ring))
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hint.sub hint').norm (integrable_const _) hbound).trans_eq
      (by simp [Measure.real]))

/-! ### Differentiation under the integral sign and Lemma B.1 gradient bound -/

private lemma maxEntryNorm_le_frobenius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEntryNorm A ≤ ‖A‖ := by
  rw [maxEntryNorm_le_iff (norm_nonneg A)]; intro i j
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg A), sq_abs, frobenius_norm_sq]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
      (Finset.mem_univ i))

private lemma ball_subset_compactWeightBox {L : ℕ} {dims : Fin (L + 1) → ℕ} {Mstar : ℝ}
    {W : WeightTuple dims} (hW : W ∈ CompactWeightBox dims Mstar) :
    Metric.ball W 1 ⊆ CompactWeightBox dims (Mstar + 1) := fun W' hW' ℓ ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hW'; rw [show W' ℓ = W ℓ + (W' ℓ - W ℓ) by abel]
  exact (maxEntryNorm_add_le _ _).trans (add_le_add (hW ℓ)
    ((maxEntryNorm_le_frobenius _).trans ((norm_le_pi_norm (W' - W) ℓ).trans hW'.le)))

private lemma sum_layer_norm_sub_le {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : WeightTuple dims) :
    ∑ ℓ : Fin L, ‖W₁ ℓ - W₂ ℓ‖ ≤ (L : ℝ) * ‖W₁ - W₂‖ :=
  (Finset.sum_le_sum fun ℓ _ ↦ by simpa [Pi.sub_apply] using norm_le_pi_norm (W₁ - W₂) ℓ).trans_eq
    (by simp)

private abbrev FlatWeight {L : ℕ} (dims : Fin (L + 1) → ℕ) : Type :=
  PiLp (⊤ : ℝ≥0∞) (fun ℓ : Fin L ↦ EuclideanSpace ℝ (Fin (dims ℓ.succ) × Fin (dims ℓ.castSucc)))

private def weightToFlatLin {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    WeightTuple dims ≃ₗ[ℝ] FlatWeight dims where
  toFun W := WithLp.toLp (⊤ : ℝ≥0∞) fun ℓ ↦ WithLp.toLp 2 fun ij ↦ W ℓ ij.1 ij.2
  invFun w ℓ i j := w ℓ (i, j)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def weightToFlat {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    WeightTuple dims ≃ₗᵢ[ℝ] FlatWeight dims :=
  { weightToFlatLin dims with
    norm_map' := fun W ↦ by
      have hℓ (ℓ : Fin L) : ‖(weightToFlatLin dims W) ℓ‖ = ‖W ℓ‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          frobenius_norm_sq, ← Fintype.sum_prod_type']; rfl
      refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg (weightToFlatLin dims W))).mpr
        fun ℓ ↦ (hℓ ℓ).symm.le.trans (PiLp.norm_apply_le (weightToFlatLin dims W) ℓ))
      rw [PiLp.norm_eq_ciSup]; rcases isEmpty_or_nonempty (Fin L) with _ | _
      · simp
      · exact ciSup_le fun ℓ ↦ (hℓ ℓ).le.trans (norm_le_pi_norm W ℓ) }

private lemma norm_weightToFlat {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : WeightTuple dims) :
    ‖weightToFlat dims W‖ = ‖W‖ := (weightToFlat dims).norm_map W

private lemma differentiableAt_comp_weightToFlat_symm {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : WeightTuple dims → F} {W : WeightTuple dims} (hg : DifferentiableAt ℝ g W) :
    DifferentiableAt ℝ (fun w' : FlatWeight dims ↦ g ((weightToFlat dims).symm w'))
      (weightToFlat dims W) := by
  have hg' : HasFDerivAt g (fderiv ℝ g W) ((weightToFlat dims).symm (weightToFlat dims W)) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hg.hasFDerivAt
  have h1 := hg'.comp (weightToFlat dims W) (weightToFlat dims).symm.hasFDerivAt
  exact h1.differentiableAt

private lemma symm_ball_subset_compactWeightBox {L : ℕ} {dims : Fin (L + 1) → ℕ} {Mstar : ℝ}
    {W : WeightTuple dims} (hW : W ∈ CompactWeightBox dims Mstar) {w' : FlatWeight dims}
    (hw' : w' ∈ Metric.ball (weightToFlat dims W) 1) :
    (weightToFlat dims).symm w' ∈ CompactWeightBox dims (Mstar + 1) := by
  rw [Metric.mem_ball, dist_eq_norm, ← (weightToFlat dims).symm.norm_map (w' - weightToFlat dims W),
    map_sub, LinearIsometryEquiv.symm_apply_apply] at hw'
  exact ball_subset_compactWeightBox hW hw'

private lemma aestronglyMeasurable_fderiv_of_continuous_hasFDerivAt {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {F : FlatWeight dims → α → ℝ} {F' : α → FlatWeight dims →L[ℝ] ℝ}
    {w : FlatWeight dims} (hcont : ∀ w', Continuous (F w'))
    (hdiff : ∀ᵐ a ∂μ, HasFDerivAt (fun w' ↦ F w' a) (F' a) w) : AEStronglyMeasurable F' μ := by
  let e ℓ i j : FlatWeight dims := weightToFlat dims (Pi.single ℓ (Matrix.single i j 1))
  let coord ℓ i j : FlatWeight dims →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v : FlatWeight dims ↦ v ℓ (i, j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hexp (φ : FlatWeight dims →L[ℝ] ℝ) : φ = ∑ ℓ : Fin L, ∑ i : Fin (dims ℓ.succ),
      ∑ j : Fin (dims ℓ.castSucc), (φ (e ℓ i j)) • coord ℓ i j := by
    ext v
    have hW : (weightToFlat dims).symm v = ∑ ℓ : Fin L, ∑ i : Fin (dims ℓ.succ),
        ∑ j : Fin (dims ℓ.castSucc), (v ℓ (i, j)) • Pi.single ℓ (Matrix.single i j 1) := by
      ext ℓ₀ i₀ j₀
      have hℓ₀ : (∑ ℓ : Fin L, ∑ i : Fin (dims ℓ.succ), ∑ j : Fin (dims ℓ.castSucc),
          (v ℓ (i, j)) • Pi.single ℓ (Matrix.single i j (1 : ℝ))) ℓ₀ =
          ∑ i : Fin (dims ℓ₀.succ), ∑ j : Fin (dims ℓ₀.castSucc),
            (v ℓ₀ (i, j)) • Matrix.single i j (1 : ℝ) := by
        rw [Finset.sum_apply, Finset.sum_eq_single ℓ₀
          (fun ℓ _ hℓ ↦ by simp [Finset.sum_apply, Pi.single_eq_of_ne hℓ.symm])
          (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      rw [hℓ₀]
      change v ℓ₀ (i₀, j₀) = _
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hv : v = ∑ ℓ : Fin L, ∑ i : Fin (dims ℓ.succ),
        ∑ j : Fin (dims ℓ.castSucc), (v ℓ (i, j)) • e ℓ i j := by
      calc v = weightToFlat dims ((weightToFlat dims).symm v) :=
            ((weightToFlat dims).apply_symm_apply v).symm
        _ = _ := by rw [hW]; simp only [map_sum, map_smul, e]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, coord]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdir (v : FlatWeight dims) : AEStronglyMeasurable (fun a ↦ F' a v) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦ ((continuous_const (y :=
      (n + 1 : ℝ))).mul ((hcont (w + ((n + 1 : ℝ)⁻¹) • v)).sub (hcont w))).aestronglyMeasurable)
      (hdiff.mono fun a ha ↦ ((hasDerivAt_iff_tendsto_slope.mp (by
        convert (show HasFDerivAt (fun w' ↦ F w' a) (F' a) (w + (0 : ℝ) • v) by simpa using ha
          ).comp_hasDerivAt 0
          ((((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).const_add w)
          using 1)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall fun n ↦ (inv_pos.mpr (by positivity)).ne'))).congr fun n ↦ by
        simp [slope, smul_eq_mul])
  rw [show F' = fun a ↦ ∑ ℓ, ∑ i, ∑ j, (F' a (e ℓ i j)) • coord ℓ i j from funext fun a ↦ hexp _]
  exact Finset.aestronglyMeasurable_fun_sum _ fun ℓ _ ↦ Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hdir _).smul_const _

private lemma lipschitzOnWith_flatForward_ball {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) {Mstar Lfwd : ℝ} (hLfwd0 : 0 ≤ Lfwd)
    (hfwd : ∀ x : EuclideanSpace ℝ (Fin (dims 0)), ∀ {W W' : WeightTuple dims},
      W ∈ CompactWeightBox dims (Mstar + 1) → W' ∈ CompactWeightBox dims (Mstar + 1) →
      ‖networkForward ε b δ σ W x - networkForward ε b δ σ W' x‖ ≤ Lfwd * ∑ ℓ, ‖W ℓ - W' ℓ‖)
    {W : WeightTuple dims} (hW : W ∈ CompactWeightBox dims Mstar)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    LipschitzOnWith (Real.toNNReal (Lfwd * (L : ℝ)))
      (fun w' : FlatWeight dims ↦ networkForward ε b δ σ ((weightToFlat dims).symm w') x)
      (Metric.ball (weightToFlat dims W) 1) :=
  LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ by
    rw [Real.coe_toNNReal _ (mul_nonneg hLfwd0 (Nat.cast_nonneg L)), dist_eq_norm, dist_eq_norm]
    exact (hfwd x (symm_ball_subset_compactWeightBox hW hw₁)
      (symm_ball_subset_compactWeightBox hW hw₂)).trans ((mul_le_mul_of_nonneg_left
      ((sum_layer_norm_sub_le _ _).trans_eq (by
        rw [← map_sub, (weightToFlat dims).symm.norm_map])) hLfwd0).trans_eq (by ring))

private lemma integrable_and_hasFDerivAt_populationRiskFlat {L : ℕ} {dims : Fin (L + 1) → ℕ}
    [∀ k, NeZero (dims k)] {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) ×
      EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
        {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L)))
      → EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ} {ε : ℝ} (b : ℕ) {δ : ℝ}
    {σ : ActivationTuple L} {Mstar : ℝ} (hreg : AssReg π loss ε δ σ Mstar) {W : WeightTuple dims}
    (hW : W ∈ CompactWeightBox dims Mstar)
    (hdiff : ∀ᵐ p ∂π, DifferentiableAt ℝ (fun W' : WeightTuple dims ↦
      networkForward ε b δ σ W' p.1) W) :
    let F' := fun p : EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))) ↦
      (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1)).comp
        (fderiv ℝ (fun w' : FlatWeight dims ↦ networkForward ε b δ σ
          ((weightToFlat dims).symm w') p.1) (weightToFlat dims W))
    Integrable F' π ∧ HasFDerivAt (fun w : FlatWeight dims ↦ populationRisk π loss ε b δ σ
      ((weightToFlat dims).symm w)) (∫ p, F' p ∂π) (weightToFlat dims W) := by
  intro F'; have := hreg.isProb
  let F : FlatWeight dims → EuclideanSpace ℝ (Fin (dims 0)) ×
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ :=
    fun w' p ↦ loss (networkForward ε b δ σ ((weightToFlat dims).symm w') p.1) p.2
  have hcontF w' : Continuous (F w') := hreg.loss_contDiff.continuous.comp
    (((continuous_networkForward_input hreg.hε.1 b δ
      (fun ℓ ↦ (hreg.act_contDiff ℓ).continuous) _).comp continuous_fst).prodMk continuous_snd)
  have hF_diff : ∀ᵐ p ∂π, HasFDerivAt (fun w' ↦ F w' p) (F' p) (weightToFlat dims W) :=
    hdiff.mono fun p hp ↦ by
      have h1 := (differentiableAt_comp_weightToFlat_symm hp).hasFDerivAt
      have h2 := ((hreg.loss_diff_first p.2).differentiableAt (x := networkForward ε b δ σ
        ((weightToFlat dims).symm (weightToFlat dims W)) p.1)).hasFDerivAt
      have h3 := h2.comp (weightToFlat dims W) h1
      simpa only [F, F', Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using h3
  obtain ⟨Lfwd, hLfwd0, hfwd⟩ := exists_lipschitz_networkForward (dims := dims)
    hreg.hε.1 b hreg.hδ hreg.hC hreg.act_lipschitz (Mstar + 1)
  obtain ⟨Bfwd, _, hBfwd⟩ := exists_bound_networkForward (dims := dims) ε b hreg.hδ hreg.hA
    hreg.act_growth_le (Mstar + 1) hreg.R hreg.hR
  let K := hreg.L1 * (1 + Bfwd) * (Lfwd * (L : ℝ))
  have hK0 : 0 ≤ K := by have := hreg.hL1; positivity
  have hpop : (fun w : FlatWeight dims ↦
      populationRisk π loss ε b δ σ ((weightToFlat dims).symm w)) =
      fun w ↦ ∫ p, F w p ∂π :=
    funext fun w ↦ populationRisk_def π loss ε b δ σ ((weightToFlat dims).symm w)
  rw [hpop]
  have hmeas : ∀ᶠ w' in 𝓝 (weightToFlat dims W), AEStronglyMeasurable (F w') π :=
    Eventually.of_forall fun w' ↦ (hcontF w').aestronglyMeasurable
  have hint : Integrable (F (weightToFlat dims W)) π :=
    (integrable_loss_networkForward b hreg hW).congr
      (Eventually.of_forall fun p ↦ by simp only [F, LinearIsometryEquiv.symm_apply_apply])
  have hmeas' : AEStronglyMeasurable F' π :=
    aestronglyMeasurable_fderiv_of_continuous_hasFDerivAt hcontF hF_diff
  have hlip : ∀ᵐ p ∂π, LipschitzOnWith K.nnabs (fun w' ↦ F w' p)
      (Metric.ball (weightToFlat dims W) 1) :=
    hreg.ae_support.mono fun p hp ↦ LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ by
      rw [Real.coe_nnabs, abs_of_nonneg hK0, Real.dist_eq, dist_eq_norm]
      have hdist := (lipschitzOnWith_flatForward_ball ε b δ σ hLfwd0 hfwd hW p.1).dist_le_mul
        w₁ hw₁ w₂ hw₂
      rw [Real.coe_toNNReal _ (mul_nonneg hLfwd0 (Nat.cast_nonneg L)), dist_eq_norm,
        dist_eq_norm] at hdist
      have h1 := hBfwd hp.1 (symm_ball_subset_compactWeightBox hW hw₁)
      have h2 := hBfwd hp.1 (symm_ball_subset_compactWeightBox hW hw₂)
      exact (hreg.abs_loss_sub_le_of_ball h1 h2).trans
        ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hreg.hL1 (by linarith))).trans_eq
          (by dsimp [K]; ring))
  exact hasFDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := F') (bound := fun _ ↦ K)
    (Metric.ball_mem_nhds _ zero_lt_one) hmeas hint hmeas' hlip (integrable_const K) hF_diff

/-- Differentiation under the integral sign for `populationRisk` (`eq:grad-decomp`). -/
theorem hasFDerivAt_populationRisk {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {ε : ℝ} (b : ℕ) {δ : ℝ} {σ : ActivationTuple L} {Mstar : ℝ}
    (hreg : AssReg π loss ε δ σ Mstar) {W : WeightTuple dims}
    (hW : W ∈ CompactWeightBox dims Mstar)
    (hdiff : ∀ᵐ p ∂π, DifferentiableAt ℝ (fun W' : WeightTuple dims ↦
      networkForward ε b δ σ W' p.1) W) :
    HasFDerivAt (populationRisk π loss ε b δ σ)
      (∫ p, (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1)).comp
        (fderiv ℝ (fun W' : WeightTuple dims ↦ networkForward ε b δ σ W' p.1) W) ∂π) W := by
  obtain ⟨_, hderiv_flat⟩ := integrable_and_hasFDerivAt_populationRiskFlat b hreg hW hdiff
  let fwdCLM : WeightFderivCLM dims (FlatWeight dims) := (weightToFlat dims).toContinuousLinearEquiv
  have hcomp : HasFDerivAt (populationRisk π loss ε b δ σ) ((∫ p, (fderiv ℝ (fun u ↦ loss u p.2)
      (networkForward ε b δ σ W p.1)).comp (fderiv ℝ (fun w' : FlatWeight dims ↦ networkForward ε b
        δ σ ((weightToFlat dims).symm w') p.1) (weightToFlat dims W)) ∂π).comp fwdCLM) W :=
    hderiv_flat.comp W (weightToFlat dims).hasFDerivAt
  let _ : Module.Finite ℝ (WeightFderivCLM dims ℝ) := Module.Finite.of_injective
    ({ toFun := (·.toLinearMap), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WeightFderivCLM dims ℝ →ₗ[ℝ] (WeightTuple dims →ₗ[ℝ] ℝ)) ContinuousLinearMap.coe_injective
  let _ : CompleteSpace (WeightFderivCLM dims ℝ) := FiniteDimensional.completeSpace ℝ _
  let Liso : (FlatWeight dims →L[ℝ] ℝ) →ₗᵢ[ℝ] WeightFderivCLM dims ℝ :=
    { toFun := (·.comp fwdCLM), map_add' := fun _ _ ↦ by ext V; simp,
      map_smul' := fun _ _ ↦ by ext V; simp,
      norm_map' := fun φ ↦ le_antisymm
        (by let _ : NormedAddCommGroup (WeightTuple dims) := Pi.normedAddCommGroup
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun V ↦ ?_
            change |φ (weightToFlat dims V)| ≤ ‖φ‖ * ‖V‖
            simpa [Real.norm_eq_abs, norm_weightToFlat] using φ.le_opNorm (weightToFlat dims V))
        (by let _ : NormedAddCommGroup (WeightTuple dims) := Pi.normedAddCommGroup
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
            have hv : φ v = (φ.comp fwdCLM) ((weightToFlat dims).symm v) := by
              change φ v = φ (weightToFlat dims ((weightToFlat dims).symm v)); simp
            change |φ v| ≤ ‖φ.comp fwdCLM‖ * ‖v‖; rw [hv, ← (weightToFlat dims).symm.norm_map v]
            simpa only [Real.norm_eq_abs] using (φ.comp fwdCLM).le_opNorm _) }
  change HasFDerivAt (populationRisk π loss ε b δ σ) (Liso (∫ p, _ ∂π)) W at hcomp
  rw [← Liso.integral_comp_comm] at hcomp
  refine hcomp.congr_fderiv (integral_congr_ae (hdiff.mono fun p hp ↦ ?_))
  have hchain := (differentiableAt_comp_weightToFlat_symm hp).hasFDerivAt.comp W
    (weightToFlat dims).hasFDerivAt
  change HasFDerivAt (fun W' : WeightTuple dims ↦ networkForward ε b δ σ W' p.1) _ W at hchain
  dsimp only [Liso]; ext V
  change (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1))
      ((fderiv ℝ (fun w' : FlatWeight dims ↦ networkForward ε b δ σ ((weightToFlat dims).symm w')
        p.1) (weightToFlat dims W)) (weightToFlat dims V)) =
    (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1))
      ((fderiv ℝ (fun W' : WeightTuple dims ↦ networkForward ε b δ σ W' p.1) W) V)
  congr 1
  exact (congrArg (fun φ ↦ φ V) hchain.fderiv).symm

/-- Full network-level gradient bound of Lemma B.1 (`lem:grad-bound`, `main.tex:1216`) under
`AssReg` with a uniform constant independent of `W`. -/
theorem exists_gradLayer_bound {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {ε : ℝ} (b : ℕ) {δ : ℝ} {σ : ActivationTuple L} {Mstar : ℝ}
    (hreg : AssReg π loss ε δ σ Mstar) :
    ∃ Cgrad : ℝ, 0 ≤ Cgrad ∧ ∀ {W : WeightTuple dims}, W ∈ CompactWeightBox dims Mstar →
      (∀ᵐ p ∂π, DifferentiableAt ℝ (fun W' : WeightTuple dims ↦
        networkForward ε b δ σ W' p.1) W) →
      ∀ (ℓ : Fin L) (i : Fin (dims ℓ.succ)) (j : Fin (dims ℓ.castSucc)),
        |gradLayer π loss ε b δ σ W ℓ i j| ≤
          Cgrad * (1 + ∫ p, ‖networkForward ε b δ σ W p.1‖ ∂π) := by
  have := hreg.isProb
  obtain ⟨Lfwd, hLfwd0, hfwd_ball⟩ := exists_lipschitz_networkForward (dims := dims)
    hreg.hε.1 b hreg.hδ hreg.hC hreg.act_lipschitz (Mstar + 1)
  have hCjac0 : 0 ≤ Lfwd * (L : ℝ) := mul_nonneg hLfwd0 (Nat.cast_nonneg L)
  refine ⟨hreg.L1 * (Lfwd * (L : ℝ)), mul_nonneg hreg.hL1 hCjac0, fun {W} hW hdiff ℓ i j ↦ ?_⟩
  obtain ⟨hF'_int, hF'_deriv⟩ := integrable_and_hasFDerivAt_populationRiskFlat b hreg hW hdiff
  obtain ⟨Bfwd, _, hBfwd⟩ := exists_bound_networkForward (dims := dims) ε b hreg.hδ hreg.hA
    hreg.act_growth_le Mstar hreg.R hreg.hR
  have he_le : ‖weightToFlat dims (Pi.single ℓ (Matrix.single i j (1 : ℝ)))‖ ≤ 1 := by
    rw [norm_weightToFlat, pi_norm_le_iff_of_nonneg zero_le_one]; intro ℓ'
    rcases eq_or_ne ℓ' ℓ with rfl | hne
    · rw [Pi.single_eq_same, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, frobenius_norm_sq]
      simp [Matrix.single_apply, ite_and]
    · simp [Pi.single_eq_of_ne hne]
  let fwdCLM : WeightFderivCLM dims (FlatWeight dims) := (weightToFlat dims).toContinuousLinearEquiv
  have hcomp : HasFDerivAt (populationRisk π loss ε b δ σ)
      ((∫ p, (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1)).comp
        (fderiv ℝ (fun w' : FlatWeight dims ↦ networkForward ε b δ σ
          ((weightToFlat dims).symm w') p.1) (weightToFlat dims W)) ∂π).comp fwdCLM) W :=
    hF'_deriv.comp W (weightToFlat dims).hasFDerivAt
  have hgrad_eq : gradLayer π loss ε b δ σ W ℓ i j = (∫ p, (fderiv ℝ (fun u ↦ loss u p.2)
      (networkForward ε b δ σ W p.1)).comp (fderiv ℝ (fun w' : FlatWeight dims ↦ networkForward ε b
        δ σ ((weightToFlat dims).symm w') p.1) (weightToFlat dims W)) ∂π)
      (weightToFlat dims (Pi.single ℓ (Matrix.single i j 1))) :=
    (gradLayer_apply π loss ε b δ σ W ℓ i j).trans
      (congrArg (fun φ ↦ φ (Pi.single ℓ (Matrix.single i j 1))) hcomp.fderiv)
  rw [hgrad_eq, ← Real.norm_eq_abs]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    he_le)).trans (norm_fderiv_populationRisk_le π hreg.hL1
    (fun w x ↦ networkForward ε b δ σ ((weightToFlat dims).symm w) x) (weightToFlat dims W)
    (Eventually.of_forall fun p ↦ (norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds
      (weightToFlat dims W) zero_lt_one) (lipschitzOnWith_flatForward_ball ε b δ σ hLfwd0
      hfwd_ball hW p.1)).trans_eq (Real.coe_toNNReal _ hCjac0))
    (Eventually.of_forall fun p ↦ hreg.loss_grad_le (networkForward ε b δ σ W p.1) p.2)
    (Integrable.of_bound ((continuous_networkForward_input hreg.hε.1 b δ
      (fun ℓ' ↦ (hreg.act_contDiff ℓ').continuous) W).comp continuous_fst).norm.aestronglyMeasurable
      Bfwd (hreg.ae_support.mono fun p hp ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          LinearIsometryEquiv.symm_apply_apply] using hBfwd hp.1 hW)) hF'_int)

/-! ### Single-layer (`L = 1`) `C¹` and locally Lipschitz gradient regularity -/

private def layerOneCore {dims : Fin 2 → ℕ} (ε : ℝ) (σ : ActivationTuple 1)
    (p : FlatWeight dims × EuclideanSpace ℝ (Fin (dims 0))) : EuclideanSpace ℝ (Fin (dims 1)) :=
  let W := (weightToFlat dims).symm p.1 0
  WithLp.toLp 2 fun i ↦ σ 0 (((smoothL1Scale ε W • smoothedQuantWeight ε W).mulVec p.2.ofLp) i)

private lemma contDiff_layerOneCore {dims : Fin 2 → ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {σ : ActivationTuple 1} (hσ : ContDiff ℝ 2 (σ 0)) :
    ContDiff ℝ 2 (layerOneCore (dims := dims) ε σ) := by
  let E := FlatWeight dims × EuclideanSpace ℝ (Fin (dims 0))
  have hproj i j : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E ↦ zeroMeanProj (dims 1) (dims 0) ((weightToFlat dims).symm p.1 0) i j) :=
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun w : FlatWeight dims ↦
          zeroMeanProj (dims 1) (dims 0) ((weightToFlat dims).symm w 0) i j
         map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]; ring
         map_smul' := fun _ _ ↦ by simp; ring }
           : FlatWeight dims →ₗ[ℝ] ℝ)).contDiff.comp contDiff_fst
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (fun p : E ↦ smoothL1Scale ε ((weightToFlat dims).symm p.1 0)) :=
    contDiff_const.mul <| ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
      (contDiff_smoothAbs hε).comp (hproj _ _)
  refine PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  exact hσ.comp ((ContDiff.sum fun j _ ↦ ((hβ.mul ((contDiff_smoothSign ε).comp (hproj i j))).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd))).of_le (by simp))

private lemma networkForward_one_eq_layerOneCore {dims : Fin 2 → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple 1) (w : FlatWeight dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    networkForward ε b δ σ ((weightToFlat dims).symm w) x =
      layerOneCore ε σ (w, smoothActQuant ε b δ x) := by
  ext i; rw [networkForward_def]
  change (prefixForward ε b δ σ ((weightToFlat dims).symm w) (Fin.succ 0) x).ofLp i = _
  rw [prefixForward_succ]
  change (smoothedBitLinearLayer ε b δ (σ 0) ((weightToFlat dims).symm w 0)
    (prefixForward ε b δ σ _ 0 x)).ofLp i = _; rw [prefixForward_zero]; rfl

private def layerOneLossCore {dims : Fin 2 → ℕ} (loss : EuclideanSpace ℝ (Fin (dims 1)) →
    EuclideanSpace ℝ (Fin (dims 1)) → ℝ) (ε : ℝ) (σ : ActivationTuple 1)
    (z : FlatWeight dims × (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims 1)))) :
    ℝ := Function.uncurry loss (layerOneCore ε σ (z.1, z.2.1), z.2.2)

private lemma contDiff_layerOneLossCore {dims : Fin 2 → ℕ}
    {loss : EuclideanSpace ℝ (Fin (dims 1)) → EuclideanSpace ℝ (Fin (dims 1)) → ℝ} {ε : ℝ}
    (hε : ε ≠ 0) {σ : ActivationTuple 1} (hσ : ContDiff ℝ 2 (σ 0))
    (hloss : ContDiff ℝ 2 (Function.uncurry loss)) :
    ContDiff ℝ 2 (layerOneLossCore (dims := dims) loss ε σ) :=
  hloss.comp (((contDiff_layerOneCore hε hσ).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))

private lemma convex_flatWeightBox {L : ℕ} (dims : Fin (L + 1) → ℕ) (M : ℝ) :
    Convex ℝ (weightToFlat dims '' CompactWeightBox dims M) := by
  have hconv : Convex ℝ (CompactWeightBox dims M) := fun W₁ hW₁ W₂ hW₂ a b ha hb hab ℓ ↦ by
    rw [maxEntryNorm_le_iff ((maxEntryNorm_nonneg (W₁ ℓ)).trans (hW₁ ℓ))]
    intro i j
    have h1 := (abs_apply_le_maxEntryNorm (W₁ ℓ) i j).trans (hW₁ ℓ)
    have h2 := (abs_apply_le_maxEntryNorm (W₂ ℓ) i j).trans (hW₂ ℓ)
    have htri : |a * W₁ ℓ i j + b * W₂ ℓ i j| ≤ a * |W₁ ℓ i j| + b * |W₂ ℓ i j| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * W₁ ℓ i j) (b * W₂ ℓ i j)
    change |a * W₁ ℓ i j + b * W₂ ℓ i j| ≤ M
    calc |a * W₁ ℓ i j + b * W₂ ℓ i j|
        ≤ a * |W₁ ℓ i j| + b * |W₂ ℓ i j| := htri
      _ ≤ a * M + b * M := by gcongr
      _ = M := by rw [← add_mul, hab, one_mul]
  exact hconv.linear_image (weightToFlat dims).toLinearMap

private lemma fderiv_populationRiskFlat_one_eq {dims : Fin 2 → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last 1))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last 1))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last 1))) → ℝ} {ε : ℝ} (b : ℕ) {δ : ℝ}
    {σ : ActivationTuple 1} {Mstar : ℝ} (hreg : AssReg π loss ε δ σ Mstar) (W : WeightTuple dims) :
    let QY := EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims 1))
    let D := fun z ↦ (fderiv ℝ (layerOneLossCore (dims := dims) loss ε σ) z).comp
      (ContinuousLinearMap.inl ℝ (FlatWeight dims) QY)
    Integrable (fun p ↦ D (weightToFlat dims W, (smoothActQuant ε b δ p.1, p.2))) π ∧
      HasFDerivAt (fun w : FlatWeight dims ↦ populationRisk π loss ε b δ σ
        ((weightToFlat dims).symm w)) (∫ p, D (weightToFlat dims W,
          (smoothActQuant ε b δ p.1, p.2)) ∂π) (weightToFlat dims W) := by
  intro QY D
  have hdiff_fwd (p : QY) :
      DifferentiableAt ℝ (fun W' : WeightTuple dims ↦ networkForward ε b δ σ W' p.1) W := by
    rw [show (fun W' : WeightTuple dims ↦ networkForward ε b δ σ W' p.1) = fun W' ↦ layerOneCore ε σ
        (weightToFlat dims W', smoothActQuant ε b δ p.1) from funext fun W' ↦ by
      rw [← networkForward_one_eq_layerOneCore, LinearIsometryEquiv.symm_apply_apply]]
    exact (((contDiff_layerOneCore (dims :=
      dims) hreg.hε.1.ne' (hreg.act_contDiff 0)).differentiable
      (by decide)).differentiableAt.comp _ ((weightToFlat dims).hasFDerivAt.differentiableAt.prodMk
      (differentiableAt_const _)))
  have hD_eq (p : QY) : (fderiv ℝ (fun u ↦ loss u p.2) (networkForward ε b δ σ W p.1)).comp
      (fderiv ℝ (fun w' : FlatWeight dims ↦
        networkForward ε b δ σ ((weightToFlat dims).symm w') p.1)
        (weightToFlat dims W)) = D (weightToFlat dims W, (smoothActQuant ε b δ p.1, p.2)) :=
    ((((hreg.loss_diff_first p.2).differentiableAt.hasFDerivAt).comp _
      (differentiableAt_comp_weightToFlat_symm (hdiff_fwd p)).hasFDerivAt).unique <| by
      rw [show ((fun u ↦ loss u p.2) ∘ fun w' : FlatWeight dims ↦ networkForward ε b δ σ
          ((weightToFlat dims).symm w') p.1) = (layerOneLossCore (dims := dims) loss ε σ) ∘
          (fun w' ↦ (w', (smoothActQuant ε b δ p.1, p.2))) from funext fun w' ↦ by
        simp only [Function.comp_def, layerOneLossCore, Function.uncurry,
          networkForward_one_eq_layerOneCore]]
      exact (((contDiff_layerOneLossCore (dims := dims) hreg.hε.1.ne' (hreg.act_contDiff 0)
        hreg.loss_contDiff).differentiable (by decide)).differentiableAt.hasFDerivAt).comp _
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
  simpa only [hD_eq] using integrable_and_hasFDerivAt_populationRiskFlat b
    { hreg with hMstar := hreg.hMstar.trans (le_max_left Mstar (maxEntryNorm (W 0))) }
    (fun ℓ ↦ by fin_cases ℓ; exact le_max_right _ _) (Eventually.of_forall hdiff_fwd)

/-- For depth `L = 1`, `W ↦ fderiv ℝ (populationRisk ...) W` is Lipschitz on every compact weight
box `CompactWeightBox dims M` (`lem:lipschitz-forward`, line 378; `lem:grad-bound`, line 1218). -/
theorem lipschitzOnWith_fderiv_populationRisk_one {dims : Fin 2 → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last 1))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last 1))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last 1))) → ℝ} {ε : ℝ} (b : ℕ) {δ : ℝ}
    {σ : ActivationTuple 1} {Mstar : ℝ} (hreg : AssReg π loss ε δ σ Mstar) (M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fderiv ℝ (populationRisk π loss ε b δ σ)) (CompactWeightBox dims M) := by
  have := hreg.isProb; let QY := EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims 1))
  let D : FlatWeight dims × QY → FlatWeight dims →L[ℝ] ℝ := fun z ↦
    (fderiv ℝ (layerOneLossCore (dims := dims) loss ε σ) z).comp
      (ContinuousLinearMap.inl ℝ (FlatWeight dims) QY)
  have hcd_D : ContDiff ℝ 1 D := ((contDiff_layerOneLossCore (dims := dims) hreg.hε.1.ne'
    (hreg.act_contDiff 0) hreg.loss_contDiff).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_comp
    contDiff_const
  let Rbox := max (√(dims 1 * dims 0 : ℝ) * max M 0)
    (max (√(dims 0 : ℝ) * quantRange b) (√(dims 1 : ℝ) * hreg.R))
  obtain ⟨C₂, hC₂⟩ := ((isCompact_closedBall (0 : FlatWeight dims × QY) Rbox).image_of_continuousOn
    (hcd_D.continuous_fderiv (by decide)).norm.continuousOn).bddAbove
  refine ⟨Real.toNNReal (max C₂ 0), LipschitzOnWith.of_dist_le_mul fun W₁ hW₁ W₂ hW₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right C₂ 0), dist_eq_norm, dist_eq_norm]
  obtain ⟨hint₁, hderiv₁⟩ := fderiv_populationRiskFlat_one_eq b hreg W₁
  obtain ⟨hint₂, hderiv₂⟩ := fderiv_populationRiskFlat_one_eq b hreg W₂
  have hd₁ := hderiv₁.comp W₁ (weightToFlat dims).hasFDerivAt
  have hd₂ := hderiv₂.comp W₂ (weightToFlat dims).hasFDerivAt
  change HasFDerivAt (populationRisk π loss ε b δ σ) _ W₁ at hd₁
  change HasFDerivAt (populationRisk π loss ε b δ σ) _ W₂ at hd₂
  have hae : ∀ᵐ p ∂π, ‖D (weightToFlat dims W₁, (smoothActQuant ε b δ p.1, p.2)) -
      D (weightToFlat dims W₂, (smoothActQuant ε b δ p.1, p.2))‖ ≤ max C₂ 0 * ‖W₁ - W₂‖ :=
    hreg.ae_support.mono fun p hp ↦ by
      let qy : QY := (smoothActQuant ε b δ p.1, p.2)
      have hWqy w (hw : w ∈ weightToFlat dims '' CompactWeightBox dims M) :
          (w, qy) ∈ Metric.closedBall (0 : FlatWeight dims × QY) Rbox := by
        rcases hw with ⟨W, hW, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_weightToFlat]
        refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun ℓ ↦ by
          fin_cases ℓ; exact ((norm_le_sqrt_mul_maxEntryNorm (W 0)).trans (mul_le_mul_of_nonneg_left
            ((hW 0).trans (le_max_left M 0)) (Real.sqrt_nonneg _))).trans (le_max_left _ _))
          ((max_le (le_trans (norm_smoothActQuant_le ε b hreg.hδ p.1) (le_max_left _ _))
            (le_trans ((norm_le_sqrt_mul_vecMaxNorm p.2).trans (mul_le_mul_of_nonneg_left hp.2
              (Real.sqrt_nonneg _))) (le_max_right _ _))).trans (le_max_right _ _))
      simpa only [Function.comp_apply, id_eq, ← map_sub, norm_weightToFlat] using
        (convex_flatWeightBox dims M).norm_image_sub_le_of_norm_fderiv_le (C := max C₂ 0)
          (fun w _ ↦ ((hcd_D.differentiable (by decide)).differentiableAt).comp w
            (differentiableAt_id.prodMk (differentiableAt_const qy))) (fun w hw ↦ by
            rw [(((hcd_D.differentiable (by decide)).differentiableAt.hasFDerivAt).comp w
              ((hasFDerivAt_id w).prodMk (hasFDerivAt_const qy w))).fderiv]
            have hinl : ‖ContinuousLinearMap.inl ℝ (FlatWeight dims) QY‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun V ↦ by simp [Prod.norm_def]
            exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₂ ⟨(w, qy),
              hWqy w hw, rfl⟩) hinl (norm_nonneg _) ((norm_nonneg _).trans (hC₂ ⟨(w, qy), hWqy w hw,
              rfl⟩)))).trans (by rw [mul_one]; exact le_max_left C₂ 0)) ⟨W₂, hW₂, rfl⟩ ⟨W₁, hW₁,
                rfl⟩
  have hφ : ‖(∫ p, D (weightToFlat dims W₁, (smoothActQuant ε b δ p.1, p.2)) ∂π) -
      ∫ p, D (weightToFlat dims W₂, (smoothActQuant ε b δ p.1, p.2)) ∂π‖ ≤
      max C₂ 0 * ‖W₁ - W₂‖ := by
    rw [← integral_sub hint₁ hint₂]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint₁.sub hint₂).norm
      (integrable_const _) hae).trans_eq (by simp [Measure.real]))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right C₂ 0) (norm_nonneg _))
    fun V ↦ ?_
  change ‖fderiv ℝ (populationRisk π loss ε b δ σ) W₁ V -
      fderiv ℝ (populationRisk π loss ε b δ σ) W₂ V‖ ≤ max C₂ 0 * ‖W₁ - W₂‖ * ‖V‖
  rw [congrArg (fun φ ↦ φ V) hd₁.fderiv, congrArg (fun φ ↦ φ V) hd₂.fderiv]
  change ‖((∫ p, D (weightToFlat dims W₁, (smoothActQuant ε b δ p.1, p.2)) ∂π) -
      ∫ p, D (weightToFlat dims W₂, (smoothActQuant ε b δ p.1, p.2)) ∂π)
      (weightToFlat dims V)‖ ≤ max C₂ 0 * ‖W₁ - W₂‖ * ‖V‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    rw [norm_weightToFlat]; exact mul_le_mul_of_nonneg_right hφ (norm_nonneg V))

/-- Depth `L = 1` global `C¹` regularity of `populationRisk` (`lem:lipschitz-forward`, line 378). -/
theorem contDiff_populationRisk_one {dims : Fin 2 → ℕ} [∀ k, NeZero (dims k)]
    {π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last 1))))}
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last 1))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last 1))) → ℝ} {ε : ℝ} (b : ℕ) {δ : ℝ}
    {σ : ActivationTuple 1} {Mstar : ℝ} (hreg : AssReg π loss ε δ σ Mstar) :
    ContDiff ℝ 1 (populationRisk π loss ε b δ σ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun W ↦ ((fderiv_populationRiskFlat_one_eq b hreg W).2.comp W
    (weightToFlat dims).hasFDerivAt).differentiableAt, continuous_iff_continuousAt.mpr fun W ↦ ?_⟩
  obtain ⟨_, hK⟩ := lipschitzOnWith_fderiv_populationRisk_one b hreg (maxEntryNorm (W 0) + 1)
  exact hK.continuousOn.continuousAt (Filter.mem_of_superset (Metric.ball_mem_nhds W zero_lt_one)
    (ball_subset_compactWeightBox (fun ℓ ↦ by fin_cases ℓ; exact le_rfl)))

/-! ### Non-vacuity witness -/

private lemma hasDerivAt_smoothAbsDeriv_one (t : ℝ) :
    HasDerivAt (smoothAbsDeriv 1) (1 / ((t ^ 2 + 1) * √(t ^ 2 + 1))) t := by
  refine ((hasDerivAt_id t).div (hasDerivAt_smoothAbs (by norm_num) t)
    (by rw [smoothAbs_def]; positivity)).congr_deriv ?_
  have hs : √(t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos_of_pos (by positivity)).ne'
  simp only [smoothAbs_def, smoothAbsDeriv_def, one_pow, id_eq]
  field_simp [hs]; rw [Real.sq_sqrt (by positivity)]; ring

/-- Concrete non-vacuity and non-degeneracy witness inhabiting `AssReg`, the single-layer
regularity theorems (`contDiff_populationRisk_one`, `lipschitzOnWith_fderiv_populationRisk_one`),
and the joint differentiability hypothesis for `hasFDerivAt_populationRisk` and
`exists_gradLayer_bound`, with 1D pseudo-Huber loss, `dims = ![2, 1]`, `ε = 1 / 2`, `b = 2`,
`δ = 1 / 2`, linear activation, `π = δ_{((1, 0), 0)}`, and distinct risk values on the compact
weight box. -/
theorem networkRegularity_witness :
    let dims : Fin 2 → ℕ := ![2, 1]
    let π : Measure (EuclideanSpace ℝ (Fin (dims 0)) ×
        EuclideanSpace ℝ (Fin (dims (Fin.last 1)))) :=
      Measure.dirac (WithLp.toLp 2 ![1, 0], (0 : EuclideanSpace ℝ (Fin 1)))
    let loss : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u y ↦ smoothAbs 1 (u 0 - y 0)
    let σ : ActivationTuple 1 := fun _ z ↦ z
    Nonempty (AssReg π loss (1 / 2) (1 / 2) σ 2) ∧
      ContDiff ℝ 1 (populationRisk π loss (1 / 2) 2 (1 / 2) σ) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K
        (fderiv ℝ (populationRisk π loss (1 / 2) 2 (1 / 2) σ)) (CompactWeightBox dims 2)) ∧
      (∀ W : WeightTuple dims, ∀ᵐ p ∂π,
        DifferentiableAt ℝ (fun W' ↦ networkForward (1 / 2) 2 (1 / 2) σ W' p.1) W) ∧
      ∃ W₁ ∈ CompactWeightBox dims 2, ∃ W₂ ∈ CompactWeightBox dims 2,
        populationRisk π loss (1 / 2) 2 (1 / 2) σ W₁ ≠
          populationRisk π loss (1 / 2) 2 (1 / 2) σ W₂ := by
  intro dims π loss σ
  have : ∀ k : Fin 2, NeZero (dims k) := fun k ↦ by fin_cases k <;> exact ⟨by decide⟩
  let E1 := EuclideanSpace ℝ (Fin 1); let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let subL := p0.comp (ContinuousLinearMap.fst ℝ E1 E1) - p0.comp (ContinuousLinearMap.snd ℝ E1 E1)
  have hsubL : ‖subL‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun q ↦ by
    have h1 : |q.1 0| ≤ ‖q‖ := le_trans (by simpa using PiLp.norm_apply_le q.1 0) (le_max_left _ _)
    have h2 : |q.2 0| ≤ ‖q‖ := le_trans (by simpa using PiLp.norm_apply_le q.2 0) (le_max_right _ _)
    change |q.1 0 - q.2 0| ≤ 2 * ‖q‖; linarith [abs_sub (q.1 0) (q.2 0)]
  have hloss : Function.uncurry loss = fun q : E1 × E1 ↦ smoothAbs 1 (subL q) := rfl
  let x₀ : EuclideanSpace ℝ (Fin (dims 0)) := WithLp.toLp 2 ![1, 0]
  have hreg : AssReg π loss (1 / 2) (1 / 2) σ 2 :=
    { isProb := inferInstance, R := 1, hR := zero_le_one
      ae_support := (ae_dirac_iff (((isClosed_le ((lipschitzWith_vecMaxNorm _).continuous.comp
        continuous_fst) continuous_const).inter (isClosed_le ((lipschitzWith_vecMaxNorm
        _).continuous.comp continuous_snd) continuous_const)).measurableSet)).mpr ⟨by
          change vecMaxNorm x₀ ≤ 1; rw [vecMaxNorm_le_iff zero_le_one]
          change ∀ j : Fin 2, |x₀ j| ≤ 1; intro j; fin_cases j <;> simp [x₀], by
          change vecMaxNorm (0 : EuclideanSpace ℝ (Fin 1)) ≤ 1
          rw [vecMaxNorm_le_iff zero_le_one]; intro j; fin_cases j; simp⟩
      loss_contDiff := hloss ▸
        ((contDiff_smoothAbs (by norm_num : (1 : ℝ) ≠ 0)).of_le (by simp)).comp subL.contDiff
      L1 := 1, hL1 := zero_le_one, L2 := 4, hL2 := by norm_num
      loss_hessian_le := by
        change ∀ q : E1 × E1, ‖iteratedFDeriv ℝ 2 (Function.uncurry loss) q‖ ≤ 4; intro q
        have hfd1 : fderiv ℝ (Function.uncurry loss) = fun p ↦ (smoothAbsDeriv 1 (subL p)) • subL :=
          funext fun p ↦ by rw [hloss]; exact ((hasDerivAt_smoothAbs (by norm_num)
            (subL p)).comp_hasFDerivAt p subL.hasFDerivAt).fderiv
        have hfd2 : HasFDerivAt (fderiv ℝ (Function.uncurry loss))
            (((1 / ((subL q ^ 2 + 1) * √(subL q ^ 2 + 1))) • subL).smulRight subL) q := by
          rw [hfd1]; exact ((hasDerivAt_smoothAbsDeriv_one (subL q)).comp_hasFDerivAt q
            subL.hasFDerivAt).smul_const subL
        refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
        rw [iteratedFDeriv_two_apply, hfd2.fderiv]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          Fin.prod_univ_two, Real.norm_eq_abs, abs_mul]
        have hcoef : |1 / ((subL q ^ 2 + 1) * √(subL q ^ 2 + 1))| ≤ 1 := by
          rw [abs_of_pos (by positivity), div_le_one (by positivity)]
          exact one_le_mul_of_one_le_of_one_le (by nlinarith) ((by simp : (1 : ℝ) = √1).trans_le
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg (subL q)])))
        have hm (k : Fin 2) : |subL (m k)| ≤ 2 * ‖m k‖ := le_trans (by
          simpa [Real.norm_eq_abs] using subL.le_opNorm (m k))
          (mul_le_mul_of_nonneg_right hsubL (norm_nonneg _))
        calc _ ≤ 1 * (2 * ‖m 0‖) * (2 * ‖m 1‖) := by
              gcongr
              · exact hm 0
              · exact hm 1
          _ = 4 * (‖m 0‖ * ‖m 1‖) := by ring
      loss_grad_le := by
        change ∀ u y : E1, ‖fderiv ℝ (fun u' : E1 ↦ loss u' y) u‖ ≤ 1 * (1 + ‖u‖); intro u y
        have hfd := (hasDerivAt_smoothAbs (by norm_num : (1 : ℝ) ≠ 0) (u 0 - y 0)).comp_hasFDerivAt
          u ((p0.hasFDerivAt).sub_const (y 0))
        rw [show (fun u' : E1 ↦ loss u' y) = smoothAbs 1 ∘ fun u' ↦ p0 u' - y 0 from rfl,
          hfd.fderiv, norm_smul, Real.norm_eq_abs]
        have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [Real.norm_eq_abs, one_mul]; exact PiLp.norm_apply_le v 0
        linarith [mul_le_mul (abs_smoothAbsDeriv_le_one 1 (u 0 - y 0)) hp0 (norm_nonneg _)
          zero_le_one, norm_nonneg u]
      act_contDiff := fun _ ↦ contDiff_id, A := fun _ ↦ 1, hA := fun _ ↦ zero_le_one
      C := fun _ ↦ 1, hC := fun _ ↦ zero_le_one, D := fun _ ↦ 1, hD := fun _ ↦ zero_le_one
      act_deriv_le := fun _ z ↦ by simp [σ], act_deriv2_le := fun ℓ z ↦ by simp [σ]
      act_growth_le := fun _ z ↦ by dsimp [σ]; linarith [abs_nonneg z]
      hMstar := by norm_num, hε := by norm_num, hδ := by norm_num }
  have hdiff_all (W : WeightTuple dims) :
      ∀ᵐ p ∂π, DifferentiableAt ℝ (fun W' ↦ networkForward (1 / 2) 2 (1 / 2) σ W' p.1) W :=
    Eventually.of_forall fun p ↦ by
      rw [show (fun W' : WeightTuple dims ↦ networkForward (1 / 2) 2 (1 / 2) σ W' p.1) =
          fun W' ↦ layerOneCore (1 / 2) σ
            (weightToFlat dims W', smoothActQuant (1 / 2) 2 (1 / 2) p.1) from funext fun W' ↦ by
        rw [← networkForward_one_eq_layerOneCore, LinearIsometryEquiv.symm_apply_apply]]
      exact (((contDiff_layerOneCore (dims := dims) (by norm_num)
        (hreg.act_contDiff 0)).differentiable (by decide)).differentiableAt.comp _
        ((weightToFlat dims).hasFDerivAt.differentiableAt.prodMk (differentiableAt_const _)))
  let W₁ : WeightTuple dims := fun _ ↦ 0
  let W₂ : WeightTuple dims := fun _ ↦ Matrix.of fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else -1
  have hW₁_mem : W₁ ∈ CompactWeightBox dims 2 := fun ℓ ↦ by
    rw [maxEntryNorm_le_iff (by norm_num)]; intro i j; simp [W₁]
  have hW₂_mem : W₂ ∈ CompactWeightBox dims 2 := fun ℓ ↦ by
    rw [maxEntryNorm_le_iff (by norm_num)]; intro i j; dsimp [W₂]; split_ifs <;> norm_num
  have hR_eq (W : WeightTuple dims) :
      populationRisk π loss (1 / 2) 2 (1 / 2) σ W =
        smoothAbs 1 (networkForward (1 / 2) 2 (1 / 2) σ W x₀ 0) := by
    change ∫ p, loss (networkForward (1 / 2) 2 (1 / 2) σ W p.1) p.2 ∂π = _
    rw [integral_dirac]; simp only [loss, PiLp.zero_apply, sub_zero]; rfl
  have hf₁ : networkForward (1 / 2) 2 (1 / 2) σ W₁ x₀ 0 = 0 := by
    rw [networkForward_def]
    change (prefixForward (1 / 2) 2 (1 / 2) σ W₁ (Fin.succ 0) x₀) 0 = 0
    rw [prefixForward_succ]
    change (smoothedBitLinearLayer (1 / 2) 2 (1 / 2) (σ 0) (W₁ 0)
      (prefixForward (1 / 2) 2 (1 / 2) σ W₁ 0 x₀)) 0 = 0
    rw [prefixForward_zero, smoothedBitLinearLayer_apply]
    simp [σ, W₁, Matrix.mulVec, dotProduct]
  have hmean₂ : layerMean (dims 1) (dims 0) (W₂ 0) = 0 := by
    change ((1 : ℕ) * (2 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, ∑ j : Fin 2,
      (if (j : ℕ) = 0 then (1 : ℝ) else -1) = 0
    simp [Fin.sum_univ_two]
  have hproj₂ (j : Fin 2) :
      zeroMeanProj 1 2 (W₂ 0) 0 j = if (j : ℕ) = 0 then (1 : ℝ) else -1 :=
    (zeroMeanProj_apply 1 2 (W₂ 0) 0 j).trans (by
      rw [show layerMean 1 2 (W₂ 0) = 0 from hmean₂, sub_zero]; rfl)
  have hβ₂ : 0 < smoothL1Scale (1 / 2) (W₂ 0) := by
    rw [smoothL1Scale_def]
    refine mul_pos (by simp [dims])
      (Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
        Finset.univ_nonempty)
    rw [smoothAbs_def]; exact Real.sqrt_pos_of_pos (by positivity)
  have htanh_pos : 0 < Real.tanh (2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    refine div_pos ?_ (Real.cosh_pos 2)
    have hexp : Real.exp (-2 : ℝ) < Real.exp (2 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hq_lt :
      smoothActQuant (1 / 2) 2 (1 / 2) x₀ 1 < smoothActQuant (1 / 2) 2 (1 / 2) x₀ 0 := by
    simp only [smoothActQuant_apply, smoothClip_def, logisticSigmoid_def, quantRange_def]
    have hγ : 0 < absmaxScale (1 / 2) x₀ := absmaxScale_pos (by norm_num) x₀
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    rw [hx0, hx1]
    have harg : (0 / absmaxScale (1 / 2) x₀ * (2 : ℝ) ^ (2 - 1) - (-(2 : ℝ) ^ (2 - 1) + 1 / 2)) /
        (1 / 2) <
        (1 / absmaxScale (1 / 2) x₀ * (2 : ℝ) ^ (2 - 1) - (-(2 : ℝ) ^ (2 - 1) + 1 / 2)) /
        (1 / 2) := by
      have h1 : (0 : ℝ) / absmaxScale (1 / 2) x₀ < 1 / absmaxScale (1 / 2) x₀ :=
        div_lt_div_of_pos_right zero_lt_one hγ
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 - 1) := by positivity
      nlinarith
    have hinv : (1 + Real.exp (-((0 / absmaxScale (1 / 2) x₀ * (2 : ℝ) ^ (2 - 1) -
          (-(2 : ℝ) ^ (2 - 1) + 1 / 2)) / (1 / 2))))⁻¹ <
        (1 + Real.exp (-((1 / absmaxScale (1 / 2) x₀ * (2 : ℝ) ^ (2 - 1) -
          (-(2 : ℝ) ^ (2 - 1) + 1 / 2)) / (1 / 2))))⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg harg)])
    have hcoef : (0 : ℝ) < (2 : ℝ) ^ (2 - 1) - 1 / 2 - (-(2 : ℝ) ^ (2 - 1) + 1 / 2) := by norm_num
    nlinarith
  have hf₂_pos : 0 < networkForward (1 / 2) 2 (1 / 2) σ W₂ x₀ 0 := by
    rw [networkForward_def]
    change 0 < (prefixForward (1 / 2) 2 (1 / 2) σ W₂ (Fin.succ 0) x₀) 0
    rw [prefixForward_succ]
    change 0 < (smoothedBitLinearLayer (1 / 2) 2 (1 / 2) (σ 0) (W₂ 0)
      (prefixForward (1 / 2) 2 (1 / 2) σ W₂ 0 x₀)) 0
    rw [prefixForward_zero, smoothedBitLinearLayer_apply]
    change 0 < ∑ j : Fin 2, smoothL1Scale (1 / 2) (W₂ 0) *
      smoothSign (1 / 2) (zeroMeanProj 1 2 (W₂ 0) 0 j) *
      smoothActQuant (1 / 2) 2 (1 / 2) x₀ j
    rw [Fin.sum_univ_two, hproj₂ 0, hproj₂ 1]
    have h1 : smoothSign (1 / 2) 1 = Real.tanh 2 := by rw [smoothSign_def]; norm_num
    have h2 : smoothSign (1 / 2) (-1) = -Real.tanh 2 := by rw [smoothSign_neg, h1]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, h1, h2]
    change 0 < smoothL1Scale (1 / 2) (W₂ 0) * Real.tanh 2 *
      smoothActQuant (1 / 2) 2 (1 / 2) x₀ 0 +
      smoothL1Scale (1 / 2) (W₂ 0) * -Real.tanh 2 * smoothActQuant (1 / 2) 2 (1 / 2) x₀ 1
    nlinarith [mul_pos hβ₂ htanh_pos]
  have hR_ne : populationRisk π loss (1 / 2) 2 (1 / 2) σ W₁ ≠
      populationRisk π loss (1 / 2) 2 (1 / 2) σ W₂ := by
    rw [hR_eq, hR_eq, hf₁, smoothAbs_def, smoothAbs_def]
    exact ne_of_lt (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  exact ⟨⟨hreg⟩, contDiff_populationRisk_one 2 hreg,
    lipschitzOnWith_fderiv_populationRisk_one 2 hreg 2, hdiff_all,
    ⟨W₁, hW₁_mem, W₂, hW₂_mem, hR_ne⟩⟩

end
end
end Papers.arxiv_2509_00133
