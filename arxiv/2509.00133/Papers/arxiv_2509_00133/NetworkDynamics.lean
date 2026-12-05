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

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_00133.SmoothQuantizers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deep BitNet Architecture, Forward Lipschitz Bounds, Gradients, and Constraint Preservation

This module formalizes Section 2.3 (`def:architecture`, `eq:layer0`, `eq:layer-ell`,
`eq:network-output`, `eq:gd`), Section 3 (`ass:reg`, `lem:lipschitz-forward`), Appendix A.1
(`lem:constraint-preserve`), and Appendix B (`eq:grad-decomp`, `lem:grad-bound`) of Dongwon
Kim and Dongseok Lee, *Latent-Space Mean-Field Theory for Deep BitNet-like Training: Constrained
Gradient Flows with Smooth Quantization and STE Limits* (`arXiv:2509.00133v1`).

## Main declarations

* `WeightTuple`, `ActivationTuple`, `smoothedBitLinearLayer`, `prefixForward`, `networkForward`,
  `populationRisk`: `L`-layer smoothed BitNet forward recursion and population risk functional.
* `CompactWeightBox`, `norm_toLp_mulVec_le_frobenius`, `norm_smoothedBitLinearLayer_sub_le`,
  `exists_lipschitz_networkForward`, `abs_populationRisk_sub_le`: inductive forward Lipschitz
  estimate and risk Lipschitz continuity on the compact weight box `K` (`lem:lipschitz-forward`).
* `norm_fderiv_populationRisk_le`: population-risk gradient norm bound (`lem:grad-bound`).
* `gradLayer`, `gdStep`, `layerMean_gdStep`, `hasDerivAt_layerMean_curve`,
  `smoothedBitLinearLayer_add_smul_onesMatrix`, `networkForward_update_add_smul_onesMatrix`,
  `layerMean_gradLayer_eq_zero`, `gdStep_mem_meanConstraintSet`: discrete and continuous
  layer-mean evolution identities (`lem:constraint-preserve`) and invariance of affine
  mean-constraint hyperplanes `ℋ^{(ℓ)}_c`.

## Source correspondence

* Section 2.3 (`def:architecture`, `eq:layer0`–`eq:network-output`, `eq:gd`, lines 321–351):
  `WeightTuple`, `ActivationTuple`, `smoothedBitLinearLayer`, `prefixForward`, `networkForward`,
  `populationRisk`, `gdStep`.
* Section 3 (`ass:reg`, `lem:lipschitz-forward`, lines 354–493): `CompactWeightBox`,
  `norm_smoothedBitLinearLayer_sub_le`, `exists_lipschitz_networkForward`,
  `abs_populationRisk_sub_le` (see also `NetworkRegularity` and `SmoothnessCounterexample`).
* Appendix A.1 (`lem:constraint-preserve`, lines 1011–1028): `layerMean_gdStep`,
  `hasDerivAt_layerMean_curve`, `layerMean_gradLayer_eq_zero`, `gdStep_mem_meanConstraintSet`.
* Appendix B (`eq:grad-decomp`, `lem:grad-bound`, lines 1203–1223):
  `norm_fderiv_populationRisk_le` (and the network-level chain-rule and gradient-bound theorems
  `hasFDerivAt_populationRisk`, `exists_gradLayer_bound` in `NetworkRegularity`).

## Formalization Notes

* **Statement discrepancy in Lemma 3.1 (`lem:lipschitz-forward`, `main.tex` line 378) and
  Lemma B.1 (`lem:grad-bound`, `main.tex` line 1218) (`arXiv:2509.00133v1`)**: The source states
  that under Assumption 3.1, `W ↦ ℛ_ε(W)` is `C^1` on `K` with locally Lipschitz gradient
  `∇ ℛ_ε`. In Definition 2.2 (`main.tex` line 266), `γ_ε(x) = max{ε, ‖x‖_∞}` has corners where
  `‖x‖_∞ = ε` or where coordinates tie in magnitude. For `L = 1`, `h^{(0)}(x) = x` is
  independent of `W`, so `W ↦ f_W(x)` is `C^∞` (`contDiff_networkForward_one`). For `L = 2` with
  linear activations `σ^{(ℓ)}(z) = z`, smooth loss satisfying `(R2)`, and Dirac
  data `π = δ_{(1, 0)}`, `W ↦ f_W(1)` and `W ↦ ℛ_ε(W)` fail to be differentiable where
  `‖h^{(1)}(1)‖_∞ = ε` (`not_differentiableAt_networkForward_depthTwo_witness` and
  `not_differentiableAt_depthTwo_assReg_witness` in `SmoothnessCounterexample`). The Lipschitz
  estimate of Lemma 3.1 holds unconditionally for all `L` (`exists_lipschitz_networkForward`), and
  the gradient bound of Lemma B.1 holds wherever `W ↦ f_W(x)` is differentiable
  (`exists_gradLayer_bound` in `NetworkRegularity`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2509_00133

private lemma cast_mul_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < (n * m : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (NeZero.pos m))

/-! ### Deep BitNet architecture, forward recursion, and population risk (Section 2.3) -/

/-- Dependent tuple of layer weight matrices `W^{(ℓ)} ∈ ℝ^{n_ℓ × m_ℓ}` (`m_ℓ = dims ℓ`,
`n_ℓ = dims (ℓ + 1)`) for an `L`-layer BitNet network. -/
abbrev WeightTuple {L : ℕ} (dims : Fin (L + 1) → ℕ) : Type :=
  ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.succ)) (Fin (dims ℓ.castSucc)) ℝ

/-- Tuple of componentwise scalar activation functions `σ^{(ℓ)} : ℝ → ℝ` across `L` layers. -/
abbrev ActivationTuple (L : ℕ) : Type := Fin L → ℝ → ℝ

/-- Single smoothed BitLinear layer map
`h^{(ℓ)}(x)_i = σ^{(ℓ)}((β_ε(W^{(ℓ)}) W̃_ε(W^{(ℓ)}) Quant_ε^{(b)}(x))_i)` (`eq:layer-ell`). -/
def smoothedBitLinearLayer {n m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    σ (((smoothL1Scale ε W • smoothedQuantWeight ε W).mulVec (smoothActQuant ε b δ x).ofLp) i)

theorem smoothedBitLinearLayer_def {n m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    smoothedBitLinearLayer ε b δ σ W x =
      WithLp.toLp 2 fun i ↦
        σ (((smoothL1Scale ε W • smoothedQuantWeight ε W).mulVec
          (smoothActQuant ε b δ x).ofLp) i) := rfl

@[simp, grind =]
theorem smoothedBitLinearLayer_apply {n m : ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    smoothedBitLinearLayer ε b δ σ W x i =
      σ (((smoothL1Scale ε W • smoothedQuantWeight ε W).mulVec
        (smoothActQuant ε b δ x).ofLp) i) := rfl

/-- Recursive intermediate activation `h^{(k)}(x)` (`k : Fin (L + 1)`) of an `L`-layer smoothed
BitNet network (`eq:layer0`, `eq:layer-ell`). -/
def prefixForward {L : ℕ} {dims : Fin (L + 1) → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple L) (W : WeightTuple dims) :
    ∀ k : Fin (L + 1), EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (dims k)) :=
  Fin.induction id fun ℓ prev x ↦ smoothedBitLinearLayer ε b δ (σ ℓ) (W ℓ) (prev x)

@[simp]
theorem prefixForward_zero {L : ℕ} {dims : Fin (L + 1) → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple L) (W : WeightTuple dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    prefixForward ε b δ σ W 0 x = x := rfl

@[simp]
theorem prefixForward_succ {L : ℕ} {dims : Fin (L + 1) → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple L) (W : WeightTuple dims) (ℓ : Fin L)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    prefixForward ε b δ σ W ℓ.succ x =
      smoothedBitLinearLayer ε b δ (σ ℓ) (W ℓ) (prefixForward ε b δ σ W ℓ.castSucc x) := by
  simp [prefixForward]

/-- Full `L`-layer smoothed BitNet output `f_W(x) = h^{(L)}(x)` (`eq:network-output`). -/
def networkForward {L : ℕ} {dims : Fin (L + 1) → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple L) (W : WeightTuple dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims (Fin.last L))) :=
  prefixForward ε b δ σ W (Fin.last L) x

theorem networkForward_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (ε : ℝ) (b : ℕ) (δ : ℝ)
    (σ : ActivationTuple L) (W : WeightTuple dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    networkForward ε b δ σ W x = prefixForward ε b δ σ W (Fin.last L) x := rfl

/-- Population risk `ℛ_ε(W) = 𝔼_{(X, Y) ~ π}[ℓ(f_W(X), Y)]` (`main.tex` line 343). -/
def populationRisk {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (W : WeightTuple dims) : ℝ :=
  ∫ p, loss (networkForward ε b δ σ W p.1) p.2 ∂π

theorem populationRisk_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (W : WeightTuple dims) :
    populationRisk π loss ε b δ σ W = ∫ p, loss (networkForward ε b δ σ W p.1) p.2 ∂π := rfl

/-! ### Forward Lipschitz bounds on the compact weight box (Lemma 3.1) -/

/-- Compact weight box `K = {W : ∀ ℓ, ‖W^{(ℓ)}‖_∞ ≤ M_★}` (`ass:reg`(R4)). -/
def CompactWeightBox {L : ℕ} (dims : Fin (L + 1) → ℕ) (Mstar : ℝ) : Set (WeightTuple dims) :=
  {W | ∀ ℓ, maxEntryNorm (W ℓ) ≤ Mstar}

theorem compactWeightBox_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (Mstar : ℝ) :
    CompactWeightBox dims Mstar = {W | ∀ ℓ, maxEntryNorm (W ℓ) ≤ Mstar} := rfl

@[simp, grind =]
theorem mem_compactWeightBox_iff {L : ℕ} {dims : Fin (L + 1) → ℕ} {Mstar : ℝ}
    {W : WeightTuple dims} :
    W ∈ CompactWeightBox dims Mstar ↔ ∀ ℓ, maxEntryNorm (W ℓ) ≤ Mstar := Iff.rfl

/-- Frobenius matrix-vector norm bound `‖A v‖_2 ≤ ‖A‖_F ‖v‖_2`. -/
theorem norm_toLp_mulVec_le_frobenius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (A.mulVec v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, frobenius_norm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |A i j|) (fun j ↦ |v j|)
  simp only [sq_abs] at hcs
  have hsq_rhs : (√(∑ j : Fin m, (A i j) ^ 2) * √(∑ j : Fin m, (v j) ^ 2)) ^ 2 =
      (∑ j : Fin m, (A i j) ^ 2) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ← sq_abs]
  have habs_le : |∑ j : Fin m, A i j * v j| ≤
      √(∑ j : Fin m, (A i j) ^ 2) * √(∑ j : Fin m, (v j) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hcs)
  exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans_eq hsq_rhs

/-- Single-layer Lipschitz estimate for `smoothedBitLinearLayer` in `(W, x)` on the compact box
`maxEntryNorm W ≤ M_★`. -/
theorem norm_smoothedBitLinearLayer_sub_le {n m : ℕ} [NeZero n] [NeZero m]
    {ε : ℝ} (hε : 0 < ε) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hσ : ∀ z z', |σ z - σ z'| ≤ C * |z - z'|)
    {Mstar : ℝ} {W W' : Matrix (Fin n) (Fin m) ℝ}
    (hW : maxEntryNorm W ≤ Mstar)
    (x x' : EuclideanSpace ℝ (Fin m)) :
    ‖smoothedBitLinearLayer ε b δ σ W x - smoothedBitLinearLayer ε b δ σ W' x'‖ ≤
      C * (√(m : ℝ) * quantRange b +
          √((2 * Mstar) ^ 2 + ε ^ 2) * ε⁻¹ * √(m : ℝ) * quantRange b) * ‖W - W'‖ +
        C * √((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) *
          (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2)) * ‖x - x'‖ := by
  let β := smoothL1Scale ε W
  let β' := smoothL1Scale ε W'
  let Wt := smoothedQuantWeight ε W
  let Wt' := smoothedQuantWeight ε W'
  let q := smoothActQuant ε b δ x
  let q' := smoothActQuant ε b δ x'
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((β • Wt).mulVec q.ofLp)
  let u' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((β' • Wt').mulVec q'.ofLp)
  have hCβ : β ≤ √((2 * Mstar) ^ 2 + ε ^ 2) := smoothL1Scale_le_of_maxEntryNorm_le ε hW
  have hβ_nn : 0 ≤ β := smoothL1Scale_nonneg ε W
  have hCβ_nn : 0 ≤ √((2 * Mstar) ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
  have hWt_norm : ‖Wt‖ ≤ √(n * m : ℝ) := norm_smoothedQuantWeight_le ε W
  have hWt'_norm : ‖Wt'‖ ≤ √(n * m : ℝ) := norm_smoothedQuantWeight_le ε W'
  have hq'_norm : ‖q'‖ ≤ √(m : ℝ) * quantRange b := norm_smoothActQuant_le ε b hδ x'
  have hu_diff : u - u' =
      WithLp.toLp 2 (((β - β') • Wt').mulVec q'.ofLp) +
      WithLp.toLp 2 ((β • (Wt - Wt')).mulVec q'.ofLp) +
      WithLp.toLp 2 ((β • Wt).mulVec (q - q').ofLp) := by
    ext i
    simp only [u, u', PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec,
      Matrix.sub_apply, Matrix.smul_apply, dotProduct, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnm_pos : 0 < √(n * m : ℝ) := Real.sqrt_pos_of_pos (cast_mul_pos n m)
  have ht1 : ‖(WithLp.toLp 2 (((β - β') • Wt').mulVec q'.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      (√(m : ℝ) * quantRange b) * ‖W - W'‖ := by
    refine (norm_toLp_mulVec_le_frobenius _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |β - β'| * ‖Wt'‖ * ‖q'‖
        ≤ ((√(n * m : ℝ))⁻¹ * ‖W - W'‖) * √(n * m : ℝ) * (√(m : ℝ) * quantRange b) := by
          gcongr
          exact abs_smoothL1Scale_sub_le ε W W'
      _ = ((√(n * m : ℝ))⁻¹ * √(n * m : ℝ)) * (√(m : ℝ) * quantRange b) * ‖W - W'‖ := by ring
      _ = (√(m : ℝ) * quantRange b) * ‖W - W'‖ := by
          rw [inv_mul_cancel₀ hnm_pos.ne', one_mul]
  have ht2 : ‖(WithLp.toLp 2 ((β • (Wt - Wt')).mulVec q'.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      (√((2 * Mstar) ^ 2 + ε ^ 2) * ε⁻¹ * √(m : ℝ) * quantRange b) * ‖W - W'‖ := by
    refine (norm_toLp_mulVec_le_frobenius _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nn]
    calc
      β * ‖Wt - Wt'‖ * ‖q'‖
        ≤ √((2 * Mstar) ^ 2 + ε ^ 2) * (ε⁻¹ * ‖W - W'‖) * (√(m : ℝ) * quantRange b) := by
          gcongr
          exact norm_smoothedQuantWeight_sub_le hε W W'
      _ = (√((2 * Mstar) ^ 2 + ε ^ 2) * ε⁻¹ * √(m : ℝ) * quantRange b) * ‖W - W'‖ := by ring
  have ht3 : ‖(WithLp.toLp 2 ((β • Wt).mulVec (q - q').ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      (√((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) *
        (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2))) * ‖x - x'‖ := by
    refine (norm_toLp_mulVec_le_frobenius _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nn]
    calc
      β * ‖Wt‖ * ‖q - q'‖
        ≤ √((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) *
            ((|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2)) * ‖x - x'‖) := by
          gcongr
          exact norm_smoothActQuant_sub_le hε b δ x x'
      _ = (√((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) *
            (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2))) * ‖x - x'‖ := by
          ring
  have hu_bound : ‖u - u'‖ ≤
      (√(m : ℝ) * quantRange b +
        √((2 * Mstar) ^ 2 + ε ^ 2) * ε⁻¹ * √(m : ℝ) * quantRange b) * ‖W - W'‖ +
      (√((2 * Mstar) ^ 2 + ε ^ 2) * √(n * m : ℝ) *
        (|quantRange b - δ| * quantRange b * (1 + √(m : ℝ)) / (2 * ε ^ 2))) * ‖x - x'‖ := by
    let t1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((β - β') • Wt').mulVec q'.ofLp)
    let t2 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((β • (Wt - Wt')).mulVec q'.ofLp)
    let t3 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((β • Wt).mulVec (q - q').ofLp)
    rw [hu_diff]
    linarith [norm_add_le (t1 + t2) t3, norm_add_le t1 t2]
  have hlayer : ‖smoothedBitLinearLayer ε b δ σ W x - smoothedBitLinearLayer ε b δ σ W' x'‖ ≤
      C * ‖u - u'‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)),
      EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, smoothedBitLinearLayer_apply, smoothedBitLinearLayer_apply,
      ← sq_abs (σ _ - σ _), ← sq_abs ((u - u') i), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hσ _ _) 2
  refine hlayer.trans ((mul_le_mul_of_nonneg_left hu_bound hC0).trans_eq ?_)
  ring

/-- Global forward Lipschitzness on `CompactWeightBox dims M_★` for arbitrary depth `L`
(`lem:lipschitz-forward`, line 374): for fixed `ε > 0`, `b`, `δ ∈ (0, 1)`, `M_★`, and Lipschitz
activations `σ`, there exists `L_fwd ≥ 0` such that
`‖f_W(x) - f_{W'}(x)‖_2 ≤ L_fwd ∑_{ℓ=1}^L ‖W^{(ℓ)} - W'^{(ℓ)}‖_F` for all `x` and `W, W' ∈ K`. -/
theorem exists_lipschitz_networkForward {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    {ε : ℝ} (hε : 0 < ε) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ActivationTuple L} {C : Fin L → ℝ} (hC0 : ∀ ℓ, 0 ≤ C ℓ)
    (hσ : ∀ ℓ z z', |σ ℓ z - σ ℓ z'| ≤ C ℓ * |z - z'|) (Mstar : ℝ) :
    ∃ Lfwd : ℝ, 0 ≤ Lfwd ∧ ∀ (x : EuclideanSpace ℝ (Fin (dims 0)))
      {W W' : WeightTuple dims}, W ∈ CompactWeightBox dims Mstar →
      W' ∈ CompactWeightBox dims Mstar →
      ‖networkForward ε b δ σ W x - networkForward ε b δ σ W' x‖ ≤
        Lfwd * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := by
  have hprefix : ∀ k : Fin (L + 1), ∃ Lk : ℝ, 0 ≤ Lk ∧
      ∀ (x : EuclideanSpace ℝ (Fin (dims 0))) {W W' : WeightTuple dims},
        W ∈ CompactWeightBox dims Mstar → W' ∈ CompactWeightBox dims Mstar →
        ‖prefixForward ε b δ σ W k x - prefixForward ε b δ σ W' k x‖ ≤
          Lk * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := by
    refine Fin.induction ?_ ?_
    · refine ⟨0, le_rfl, fun x W W' _ _ ↦ ?_⟩
      simp
    · intro ℓ ⟨Lprev, hLprev0, hprev⟩
      let A := C ℓ * (√(dims ℓ.castSucc : ℝ) * quantRange b +
        √((2 * Mstar) ^ 2 + ε ^ 2) * ε⁻¹ * √(dims ℓ.castSucc : ℝ) * quantRange b)
      let B := C ℓ * √((2 * Mstar) ^ 2 + ε ^ 2) * √(dims ℓ.succ * dims ℓ.castSucc : ℝ) *
        (|quantRange b - δ| * quantRange b * (1 + √(dims ℓ.castSucc : ℝ)) / (2 * ε ^ 2))
      have hq_nn : 0 ≤ quantRange b := (quantRange_pos b).le
      have hA0 : 0 ≤ A := mul_nonneg (hC0 ℓ) (by positivity)
      have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (hC0 ℓ) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (by positivity)
      refine ⟨A + B * Lprev, add_nonneg hA0 (mul_nonneg hB0 hLprev0), fun x W W' hW hW' ↦ ?_⟩
      rw [prefixForward_succ, prefixForward_succ]
      have hstep := norm_smoothedBitLinearLayer_sub_le (W' := W' ℓ) hε b hδ (hC0 ℓ) (hσ ℓ) (hW ℓ)
        (prefixForward ε b δ σ W ℓ.castSucc x) (prefixForward ε b δ σ W' ℓ.castSucc x)
      have hsingle : ‖W ℓ - W' ℓ‖ ≤ ∑ j : Fin L, ‖W j - W' j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (W j - W' j)) (Finset.mem_univ ℓ)
      have hsum_nn : 0 ≤ ∑ j : Fin L, ‖W j - W' j‖ :=
        Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      calc
        ‖smoothedBitLinearLayer ε b δ (σ ℓ) (W ℓ) (prefixForward ε b δ σ W ℓ.castSucc x) -
            smoothedBitLinearLayer ε b δ (σ ℓ) (W' ℓ) (prefixForward ε b δ σ W' ℓ.castSucc x)‖
          ≤ A * ‖W ℓ - W' ℓ‖ +
              B * ‖prefixForward ε b δ σ W ℓ.castSucc x -
                prefixForward ε b δ σ W' ℓ.castSucc x‖ := hstep
        _ ≤ A * ∑ j : Fin L, ‖W j - W' j‖ +
              B * (Lprev * ∑ j : Fin L, ‖W j - W' j‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hsingle hA0)
              (mul_le_mul_of_nonneg_left (hprev x hW hW') hB0)
        _ = (A + B * Lprev) * ∑ j : Fin L, ‖W j - W' j‖ := by ring
  simpa only [networkForward_def] using hprefix (Fin.last L)

/-- Global Lipschitz bound for `populationRisk` on `CompactWeightBox dims M_★` under a
globally Lipschitz loss and probability data law `π`. -/
theorem abs_populationRisk_sub_le {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    [IsProbabilityMeasure π]
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {Lloss : ℝ} (hLloss0 : 0 ≤ Lloss)
    (hloss : ∀ u u' y, |loss u y - loss u' y| ≤ Lloss * ‖u - u'‖)
    {ε : ℝ} (hε : 0 < ε) (b : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {σ : ActivationTuple L} {C : Fin L → ℝ} (hC0 : ∀ ℓ, 0 ≤ C ℓ)
    (hσ : ∀ ℓ z z', |σ ℓ z - σ ℓ z'| ≤ C ℓ * |z - z'|) (Mstar : ℝ) :
    ∃ Lrisk : ℝ, 0 ≤ Lrisk ∧ ∀ {W W' : WeightTuple dims},
      W ∈ CompactWeightBox dims Mstar → W' ∈ CompactWeightBox dims Mstar →
      Integrable (fun p ↦ loss (networkForward ε b δ σ W p.1) p.2) π →
      Integrable (fun p ↦ loss (networkForward ε b δ σ W' p.1) p.2) π →
      |populationRisk π loss ε b δ σ W - populationRisk π loss ε b δ σ W'| ≤
        Lrisk * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := by
  obtain ⟨Lfwd, hLfwd0, hfwd⟩ :=
    exists_lipschitz_networkForward (dims := dims) hε b hδ hC0 hσ Mstar
  refine ⟨Lloss * Lfwd, mul_nonneg hLloss0 hLfwd0, fun {W W'} hW hW' hint hint' ↦ ?_⟩
  rw [populationRisk_def, populationRisk_def, ← integral_sub hint hint']
  have hpt : ∀ p : EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L))),
      |loss (networkForward ε b δ σ W p.1) p.2 - loss (networkForward ε b δ σ W' p.1) p.2| ≤
        (Lloss * Lfwd) * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := fun p ↦ by
    calc
      |loss (networkForward ε b δ σ W p.1) p.2 - loss (networkForward ε b δ σ W' p.1) p.2|
        ≤ Lloss * ‖networkForward ε b δ σ W p.1 - networkForward ε b δ σ W' p.1‖ :=
          hloss _ _ p.2
      _ ≤ Lloss * (Lfwd * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖) :=
          mul_le_mul_of_nonneg_left (hfwd p.1 hW hW') hLloss0
      _ = (Lloss * Lfwd) * ∑ ℓ : Fin L, ‖W ℓ - W' ℓ‖ := by ring
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hint.sub hint').norm (integrable_const _) hpt).trans_eq ?_)
  simp [Measure.real]

/-! ### Layerwise derivatives and population-risk gradient bound (Appendix B) -/

/-- Uniform gradient bound for `populationRisk` (`lem:grad-bound`, line 1213): whenever
`W ↦ networkForward ε b δ σ W p.1` is Fréchet differentiable at `W` with Jacobian norm bounded by
`C_jac` for `π`-a.e. `p`, and `loss (·) p.2` is differentiable with gradient norm bounded by
`L_1 (1 + ‖f_W(p.1)‖_2)`, the expected gradient norm satisfies
`‖∫ p, (Dl p).comp (Df p.1) ∂π‖ ≤ L_1 * C_jac * (1 + ∫ p, ‖f_W(p.1)‖_2 ∂π)`. -/
theorem norm_fderiv_populationRisk_le {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    [IsProbabilityMeasure π]
    {loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ}
    {L1 Cjac : ℝ} (hL1 : 0 ≤ L1)
    (f : E → EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (dims (Fin.last L))))
    (W : E)
    (hDf_bd : ∀ᵐ p ∂π, ‖fderiv ℝ (fun W' : E ↦ f W' p.1) W‖ ≤ Cjac)
    (hDl_bd : ∀ᵐ p ∂π,
      ‖fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)‖ ≤ L1 * (1 + ‖f W p.1‖))
    (hint_norm : Integrable (fun p ↦ ‖f W p.1‖) π)
    (hder_int : Integrable (fun p ↦
      (fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)).comp
        (fderiv ℝ (fun W' : E ↦ f W' p.1) W)) π) :
    ‖∫ p, (fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)).comp
        (fderiv ℝ (fun W' : E ↦ f W' p.1) W) ∂π‖ ≤
      L1 * Cjac * (1 + ∫ p, ‖f W p.1‖ ∂π) := by
  have hbd_ae : ∀ᵐ p ∂π,
      ‖(fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)).comp
        (fderiv ℝ (fun W' : E ↦ f W' p.1) W)‖ ≤
      (L1 * Cjac) * (1 + ‖f W p.1‖) := by
    filter_upwards [hDf_bd, hDl_bd] with p h1 h2
    calc
      ‖(fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)).comp
          (fderiv ℝ (fun W' : E ↦ f W' p.1) W)‖
        ≤ ‖fderiv ℝ (fun u ↦ loss u p.2) (f W p.1)‖ *
            ‖fderiv ℝ (fun W' : E ↦ f W' p.1) W‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L1 * (1 + ‖f W p.1‖)) * Cjac :=
          mul_le_mul h2 h1 (norm_nonneg _) (mul_nonneg hL1 (by positivity))
      _ = (L1 * Cjac) * (1 + ‖f W p.1‖) := by ring
  have hint_rhs : Integrable (fun p ↦ (L1 * Cjac) * (1 + ‖f W p.1‖)) π :=
    ((integrable_const (1 : ℝ)).add hint_norm).const_mul (L1 * Cjac)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hder_int.norm hint_rhs hbd_ae).trans_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_norm]
  simp [Measure.real]

/-! ### Gradient descent and constraint preservation (Appendix A.1, Lemma A.1) -/

/-- Layerwise gradient matrix `(∇_{W^{(ℓ)}} ℛ_ε(W))_{ij}` extracted via directional Fréchet
derivatives along basis matrices `Pi.single ℓ (Matrix.single i j 1)`. -/
def gradLayer {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L)
    (W : WeightTuple dims) (ℓ : Fin L) :
    Matrix (Fin (dims ℓ.succ)) (Fin (dims ℓ.castSucc)) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (populationRisk π loss ε b δ σ) W (Pi.single ℓ (Matrix.single i j 1))

theorem gradLayer_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L)
    (W : WeightTuple dims) (ℓ : Fin L) :
    gradLayer π loss ε b δ σ W ℓ =
      Matrix.of fun i j ↦
        fderiv ℝ (populationRisk π loss ε b δ σ) W (Pi.single ℓ (Matrix.single i j 1)) := rfl

@[simp, grind =]
theorem gradLayer_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L)
    (W : WeightTuple dims) (ℓ : Fin L) (i : Fin (dims ℓ.succ)) (j : Fin (dims ℓ.castSucc)) :
    gradLayer π loss ε b δ σ W ℓ i j =
      fderiv ℝ (populationRisk π loss ε b δ σ) W (Pi.single ℓ (Matrix.single i j 1)) := rfl

/-- Discrete-time gradient descent step `W^{(ℓ)}(k + 1) = W^{(ℓ)}(k) - η ∇_{W^{(ℓ)}} ℛ_ε(W(k))`
(`eq:gd`, line 348). -/
def gdStep {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (η : ℝ)
    (W : WeightTuple dims) : WeightTuple dims :=
  fun ℓ ↦ W ℓ - η • gradLayer π loss ε b δ σ W ℓ

theorem gdStep_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (η : ℝ)
    (W : WeightTuple dims) :
    gdStep π loss ε b δ σ η W = fun ℓ ↦ W ℓ - η • gradLayer π loss ε b δ σ W ℓ := rfl

@[simp, grind =]
theorem gdStep_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (η : ℝ)
    (W : WeightTuple dims) (ℓ : Fin L) :
    gdStep π loss ε b δ σ η W ℓ = W ℓ - η • gradLayer π loss ε b δ σ W ℓ := rfl

/-- Discrete layer-mean evolution identity (`lem:constraint-preserve`, line 1014):
`Ψ^{(ℓ)}(W^{(ℓ)}(k + 1)) = Ψ^{(ℓ)}(W^{(ℓ)}(k)) - η Ψ^{(ℓ)}(∇_{W^{(ℓ)}} ℛ_ε(W(k)))`. -/
theorem layerMean_gdStep {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (η : ℝ)
    (W : WeightTuple dims) (ℓ : Fin L) :
    layerMean (dims ℓ.succ) (dims ℓ.castSucc) (gdStep π loss ε b δ σ η W ℓ) =
      layerMean (dims ℓ.succ) (dims ℓ.castSucc) (W ℓ) -
        η * layerMean (dims ℓ.succ) (dims ℓ.castSucc) (gradLayer π loss ε b δ σ W ℓ) := by
  rw [gdStep_apply, map_sub, map_smul, smul_eq_mul]

/-- Continuous-time layer-mean derivative identity (`lem:constraint-preserve`, line 1018):
`(d / dt) Ψ^{(ℓ)}(W^{(ℓ)}(t)) = Ψ^{(ℓ)}(dW^{(ℓ)}(t) / dt)`. -/
theorem hasDerivAt_layerMean_curve {n m : ℕ}
    {W : ℝ → Matrix (Fin n) (Fin m) ℝ} {W' : Matrix (Fin n) (Fin m) ℝ} {t : ℝ}
    (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s ↦ layerMean n m (W s)) (layerMean n m W') t := by
  have hsum : ∀ A : Matrix (Fin n) (Fin m) ℝ,
      layerMean n m A = (n * m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, A i j := fun _ ↦ rfl
  simp_rw [hsum]
  refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul _
  let pi : (Fin n → Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.proj (R := ℝ) i
  let pj : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have hi : HasDerivAt (fun s ↦ W s i) (W' i) t := pi.hasFDerivAt.comp_hasDerivAt t hW
  exact pj.hasFDerivAt.comp_hasDerivAt t hi

/-- Translation invariance of `smoothedBitLinearLayer` under adding `c • onesMatrix n m` to
`W` when `[NeZero n] [NeZero m]`. -/
theorem smoothedBitLinearLayer_add_smul_onesMatrix {n m : ℕ} [NeZero n] [NeZero m]
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ℝ → ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    smoothedBitLinearLayer ε b δ σ (W + c • onesMatrix n m) x =
      smoothedBitLinearLayer ε b δ σ W x := by
  ext i
  simp only [smoothedBitLinearLayer_apply, smoothL1Scale_def, smoothedQuantWeight_def,
    zeroMeanProj_add_smul_onesMatrix]

/-- Translation invariance of `networkForward` along `c • onesMatrix` in any layer `ℓ`. -/
theorem networkForward_update_add_smul_onesMatrix {L : ℕ} {dims : Fin (L + 1) → ℕ}
    [∀ k, NeZero (dims k)] (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L)
    (W : WeightTuple dims) (ℓ : Fin L) (c : ℝ) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    networkForward ε b δ σ (Function.update W ℓ (W ℓ + c • onesMatrix _ _)) x =
      networkForward ε b δ σ W x := by
  have hprefix : ∀ k : Fin (L + 1),
      prefixForward ε b δ σ (Function.update W ℓ (W ℓ + c • onesMatrix _ _)) k x =
        prefixForward ε b δ σ W k x := by
    refine Fin.induction rfl fun j ih ↦ ?_
    rw [prefixForward_succ, prefixForward_succ, ih]
    by_cases hj : j = ℓ
    · subst hj; simp [smoothedBitLinearLayer_add_smul_onesMatrix]
    · simp [Function.update_of_ne hj]
  exact hprefix (Fin.last L)

/-- Because `populationRisk` is invariant under shifting `W ℓ` by `c • onesMatrix`, the layer
mean of `gradLayer ... W ℓ` vanishes identically whenever `populationRisk` is differentiable
at `W`, so gradient descent preserves every affine hyperplane `meanConstraintSet _ _ c`. -/
theorem layerMean_gradLayer_eq_zero {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L)
    {W : WeightTuple dims} (hdiff : DifferentiableAt ℝ (populationRisk π loss ε b δ σ) W)
    (ℓ : Fin L) :
    layerMean (dims ℓ.succ) (dims ℓ.castSucc) (gradLayer π loss ε b δ σ W ℓ) = 0 := by
  let E : WeightTuple dims := Pi.single ℓ (onesMatrix (dims ℓ.succ) (dims ℓ.castSucc))
  have hconst : ∀ c : ℝ,
      populationRisk π loss ε b δ σ (W + c • E) = populationRisk π loss ε b δ σ W := fun c ↦ by
    have hupd : W + c • E = Function.update W ℓ (W ℓ + c • onesMatrix _ _) := by
      ext j i k
      by_cases hj : j = ℓ
      · subst hj; simp [E]
      · simp [E, hj]
    rw [hupd]
    simp only [populationRisk_def, networkForward_update_add_smul_onesMatrix]
  have hline : HasDerivAt (fun c : ℝ ↦ W + c • E) E 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const E).congr_deriv (one_smul ℝ E)).const_add W
  have hd0 : deriv (fun c : ℝ ↦ populationRisk π loss ε b δ σ (W + c • E)) 0 = 0 := by
    simp [hconst]
  have hdiff0 : HasFDerivAt (populationRisk π loss ε b δ σ)
      (fderiv ℝ (populationRisk π loss ε b δ σ) W) (W + (0 : ℝ) • E) := by
    convert hdiff.hasFDerivAt using 1
    simp
  have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hline
  have hdir : fderiv ℝ (populationRisk π loss ε b δ σ) W E = 0 :=
    hcomp.deriv.symm.trans (by simpa [Function.comp_def] using hd0)
  have hdecomp : E = ∑ i : Fin (dims ℓ.succ), ∑ j : Fin (dims ℓ.castSucc),
      (Pi.single ℓ (Matrix.single i j (1 : ℝ)) : WeightTuple dims) := by
    ext j' i' k'
    by_cases hj' : j' = ℓ
    · subst hj'
      simp only [E, Pi.single_eq_same, onesMatrix_apply]
      rw [Finset.sum_apply]
      simp_rw [Finset.sum_apply, Pi.single_eq_same]
      rw [Matrix.sum_apply]
      simp_rw [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i'] <;> simp
    · simp [E, hj']
  have hlin_sum : fderiv ℝ (populationRisk π loss ε b δ σ) W E =
      ∑ i : Fin (dims ℓ.succ), ∑ j : Fin (dims ℓ.castSucc), gradLayer π loss ε b δ σ W ℓ i j := by
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; rfl
  rw [layerMean_apply, ← hlin_sum, hdir, mul_zero]

/-- Invariance of the affine mean-constraint hyperplane `meanConstraintSet _ _ c` under discrete
gradient descent steps. -/
theorem gdStep_mem_meanConstraintSet {L : ℕ} {dims : Fin (L + 1) → ℕ} [∀ k, NeZero (dims k)]
    (π : Measure (EuclideanSpace ℝ (Fin (dims 0)) × EuclideanSpace ℝ (Fin (dims (Fin.last L)))))
    (loss : EuclideanSpace ℝ (Fin (dims (Fin.last L))) →
      EuclideanSpace ℝ (Fin (dims (Fin.last L))) → ℝ)
    (ε : ℝ) (b : ℕ) (δ : ℝ) (σ : ActivationTuple L) (η : ℝ)
    {W : WeightTuple dims} (hdiff : DifferentiableAt ℝ (populationRisk π loss ε b δ σ) W)
    (ℓ : Fin L) {c : ℝ} (hW : W ℓ ∈ meanConstraintSet _ _ c) :
    gdStep π loss ε b δ σ η W ℓ ∈ meanConstraintSet _ _ c := by
  rw [mem_meanConstraintSet_iff, layerMean_gdStep, layerMean_gradLayer_eq_zero _ _ _ _ _ _ hdiff ℓ,
    mul_zero, sub_zero]
  exact hW

end Papers.arxiv_2509_00133
