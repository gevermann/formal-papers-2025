module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Steffen and Mark Cannon, "Deep Learning Model Predictive Control for Deep Brain
Stimulation in Parkinson's Disease", arXiv:2504.00618v2 (2025-09-07),
https://arxiv.org/abs/2504.00618v2. Original paper copyright (c) 2025 Sebastian Steffen and Mark
Cannon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2504.00618/README.md.
-/

public import Papers.arxiv_2504_00618.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Subgradient and Fréchet Jacobian Calculus for ReLU Input Convex Neural Networks

Forward-mode Jacobian and convex subgradient calculus for `Optimization.Ficnn` and
`Dynamics.IcnnPair` with `Real.relu` activations, supporting the partial linearization of Section
III.B (`arXiv:2504.00618v2`):

1. **ReLU piecewise-linear derivative and global subgradient**: `Optimization.reluSlope`, global
   subgradient inequality `Optimization.relu_subgrad_le`, and local exact affine agreement away from
   `0` (`Optimization.relu_eq_affine_eventually`).
2. **FICNN forward-mode Jacobian and subgradients**: `Optimization.Ficnn.reluHiddenJac`,
   `Optimization.Ficnn.reluOutJac`, `Optimization.Ficnn.reluScalarSubgrad`, unconditional global
   convex tangent lower bounds under `IsNonnegWeights` (`evalHidden_subgrad_le`, `eval_subgrad_le`,
   `evalScalar_subgrad_le`), local exactness (`evalHidden_eq_affine_eventually`,
   `evalScalar_eq_affine_eventually`), and exact Fréchet derivatives at nonvanishing pre-activation
   points (`hasFDerivAt_eval_relu`, `hasFDerivAt_evalScalar_relu`).
3. **Difference-of-ICNN (`IcnnPair`) and control-horizon partial Jacobians**: `IcnnPair.posGrad`,
   `IcnnPair.negGrad`, `IcnnPair.posControlGrad`, `IcnnPair.negControlGrad`, global convexity bounds
   along control horizons (`evalPos_control_subgrad_le`, `evalNeg_control_subgrad_le`), and smooth
   Fréchet differentiability (`hasFDerivAt_evalPos_control`, `hasFDerivAt_evalNeg_control`,
   `hasFDerivAt_eval_control`).
4. **Concrete non-vacuity and kink witnesses**: smooth and non-smooth `IcnnPair` witnesses showing
   both exact `HasFDerivAt` at `IsSmoothAt` points and validity of `evalPos_subgrad_le` at a ReLU
   kink (`¬ IsSmoothAt`).

## Main declarations

- `Optimization.reluSlope`, `Optimization.reluSlope_def`, `Optimization.relu_subgrad_le`,
  `Optimization.relu_eq_affine_eventually`, `Optimization.dotProductCLM`,
  `Optimization.dotProductCLM_apply`.
- `Optimization.Ficnn.reluHiddenJac`, `Optimization.Ficnn.reluOutJac`,
  `Optimization.Ficnn.reluScalarSubgrad`, `Optimization.Ficnn.evalHidden_subgrad_le`,
  `Optimization.Ficnn.eval_subgrad_le`, `Optimization.Ficnn.evalScalar_subgrad_le`,
  `Optimization.Ficnn.evalScalar_eq_affine_eventually`,
  `Optimization.Ficnn.hasFDerivAt_eval_relu`, `Optimization.Ficnn.hasFDerivAt_evalScalar_relu`.
- `Dynamics.IcnnPair.posGrad`, `Dynamics.IcnnPair.negGrad`, `Dynamics.IcnnPair.evalPos_subgrad_le`,
  `Dynamics.IcnnPair.evalNeg_subgrad_le`, `Dynamics.IcnnPair.hasFDerivAt_evalPos`,
  `Dynamics.IcnnPair.hasFDerivAt_evalNeg`, `Dynamics.IcnnPair.hasFDerivAt_eval`,
  `Dynamics.IcnnPair.eval_eq_affine_eventually`, `Dynamics.IcnnPair.posControlGrad`,
  `Dynamics.IcnnPair.negControlGrad`, `Dynamics.IcnnPair.evalPos_control_subgrad_le`,
  `Dynamics.IcnnPair.evalNeg_control_subgrad_le`, `Dynamics.IcnnPair.hasFDerivAt_evalPos_control`,
  `Dynamics.IcnnPair.hasFDerivAt_evalNeg_control`, `Dynamics.IcnnPair.hasFDerivAt_eval_control`.
- `Dynamics.exists_icnnPair_smooth_and_kink_subgrad_witness`.

## Source correspondence

- Section III.B (`arXiv:2504.00618v2`, lines 179–189):
  - Partial Jacobians `f'_{i,1}(z_k, u^0_{k:k+i-1})` and `f'_{i,2}(z_k, u^0_{k:k+i-1})`:
    `Dynamics.IcnnPair.posControlGrad`, `Dynamics.IcnnPair.negControlGrad`,
    `Dynamics.IcnnPair.hasFDerivAt_evalPos_control`,
    `Dynamics.IcnnPair.hasFDerivAt_evalNeg_control`,
    `Dynamics.IcnnPair.evalPos_control_subgrad_le`,
    `Dynamics.IcnnPair.evalNeg_control_subgrad_le`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2504_00618

namespace Optimization

/-! ### 1. ReLU Subgradient Slope, Local Affine Exactness, and Linear Maps -/

section ReluHelpers

/-- Right-continuous subgradient slope of `Real.relu`: `1` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
noncomputable def reluSlope (a : ℝ) : ℝ := if 0 < a then 1 else 0

theorem reluSlope_def (a : ℝ) : reluSlope a = if 0 < a then 1 else 0 := rfl

@[simp, grind =]
theorem reluSlope_of_pos {a : ℝ} (ha : 0 < a) : reluSlope a = 1 := by simp [reluSlope_def, ha]

@[simp, grind =]
theorem reluSlope_of_nonpos {a : ℝ} (ha : a ≤ 0) : reluSlope a = 0 := by
  simp [reluSlope_def, not_lt.mpr ha]

/-- Nonnegativity of `reluSlope`. -/
theorem reluSlope_nonneg (a : ℝ) : 0 ≤ reluSlope a := by
  by_cases ha : 0 < a <;> simp [reluSlope_def, ha]

/-- Upper bound `reluSlope a ≤ 1`. -/
theorem reluSlope_le_one (a : ℝ) : reluSlope a ≤ 1 := by
  by_cases ha : 0 < a <;> simp [reluSlope_def, ha]

/-- Global convex subgradient inequality for `Real.relu` at every `a, b : ℝ`. -/
theorem relu_subgrad_le (a b : ℝ) : Real.relu a + reluSlope a * (b - a) ≤ Real.relu b := by
  by_cases ha : 0 < a
  · rw [reluSlope_of_pos ha, Real.relu_of_nonneg ha.le, one_mul]
    linarith [Real.le_relu b]
  · rw [reluSlope_of_nonpos (le_of_not_gt ha), Real.relu_of_nonpos (le_of_not_gt ha), zero_mul,
      add_zero]
    exact Real.relu_nonneg b

/-- Local exact affine equality for `Real.relu` on a neighborhood of any nonzero point `a ≠ 0`. -/
theorem relu_eq_affine_eventually {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, Real.relu b = Real.relu a + reluSlope a * (b - a) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · filter_upwards [Iio_mem_nhds hneg] with b hb
    rw [Real.relu_of_nonpos hb.le, Real.relu_of_nonpos hneg.le, reluSlope_of_nonpos hneg.le,
      zero_mul, add_zero]
  · filter_upwards [Ioi_mem_nhds hpos] with b hb
    rw [Real.relu_of_nonneg hb.le, Real.relu_of_nonneg hpos.le, reluSlope_of_pos hpos, one_mul]
    ring

/-- Continuous linear map `v ↦ dotProduct g v` on `Fin n → ℝ`. -/
noncomputable def dotProductCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  { toFun := fun v ↦ dotProduct g v
    map_add' := fun u v ↦ dotProduct_add g u v
    map_smul' := fun c v ↦ by simp [dotProduct_smul]
    cont := by
      simp only [dotProduct]
      fun_prop }

@[simp, grind =]
theorem dotProductCLM_apply {n : ℕ} (g v : Fin n → ℝ) :
    dotProductCLM g v = dotProduct g v := rfl

private lemma diagonal_mul_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (d : m → ℝ) (M : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    ((Matrix.diagonal d * M) *ᵥ v) i = d i * (M *ᵥ v) i := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

private lemma mulVec_mono_of_nonneg {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {u v : n → ℝ} (huv : ∀ j, u j ≤ v j) (i : m) :
    (A *ᵥ u) i ≤ (A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hA i j)

end ReluHelpers

/-! ### 2. FICNN ReLU Forward-Mode Jacobian, Subgradients, and Fréchet Differentiability -/

namespace Ficnn

section Calculus

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Forward-mode hidden-layer Jacobian matrices `J^{(l)} ∈ ℝ^{width(l) × nIn}` of a ReLU `Ficnn`
at input `x`, defined using `reluSlope` at each layer's pre-activations. -/
noncomputable def reluHiddenJac (net : _root_.Optimization.Ficnn nIn nOut width)
    (x : Fin nIn → ℝ) : (l : Fin (k + 1)) → Matrix (Fin (width l)) (Fin nIn) ℝ :=
  Fin.induction
    (Matrix.diagonal (fun i ↦ reluSlope (net.preAct Real.relu x 0 i)) * net.firstSkip)
    (fun l J ↦
      Matrix.diagonal (fun i ↦ reluSlope (net.preAct Real.relu x l.succ i)) *
        (net.interWeight l * J + net.interSkip l))

@[simp, grind =]
theorem reluHiddenJac_zero (net : _root_.Optimization.Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    reluHiddenJac net x 0 =
      Matrix.diagonal (fun i ↦ reluSlope (net.preAct Real.relu x 0 i)) * net.firstSkip :=
  Fin.induction_zero ..

@[simp, grind =]
theorem reluHiddenJac_succ (net : _root_.Optimization.Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (l : Fin k) :
    reluHiddenJac net x l.succ =
      Matrix.diagonal (fun i ↦ reluSlope (net.preAct Real.relu x l.succ i)) *
        (net.interWeight l * reluHiddenJac net x l.castSucc + net.interSkip l) :=
  Fin.induction_succ ..

/-- Output Jacobian matrix `J_{out} = W^{(L)} J^{(L-1)} + S^{(L)} ∈ ℝ^{nOut × nIn}` of a ReLU
`Ficnn` at `x`. -/
noncomputable def reluOutJac (net : _root_.Optimization.Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    Matrix (Fin nOut) (Fin nIn) ℝ :=
  net.outWeight * reluHiddenJac net x (Fin.last k) + net.outSkip

theorem reluOutJac_def (net : _root_.Optimization.Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    reluOutJac net x = net.outWeight * reluHiddenJac net x (Fin.last k) + net.outSkip := rfl

/-- Single-output convex subgradient vector `∇_x f(x) ∈ ℝ^{nIn}` extracted from row `0` of
`reluOutJac`. -/
noncomputable def reluScalarSubgrad (net : _root_.Optimization.Ficnn nIn 1 width)
    (x : Fin nIn → ℝ) : Fin nIn → ℝ :=
  fun j ↦ reluOutJac net x 0 j

theorem reluScalarSubgrad_def (net : _root_.Optimization.Ficnn nIn 1 width) (x : Fin nIn → ℝ) :
    reluScalarSubgrad net x = fun j ↦ reluOutJac net x 0 j := rfl

@[simp, grind =]
theorem dotProduct_reluScalarSubgrad (net : _root_.Optimization.Ficnn nIn 1 width)
    (x v : Fin nIn → ℝ) :
    dotProduct (reluScalarSubgrad net x) v = (reluOutJac net x *ᵥ v) 0 := rfl

/-- Hidden-layer subgradient inequality for a ReLU `Ficnn` with nonnegative inter-layer weights:
for all `x, y : Fin nIn → ℝ`, every hidden unit lies above its `reluHiddenJac` linearization. -/
theorem evalHidden_subgrad_le (net : _root_.Optimization.Ficnn nIn nOut width)
    (hW : net.IsNonnegWeights) (x y : Fin nIn → ℝ) (l : Fin (k + 1)) (i : Fin (width l)) :
    net.evalHidden Real.relu x l i + (reluHiddenJac net x l *ᵥ (y - x)) i ≤
      net.evalHidden Real.relu y l i := by
  have hW' := (_root_.Optimization.Ficnn.isNonnegWeights_iff net).mp hW
  induction l using Fin.induction with
  | zero =>
    have hpre_sub : (net.firstSkip *ᵥ (y - x)) i =
        net.preAct Real.relu y 0 i - net.preAct Real.relu x 0 i := by
      rw [_root_.Optimization.Ficnn.preAct_zero, _root_.Optimization.Ficnn.preAct_zero,
        Matrix.mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [_root_.Optimization.Ficnn.evalHidden_zero, _root_.Optimization.Ficnn.evalHidden_zero,
      reluHiddenJac_zero, diagonal_mul_mulVec, hpre_sub]
    simpa [_root_.Optimization.Ficnn.preAct_zero] using
      relu_subgrad_le (net.preAct Real.relu x 0 i) (net.preAct Real.relu y 0 i)
  | succ l ih =>
    have hmul_ih : (net.interWeight l *ᵥ (reluHiddenJac net x l.castSucc *ᵥ (y - x))) i ≤
        (net.interWeight l *ᵥ net.evalHidden Real.relu y l.castSucc -
          net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc) i := by
      rw [← Matrix.mulVec_sub]
      exact mulVec_mono_of_nonneg (hW'.1 l)
        (fun r ↦ by simpa only [Pi.sub_apply, le_sub_iff_add_le'] using ih r) i
    have hpre_le :
        ((net.interWeight l * reluHiddenJac net x l.castSucc + net.interSkip l) *ᵥ (y - x)) i ≤
          net.preAct Real.relu y l.succ i - net.preAct Real.relu x l.succ i := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, _root_.Optimization.Ficnn.preAct_succ,
        _root_.Optimization.Ficnn.preAct_succ, Matrix.mulVec_sub (net.interSkip l)]
      simp only [Pi.add_apply, Pi.sub_apply] at hmul_ih ⊢
      linarith
    have hslope := mul_le_mul_of_nonneg_left hpre_le
      (reluSlope_nonneg (net.preAct Real.relu x l.succ i))
    have hrelu := relu_subgrad_le (net.preAct Real.relu x l.succ i)
      (net.preAct Real.relu y l.succ i)
    rw [_root_.Optimization.Ficnn.evalHidden_succ, _root_.Optimization.Ficnn.evalHidden_succ,
      reluHiddenJac_succ, diagonal_mul_mulVec]
    have hx_eq : Real.relu ((net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc +
        net.interSkip l *ᵥ x + net.interBias l) i) = Real.relu (net.preAct Real.relu x l.succ i) :=
      by rw [_root_.Optimization.Ficnn.preAct_succ]
    have hy_eq : Real.relu ((net.interWeight l *ᵥ net.evalHidden Real.relu y l.castSucc +
        net.interSkip l *ᵥ y + net.interBias l) i) = Real.relu (net.preAct Real.relu y l.succ i) :=
      by rw [_root_.Optimization.Ficnn.preAct_succ]
    dsimp only
    rw [hx_eq, hy_eq]
    linarith

/-- Output-layer subgradient inequality for any multi-output ReLU `Ficnn` with nonnegative
weights: every output coordinate lies above its `reluOutJac` tangent hyperplane globally. -/
theorem eval_subgrad_le (net : _root_.Optimization.Ficnn nIn nOut width) (hW : net.IsNonnegWeights)
    (x y : Fin nIn → ℝ) (j : Fin nOut) :
    net.eval Real.relu x j + (reluOutJac net x *ᵥ (y - x)) j ≤ net.eval Real.relu y j := by
  have hW' := (_root_.Optimization.Ficnn.isNonnegWeights_iff net).mp hW
  have hhid : (net.outWeight *ᵥ (reluHiddenJac net x (Fin.last k) *ᵥ (y - x))) j ≤
      (net.outWeight *ᵥ net.evalHidden Real.relu y (Fin.last k) -
        net.outWeight *ᵥ net.evalHidden Real.relu x (Fin.last k)) j := by
    rw [← Matrix.mulVec_sub]
    exact mulVec_mono_of_nonneg hW'.2
      (fun r ↦ by
        simpa only [Pi.sub_apply, le_sub_iff_add_le'] using
          evalHidden_subgrad_le net hW x y (Fin.last k) r) j
  rw [_root_.Optimization.Ficnn.eval_apply, _root_.Optimization.Ficnn.eval_apply, reluOutJac_def,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub (net.outSkip)]
  simp only [Pi.add_apply, Pi.sub_apply] at hhid ⊢
  linarith

/-- Scalar subgradient inequality for a single-output ReLU `Ficnn` with nonnegative weights:
`reluScalarSubgrad net x` is a global convex subgradient of `net.evalScalar Real.relu` at `x`. -/
theorem evalScalar_subgrad_le (net : _root_.Optimization.Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (x y : Fin nIn → ℝ) :
    net.evalScalar Real.relu x + dotProduct (reluScalarSubgrad net x) (y - x) ≤
      net.evalScalar Real.relu y := by
  rw [_root_.Optimization.Ficnn.evalScalar_def, _root_.Optimization.Ficnn.evalScalar_def,
    dotProduct_reluScalarSubgrad]
  exact eval_subgrad_le net hW x y 0

private lemma continuous_evalHidden_relu (net : _root_.Optimization.Ficnn nIn nOut width)
    (l : Fin (k + 1)) :
    Continuous (fun z : Fin nIn → ℝ ↦ net.evalHidden Real.relu z l) := by
  induction l using Fin.induction with
  | zero =>
    refine continuous_pi fun i ↦ ?_
    rw [show (fun z ↦ net.evalHidden Real.relu z 0 i) =
        fun z ↦ Real.relu ((net.firstSkip *ᵥ z + net.firstBias) i) from funext fun z ↦ rfl]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  | succ l ih =>
    refine continuous_pi fun i ↦ ?_
    have hfn : (fun z ↦ net.evalHidden Real.relu z l.succ i) =
        fun z ↦ Real.relu ((net.interWeight l *ᵥ net.evalHidden Real.relu z l.castSucc +
          net.interSkip l *ᵥ z + net.interBias l) i) := funext fun z ↦ by
      rw [_root_.Optimization.Ficnn.evalHidden_succ]
    rw [hfn]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hcont_ih : ∀ r, Continuous (fun z ↦ net.evalHidden Real.relu z l.castSucc r) :=
      fun r ↦ (continuous_apply r).comp ih
    fun_prop

private lemma continuous_preAct_relu (net : _root_.Optimization.Ficnn nIn nOut width)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    Continuous (fun z : Fin nIn → ℝ ↦ net.preAct Real.relu z l i) := by
  cases l using Fin.cases with
  | zero =>
    have hfn : (fun z ↦ net.preAct Real.relu z 0 i) =
        fun z ↦ (net.firstSkip *ᵥ z + net.firstBias) i :=
      funext fun z ↦ congrFun (_root_.Optimization.Ficnn.preAct_zero net Real.relu z) i
    rw [hfn]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  | succ l =>
    have hfn : (fun z ↦ net.preAct Real.relu z l.succ i) =
        fun z ↦ (net.interWeight l *ᵥ net.evalHidden Real.relu z l.castSucc +
          net.interSkip l *ᵥ z + net.interBias l) i :=
      funext fun z ↦ congrFun (_root_.Optimization.Ficnn.preAct_succ net Real.relu z l) i
    rw [hfn]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hcont_ih : ∀ r, Continuous (fun z ↦ net.evalHidden Real.relu z l.castSucc r) :=
      fun r ↦ (continuous_apply r).comp (continuous_evalHidden_relu net l.castSucc)
    fun_prop

/-- Local exact affine equality for hidden layers of a ReLU `Ficnn` near any point `x` where
all hidden pre-activations are nonzero. -/
theorem evalHidden_eq_affine_eventually (net : _root_.Optimization.Ficnn nIn nOut width)
    {x : Fin nIn → ℝ}
    (hsmooth : ∀ (l : Fin (k + 1)) (i : Fin (width l)), net.preAct Real.relu x l i ≠ 0)
    (l : Fin (k + 1)) :
    ∀ᶠ z in 𝓝 x,
      net.evalHidden Real.relu z l =
        net.evalHidden Real.relu x l + reluHiddenJac net x l *ᵥ (z - x) := by
  induction l using Fin.induction with
  | zero =>
    have hev : ∀ i : Fin (width 0), ∀ᶠ z in 𝓝 x,
        net.evalHidden Real.relu z 0 i =
          net.evalHidden Real.relu x 0 i + (reluHiddenJac net x 0 *ᵥ (z - x)) i := fun i ↦ by
      have hcont := (continuous_preAct_relu net 0 i).continuousAt (x := x)
      have hrel := hcont.eventually (relu_eq_affine_eventually (hsmooth 0 i))
      filter_upwards [hrel] with z hz
      have hsub : net.preAct Real.relu z 0 i - net.preAct Real.relu x 0 i =
          (net.firstSkip *ᵥ (z - x)) i := by
        rw [_root_.Optimization.Ficnn.preAct_zero, _root_.Optimization.Ficnn.preAct_zero,
          Matrix.mulVec_sub]
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [_root_.Optimization.Ficnn.evalHidden_zero, _root_.Optimization.Ficnn.evalHidden_zero,
        reluHiddenJac_zero, diagonal_mul_mulVec, ← hsub]
      simpa [_root_.Optimization.Ficnn.preAct_zero] using hz
    filter_upwards [Filter.eventually_all.mpr hev] with z hz
    funext i
    exact hz i
  | succ l ih =>
    have hev : ∀ i : Fin (width l.succ), ∀ᶠ z in 𝓝 x,
        net.evalHidden Real.relu z l.succ i =
          net.evalHidden Real.relu x l.succ i +
            (reluHiddenJac net x l.succ *ᵥ (z - x)) i := fun i ↦ by
      have hcont := (continuous_preAct_relu net l.succ i).continuousAt (x := x)
      have hrel := hcont.eventually (relu_eq_affine_eventually (hsmooth l.succ i))
      filter_upwards [ih, hrel] with z hz_ih hz_rel
      have hpre_sub : net.preAct Real.relu z l.succ i - net.preAct Real.relu x l.succ i =
          ((net.interWeight l * reluHiddenJac net x l.castSucc + net.interSkip l) *ᵥ
            (z - x)) i := by
        rw [_root_.Optimization.Ficnn.preAct_succ, _root_.Optimization.Ficnn.preAct_succ, hz_ih,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec,
          Matrix.mulVec_sub (net.interSkip l)]
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [_root_.Optimization.Ficnn.evalHidden_succ, _root_.Optimization.Ficnn.evalHidden_succ,
        reluHiddenJac_succ, diagonal_mul_mulVec, ← hpre_sub]
      simpa [_root_.Optimization.Ficnn.preAct_succ] using hz_rel
    filter_upwards [Filter.eventually_all.mpr hev] with z hz
    funext i
    exact hz i

/-- Local exact affine equality for `net.eval Real.relu` near any point `x` where all hidden
pre-activations are nonzero. -/
theorem eval_eq_affine_eventually (net : _root_.Optimization.Ficnn nIn nOut width)
    {x : Fin nIn → ℝ}
    (hsmooth : ∀ (l : Fin (k + 1)) (i : Fin (width l)), net.preAct Real.relu x l i ≠ 0) :
    ∀ᶠ z in 𝓝 x,
      net.eval Real.relu z = net.eval Real.relu x + reluOutJac net x *ᵥ (z - x) := by
  filter_upwards [evalHidden_eq_affine_eventually net hsmooth (Fin.last k)] with z hz
  funext j
  rw [_root_.Optimization.Ficnn.eval_apply, Pi.add_apply (net.eval Real.relu x),
    _root_.Optimization.Ficnn.eval_apply, hz, reluOutJac_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub (net.outSkip)]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Local exact affine equality for `net.evalScalar Real.relu` near any point `x` where all hidden
pre-activations are nonzero. -/
theorem evalScalar_eq_affine_eventually (net : _root_.Optimization.Ficnn nIn 1 width)
    {x : Fin nIn → ℝ}
    (hsmooth : ∀ (l : Fin (k + 1)) (i : Fin (width l)), net.preAct Real.relu x l i ≠ 0) :
    ∀ᶠ z in 𝓝 x,
      net.evalScalar Real.relu z =
        net.evalScalar Real.relu x + dotProduct (reluScalarSubgrad net x) (z - x) := by
  filter_upwards [eval_eq_affine_eventually net hsmooth] with z hz
  rw [_root_.Optimization.Ficnn.evalScalar_def, _root_.Optimization.Ficnn.evalScalar_def,
    dotProduct_reluScalarSubgrad, hz, Pi.add_apply]

/-- Exact Fréchet differentiability of `net.eval Real.relu` at any point where all hidden
pre-activations are nonzero. -/
theorem hasFDerivAt_eval_relu (net : _root_.Optimization.Ficnn nIn nOut width) {x : Fin nIn → ℝ}
    (hsmooth : ∀ (l : Fin (k + 1)) (i : Fin (width l)), net.preAct Real.relu x l i ≠ 0) :
    HasFDerivAt (fun z ↦ net.eval Real.relu z)
      ((reluOutJac net x).mulVecLin.toContinuousLinearMap) x := by
  let L : (Fin nIn → ℝ) →L[ℝ] (Fin nOut → ℝ) := (reluOutJac net x).mulVecLin.toContinuousLinearMap
  have haff : HasFDerivAt (fun z ↦ net.eval Real.relu x + L (z - x)) L x := by
    have hlin : HasFDerivAt (fun z ↦ L (z - x)) L x := by
      simpa [ContinuousLinearMap.comp_id] using
        L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    exact hlin.const_add (net.eval Real.relu x)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [eval_eq_affine_eventually net hsmooth] with z hz
  simpa [L, Matrix.mulVecLin_apply] using hz

/-- Exact Fréchet differentiability of `net.evalScalar Real.relu` at any point where all hidden
pre-activations are nonzero, with derivative `dotProductCLM (reluScalarSubgrad net x)`. -/
theorem hasFDerivAt_evalScalar_relu (net : _root_.Optimization.Ficnn nIn 1 width)
    {x : Fin nIn → ℝ}
    (hsmooth : ∀ (l : Fin (k + 1)) (i : Fin (width l)), net.preAct Real.relu x l i ≠ 0) :
    HasFDerivAt (fun z ↦ net.evalScalar Real.relu z)
      (dotProductCLM (reluScalarSubgrad net x)) x := by
  let L : (Fin nIn → ℝ) →L[ℝ] ℝ := dotProductCLM (reluScalarSubgrad net x)
  have haff : HasFDerivAt (fun z ↦ net.evalScalar Real.relu x + L (z - x)) L x := by
    have hlin : HasFDerivAt (fun z ↦ L (z - x)) L x :=
      (L.hasFDerivAt.sub_const (L x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ map_sub L z x)
    exact hlin.const_add (net.evalScalar Real.relu x)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [evalScalar_eq_affine_eventually net hsmooth] with z hz
  simpa [L, dotProductCLM_apply] using hz

end Calculus

end Ficnn

end Optimization

/-! ### 3. `Dynamics.IcnnPair` Gradients, Subgradients, and Horizon-Slice Jacobians -/

namespace Dynamics

namespace IcnnPair

section FullInputCalculus

variable {nIn : ℕ}

/-- Forward-mode subgradient vector of the positive component `p.posNet` at `x`. -/
noncomputable def posGrad (p : IcnnPair nIn) (x : Fin nIn → ℝ) : Fin nIn → ℝ :=
  Optimization.Ficnn.reluScalarSubgrad p.posNet x

theorem posGrad_def (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.posGrad x = Optimization.Ficnn.reluScalarSubgrad p.posNet x := rfl

/-- Forward-mode subgradient vector of the negative component `p.negNet` at `x`. -/
noncomputable def negGrad (p : IcnnPair nIn) (x : Fin nIn → ℝ) : Fin nIn → ℝ :=
  Optimization.Ficnn.reluScalarSubgrad p.negNet x

theorem negGrad_def (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.negGrad x = Optimization.Ficnn.reluScalarSubgrad p.negNet x := rfl

/-- Global convex tangent inequality for `p.evalPos` at any point `x` when `p.IsConvex`. -/
theorem evalPos_subgrad_le (p : IcnnPair nIn) (hp : p.IsConvex) (x y : Fin nIn → ℝ) :
    p.evalPos x + dotProduct (p.posGrad x) (y - x) ≤ p.evalPos y := by
  rw [evalPos_apply, evalPos_apply, posGrad_def]
  exact Optimization.Ficnn.evalScalar_subgrad_le p.posNet ((isConvex_iff p).mp hp).1 x y

/-- Global convex tangent inequality for `p.evalNeg` at any point `x` when `p.IsConvex`. -/
theorem evalNeg_subgrad_le (p : IcnnPair nIn) (hp : p.IsConvex) (x y : Fin nIn → ℝ) :
    p.evalNeg x + dotProduct (p.negGrad x) (y - x) ≤ p.evalNeg y := by
  rw [evalNeg_apply, evalNeg_apply, negGrad_def]
  exact Optimization.Ficnn.evalScalar_subgrad_le p.negNet ((isConvex_iff p).mp hp).2 x y

/-- Exact Fréchet differentiability of `p.evalPos` whenever `p.IsSmoothAt x`. -/
theorem hasFDerivAt_evalPos (p : IcnnPair nIn) {x : Fin nIn → ℝ} (hs : p.IsSmoothAt x) :
    HasFDerivAt p.evalPos (Optimization.dotProductCLM (p.posGrad x)) x := by
  rw [evalPos_def, posGrad_def]
  exact Optimization.Ficnn.hasFDerivAt_evalScalar_relu p.posNet ((isSmoothAt_iff p x).mp hs).1

/-- Exact Fréchet differentiability of `p.evalNeg` whenever `p.IsSmoothAt x`. -/
theorem hasFDerivAt_evalNeg (p : IcnnPair nIn) {x : Fin nIn → ℝ} (hs : p.IsSmoothAt x) :
    HasFDerivAt p.evalNeg (Optimization.dotProductCLM (p.negGrad x)) x := by
  rw [evalNeg_def, negGrad_def]
  exact Optimization.Ficnn.hasFDerivAt_evalScalar_relu p.negNet ((isSmoothAt_iff p x).mp hs).2

/-- Exact Fréchet differentiability of `p.eval` whenever `p.IsSmoothAt x`. -/
theorem hasFDerivAt_eval (p : IcnnPair nIn) {x : Fin nIn → ℝ} (hs : p.IsSmoothAt x) :
    HasFDerivAt p.eval (Optimization.dotProductCLM (p.posGrad x - p.negGrad x)) x := by
  have hsub : Optimization.dotProductCLM (p.posGrad x) -
      Optimization.dotProductCLM (p.negGrad x) =
      Optimization.dotProductCLM (p.posGrad x - p.negGrad x) := by
    ext v
    simp [Optimization.dotProductCLM_apply, sub_dotProduct]
  rw [eval_def, ← hsub]
  exact (p.hasFDerivAt_evalPos hs).sub (p.hasFDerivAt_evalNeg hs)

/-- Local exact affine equality for `p.eval` near any point `x` satisfying `p.IsSmoothAt x`. -/
theorem eval_eq_affine_eventually (p : IcnnPair nIn) {x : Fin nIn → ℝ} (hs : p.IsSmoothAt x) :
    ∀ᶠ y in 𝓝 x, p.eval y = p.eval x + dotProduct (p.posGrad x - p.negGrad x) (y - x) := by
  have hs' := (isSmoothAt_iff p x).mp hs
  filter_upwards [Optimization.Ficnn.evalScalar_eq_affine_eventually p.posNet hs'.1,
    Optimization.Ficnn.evalScalar_eq_affine_eventually p.negNet hs'.2] with y hy1 hy2
  rw [eval_apply, eval_apply, evalPos_apply, evalNeg_apply, evalPos_apply, evalNeg_apply,
    posGrad_def, negGrad_def, hy1, hy2, sub_dotProduct]
  ring

end FullInputCalculus

section ControlSliceCalculus

private lemma dotProduct_predictorInput_sub {nZ N : ℕ} (i : Fin N)
    (g : Fin (nZ + (i.1 + 1)) → ℝ) (z : Fin nZ → ℝ) (u u0 : Fin N → ℝ) :
    dotProduct g (predictorInput z u i - predictorInput z u0 i) =
      dotProduct (fun j ↦ g (Fin.natAdd nZ j)) (horizonSlice (u - u0) i) := by
  rw [predictorInput_sub, predictorInput_def]
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Partial subgradient/Jacobian vector `∂f_{i,1}/∂u_{k:k+i-1}(z, u⁰)` of `posNet` with respect
to the future control prefix `horizonSlice u i`. -/
noncomputable def posControlGrad {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) : Fin (i.1 + 1) → ℝ :=
  fun j ↦ p.posGrad (predictorInput z u0 i) (Fin.natAdd nZ j)

theorem posControlGrad_def {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) :
    p.posControlGrad z u0 = fun j ↦ p.posGrad (predictorInput z u0 i) (Fin.natAdd nZ j) := rfl

/-- Partial subgradient/Jacobian vector `∂f_{i,2}/∂u_{k:k+i-1}(z, u⁰)` of `negNet` with respect
to the future control prefix `horizonSlice u i`. -/
noncomputable def negControlGrad {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) : Fin (i.1 + 1) → ℝ :=
  fun j ↦ p.negGrad (predictorInput z u0 i) (Fin.natAdd nZ j)

theorem negControlGrad_def {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) :
    p.negControlGrad z u0 = fun j ↦ p.negGrad (predictorInput z u0 i) (Fin.natAdd nZ j) := rfl

/-- Global convex tangent bound for `u ↦ p.evalPos (predictorInput z u i)` at `u0` when
`p.IsConvex`. -/
theorem evalPos_control_subgrad_le {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) :
    p.evalPos (predictorInput z u0 i) +
        dotProduct (p.posControlGrad z u0) (horizonSlice (u - u0) i) ≤
      p.evalPos (predictorInput z u i) := by
  have h := p.evalPos_subgrad_le hp (predictorInput z u0 i) (predictorInput z u i)
  rwa [dotProduct_predictorInput_sub] at h

/-- Global convex tangent bound for `u ↦ p.evalNeg (predictorInput z u i)` at `u0` when
`p.IsConvex`. -/
theorem evalNeg_control_subgrad_le {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (hp : p.IsConvex) (z : Fin nZ → ℝ) (u0 u : Fin N → ℝ) :
    p.evalNeg (predictorInput z u0 i) +
        dotProduct (p.negControlGrad z u0) (horizonSlice (u - u0) i) ≤
      p.evalNeg (predictorInput z u i) := by
  have h := p.evalNeg_subgrad_le hp (predictorInput z u0 i) (predictorInput z u i)
  rwa [dotProduct_predictorInput_sub] at h

/-- Continuous linear map projecting `uSeq : Fin N → ℝ` onto its causal prefix
`horizonSlice uSeq i`. -/
noncomputable def horizonSliceCLM {N : ℕ} (i : Fin N) : (Fin N → ℝ) →L[ℝ] (Fin (i.1 + 1) → ℝ) :=
  { toFun := fun u ↦ horizonSlice u i
    map_add' := fun u₁ u₂ ↦ horizonSlice_add u₁ u₂ i
    map_smul' := fun a u ↦ horizonSlice_smul a u i
    cont := continuous_pi fun j ↦ by
      simp only [horizonSlice_apply]
      exact continuous_apply _ }

@[simp, grind =]
theorem horizonSliceCLM_apply {N : ℕ} (i : Fin N) (u : Fin N → ℝ) :
    horizonSliceCLM i u = horizonSlice u i := rfl

private noncomputable def predictorInputControlCLM {nZ N : ℕ} (i : Fin N) :
    (Fin N → ℝ) →L[ℝ] (Fin (nZ + (i.1 + 1)) → ℝ) :=
  { toFun := fun v ↦ predictorInput 0 v i
    map_add' := fun v₁ v₂ ↦ by
      ext k
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
      · simp
      · simp
    map_smul' := fun a v ↦ by
      ext k
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
      · simp
      · simp
    cont := continuous_pi fun k ↦ by
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
      · simpa [predictorInput_left] using continuous_const
      · simp only [predictorInput_right, horizonSlice_apply]
        exact continuous_apply _ }

private lemma hasFDerivAt_predictorInput {nZ N : ℕ} (z : Fin nZ → ℝ) (u0 : Fin N → ℝ) (i : Fin N) :
    HasFDerivAt (fun u ↦ predictorInput z u i) (predictorInputControlCLM (nZ := nZ) i) u0 := by
  let L := predictorInputControlCLM (nZ := nZ) i
  have haff : HasFDerivAt (fun u ↦ predictorInput z u0 i + L (u - u0)) L u0 := by
    have hlin : HasFDerivAt (fun u ↦ L (u - u0)) L u0 :=
      (L.hasFDerivAt.sub_const (L u0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ map_sub L u u0)
    exact hlin.const_add (predictorInput z u0 i)
  refine haff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  ext k
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
  · simp [L, predictorInputControlCLM]
  · simp [L, predictorInputControlCLM]

/-- Exact partial Fréchet differentiability of `u ↦ p.evalPos (predictorInput z u i)` at `u0`
when `p.IsSmoothAt (predictorInput z u0 i)`. -/
theorem hasFDerivAt_evalPos_control {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) {u0 : Fin N → ℝ} (hs : p.IsSmoothAt (predictorInput z u0 i)) :
    HasFDerivAt (fun u ↦ p.evalPos (predictorInput z u i))
      ((Optimization.dotProductCLM (p.posControlGrad z u0)).comp (horizonSliceCLM i)) u0 := by
  have hcomp := (p.hasFDerivAt_evalPos hs).comp u0 (hasFDerivAt_predictorInput z u0 i)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, Optimization.dotProductCLM_apply,
    horizonSliceCLM_apply, predictorInputControlCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, posControlGrad_def, dotProduct]
  rw [Fin.sum_univ_add]
  simp

/-- Exact partial Fréchet differentiability of `u ↦ p.evalNeg (predictorInput z u i)` at `u0`
when `p.IsSmoothAt (predictorInput z u0 i)`. -/
theorem hasFDerivAt_evalNeg_control {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) {u0 : Fin N → ℝ} (hs : p.IsSmoothAt (predictorInput z u0 i)) :
    HasFDerivAt (fun u ↦ p.evalNeg (predictorInput z u i))
      ((Optimization.dotProductCLM (p.negControlGrad z u0)).comp (horizonSliceCLM i)) u0 := by
  have hcomp := (p.hasFDerivAt_evalNeg hs).comp u0 (hasFDerivAt_predictorInput z u0 i)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, Optimization.dotProductCLM_apply,
    horizonSliceCLM_apply, predictorInputControlCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, negControlGrad_def, dotProduct]
  rw [Fin.sum_univ_add]
  simp

/-- Exact partial Fréchet differentiability of `u ↦ p.eval (predictorInput z u i)` at `u0`
when `p.IsSmoothAt (predictorInput z u0 i)`. -/
theorem hasFDerivAt_eval_control {nZ N : ℕ} {i : Fin N} (p : IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) {u0 : Fin N → ℝ} (hs : p.IsSmoothAt (predictorInput z u0 i)) :
    HasFDerivAt (fun u ↦ p.eval (predictorInput z u i))
      ((Optimization.dotProductCLM (p.posControlGrad z u0 - p.negControlGrad z u0)).comp
        (horizonSliceCLM i)) u0 := by
  have hsub :
      ((Optimization.dotProductCLM (p.posControlGrad z u0)).comp (horizonSliceCLM i)) -
          ((Optimization.dotProductCLM (p.negControlGrad z u0)).comp (horizonSliceCLM i)) =
        (Optimization.dotProductCLM (p.posControlGrad z u0 - p.negControlGrad z u0)).comp
          (horizonSliceCLM i) := by
    ext v
    simp [Optimization.dotProductCLM_apply, sub_dotProduct]
  have hfn : (fun u ↦ p.eval (predictorInput z u i)) =
      (fun u ↦ p.evalPos (predictorInput z u i) - p.evalNeg (predictorInput z u i)) :=
    funext fun u ↦ p.eval_apply _
  rw [hfn, ← hsub]
  exact (p.hasFDerivAt_evalPos_control z hs).sub (p.hasFDerivAt_evalNeg_control z hs)

end ControlSliceCalculus

end IcnnPair

/-! ### 4. Concrete Smooth and Non-Smooth ReLU Kink Witnesses -/

section Witnesses

private noncomputable def smoothKinkPosNet :
    _root_.Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 1) where
  firstSkip := Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0
  firstBias := fun _ ↦ -1 / 2
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := Matrix.of fun _ _ ↦ 3
  outSkip := 0
  outBias := 0

private noncomputable def smoothKinkNegNet :
    _root_.Optimization.Ficnn (k := 0) 2 1 (fun _ ↦ 1) where
  firstSkip := Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0
  firstBias := fun _ ↦ 0
  interWeight := fun l ↦ Fin.elim0 l
  interSkip := fun l ↦ Fin.elim0 l
  interBias := fun l ↦ Fin.elim0 l
  outWeight := Matrix.of fun _ _ ↦ 1
  outSkip := 0
  outBias := 0

/-- Witness exhibiting both exact Fréchet differentiability at a smooth point `(1, 1)` (nonzero
`posControlGrad` and `negControlGrad`) and validity of `evalPos_subgrad_le` at a ReLU kink
`(1, 1 / 2)` where `¬ IsSmoothAt`. -/
theorem exists_icnnPair_smooth_and_kink_subgrad_witness :
    ∃ (p : IcnnPair (1 + ((0 : Fin 1).1 + 1))) (z : Fin 1 → ℝ) (uSmooth uKink : Fin 1 → ℝ),
      p.IsConvex ∧
      p.IsSmoothAt (predictorInput z uSmooth 0) ∧
      ¬ p.IsSmoothAt (predictorInput z uKink 0) ∧
      p.posControlGrad z uSmooth 0 ≠ 0 ∧
      p.negControlGrad z uSmooth 0 ≠ 0 ∧
      HasFDerivAt (fun u ↦ p.eval (predictorInput z u 0))
        ((Optimization.dotProductCLM
          (p.posControlGrad z uSmooth (i := (0 : Fin 1)) -
            p.negControlGrad z uSmooth (i := (0 : Fin 1)))).comp
          (IcnnPair.horizonSliceCLM 0)) uSmooth ∧
      (∀ u : Fin 1 → ℝ,
        p.evalPos (predictorInput z uKink 0) +
            dotProduct (p.posControlGrad z uKink) (horizonSlice (u - uKink) 0) ≤
          p.evalPos (predictorInput z u 0)) := by
  let p : IcnnPair (1 + ((0 : Fin 1).1 + 1)) :=
    { depth₁ := 0
      depth₂ := 0
      width₁ := fun _ ↦ 1
      width₂ := fun _ ↦ 1
      posNet := smoothKinkPosNet
      negNet := smoothKinkNegNet }
  let z : Fin 1 → ℝ := fun _ ↦ 1
  let uSmooth : Fin 1 → ℝ := fun _ ↦ 1
  let uKink : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hp_conv : p.IsConvex := by
    rw [IcnnPair.isConvex_iff]
    refine ⟨⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by dsimp [p, smoothKinkPosNet]; norm_num⟩,
      ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by dsimp [p, smoothKinkNegNet]; norm_num⟩⟩
  have hpi : ∀ c : ℝ, predictorInput z (fun _ : Fin 1 ↦ c) 0 1 = c := fun c ↦ by
    rw [show (1 : Fin (1 + ((0 : Fin 1).1 + 1))) = Fin.natAdd 1 0 from rfl,
      predictorInput_right, horizonSlice_apply]
  have hpre_pos_s :
      smoothKinkPosNet.preAct Real.relu (predictorInput z uSmooth 0) 0 0 = 1 / 2 := by
    rw [_root_.Optimization.Ficnn.preAct_zero]
    simp [smoothKinkPosNet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, uSmooth, hpi]
    norm_num
  have hpre_neg_s :
      smoothKinkNegNet.preAct Real.relu (predictorInput z uSmooth 0) 0 0 = 1 := by
    rw [_root_.Optimization.Ficnn.preAct_zero]
    simp [smoothKinkNegNet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, uSmooth, hpi]
  have hpre_pos_k :
      smoothKinkPosNet.preAct Real.relu (predictorInput z uKink 0) 0 0 = 0 := by
    rw [_root_.Optimization.Ficnn.preAct_zero]
    simp [smoothKinkPosNet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, uKink, hpi]
    norm_num
  have hsmooth : p.IsSmoothAt (predictorInput z uSmooth 0) := by
    rw [IcnnPair.isSmoothAt_iff]
    refine ⟨fun l i ↦ ?_, fun l i ↦ ?_⟩
    · dsimp only [p] at l i ⊢
      obtain rfl : l = 0 := Fin.eq_zero l
      obtain rfl : i = 0 := Fin.eq_zero i
      rw [hpre_pos_s]; norm_num
    · dsimp only [p] at l i ⊢
      obtain rfl : l = 0 := Fin.eq_zero l
      obtain rfl : i = 0 := Fin.eq_zero i
      rw [hpre_neg_s]; norm_num
  have hkink : ¬ p.IsSmoothAt (predictorInput z uKink 0) := by
    rw [IcnnPair.isSmoothAt_iff]
    rintro ⟨h1, _⟩
    exact h1 0 0 hpre_pos_k
  have hpos_grad : p.posControlGrad z uSmooth (i := (0 : Fin 1)) 0 ≠ 0 := by
    rw [IcnnPair.posControlGrad_def, IcnnPair.posGrad_def,
      Optimization.Ficnn.reluScalarSubgrad_def, Optimization.Ficnn.reluOutJac_def]
    dsimp only [p]
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Optimization.Ficnn.reluHiddenJac_zero]
    simp only [smoothKinkPosNet, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply,
      Fin.sum_univ_one, Fin.isValue, add_zero, Fin.val_zero, ↓reduceIte, mul_one, Fin.natAdd,
      Nat.reduceAdd, ne_eq]
    change ¬ 3 * Optimization.reluSlope
      (smoothKinkPosNet.preAct Real.relu (predictorInput z uSmooth 0) 0 0) = 0
    rw [hpre_pos_s, Optimization.reluSlope_of_pos (by norm_num)]
    norm_num
  have hneg_grad : p.negControlGrad z uSmooth (i := (0 : Fin 1)) 0 ≠ 0 := by
    rw [IcnnPair.negControlGrad_def, IcnnPair.negGrad_def,
      Optimization.Ficnn.reluScalarSubgrad_def, Optimization.Ficnn.reluOutJac_def]
    dsimp only [p]
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, Optimization.Ficnn.reluHiddenJac_zero]
    simp only [smoothKinkNegNet, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply,
      Fin.sum_univ_one, Fin.isValue, add_zero, Fin.val_zero, ↓reduceIte, mul_one, Fin.natAdd,
      Nat.reduceAdd, ne_eq]
    change ¬ 1 * Optimization.reluSlope
      (smoothKinkNegNet.preAct Real.relu (predictorInput z uSmooth 0) 0 0) = 0
    rw [hpre_neg_s, Optimization.reluSlope_of_pos (by norm_num)]
    norm_num
  have hderiv := p.hasFDerivAt_eval_control (i := (0 : Fin 1)) z hsmooth
  exact ⟨p, z, uSmooth, uKink, hp_conv, hsmooth, hkink, hpos_grad, hneg_grad,
    hderiv, fun u ↦ p.evalPos_control_subgrad_le (i := (0 : Fin 1)) hp_conv z uKink u⟩

end Witnesses

end Dynamics

end Papers.arxiv_2504_00618
