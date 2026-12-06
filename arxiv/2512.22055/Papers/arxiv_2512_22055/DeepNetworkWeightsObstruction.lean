module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Why Smooth Stability
   Assumptions Fail for ReLU Learning", arXiv:2512.22055 (v1), https://arxiv.org/abs/2512.22055.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22055.DeepNetworkObstruction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Depth- and Width-Robust Smoothness Obstruction for Bias-Free Multi-Layer ReLU Networks

This module formalizes the bias-free (homogeneous) arbitrary-depth and arbitrary-width multi-layer
generalization in Remark 1 (`relu_arxiv.tex` lines 258–269) of
Ronald Katende, *Why Smooth Stability Assumptions Fail for ReLU Learning* (`arXiv:2512.22055v1`),
under standard Lean axioms. The companion affine (weights and biases) multi-layer formalization
lives in `Papers.arxiv_2512_22055.DeepNetworkObstruction`.

Using the canonical carrier `TauCeti.Neuromanifold.MLPSpec`
(`PaperLib.Analysis.Approximation.LipschitzNetwork`) with zero-bias embedding
`MLPSpec.realizeWeights` / `MLPSpec.weightEquiv`, for any hidden-layer count `D + 1 ≥ 1` (total
depth `D + 2 ≥ 2`), any positive layer widths `d : Fin (D + 3) → ℕ`, any nonzero input
`x ≠ 0`, and any nonzero target `y ≠ 0`, we prove non-differentiability at activation boundaries,
$O(1)$ gradient jumps across $O(\varepsilon)$ boundary perturbations, the failure of global
$L$-smoothness, and the failure of any globally bounded-Hessian proxy for `deepReluWeightsLoss`.

## Main declarations

* `Papers.arxiv_2512_22055.deepReluWeightsModel` and
  `Papers.arxiv_2512_22055.deepReluWeightsLoss`: Bias-free multi-layer ReLU network realization
  $W_{D+2} \sigma(\dots \sigma(W_1 x))$ and squared-error loss.
* `Papers.arxiv_2512_22055.not_differentiableAt_deepReluWeightsLoss_boundary`,
  `Papers.arxiv_2512_22055.exists_deepReluWeightsLoss_boundary_probes`,
  `Papers.arxiv_2512_22055.not_isGloballyGradLipschitzWith_deepReluWeightsLoss`,
  `Papers.arxiv_2512_22055.not_exists_isGloballyGradLipschitzWith_deepReluWeightsLoss`, and
  `Papers.arxiv_2512_22055.not_exists_uniform_hessian_bound_deepReluWeightsLoss`: Depth- and
  width-robust obstruction for bias-free multi-layer ReLU networks (Remark 1).
-/

public section

open Filter InnerProductSpace Matrix Metric Real Set TauCeti.Neuromanifold
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Bias-Free Arbitrary-Depth Multi-Layer ReLU Models and Losses -/

/-- Realization of a bias-free (homogeneous) depth-`(D + 2)` ReLU MLP
$W_{D+2} \sigma(\dots \sigma(W_1 x))$ on Euclidean weight parameters
`W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex`. -/
noncomputable def deepReluWeightsModel {D : ℕ} (d : Fin (D + 3) → ℕ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex) (x : Fin (d 0) → ℝ) :
    Fin (d (Fin.last (D + 2))) → ℝ :=
  (reluMLPSpec D d).realizeWeights ((reluMLPSpec D d).weightEquiv W.ofLp) x

/-- Unfolding lemma for `deepReluWeightsModel`. -/
theorem deepReluWeightsModel_def {D : ℕ} (d : Fin (D + 3) → ℕ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex) (x : Fin (d 0) → ℝ) :
    deepReluWeightsModel d W x =
      (reluMLPSpec D d).realizeWeights ((reluMLPSpec D d).weightEquiv W.ofLp) x := by rfl

/-- Squared-error loss $\mathcal{L}(W) = \frac{1}{2}\|f(x; W) - y\|^2$ for a bias-free
depth-`(D + 2)` ReLU MLP. -/
noncomputable def deepReluWeightsLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex) : ℝ :=
  (1 / 2 : ℝ) * ∑ o : Fin (d (Fin.last (D + 2))), (deepReluWeightsModel d W x o - y o) ^ 2

/-- Unfolding lemma for `deepReluWeightsLoss`. -/
theorem deepReluWeightsLoss_def {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex) :
    deepReluWeightsLoss d x y W =
      (1 / 2 : ℝ) * ∑ o : Fin (d (Fin.last (D + 2))),
        (deepReluWeightsModel d W x o - y o) ^ 2 := by rfl

/-! ### Differentiability Off Activation Boundaries and Divergence Helpers -/

private theorem tendsto_abs_mul_sub_div_two_atTop_weights (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun ε : ℝ ↦ |ε * a - b| / (2 * ε)) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let δ : ℝ := min (|b| / (2 * (|a| + 1))) (|b| / (4 * max B 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < δ := hε.2
  have hε_a : ε < |b| / (2 * (|a| + 1)) := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_B : ε < |b| / (4 * max B 1) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have h_ea : ε * |a| ≤ |b| / 2 := by
    have h1 : ε * (|a| + 1) < |b| / 2 := by
      have h2 := mul_lt_mul_of_pos_right hε_a (show 0 < 2 * (|a| + 1) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h2
      linarith
    have h2 : ε * |a| ≤ ε * (|a| + 1) := by nlinarith
    linarith
  have h_num : |b| / 2 ≤ |ε * a - b| := by
    have htri : |b| ≤ |ε * a - b| + |ε * a| := by
      have h := abs_add_le (b - ε * a) (ε * a)
      simpa [abs_sub_comm] using h
    rw [abs_mul, abs_of_pos hε_pos] at htri
    linarith
  have h_mul : B * (2 * ε) ≤ |b| / 2 := by
    have h1 : 2 * ε * (2 * max B 1) ≤ |b| := by
      have h2 := mul_lt_mul_of_pos_right hε_B (show 0 < 4 * max B 1 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h2
      linarith
    have h2 : B * (2 * ε) ≤ max B 1 * (2 * ε) :=
      mul_le_mul_of_nonneg_right (le_max_left B 1) (by linarith)
    linarith
  rw [le_div_iff₀ (by linarith)]
  exact h_mul.trans h_num

private theorem differentiableAt_deepReluWeights_evalPrefix_of_ne_zero {D : ℕ}
    (d : Fin (D + 3) → ℕ) (x : Fin (d 0) → ℝ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex)
    (h_ne : ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      ((reluMLPSpec D d).weightEquiv W.ofLp ℓ *ᵥ
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp)) x ℓ.castSucc) j ≠
        0)
    (i : Fin (D + 3)) :
    ∀ j : Fin (d i),
      DifferentiableAt ℝ
        (fun W' : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W'.ofLp)) x i j) W := by
  refine Fin.induction (fun j ↦ ?_) (fun ℓ ih j ↦ ?_) i
  · simp only [MLPSpec.evalPrefix_zero]
    exact (differentiableAt_const (x j) :
      DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦ x j) W)
  · have h_pre :
        DifferentiableAt ℝ
          (fun W' : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
            ((reluMLPSpec D d).weightEquiv W'.ofLp ℓ *ᵥ
              (reluMLPSpec D d).evalPrefix
                ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W'.ofLp)) x
                ℓ.castSucc) j) W := by
      have h_mul :
          DifferentiableAt ℝ
            (fun W' : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
              ∑ c : Fin (d ℓ.castSucc),
                W' ⟨ℓ, (j, c)⟩ *
                  (reluMLPSpec D d).evalPrefix
                    ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W'.ofLp)) x
                    ℓ.castSucc c) W := by
        refine DifferentiableAt.fun_sum fun c _ ↦ ?_
        have h_w : DifferentiableAt ℝ
            (fun W' : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
              W' ⟨ℓ, (j, c)⟩) W :=
          (EuclideanSpace.proj (𝕜 := ℝ)
            (⟨ℓ, (j, c)⟩ : (reluMLPSpec D d).WeightIndex)).differentiableAt
        exact h_w.mul (ih c)
      convert h_mul using 1
      ext W'
      simp [Matrix.mulVec, dotProduct, MLPSpec.weightEquiv_apply]
    have h_eq :
        (fun W' : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W'.ofLp)) x ℓ.succ j) =
        fun W' ↦ (reluMLPSpec D d).layerActivation ℓ
          (((reluMLPSpec D d).weightEquiv W'.ofLp ℓ *ᵥ
            (reluMLPSpec D d).evalPrefix
              ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W'.ofLp)) x
              ℓ.castSucc) j) := by
      ext W'
      simp [MLPSpec.evalPrefix_succ, MLPSpec.zeroBias_apply]
    rw [h_eq]
    by_cases hℓ : ℓ.val + 1 < D + 2
    · have h_act : (reluMLPSpec D d).layerActivation ℓ = relu := by
        rw [(reluMLPSpec D d).layerActivation_of_lt ℓ hℓ, reluMLPSpec_activation]
      rw [h_act]
      exact (differentiableAt_relu_of_ne_zero (h_ne ℓ hℓ j)).comp W h_pre
    · have h_val : ℓ.val + 1 = D + 2 := by have := ℓ.isLt; omega
      have h_act : (reluMLPSpec D d).layerActivation ℓ = id :=
        (reluMLPSpec D d).layerActivation_of_val_add_one_eq ℓ h_val
      rw [h_act]
      exact h_pre

private theorem differentiableAt_deepReluWeightsLoss_of_ne_zero {D : ℕ}
    (d : Fin (D + 3) → ℕ) (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (W : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex)
    (h_ne : ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      ((reluMLPSpec D d).weightEquiv W.ofLp ℓ *ᵥ
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp)) x ℓ.castSucc) j ≠
        0) :
    DifferentiableAt ℝ (deepReluWeightsLoss d x y) W := by
  have h_out :=
    differentiableAt_deepReluWeights_evalPrefix_of_ne_zero d x W h_ne (Fin.last (D + 2))
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun o _ ↦ ?_) (1 / 2 : ℝ)
  have h_eq : (fun a : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex ↦
      (deepReluWeightsModel d a x o - y o) ^ 2) =
      fun a ↦ ((reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv a.ofLp)) x
        (Fin.last (D + 2)) o - y o) ^ 2 := by
    ext a
    rw [deepReluWeightsModel_def, MLPSpec.realizeWeights_def, Function.comp_apply,
      MLPSpec.realize_def]
  rw [h_eq]
  exact ((h_out o).sub_const (y o)).pow 2

/-! ### Obstruction for Bias-Free Multi-Layer ReLU Networks of Arbitrary Depth and Width -/

section BiasFreeDeepRelu

private def deepWeightBasisVec {D : ℕ} (d : Fin (D + 3) → ℕ)
    (p₀ : (reluMLPSpec D d).WeightIndex) :
    EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex :=
  WithLp.toLp 2 (fun p ↦ if p = p₀ then (1 : ℝ) else 0)

private theorem norm_deepWeightBasisVec {D : ℕ} (d : Fin (D + 3) → ℕ)
    (p₀ : (reluMLPSpec D d).WeightIndex) :
    ‖deepWeightBasisVec d p₀‖ = 1 := by
  have hsq : ‖deepWeightBasisVec d p₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [deepWeightBasisVec, dotProduct]
  nlinarith [norm_nonneg (deepWeightBasisVec d p₀)]

private noncomputable def inputSign {n : ℕ} (x : Fin n → ℝ) (c₀ : Fin n) : ℝ :=
  if 0 < x c₀ then 1 else -1

private theorem inputSign_mul_self {n : ℕ} (x : Fin n → ℝ) (c₀ : Fin n) :
    inputSign x c₀ * x c₀ = |x c₀| := by
  unfold inputSign
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]

private theorem abs_inputSign {n : ℕ} (x : Fin n → ℝ) (c₀ : Fin n) :
    |inputSign x c₀| = 1 := by
  unfold inputSign
  split_ifs <;> norm_num

private def deepWeightPerturbCol {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (c₀ : Fin (d 0)) : Fin (d (Fin.last D : Fin (D + 1)).castSucc.castSucc) :=
  if hD : D = 0 then
    ⟨c₀.val, by subst hD; exact c₀.isLt⟩
  else
    ⟨0, hd _⟩

private noncomputable def deepWeightBoundaryParam {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2)))) :
    EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex :=
  let sgn := inputSign x c₀
  WithLp.toLp 2 fun p ↦
    match p with
    | ⟨ℓ, (r, c)⟩ =>
      if ℓ.val < D then
        if ℓ.val = 0 then
          if c.val = c₀.val then (if r.val = 0 then sgn else -sgn) else 0
        else
          if c.val = 0 then (if r.val = 0 then 1 else -1) else 0
      else if ℓ = (Fin.last D).castSucc then
        if r.val = 0 then 0
        else if D = 0 then (if c.val = c₀.val then -sgn else 0)
        else (if c.val = 0 then -1 else 0)
      else
        if r.val = o.val ∧ c.val = 0 then 1 else 0

private theorem deepWeightBoundaryParam_apply_lt_zero {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2))))
    {ℓ : Fin (D + 2)} (hℓ : ℓ.val < D) (hℓ0 : ℓ.val = 0)
    (r : Fin (d ℓ.succ)) (c : Fin (d ℓ.castSucc)) :
    (deepWeightBoundaryParam d x c₀ o).ofLp ⟨ℓ, (r, c)⟩ =
      if c.val = c₀.val then (if r.val = 0 then inputSign x c₀ else -inputSign x c₀) else 0 := by
  have hD : 0 < D := by omega
  simp only [deepWeightBoundaryParam, WithLp.ofLp_toLp, hℓ0, hD, ↓reduceIte]

private theorem deepWeightBoundaryParam_apply_lt_pos {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2))))
    {ℓ : Fin (D + 2)} (hℓ : ℓ.val < D) (hℓ0 : ℓ.val ≠ 0)
    (r : Fin (d ℓ.succ)) (c : Fin (d ℓ.castSucc)) :
    (deepWeightBoundaryParam d x c₀ o).ofLp ⟨ℓ, (r, c)⟩ =
      if c.val = 0 then (if r.val = 0 then (1 : ℝ) else -1) else 0 := by
  simp only [deepWeightBoundaryParam, WithLp.ofLp_toLp, hℓ, ↓reduceIte, hℓ0]

private theorem deepWeightBoundaryParam_apply_lastHidden {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2))))
    (r : Fin (d (Fin.last D : Fin (D + 1)).castSucc.succ))
    (c : Fin (d (Fin.last D : Fin (D + 1)).castSucc.castSucc)) :
    (deepWeightBoundaryParam d x c₀ o).ofLp ⟨(Fin.last D).castSucc, (r, c)⟩ =
      if r.val = 0 then 0
      else if D = 0 then (if c.val = c₀.val then -inputSign x c₀ else 0)
      else (if c.val = 0 then -1 else 0) := by
  simp [deepWeightBoundaryParam]

private noncomputable def deepWeightPerturbDir {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) :
    EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex :=
  let e := deepWeightBasisVec d
    ⟨(Fin.last D).castSucc, (⟨0, hd _⟩, deepWeightPerturbCol d hd c₀)⟩
  if D = 0 then inputSign x c₀ • e else e

private theorem norm_deepWeightPerturbDir {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) :
    ‖deepWeightPerturbDir d hd x c₀‖ = 1 := by
  unfold deepWeightPerturbDir
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_inputSign, one_mul, norm_deepWeightBasisVec]
  · exact norm_deepWeightBasisVec d _

private theorem deepWeightPerturbDir_apply_ne {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    {ℓ : Fin (D + 2)} (hℓ : ℓ ≠ (Fin.last D).castSucc)
    (r : Fin (d ℓ.succ)) (c : Fin (d ℓ.castSucc)) :
    deepWeightPerturbDir d hd x c₀ ⟨ℓ, (r, c)⟩ = 0 := by
  unfold deepWeightPerturbDir
  split_ifs
  · simp [PiLp.smul_apply, deepWeightBasisVec, hℓ]
  · simp [deepWeightBasisVec, hℓ]

private theorem deepWeightPerturbDir_ofLp_lastHidden {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    (r : Fin (d (Fin.last D : Fin (D + 1)).castSucc.succ))
    (c : Fin (d (Fin.last D : Fin (D + 1)).castSucc.castSucc)) :
    (deepWeightPerturbDir d hd x c₀).ofLp ⟨(Fin.last D).castSucc, (r, c)⟩ =
      if r.val = 0 ∧ c = deepWeightPerturbCol d hd c₀ then
        (if D = 0 then inputSign x c₀ else 1)
      else 0 := by
  unfold deepWeightPerturbDir
  by_cases hD : D = 0 <;> by_cases hrc : r.val = 0 ∧ c = deepWeightPerturbCol d hd c₀
  · have hr' : r = ⟨0, hd _⟩ := Fin.ext hrc.1
    simp [hD, hrc, hr', PiLp.smul_apply, deepWeightBasisVec]
  · simp [hD, PiLp.smul_apply, deepWeightBasisVec, Fin.ext_iff]
  · have hr' : r = ⟨0, hd _⟩ := Fin.ext hrc.1
    simp [hD, hrc, hr', deepWeightBasisVec]
  · simp [hD, deepWeightBasisVec, Fin.ext_iff]

private theorem evalPrefix_eq_input_of_val_zero {D : ℕ} (d : Fin (D + 3) → ℕ)
    (W : (reluMLPSpec D d).Weights) (x : Fin (d 0) → ℝ)
    {i : Fin (D + 3)} (hi : i.val = 0) (c : Fin (d i)) :
    (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).zeroBias W) x i c =
      x ⟨c.val, by have : i = 0 := Fin.ext hi; rw [← this]; exact c.isLt⟩ := by
  have hi0 : i = 0 := Fin.ext hi
  subst hi0
  simp [MLPSpec.evalPrefix_zero]

private theorem deepWeightBoundaryRay_pre_lt_step {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    (o : Fin (d (Fin.last (D + 2)))) (t : ℝ)
    {ℓ : Fin (D + 2)} (hℓ : ℓ.val < D)
    (ih : ℓ.val ≠ 0 → ∀ c : Fin (d ℓ.castSucc),
      (reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
          (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
        x ℓ.castSucc c = if c.val = 0 then |x c₀| else 0)
    (j : Fin (d ℓ.succ)) :
    ((reluMLPSpec D d).weightEquiv
      (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp ℓ *ᵥ
      (reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
          (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
        x ℓ.castSucc) j =
      if j.val = 0 then |x c₀| else -|x c₀| := by
  let W := deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀
  have hℓ_ne : ℓ ≠ (Fin.last D).castSucc := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [Matrix.mulVec, dotProduct]
  by_cases hℓ0 : ℓ.val = 0
  · let c₀' : Fin (d ℓ.castSucc) := ⟨c₀.val, by
      have : ℓ.castSucc = (0 : Fin (D + 3)) := Fin.ext hℓ0
      rw [this]; exact c₀.isLt⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀')]
    have h_rest :
        ∑ c ∈ Finset.univ.erase c₀',
          ((reluMLPSpec D d).weightEquiv W.ofLp ℓ j c) *
            (reluMLPSpec D d).evalPrefix
              ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
              x ℓ.castSucc c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_ne : c.val ≠ c₀.val := fun hv ↦ Finset.ne_of_mem_erase hc (Fin.ext hv)
      have hw_zero : (reluMLPSpec D d).weightEquiv W.ofLp ℓ j c = 0 := by
        simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, deepWeightPerturbDir_apply_ne d hd x c₀ hℓ_ne, mul_zero, add_zero]
        rw [deepWeightBoundaryParam_apply_lt_zero d x c₀ o hℓ hℓ0]
        simp [hc_ne]
      rw [hw_zero, zero_mul]
    rw [h_rest, add_zero, evalPrefix_eq_input_of_val_zero d _ x hℓ0 c₀']
    have h_eq_c₀ :
        (⟨c₀'.val, by
          have : ℓ.castSucc = (0 : Fin (D + 3)) := Fin.ext hℓ0
          rw [← this]; exact c₀'.isLt⟩ : Fin (d 0)) = c₀ := Fin.ext rfl
    rw [h_eq_c₀]
    have hw_c₀ :
        (reluMLPSpec D d).weightEquiv W.ofLp ℓ j c₀' =
          if j.val = 0 then inputSign x c₀ else -inputSign x c₀ := by
      simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, deepWeightPerturbDir_apply_ne d hd x c₀ hℓ_ne, mul_zero, add_zero]
      rw [deepWeightBoundaryParam_apply_lt_zero d x c₀ o hℓ hℓ0]
      simp [c₀']
    rw [hw_c₀]
    by_cases hj : j.val = 0
    · simp [hj, inputSign_mul_self]
    · simp [hj, neg_mul, inputSign_mul_self]
  · have h_in := ih hℓ0
    let c0 : Fin (d ℓ.castSucc) := ⟨0, hd _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have h_rest :
        ∑ c ∈ Finset.univ.erase c0,
          ((reluMLPSpec D d).weightEquiv W.ofLp ℓ j c) *
            (reluMLPSpec D d).evalPrefix
              ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
              x ℓ.castSucc c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_ne : c.val ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hc (Fin.ext hv)
      rw [h_in c]
      simp [hc_ne]
    rw [h_rest, add_zero, h_in c0]
    simp only [c0, ↓reduceIte]
    have hw_0 :
        (reluMLPSpec D d).weightEquiv W.ofLp ℓ j c0 =
          if j.val = 0 then (1 : ℝ) else -1 := by
      simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, deepWeightPerturbDir_apply_ne d hd x c₀ hℓ_ne, mul_zero, add_zero]
      rw [deepWeightBoundaryParam_apply_lt_pos d x c₀ o hℓ hℓ0]
      simp [c0]
    rw [hw_0]
    split_ifs <;> ring

private theorem deepWeightBoundaryRay_evalPrefix_lt {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    (o : Fin (d (Fin.last (D + 2)))) (t : ℝ) :
    (∀ (i : Fin (D + 3)), i.val ≤ D → i.val ≠ 0 →
      ∀ j : Fin (d i),
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
            (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
          x i j = if j.val = 0 then |x c₀| else 0) ∧
    (∀ (ℓ : Fin (D + 2)), ℓ.val < D → ∀ j : Fin (d ℓ.succ),
      ((reluMLPSpec D d).weightEquiv
        (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp ℓ *ᵥ
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
            (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
          x ℓ.castSucc) j =
        if j.val = 0 then |x c₀| else -|x c₀|) := by
  have h_pref :
      ∀ (i : Fin (D + 3)), i.val ≤ D → i.val ≠ 0 →
        ∀ j : Fin (d i),
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
              (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
            x i j = if j.val = 0 then |x c₀| else 0 := by
    intro i
    refine Fin.induction (fun _ h0 _ ↦ absurd rfl h0) (fun ℓ ih hi_le _ j ↦ ?_) i
    have hℓ_lt : ℓ.val < D := by
      have : ℓ.succ.val = ℓ.val + 1 := rfl
      omega
    have hℓ_hidden : ℓ.val + 1 < D + 2 := by omega
    have h_pre := deepWeightBoundaryRay_pre_lt_step d hd x c₀ o t hℓ_lt
      (fun hℓ0 ↦ ih (by change ℓ.val ≤ D; omega) hℓ0) j
    rw [MLPSpec.evalPrefix_succ, (reluMLPSpec D d).layerActivation_of_lt ℓ hℓ_hidden,
      reluMLPSpec_activation, MLPSpec.zeroBias_apply]
    dsimp only
    rw [Pi.zero_apply, add_zero, h_pre]
    split_ifs
    · exact relu_of_nonneg (abs_nonneg _)
    · exact relu_of_nonpos (neg_nonpos.mpr (abs_nonneg _))
  refine ⟨h_pref, fun ℓ hℓ j ↦ ?_⟩
  exact deepWeightBoundaryRay_pre_lt_step d hd x c₀ o t hℓ
    (fun hℓ0 ↦ h_pref ℓ.castSucc (by change ℓ.val ≤ D; omega) hℓ0) j

private theorem deepWeightBoundaryRay_preLastHidden {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    (o : Fin (d (Fin.last (D + 2)))) (t : ℝ)
    (j : Fin (d (Fin.last D : Fin (D + 1)).castSucc.succ)) :
    ((reluMLPSpec D d).weightEquiv
      (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp
      (Fin.last D).castSucc *ᵥ
      (reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
          (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
        x (Fin.last D).castSucc.castSucc) j =
      if j.val = 0 then t * |x c₀| else -|x c₀| := by
  let W := deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀
  let col := deepWeightPerturbCol d hd c₀
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ col)]
  have h_rest :
      ∑ c ∈ Finset.univ.erase col,
        ((reluMLPSpec D d).weightEquiv W.ofLp (Fin.last D).castSucc j c) *
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
            x (Fin.last D : Fin (D + 1)).castSucc.castSucc c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc_ne : c ≠ col := Finset.ne_of_mem_erase hc
    have hw_zero : (reluMLPSpec D d).weightEquiv W.ofLp (Fin.last D).castSucc j c = 0 := by
      simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [deepWeightPerturbDir_ofLp_lastHidden, deepWeightBoundaryParam_apply_lastHidden]
      have h_and_false : ¬ (j.val = 0 ∧ c = deepWeightPerturbCol d hd c₀) := fun h ↦ hc_ne h.2
      simp only [h_and_false, ↓reduceIte, mul_zero, add_zero]
      by_cases hj : j.val = 0
      · simp [hj]
      · by_cases hD : D = 0
        · have hcol_val : col.val = c₀.val := by simp [col, deepWeightPerturbCol, hD]
          have hc_val_ne : c.val ≠ c₀.val := fun hv ↦ hc_ne (Fin.ext (hv.trans hcol_val.symm))
          simp [hj, hD, hc_val_ne]
        · have hcol_val : col.val = 0 := by simp [col, deepWeightPerturbCol, hD]
          have hc_val_ne : c.val ≠ 0 := fun hv ↦ hc_ne (Fin.ext (hv.trans hcol_val.symm))
          simp [hj, hD, hc_val_ne]
    rw [hw_zero, zero_mul]
  rw [h_rest, add_zero]
  by_cases hD : D = 0
  · have h_val0 : ((Fin.last D : Fin (D + 1)).castSucc.castSucc : Fin (D + 3)).val = 0 := by
      simp [hD]
    have hcol_val : col.val = c₀.val := by simp [col, deepWeightPerturbCol, hD]
    rw [evalPrefix_eq_input_of_val_zero d _ x h_val0 col]
    have h_eq_c₀ :
        (⟨col.val, by
          have : (Fin.last D : Fin (D + 1)).castSucc.castSucc = (0 : Fin (D + 3)) :=
            Fin.ext h_val0
          rw [← this]; exact col.isLt⟩ : Fin (d 0)) = c₀ := Fin.ext hcol_val
    rw [h_eq_c₀]
    have hw_col :
        (reluMLPSpec D d).weightEquiv W.ofLp (Fin.last D).castSucc j col =
          if j.val = 0 then t * inputSign x c₀ else -inputSign x c₀ := by
      simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [deepWeightPerturbDir_ofLp_lastHidden, deepWeightBoundaryParam_apply_lastHidden]
      by_cases hj : j.val = 0
      · simp [hj, hD, col]
      · simp [hj, hD, hcol_val]
    rw [hw_col]
    by_cases hj : j.val = 0
    · simp [hj, mul_assoc, inputSign_mul_self]
    · simp [hj, neg_mul, inputSign_mul_self]
  · have h_lt_eval := (deepWeightBoundaryRay_evalPrefix_lt d hd x c₀ o t).1
    have h_in_col :
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
          x (Fin.last D : Fin (D + 1)).castSucc.castSucc col = |x c₀| := by
      have h_le : (Fin.last D : Fin (D + 1)).castSucc.castSucc.val ≤ D := by simp
      have h_ne0 : (Fin.last D : Fin (D + 1)).castSucc.castSucc.val ≠ 0 := by simp [hD]
      have hcol_val : col.val = 0 := by simp [col, deepWeightPerturbCol, hD]
      rw [h_lt_eval _ h_le h_ne0 col]
      simp [hcol_val]
    rw [h_in_col]
    have hcol_val : col.val = 0 := by simp [col, deepWeightPerturbCol, hD]
    have hw_col :
        (reluMLPSpec D d).weightEquiv W.ofLp (Fin.last D).castSucc j col =
          if j.val = 0 then t else -1 := by
      simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [deepWeightPerturbDir_ofLp_lastHidden, deepWeightBoundaryParam_apply_lastHidden]
      by_cases hj : j.val = 0
      · simp [hj, hD, col]
      · simp [hj, hD, hcol_val]
    rw [hw_col]
    split_ifs <;> ring

private theorem deepWeightBoundaryRay_evalPrefix_lastHidden {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0))
    (o : Fin (d (Fin.last (D + 2)))) (t : ℝ)
    (j : Fin (d (Fin.last D : Fin (D + 1)).castSucc.succ)) :
    (reluMLPSpec D d).evalPrefix
      ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
        (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
      x (Fin.last D).castSucc.succ j =
      if j.val = 0 then relu (t * |x c₀|) else 0 := by
  have h_hidden : ((Fin.last D : Fin (D + 1)).castSucc).val + 1 < D + 2 := by simp
  rw [MLPSpec.evalPrefix_succ,
    (reluMLPSpec D d).layerActivation_of_lt (Fin.last D).castSucc h_hidden,
    reluMLPSpec_activation, MLPSpec.zeroBias_apply]
  dsimp only
  rw [Pi.zero_apply, add_zero, deepWeightBoundaryRay_preLastHidden]
  by_cases hj : j.val = 0
  · simp [hj]
  · simp [hj, relu_of_nonpos (neg_nonpos.mpr (abs_nonneg _))]

private theorem deepWeightBoundaryRay_model {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2)))) (t : ℝ)
    (o' : Fin (d (Fin.last (D + 2)))) :
    deepReluWeightsModel d (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀)
      x o' = if o' = o then relu (t * |x c₀|) else 0 := by
  let W := deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀
  have h_last_eq : (Fin.last (D + 1) : Fin (D + 2)).castSucc = (Fin.last D).castSucc.succ := by
    ext; simp
  rw [deepReluWeightsModel_def, MLPSpec.realizeWeights_succ, Matrix.mulVec, dotProduct]
  have h_h :
      ∀ j : Fin (d (Fin.last (D + 1) : Fin (D + 2)).castSucc),
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
          x (Fin.last (D + 1) : Fin (D + 2)).castSucc j =
          if j.val = 0 then relu (t * |x c₀|) else 0 := by
    intro j
    let j' : Fin (d (Fin.last D : Fin (D + 1)).castSucc.succ) :=
      ⟨j.val, by rw [← h_last_eq]; exact j.isLt⟩
    have h_eval_eq :
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
          x (Fin.last (D + 1) : Fin (D + 2)).castSucc j =
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
          x (Fin.last D).castSucc.succ j' := by
      cases h_last_eq
      rfl
    rw [h_eval_eq, deepWeightBoundaryRay_evalPrefix_lastHidden]
  let j0 : Fin (d (Fin.last (D + 1) : Fin (D + 2)).castSucc) :=
    ⟨0, hd (Fin.last (D + 1) : Fin (D + 2)).castSucc⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h_rest :
      ∑ j ∈ Finset.univ.erase j0,
        ((reluMLPSpec D d).weightEquiv W.ofLp (Fin.last (D + 1)) o' j) *
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
            x (Fin.last (D + 1) : Fin (D + 2)).castSucc j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j.val ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hj (Fin.ext hv)
    rw [h_h j]
    simp [hj_ne]
  rw [h_rest, add_zero]
  have h_hj0 :
      (reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv W.ofLp))
        x (Fin.last (D + 1) : Fin (D + 2)).castSucc j0 = relu (t * |x c₀|) := by
    simpa [j0] using h_h j0
  rw [h_hj0]
  have h_ne_layer : (Fin.last (D + 1) : Fin (D + 2)) ≠ (Fin.last D).castSucc := by
    intro h; have := congrArg Fin.val h; simp at this
  have h_not_lt : ¬ ((Fin.last (D + 1) : Fin (D + 2)).val < D) := by simp
  have h_w0 :
      (reluMLPSpec D d).weightEquiv W.ofLp (Fin.last (D + 1)) o' j0 =
        if o' = o then 1 else 0 := by
    simp only [W, MLPSpec.weightEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      deepWeightPerturbDir_apply_ne d hd x c₀ h_ne_layer, mul_zero, add_zero]
    simp only [deepWeightBoundaryParam, WithLp.ofLp_toLp, h_not_lt, ↓reduceIte, h_ne_layer, j0]
    by_cases ho : o' = o
    · subst ho; simp
    · have ho' : o'.val ≠ o.val := fun h ↦ ho (Fin.ext h)
      simp [ho, ho']
  rw [h_w0]
  split_ifs <;> ring

private theorem deepWeightBoundaryRay_loss {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2))))
    (y : Fin (d (Fin.last (D + 2))) → ℝ) (t : ℝ) :
    deepReluWeightsLoss d x y
      (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀) =
      (1 / 2 : ℝ) * (relu (t * |x c₀|) - y o) ^ 2 +
        (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
  rw [deepReluWeightsLoss_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  have h_o :
      deepReluWeightsModel d
        (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀) x o =
        relu (t * |x c₀|) := by
    simp [deepWeightBoundaryRay_model]
  have h_rest :
      ∑ o' ∈ Finset.univ.erase o,
        (deepReluWeightsModel d
          (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀) x o' -
          y o') ^ 2 =
        ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
    refine Finset.sum_congr rfl fun o' ho' ↦ ?_
    simp [deepWeightBoundaryRay_model, Finset.ne_of_mem_erase ho']
  rw [h_o, h_rest]
  ring

private theorem deepWeightBoundaryRay_ne_zero {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (x : Fin (d 0) → ℝ) (c₀ : Fin (d 0)) (hc₀ : x c₀ ≠ 0)
    (o : Fin (d (Fin.last (D + 2)))) {t : ℝ} (ht : t ≠ 0) :
    ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      ((reluMLPSpec D d).weightEquiv
        (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp ℓ *ᵥ
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).zeroBias ((reluMLPSpec D d).weightEquiv
            (deepWeightBoundaryParam d x c₀ o + t • deepWeightPerturbDir d hd x c₀).ofLp))
          x ℓ.castSucc) j ≠ 0 := by
  intro ℓ hℓ j
  have hℓ_le : ℓ.val ≤ D := by omega
  have hx_abs : 0 < |x c₀| := abs_pos.mpr hc₀
  rcases lt_or_eq_of_le hℓ_le with hlt | heq
  · rw [(deepWeightBoundaryRay_evalPrefix_lt d hd x c₀ o t).2 ℓ hlt j]
    split_ifs
    · exact hx_abs.ne'
    · exact (neg_lt_zero.mpr hx_abs).ne
  · have hℓ_eq : ℓ = (Fin.last D).castSucc := Fin.ext heq
    subst hℓ_eq
    rw [deepWeightBoundaryRay_preLastHidden]
    split_ifs
    · exact mul_ne_zero ht hx_abs.ne'
    · exact (neg_lt_zero.mpr hx_abs).ne

/-- **Remark 1 (non-differentiability at an activation boundary for bias-free multi-layer ReLU
networks)**: for any hidden depth `D + 1 ≥ 1` (total depth `D + 2 ≥ 2`), any positive layer
widths `d : Fin (D + 3) → ℕ`, any nonzero input `x ≠ 0`, and any nonzero target `y ≠ 0`,
`deepReluWeightsLoss d x y` fails to be Fréchet differentiable at a boundary weight
configuration. -/
theorem not_differentiableAt_deepReluWeightsLoss_boundary {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) {x : Fin (d 0) → ℝ} (hx : x ≠ 0)
    {y : Fin (d (Fin.last (D + 2))) → ℝ} (hy : y ≠ 0) :
    ∃ W₀ : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex,
      ¬ DifferentiableAt ℝ (deepReluWeightsLoss d x y) W₀ := by
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hy
  let W₀ := deepWeightBoundaryParam d x c₀ o
  let u := deepWeightPerturbDir d hd x c₀
  refine ⟨W₀, fun hdiff ↦ ?_⟩
  have h_ray : DifferentiableAt ℝ (fun t : ℝ ↦ deepReluWeightsLoss d x y (W₀ + t • u)) 0 := by
    have h_aff : HasDerivAt (fun t : ℝ ↦ W₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add W₀
    have h_at : DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ + (0 : ℝ) • u) := by
      simpa using hdiff
    exact (h_at.hasFDerivAt.comp_hasDerivAt 0 h_aff).differentiableAt
  have h_right :
      HasDerivWithinAt (fun t : ℝ ↦ deepReluWeightsLoss d x y (W₀ + t • u))
        (-|x c₀| * y o) (Ici 0) 0 := by
    have h_quad :
        HasDerivAt
          (fun t : ℝ ↦
            (1 / 2 : ℝ) * (t * |x c₀| - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
          (-|x c₀| * y o) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * |x c₀| - y o) |x c₀| 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const |x c₀|).sub_const (y o)
      have h2 :
          HasDerivAt (fun t : ℝ ↦ (t * |x c₀| - y o) ^ 2)
            (2 * (0 * |x c₀| - y o) * |x c₀|) 0 := by
        convert h1.mul h1 using 1
        · ext t; simp only [Pi.mul_apply]; ring
        · ring
      have h3 := (h2.const_mul (1 / 2 : ℝ)).add_const
        ((1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
      convert h3 using 1
      ring
    refine h_quad.hasDerivWithinAt.congr (fun t (ht : 0 ≤ t) ↦ ?_) ?_
    · dsimp only [W₀, u]
      have h_r : relu (t * |x c₀|) = t * |x c₀| :=
        Real.relu_of_nonneg (mul_nonneg ht (abs_nonneg _))
      rw [deepWeightBoundaryRay_loss, h_r]
    · dsimp only [W₀, u]
      have h_r : relu 0 = 0 := Real.relu_zero
      rw [deepWeightBoundaryRay_loss, zero_mul, h_r]
  have h_left :
      HasDerivWithinAt (fun t : ℝ ↦ deepReluWeightsLoss d x y (W₀ + t • u)) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0)
      ((1 / 2 : ℝ) * (0 - y o) ^ 2 +
        (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)).congr
      (fun t (ht : t ≤ 0) ↦ ?_) ?_
    · dsimp only [W₀, u]
      have h_r : relu (t * |x c₀|) = 0 :=
        Real.relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (abs_nonneg _))
      rw [deepWeightBoundaryRay_loss, h_r]
    · dsimp only [W₀, u]
      have h_r : relu 0 = 0 := Real.relu_zero
      rw [deepWeightBoundaryRay_loss, zero_mul, h_r]
  have hd_right :
      deriv (fun t : ℝ ↦ deepReluWeightsLoss d x y (W₀ + t • u)) 0 = -|x c₀| * y o :=
    ((h_ray.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (h_right.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hd_left : deriv (fun t : ℝ ↦ deepReluWeightsLoss d x y (W₀ + t • u)) 0 = 0 :=
    ((h_ray.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)).symm.trans (h_left.derivWithin (uniqueDiffWithinAt_Iic 0))
  have h_zero : -|x c₀| * y o = 0 := hd_right.symm.trans hd_left
  rcases mul_eq_zero.mp h_zero with h1 | h2
  · exact hc₀ (abs_eq_zero.mp (neg_eq_zero.mp h1))
  · exact ho h2

/-- **Remark 1 (quantitative boundary jump and diverging gradient difference quotient for bias-free
multi-layer ReLU networks)**: for any depth `D + 2 ≥ 2`, positive widths `d`, `x ≠ 0`, and
`y ≠ 0`, there exist a boundary point $W_0$, unit direction $u$, active input coordinate $c_0$, and
output coordinate $o$ such that the probes $W^\pm(\varepsilon) = W_0 \pm \varepsilon u$ stay at
distance $2\varepsilon$, lie at smooth off-boundary points where `deepReluWeightsLoss` is
differentiable, and satisfy an $O(1)$ gradient jump forcing the difference quotient to diverge as
$\varepsilon \to 0^+$. -/
theorem exists_deepReluWeightsLoss_boundary_probes {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) {x : Fin (d 0) → ℝ} (hx : x ≠ 0)
    {y : Fin (d (Fin.last (D + 2))) → ℝ} (hy : y ≠ 0) :
    ∃ (W₀ u : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex)
      (c₀ : Fin (d 0)) (o : Fin (d (Fin.last (D + 2)))),
      x c₀ ≠ 0 ∧ y o ≠ 0 ∧ ‖u‖ = 1 ∧
      (∀ ε : ℝ, 0 < ε →
        DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ + ε • u) ∧
        DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ - ε • u) ∧
        ‖(W₀ + ε • u) - (W₀ - ε • u)‖ = 2 * ε ∧
        |ε * |x c₀| ^ 2 - |x c₀| * y o| ≤
          ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
            gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖) ∧
      Tendsto (fun ε : ℝ ↦
        ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
          gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ /
        ‖(W₀ + ε • u) - (W₀ - ε • u)‖) (𝓝[>] 0) atTop := by
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hy
  let W₀ := deepWeightBoundaryParam d x c₀ o
  let u := deepWeightPerturbDir d hd x c₀
  have hu_norm : ‖u‖ = 1 := norm_deepWeightPerturbDir d hd x c₀
  have hx_abs : 0 < |x c₀| := abs_pos.mpr hc₀
  have h_probes : ∀ ε : ℝ, 0 < ε →
      DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ + ε • u) ∧
      DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ - ε • u) ∧
      ‖(W₀ + ε • u) - (W₀ - ε • u)‖ = 2 * ε ∧
      |ε * |x c₀| ^ 2 - |x c₀| * y o| ≤
        ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
          gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ := by
    intro ε hε
    have hdiff_p : DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ + ε • u) :=
      differentiableAt_deepReluWeightsLoss_of_ne_zero d x y (W₀ + ε • u)
        (deepWeightBoundaryRay_ne_zero d hd x c₀ hc₀ o hε.ne')
    have hdiff_m : DifferentiableAt ℝ (deepReluWeightsLoss d x y) (W₀ - ε • u) := by
      have hm_eq : W₀ - ε • u = W₀ + (-ε) • u := by rw [sub_eq_add_neg, neg_smul]
      rw [hm_eq]
      exact differentiableAt_deepReluWeightsLoss_of_ne_zero d x y (W₀ + (-ε) • u)
        (deepWeightBoundaryRay_ne_zero d hd x c₀ hc₀ o (neg_ne_zero.mpr hε.ne'))
    have hdist : ‖(W₀ + ε • u) - (W₀ - ε • u)‖ = 2 * ε := by
      have hsub : (W₀ + ε • u) - (W₀ - ε • u) = (2 * ε) • u := by
        rw [add_sub_sub_cancel, ← two_smul ℝ (ε • u), smul_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm, mul_one]
    have hray_p :
        HasDerivAt (fun t : ℝ ↦ deepReluWeightsLoss d x y ((W₀ + ε • u) + t • u))
          (ε * |x c₀| ^ 2 - |x c₀| * y o) 0 := by
      have h_open : IsOpen {t : ℝ | 0 < ε + t} :=
        isOpen_lt continuous_const (continuous_const.add continuous_id)
      have h_ev : (fun t : ℝ ↦ deepReluWeightsLoss d x y ((W₀ + ε • u) + t • u)) =ᶠ[𝓝 0]
          fun t : ℝ ↦
            (1 / 2 : ℝ) * ((ε + t) * |x c₀| - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
        filter_upwards [h_open.mem_nhds (by simpa using hε)] with t ht
        have hsum : (W₀ + ε • u) + t • u = W₀ + (ε + t) • u := by
          rw [add_assoc, ← add_smul]
        rw [hsum, deepWeightBoundaryRay_loss, relu_of_pos (mul_pos ht hx_abs)]
      have h_quad :
          HasDerivAt
            (fun t : ℝ ↦
              (1 / 2 : ℝ) * ((ε + t) * |x c₀| - y o) ^ 2 +
                (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
            (ε * |x c₀| ^ 2 - |x c₀| * y o) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (ε + t) * |x c₀| - y o) |x c₀| 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add ε).mul_const |x c₀|).sub_const (y o)
        have h2 :
            HasDerivAt (fun t : ℝ ↦ ((ε + t) * |x c₀| - y o) ^ 2)
              (2 * ((ε + 0) * |x c₀| - y o) * |x c₀|) 0 := by
          convert h1.mul h1 using 1
          · ext t; simp only [Pi.mul_apply]; ring
          · ring
        have h3 := (h2.const_mul (1 / 2 : ℝ)).add_const
          ((1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
        convert h3 using 1
        ring
      exact h_quad.congr_of_eventuallyEq h_ev
    have hray_m :
        HasDerivAt (fun t : ℝ ↦ deepReluWeightsLoss d x y ((W₀ - ε • u) + t • u)) 0 0 := by
      have h_open : IsOpen {t : ℝ | -ε + t < 0} :=
        isOpen_lt (continuous_const.add continuous_id) continuous_const
      have h_ev : (fun t : ℝ ↦ deepReluWeightsLoss d x y ((W₀ - ε • u) + t • u)) =ᶠ[𝓝 0]
          fun _ ↦
            (1 / 2 : ℝ) * (0 - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
        filter_upwards [h_open.mem_nhds (by simpa using neg_lt_zero.mpr hε)] with t ht
        have hsum : (W₀ - ε • u) + t • u = W₀ + (-ε + t) • u := by
          rw [sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
        rw [hsum, deepWeightBoundaryRay_loss, relu_of_neg (mul_neg_of_neg_of_pos ht hx_abs)]
      exact (hasDerivAt_const 0 _).congr_of_eventuallyEq h_ev
    have hip :
        ⟪gradient (deepReluWeightsLoss d x y) (W₀ + ε • u), u⟫ =
          ε * |x c₀| ^ 2 - |x c₀| * y o :=
      inner_gradient_eq_of_hasDerivAt_ray hdiff_p hray_p
    have him : ⟪gradient (deepReluWeightsLoss d x y) (W₀ - ε • u), u⟫ = 0 :=
      inner_gradient_eq_of_hasDerivAt_ray hdiff_m hray_m
    have hcs :
        |ε * |x c₀| ^ 2 - |x c₀| * y o| ≤
          ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
            gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ := by
      have h_in :
          ⟪gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
            gradient (deepReluWeightsLoss d x y) (W₀ - ε • u), u⟫ =
            ε * |x c₀| ^ 2 - |x c₀| * y o := by
        rw [inner_sub_left, hip, him, sub_zero]
      calc
        |ε * |x c₀| ^ 2 - |x c₀| * y o|
          = |⟪gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
              gradient (deepReluWeightsLoss d x y) (W₀ - ε • u), u⟫| := by rw [h_in]
        _ ≤ ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
              gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
              gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ := by rw [hu_norm, mul_one]
    exact ⟨hdiff_p, hdiff_m, hdist, hcs⟩
  refine ⟨W₀, u, c₀, o, hc₀, ho, hu_norm, h_probes, ?_⟩
  have hb_ne : |x c₀| * y o ≠ 0 := mul_ne_zero hx_abs.ne' ho
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (tendsto_abs_mul_sub_div_two_atTop_weights (|x c₀| ^ 2) hb_ne)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨_, _, hdist, hcs⟩ := h_probes ε hε
  rw [hdist]
  exact div_le_div_of_nonneg_right hcs (by linarith : 0 ≤ 2 * ε)

/-- **Remark 1 (failure of global $L$-smoothness for bias-free arbitrary-depth and arbitrary-width
ReLU networks)**: for any hidden depth `D + 1 ≥ 1` (total depth `D + 2 ≥ 2`), any positive layer
widths `d : Fin (D + 3) → ℕ`, any nonzero input `x ≠ 0`, any nonzero target `y ≠ 0`, and any
`L : ℝ`, `deepReluWeightsLoss d x y` is not globally $L$-smooth. -/
theorem not_isGloballyGradLipschitzWith_deepReluWeightsLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) {x : Fin (d 0) → ℝ} (hx : x ≠ 0)
    {y : Fin (d (Fin.last (D + 2))) → ℝ} (hy : y ≠ 0) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (deepReluWeightsLoss d x y) := by
  intro hL
  obtain ⟨W₀, u, _, _, _, _, _, h_probes, h_div⟩ :=
    exists_deepReluWeightsLoss_boundary_probes d hd hx hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div (L + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
        gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ /
      ‖(W₀ + ε • u) - (W₀ - ε • u)‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨_, _, hdist, _⟩ := h_probes ε hε
    have h_dist_pos : 0 < ‖(W₀ + ε • u) - (W₀ - ε • u)‖ := by rw [hdist]; linarith
    rw [div_le_iff₀ h_dist_pos]
    exact isGloballyGradLipschitzWith_iff.mp hL (W₀ + ε • u) (W₀ - ε • u)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- There exists no finite global gradient Lipschitz constant `L : ℝ` for
`deepReluWeightsLoss d x y` when `x ≠ 0` and `y ≠ 0`. -/
theorem not_exists_isGloballyGradLipschitzWith_deepReluWeightsLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) {x : Fin (d 0) → ℝ} (hx : x ≠ 0)
    {y : Fin (d (Fin.last (D + 2))) → ℝ} (hy : y ≠ 0) :
    ¬ ∃ L : ℝ, IsGloballyGradLipschitzWith L (deepReluWeightsLoss d x y) := by
  rintro ⟨L, hL⟩
  exact not_isGloballyGradLipschitzWith_deepReluWeightsLoss d hd hx hy L hL

/-- **Remark 1 (failure of any globally bounded-Hessian proxy for bias-free arbitrary-depth and
arbitrary-width ReLU networks)**: when `x ≠ 0` and `y ≠ 0`, there exists no
everywhere-differentiable vector field $g$ agreeing with $\nabla \mathcal{L}$ at all differentiable
weight configurations and having uniformly bounded Fréchet derivative $\sup_W \|D g(W)\| \le L$. -/
theorem not_exists_uniform_hessian_bound_deepReluWeightsLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) {x : Fin (d 0) → ℝ} (hx : x ≠ 0)
    {y : Fin (d (Fin.last (D + 2))) → ℝ} (hy : y ≠ 0) :
    ¬ ∃ (g : EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex →
          EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex) (L : ℝ),
        (∀ W, DifferentiableAt ℝ (deepReluWeightsLoss d x y) W →
          HasGradientAt (deepReluWeightsLoss d x y) (g W) W) ∧
        Differentiable ℝ g ∧
        ∀ W, ‖fderiv ℝ g W‖ ≤ L := by
  rintro ⟨g, L, hg_grad, hg_diff, hL⟩
  let K : ℝ≥0 := (max L 0).toNNReal
  have hK_lip : LipschitzWith K g := by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun W _ ↦ hg_diff W)
      (fun W _ ↦ ?_) convex_univ
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL W).trans (le_max_left L 0)
  obtain ⟨W₀, u, _, _, _, _, _, h_probes, h_div⟩ :=
    exists_deepReluWeightsLoss_boundary_probes d hd hx hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div ((K : ℝ) + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) -
        gradient (deepReluWeightsLoss d x y) (W₀ - ε • u)‖ /
      ‖(W₀ + ε • u) - (W₀ - ε • u)‖ ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hdiff_p, hdiff_m, hdist, _⟩ := h_probes ε hε
    have hp_eq : g (W₀ + ε • u) = gradient (deepReluWeightsLoss d x y) (W₀ + ε • u) :=
      ((hg_grad _ hdiff_p).gradient).symm
    have hm_eq : g (W₀ - ε • u) = gradient (deepReluWeightsLoss d x y) (W₀ - ε • u) :=
      ((hg_grad _ hdiff_m).gradient).symm
    have h_dist_pos : 0 < ‖(W₀ + ε • u) - (W₀ - ε • u)‖ := by rw [hdist]; linarith
    rw [div_le_iff₀ h_dist_pos, ← hp_eq, ← hm_eq]
    simpa [dist_eq_norm] using hK_lip.dist_le_mul (W₀ + ε • u) (W₀ - ε • u)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

-- Non-vacuity witness: depth-3 bias-free ReLU network of widths `(2, 3, 2, 1)` with nonzero input
-- and nonzero target.
example :
    ∃ (d : Fin 4 → ℕ) (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last 3)) → ℝ),
      (∀ k, 0 < d k) ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ¬ (∃ L : ℝ, IsGloballyGradLipschitzWith L (deepReluWeightsLoss d x y)) := by
  let d : Fin 4 → ℕ := ![2, 3, 2, 1]
  have hd : ∀ k, 0 < d k := by intro k; fin_cases k <;> decide
  let x : Fin (d 0) → ℝ := fun _ ↦ 1
  let y : Fin (d (Fin.last 3)) → ℝ := fun _ ↦ 1
  have hx : x ≠ 0 := by
    intro h
    have h0 : x ⟨0, hd 0⟩ = 0 := congrFun h ⟨0, hd 0⟩
    simp [x] at h0
  have hy : y ≠ 0 := by
    intro h
    have h0 : y ⟨0, hd (Fin.last 3)⟩ = 0 := congrFun h ⟨0, hd (Fin.last 3)⟩
    simp [y] at h0
  exact ⟨d, x, y, hd, hx, hy, not_exists_isGloballyGradLipschitzWith_deepReluWeightsLoss d hd hx hy⟩

end BiasFreeDeepRelu

end Papers.arxiv_2512_22055
