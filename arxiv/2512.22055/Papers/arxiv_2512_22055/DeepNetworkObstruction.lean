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

public import PaperLib.Analysis.Approximation.LipschitzNetwork
public import Papers.arxiv_2512_22055.SmoothnessObstruction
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
# Depth- and Width-Robust Smoothness Obstruction for Affine Multi-Layer ReLU Networks

This module formalizes the arbitrary-depth and arbitrary-width multi-layer generalization in
Remark 1 (`relu_arxiv.tex` lines 258–269) of Ronald Katende,
*Why Smooth Stability Assumptions Fail for ReLU Learning* (`arXiv:2512.22055v1`) for full affine
multi-layer ReLU networks (weights and biases), under standard Lean axioms. The companion bias-free
(homogeneous) multi-layer formalization lives in
`Papers.arxiv_2512_22055.DeepNetworkWeightsObstruction`.

Multi-layer network specifications are built on the canonical carrier
`TauCeti.Neuromanifold.MLPSpec` (`PaperLib.Analysis.Approximation.LipschitzNetwork`). For any
hidden-layer count `D + 1 ≥ 1` (total affine depth `D + 2 ≥ 2`) and any positive layer widths
`d : Fin (D + 3) → ℕ`, we prove the failure of global $L$-smoothness, non-differentiability at
activation boundary crossings, $O(1)$ gradient jumps across $O(\varepsilon)$ boundary perturbations,
and the failure of any globally bounded-Hessian proxy for `deepReluLoss`.

## Main declarations

* `Papers.arxiv_2512_22055.reluMLPSpec`: ReLU `MLPSpec ℝ (D + 2)` of depth `D + 2` with widths
  `d` and ReLU activation `relu` on all `D + 1` hidden layers.
* `Papers.arxiv_2512_22055.deepReluModel` and `Papers.arxiv_2512_22055.deepReluLoss`: Full
  affine multi-layer ReLU network realization and squared-error loss.
* `Papers.arxiv_2512_22055.not_differentiableAt_deepReluLoss_boundary`,
  `Papers.arxiv_2512_22055.exists_deepReluLoss_boundary_probes`,
  `Papers.arxiv_2512_22055.not_isGloballyGradLipschitzWith_deepReluLoss`,
  `Papers.arxiv_2512_22055.not_exists_isGloballyGradLipschitzWith_deepReluLoss`, and
  `Papers.arxiv_2512_22055.not_exists_uniform_hessian_bound_deepReluLoss`: Depth- and
  width-robust obstruction for affine multi-layer ReLU networks (Remark 1).
-/

public section

open Filter InnerProductSpace Matrix Metric Real Set TauCeti.Neuromanifold
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Arbitrary-Depth Multi-Layer ReLU Network Specifications and Losses -/

/-- An arbitrary-depth ReLU multilayer perceptron specification of total affine depth `D + 2`
(`D + 1` hidden ReLU layers followed by a linear output layer) with layer widths
`d : Fin (D + 3) → ℕ`. -/
abbrev reluMLPSpec (D : ℕ) (d : Fin (D + 3) → ℕ) : MLPSpec ℝ (D + 2) where
  width := d
  activation _ := relu

/-- Unfolding lemma for `reluMLPSpec`. -/
theorem reluMLPSpec_def (D : ℕ) (d : Fin (D + 3) → ℕ) :
    reluMLPSpec D d = ⟨d, fun _ ↦ relu⟩ := by rfl

/-- Layer widths of `reluMLPSpec D d`. -/
@[simp]
theorem reluMLPSpec_width (D : ℕ) (d : Fin (D + 3) → ℕ) :
    (reluMLPSpec D d).width = d := by rfl

/-- Hidden activation of `reluMLPSpec D d` is `relu`. -/
@[simp]
theorem reluMLPSpec_activation (D : ℕ) (d : Fin (D + 3) → ℕ) (j : Fin (D + 2 - 1)) :
    (reluMLPSpec D d).activation j = relu := by rfl

/-- Realization of an affine depth-`(D + 2)` ReLU MLP on Euclidean parameters
`Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex`. -/
noncomputable def deepReluModel {D : ℕ} (d : Fin (D + 3) → ℕ)
    (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex) (x : Fin (d 0) → ℝ) :
    Fin (d (Fin.last (D + 2))) → ℝ :=
  (reluMLPSpec D d).realize ((reluMLPSpec D d).parameterEquiv Θ.ofLp) x

/-- Unfolding lemma for `deepReluModel`. -/
theorem deepReluModel_def {D : ℕ} (d : Fin (D + 3) → ℕ)
    (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex) (x : Fin (d 0) → ℝ) :
    deepReluModel d Θ x =
      (reluMLPSpec D d).realize ((reluMLPSpec D d).parameterEquiv Θ.ofLp) x := by rfl

/-- Squared-error loss $\mathcal{L}(\Theta) = \frac{1}{2}\|f(x; \Theta) - y\|^2$ for an affine
depth-`(D + 2)` ReLU MLP. -/
noncomputable def deepReluLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex) : ℝ :=
  (1 / 2 : ℝ) * ∑ o : Fin (d (Fin.last (D + 2))), (deepReluModel d Θ x o - y o) ^ 2

/-- Unfolding lemma for `deepReluLoss`. -/
theorem deepReluLoss_def {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex) :
    deepReluLoss d x y Θ =
      (1 / 2 : ℝ) * ∑ o : Fin (d (Fin.last (D + 2))),
        (deepReluModel d Θ x o - y o) ^ 2 := by rfl

/-! ### Generic Differentiability Off Activation Boundaries and Ray-Slope Helpers -/

/-- Divergence of $|\varepsilon - y| / (2 \varepsilon)$ as $\varepsilon \to 0^+$ when
$y \neq 0$. -/
theorem tendsto_abs_sub_div_two_atTop {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ ↦ |ε - y| / (2 * ε)) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  let δ : ℝ := min (|y| / 2) (|y| / (4 * max B 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < δ := hε.2
  have hε_y2 : ε < |y| / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_B : ε < |y| / (4 * max B 1) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have h_num : |y| / 2 ≤ |ε - y| := by
    have htri : |y| ≤ |ε - y| + |ε| := by
      have h := abs_add_le (y - ε) ε
      simpa [abs_sub_comm] using h
    rw [abs_of_pos hε_pos] at htri
    linarith
  have h_mul : B * (2 * ε) ≤ |y| / 2 := by
    have h1 : 2 * ε * (2 * max B 1) ≤ |y| := by
      have h2 := mul_lt_mul_of_pos_right hε_B (show 0 < 4 * max B 1 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h2
      linarith
    have h2 : B * (2 * ε) ≤ max B 1 * (2 * ε) :=
      mul_le_mul_of_nonneg_right (le_max_left B 1) (by linarith)
    linarith
  rw [le_div_iff₀ (by linarith)]
  exact h_mul.trans h_num

/-- Away from the kink $u = 0$, `relu` is differentiable. -/
theorem differentiableAt_relu_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℝ relu u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact (hasDerivAt_relu_of_neg hneg).differentiableAt
  · exact (hasDerivAt_relu_of_pos hpos).differentiableAt

/-- Extracting the directional slope `⟪gradient loss θ, u⟫` from `DifferentiableAt` and a 1D
ray derivative. -/
theorem inner_gradient_eq_of_hasDerivAt_ray {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → ℝ} {θ u : E} {s : ℝ}
    (hdiff : DifferentiableAt ℝ loss θ)
    (hray : HasDerivAt (fun t : ℝ ↦ loss (θ + t • u)) s 0) :
    ⟪gradient loss θ, u⟫ = s := by
  have hgrad : HasGradientAt loss (gradient loss θ) θ := hdiff.hasGradientAt
  have hgrad0 : HasFDerivAt loss (toDual ℝ E (gradient loss θ)) (θ + (0 : ℝ) • u) := by
    simpa using hgrad.hasFDerivAt
  have haff : HasDerivAt (fun t : ℝ ↦ θ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
  have h1 := hgrad0.comp_hasDerivAt 0 haff
  have h2 : ⟪gradient loss θ, u⟫ = (toDual ℝ E (gradient loss θ)) u := toDual_apply_apply.symm
  rw [h2]
  exact h1.deriv.symm.trans hray.deriv

/-- If at a parameter configuration `Θ` every hidden pre-activation in `reluMLPSpec D d` is
nonzero, then the forward evaluation and squared-error loss are Fréchet differentiable at `Θ`. -/
private theorem differentiableAt_deepRelu_evalPrefix_of_ne_zero {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex)
    (h_ne : ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      (((reluMLPSpec D d).parameterEquiv Θ.ofLp ℓ).1 *ᵥ
        (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ.ofLp) x ℓ.castSucc) j +
        ((reluMLPSpec D d).parameterEquiv Θ.ofLp ℓ).2 j ≠ 0)
    (i : Fin (D + 3)) :
    ∀ j : Fin (d i),
      DifferentiableAt ℝ
        (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
          (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ'.ofLp) x i j) Θ := by
  refine Fin.induction (fun j ↦ ?_) (fun ℓ ih j ↦ ?_) i
  · simp only [MLPSpec.evalPrefix_zero]
    exact (differentiableAt_const (x j) :
      DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦ x j) Θ)
  · have h_pre :
        DifferentiableAt ℝ
          (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
            (((reluMLPSpec D d).parameterEquiv Θ'.ofLp ℓ).1 *ᵥ
              (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ'.ofLp) x
                ℓ.castSucc) j +
            ((reluMLPSpec D d).parameterEquiv Θ'.ofLp ℓ).2 j) Θ := by
      have h_mul :
          DifferentiableAt ℝ
            (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
              ∑ c : Fin (d ℓ.castSucc),
                Θ' ⟨ℓ, .inl (j, c)⟩ *
                  (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ'.ofLp) x
                    ℓ.castSucc c) Θ := by
        refine DifferentiableAt.fun_sum fun c _ ↦ ?_
        have h_w : DifferentiableAt ℝ
            (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
              Θ' ⟨ℓ, .inl (j, c)⟩) Θ :=
          (EuclideanSpace.proj (𝕜 := ℝ)
            (⟨ℓ, .inl (j, c)⟩ : (reluMLPSpec D d).ParameterIndex)).differentiableAt
        exact h_w.mul (ih c)
      have h_b : DifferentiableAt ℝ
          (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
            Θ' ⟨ℓ, .inr j⟩) Θ :=
        (EuclideanSpace.proj (𝕜 := ℝ)
          (⟨ℓ, .inr j⟩ : (reluMLPSpec D d).ParameterIndex)).differentiableAt
      convert h_mul.add h_b using 1
      ext Θ'
      simp [Matrix.mulVec, dotProduct, MLPSpec.parameterEquiv_apply_fst,
        MLPSpec.parameterEquiv_apply_snd]
    have h_eq :
        (fun Θ' : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
          (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ'.ofLp) x ℓ.succ j) =
        fun Θ' ↦ (reluMLPSpec D d).layerActivation ℓ
          ((((reluMLPSpec D d).parameterEquiv Θ'.ofLp ℓ).1 *ᵥ
            (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ'.ofLp) x
              ℓ.castSucc) j +
            ((reluMLPSpec D d).parameterEquiv Θ'.ofLp ℓ).2 j) := by
      ext Θ'
      rw [MLPSpec.evalPrefix_succ]
    rw [h_eq]
    by_cases hℓ : ℓ.val + 1 < D + 2
    · have h_act : (reluMLPSpec D d).layerActivation ℓ = relu := by
        rw [(reluMLPSpec D d).layerActivation_of_lt ℓ hℓ, reluMLPSpec_activation]
      rw [h_act]
      exact (differentiableAt_relu_of_ne_zero (h_ne ℓ hℓ j)).comp Θ h_pre
    · have h_val : ℓ.val + 1 = D + 2 := by have := ℓ.isLt; omega
      have h_act : (reluMLPSpec D d).layerActivation ℓ = id :=
        (reluMLPSpec D d).layerActivation_of_val_add_one_eq ℓ h_val
      rw [h_act]
      exact h_pre

private theorem differentiableAt_deepReluLoss_of_ne_zero {D : ℕ} (d : Fin (D + 3) → ℕ)
    (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (Θ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex)
    (h_ne : ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      (((reluMLPSpec D d).parameterEquiv Θ.ofLp ℓ).1 *ᵥ
        (reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv Θ.ofLp) x ℓ.castSucc) j +
        ((reluMLPSpec D d).parameterEquiv Θ.ofLp ℓ).2 j ≠ 0) :
    DifferentiableAt ℝ (deepReluLoss d x y) Θ := by
  have h_out := differentiableAt_deepRelu_evalPrefix_of_ne_zero d x Θ h_ne (Fin.last (D + 2))
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun o _ ↦ ?_) (1 / 2 : ℝ)
  have h_eq : (fun a : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex ↦
      (deepReluModel d a x o - y o) ^ 2) =
      fun a ↦ ((reluMLPSpec D d).evalPrefix ((reluMLPSpec D d).parameterEquiv a.ofLp) x
        (Fin.last (D + 2)) o - y o) ^ 2 := by
    ext a; rw [deepReluModel_def, MLPSpec.realize_def]
  rw [h_eq]
  exact ((h_out o).sub_const (y o)).pow 2

/-! ### Obstruction for Affine Multi-Layer ReLU Networks of Arbitrary Depth and Width -/

section AffineDeepRelu

private def deepBasisVec {D : ℕ} (d : Fin (D + 3) → ℕ)
    (p₀ : (reluMLPSpec D d).ParameterIndex) :
    EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex :=
  WithLp.toLp 2 (fun p ↦ if p = p₀ then (1 : ℝ) else 0)

private theorem norm_deepBasisVec {D : ℕ} (d : Fin (D + 3) → ℕ)
    (p₀ : (reluMLPSpec D d).ParameterIndex) :
    ‖deepBasisVec d p₀‖ = 1 := by
  have hsq : ‖deepBasisVec d p₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [deepBasisVec, dotProduct]
  nlinarith [norm_nonneg (deepBasisVec d p₀)]

private def deepBoundaryParam {D : ℕ} (d : Fin (D + 3) → ℕ)
    (o : Fin (d (Fin.last (D + 2)))) :
    EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex :=
  WithLp.toLp 2 fun p ↦
    match p with
    | ⟨ℓ, .inl (r, c)⟩ =>
      if ℓ = Fin.last (D + 1) ∧ r.val = o.val ∧ c.val = 0 then 1 else 0
    | ⟨ℓ, .inr r⟩ =>
      if ℓ.val < D then -1
      else if ℓ = (Fin.last D).castSucc then
        if r.val = 0 then 0 else -1
      else 0

private def deepPerturbDir {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k) :
    EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex :=
  deepBasisVec d ⟨(Fin.last D).castSucc, .inr ⟨0, hd (Fin.last D).castSucc.succ⟩⟩

private theorem deepPerturbDir_inl {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (ℓ : Fin (D + 2)) (r : Fin (d ℓ.succ)) (c : Fin (d ℓ.castSucc)) :
    deepPerturbDir d hd ⟨ℓ, .inl (r, c)⟩ = 0 := by
  by_cases h1 : ℓ = (Fin.last D).castSucc
  · subst h1; simp [deepPerturbDir, deepBasisVec]
  · simp [deepPerturbDir, deepBasisVec, h1]

private theorem deepBoundaryRay_evalPrefix_lastHidden {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (o : Fin (d (Fin.last (D + 2)))) (x : Fin (d 0) → ℝ) (t : ℝ)
    (j : Fin (d (Fin.last D).castSucc.succ)) :
    (reluMLPSpec D d).evalPrefix
      ((reluMLPSpec D d).parameterEquiv (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
      x (Fin.last D).castSucc.succ j =
      if j = ⟨0, hd (Fin.last D).castSucc.succ⟩ then relu t else 0 := by
  have h_hidden : ((Fin.last D).castSucc : Fin (D + 2)).val + 1 < D + 2 := by simp
  have h_w :
      ((reluMLPSpec D d).parameterEquiv
        (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp
        (Fin.last D).castSucc).1 = 0 := by
    ext r c
    have h_ne : (Fin.last D).castSucc ≠ Fin.last (D + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp only [MLPSpec.parameterEquiv_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      deepBoundaryParam, Matrix.zero_apply]
    rw [deepPerturbDir_inl]
    simp [h_ne]
  rw [MLPSpec.evalPrefix_succ,
    (reluMLPSpec D d).layerActivation_of_lt (Fin.last D).castSucc h_hidden,
    reluMLPSpec_activation, h_w, Matrix.zero_mulVec]
  dsimp only
  rw [Pi.zero_apply, zero_add]
  by_cases hj : j = ⟨0, hd (Fin.last D).castSucc.succ⟩
  · subst hj
    have h_b :
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp
          (Fin.last D).castSucc).2 ⟨0, hd (Fin.last D).castSucc.succ⟩ = t := by
      simp [MLPSpec.parameterEquiv_apply_snd, deepBoundaryParam, deepPerturbDir, deepBasisVec]
    rw [h_b]
    simp
  · have hj0 : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
    have h_b :
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp
          (Fin.last D).castSucc).2 j = -1 := by
      simp only [MLPSpec.parameterEquiv_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        deepBoundaryParam, deepPerturbDir, deepBasisVec]
      have h_ne : (⟨(Fin.last D).castSucc, .inr j⟩ : (reluMLPSpec D d).ParameterIndex) ≠
          ⟨(Fin.last D).castSucc, .inr ⟨0, hd (Fin.last D).castSucc.succ⟩⟩ := by
        intro h; apply hj; cases h; rfl
      simp [hj0, h_ne]
    rw [h_b]
    simp [hj, relu_of_neg (by norm_num : (-1 : ℝ) < 0)]

private theorem deepBoundaryRay_model {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (o : Fin (d (Fin.last (D + 2)))) (x : Fin (d 0) → ℝ) (t : ℝ)
    (o' : Fin (d (Fin.last (D + 2)))) :
    deepReluModel d (deepBoundaryParam d o + t • deepPerturbDir d hd) x o' =
      if o' = o then relu t else 0 := by
  have h_last_eq : (Fin.last (D + 1) : Fin (D + 2)).castSucc = (Fin.last D).castSucc.succ := by
    ext; simp
  rw [deepReluModel_def, MLPSpec.realize_succ, Pi.add_apply]
  have h_b :
      ((reluMLPSpec D d).parameterEquiv
        (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp (Fin.last (D + 1))).2 o' = 0 := by
    have h_ne_layer : (Fin.last (D + 1) : Fin (D + 2)) ≠ (Fin.last D).castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [MLPSpec.parameterEquiv_apply_snd, deepBoundaryParam, deepPerturbDir, deepBasisVec,
      h_ne_layer]
  rw [h_b, add_zero, Matrix.mulVec, dotProduct]
  have h_h :
      ∀ j : Fin (d (Fin.last (D + 1) : Fin (D + 2)).castSucc),
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
          x (Fin.last (D + 1) : Fin (D + 2)).castSucc j =
          if j.val = 0 then relu t else 0 := by
    intro j
    let j' : Fin (d (Fin.last D).castSucc.succ) := ⟨j.val, by rw [← h_last_eq]; exact j.isLt⟩
    have h_eval_eq :
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
          x (Fin.last (D + 1) : Fin (D + 2)).castSucc j =
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
          x (Fin.last D).castSucc.succ j' := by
      cases h_last_eq
      rfl
    rw [h_eval_eq, deepBoundaryRay_evalPrefix_lastHidden]
    simp [j', Fin.ext_iff]
  let j0 : Fin (d (Fin.last (D + 1) : Fin (D + 2)).castSucc) :=
    ⟨0, hd (Fin.last (D + 1) : Fin (D + 2)).castSucc⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h_rest :
      ∑ j ∈ Finset.univ.erase j0,
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp (Fin.last (D + 1))).1 o' j *
          (reluMLPSpec D d).evalPrefix
            ((reluMLPSpec D d).parameterEquiv
              (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
            x (Fin.last (D + 1) : Fin (D + 2)).castSucc j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j.val ≠ 0 := by
      intro hv; apply Finset.ne_of_mem_erase hj; exact Fin.ext hv
    rw [h_h j]
    simp [hj_ne]
  rw [h_rest, add_zero]
  have h_hj0 :
      (reluMLPSpec D d).evalPrefix
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp)
        x (Fin.last (D + 1) : Fin (D + 2)).castSucc j0 = relu t := by
    simpa [j0] using h_h j0
  rw [h_hj0]
  have h_w0 :
      ((reluMLPSpec D d).parameterEquiv
        (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp (Fin.last (D + 1))).1 o' j0 =
        if o' = o then 1 else 0 := by
    have h_ne_layer : (Fin.last (D + 1) : Fin (D + 2)) ≠ (Fin.last D).castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    simp only [MLPSpec.parameterEquiv_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      deepBoundaryParam, deepPerturbDir, deepBasisVec, j0]
    by_cases ho : o' = o
    · subst ho; simp [h_ne_layer]
    · have ho' : o'.val ≠ o.val := fun h ↦ ho (Fin.ext h)
      simp [ho, ho', h_ne_layer]
  rw [h_w0]
  split_ifs <;> ring

private theorem deepBoundaryRay_loss {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (o : Fin (d (Fin.last (D + 2)))) (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last (D + 2))) → ℝ)
    (t : ℝ) :
    deepReluLoss d x y (deepBoundaryParam d o + t • deepPerturbDir d hd) =
      (1 / 2 : ℝ) * (relu t - y o) ^ 2 +
        (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
  rw [deepReluLoss_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  have h_o :
      deepReluModel d (deepBoundaryParam d o + t • deepPerturbDir d hd) x o = relu t := by
    simp [deepBoundaryRay_model]
  have h_rest :
      ∑ o' ∈ Finset.univ.erase o,
        (deepReluModel d (deepBoundaryParam d o + t • deepPerturbDir d hd) x o' - y o') ^ 2 =
        ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
    refine Finset.sum_congr rfl fun o' ho' ↦ ?_
    simp [deepBoundaryRay_model, Finset.ne_of_mem_erase ho']
  rw [h_o, h_rest]
  ring

private theorem deepBoundaryRay_ne_zero {D : ℕ} (d : Fin (D + 3) → ℕ) (hd : ∀ k, 0 < d k)
    (o : Fin (d (Fin.last (D + 2)))) (x : Fin (d 0) → ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∀ (ℓ : Fin (D + 2)), ℓ.val + 1 < D + 2 → ∀ (j : Fin (d ℓ.succ)),
      (((reluMLPSpec D d).parameterEquiv
        (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp ℓ).1 *ᵥ
        (reluMLPSpec D d).evalPrefix
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp) x ℓ.castSucc) j +
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp ℓ).2 j ≠ 0 := by
  intro ℓ hℓ j
  have hℓ_le : ℓ.val ≤ D := by omega
  have h_w :
      ((reluMLPSpec D d).parameterEquiv
        (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp ℓ).1 = 0 := by
    ext r c
    have hℓ_ne : ℓ ≠ Fin.last (D + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [MLPSpec.parameterEquiv_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      deepBoundaryParam, Matrix.zero_apply]
    rw [deepPerturbDir_inl]
    simp [hℓ_ne]
  rw [h_w, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
  rcases lt_or_eq_of_le hℓ_le with hlt | heq
  · have h_b :
        ((reluMLPSpec D d).parameterEquiv
          (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp ℓ).2 j = -1 := by
      have hℓ_ne : ℓ ≠ (Fin.last D).castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [MLPSpec.parameterEquiv_apply_snd, deepBoundaryParam, deepPerturbDir, deepBasisVec,
        hlt, hℓ_ne]
    rw [h_b]
    norm_num
  · have hℓ_eq : ℓ = (Fin.last D).castSucc := Fin.ext heq
    subst hℓ_eq
    by_cases hj : j = ⟨0, hd (Fin.last D).castSucc.succ⟩
    · subst hj
      have h_b :
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp
            (Fin.last D).castSucc).2 ⟨0, hd (Fin.last D).castSucc.succ⟩ = t := by
        simp [MLPSpec.parameterEquiv_apply_snd, deepBoundaryParam, deepPerturbDir, deepBasisVec]
      rwa [h_b]
    · have hj0 : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      have h_b :
          ((reluMLPSpec D d).parameterEquiv
            (deepBoundaryParam d o + t • deepPerturbDir d hd).ofLp
            (Fin.last D).castSucc).2 j = -1 := by
        simp only [MLPSpec.parameterEquiv_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          deepBoundaryParam, deepPerturbDir, deepBasisVec]
        have h_ne : (⟨(Fin.last D).castSucc, .inr j⟩ : (reluMLPSpec D d).ParameterIndex) ≠
            ⟨(Fin.last D).castSucc, .inr ⟨0, hd (Fin.last D).castSucc.succ⟩⟩ := by
          intro h; apply hj; cases h; rfl
        simp [hj0, h_ne]
      rw [h_b]
      norm_num

/-- **Remark 1 (non-differentiability at an activation boundary in arbitrary depth and width)**:
for any depth `D + 2 ≥ 2`, any positive layer widths `d`, any input `x`, and any nonzero target
`y ≠ 0`, `deepReluLoss d x y` fails to be Fréchet differentiable at a boundary configuration
crossing the last hidden layer's activation hyperplane. -/
theorem not_differentiableAt_deepReluLoss_boundary {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) {y : Fin (d (Fin.last (D + 2))) → ℝ}
    (hy : y ≠ 0) :
    ∃ Θ₀ : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex,
      ¬ DifferentiableAt ℝ (deepReluLoss d x y) Θ₀ := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hy
  let Θ₀ := deepBoundaryParam d o
  let u := deepPerturbDir d hd
  refine ⟨Θ₀, fun hdiff ↦ ?_⟩
  have h_ray : DifferentiableAt ℝ (fun t : ℝ ↦ deepReluLoss d x y (Θ₀ + t • u)) 0 := by
    have h_aff : HasDerivAt (fun t : ℝ ↦ Θ₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add Θ₀
    have h_at : DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ + (0 : ℝ) • u) := by
      simpa using hdiff
    exact (h_at.hasFDerivAt.comp_hasDerivAt 0 h_aff).differentiableAt
  have h_right :
      HasDerivWithinAt (fun t : ℝ ↦ deepReluLoss d x y (Θ₀ + t • u)) (-y o) (Ici 0) 0 := by
    have h_quad :
        HasDerivAt
          (fun t : ℝ ↦
            (1 / 2 : ℝ) * (t - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
          (-y o) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - y o) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const (y o)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - y o) ^ 2) (2 * (0 - y o)) 0 := by
        convert h1.mul h1 using 1
        · ext t; simp only [Pi.mul_apply]; ring
        · ring
      have h3 := (h2.const_mul (1 / 2 : ℝ)).add_const
        ((1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
      convert h3 using 1
      ring
    refine h_quad.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · dsimp only [Θ₀, u]
      have h_r : relu t = t := Real.relu_of_nonneg ht
      rw [deepBoundaryRay_loss, h_r]
    · dsimp only [Θ₀, u]
      have h_r : relu 0 = 0 := Real.relu_zero
      rw [deepBoundaryRay_loss, h_r]
  have h_left :
      HasDerivWithinAt (fun t : ℝ ↦ deepReluLoss d x y (Θ₀ + t • u)) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0)
      ((1 / 2 : ℝ) * (0 - y o) ^ 2 +
        (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)).congr (fun t ht ↦ ?_) ?_
    · dsimp only [Θ₀, u]
      have h_r : relu t = 0 := Real.relu_of_nonpos ht
      rw [deepBoundaryRay_loss, h_r]
    · dsimp only [Θ₀, u]
      have h_r : relu 0 = 0 := Real.relu_zero
      rw [deepBoundaryRay_loss, h_r]
  have hd_right : deriv (fun t : ℝ ↦ deepReluLoss d x y (Θ₀ + t • u)) 0 = -y o :=
    ((h_ray.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (h_right.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hd_left : deriv (fun t : ℝ ↦ deepReluLoss d x y (Θ₀ + t • u)) 0 = 0 :=
    ((h_ray.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)).symm.trans (h_left.derivWithin (uniqueDiffWithinAt_Iic 0))
  exact ho (neg_eq_zero.mp (hd_right.symm.trans hd_left))

/-- **Remark 1 (quantitative boundary jump and diverging gradient difference quotient in arbitrary
depth and width)**: for any depth `D + 2 ≥ 2`, positive widths `d`, input `x`, and nonzero target
`y ≠ 0`, there exist a boundary point $\Theta_0$ and unit direction $u$ such that the probes
$\Theta^\pm(\varepsilon) = \Theta_0 \pm \varepsilon u$ stay at distance $2\varepsilon$, lie at
smooth off-boundary points where `deepReluLoss` is differentiable, and satisfy
$\|\nabla \mathcal{L}(\Theta^+(\varepsilon)) - \nabla \mathcal{L}(\Theta^-(\varepsilon))\| \ge
|\varepsilon - y_o|$ (an $O(1)$ gradient jump as $\varepsilon \to 0^+$). -/
theorem exists_deepReluLoss_boundary_probes {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) {y : Fin (d (Fin.last (D + 2))) → ℝ}
    (hy : y ≠ 0) :
    ∃ (Θ₀ u : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex)
      (o : Fin (d (Fin.last (D + 2)))),
      y o ≠ 0 ∧ ‖u‖ = 1 ∧
      (∀ ε : ℝ, 0 < ε →
        DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ + ε • u) ∧
        DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ - ε • u) ∧
        ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ = 2 * ε ∧
        |ε - y o| ≤
          ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
            gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖) ∧
      Tendsto (fun ε : ℝ ↦
        ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
          gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ /
        ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖) (𝓝[>] 0) atTop := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hy
  let Θ₀ := deepBoundaryParam d o
  let u := deepPerturbDir d hd
  have hu_norm : ‖u‖ = 1 := norm_deepBasisVec d _
  have h_probes : ∀ ε : ℝ, 0 < ε →
      DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ + ε • u) ∧
      DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ - ε • u) ∧
      ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ = 2 * ε ∧
      |ε - y o| ≤
        ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
          gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ := by
    intro ε hε
    have hdiff_p : DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ + ε • u) :=
      differentiableAt_deepReluLoss_of_ne_zero d x y (Θ₀ + ε • u)
        (deepBoundaryRay_ne_zero d hd o x hε.ne')
    have hdiff_m : DifferentiableAt ℝ (deepReluLoss d x y) (Θ₀ - ε • u) := by
      have hm_eq : Θ₀ - ε • u = Θ₀ + (-ε) • u := by rw [sub_eq_add_neg, neg_smul]
      rw [hm_eq]
      exact differentiableAt_deepReluLoss_of_ne_zero d x y (Θ₀ + (-ε) • u)
        (deepBoundaryRay_ne_zero d hd o x (neg_ne_zero.mpr hε.ne'))
    have hdist : ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ = 2 * ε := by
      have hsub : (Θ₀ + ε • u) - (Θ₀ - ε • u) = (2 * ε) • u := by
        rw [add_sub_sub_cancel, ← two_smul ℝ (ε • u), smul_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm, mul_one]
    have hray_p :
        HasDerivAt (fun t : ℝ ↦ deepReluLoss d x y ((Θ₀ + ε • u) + t • u)) (ε - y o) 0 := by
      have h_open : IsOpen {t : ℝ | 0 < ε + t} :=
        isOpen_lt continuous_const (continuous_const.add continuous_id)
      have h_ev : (fun t : ℝ ↦ deepReluLoss d x y ((Θ₀ + ε • u) + t • u)) =ᶠ[𝓝 0]
          fun t : ℝ ↦
            (1 / 2 : ℝ) * ((ε + t) - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
        filter_upwards [h_open.mem_nhds (by simpa using hε)] with t ht
        have hsum : (Θ₀ + ε • u) + t • u = Θ₀ + (ε + t) • u := by
          rw [add_assoc, ← add_smul]
        rw [hsum, deepBoundaryRay_loss d hd o x y (ε + t), relu_of_pos ht]
      have h_quad :
          HasDerivAt
            (fun t : ℝ ↦
              (1 / 2 : ℝ) * ((ε + t) - y o) ^ 2 +
                (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
            (ε - y o) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (ε + t) - y o) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add ε).sub_const (y o)
        have h2 : HasDerivAt (fun t : ℝ ↦ ((ε + t) - y o) ^ 2) (2 * ((ε + 0) - y o)) 0 := by
          convert h1.mul h1 using 1
          · ext t; simp only [Pi.mul_apply]; ring
          · ring
        have h3 := (h2.const_mul (1 / 2 : ℝ)).add_const
          ((1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2)
        convert h3 using 1
        ring
      exact h_quad.congr_of_eventuallyEq h_ev
    have hray_m : HasDerivAt (fun t : ℝ ↦ deepReluLoss d x y ((Θ₀ - ε • u) + t • u)) 0 0 := by
      have h_ev : (fun t : ℝ ↦ deepReluLoss d x y ((Θ₀ - ε • u) + t • u)) =ᶠ[𝓝 0]
          fun _ ↦
            (1 / 2 : ℝ) * (0 - y o) ^ 2 +
              (1 / 2 : ℝ) * ∑ o' ∈ Finset.univ.erase o, (y o') ^ 2 := by
        have h_open : IsOpen {t : ℝ | -ε + t < 0} :=
          isOpen_lt (continuous_const.add continuous_id) continuous_const
        filter_upwards [h_open.mem_nhds (by simpa using neg_lt_zero.mpr hε)] with t ht
        have hsum : (Θ₀ - ε • u) + t • u = Θ₀ + (-ε + t) • u := by
          rw [sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
        rw [hsum, deepBoundaryRay_loss d hd o x y (-ε + t), relu_of_neg ht]
      exact (hasDerivAt_const 0 _).congr_of_eventuallyEq h_ev
    have hip : ⟪gradient (deepReluLoss d x y) (Θ₀ + ε • u), u⟫ = ε - y o :=
      inner_gradient_eq_of_hasDerivAt_ray hdiff_p hray_p
    have him : ⟪gradient (deepReluLoss d x y) (Θ₀ - ε • u), u⟫ = 0 :=
      inner_gradient_eq_of_hasDerivAt_ray hdiff_m hray_m
    have hcs :
        |ε - y o| ≤
          ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
            gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ := by
      have h_in :
          ⟪gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
            gradient (deepReluLoss d x y) (Θ₀ - ε • u), u⟫ = ε - y o := by
        rw [inner_sub_left, hip, him, sub_zero]
      calc
        |ε - y o|
          = |⟪gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
              gradient (deepReluLoss d x y) (Θ₀ - ε • u), u⟫| := by rw [h_in]
        _ ≤ ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
              gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
              gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ := by rw [hu_norm, mul_one]
    exact ⟨hdiff_p, hdiff_m, hdist, hcs⟩
  refine ⟨Θ₀, u, o, ho, hu_norm, h_probes, ?_⟩
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_abs_sub_div_two_atTop ho)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨_, _, hdist, hcs⟩ := h_probes ε hε
  rw [hdist]
  exact div_le_div_of_nonneg_right hcs (by linarith : 0 ≤ 2 * ε)

/-- **Remark 1 (failure of global $L$-smoothness for arbitrary-depth and arbitrary-width affine
ReLU networks)**: for any hidden depth `D + 1 ≥ 1` (total affine depth `D + 2 ≥ 2`), any positive
layer widths `d : Fin (D + 3) → ℕ`, any input `x`, any nonzero target `y ≠ 0`, and any `L : ℝ`,
`deepReluLoss d x y` is not globally $L$-smooth. -/
theorem not_isGloballyGradLipschitzWith_deepReluLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) {y : Fin (d (Fin.last (D + 2))) → ℝ}
    (hy : y ≠ 0) (L : ℝ) :
    ¬ IsGloballyGradLipschitzWith L (deepReluLoss d x y) := by
  intro hL
  obtain ⟨Θ₀, u, _, _, _, h_probes, h_div⟩ :=
    exists_deepReluLoss_boundary_probes d hd x hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div (L + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
        gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ /
      ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨_, _, hdist, _⟩ := h_probes ε hε
    have h_dist_pos : 0 < ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ := by rw [hdist]; linarith
    rw [div_le_iff₀ h_dist_pos]
    exact isGloballyGradLipschitzWith_iff.mp hL (Θ₀ + ε • u) (Θ₀ - ε • u)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

/-- There exists no finite global gradient Lipschitz constant `L : ℝ` for `deepReluLoss d x y`
when `y ≠ 0`. -/
theorem not_exists_isGloballyGradLipschitzWith_deepReluLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) {y : Fin (d (Fin.last (D + 2))) → ℝ}
    (hy : y ≠ 0) :
    ¬ ∃ L : ℝ, IsGloballyGradLipschitzWith L (deepReluLoss d x y) := by
  rintro ⟨L, hL⟩
  exact not_isGloballyGradLipschitzWith_deepReluLoss d hd x hy L hL

/-- **Remark 1 (failure of any globally bounded-Hessian proxy for arbitrary-depth and
arbitrary-width affine ReLU networks)**: when `y ≠ 0`, there exists no everywhere-differentiable
vector field $g$ agreeing with $\nabla \mathcal{L}$ at all differentiable parameters and having
uniformly bounded Fréchet derivative $\sup_\Theta \|D g(\Theta)\| \le L$. -/
theorem not_exists_uniform_hessian_bound_deepReluLoss {D : ℕ} (d : Fin (D + 3) → ℕ)
    (hd : ∀ k, 0 < d k) (x : Fin (d 0) → ℝ) {y : Fin (d (Fin.last (D + 2))) → ℝ}
    (hy : y ≠ 0) :
    ¬ ∃ (g : EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex →
          EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex) (L : ℝ),
        (∀ Θ, DifferentiableAt ℝ (deepReluLoss d x y) Θ →
          HasGradientAt (deepReluLoss d x y) (g Θ) Θ) ∧
        Differentiable ℝ g ∧
        ∀ Θ, ‖fderiv ℝ g Θ‖ ≤ L := by
  rintro ⟨g, L, hg_grad, hg_diff, hL⟩
  let K : ℝ≥0 := (max L 0).toNNReal
  have hK_lip : LipschitzWith K g := by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun Θ _ ↦ hg_diff Θ)
      (fun Θ _ ↦ ?_) convex_univ
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL Θ).trans (le_max_left L 0)
  obtain ⟨Θ₀, u, _, _, _, h_probes, h_div⟩ :=
    exists_deepReluLoss_boundary_probes d hd x hy
  rw [Filter.tendsto_atTop] at h_div
  have h_ev := h_div ((K : ℝ) + 1)
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖gradient (deepReluLoss d x y) (Θ₀ + ε • u) -
        gradient (deepReluLoss d x y) (Θ₀ - ε • u)‖ /
      ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hdiff_p, hdiff_m, hdist, _⟩ := h_probes ε hε
    have hp_eq : g (Θ₀ + ε • u) = gradient (deepReluLoss d x y) (Θ₀ + ε • u) :=
      ((hg_grad _ hdiff_p).gradient).symm
    have hm_eq : g (Θ₀ - ε • u) = gradient (deepReluLoss d x y) (Θ₀ - ε • u) :=
      ((hg_grad _ hdiff_m).gradient).symm
    have h_dist_pos : 0 < ‖(Θ₀ + ε • u) - (Θ₀ - ε • u)‖ := by rw [hdist]; linarith
    rw [div_le_iff₀ h_dist_pos, ← hp_eq, ← hm_eq]
    simpa [dist_eq_norm] using hK_lip.dist_le_mul (Θ₀ + ε • u) (Θ₀ - ε • u)
  rcases (h_ev.and h_le).exists with ⟨ε, h1, h2⟩
  linarith

-- Non-vacuity witness: depth-3 affine ReLU network of widths `(2, 3, 2, 1)` with nonzero target.
example :
    ∃ (d : Fin 4 → ℕ) (x : Fin (d 0) → ℝ) (y : Fin (d (Fin.last 3)) → ℝ),
      (∀ k, 0 < d k) ∧ y ≠ 0 ∧
      ¬ (∃ L : ℝ, IsGloballyGradLipschitzWith L (deepReluLoss d x y)) := by
  let d : Fin 4 → ℕ := ![2, 3, 2, 1]
  have hd : ∀ k, 0 < d k := by intro k; fin_cases k <;> decide
  let x : Fin (d 0) → ℝ := fun _ ↦ 1
  let y : Fin (d (Fin.last 3)) → ℝ := fun _ ↦ 1
  have hy : y ≠ 0 := by
    intro h
    have h0 : y ⟨0, hd (Fin.last 3)⟩ = 0 := congrFun h ⟨0, hd (Fin.last 3)⟩
    simp [y] at h0
  exact ⟨d, x, y, hd, hy, not_exists_isGloballyGradLipschitzWith_deepReluLoss d hd x hy⟩

end AffineDeepRelu

end Papers.arxiv_2512_22055
