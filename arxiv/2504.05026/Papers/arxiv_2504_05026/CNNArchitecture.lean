module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation

import Mathlib.Tactic.FinCases

/-!
# 2D Convolutional Neural Network Architecture and Activation Conditions

This module formalizes the two-dimensional convolutional neural network (CNN) architecture and the
activation-function conditions from Section 4 and Appendix A of Martin Eigel,
Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for high-dimensional
parametric obstacle problems* (`arXiv:2504.05026v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multi-channel 2D grid tensors (`GridTensor`)**: `GridTensor C H W := Fin C → Fin H → Fin W → ℝ`
   equipped with the supremum norm `supNorm`, Euclidean `\ell^2` norm `l2Norm`, norm-equivalence
   bounds, compact hypercube predicate `inBox`, channel concatenation `concat`, and pointwise
   activation `actTensor`.
2. **2D convolutional layers and networks (`Conv2DLayer`, `Conv2DNet`)**: zero-padded strided 2D
   cross-correlation layers with exact parameter counts `cOut * cIn * kH * kW + cOut`, continuity,
   exact `1 × 1` linear layer fusion (`fuse1x1`, `compLeft1x1`, `compRight1x1ZeroBias`),
   `3 × 3` zero-padded embedding (`to3x3`), block-diagonal parallelization (`parallel`), network
   realization (`realize`), last-layer parameter tracking (`lastLayerParamCount`), serial
   composition (`compPointwise`), splicing (`spliceLeft1x1`), and parallelization
   (`parallelPointwise`, `parallelHead3x3`).
3. **Activation conditions and canonical softplus witness (`SatisfiesActivationAssump`)**:
   formalizes `\label{ass: sigma}` and proves `satisfiesActivationAssump_softplus` on the canonical
   upstream `Real.softplus` (`PaperLib.Analysis.Matrix.DissipativeExponential`).
-/

@[expose] public section

namespace Papers.arxiv_2504_05026

/-! ### 1. Multi-Channel 2D Grid Tensors -/

section GridTensor

/-- A multi-channel 2D grid tensor of shape `C × H × W` over `ℝ`. -/
abbrev GridTensor (C H W : ℕ) := Fin C → Fin H → Fin W → ℝ

namespace GridTensor

/-- Supremum (`L^∞`) norm `max_{c, i, j} |x c i j|` on `GridTensor C H W` (equal to `0` when
`C * H * W = 0`). -/
def supNorm {C H W : ℕ} (x : GridTensor C H W) : ℝ := ‖x‖

/-- Definitional unfolding of `GridTensor.supNorm`. -/
theorem supNorm_def {C H W : ℕ} (x : GridTensor C H W) : x.supNorm = ‖x‖ := rfl

/-- Nonnegativity of `GridTensor.supNorm`. -/
theorem supNorm_nonneg {C H W : ℕ} (x : GridTensor C H W) : 0 ≤ x.supNorm := norm_nonneg x

@[simp, grind =]
theorem supNorm_zero {C H W : ℕ} : (0 : GridTensor C H W).supNorm = 0 := norm_zero

/-- Triangle inequality for `GridTensor.supNorm`. -/
theorem supNorm_add_le {C H W : ℕ} (x y : GridTensor C H W) :
    (x + y).supNorm ≤ x.supNorm + y.supNorm :=
  norm_add_le x y

/-- Homogeneity of `GridTensor.supNorm`. -/
theorem supNorm_smul {C H W : ℕ} (a : ℝ) (x : GridTensor C H W) :
    (a • x).supNorm = |a| * x.supNorm := by
  simp [supNorm_def, norm_smul]

/-- Coordinatewise domination `|x c i j| ≤ x.supNorm`. -/
theorem abs_le_supNorm {C H W : ℕ} (x : GridTensor C H W) (c : Fin C) (i : Fin H) (j : Fin W) :
    |x c i j| ≤ x.supNorm :=
  calc
    |x c i j| = ‖x c i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x c i‖ := norm_le_pi_norm (x c i) j
    _ ≤ ‖x c‖ := norm_le_pi_norm (x c) i
    _ ≤ ‖x‖ := norm_le_pi_norm x c

/-- Characterization `x.supNorm ≤ B ↔ ∀ c i j, |x c i j| ≤ B` for `0 ≤ B`. -/
theorem supNorm_le_iff {C H W : ℕ} {B : ℝ} (hB : 0 ≤ B) (x : GridTensor C H W) :
    x.supNorm ≤ B ↔ ∀ (c : Fin C) (i : Fin H) (j : Fin W), |x c i j| ≤ B := by
  simp only [supNorm_def, pi_norm_le_iff_of_nonneg hB, Real.norm_eq_abs]

/-- Characterization `(x - y).supNorm ≤ ε ↔ ∀ c i j, |x c i j - y c i j| ≤ ε` for `0 ≤ ε`. -/
theorem supNorm_sub_le_iff {C H W : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x y : GridTensor C H W) :
    (x - y).supNorm ≤ ε ↔ ∀ (c : Fin C) (i : Fin H) (j : Fin W), |x c i j - y c i j| ≤ ε :=
  supNorm_le_iff hε (x - y)

/-- Euclidean `\ell^2` norm `(∑_{c, i, j} (x c i j)^2)^{1/2}` on `GridTensor C H W`. -/
noncomputable def l2Norm {C H W : ℕ} (x : GridTensor C H W) : ℝ :=
  Real.sqrt (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (x c i j) ^ 2)

/-- Definitional unfolding of `GridTensor.l2Norm`. -/
theorem l2Norm_def {C H W : ℕ} (x : GridTensor C H W) :
    x.l2Norm = Real.sqrt (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (x c i j) ^ 2) :=
  rfl

/-- Nonnegativity of `GridTensor.l2Norm`. -/
theorem l2Norm_nonneg {C H W : ℕ} (x : GridTensor C H W) : 0 ≤ x.l2Norm :=
  Real.sqrt_nonneg _

/-- `supNorm ≤ l2Norm` on any `GridTensor C H W`. -/
theorem supNorm_le_l2Norm {C H W : ℕ} (x : GridTensor C H W) : x.supNorm ≤ x.l2Norm := by
  rw [supNorm_le_iff (l2Norm_nonneg x)]
  intro c i j
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (x c i j) ^ 2 ≤ ∑ j' : Fin W, (x c i j') ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin W, (x c i j') ^ 2 ≤ ∑ i' : Fin H, ∑ j' : Fin W, (x c i' j') ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h3 : ∑ i' : Fin H, ∑ j' : Fin W, (x c i' j') ^ 2 ≤
      ∑ c' : Fin C, ∑ i' : Fin H, ∑ j' : Fin W, (x c' i' j') ^ 2 :=
    Finset.single_le_sum
      (fun c' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ c)
  linarith

/-- `l2Norm ≤ √(C * H * W) * supNorm` on any `GridTensor C H W`. -/
theorem l2Norm_le_sqrt_mul_supNorm {C H W : ℕ} (x : GridTensor C H W) :
    x.l2Norm ≤ Real.sqrt ((C * H * W : ℕ) : ℝ) * x.supNorm := by
  have hsq : ∀ (c : Fin C) (i : Fin H) (j : Fin W), (x c i j) ^ 2 ≤ x.supNorm ^ 2 := by
    intro c i j
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x c i j), supNorm_nonneg x]) (abs_le_supNorm x c i j)
  have hsum : ∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (x c i j) ^ 2 ≤
      ((C * H * W : ℕ) : ℝ) * x.supNorm ^ 2 := by
    calc
      ∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (x c i j) ^ 2
        ≤ ∑ _c : Fin C, ∑ _i : Fin H, ∑ _j : Fin W, x.supNorm ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hsq c i j
      _ = ((C * H * W : ℕ) : ℝ) * x.supNorm ^ 2 := by
          simp [Nat.cast_mul, mul_assoc]
  calc
    x.l2Norm ≤ Real.sqrt (((C * H * W : ℕ) : ℝ) * x.supNorm ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((C * H * W : ℕ) : ℝ) * Real.sqrt (x.supNorm ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt ((C * H * W : ℕ) : ℝ) * x.supNorm := by
        rw [Real.sqrt_sq (supNorm_nonneg x)]

/-- Coordinatewise compact hypercube `[-M, M]^{C × H × W}` membership predicate. -/
def inBox {C H W : ℕ} (M : ℝ) (x : GridTensor C H W) : Prop :=
  ∀ (c : Fin C) (i : Fin H) (j : Fin W), |x c i j| ≤ M

/-- Definitional unfolding of `GridTensor.inBox`. -/
theorem inBox_def {C H W : ℕ} (M : ℝ) (x : GridTensor C H W) :
    x.inBox M ↔ ∀ (c : Fin C) (i : Fin H) (j : Fin W), |x c i j| ≤ M :=
  Iff.rfl

/-- Hypercube membership `x.inBox M` is equivalent to `x.supNorm ≤ M` for `0 ≤ M`. -/
theorem inBox_iff_supNorm_le {C H W : ℕ} {M : ℝ} (hM : 0 ≤ M) (x : GridTensor C H W) :
    x.inBox M ↔ x.supNorm ≤ M :=
  (supNorm_le_iff hM x).symm

/-- Monotonicity of `GridTensor.inBox` in the radius `M`. -/
theorem inBox_mono {C H W : ℕ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) {x : GridTensor C H W}
    (hx : x.inBox M₁) : x.inBox M₂ :=
  fun c i j ↦ (hx c i j).trans hM

/-- Compactness of the hypercube `{x : GridTensor C H W | x.inBox M}`. -/
theorem isCompact_inBox {C H W : ℕ} (M : ℝ) : IsCompact {x : GridTensor C H W | x.inBox M} := by
  have heq : {x : GridTensor C H W | x.inBox M} =
      Set.pi Set.univ fun _ : Fin C ↦ Set.pi Set.univ fun _ : Fin H ↦
        Set.pi Set.univ fun _ : Fin W ↦ Set.Icc (-M) M := by
    ext x
    simp only [Set.mem_ofPred_eq, inBox, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      abs_le]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Concatenate two grid tensors along the channel axis. -/
def concat {C₁ C₂ H W : ℕ} (x : GridTensor C₁ H W) (y : GridTensor C₂ H W) :
    GridTensor (C₁ + C₂) H W :=
  Fin.addCases x y

/-- Definitional unfolding of `GridTensor.concat`. -/
theorem concat_def {C₁ C₂ H W : ℕ} (x : GridTensor C₁ H W) (y : GridTensor C₂ H W) :
    x.concat y = Fin.addCases x y :=
  rfl

@[simp, grind =]
theorem concat_inl {C₁ C₂ H W : ℕ} (x : GridTensor C₁ H W) (y : GridTensor C₂ H W)
    (c : Fin C₁) (i : Fin H) (j : Fin W) :
    (x.concat y) (Fin.castAdd C₂ c) i j = x c i j := by
  simp [concat]

@[simp, grind =]
theorem concat_inr {C₁ C₂ H W : ℕ} (x : GridTensor C₁ H W) (y : GridTensor C₂ H W)
    (c : Fin C₂) (i : Fin H) (j : Fin W) :
    (x.concat y) (Fin.natAdd C₁ c) i j = y c i j := by
  simp [concat]

/-- Channel concatenation preserves `inBox M`. -/
theorem inBox_concat {C₁ C₂ H W : ℕ} {M : ℝ} {x : GridTensor C₁ H W} {y : GridTensor C₂ H W}
    (hx : x.inBox M) (hy : y.inBox M) : (x.concat y).inBox M := by
  intro c i j
  refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c
  · simpa using hx c₁ i j
  · simpa using hy c₂ i j

/-- Apply a scalar activation function `τ : ℝ → ℝ` pointwise across all entries of a tensor. -/
def actTensor {C H W : ℕ} (τ : ℝ → ℝ) (x : GridTensor C H W) : GridTensor C H W :=
  fun c i j ↦ τ (x c i j)

/-- Definitional unfolding of `GridTensor.actTensor`. -/
theorem actTensor_def {C H W : ℕ} (τ : ℝ → ℝ) (x : GridTensor C H W) :
    actTensor τ x = fun c i j ↦ τ (x c i j) :=
  rfl

@[simp, grind =]
theorem actTensor_apply {C H W : ℕ} (τ : ℝ → ℝ) (x : GridTensor C H W)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    actTensor τ x c i j = τ (x c i j) := rfl

/-- Pointwise application of a continuous activation function `τ` is continuous. -/
theorem continuous_actTensor {C H W : ℕ} {τ : ℝ → ℝ} (hτ : Continuous τ) :
    Continuous (actTensor (C := C) (H := H) (W := W) τ) :=
  continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
    hτ.comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_apply c)))

end GridTensor

end GridTensor

/-! ### 2. Two-Dimensional Convolutional Layers -/

section Conv2DLayer

/-- A 2D convolutional layer with `cIn` input channels, `cOut` output channels, kernel size
`kH × kW`, stride `stride`, and symmetric zero-padding `pad`. -/
@[ext]
structure Conv2DLayer (cIn cOut kH kW stride pad : ℕ) where
  /-- Convolution kernel `K ∈ ℝ^{cOut × cIn × kH × kW}`. -/
  weight : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ
  /-- Channelwise bias `B ∈ ℝ^{cOut}`. -/
  bias : Fin cOut → ℝ

namespace Conv2DLayer

/-- Exact trainable parameter count `cOut * cIn * kH * kW + cOut` of a 2D convolutional layer. -/
def paramCount {cIn cOut kH kW stride pad : ℕ} : Conv2DLayer cIn cOut kH kW stride pad → ℕ
  | _ => cOut * cIn * kH * kW + cOut

@[simp, grind =]
theorem paramCount_eq {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    L.paramCount = cOut * cIn * kH * kW + cOut := rfl

/-- Zero-padded input lookup at `(stride * oh + kh - pad, stride * ow + kw - pad)`. -/
def samplePadded {cIn hIn wIn : ℕ} (stride pad : ℕ) (x : GridTensor cIn hIn wIn)
    (ci : Fin cIn) (oh kh ow kw : ℕ) : ℝ :=
  let ih : ℤ := (oh : ℤ) * stride + (kh : ℤ) - (pad : ℤ)
  let iw : ℤ := (ow : ℤ) * stride + (kw : ℤ) - (pad : ℤ)
  if h : 0 ≤ ih ∧ ih < hIn ∧ 0 ≤ iw ∧ iw < wIn then
    x ci ⟨ih.toNat, by omega⟩ ⟨iw.toNat, by omega⟩
  else 0

/-- Definitional unfolding of `Conv2DLayer.samplePadded`. -/
theorem samplePadded_def {cIn hIn wIn : ℕ} (stride pad : ℕ) (x : GridTensor cIn hIn wIn)
    (ci : Fin cIn) (oh kh ow kw : ℕ) :
    samplePadded stride pad x ci oh kh ow kw =
      let ih : ℤ := (oh : ℤ) * stride + (kh : ℤ) - (pad : ℤ)
      let iw : ℤ := (ow : ℤ) * stride + (kw : ℤ) - (pad : ℤ)
      if h : 0 ≤ ih ∧ ih < hIn ∧ 0 ≤ iw ∧ iw < wIn then
        x ci ⟨ih.toNat, by omega⟩ ⟨iw.toNat, by omega⟩
      else 0 :=
  rfl

/-- Evaluation of `samplePadded` when both shifted coordinates lie inside `hIn × wIn`. -/
theorem samplePadded_eq_of_bounds {cIn hIn wIn : ℕ} (stride pad : ℕ) (x : GridTensor cIn hIn wIn)
    (ci : Fin cIn) {oh kh ow kw : ℕ}
    (h1 : 0 ≤ (oh : ℤ) * stride + kh - pad) (h2 : (oh : ℤ) * stride + kh - pad < hIn)
    (h3 : 0 ≤ (ow : ℤ) * stride + kw - pad) (h4 : (ow : ℤ) * stride + kw - pad < wIn) :
    samplePadded stride pad x ci oh kh ow kw =
      x ci ⟨((oh : ℤ) * stride + kh - pad).toNat, by omega⟩
        ⟨((ow : ℤ) * stride + kw - pad).toNat, by omega⟩ := by
  dsimp only [samplePadded]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2, h3, h4⟩ h

/-- Evaluation of `samplePadded` when shifted coordinates fall outside `hIn × wIn`. -/
theorem samplePadded_eq_zero_of_not {cIn hIn wIn : ℕ} (stride pad : ℕ)
    (x : GridTensor cIn hIn wIn) (ci : Fin cIn) {oh kh ow kw : ℕ}
    (h : ¬ (0 ≤ (oh : ℤ) * stride + kh - pad ∧ (oh : ℤ) * stride + kh - pad < hIn ∧
            0 ≤ (ow : ℤ) * stride + kw - pad ∧ (ow : ℤ) * stride + kw - pad < wIn)) :
    samplePadded stride pad x ci oh kh ow kw = 0 := by
  dsimp only [samplePadded]
  exact dite_eq_right h

/-- Center lookup `samplePadded 1 1 x ci i.1 1 j.1 1` recovers `x ci i j`. -/
@[simp, grind =]
theorem samplePadded_center {cIn H W : ℕ} (x : GridTensor cIn H W)
    (ci : Fin cIn) (i : Fin H) (j : Fin W) :
    samplePadded 1 1 x ci i.1 1 j.1 1 = x ci i j := by
  rw [samplePadded_eq_of_bounds 1 1 x ci (by omega) (by omega) (by omega) (by omega)]
  congr 1 <;> (ext; dsimp; omega)

/-- Box bound `|samplePadded stride pad x ci oh kh ow kw| ≤ M` whenever `x.inBox M` and
`0 ≤ M`. -/
theorem abs_samplePadded_le {cIn hIn wIn : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (stride pad : ℕ) {x : GridTensor cIn hIn wIn} (hx : x.inBox M)
    (ci : Fin cIn) (oh kh ow kw : ℕ) :
    |samplePadded stride pad x ci oh kh ow kw| ≤ M := by
  dsimp only [samplePadded]
  split_ifs with h
  · exact hx ci _ _
  · simpa using hM

/-- Continuity of `samplePadded stride pad · ci oh kh ow kw`. -/
theorem continuous_samplePadded {cIn hIn wIn : ℕ} (stride pad : ℕ)
    (ci : Fin cIn) (oh kh ow kw : ℕ) :
    Continuous fun x : GridTensor cIn hIn wIn ↦ samplePadded stride pad x ci oh kh ow kw := by
  dsimp only [samplePadded]
  split_ifs with h
  · fun_prop
  · exact continuous_const

/-- Zero-padded strided 2D cross-correlation evaluation mapping `GridTensor cIn hIn wIn` to
`GridTensor cOut hOut wOut`. -/
def eval {cIn cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) (x : GridTensor cIn hIn wIn) :
    GridTensor cOut hOut wOut :=
  fun co oh ow ↦
    L.bias co + ∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
      L.weight co ci kh kw * samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1

/-- Definitional unfolding of `Conv2DLayer.eval`. -/
theorem eval_def {cIn cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) (x : GridTensor cIn hIn wIn) :
    L.eval (hOut := hOut) (wOut := wOut) x =
      fun co oh ow ↦
        L.bias co + ∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
          L.weight co ci kh kw * samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1 :=
  rfl

/-- Coordinatewise evaluation of `Conv2DLayer.eval`. -/
theorem eval_apply {cIn cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) (x : GridTensor cIn hIn wIn)
    (co : Fin cOut) (oh : Fin hOut) (ow : Fin wOut) :
    L.eval (hOut := hOut) (wOut := wOut) x co oh ow =
      L.bias co + ∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
        L.weight co ci kh kw * samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1 :=
  rfl

@[simp, grind =]
theorem eval_1x1 {cIn cOut H W : ℕ} (L : Conv2DLayer cIn cOut 1 1 1 0)
    (x : GridTensor cIn H W) (co : Fin cOut) (i : Fin H) (j : Fin W) :
    L.eval (hOut := H) (wOut := W) x co i j =
      L.bias co + ∑ ci : Fin cIn, L.weight co ci 0 0 * x ci i j := by
  have h1 : (0 : ℤ) ≤ (i.1 : ℤ) * 1 + 0 - 0 ∧ (i.1 : ℤ) * 1 + 0 - 0 < H := by omega
  have h2 : (0 : ℤ) ≤ (j.1 : ℤ) * 1 + 0 - 0 ∧ (j.1 : ℤ) * 1 + 0 - 0 < W := by omega
  rw [eval_apply]
  simp only [Fin.sum_univ_one, Fin.isValue, Fin.val_zero, samplePadded, Nat.cast_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun ci _ ↦ ?_
  split_ifs with h
  · congr 2 <;> (ext; dsimp; omega)
  · exact absurd ⟨h1.1, h1.2, h2.1, h2.2⟩ h

/-- Padded sampling commutes with a zero-bias `1 × 1` linear layer. -/
theorem samplePadded_eval_1x1ZeroBias {cIn cMid hIn wIn stride pad : ℕ}
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) (hbias : ∀ cm, L₁.bias cm = 0)
    (x : GridTensor cIn hIn wIn) (cm : Fin cMid) (oh kh ow kw : ℕ) :
    samplePadded stride pad (L₁.eval (hOut := hIn) (wOut := wIn) x) cm oh kh ow kw =
      ∑ ci : Fin cIn, L₁.weight cm ci 0 0 * samplePadded stride pad x ci oh kh ow kw := by
  dsimp only [samplePadded]
  split_ifs with h
  · simp [eval_1x1, hbias]
  · simp

/-- Every `Conv2DLayer.eval` defines a continuous map between grid tensor spaces. -/
theorem continuous_eval {cIn cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    Continuous (L.eval (hIn := hIn) (wIn := wIn) (hOut := hOut) (wOut := wOut)) := by
  refine continuous_pi fun co ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
  dsimp only [eval]
  have hterm : ∀ (ci : Fin cIn) (kh : Fin kH) (kw : Fin kW),
      Continuous fun x : GridTensor cIn hIn wIn ↦
        L.weight co ci kh kw * samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1 :=
    fun ci kh kw ↦ continuous_const.mul (continuous_samplePadded stride pad ci oh.1 kh.1 ow.1 kw.1)
  fun_prop

/-- Exact fusion of two compatible `1 × 1` convolutional layers `L₂ ∘ L₁` into a single `1 × 1`
convolutional layer. -/
def fuse1x1 {cIn cMid cOut : ℕ} (L₂ : Conv2DLayer cMid cOut 1 1 1 0)
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) : Conv2DLayer cIn cOut 1 1 1 0 where
  weight co ci _ _ := ∑ cm : Fin cMid, L₂.weight co cm 0 0 * L₁.weight cm ci 0 0
  bias co := L₂.bias co + ∑ cm : Fin cMid, L₂.weight co cm 0 0 * L₁.bias cm

@[simp, grind =]
theorem eval_fuse1x1 {cIn cMid cOut H W : ℕ} (L₂ : Conv2DLayer cMid cOut 1 1 1 0)
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) (x : GridTensor cIn H W) :
    (L₂.fuse1x1 L₁).eval (hOut := H) (wOut := W) x =
      L₂.eval (hOut := H) (wOut := W) (L₁.eval (hOut := H) (wOut := W) x) := by
  ext co i j
  rw [eval_1x1, eval_1x1]
  simp only [fuse1x1, eval_1x1, Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  ring

/-- Left-compose a `1 × 1` layer `L₂` onto an arbitrary `Conv2DLayer` `L₁` without increasing
kernel size, stride, or padding. -/
def compLeft1x1 {cIn cMid cOut kH kW stride pad : ℕ} (L₂ : Conv2DLayer cMid cOut 1 1 1 0)
    (L₁ : Conv2DLayer cIn cMid kH kW stride pad) : Conv2DLayer cIn cOut kH kW stride pad where
  weight co ci kh kw := ∑ cm : Fin cMid, L₂.weight co cm 0 0 * L₁.weight cm ci kh kw
  bias co := L₂.bias co + ∑ cm : Fin cMid, L₂.weight co cm 0 0 * L₁.bias cm

@[simp, grind =]
theorem eval_compLeft1x1 {cIn cMid cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L₂ : Conv2DLayer cMid cOut 1 1 1 0) (L₁ : Conv2DLayer cIn cMid kH kW stride pad)
    (x : GridTensor cIn hIn wIn) :
    (L₂.compLeft1x1 L₁).eval (hOut := hOut) (wOut := wOut) x =
      L₂.eval (L₁.eval (hOut := hOut) (wOut := wOut) x) := by
  ext co oh ow
  rw [eval_1x1]
  simp only [compLeft1x1, eval_apply, Finset.sum_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hswap : ∀ ci : Fin cIn,
      (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ cm : Fin cMid,
        (L₂.weight co cm 0 0 * L₁.weight cm ci kh kw) *
          samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) =
      ∑ cm : Fin cMid, ∑ kh : Fin kH, ∑ kw : Fin kW,
        L₂.weight co cm 0 0 * (L₁.weight cm ci kh kw *
          samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) := by
    intro ci
    calc
      ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ cm : Fin cMid,
          (L₂.weight co cm 0 0 * L₁.weight cm ci kh kw) *
            samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1
        = ∑ kh : Fin kH, ∑ cm : Fin cMid, ∑ kw : Fin kW,
            (L₂.weight co cm 0 0 * L₁.weight cm ci kh kw) *
              samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1 :=
          Finset.sum_congr rfl fun kh _ ↦ Finset.sum_comm
      _ = ∑ cm : Fin cMid, ∑ kh : Fin kH, ∑ kw : Fin kW,
            (L₂.weight co cm 0 0 * L₁.weight cm ci kh kw) *
              samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1 :=
          Finset.sum_comm
      _ = ∑ cm : Fin cMid, ∑ kh : Fin kH, ∑ kw : Fin kW,
            L₂.weight co cm 0 0 * (L₁.weight cm ci kh kw *
              samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) :=
          Finset.sum_congr rfl fun cm _ ↦ Finset.sum_congr rfl fun kh _ ↦
            Finset.sum_congr rfl fun kw _ ↦ by ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  ring

/-- Right-compose a zero-bias `1 × 1` layer `L₁` into an arbitrary `Conv2DLayer` `L₂` without
changing kernel size, stride, or padding. -/
def compRight1x1ZeroBias {cIn cMid cOut kH kW stride pad : ℕ}
    (L₂ : Conv2DLayer cMid cOut kH kW stride pad)
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) : Conv2DLayer cIn cOut kH kW stride pad where
  weight co ci kh kw := ∑ cm : Fin cMid, L₂.weight co cm kh kw * L₁.weight cm ci 0 0
  bias := L₂.bias

@[simp, grind =]
theorem eval_compRight1x1ZeroBias {cIn cMid cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L₂ : Conv2DLayer cMid cOut kH kW stride pad)
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) (hbias : ∀ cm, L₁.bias cm = 0)
    (x : GridTensor cIn hIn wIn) :
    (L₂.compRight1x1ZeroBias L₁).eval (hOut := hOut) (wOut := wOut) x =
      L₂.eval (hOut := hOut) (wOut := wOut) (L₁.eval (hOut := hIn) (wOut := wIn) x) := by
  ext co oh ow
  simp only [compRight1x1ZeroBias, eval_apply, samplePadded_eval_1x1ZeroBias L₁ hbias,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  calc
    (∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ cm : Fin cMid,
        (L₂.weight co cm kh kw * L₁.weight cm ci 0 0) *
          samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1)
      = ∑ ci : Fin cIn, ∑ cm : Fin cMid, ∑ kh : Fin kH, ∑ kw : Fin kW,
          L₂.weight co cm kh kw * (L₁.weight cm ci 0 0 *
            samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) := by
        refine Finset.sum_congr rfl fun ci _ ↦ ?_
        refine (Finset.sum_congr rfl fun kh _ ↦ Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun cm _ ↦ Finset.sum_congr rfl fun kh _ ↦
          Finset.sum_congr rfl fun kw _ ↦ by ring
    _ = ∑ cm : Fin cMid, ∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
          L₂.weight co cm kh kw * (L₁.weight cm ci 0 0 *
            samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) :=
        Finset.sum_comm
    _ = ∑ cm : Fin cMid, ∑ kh : Fin kH, ∑ kw : Fin kW, ∑ ci : Fin cIn,
          L₂.weight co cm kh kw * (L₁.weight cm ci 0 0 *
            samplePadded stride pad x ci oh.1 kh.1 ow.1 kw.1) := by
        refine Finset.sum_congr rfl fun cm _ ↦ ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun kh _ ↦ Finset.sum_comm

/-- Transport a `Conv2DLayer` along equalities of kernel size, stride, and padding. -/
def castShape {cIn cOut kH kW stride pad kH' kW' stride' pad' : ℕ}
    (hkH : kH = kH') (hkW : kW = kW') (hs : stride = stride') (hp : pad = pad')
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    Conv2DLayer cIn cOut kH' kW' stride' pad' :=
  hkH ▸ hkW ▸ hs ▸ hp ▸ L

@[simp, grind =]
theorem eval_castShape {cIn cOut kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) (x : GridTensor cIn hIn wIn) :
    (L.castShape rfl rfl rfl rfl).eval (hOut := hOut) (wOut := wOut) x =
      L.eval (hOut := hOut) (wOut := wOut) x := rfl

@[simp, grind =]
theorem paramCount_castShape {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (L.castShape rfl rfl rfl rfl).paramCount = L.paramCount := rfl

/-- Embed a `1 × 1` layer as an equivalent `3 × 3` stride-1 padding-1 layer with center weight. -/
def to3x3 {cIn cOut : ℕ} (L : Conv2DLayer cIn cOut 1 1 1 0) : Conv2DLayer cIn cOut 3 3 1 1 where
  weight co ci kh kw := if kh.1 = 1 ∧ kw.1 = 1 then L.weight co ci 0 0 else 0
  bias := L.bias

@[simp, grind =]
theorem eval_to3x3 {cIn cOut H W : ℕ} (L : Conv2DLayer cIn cOut 1 1 1 0)
    (x : GridTensor cIn H W) :
    (L.to3x3.eval (hOut := H) (wOut := W) x : GridTensor cOut H W) =
      L.eval (hOut := H) (wOut := W) x := by
  ext co i j
  rw [eval_apply, eval_1x1]
  congr 1
  refine Finset.sum_congr rfl fun ci _ ↦ ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : (0 : Fin 3).1 = 0 := rfl
  have h1' : (1 : Fin 3).1 = 1 := rfl
  have h2' : (2 : Fin 3).1 = 2 := rfl
  simp only [to3x3, h0, h1', h2', zero_ne_one, false_and, ↓reduceIte, zero_mul,
    true_and, OfNat.ofNat_ne_one, zero_add, add_zero, samplePadded_center]

/-- Block-diagonal channelwise parallelization of two layers with matching spatial parameters. -/
def parallel {cIn₁ cOut₁ cIn₂ cOut₂ kH kW stride pad : ℕ}
    (L₁ : Conv2DLayer cIn₁ cOut₁ kH kW stride pad)
    (L₂ : Conv2DLayer cIn₂ cOut₂ kH kW stride pad) :
    Conv2DLayer (cIn₁ + cIn₂) (cOut₁ + cOut₂) kH kW stride pad where
  weight co ci kh kw :=
    Fin.addCases
      (fun co₁ ↦ Fin.addCases (fun ci₁ ↦ L₁.weight co₁ ci₁ kh kw) (fun _ ↦ 0) ci)
      (fun co₂ ↦ Fin.addCases (fun _ ↦ 0) (fun ci₂ ↦ L₂.weight co₂ ci₂ kh kw) ci)
      co
  bias := Fin.addCases L₁.bias L₂.bias

@[simp, grind =]
theorem eval_parallel_concat {cIn₁ cOut₁ cIn₂ cOut₂ kH kW stride pad hIn wIn hOut wOut : ℕ}
    (L₁ : Conv2DLayer cIn₁ cOut₁ kH kW stride pad)
    (L₂ : Conv2DLayer cIn₂ cOut₂ kH kW stride pad)
    (x₁ : GridTensor cIn₁ hIn wIn) (x₂ : GridTensor cIn₂ hIn wIn) :
    (L₁.parallel L₂).eval (hOut := hOut) (wOut := wOut) (x₁.concat x₂) =
      (L₁.eval (hOut := hOut) (wOut := wOut) x₁).concat
        (L₂.eval (hOut := hOut) (wOut := wOut) x₂) := by
  ext co oh ow
  refine Fin.addCases (fun co₁ ↦ ?_) (fun co₂ ↦ ?_) co
  · simp [eval_apply, samplePadded_def, parallel, GridTensor.concat_def, Fin.sum_univ_add]
  · simp [eval_apply, samplePadded_def, parallel, GridTensor.concat_def, Fin.sum_univ_add]

end Conv2DLayer

end Conv2DLayer

/-! ### 3. Two-Dimensional Convolutional Neural Networks -/

section Conv2DNet

/-- A feedforward 2D convolutional neural network mapping `cIn` input channels to `cOut` output
channels, applying scalar activation `τ` after each hidden layer and a linear readout at the
output layer. -/
inductive Conv2DNet : ℕ → ℕ → Type
  | linear {cIn cOut kH kW stride pad : ℕ}
      (layer : Conv2DLayer cIn cOut kH kW stride pad) : Conv2DNet cIn cOut
  | cons {cIn cMid cOut kH kW stride pad : ℕ}
      (layer : Conv2DLayer cIn cMid kH kW stride pad)
      (rest : Conv2DNet cMid cOut) : Conv2DNet cIn cOut

namespace Conv2DNet

/-- Number of convolutional layers (depth) of a `Conv2DNet`. -/
def depth : {cIn cOut : ℕ} → Conv2DNet cIn cOut → ℕ
  | _, _, linear _ => 1
  | _, _, cons _ rest => rest.depth + 1

@[simp, grind =]
theorem depth_linear {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (linear L).depth = 1 := rfl

@[simp, grind =]
theorem depth_cons {cIn cMid cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut) :
    (cons L rest).depth = rest.depth + 1 := rfl

theorem one_le_depth {cIn cOut : ℕ} (Ψ : Conv2DNet cIn cOut) : 1 ≤ Ψ.depth := by
  cases Ψ <;> simp

/-- Exact total parameter count of a `Conv2DNet`. -/
def paramCount : {cIn cOut : ℕ} → Conv2DNet cIn cOut → ℕ
  | _, _, linear L => L.paramCount
  | _, _, cons L rest => L.paramCount + rest.paramCount

@[simp, grind =]
theorem paramCount_linear {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (linear L).paramCount = L.paramCount := rfl

@[simp, grind =]
theorem paramCount_cons {cIn cMid cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut) :
    (cons L rest).paramCount = L.paramCount + rest.paramCount := rfl

/-- Parameter count of the final readout layer of a `Conv2DNet` (used for linear-complexity
iterative splicing bounds). -/
def lastLayerParamCount : {cIn cOut : ℕ} → Conv2DNet cIn cOut → ℕ
  | _, _, linear L => L.paramCount
  | _, _, cons _ rest => rest.lastLayerParamCount

@[simp, grind =]
theorem lastLayerParamCount_linear {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (linear L).lastLayerParamCount = L.paramCount := rfl

@[simp, grind =]
theorem lastLayerParamCount_cons {cIn cMid cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut) :
    (cons L rest).lastLayerParamCount = rest.lastLayerParamCount := rfl

/-- The last layer's parameter count never exceeds the total parameter count. -/
theorem lastLayerParamCount_le_paramCount {cIn cOut : ℕ} (Ψ : Conv2DNet cIn cOut) :
    Ψ.lastLayerParamCount ≤ Ψ.paramCount := by
  induction Ψ with
  | linear L => exact le_rfl
  | cons L rest ih => exact ih.trans (Nat.le_add_left _ _)

/-- Realization of a `Conv2DNet` on a `H × W` grid with scalar activation `τ : ℝ → ℝ`. -/
def realize (τ : ℝ → ℝ) {H W : ℕ} :
    {cIn cOut : ℕ} → Conv2DNet cIn cOut → GridTensor cIn H W → GridTensor cOut H W
  | _, _, linear L, x => L.eval x
  | _, _, cons L rest, x => rest.realize τ (GridTensor.actTensor τ (L.eval x))

@[simp, grind =]
theorem realize_linear (τ : ℝ → ℝ) {cIn cOut kH kW stride pad H W : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) (x : GridTensor cIn H W) :
    (linear L).realize τ x = L.eval x := rfl

@[simp, grind =]
theorem realize_cons (τ : ℝ → ℝ) {cIn cMid cOut kH kW stride pad H W : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut)
    (x : GridTensor cIn H W) :
    (cons L rest).realize τ x = rest.realize τ (GridTensor.actTensor τ (L.eval x)) := rfl

/-- Realization of any `Conv2DNet` with continuous activation `τ` is continuous. -/
theorem continuous_realize {τ : ℝ → ℝ} (hτ : Continuous τ) {cIn cOut H W : ℕ}
    (Ψ : Conv2DNet cIn cOut) : Continuous (Ψ.realize τ (H := H) (W := W)) := by
  induction Ψ with
  | linear L => exact L.continuous_eval
  | cons L rest ih => exact ih.comp ((GridTensor.continuous_actTensor hτ).comp L.continuous_eval)

/-- Predicate asserting that every layer of a `Conv2DNet` is a `1 × 1` stride-1 padding-0
pointwise convolution. -/
def IsPointwise : {cIn cOut : ℕ} → Conv2DNet cIn cOut → Prop
  | _, _, linear (kH := kH) (kW := kW) (stride := stride) (pad := pad) _ =>
      kH = 1 ∧ kW = 1 ∧ stride = 1 ∧ pad = 0
  | _, _, cons (kH := kH) (kW := kW) (stride := stride) (pad := pad) _ rest =>
      kH = 1 ∧ kW = 1 ∧ stride = 1 ∧ pad = 0 ∧ rest.IsPointwise

@[simp, grind =]
theorem isPointwise_linear {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (linear L).IsPointwise ↔ kH = 1 ∧ kW = 1 ∧ stride = 1 ∧ pad = 0 := Iff.rfl

@[simp, grind =]
theorem isPointwise_cons {cIn cMid cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut) :
    (cons L rest).IsPointwise ↔
      kH = 1 ∧ kW = 1 ∧ stride = 1 ∧ pad = 0 ∧ rest.IsPointwise := Iff.rfl

/-- Prepend a `1 × 1` linear layer before a `1 × 1` `Conv2DNet` via exact layer fusion. -/
def prepend1x1 {cIn cMid cOut : ℕ} :
    {Ψ : Conv2DNet cMid cOut} → IsPointwise Ψ → Conv2DLayer cIn cMid 1 1 1 0 → Conv2DNet cIn cOut
  | linear L₂, h, L => linear ((L₂.castShape h.1 h.2.1 h.2.2.1 h.2.2.2).fuse1x1 L)
  | cons L₂ rest, h, L => cons ((L₂.castShape h.1 h.2.1 h.2.2.1 h.2.2.2.1).fuse1x1 L) rest

@[simp, grind =]
theorem depth_prepend1x1 {cIn cMid cOut : ℕ} {Ψ : Conv2DNet cMid cOut}
    (h : IsPointwise Ψ) (L : Conv2DLayer cIn cMid 1 1 1 0) :
    (prepend1x1 h L).depth = Ψ.depth := by
  cases Ψ <;> simp [prepend1x1]

theorem isPointwise_prepend1x1 {cIn cMid cOut : ℕ} {Ψ : Conv2DNet cMid cOut}
    (h : IsPointwise Ψ) (L : Conv2DLayer cIn cMid 1 1 1 0) :
    (prepend1x1 h L).IsPointwise := by
  cases Ψ with
  | linear _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ => exact ⟨rfl, rfl, rfl, rfl, h.2.2.2.2⟩

@[simp, grind =]
theorem realize_prepend1x1 (τ : ℝ → ℝ) {cIn cMid cOut H W : ℕ}
    {Ψ : Conv2DNet cMid cOut} (h : IsPointwise Ψ) (L : Conv2DLayer cIn cMid 1 1 1 0)
    (x : GridTensor cIn H W) :
    (prepend1x1 h L).realize τ x = Ψ.realize τ (L.eval x) := by
  cases Ψ with
  | linear L₂ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [prepend1x1]
  | cons L₂ rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp [prepend1x1]

/-- Exact serial composition of two `1 × 1` networks, fusing the boundary `1 × 1` layers. -/
def compPointwise {cIn cMid cOut : ℕ} {Ψ₂ : Conv2DNet cMid cOut} (h₂ : IsPointwise Ψ₂) :
    {Ψ₁ : Conv2DNet cIn cMid} → IsPointwise Ψ₁ → Conv2DNet cIn cOut
  | linear L₁, h₁ =>
      prepend1x1 h₂ (L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2)
  | cons L₁ _, h₁ =>
      cons (L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1) (compPointwise h₂ h₁.2.2.2.2)

theorem isPointwise_compPointwise {cIn cMid cOut : ℕ} {Ψ₂ : Conv2DNet cMid cOut}
    (h₂ : IsPointwise Ψ₂) {Ψ₁ : Conv2DNet cIn cMid} (h₁ : IsPointwise Ψ₁) :
    (compPointwise h₂ h₁).IsPointwise := by
  induction Ψ₁ with
  | linear _ => exact isPointwise_prepend1x1 h₂ _
  | cons _ _ ih => exact ⟨rfl, rfl, rfl, rfl, ih h₂ h₁.2.2.2.2⟩

theorem depth_compPointwise {cIn cMid cOut : ℕ} {Ψ₂ : Conv2DNet cMid cOut}
    (h₂ : IsPointwise Ψ₂) {Ψ₁ : Conv2DNet cIn cMid} (h₁ : IsPointwise Ψ₁) :
    (compPointwise h₂ h₁).depth = Ψ₁.depth + Ψ₂.depth - 1 := by
  induction Ψ₁ with
  | linear _ => simp [compPointwise]
  | cons _ rest ih =>
    have hd := rest.one_le_depth
    have hd₂ := Ψ₂.one_le_depth
    simp [compPointwise, ih h₂ h₁.2.2.2.2]
    omega

theorem realize_compPointwise (τ : ℝ → ℝ) {cIn cMid cOut H W : ℕ}
    {Ψ₂ : Conv2DNet cMid cOut} (h₂ : IsPointwise Ψ₂)
    {Ψ₁ : Conv2DNet cIn cMid} (h₁ : IsPointwise Ψ₁)
    (x : GridTensor cIn H W) :
    (compPointwise h₂ h₁).realize τ x = Ψ₂.realize τ (Ψ₁.realize τ x) := by
  induction Ψ₁ with
  | linear L₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    simp [compPointwise]
  | cons L₁ _ ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hrest⟩ := h₁
    simp [compPointwise, ih h₂ hrest]

/-- Channelwise parallelization of two `1 × 1` networks of equal depth. -/
def parallelPointwise : {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ} →
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} → IsPointwise Ψ₁ →
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} → IsPointwise Ψ₂ →
    Ψ₁.depth = Ψ₂.depth → Conv2DNet (cIn₁ + cIn₂) (cOut₁ + cOut₂)
  | _, _, _, _, linear L₁, h₁, linear L₂, h₂, _ =>
      linear ((L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2).parallel
        (L₂.castShape h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2))
  | _, _, _, _, cons L₁ _, h₁, cons L₂ _, h₂, hd =>
      cons ((L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1).parallel
        (L₂.castShape h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1))
        (parallelPointwise h₁.2.2.2.2 h₂.2.2.2.2 (Nat.succ.inj hd))
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)

theorem isPointwise_parallelPointwise : ∀ {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : IsPointwise Ψ₁)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : IsPointwise Ψ₂)
    (hd : Ψ₁.depth = Ψ₂.depth), (parallelPointwise h₁ h₂ hd).IsPointwise
  | _, _, _, _, linear _, _, linear _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, _, _, cons _ _, h₁, cons _ _, h₂, hd =>
      ⟨rfl, rfl, rfl, rfl, isPointwise_parallelPointwise h₁.2.2.2.2 h₂.2.2.2.2 (Nat.succ.inj hd)⟩
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)

theorem depth_parallelPointwise : ∀ {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : IsPointwise Ψ₁)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : IsPointwise Ψ₂)
    (hd : Ψ₁.depth = Ψ₂.depth), (parallelPointwise h₁ h₂ hd).depth = Ψ₁.depth
  | _, _, _, _, linear _, _, linear _, _, _ => rfl
  | _, _, _, _, cons _ _, h₁, cons _ _, h₂, hd => by
      simp [parallelPointwise, depth_parallelPointwise h₁.2.2.2.2 h₂.2.2.2.2 (Nat.succ.inj hd)]
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)

theorem realize_parallelPointwise (τ : ℝ → ℝ) {cIn₁ cOut₁ cIn₂ cOut₂ H W : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : IsPointwise Ψ₁)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : IsPointwise Ψ₂)
    (hd : Ψ₁.depth = Ψ₂.depth) (x₁ : GridTensor cIn₁ H W) (x₂ : GridTensor cIn₂ H W) :
    (parallelPointwise h₁ h₂ hd).realize τ (x₁.concat x₂) =
      (Ψ₁.realize τ x₁).concat (Ψ₂.realize τ x₂) := by
  induction Ψ₁ generalizing cIn₂ cOut₂ Ψ₂ with
  | linear L₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    cases Ψ₂ with
    | linear L₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
      simp [parallelPointwise]
    | cons _ rest =>
      have := rest.one_le_depth
      simp at hd
      omega
  | cons L₁ rest ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hrest₁⟩ := h₁
    cases Ψ₂ with
    | linear _ =>
      have := rest.one_le_depth
      simp at hd
      omega
    | cons L₂ rest₂ =>
      obtain ⟨rfl, rfl, rfl, rfl, hrest₂⟩ := h₂
      have hd' : rest.depth = rest₂.depth := Nat.succ.inj hd
      change realize τ
        (cons ((L₁.castShape rfl rfl rfl rfl).parallel (L₂.castShape rfl rfl rfl rfl))
          (parallelPointwise hrest₁ hrest₂ hd')) (x₁.concat x₂) =
        (realize τ (cons L₁ rest) x₁).concat (realize τ (cons L₂ rest₂) x₂)
      simp only [realize_cons, Conv2DLayer.eval_castShape, Conv2DLayer.eval_parallel_concat]
      have hact : GridTensor.actTensor τ
          ((L₁.eval (hOut := H) (wOut := W) x₁).concat (L₂.eval (hOut := H) (wOut := W) x₂)) =
          (GridTensor.actTensor τ (L₁.eval (hOut := H) (wOut := W) x₁)).concat
            (GridTensor.actTensor τ (L₂.eval (hOut := H) (wOut := W) x₂)) := by
        ext c i j
        refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp
      rw [hact, ih hrest₁ hrest₂ hd']

theorem paramCount_prepend1x1_le {cIn cMid cOut : ℕ} {Ψ : Conv2DNet cMid cOut}
    (h : IsPointwise Ψ) (L : Conv2DLayer cIn cMid 1 1 1 0) :
    (prepend1x1 h L).paramCount ≤ (cIn + 1) * Ψ.paramCount := by
  cases Ψ with
  | linear L₂ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [prepend1x1, paramCount_linear, Conv2DLayer.paramCount_eq, mul_one]
    ring_nf
    omega
  | cons L₂ rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp only [prepend1x1, paramCount_cons, Conv2DLayer.paramCount_eq, mul_one]
    ring_nf
    omega

theorem paramCount_compPointwise_le {cIn cMid cOut : ℕ} {Ψ₂ : Conv2DNet cMid cOut}
    (h₂ : IsPointwise Ψ₂) : {Ψ₁ : Conv2DNet cIn cMid} → (h₁ : IsPointwise Ψ₁) →
    (compPointwise h₂ h₁).paramCount ≤ Ψ₁.paramCount + (cIn + Ψ₁.paramCount + 1) * Ψ₂.paramCount
  | linear L₁, h₁ => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    have hpre := paramCount_prepend1x1_le h₂ (L₁.castShape rfl rfl rfl rfl)
    have hmul : (cIn + 1) * Ψ₂.paramCount ≤ (cIn + (linear L₁).paramCount + 1) * Ψ₂.paramCount :=
      Nat.mul_le_mul_right _ (by omega)
    exact hpre.trans (hmul.trans (Nat.le_add_left _ _))
  | cons (cMid := cMid₁) L₁ rest, h₁ => by
    obtain ⟨rfl, rfl, rfl, rfl, hrest⟩ := h₁
    have ih := paramCount_compPointwise_le h₂ hrest
    simp only [compPointwise, paramCount_cons, Conv2DLayer.paramCount_eq, mul_one]
    have hmul : (cMid₁ + rest.paramCount + 1) * Ψ₂.paramCount ≤
        (cIn + (cMid₁ * cIn + cMid₁ + rest.paramCount) + 1) * Ψ₂.paramCount :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem paramCount_parallelPointwise_le : ∀ {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : IsPointwise Ψ₁)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : IsPointwise Ψ₂)
    (hd : Ψ₁.depth = Ψ₂.depth),
    (parallelPointwise h₁ h₂ hd).paramCount ≤
      (cIn₁ + cIn₂ + Ψ₁.paramCount + Ψ₂.paramCount + 2) * (Ψ₁.paramCount + Ψ₂.paramCount)
  | cIn₁, cOut₁, cIn₂, cOut₂, linear L₁, h₁, linear L₂, h₂, _ => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
    simp only [parallelPointwise, paramCount_linear, Conv2DLayer.paramCount_eq, mul_one]
    have h1 : (cOut₁ + cOut₂) * (cIn₁ + cIn₂) + (cOut₁ + cOut₂) =
        (cIn₁ + cIn₂ + 1) * (cOut₁ + cOut₂) := by ring
    have h2 : (cIn₁ + cIn₂ + 1) * (cOut₁ + cOut₂) ≤
        (cIn₁ + cIn₂ + (cOut₁ * cIn₁ + cOut₁) + (cOut₂ * cIn₂ + cOut₂) + 2) *
          (cOut₁ * cIn₁ + cOut₁ + (cOut₂ * cIn₂ + cOut₂)) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  | cIn₁, _, cIn₂, _, cons (cMid := cMid₁) L₁ rest₁, h₁, cons (cMid := cMid₂) L₂ rest₂, h₂, hd => by
    obtain ⟨rfl, rfl, rfl, rfl, hrest₁⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl, hrest₂⟩ := h₂
    have ih := paramCount_parallelPointwise_le hrest₁ hrest₂ (Nat.succ.inj hd)
    simp only [parallelPointwise, paramCount_cons, Conv2DLayer.paramCount_eq, mul_one]
    set p₁ := cMid₁ * cIn₁ + cMid₁ + rest₁.paramCount
    set p₂ := cMid₂ * cIn₂ + cMid₂ + rest₂.paramCount
    have h1 : (cMid₁ + cMid₂) * (cIn₁ + cIn₂) + (cMid₁ + cMid₂) =
        (cIn₁ + cIn₂ + 1) * (cMid₁ + cMid₂) := by ring
    have h2 : (cIn₁ + cIn₂ + 1) * (cMid₁ + cMid₂) ≤
        (cIn₁ + cIn₂ + p₁ + p₂ + 2) * (cMid₁ * cIn₁ + cMid₁ + (cMid₂ * cIn₂ + cMid₂)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hb : (cMid₁ + cMid₂ + rest₁.paramCount + rest₂.paramCount + 2) *
        (rest₁.paramCount + rest₂.paramCount) ≤
        (cIn₁ + cIn₂ + p₁ + p₂ + 2) * (rest₁.paramCount + rest₂.paramCount) :=
      Nat.mul_le_mul (by dsimp only [p₁, p₂]; omega) (le_refl _)
    have h4 : (cIn₁ + cIn₂ + p₁ + p₂ + 2) * (p₁ + p₂) =
        (cIn₁ + cIn₂ + p₁ + p₂ + 2) * (cMid₁ * cIn₁ + cMid₁ + (cMid₂ * cIn₂ + cMid₂)) +
        (cIn₁ + cIn₂ + p₁ + p₂ + 2) * (rest₁.paramCount + rest₂.paramCount) := by
      have hp : p₁ + p₂ =
          (cMid₁ * cIn₁ + cMid₁ + (cMid₂ * cIn₂ + cMid₂)) +
            (rest₁.paramCount + rest₂.paramCount) := by
        dsimp only [p₁, p₂]; omega
      rw [hp, Nat.mul_add]
    omega
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
    absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
    absurd hd (by have := rest.one_le_depth; simp; omega)

/-- Prepend a zero-bias `1 × 1` input layer onto an arbitrary `Conv2DNet`. -/
def prependRight1x1ZeroBias {cIn cMid cOut : ℕ} (L₁ : Conv2DLayer cIn cMid 1 1 1 0) :
    Conv2DNet cMid cOut → Conv2DNet cIn cOut
  | linear M₁ => linear (M₁.compRight1x1ZeroBias L₁)
  | cons M₁ rest => cons (M₁.compRight1x1ZeroBias L₁) rest

@[simp, grind =]
theorem realize_prependRight1x1ZeroBias (τ : ℝ → ℝ) {cIn cMid cOut H W : ℕ}
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) (hbias : ∀ cm, L₁.bias cm = 0)
    (Ψ : Conv2DNet cMid cOut) (x : GridTensor cIn H W) :
    (prependRight1x1ZeroBias L₁ Ψ).realize τ x = Ψ.realize τ (L₁.eval x) := by
  cases Ψ with
  | linear M₁ =>
    simp [prependRight1x1ZeroBias, Conv2DLayer.eval_compRight1x1ZeroBias _ _ hbias]
  | cons M₁ rest =>
    simp [prependRight1x1ZeroBias, Conv2DLayer.eval_compRight1x1ZeroBias _ _ hbias]

/-- Parameter count bound when prepending a doubled-channel zero-bias `1 × 1` layer
`cMid + cMid → cMid`: total parameters at most double. -/
theorem paramCount_prependRight1x1ZeroBias_le {cMid cOut : ℕ}
    (L₁ : Conv2DLayer (cMid + cMid) cMid 1 1 1 0) (Ψ : Conv2DNet cMid cOut) :
    (prependRight1x1ZeroBias L₁ Ψ).paramCount ≤ 2 * Ψ.paramCount := by
  cases Ψ with
  | linear M₁ =>
    simp only [prependRight1x1ZeroBias, paramCount_linear, Conv2DLayer.paramCount_eq]
    nlinarith
  | cons M₁ rest =>
    simp only [prependRight1x1ZeroBias, paramCount_cons, Conv2DLayer.paramCount_eq]
    nlinarith

/-- General parameter count bound when prepending any zero-bias `1 × 1` layer `cIn → cMid`
(`1 ≤ cMid`): `(prependRight1x1ZeroBias L₁ Ψ).paramCount ≤ (cIn + 1) * Ψ.paramCount`. -/
theorem paramCount_prependRight1x1ZeroBias_le_mul {cIn cMid cOut : ℕ} (hcMid : 1 ≤ cMid)
    (L₁ : Conv2DLayer cIn cMid 1 1 1 0) (Ψ : Conv2DNet cMid cOut) :
    (prependRight1x1ZeroBias L₁ Ψ).paramCount ≤ (cIn + 1) * Ψ.paramCount := by
  cases Ψ with
  | linear M₁ =>
    rename_i kH kW stride pad
    simp only [prependRight1x1ZeroBias, paramCount_linear, Conv2DLayer.paramCount_eq]
    have hmul : cOut * cIn * kH * kW ≤ cIn * (cOut * cMid * kH * kW) := by
      calc
        cOut * cIn * kH * kW = cIn * (cOut * 1 * kH * kW) := by ring
        _ ≤ cIn * (cOut * cMid * kH * kW) := by gcongr
    have hle : cOut ≤ (cIn + 1) * cOut := Nat.le_mul_of_pos_left cOut (Nat.succ_pos cIn)
    calc
      cOut * cIn * kH * kW + cOut
        ≤ cIn * (cOut * cMid * kH * kW) + (cIn + 1) * cOut := add_le_add hmul hle
      _ ≤ (cIn + 1) * (cOut * cMid * kH * kW) + (cIn + 1) * cOut := by
          gcongr
          exact Nat.le_add_right _ _
      _ = (cIn + 1) * (cOut * cMid * kH * kW + cOut) := by ring
  | cons M₁ rest =>
    rename_i cMid' kH kW stride pad
    simp only [prependRight1x1ZeroBias, paramCount_cons, Conv2DLayer.paramCount_eq]
    have hmul : cMid' * cIn * kH * kW ≤ cIn * (cMid' * cMid * kH * kW) := by
      calc
        cMid' * cIn * kH * kW = cIn * (cMid' * 1 * kH * kW) := by ring
        _ ≤ cIn * (cMid' * cMid * kH * kW) := by gcongr
    have hle : cMid' ≤ (cIn + 1) * cMid' := Nat.le_mul_of_pos_left cMid' (Nat.succ_pos cIn)
    have h1 : cMid' * cIn * kH * kW + cMid' ≤ (cIn + 1) * (cMid' * cMid * kH * kW + cMid') := by
      calc
        cMid' * cIn * kH * kW + cMid'
          ≤ cIn * (cMid' * cMid * kH * kW) + (cIn + 1) * cMid' := add_le_add hmul hle
        _ ≤ (cIn + 1) * (cMid' * cMid * kH * kW) + (cIn + 1) * cMid' := by
            gcongr
            exact Nat.le_add_right _ _
        _ = (cIn + 1) * (cMid' * cMid * kH * kW + cMid') := by ring
    have h2 : rest.paramCount ≤ (cIn + 1) * rest.paramCount :=
      Nat.le_mul_of_pos_left rest.paramCount (Nat.succ_pos cIn)
    nlinarith

/-- Last-layer parameter bound when prepending a doubled-channel zero-bias `1 × 1` layer. -/
theorem lastLayerParamCount_prependRight1x1ZeroBias_le {cMid cOut : ℕ}
    (L₁ : Conv2DLayer (cMid + cMid) cMid 1 1 1 0) (Ψ : Conv2DNet cMid cOut) :
    (prependRight1x1ZeroBias L₁ Ψ).lastLayerParamCount ≤ 2 * Ψ.lastLayerParamCount := by
  cases Ψ with
  | linear M₁ =>
    simp only [prependRight1x1ZeroBias, lastLayerParamCount_linear, Conv2DLayer.paramCount_eq]
    nlinarith
  | cons M₁ rest =>
    simp only [prependRight1x1ZeroBias, lastLayerParamCount_cons]
    omega

/-- Append a linear `1 × 1` layer `L₂ : Conv2DLayer cMid cOut 1 1 1 0` onto the final layer of a
`Conv2DNet`, fusing them via `Conv2DLayer.compLeft1x1` without adding an extra activation. -/
def appendReadout1x1 {cMid cOut : ℕ} (L₂ : Conv2DLayer cMid cOut 1 1 1 0) :
    {cIn : ℕ} → Conv2DNet cIn cMid → Conv2DNet cIn cOut
  | _, linear L₁ => linear (L₂.compLeft1x1 L₁)
  | _, cons L₁ rest => cons L₁ (appendReadout1x1 L₂ rest)

/-- Realization of `appendReadout1x1`. -/
@[simp, grind =]
theorem realize_appendReadout1x1 (τ : ℝ → ℝ) {cIn cMid cOut H W : ℕ}
    (L₂ : Conv2DLayer cMid cOut 1 1 1 0) (Ψ : Conv2DNet cIn cMid) (x : GridTensor cIn H W) :
    (appendReadout1x1 L₂ Ψ).realize τ x = L₂.eval (hOut := H) (wOut := W) (Ψ.realize τ x) := by
  induction Ψ with
  | linear L₁ =>
    simp [appendReadout1x1]
  | cons L₁ rest ih =>
    simp [appendReadout1x1, ih]

/-- When `cOut ≤ cMid`, appending a `1 × 1` readout `L₂` never increases `paramCount`. -/
theorem paramCount_appendReadout1x1_le {cMid cOut : ℕ} (hc : cOut ≤ cMid)
    (L₂ : Conv2DLayer cMid cOut 1 1 1 0) :
    {cIn : ℕ} → (Ψ : Conv2DNet cIn cMid) → (appendReadout1x1 L₂ Ψ).paramCount ≤ Ψ.paramCount
  | _, linear L₁ => by
    rename_i cIn' kH kW stride pad
    simp only [appendReadout1x1, paramCount_linear, Conv2DLayer.paramCount_eq]
    have hmul : cOut * cIn' * kH * kW ≤ cMid * cIn' * kH * kW := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    exact Nat.add_le_add hmul hc
  | _, cons L₁ rest => by
    simp only [appendReadout1x1, paramCount_cons]
    exact Nat.add_le_add_left (paramCount_appendReadout1x1_le hc L₂ rest) _

/-- Left-splice a `1 × 1` layer and a downstream `Conv2DNet` onto the readout of an upstream
`Conv2DNet`, fusing the `1 × 1` boundary layer without duplicating earlier layers. -/
def spliceLeft1x1 {cMid cMid' cOut : ℕ} (L_id₁ : Conv2DLayer cMid cMid' 1 1 1 0)
    (Ψ_mid : Conv2DNet cMid' cOut) : {a : ℕ} → Conv2DNet a cMid → Conv2DNet a cOut
  | _, linear L_f => cons (L_id₁.compLeft1x1 L_f) Ψ_mid
  | _, cons L_f rest => cons L_f (spliceLeft1x1 L_id₁ Ψ_mid rest)

/-- Realization of `spliceLeft1x1`. -/
theorem realize_spliceLeft1x1 (τ : ℝ → ℝ) {a cMid cMid' cOut H W : ℕ}
    (L_id₁ : Conv2DLayer cMid cMid' 1 1 1 0) (Ψ_mid : Conv2DNet cMid' cOut)
    (net : Conv2DNet a cMid) (z : GridTensor a H W) :
    (spliceLeft1x1 L_id₁ Ψ_mid net).realize τ z =
      Ψ_mid.realize τ (GridTensor.actTensor τ (L_id₁.eval (net.realize τ z))) := by
  induction net with
  | linear L_f => simp [spliceLeft1x1]
  | cons L_f rest ih => simp [spliceLeft1x1, ih]

/-- Last-layer parameter count after splicing equals `Ψ_mid.lastLayerParamCount`. -/
@[simp, grind =]
theorem lastLayerParamCount_spliceLeft1x1 {a cMid cMid' cOut : ℕ}
    (L_id₁ : Conv2DLayer cMid cMid' 1 1 1 0) (Ψ_mid : Conv2DNet cMid' cOut)
    (net : Conv2DNet a cMid) :
    (spliceLeft1x1 L_id₁ Ψ_mid net).lastLayerParamCount = Ψ_mid.lastLayerParamCount := by
  induction net with
  | linear L_f => simp [spliceLeft1x1]
  | cons L_f rest ih => simpa [spliceLeft1x1] using ih L_id₁

/-- Linear-complexity parameter bound for `spliceLeft1x1`: doubling `cMid → cMid + cMid` only
duplicates `net.lastLayerParamCount`, leaving all earlier layers of `net` untouched. -/
theorem paramCount_spliceLeft1x1_le {a cMid cOut : ℕ}
    (L_id₁ : Conv2DLayer cMid (cMid + cMid) 1 1 1 0)
    (Ψ_mid : Conv2DNet (cMid + cMid) cOut) (net : Conv2DNet a cMid) :
    (spliceLeft1x1 L_id₁ Ψ_mid net).paramCount ≤
      net.paramCount + net.lastLayerParamCount + Ψ_mid.paramCount := by
  induction net with
  | linear L_f =>
    simp only [spliceLeft1x1, paramCount_cons, paramCount_linear, lastLayerParamCount_linear,
      Conv2DLayer.paramCount_eq]
    ring_nf
    omega
  | cons L_f rest ih =>
    simp only [spliceLeft1x1, paramCount_cons, lastLayerParamCount_cons]
    have h1 : (spliceLeft1x1 L_id₁ Ψ_mid rest).paramCount ≤
        rest.paramCount + rest.lastLayerParamCount + Ψ_mid.paramCount := ih L_id₁ Ψ_mid
    omega

/-- Predicate asserting that the first layer is `3 × 3` stride-1 padding-1 and all remaining
layers are `1 × 1` pointwise. -/
def IsHead3x3BodyPointwise : {cIn cOut : ℕ} → Conv2DNet cIn cOut → Prop
  | _, _, linear (kH := kH) (kW := kW) (stride := stride) (pad := pad) _ =>
      kH = 3 ∧ kW = 3 ∧ stride = 1 ∧ pad = 1
  | _, _, cons (kH := kH) (kW := kW) (stride := stride) (pad := pad) _ rest =>
      kH = 3 ∧ kW = 3 ∧ stride = 1 ∧ pad = 1 ∧ rest.IsPointwise

@[simp, grind =]
theorem isHead3x3BodyPointwise_linear {cIn cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cOut kH kW stride pad) :
    (linear L).IsHead3x3BodyPointwise ↔ kH = 3 ∧ kW = 3 ∧ stride = 1 ∧ pad = 1 := Iff.rfl

@[simp, grind =]
theorem isHead3x3BodyPointwise_cons {cIn cMid cOut kH kW stride pad : ℕ}
    (L : Conv2DLayer cIn cMid kH kW stride pad) (rest : Conv2DNet cMid cOut) :
    (cons L rest).IsHead3x3BodyPointwise ↔
      kH = 3 ∧ kW = 3 ∧ stride = 1 ∧ pad = 1 ∧ rest.IsPointwise := Iff.rfl

/-- Convert a `1 × 1` `Conv2DNet` into a `IsHead3x3BodyPointwise` network by embedding its first
layer via `Conv2DLayer.to3x3`. -/
def toHead3x3 {cIn cOut : ℕ} :
    {Ψ : Conv2DNet cIn cOut} → Ψ.IsPointwise → Conv2DNet cIn cOut
  | linear L, h => linear (L.castShape h.1 h.2.1 h.2.2.1 h.2.2.2).to3x3
  | cons L rest, h => cons (L.castShape h.1 h.2.1 h.2.2.1 h.2.2.2.1).to3x3 rest

theorem isHead3x3BodyPointwise_toHead3x3 {cIn cOut : ℕ} {Ψ : Conv2DNet cIn cOut}
    (h : Ψ.IsPointwise) : (toHead3x3 h).IsHead3x3BodyPointwise := by
  cases Ψ with
  | linear _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ => exact ⟨rfl, rfl, rfl, rfl, h.2.2.2.2⟩

@[simp, grind =]
theorem depth_toHead3x3 {cIn cOut : ℕ} {Ψ : Conv2DNet cIn cOut} (h : Ψ.IsPointwise) :
    (toHead3x3 h).depth = Ψ.depth := by
  cases Ψ <;> simp [toHead3x3]

theorem realize_toHead3x3 (τ : ℝ → ℝ) {cIn cOut H W : ℕ} {Ψ : Conv2DNet cIn cOut}
    (h : Ψ.IsPointwise) (x : GridTensor cIn H W) :
    (toHead3x3 h).realize τ x = Ψ.realize τ x := by
  cases Ψ with
  | linear L =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [toHead3x3]
  | cons L rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp [toHead3x3]

theorem paramCount_toHead3x3_le {cIn cOut : ℕ} {Ψ : Conv2DNet cIn cOut} (h : Ψ.IsPointwise) :
    (toHead3x3 h).paramCount ≤ 9 * Ψ.paramCount := by
  cases Ψ with
  | linear L =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [toHead3x3, paramCount_linear, Conv2DLayer.to3x3, Conv2DLayer.paramCount_eq]
    nlinarith
  | cons L rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp only [toHead3x3, paramCount_cons, Conv2DLayer.to3x3, Conv2DLayer.paramCount_eq]
    nlinarith

/-- Channelwise parallelization of two `IsHead3x3BodyPointwise` networks of equal depth. -/
def parallelHead3x3 : {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ} →
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} → Ψ₁.IsHead3x3BodyPointwise →
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} → Ψ₂.IsHead3x3BodyPointwise →
    Ψ₁.depth = Ψ₂.depth → Conv2DNet (cIn₁ + cIn₂) (cOut₁ + cOut₂)
  | _, _, _, _, linear L₁, h₁, linear L₂, h₂, _ =>
      linear ((L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2).parallel
        (L₂.castShape h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2))
  | _, _, _, _, cons L₁ _, h₁, cons L₂ _, h₂, hd =>
      cons ((L₁.castShape h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1).parallel
        (L₂.castShape h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1))
        (parallelPointwise h₁.2.2.2.2 h₂.2.2.2.2 (Nat.succ.inj hd))
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
      absurd hd (by have := rest.one_le_depth; simp; omega)

theorem realize_parallelHead3x3 (τ : ℝ → ℝ) {cIn₁ cOut₁ cIn₂ cOut₂ H W : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : Ψ₁.IsHead3x3BodyPointwise)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : Ψ₂.IsHead3x3BodyPointwise)
    (hd : Ψ₁.depth = Ψ₂.depth) (x₁ : GridTensor cIn₁ H W) (x₂ : GridTensor cIn₂ H W) :
    (parallelHead3x3 h₁ h₂ hd).realize τ (x₁.concat x₂) =
      (Ψ₁.realize τ x₁).concat (Ψ₂.realize τ x₂) := by
  cases Ψ₁ with
  | linear L₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    cases Ψ₂ with
    | linear L₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
      simp [parallelHead3x3]
    | cons _ rest =>
      have := rest.one_le_depth
      simp at hd
      omega
  | cons L₁ rest₁ =>
    obtain ⟨rfl, rfl, rfl, rfl, hrest₁⟩ := h₁
    cases Ψ₂ with
    | linear _ =>
      have := rest₁.one_le_depth
      simp at hd
      omega
    | cons L₂ rest₂ =>
      obtain ⟨rfl, rfl, rfl, rfl, hrest₂⟩ := h₂
      have hd' : rest₁.depth = rest₂.depth := Nat.succ.inj hd
      change realize τ
        (cons ((L₁.castShape rfl rfl rfl rfl).parallel (L₂.castShape rfl rfl rfl rfl))
          (parallelPointwise hrest₁ hrest₂ hd')) (x₁.concat x₂) =
        (realize τ (cons L₁ rest₁) x₁).concat (realize τ (cons L₂ rest₂) x₂)
      simp only [realize_cons, Conv2DLayer.eval_castShape, Conv2DLayer.eval_parallel_concat]
      have hact : GridTensor.actTensor τ
          ((L₁.eval (hOut := H) (wOut := W) x₁).concat (L₂.eval (hOut := H) (wOut := W) x₂)) =
          (GridTensor.actTensor τ (L₁.eval (hOut := H) (wOut := W) x₁)).concat
            (GridTensor.actTensor τ (L₂.eval (hOut := H) (wOut := W) x₂)) := by
        ext c i j
        refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp
      rw [hact, realize_parallelPointwise]

theorem paramCount_parallelHead3x3_le : ∀ {cIn₁ cOut₁ cIn₂ cOut₂ : ℕ}
    {Ψ₁ : Conv2DNet cIn₁ cOut₁} (h₁ : Ψ₁.IsHead3x3BodyPointwise)
    {Ψ₂ : Conv2DNet cIn₂ cOut₂} (h₂ : Ψ₂.IsHead3x3BodyPointwise)
    (hd : Ψ₁.depth = Ψ₂.depth),
    (parallelHead3x3 h₁ h₂ hd).paramCount ≤
      (9 * (cIn₁ + cIn₂) + Ψ₁.paramCount + Ψ₂.paramCount + 10) *
        (Ψ₁.paramCount + Ψ₂.paramCount)
  | cIn₁, cOut₁, cIn₂, cOut₂, linear L₁, h₁, linear L₂, h₂, _ => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
    simp only [parallelHead3x3, paramCount_linear, Conv2DLayer.paramCount_eq]
    have h1 : (cOut₁ + cOut₂) * (cIn₁ + cIn₂) * 3 * 3 + (cOut₁ + cOut₂) =
        (9 * (cIn₁ + cIn₂) + 1) * (cOut₁ + cOut₂) := by ring
    have h2 : (9 * (cIn₁ + cIn₂) + 1) * (cOut₁ + cOut₂) ≤
        (9 * (cIn₁ + cIn₂) + (cOut₁ * cIn₁ * 3 * 3 + cOut₁) +
          (cOut₂ * cIn₂ * 3 * 3 + cOut₂) + 10) *
          (cOut₁ * cIn₁ * 3 * 3 + cOut₁ + (cOut₂ * cIn₂ * 3 * 3 + cOut₂)) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  | cIn₁, _, cIn₂, _, cons (cMid := cMid₁) L₁ rest₁, h₁, cons (cMid := cMid₂) L₂ rest₂, h₂, hd => by
    obtain ⟨rfl, rfl, rfl, rfl, hrest₁⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl, hrest₂⟩ := h₂
    have htail := paramCount_parallelPointwise_le hrest₁ hrest₂ (Nat.succ.inj hd)
    simp only [parallelHead3x3, paramCount_cons, Conv2DLayer.paramCount_eq]
    set p₁ := cMid₁ * cIn₁ * 3 * 3 + cMid₁ + rest₁.paramCount
    set p₂ := cMid₂ * cIn₂ * 3 * 3 + cMid₂ + rest₂.paramCount
    have h1 : (cMid₁ + cMid₂) * (cIn₁ + cIn₂) * 3 * 3 + (cMid₁ + cMid₂) =
        (9 * (cIn₁ + cIn₂) + 1) * (cMid₁ + cMid₂) := by ring
    have h2 : (9 * (cIn₁ + cIn₂) + 1) * (cMid₁ + cMid₂) ≤
        (9 * (cIn₁ + cIn₂) + p₁ + p₂ + 10) *
          (cMid₁ * cIn₁ * 3 * 3 + cMid₁ + (cMid₂ * cIn₂ * 3 * 3 + cMid₂)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hb : (cMid₁ + cMid₂ + rest₁.paramCount + rest₂.paramCount + 2) *
        (rest₁.paramCount + rest₂.paramCount) ≤
        (9 * (cIn₁ + cIn₂) + p₁ + p₂ + 10) * (rest₁.paramCount + rest₂.paramCount) :=
      Nat.mul_le_mul (by dsimp only [p₁, p₂]; omega) (le_refl _)
    have h4 : (9 * (cIn₁ + cIn₂) + p₁ + p₂ + 10) * (p₁ + p₂) =
        (9 * (cIn₁ + cIn₂) + p₁ + p₂ + 10) *
          (cMid₁ * cIn₁ * 3 * 3 + cMid₁ + (cMid₂ * cIn₂ * 3 * 3 + cMid₂)) +
        (9 * (cIn₁ + cIn₂) + p₁ + p₂ + 10) * (rest₁.paramCount + rest₂.paramCount) := by
      have hp : p₁ + p₂ =
          (cMid₁ * cIn₁ * 3 * 3 + cMid₁ + (cMid₂ * cIn₂ * 3 * 3 + cMid₂)) +
            (rest₁.paramCount + rest₂.paramCount) := by
        dsimp only [p₁, p₂]; omega
      rw [hp, Nat.mul_add]
    omega
  | _, _, _, _, linear _, _, cons _ rest, _, hd =>
    absurd hd (by have := rest.one_le_depth; simp; omega)
  | _, _, _, _, cons _ rest, _, linear _, _, hd =>
    absurd hd (by have := rest.one_le_depth; simp; omega)

end Conv2DNet

end Conv2DNet

/-! ### 4. Activation Function Conditions and Softplus Witness -/

section ActivationAssumption

/-- Activation function conditions from Assumption `\label{ass: sigma}` of `arXiv:2504.05026v1`:
1. `τ` is three times continuously differentiable on an open interval `(a, b)` containing `x₀`
   with `τ''(x₀) ≠ 0`;
2. `τ` uniformly approximates `x ↦ max x 0` on all of `ℝ` up to affine rescaling. -/
def SatisfiesActivationAssump (τ : ℝ → ℝ) : Prop :=
  (∃ x₀ a b : ℝ, a < x₀ ∧ x₀ < b ∧ ContDiffOn ℝ 3 τ (Set.Ioo a b) ∧
    iteratedDeriv 2 τ x₀ ≠ 0) ∧
  (∀ ε > 0, ∃ α₁ β₁ α₂ β₂ : ℝ, ∀ x : ℝ,
    |α₂ * τ (α₁ * x + β₁) + β₂ - max x 0| ≤ ε)

/-- Definitional unfolding of `SatisfiesActivationAssump`. -/
theorem satisfiesActivationAssump_def (τ : ℝ → ℝ) :
    SatisfiesActivationAssump τ ↔
      (∃ x₀ a b : ℝ, a < x₀ ∧ x₀ < b ∧ ContDiffOn ℝ 3 τ (Set.Ioo a b) ∧
        iteratedDeriv 2 τ x₀ ≠ 0) ∧
      (∀ ε > 0, ∃ α₁ β₁ α₂ β₂ : ℝ, ∀ x : ℝ,
        |α₂ * τ (α₁ * x + β₁) + β₂ - max x 0| ≤ ε) :=
  Iff.rfl

/-- Logical equivalence unfolding `SatisfiesActivationAssump`. -/
@[simp, grind =]
theorem satisfiesActivationAssump_iff (τ : ℝ → ℝ) :
    SatisfiesActivationAssump τ ↔
      (∃ x₀ a b : ℝ, a < x₀ ∧ x₀ < b ∧ ContDiffOn ℝ 3 τ (Set.Ioo a b) ∧
        iteratedDeriv 2 τ x₀ ≠ 0) ∧
      (∀ ε > 0, ∃ α₁ β₁ α₂ β₂ : ℝ, ∀ x : ℝ,
        |α₂ * τ (α₁ * x + β₁) + β₂ - max x 0| ≤ ε) :=
  Iff.rfl

/-- The canonical upstream `Real.softplus` (`PaperLib.Analysis.Matrix.DissipativeExponential`)
satisfies Assumption `\label{ass: sigma}` (`SatisfiesActivationAssump`). -/
theorem satisfiesActivationAssump_softplus : SatisfiesActivationAssump Real.softplus := by
  have hsoft_eq : Real.softplus = Real.rescaledSoftplus 1 :=
    funext fun x ↦ (Real.rescaledSoftplus_one x).symm
  refine ⟨⟨0, -1, 1, by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
  · rw [hsoft_eq]
    exact (Real.contDiff_rescaledSoftplus 1).contDiffOn
  · rw [hsoft_eq, iteratedDeriv_succ, iteratedDeriv_one,
      Real.deriv_deriv_rescaledSoftplus one_ne_zero 0]
    norm_num
  · intro ε hε
    let α : ℝ := max 1 (Real.log 2 / ε)
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hα_ge : Real.log 2 / ε ≤ α := le_max_right 1 _
    refine ⟨α, 0, α⁻¹, 0, fun x ↦ ?_⟩
    have hbound := Real.abs_rescaledSoftplus_sub_relu_le hα_pos x
    rw [Real.rescaledSoftplus_def, Real.relu_def, max_comm] at hbound
    have hle : Real.log 2 / α ≤ ε := by
      rw [div_le_iff₀ hα_pos]
      have h1 : Real.log 2 ≤ α * ε := (div_le_iff₀ hε).mp hα_ge
      linarith
    simpa only [add_zero] using hbound.trans hle

end ActivationAssumption

end Papers.arxiv_2504_05026
