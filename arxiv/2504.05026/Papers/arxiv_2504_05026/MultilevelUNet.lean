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

public import Papers.arxiv_2504_05026.MonotoneRestrictionCNN
public import Papers.arxiv_2504_05026.RichardsonStep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Resolution U-Net CNN Architecture and Grid-Transfer Operators

This module formalizes the multi-resolution U-Net CNN architecture and grid-transfer operators
(`Remark \ref{theorem: CNN for V-Cycle}`, `main.tex` lines 361–368 and Appendix A lines 817–874)
of Martin Eigel, Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for
high-dimensional parametric obstacle problems* (`arXiv:2504.05026v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stride-2 transposed convolution and multi-resolution U-Net (`TransConv2DLayer`,
   `MultilevelUNet`)**:
   * Exact `3 × 3` stride-2 transposed-convolution upsampling `TransConv2DLayer` mapping
     `GridTensor cIn n_c n_c` to `GridTensor cOut (2 * n_c + 1) (2 * n_c + 1)`, with parameter
     count `cOut * cIn * kH * kW + cOut`.
   * Inductive multi-resolution U-Net `MultilevelUNet cIn cOut hIn wIn hOut wOut` combining stride-1
     `Conv2DNet` blocks, stride-2 `3 × 3` downsampling convolutions, stride-2 `3 × 3`
     transposed-convolution upsampling, sequential composition, and zero-parameter U-Net skip
     connections (`skipConcat`).
2. **Exact multigrid grid-transfer operators (`restrictResidualLayer`, `prolongateLayer`,
   `coarsenTriangleKernel`)**:
   * `restrictResidualLayer`: `10`-parameter `3 × 3` stride-2 convolution realizing
     `(kuhnProlongationMatrix n_c)ᵀ *ᵥ r`.
   * `prolongateLayer`: `10`-parameter `3 × 3` stride-2 transposed convolution realizing
     `kuhnProlongationMatrix n_c *ᵥ e_c`.
   * `coarsenTriangleKernel`: `330`-parameter `6 × 6 × 3 × 3` stride-2 convolution averaging the
     `4` congruent fine Kuhn sub-triangles in each coarse Kuhn triangle (`\bar{κ} ∗ K`).
3. **Fine-level residual CNN approximation (`exists_cnn_approx_fineResidual`)**:
   * Uniform-grid `Conv2DNet 9 1` approximation of `s ↦ f - A(υ) u` with parameter count bounded
     independently of `M, δ, n`.
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Stride-2 Transposed Convolution and Multi-Resolution U-Net -/

section MultilevelUNetDef

/-- A 2D transposed convolutional layer (`cIn → cOut`, kernel `kH × kW`, stride `stride`, padding
`pad`) used for grid upsampling in U-Net decoders (`main.tex` line 359, 867). -/
@[ext]
structure TransConv2DLayer (cIn cOut kH kW stride pad : ℕ) where
  /-- Transposed convolution kernel `K ∈ ℝ^{cOut × cIn × kH × kW}`. -/
  weight : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ
  /-- Channelwise bias `B ∈ ℝ^{cOut}`. -/
  bias : Fin cOut → ℝ

namespace TransConv2DLayer

/-- Exact trainable parameter count `cOut * cIn * kH * kW + cOut`. -/
@[expose] def paramCount {cIn cOut kH kW stride pad : ℕ}
    (_L : TransConv2DLayer cIn cOut kH kW stride pad) : ℕ :=
  cOut * cIn * kH * kW + cOut

theorem paramCount_eq {cIn cOut kH kW stride pad : ℕ}
    (L : TransConv2DLayer cIn cOut kH kW stride pad) :
    L.paramCount = cOut * cIn * kH * kW + cOut := rfl

/-- Evaluate a `3 × 3` stride-2 padding-0 transposed convolution mapping
`GridTensor cIn hIn wIn` to `GridTensor cOut (2 * hIn + 1) (2 * wIn + 1)`. -/
@[expose] def eval3x3s2 {cIn cOut hIn wIn : ℕ} (L : TransConv2DLayer cIn cOut 3 3 2 0)
    (x : GridTensor cIn hIn wIn) : GridTensor cOut (2 * hIn + 1) (2 * wIn + 1) :=
  fun co fh fw ↦
    L.bias co +
      ∑ ci : Fin cIn, ∑ ih : Fin hIn, ∑ iw : Fin wIn,
        ∑ kh : Fin 3, ∑ kw : Fin 3,
          if 2 * ih.1 + kh.1 = fh.1 ∧ 2 * iw.1 + kw.1 = fw.1 then
            L.weight co ci kh kw * x ci ih iw
          else 0

theorem eval3x3s2_apply {cIn cOut hIn wIn : ℕ} (L : TransConv2DLayer cIn cOut 3 3 2 0)
    (x : GridTensor cIn hIn wIn) (co : Fin cOut)
    (fh : Fin (2 * hIn + 1)) (fw : Fin (2 * wIn + 1)) :
    L.eval3x3s2 x co fh fw =
      L.bias co +
        ∑ ci : Fin cIn, ∑ ih : Fin hIn, ∑ iw : Fin wIn,
          ∑ kh : Fin 3, ∑ kw : Fin 3,
            if 2 * ih.1 + kh.1 = fh.1 ∧ 2 * iw.1 + kw.1 = fw.1 then
              L.weight co ci kh kw * x ci ih iw
            else 0 := rfl

private lemma continuous_sum_fin {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hgen : ∀ S : Finset ι, Continuous fun x ↦ ∑ i ∈ S, f i x := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

/-- Continuity of `TransConv2DLayer.eval3x3s2`. -/
theorem continuous_eval3x3s2 {cIn cOut hIn wIn : ℕ}
    (L : TransConv2DLayer cIn cOut 3 3 2 0) :
    Continuous (L.eval3x3s2 (hIn := hIn) (wIn := wIn)) := by
  refine continuous_pi fun co ↦ continuous_pi fun fh ↦ continuous_pi fun fw ↦ ?_
  simp only [eval3x3s2_apply]
  refine continuous_const.add (continuous_sum_fin _ fun ci ↦
    continuous_sum_fin _ fun ih ↦ continuous_sum_fin _ fun iw ↦
      continuous_sum_fin _ fun kh ↦ continuous_sum_fin _ fun kw ↦ ?_)
  split_ifs
  · exact continuous_const.mul
      ((continuous_apply iw).comp ((continuous_apply ih).comp (continuous_apply ci)))
  · exact continuous_const

end TransConv2DLayer

/-- Multi-resolution U-Net CNN architecture (`main.tex` lines 359–368, 865–873) combining
stride-1 `Conv2DNet` blocks, stride-2 `3 × 3` downsampling convolutions, stride-2 `3 × 3`
transposed-convolution upsampling layers, sequential composition, and skip-connection channel
concatenation. -/
inductive MultilevelUNet : (cIn cOut hIn wIn hOut wOut : ℕ) → Type where
  | conv1 {cIn cOut H W : ℕ} (net : Conv2DNet cIn cOut) : MultilevelUNet cIn cOut H W H W
  | down3x3s2 {cIn cOut hC wC : ℕ} (layer : Conv2DLayer cIn cOut 3 3 2 0) :
      MultilevelUNet cIn cOut (2 * hC + 1) (2 * wC + 1) hC wC
  | up3x3s2 {cIn cOut hC wC : ℕ} (layer : TransConv2DLayer cIn cOut 3 3 2 0) :
      MultilevelUNet cIn cOut hC wC (2 * hC + 1) (2 * wC + 1)
  | comp {cIn cMid cOut H₁ W₁ H₂ W₂ H₃ W₃ : ℕ} :
      MultilevelUNet cMid cOut H₂ W₂ H₃ W₃ → MultilevelUNet cIn cMid H₁ W₁ H₂ W₂ →
      MultilevelUNet cIn cOut H₁ W₁ H₃ W₃
  | skipConcat {cIn cBranch H W : ℕ} (branch : MultilevelUNet cIn cBranch H W H W) :
      MultilevelUNet cIn (cIn + cBranch) H W H W

namespace MultilevelUNet

/-- Exact trainable parameter count `M(Ψ)` of a `MultilevelUNet` (skip connections add `0`
trainable parameters). -/
@[expose] def paramCount : {cIn cOut hIn wIn hOut wOut : ℕ} →
    MultilevelUNet cIn cOut hIn wIn hOut wOut → ℕ
  | _, _, _, _, _, _, conv1 net => net.paramCount
  | _, _, _, _, _, _, down3x3s2 layer => layer.paramCount
  | _, _, _, _, _, _, up3x3s2 layer => layer.paramCount
  | _, _, _, _, _, _, comp g f => g.paramCount + f.paramCount
  | _, _, _, _, _, _, skipConcat branch => branch.paramCount

/-- Forward realization of a `MultilevelUNet` with scalar activation `τ : ℝ → ℝ`. -/
@[expose] def realize (τ : ℝ → ℝ) :
    {cIn cOut hIn wIn hOut wOut : ℕ} → MultilevelUNet cIn cOut hIn wIn hOut wOut →
    GridTensor cIn hIn wIn → GridTensor cOut hOut wOut
  | _, _, _, _, _, _, conv1 net, x => net.realize τ x
  | _, _, _, _, _, _, down3x3s2 layer, x => layer.eval x
  | _, _, _, _, _, _, up3x3s2 layer, x => layer.eval3x3s2 x
  | _, _, _, _, _, _, comp g f, x => g.realize τ (f.realize τ x)
  | _, _, _, _, _, _, skipConcat branch, x => x.concat (branch.realize τ x)

@[simp, grind =]
theorem realize_conv1 (τ : ℝ → ℝ) {cIn cOut H W : ℕ} (net : Conv2DNet cIn cOut)
    (x : GridTensor cIn H W) :
    (conv1 (H := H) (W := W) net).realize τ x = net.realize τ x := rfl

@[simp, grind =]
theorem realize_down3x3s2 (τ : ℝ → ℝ) {cIn cOut hC wC : ℕ}
    (layer : Conv2DLayer cIn cOut 3 3 2 0) (x : GridTensor cIn (2 * hC + 1) (2 * wC + 1)) :
    (down3x3s2 layer).realize τ x = layer.eval x := rfl

@[simp, grind =]
theorem realize_up3x3s2 (τ : ℝ → ℝ) {cIn cOut hC wC : ℕ}
    (layer : TransConv2DLayer cIn cOut 3 3 2 0) (x : GridTensor cIn hC wC) :
    (up3x3s2 layer).realize τ x = layer.eval3x3s2 x := rfl

@[simp, grind =]
theorem realize_comp (τ : ℝ → ℝ) {cIn cMid cOut H₁ W₁ H₂ W₂ H₃ W₃ : ℕ}
    (g : MultilevelUNet cMid cOut H₂ W₂ H₃ W₃) (f : MultilevelUNet cIn cMid H₁ W₁ H₂ W₂)
    (x : GridTensor cIn H₁ W₁) :
    (comp g f).realize τ x = g.realize τ (f.realize τ x) := rfl

@[simp, grind =]
theorem realize_skipConcat (τ : ℝ → ℝ) {cIn cBranch H W : ℕ}
    (branch : MultilevelUNet cIn cBranch H W H W) (x : GridTensor cIn H W) :
    (skipConcat branch).realize τ x = x.concat (branch.realize τ x) := rfl

@[simp, grind =]
theorem paramCount_conv1 {cIn cOut H W : ℕ} (net : Conv2DNet cIn cOut) :
    (conv1 (H := H) (W := W) net).paramCount = net.paramCount := rfl

@[simp, grind =]
theorem paramCount_down3x3s2 {cIn cOut hC wC : ℕ} (layer : Conv2DLayer cIn cOut 3 3 2 0) :
    (down3x3s2 (hC := hC) (wC := wC) layer).paramCount = layer.paramCount := rfl

@[simp, grind =]
theorem paramCount_up3x3s2 {cIn cOut hC wC : ℕ} (layer : TransConv2DLayer cIn cOut 3 3 2 0) :
    (up3x3s2 (hC := hC) (wC := wC) layer).paramCount = layer.paramCount := rfl

@[simp, grind =]
theorem paramCount_comp {cIn cMid cOut H₁ W₁ H₂ W₂ H₃ W₃ : ℕ}
    (g : MultilevelUNet cMid cOut H₂ W₂ H₃ W₃) (f : MultilevelUNet cIn cMid H₁ W₁ H₂ W₂) :
    (comp g f).paramCount = g.paramCount + f.paramCount := rfl

@[simp, grind =]
theorem paramCount_skipConcat {cIn cBranch H W : ℕ}
    (branch : MultilevelUNet cIn cBranch H W H W) :
    (skipConcat branch).paramCount = branch.paramCount := rfl

end MultilevelUNet

end MultilevelUNetDef

/-! ### 2. Exact Stride-2 Restriction, Transposed Prolongation, and Triangle Coarsening -/

section MultigridTransferLayers

/-- Shared `3 × 3` Kuhn full-weighting stencil (`1` at center `(1, 1)`, `1 / 2` at the 6
Kuhn-support neighbors, `0` at the anti-diagonal corners `(0, 2)` and `(2, 0)`). -/
@[expose] noncomputable def kuhnStencil3x3 (kh kw : Fin 3) : ℝ :=
  if kh.1 = 1 ∧ kw.1 = 1 then 1
  else if (kh.1 = 0 ∧ kw.1 = 2) ∨ (kh.1 = 2 ∧ kw.1 = 0) then 0
  else 1 / 2

/-- Stride-2 `3 × 3` residual restriction layer `Conv2DLayer 1 1 3 3 2 0` (`10` parameters)
computing `P_ℓᵀ *ᵥ r` exactly on the uniform 2D Kuhn triangulation. -/
noncomputable def restrictResidualLayer : Conv2DLayer 1 1 3 3 2 0 where
  weight _ _ kh kw := kuhnStencil3x3 kh kw
  bias _ := 0

theorem restrictResidualLayer_paramCount : restrictResidualLayer.paramCount = 10 := by
  simp [Conv2DLayer.paramCount_eq]

/-- Exact evaluation of `restrictResidualLayer` equals `(kuhnProlongationMatrix n_c)ᵀ *ᵥ r`. -/
theorem eval_restrictResidualLayer {n_c : ℕ}
    (r : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)) :
    restrictResidualLayer.eval (hOut := n_c) (wOut := n_c) r =
      vecToGrid ((kuhnProlongationMatrix n_c)ᵀ *ᵥ gridToVec r) := by
  ext c oh ow
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [vecToGrid_apply, transpose_kuhnProlongationMatrix_mulVec_apply]
  have hbias : restrictResidualLayer.bias 0 = 0 := rfl
  rw [Conv2DLayer.eval_apply, hbias, zero_add, Fin.sum_univ_one]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    restrictResidualLayer, kuhnStencil3x3, gridToVec_apply, Equiv.symm_apply_apply]
  have hs (kh kw : ℕ) (hkh : kh ≤ 2) (hkw : kw ≤ 2) :
      Conv2DLayer.samplePadded 2 0 r 0 oh.1 kh ow.1 kw =
        r 0 ⟨2 * oh.1 + kh, by omega⟩ ⟨2 * ow.1 + kw, by omega⟩ := by
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 r 0 (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> (ext; simp; omega)
  rw [hs 0 0 (by decide) (by decide), hs 0 1 (by decide) (by decide),
    hs 1 0 (by decide) (by decide), hs 1 1 (by decide) (by decide),
    hs 1 2 (by decide) (by decide), hs 2 1 (by decide) (by decide),
    hs 2 2 (by decide) (by decide)]
  norm_num
  ring

/-- Hypercube bound preservation for `restrictResidualLayer.eval` (`inBox M → inBox (4 * M)`). -/
theorem inBox_eval_restrictResidualLayer {n_c : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    {r : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)} (hr : r.inBox M) :
    (restrictResidualLayer.eval (hOut := n_c) (wOut := n_c) r).inBox (4 * M) := by
  intro c oh ow
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [eval_restrictResidualLayer, vecToGrid_apply, transpose_kuhnProlongationMatrix_mulVec_apply]
  have hb (kh kw : ℕ) (hkh : kh ≤ 2) (hkw : kw ≤ 2) :
      |gridToVec r (finProdFinEquiv (⟨2 * oh.1 + kh, by omega⟩, ⟨2 * ow.1 + kw, by omega⟩))| ≤ M :=
    hr 0 _ _
  set a00 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 0, by omega⟩, ⟨2 * ow.1 + 0, by omega⟩))
  set a01 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 0, by omega⟩, ⟨2 * ow.1 + 1, by omega⟩))
  set a10 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 1, by omega⟩, ⟨2 * ow.1 + 0, by omega⟩))
  set a11 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 1, by omega⟩, ⟨2 * ow.1 + 1, by omega⟩))
  set a12 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 1, by omega⟩, ⟨2 * ow.1 + 2, by omega⟩))
  set a21 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 2, by omega⟩, ⟨2 * ow.1 + 1, by omega⟩))
  set a22 := gridToVec r (finProdFinEquiv (⟨2 * oh.1 + 2, by omega⟩, ⟨2 * ow.1 + 2, by omega⟩))
  have b11 : |a11| ≤ M := hb 1 1 (by decide) (by decide)
  have b00 : |a00| ≤ M := hb 0 0 (by decide) (by decide)
  have b01 : |a01| ≤ M := hb 0 1 (by decide) (by decide)
  have b10 : |a10| ≤ M := hb 1 0 (by decide) (by decide)
  have b12 : |a12| ≤ M := hb 1 2 (by decide) (by decide)
  have b21 : |a21| ≤ M := hb 2 1 (by decide) (by decide)
  have b22 : |a22| ≤ M := hb 2 2 (by decide) (by decide)
  have hs6 : |a00 + a01 + a10 + a12 + a21 + a22| ≤ 6 * M := by
    calc
      |a00 + a01 + a10 + a12 + a21 + a22|
        ≤ |a00 + a01 + a10 + a12 + a21| + |a22| := abs_add_le _ _
      _ ≤ |a00 + a01 + a10 + a12| + |a21| + |a22| := by gcongr; exact abs_add_le _ _
      _ ≤ |a00 + a01 + a10| + |a12| + |a21| + |a22| := by gcongr; exact abs_add_le _ _
      _ ≤ |a00 + a01| + |a10| + |a12| + |a21| + |a22| := by gcongr; exact abs_add_le _ _
      _ ≤ |a00| + |a01| + |a10| + |a12| + |a21| + |a22| := by gcongr; exact abs_add_le _ _
      _ ≤ 6 * M := by linarith
  calc
    |a11 + (1 / 2 : ℝ) * (a00 + a01 + a10 + a12 + a21 + a22)|
      ≤ |a11| + |(1 / 2 : ℝ) * (a00 + a01 + a10 + a12 + a21 + a22)| := abs_add_le _ _
    _ = |a11| + (1 / 2 : ℝ) * |a00 + a01 + a10 + a12 + a21 + a22| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ M + (1 / 2 : ℝ) * (6 * M) := by gcongr
    _ = 4 * M := by ring

/-- Stride-2 `3 × 3` transposed-convolution prolongation layer `TransConv2DLayer 1 1 3 3 2 0`
(`10` parameters) realizing `kuhnProlongationMatrix n_c *ᵥ e_c` exactly. -/
noncomputable def prolongateLayer : TransConv2DLayer 1 1 3 3 2 0 where
  weight _ _ kh kw := kuhnStencil3x3 kh kw
  bias _ := 0

theorem prolongateLayer_paramCount : prolongateLayer.paramCount = 10 := by
  simp [TransConv2DLayer.paramCount_eq]

private lemma kuhnProlongation_eq_stencil {n_c : ℕ}
    (fh fw : Fin (2 * n_c + 1)) (oh ow : Fin n_c) :
    kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) (finProdFinEquiv (oh, ow)) =
      ∑ kh : Fin 3, ∑ kw : Fin 3,
        if 2 * oh.1 + kh.1 = fh.1 ∧ 2 * ow.1 + kw.1 = fw.1 then
          kuhnStencil3x3 kh kw
        else 0 := by
  have huniq : ∀ (kh₁ kw₁ kh₂ kw₂ : Fin 3),
      2 * oh.1 + kh₁.1 = fh.1 ∧ 2 * ow.1 + kw₁.1 = fw.1 →
      2 * oh.1 + kh₂.1 = fh.1 ∧ 2 * ow.1 + kw₂.1 = fw.1 →
      kh₁ = kh₂ ∧ kw₁ = kw₂ := by
    intro kh₁ kw₁ kh₂ kw₂ h1 h2
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rw [kuhnProlongationMatrix_eq_of_offsets]
  simp only [kuhnOffset_def, Equiv.symm_apply_apply]
  by_cases hreach : ∃ (kh kw : Fin 3), 2 * oh.1 + kh.1 = fh.1 ∧ 2 * ow.1 + kw.1 = fw.1
  · obtain ⟨kh₀, kw₀, hkh₀, hkw₀⟩ := hreach
    rw [Finset.sum_eq_single kh₀, Finset.sum_eq_single kw₀]
    · simp only [hkh₀, hkw₀, and_self, ↓reduceIte]
      have hd1 : (fh.1 : ℤ) - (2 * (oh.1 : ℤ) + 1) = (kh₀.1 : ℤ) - 1 := by omega
      have hd2 : (fw.1 : ℤ) - (2 * (ow.1 : ℤ) + 1) = (kw₀.1 : ℤ) - 1 := by omega
      rw [hd1, hd2]
      fin_cases kh₀ <;> fin_cases kw₀ <;> simp [kuhnStencil3x3]
    · intro kw _ hne
      have hnot : ¬ (2 * oh.1 + kh₀.1 = fh.1 ∧ 2 * ow.1 + kw.1 = fw.1) := by
        intro h; exact hne (huniq kh₀ kw₀ kh₀ kw ⟨hkh₀, hkw₀⟩ h).2.symm
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro kh _ hne
      refine Finset.sum_eq_zero fun kw _ ↦ ?_
      have hnot : ¬ (2 * oh.1 + kh.1 = fh.1 ∧ 2 * ow.1 + kw.1 = fw.1) := by
        intro h; exact hne (huniq kh₀ kw₀ kh kw ⟨hkh₀, hkw₀⟩ h).1.symm
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hreach
    have hnot0 : (((fh.1 : ℤ) - (2 * (oh.1 : ℤ) + 1),
        (fw.1 : ℤ) - (2 * (ow.1 : ℤ) + 1))) ≠ (0, 0) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact hreach 1 1 (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
    have hnotsub : ¬ (|(fh.1 : ℤ) - (2 * (oh.1 : ℤ) + 1)| ≤ 1 ∧
        |(fw.1 : ℤ) - (2 * (ow.1 : ℤ) + 1)| ≤ 1 ∧
        |((fh.1 : ℤ) - (2 * (oh.1 : ℤ) + 1)) - ((fw.1 : ℤ) - (2 * (ow.1 : ℤ) + 1))| ≤ 1) := by
      rintro ⟨ha, hb, _⟩
      rw [abs_le] at ha hb
      have hkh : fh.1 - 2 * oh.1 ≤ 2 := by omega
      have hkw : fw.1 - 2 * ow.1 ≤ 2 := by omega
      exact hreach ⟨fh.1 - 2 * oh.1, by omega⟩ ⟨fw.1 - 2 * ow.1, by omega⟩
        (by simp; omega) (by simp; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnotsub)]
    symm
    refine Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ ?_
    have hnot : ¬ (2 * oh.1 + kh.1 = fh.1 ∧ 2 * ow.1 + kw.1 = fw.1) :=
      fun h ↦ hreach kh kw h.1 h.2
    simp [hnot]

/-- Exact evaluation of `prolongateLayer.eval3x3s2` equals
`vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec e_c)`. -/
theorem eval3x3s2_prolongateLayer {n_c : ℕ} (e_c : GridTensor 1 n_c n_c) :
    prolongateLayer.eval3x3s2 e_c =
      vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec e_c) := by
  ext c fh fw
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hbias : prolongateLayer.bias 0 = 0 := rfl
  rw [TransConv2DLayer.eval3x3s2_apply, hbias, zero_add, Fin.sum_univ_one,
    vecToGrid_apply, mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun oh _ ↦ Finset.sum_congr rfl fun ow _ ↦ ?_
  rw [kuhnProlongation_eq_stencil fh fw oh ow, gridToVec_apply, Equiv.symm_apply_apply]
  simp only [prolongateLayer, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦ ?_
  split_ifs <;> ring

/-- Hypercube bound preservation for `prolongateLayer.eval3x3s2` (`inBox M → inBox M`). -/
theorem inBox_eval3x3s2_prolongateLayer {n_c : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {e_c : GridTensor 1 n_c n_c} (he : e_c.inBox M) :
    (prolongateLayer.eval3x3s2 e_c).inBox M := by
  intro c fh fw
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [eval3x3s2_prolongateLayer, vecToGrid_apply, mulVec, dotProduct]
  have hcompat := isSubCompatibleProlongation_kuhn n_c
  calc
    |∑ i : Fin (n_c * n_c),
        kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) i * gridToVec e_c i|
      ≤ ∑ i : Fin (n_c * n_c),
          |kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) i * gridToVec e_c i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (n_c * n_c),
          kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) i * |gridToVec e_c i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hcompat.1 _ _)]
    _ ≤ ∑ i : Fin (n_c * n_c),
          kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) i * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (he 0 _ _) (hcompat.1 _ _)
    _ = (∑ i : Fin (n_c * n_c),
          kuhnProlongationMatrix n_c (finProdFinEquiv (fh, fw)) i) * M := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hcompat.2.1 _) hM
    _ = M := one_mul M

/-- Stride-2 `6 × 6 × 3 × 3` triangle-integral coarsening kernel (`main.tex` line 857, `330`
parameters): each coarse Kuhn triangle `co ∈ Fin 6` averages its `4` congruent fine Kuhn
sub-triangles (`3` with orientation `ci = co` plus the central inverted sub-triangle
`ci = (co + 3) % 6`) with weight `1 / 4`. -/
noncomputable def coarsenTriangleKernel : Conv2DLayer 6 6 3 3 2 0 where
  weight co ci kh kw :=
    let isSub : Bool :=
      match co.1 with
      | 0 => (ci.1 == 0 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 1) ||
                            (kh.1 == 2 && kw.1 == 2))) ||
             (ci.1 == 5 && kh.1 == 2 && kw.1 == 2)
      | 1 => (ci.1 == 1 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2) ||
                            (kh.1 == 1 && kw.1 == 2))) ||
             (ci.1 == 2 && kh.1 == 2 && kw.1 == 2)
      | 2 => (ci.1 == 2 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 2) ||
                            (kh.1 == 0 && kw.1 == 1))) ||
             (ci.1 == 5 && kh.1 == 0 && kw.1 == 2)
      | 3 => (ci.1 == 3 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 1) ||
                            (kh.1 == 0 && kw.1 == 0))) ||
             (ci.1 == 2 && kh.1 == 0 && kw.1 == 0)
      | 4 => (ci.1 == 4 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0) ||
                            (kh.1 == 1 && kw.1 == 0))) ||
             (ci.1 == 5 && kh.1 == 0 && kw.1 == 0)
      | _ => (ci.1 == 5 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 0) ||
                            (kh.1 == 2 && kw.1 == 1))) ||
             (ci.1 == 2 && kh.1 == 2 && kw.1 == 0)
    if isSub then (1 / 4 : ℝ) else 0
  bias _ := 0

theorem coarsenTriangleKernel_paramCount : coarsenTriangleKernel.paramCount = 330 := by
  simp [Conv2DLayer.paramCount_eq]

theorem coarsenTriangleKernel_weight_apply (co ci : Fin 6) (kh kw : Fin 3) :
    coarsenTriangleKernel.weight co ci kh kw =
      let isSub : Bool :=
        match co.1 with
        | 0 => (ci.1 == 0 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 1) ||
                              (kh.1 == 2 && kw.1 == 2))) ||
               (ci.1 == 5 && kh.1 == 2 && kw.1 == 2)
        | 1 => (ci.1 == 1 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2) ||
                              (kh.1 == 1 && kw.1 == 2))) ||
               (ci.1 == 2 && kh.1 == 2 && kw.1 == 2)
        | 2 => (ci.1 == 2 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 2) ||
                              (kh.1 == 0 && kw.1 == 1))) ||
               (ci.1 == 5 && kh.1 == 0 && kw.1 == 2)
        | 3 => (ci.1 == 3 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 1) ||
                              (kh.1 == 0 && kw.1 == 0))) ||
               (ci.1 == 2 && kh.1 == 0 && kw.1 == 0)
        | 4 => (ci.1 == 4 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0) ||
                              (kh.1 == 1 && kw.1 == 0))) ||
               (ci.1 == 5 && kh.1 == 0 && kw.1 == 0)
        | _ => (ci.1 == 5 && ((kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 0) ||
                              (kh.1 == 2 && kw.1 == 1))) ||
               (ci.1 == 2 && kh.1 == 2 && kw.1 == 0)
      if isSub then (1 / 4 : ℝ) else 0 := by rfl

theorem coarsenTriangleKernel_bias_apply (co : Fin 6) :
    coarsenTriangleKernel.bias co = 0 := by rfl

/-- Hypercube bound preservation for `coarsenTriangleKernel.eval` (`inBox M → inBox M`). -/
theorem inBox_eval_coarsenTriangleKernel {n_c : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {υ : GridTensor 6 (2 * n_c + 1) (2 * n_c + 1)} (hυ : υ.inBox M) :
    (coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ).inBox M := by
  intro co oh ow
  have hbias : coarsenTriangleKernel.bias co = 0 := rfl
  rw [Conv2DLayer.eval_apply, hbias, zero_add]
  have hw_nonneg : ∀ ci kh kw, 0 ≤ coarsenTriangleKernel.weight co ci kh kw := by
    intro ci kh kw; dsimp only [coarsenTriangleKernel]; split_ifs <;> norm_num
  have hw_sum : (∑ ci : Fin 6, ∑ kh : Fin 3, ∑ kw : Fin 3,
      coarsenTriangleKernel.weight co ci kh kw) = 1 := by
    fin_cases co <;>
      · simp only [Fin.sum_univ_six, Fin.sum_univ_three, coarsenTriangleKernel]
        norm_num
  have hs : ∀ ci kh kw, |Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw| ≤ M :=
    fun ci kh kw ↦ Conv2DLayer.abs_samplePadded_le hM 2 0 hυ ci oh.1 kh ow.1 kw
  calc
    |∑ ci : Fin 6, ∑ kh : Fin 3, ∑ kw : Fin 3,
        coarsenTriangleKernel.weight co ci kh kw *
          Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw|
      ≤ ∑ ci : Fin 6, |∑ kh : Fin 3, ∑ kw : Fin 3,
          coarsenTriangleKernel.weight co ci kh kw *
            Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ci : Fin 6, ∑ kh : Fin 3, |∑ kw : Fin 3,
          coarsenTriangleKernel.weight co ci kh kw *
            Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw| := by
        refine Finset.sum_le_sum fun ci _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ci : Fin 6, ∑ kh : Fin 3, ∑ kw : Fin 3,
          |coarsenTriangleKernel.weight co ci kh kw *
            Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw| := by
        refine Finset.sum_le_sum fun ci _ ↦ Finset.sum_le_sum fun kh _ ↦
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ci : Fin 6, ∑ kh : Fin 3, ∑ kw : Fin 3,
          coarsenTriangleKernel.weight co ci kh kw * M := by
        refine Finset.sum_le_sum fun ci _ ↦ Finset.sum_le_sum fun kh _ ↦
          Finset.sum_le_sum fun kw _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg ci kh kw)]
        exact mul_le_mul_of_nonneg_left (hs ci kh kw) (hw_nonneg ci kh kw)
    _ = (∑ ci : Fin 6, ∑ kh : Fin 3, ∑ kw : Fin 3,
          coarsenTriangleKernel.weight co ci kh kw) * M := by
        simp only [Finset.sum_mul]
    _ = M := by rw [hw_sum, one_mul]

end MultigridTransferLayers

/-! ### 3. Fine-Level Residual Approximation -/

section FineResidualApprox

private def resiStage1PreLayer : Conv2DLayer 9 (7 + 9) 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 < 7 then (if ci.1 = co.1 then 1 else 0)
    else (if ci.1 + 7 = co.1 then 1 else 0)
  bias _ := 0

private lemma resiStage1PreLayer_bias_zero (c : Fin (7 + 9)) :
    resiStage1PreLayer.bias c = 0 := rfl

private lemma eval_resiStage1PreLayer {n : ℕ} (s : GridTensor 9 n n) :
    resiStage1PreLayer.eval (hOut := n) (wOut := n) s =
      GridTensor.concat (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) s := by
  ext co i j
  have hbias : resiStage1PreLayer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  refine Fin.addCases (fun c7 ↦ ?_) (fun c9 ↦ ?_) co
  · rw [GridTensor.concat_inl, Finset.sum_eq_single ⟨c7.1, by omega⟩]
    · simp [resiStage1PreLayer, c7.2]
    · intro b _ hne
      have h1 : b.1 ≠ c7.1 := fun hb ↦ hne (Fin.ext hb)
      simp [resiStage1PreLayer, c7.2, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [GridTensor.concat_inr, Finset.sum_eq_single c9]
    · have hnot : ¬(7 + c9.1 < 7) := by omega
      simp [resiStage1PreLayer, hnot]
      omega
    · intro b _ hne
      have hnot : ¬(7 + c9.1 < 7) := by omega
      have h1 : b.1 + 7 ≠ 7 + c9.1 := fun hb ↦ hne (Fin.ext (by omega))
      simp [resiStage1PreLayer, hnot, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private def fSubAuLayer : Conv2DLayer (1 + 9) 1 1 1 1 0 where
  weight _ ci _ _ := if ci.1 = 8 then 1 else if ci.1 = 0 then -1 else 0
  bias _ := 0

private lemma eval_fSubAuLayer {n : ℕ} (z : GridTensor (1 + 9) n n) :
    fSubAuLayer.eval (hOut := n) (wOut := n) z = fun _ i j ↦ z 8 i j - z 0 i j := by
  ext c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hbias : fSubAuLayer.bias 0 = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  rw [Fin.sum_univ_add (a := 1) (b := 9), Fin.sum_univ_one]
  have htail : (∑ x : Fin 9, fSubAuLayer.weight 0 (Fin.natAdd 1 x) 0 0 *
      z (Fin.natAdd 1 x) i j) = 1 * z (8 : Fin 10) i j := by
    rw [Finset.sum_eq_single (7 : Fin 9)]
    · simp [fSubAuLayer, Fin.natAdd]
    · intro b _ hne
      have hb : 1 + b.1 ≠ 8 := fun h ↦ hne (Fin.ext (by omega))
      simp [fSubAuLayer, Fin.natAdd, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htail]
  have h0 : fSubAuLayer.weight 0 (Fin.castAdd 9 0) 0 0 = -1 := rfl
  have hz0 : z (Fin.castAdd 9 0) i j = z 0 i j := rfl
  rw [h0, hz0]
  ring

/-- Fine-level residual map `s ↦ f - A(υ) u` on `GridTensor 9 n n`. -/
noncomputable def fineResidualOp {n : ℕ} (s : GridTensor 9 n n) : GridTensor 1 n n :=
  fun _ i j ↦
    s 7 i j - bilinearStiffnessOp (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j

/-- Definitional unfolding of `fineResidualOp`. -/
theorem fineResidualOp_def {n : ℕ} (s : GridTensor 9 n n) (c : Fin 1) (i j : Fin n) :
    fineResidualOp s c i j =
      s 7 i j - bilinearStiffnessOp (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j := by
  rfl

theorem continuous_fineResidualOp {n : ℕ} :
    Continuous (fineResidualOp (n := n)) := by
  refine continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hs7 : Continuous fun s : GridTensor 9 n n ↦ s 7 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (7 : Fin 9)))
  have hsub : Continuous fun s : GridTensor 9 n n ↦
      (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) :=
    continuous_pi fun c ↦ continuous_pi fun p ↦ continuous_pi fun q ↦
      (continuous_apply q).comp
        ((continuous_apply p).comp (continuous_apply (⟨c.1, by omega⟩ : Fin 9)))
  have heval0 : Continuous fun g : GridTensor 1 n n ↦ g 0 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 1)))
  exact hs7.sub (heval0.comp (continuous_bilinearStiffnessOp.comp hsub))

theorem inBox_fineResidualOp {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (s : GridTensor 9 n n)
    (hs : s.inBox M) :
    (fineResidualOp s).inBox (M + 8 * M ^ 2) := by
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hw : GridTensor.inBox M (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) :=
    fun c p q ↦ hs ⟨c.1, by omega⟩ p q
  have hAu := inBox_bilinearStiffnessOp hM hw 0 i j
  calc
    |fineResidualOp s 0 i j| ≤ |s 7 i j| + |bilinearStiffnessOp _ 0 i j| := abs_sub _ _
    _ ≤ M + 8 * M ^ 2 := add_le_add (hs 7 i j) hAu

/-- Uniform-grid `Conv2DNet 9 1` approximation of `fineResidualOp` with parameter count bounded
independently of `M, δ, n`. -/
theorem exists_cnn_approx_fineResidual {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_resi : ℕ, ∀ (M δ : ℝ), 0 < M → 0 < δ → ∀ (n : ℕ),
      ∃ Ψ : Conv2DNet 9 1,
        Ψ.paramCount ≤ C_resi ∧
        ∀ s : GridTensor 9 n n, s.inBox M →
          (Ψ.realize τ s - fineResidualOp s).supNorm ≤ δ := by
  obtain ⟨C_stiff, hstiff⟩ := exists_cnn_approx_bilinearStiffness hτ
  let B₁ : ℕ := 9 * (4 * 9 ^ 2 + 3 * 9)
  let Bpar : ℕ := (9 * 16 + C_stiff + B₁ + 10) * (C_stiff + B₁)
  refine ⟨10 * Bpar, fun M δ hM hδ n ↦ ?_⟩
  obtain ⟨Ψ_stiff, hsp, hshead, hsd, hsapprox⟩ := hstiff M (δ / 2) hM (half_pos hδ) n
  obtain ⟨Ψ_id₉, hidp, hidpt, hidd, hidapprox⟩ := exists_cnn_approx_id hτ 9 (half_pos hδ)
  let Ψ_id9_3x3 := Conv2DNet.toHead3x3 hidpt
  have hid3_head := Conv2DNet.isHead3x3BodyPointwise_toHead3x3 hidpt
  have hd_match : Ψ_stiff.depth = Ψ_id9_3x3.depth := by
    rw [hsd, Conv2DNet.depth_toHead3x3, hidd]
  let Ψ_par := Conv2DNet.parallelHead3x3 hshead hid3_head hd_match
  let Ψ_pre := Conv2DNet.prependRight1x1ZeroBias resiStage1PreLayer Ψ_par
  let Ψ := Conv2DNet.appendReadout1x1 fSubAuLayer Ψ_pre
  have hΨ_param : Ψ.paramCount ≤ 10 * Bpar := by
    have h2 : Ψ_id9_3x3.paramCount ≤ B₁ :=
      (Conv2DNet.paramCount_toHead3x3_le hidpt).trans (by rw [hidp])
    have hpar_le : Ψ_par.paramCount ≤ Bpar := by
      have h1 := Conv2DNet.paramCount_parallelHead3x3_le hshead hid3_head hd_match
      have hsum : Ψ_stiff.paramCount + Ψ_id9_3x3.paramCount ≤ C_stiff + B₁ := add_le_add hsp h2
      have hmul : 9 * (7 + 9) + Ψ_stiff.paramCount + Ψ_id9_3x3.paramCount + 10 ≤
          9 * 16 + C_stiff + B₁ + 10 := by omega
      exact h1.trans (Nat.mul_le_mul hmul hsum)
    have hpre := Conv2DNet.paramCount_prependRight1x1ZeroBias_le_mul (by omega)
      resiStage1PreLayer Ψ_par
    exact (Conv2DNet.paramCount_appendReadout1x1_le (by decide) fSubAuLayer Ψ_pre).trans
      (hpre.trans (Nat.mul_le_mul_left 10 hpar_le))
  refine ⟨Ψ, hΨ_param, fun s hs ↦ ?_⟩
  rw [Conv2DNet.realize_appendReadout1x1,
    Conv2DNet.realize_prependRight1x1ZeroBias _ _ resiStage1PreLayer_bias_zero,
    eval_resiStage1PreLayer, Conv2DNet.realize_parallelHead3x3, Conv2DNet.realize_toHead3x3,
    eval_fSubAuLayer, GridTensor.supNorm_sub_le_iff hδ.le]
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hbw : GridTensor.inBox M (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) :=
    fun k p q ↦ hs ⟨k.1, by omega⟩ p q
  have h1 := (GridTensor.supNorm_sub_le_iff (half_pos hδ).le _ _).mp (hsapprox _ hbw) 0 i j
  have h2 := (GridTensor.supNorm_sub_le_iff (half_pos hδ).le _ _).mp (hidapprox s) 7 i j
  have hc0 : ((Ψ_stiff.realize τ (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q)).concat
      (Ψ_id₉.realize τ s)) (0 : Fin 10) i j =
      Ψ_stiff.realize τ (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j :=
    GridTensor.concat_inl _ _ 0 i j
  have hc8 : ((Ψ_stiff.realize τ (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q)).concat
      (Ψ_id₉.realize τ s)) (8 : Fin 10) i j = Ψ_id₉.realize τ s 7 i j := by
    have hidx : (8 : Fin 10) = Fin.natAdd 1 (7 : Fin 9) := by decide
    rw [hidx, GridTensor.concat_inr]
  rw [hc0, hc8]
  dsimp only [fineResidualOp]
  set a1 := Ψ_id₉.realize τ s 7 i j - s 7 i j
  set a2 := Ψ_stiff.realize τ (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j -
    bilinearStiffnessOp (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j
  have hdiff : Ψ_id₉.realize τ s 7 i j -
      Ψ_stiff.realize τ (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j -
      (s 7 i j - bilinearStiffnessOp (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j) =
      a1 - a2 := by
    dsimp only [a1, a2]
    ring
  rw [hdiff]
  exact (abs_sub _ _).trans (by linarith)

end FineResidualApprox

end Papers.arxiv_2504_05026
