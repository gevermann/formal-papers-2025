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

public import Papers.arxiv_2504_05026.CNNArchitecture
public import Papers.arxiv_2504_05026.CNNBuildingBlocks
public import Papers.arxiv_2504_05026.Multigrid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CNN Stiffness Assembly and Bilinear Stencil Expressivity

This module formalizes the uniform 2D P1 finite element stiffness assembly and bilinear stencil
CNN expressivity ingredients (`[JMLR:v24:23-0421, Definition 14, Lemma 15(i), Theorem 16,
Theorem 18]`) used in Section 4.1 and Appendix A of Martin Eigel, Cosmas Heiß, and
Janina E. Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Grid-to-vector equivalences and channel stacking**:
   * `gridToVec`, `vecToGrid`, `stack4`, and `norm_feExpand_sub_le_of_supNorm` converting
     grid supremum error into `V_h` norm error under `feExpand`.
2. **Uniform 2D P1 stiffness assembly and bilinear stencil operator**:
   * Exact 6-triangle local integral convolution `triangleIntegralKernel : Conv2DLayer 1 6 3 3 1 1`
     (`paramCount = 60`), `triangleIntegrals`, and 7-point bilinear stiffness product
     `bilinearStiffnessOp`.
   * Equivalence with the assembled uniform P1 stiffness matrix (`IsUniformP1Stiffness`,
     `uniformP1StiffnessMatrix`, `isUniformP1Stiffness_uniformP1StiffnessMatrix`).
   * Uniform-grid CNN approximation `exists_cnn_approx_bilinearStiffness` with parameter count
     bounded independently of `M, ε, n`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Grid-to-Vector Equivalences and Channel Stacking -/

section GridVectorEquiv

/-- Equivalence flattening a single-channel `n × n` grid tensor to a vector in `Fin (n * n) → ℝ`. -/
def gridToVec {n : ℕ} : GridTensor 1 n n ≃ (Fin (n * n) → ℝ) where
  toFun x idx :=
    let p := finProdFinEquiv.symm idx
    x 0 p.1 p.2
  invFun v _ i j := v (finProdFinEquiv (i, j))
  left_inv x := by
    ext c i j
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    simp
  right_inv v := by
    ext idx
    exact congrArg v (finProdFinEquiv.apply_symm_apply idx)

/-- Inverse equivalence reshaping a coefficient vector `Fin (n * n) → ℝ` into a single-channel
`n × n` grid tensor. -/
def vecToGrid {n : ℕ} : (Fin (n * n) → ℝ) ≃ GridTensor 1 n n :=
  gridToVec.symm

@[simp, grind =]
lemma gridToVec_apply {n : ℕ} (x : GridTensor 1 n n) (idx : Fin (n * n)) :
    gridToVec x idx = x 0 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

@[simp, grind =]
lemma vecToGrid_apply {n : ℕ} (v : Fin (n * n) → ℝ) (c : Fin 1) (i j : Fin n) :
    vecToGrid v c i j = v (finProdFinEquiv (i, j)) :=
  rfl

@[simp, grind =]
lemma gridToVec_vecToGrid {n : ℕ} (v : Fin (n * n) → ℝ) :
    gridToVec (vecToGrid v) = v :=
  gridToVec.apply_symm_apply v

@[simp, grind =]
lemma vecToGrid_gridToVec {n : ℕ} (x : GridTensor 1 n n) :
    vecToGrid (gridToVec x) = x :=
  gridToVec.symm_apply_apply x

lemma gridToVec_sub {n : ℕ} (x y : GridTensor 1 n n) :
    gridToVec (x - y) = gridToVec x - gridToVec y :=
  rfl

lemma abs_gridToVec_le_supNorm {n : ℕ} (x : GridTensor 1 n n) (idx : Fin (n * n)) :
    |gridToVec x idx| ≤ x.supNorm :=
  x.abs_le_supNorm 0 _ _

/-- Stack four single-channel `n × n` grid tensors `(u, κ, f, φ)` into `GridTensor 4 n n`. -/
def stack4 {n : ℕ} (u κ f φ : GridTensor 1 n n) : GridTensor 4 n n :=
  fun c i j ↦
    match c.1 with
    | 0 => u 0 i j
    | 1 => κ 0 i j
    | 2 => f 0 i j
    | _ => φ 0 i j

/-- Definitional unfolding of `stack4`. -/
theorem stack4_def {n : ℕ} (u κ f φ : GridTensor 1 n n) :
    stack4 u κ f φ = fun c i j ↦
      match c.1 with
      | 0 => u 0 i j
      | 1 => κ 0 i j
      | 2 => f 0 i j
      | _ => φ 0 i j :=
  rfl

/-- Channelwise evaluation of `stack4`. -/
@[simp, grind =]
theorem stack4_apply {n : ℕ} (u κ f φ : GridTensor 1 n n) (c : Fin 4) (i j : Fin n) :
    stack4 u κ f φ c i j =
      match c.1 with
      | 0 => u 0 i j
      | 1 => κ 0 i j
      | 2 => f 0 i j
      | _ => φ 0 i j :=
  rfl

lemma stack4_eq_concat {n : ℕ} (u κ f φ : GridTensor 1 n n) :
    stack4 u κ f φ = (u.concat κ).concat (f.concat φ) := by
  ext c i j
  fin_cases c <;> rfl

lemma inBox_stack4 {n : ℕ} {M : ℝ} {u κ f φ : GridTensor 1 n n}
    (hu : u.inBox M) (hκ : κ.inBox M) (hf : f.inBox M) (hφ : φ.inBox M) :
    (stack4 u κ f φ).inBox M := by
  rw [stack4_eq_concat]
  exact GridTensor.inBox_concat (GridTensor.inBox_concat hu hκ) (GridTensor.inBox_concat hf hφ)

/-- Norm bound converting `GridTensor` supremum error into `V_h` norm error under `feExpand`. -/
theorem norm_feExpand_sub_le_of_supNorm {n : ℕ} {V_h : Type*}
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (basis : Module.Basis (Fin (n * n)) ℝ V_h) (x y : GridTensor 1 n n) :
    ‖feExpand basis (gridToVec x) - feExpand basis (gridToVec y)‖ ≤
      (∑ idx : Fin (n * n), ‖basis idx‖) * (x - y).supNorm := by
  rw [← feExpand_sub, ← gridToVec_sub, feExpand_def]
  calc
    ‖∑ idx : Fin (n * n), gridToVec (x - y) idx • basis idx‖
      ≤ ∑ idx : Fin (n * n), ‖gridToVec (x - y) idx • basis idx‖ := norm_sum_le _ _
    _ = ∑ idx : Fin (n * n), |gridToVec (x - y) idx| * ‖basis idx‖ := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ idx : Fin (n * n), (x - y).supNorm * ‖basis idx‖ := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_gridToVec_le_supNorm (x - y) idx) (norm_nonneg _)
    _ = (∑ idx : Fin (n * n), ‖basis idx‖) * (x - y).supNorm := by
        rw [← Finset.mul_sum, mul_comm]

end GridVectorEquiv

/-! ### 2. Uniform 2D Grid P1 Stiffness Assembly & Bilinear Stencil Operator -/

section StiffnessAssembly

/-- Exact `3 × 3` zero-padded convolution kernel (`[JMLR:v24:23-0421, Definition 14, Lemma 15(i)]`)
computing the 6 local Kuhn-triangle averages of a P1 coefficient field `κ` around each node. -/
noncomputable def triangleIntegralKernel : Conv2DLayer 1 6 3 3 1 1 where
  weight co _ kh kw :=
    let isVertex : Bool :=
      match co.1 with
      | 0 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2)
      | 1 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2) || (kh.1 == 1 && kw.1 == 2)
      | 2 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 2) || (kh.1 == 0 && kw.1 == 1)
      | 3 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0)
      | 4 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0) || (kh.1 == 1 && kw.1 == 0)
      | _ => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 0) || (kh.1 == 2 && kw.1 == 1)
    if isVertex then (1 / 3 : ℝ) else 0
  bias _ := 0

/-- Exact trainable parameter count `60` of `triangleIntegralKernel`. -/
theorem triangleIntegralKernel_paramCount : triangleIntegralKernel.paramCount = 60 := by
  simp [Conv2DLayer.paramCount_eq]

theorem triangleIntegralKernel_weight_apply (co : Fin 6) (ci : Fin 1) (kh kw : Fin 3) :
    triangleIntegralKernel.weight co ci kh kw =
      let isVertex : Bool :=
        match co.1 with
        | 0 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2)
        | 1 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 2 && kw.1 == 2) || (kh.1 == 1 && kw.1 == 2)
        | 2 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 2) || (kh.1 == 0 && kw.1 == 1)
        | 3 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0)
        | 4 => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 0 && kw.1 == 0) || (kh.1 == 1 && kw.1 == 0)
        | _ => (kh.1 == 1 && kw.1 == 1) || (kh.1 == 1 && kw.1 == 0) || (kh.1 == 2 && kw.1 == 1)
      if isVertex then (1 / 3 : ℝ) else 0 := rfl

theorem triangleIntegralKernel_bias_apply (co : Fin 6) :
    triangleIntegralKernel.bias co = 0 := rfl

/-- Local 6-triangle integral tensor `υ(κ) : GridTensor 6 n n` on the uniform `n × n` Kuhn
triangulation (`[JMLR:v24:23-0421, Definition 14]`). -/
noncomputable def triangleIntegrals {n : ℕ} (κ : GridTensor 1 n n) : GridTensor 6 n n :=
  triangleIntegralKernel.eval κ

theorem triangleIntegrals_def {n : ℕ} (κ : GridTensor 1 n n) :
    triangleIntegrals κ = triangleIntegralKernel.eval κ :=
  rfl

private lemma abs_third_sum_right {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |1 / 3 * a + (1 / 3 * b + 1 / 3 * c)| ≤ M := by
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  have h1 : |1 / 3 * a + (1 / 3 * b + 1 / 3 * c)| ≤ |1 / 3 * a| + |1 / 3 * b + 1 / 3 * c| :=
    abs_add_le _ _
  have h2 : |1 / 3 * b + 1 / 3 * c| ≤ |1 / 3 * b| + |1 / 3 * c| := abs_add_le _ _
  have ha' : |1 / 3 * a| = 1 / 3 * |a| := by rw [abs_mul, abs_of_pos hpos]
  have hb' : |1 / 3 * b| = 1 / 3 * |b| := by rw [abs_mul, abs_of_pos hpos]
  have hc' : |1 / 3 * c| = 1 / 3 * |c| := by rw [abs_mul, abs_of_pos hpos]
  linarith

private lemma abs_third_sum_left {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |1 / 3 * a + 1 / 3 * b + 1 / 3 * c| ≤ M := by
  rw [add_assoc]
  exact abs_third_sum_right ha hb hc

lemma inBox_triangleIntegrals {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {κ : GridTensor 1 n n}
    (hκ : κ.inBox M) : (triangleIntegrals κ).inBox M := by
  intro k i j
  have hsample : ∀ kh kw : ℕ, |Conv2DLayer.samplePadded 1 1 κ 0 i.1 kh j.1 kw| ≤ M :=
    fun kh kw ↦ Conv2DLayer.abs_samplePadded_le hM 1 1 hκ 0 i.1 kh j.1 kw
  rw [triangleIntegrals_def, Conv2DLayer.eval_apply]
  dsimp only [triangleIntegralKernel]
  simp only [Fin.sum_univ_one, Fin.isValue, zero_add]
  fin_cases k <;>
    · simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      first
      | exact abs_third_sum_right (hκ 0 i j) (hsample _ _) (hsample _ _)
      | exact abs_third_sum_right (hsample _ _) (hκ 0 i j) (hsample _ _)
      | exact abs_third_sum_right (hsample _ _) (hsample _ _) (hκ 0 i j)
      | exact abs_third_sum_left (hκ 0 i j) (hsample _ _) (hsample _ _)
      | exact abs_third_sum_left (hsample _ _) (hκ 0 i j) (hsample _ _)
      | exact abs_third_sum_left (hsample _ _) (hsample _ _) (hκ 0 i j)

/-- Seven-point bilinear P1 stiffness stencil operator (`[JMLR:v24:23-0421, Theorem 16]`) mapping
`(u, υ_0, ..., υ_5) : GridTensor 7 n n` to `(A_κ u)_{i,j} : GridTensor 1 n n` on the uniform
Kuhn triangulation with zero Dirichlet boundary padding. -/
noncomputable def bilinearStiffnessOp {n : ℕ} (w : GridTensor 7 n n) : GridTensor 1 n n :=
  fun _ i j ↦
    let u00 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1
    let u10 := Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 1
    let u01 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 2
    let um0 := Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 1
    let u0m := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 0
    let _u11 := Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 2
    let _umm := Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 0
    (1 / 2 : ℝ) *
      (w 1 i j * (u00 - u10) +
       w 2 i j * (u00 - u01) +
       w 3 i j * (2 * u00 - u01 - um0) +
       w 4 i j * (u00 - um0) +
       w 5 i j * (u00 - u0m) +
       w 6 i j * (2 * u00 - u0m - u10))

theorem bilinearStiffnessOp_def {n : ℕ} (w : GridTensor 7 n n) :
    bilinearStiffnessOp w = fun _ i j ↦
      let u00 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1
      let u10 := Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 1
      let u01 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 2
      let um0 := Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 1
      let u0m := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 0
      (1 / 2 : ℝ) *
        (w 1 i j * (u00 - u10) +
         w 2 i j * (u00 - u01) +
         w 3 i j * (2 * u00 - u01 - um0) +
         w 4 i j * (u00 - um0) +
         w 5 i j * (u00 - u0m) +
         w 6 i j * (2 * u00 - u0m - u10)) :=
  rfl

lemma continuous_bilinearStiffnessOp {n : ℕ} :
    Continuous (bilinearStiffnessOp (n := n)) := by
  refine continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hs : ∀ kh kw : ℕ,
      Continuous fun w : GridTensor 7 n n ↦ Conv2DLayer.samplePadded 1 1 w 0 i.1 kh j.1 kw :=
    fun kh kw ↦ Conv2DLayer.continuous_samplePadded 1 1 0 i.1 kh j.1 kw
  dsimp only [bilinearStiffnessOp]
  have hw : ∀ k : Fin 7, Continuous fun w : GridTensor 7 n n ↦ w k i j :=
    fun k ↦ (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  have h00 := hs 1 1
  have h10 := hs 2 1
  have h01 := hs 1 2
  have hm0 := hs 0 1
  have h0m := hs 1 0
  fun_prop

lemma inBox_bilinearStiffnessOp {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {w : GridTensor 7 n n}
    (hw : w.inBox M) : (bilinearStiffnessOp w).inBox (8 * M ^ 2) := by
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hsample : ∀ kh kw : ℕ, |Conv2DLayer.samplePadded 1 1 w 0 i.1 kh j.1 kw| ≤ M :=
    fun kh kw ↦ Conv2DLayer.abs_samplePadded_le hM 1 1 hw 0 i.1 kh j.1 kw
  dsimp only [bilinearStiffnessOp]
  set u00 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1
  set u10 := Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 1
  set u01 := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 2
  set um0 := Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 1
  set u0m := Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 0
  have b00 : |u00| ≤ M := hsample 1 1
  have b10 : |u10| ≤ M := hsample 2 1
  have b01 : |u01| ≤ M := hsample 1 2
  have bm0 : |um0| ≤ M := hsample 0 1
  have b0m : |u0m| ≤ M := hsample 1 0
  have g1 : |u00 - u10| ≤ 2 * M :=
    (abs_sub u00 u10).trans (by linarith)
  have g2 : |u00 - u01| ≤ 2 * M :=
    (abs_sub u00 u01).trans (by linarith)
  have g3 : |2 * u00 - u01 - um0| ≤ 4 * M := by
    calc
      |2 * u00 - u01 - um0| ≤ |2 * u00 - u01| + |um0| := abs_sub _ _
      _ ≤ |2 * u00| + |u01| + |um0| := by gcongr; exact abs_sub _ _
      _ = 2 * |u00| + |u01| + |um0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 * M := by linarith
  have g4 : |u00 - um0| ≤ 2 * M :=
    (abs_sub u00 um0).trans (by linarith)
  have g5 : |u00 - u0m| ≤ 2 * M :=
    (abs_sub u00 u0m).trans (by linarith)
  have g6 : |2 * u00 - u0m - u10| ≤ 4 * M := by
    calc
      |2 * u00 - u0m - u10| ≤ |2 * u00 - u0m| + |u10| := abs_sub _ _
      _ ≤ |2 * u00| + |u0m| + |u10| := by gcongr; exact abs_sub _ _
      _ = 2 * |u00| + |u0m| + |u10| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 * M := by linarith
  have p1 : |w 1 i j * (u00 - u10)| ≤ 2 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 1 i j, abs_nonneg (w 1 i j), abs_nonneg (u00 - u10)]
  have p2 : |w 2 i j * (u00 - u01)| ≤ 2 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 2 i j, abs_nonneg (w 2 i j), abs_nonneg (u00 - u01)]
  have p3 : |w 3 i j * (2 * u00 - u01 - um0)| ≤ 4 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 3 i j, abs_nonneg (w 3 i j), abs_nonneg (2 * u00 - u01 - um0)]
  have p4 : |w 4 i j * (u00 - um0)| ≤ 2 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 4 i j, abs_nonneg (w 4 i j), abs_nonneg (u00 - um0)]
  have p5 : |w 5 i j * (u00 - u0m)| ≤ 2 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 5 i j, abs_nonneg (w 5 i j), abs_nonneg (u00 - u0m)]
  have p6 : |w 6 i j * (2 * u00 - u0m - u10)| ≤ 4 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [hw 6 i j, abs_nonneg (w 6 i j), abs_nonneg (2 * u00 - u0m - u10)]
  set s := w 1 i j * (u00 - u10) + w 2 i j * (u00 - u01) + w 3 i j * (2 * u00 - u01 - um0) +
    w 4 i j * (u00 - um0) + w 5 i j * (u00 - u0m) + w 6 i j * (2 * u00 - u0m - u10)
  have hs_le : |s| ≤ 16 * M ^ 2 := by
    dsimp only [s]
    set t1 := w 1 i j * (u00 - u10)
    set t2 := w 2 i j * (u00 - u01)
    set t3 := w 3 i j * (2 * u00 - u01 - um0)
    set t4 := w 4 i j * (u00 - um0)
    set t5 := w 5 i j * (u00 - u0m)
    set t6 := w 6 i j * (2 * u00 - u0m - u10)
    calc
      |t1 + t2 + t3 + t4 + t5 + t6| ≤ |t1 + t2 + t3 + t4 + t5| + |t6| := abs_add_le _ _
      _ ≤ |t1 + t2 + t3 + t4| + |t5| + |t6| := by gcongr; exact abs_add_le _ _
      _ ≤ |t1 + t2 + t3| + |t4| + |t5| + |t6| := by gcongr; exact abs_add_le _ _
      _ ≤ |t1 + t2| + |t3| + |t4| + |t5| + |t6| := by gcongr; exact abs_add_le _ _
      _ ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by gcongr; exact abs_add_le _ _
      _ ≤ 16 * M ^ 2 := by linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

/-- Predicate stating that `A_κ : Matrix (Fin (n * n)) (Fin (n * n)) ℝ` is the assembled P1
stiffness matrix for coefficient field `κ : GridTensor 1 n n` on the uniform `n × n` grid
(`vecToGrid (A_κ *ᵥ gridToVec u) = bilinearStiffnessOp (u.concat (triangleIntegrals κ))`). -/
def IsUniformP1Stiffness {n : ℕ} (κ : GridTensor 1 n n)
    (A_κ : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) : Prop :=
  ∀ u : GridTensor 1 n n,
    vecToGrid (A_κ *ᵥ gridToVec u) = bilinearStiffnessOp (u.concat (triangleIntegrals κ))

/-- Explicit P1 stiffness matrix assembled from `bilinearStiffnessOp` on the uniform `n × n`
grid. -/
noncomputable def uniformP1StiffnessMatrix {n : ℕ} (κ : GridTensor 1 n n) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    let p₁ := finProdFinEquiv.symm idx₁
    bilinearStiffnessOp ((vecToGrid (Pi.single idx₂ 1)).concat (triangleIntegrals κ)) 0 p₁.1 p₁.2

private lemma bilinearStiffnessOp_linear_u {n : ℕ} (υ : GridTensor 6 n n) (u : GridTensor 1 n n)
    (i j : Fin n) :
    bilinearStiffnessOp (u.concat υ) 0 i j =
      ∑ idx : Fin (n * n),
        u 0 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
          bilinearStiffnessOp ((vecToGrid (Pi.single idx 1)).concat υ) 0 i j := by
  have hsample : ∀ (v : GridTensor 1 n n) (kh kw : ℕ),
      Conv2DLayer.samplePadded 1 1 (v.concat υ) 0 i.1 kh j.1 kw =
        if h : 0 ≤ (i.1 : ℤ) + kh - 1 ∧ (i.1 : ℤ) + kh - 1 < n ∧
                0 ≤ (j.1 : ℤ) + kw - 1 ∧ (j.1 : ℤ) + kw - 1 < n then
          v 0 ⟨((i.1 : ℤ) + kh - 1).toNat, by omega⟩ ⟨((j.1 : ℤ) + kw - 1).toNat, by omega⟩
        else 0 := by
    intro v kh kw
    rw [Conv2DLayer.samplePadded_def]
    dsimp only
    simp only [Nat.cast_one, mul_one]
    split_ifs with h
    · exact v.concat_inl υ 0 _ _
    · rfl
  have hsample_pos : ∀ (v : GridTensor 1 n n) (kh kw : ℕ)
      (h : 0 ≤ (i.1 : ℤ) + kh - 1 ∧ (i.1 : ℤ) + kh - 1 < n ∧
           0 ≤ (j.1 : ℤ) + kw - 1 ∧ (j.1 : ℤ) + kw - 1 < n),
      Conv2DLayer.samplePadded 1 1 (v.concat υ) 0 i.1 kh j.1 kw =
        v 0 ⟨((i.1 : ℤ) + kh - 1).toNat, by omega⟩ ⟨((j.1 : ℤ) + kw - 1).toNat, by omega⟩ := by
    intro v kh kw h
    rw [hsample, dite_eq_left]
    exact h
  have hsample_neg : ∀ (v : GridTensor 1 n n) (kh kw : ℕ)
      (h : ¬ (0 ≤ (i.1 : ℤ) + kh - 1 ∧ (i.1 : ℤ) + kh - 1 < n ∧
              0 ≤ (j.1 : ℤ) + kw - 1 ∧ (j.1 : ℤ) + kw - 1 < n)),
      Conv2DLayer.samplePadded 1 1 (v.concat υ) 0 i.1 kh j.1 kw = 0 := by
    intro v kh kw h
    rw [hsample, dite_eq_right]
    exact h
  have hsample_sum : ∀ kh kw : ℕ,
      Conv2DLayer.samplePadded 1 1 (u.concat υ) 0 i.1 kh j.1 kw =
        ∑ idx : Fin (n * n),
          u 0 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
            Conv2DLayer.samplePadded 1 1 ((vecToGrid (Pi.single idx 1)).concat υ)
              0 i.1 kh j.1 kw := by
    intro kh kw
    by_cases h : 0 ≤ (i.1 : ℤ) + kh - 1 ∧ (i.1 : ℤ) + kh - 1 < n ∧
                 0 ≤ (j.1 : ℤ) + kw - 1 ∧ (j.1 : ℤ) + kw - 1 < n
    · rw [hsample_pos u kh kw h]
      let p : Fin n × Fin n :=
        (⟨((i.1 : ℤ) + kh - 1).toNat, by omega⟩, ⟨((j.1 : ℤ) + kw - 1).toNat, by omega⟩)
      rw [Finset.sum_eq_single (finProdFinEquiv p)]
      · rw [hsample_pos _ kh kw h, vecToGrid_apply, Pi.single_eq_same,
          Equiv.symm_apply_apply, mul_one]
      · intro idx _ hne
        rw [hsample_pos _ kh kw h, vecToGrid_apply, Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [hsample_neg u kh kw h]
      refine (Finset.sum_eq_zero fun idx _ ↦ ?_).symm
      rw [hsample_neg _ kh kw h, mul_zero]
  have hchan : ∀ (k : Fin 6) (v : GridTensor 1 n n),
      (v.concat υ) (Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 k)) i j = υ k i j :=
    fun k v ↦ v.concat_inr υ k i j
  have h1 : (1 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 0) := by decide
  have h2 : (2 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 1) := by decide
  have h3 : (3 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 2) := by decide
  have h4 : (4 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 3) := by decide
  have h5 : (5 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 4) := by decide
  have h6 : (6 : Fin 7) = Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 5) := by decide
  dsimp only [bilinearStiffnessOp]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [hchan, hsample_sum 1 1, hsample_sum 2 1, hsample_sum 1 2,
    hsample_sum 0 1, hsample_sum 1 0]
  have hm : ∀ (c : ℝ) (f : Fin (n * n) → ℝ), c * (∑ x, f x) = ∑ x, c * f x :=
    fun c f ↦ Finset.mul_sum _ _ _
  have hs : ∀ (f g : Fin (n * n) → ℝ), (∑ x, f x) - (∑ x, g x) = ∑ x, (f x - g x) :=
    fun f g ↦ by rw [Finset.sum_sub_distrib]
  have ha : ∀ (f g : Fin (n * n) → ℝ), (∑ x, f x) + (∑ x, g x) = ∑ x, (f x + g x) :=
    fun f g ↦ by rw [Finset.sum_add_distrib]
  simp only [hm, hs, ha]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- `uniformP1StiffnessMatrix κ` satisfies `IsUniformP1Stiffness κ`. -/
theorem isUniformP1Stiffness_uniformP1StiffnessMatrix {n : ℕ} (κ : GridTensor 1 n n) :
    IsUniformP1Stiffness κ (uniformP1StiffnessMatrix κ) := by
  intro u
  ext c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [vecToGrid_apply, mulVec, dotProduct, bilinearStiffnessOp_linear_u]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [uniformP1StiffnessMatrix, Matrix.of_apply, gridToVec_apply]
  rw [finProdFinEquiv.symm_apply_apply (i, j)]
  ring

/-- `3 × 3` zero-padded stencil-gathering convolution mapping `(u, υ_0, ..., υ_5)` to the 12
channels `(υ_0, ..., υ_5, g_0(u), ..., g_5(u))` of local triangle integrals and directional
differences. -/
private def stiffnessGatherLayer : Conv2DLayer 7 12 3 3 1 1 where
  weight co ci kh kw :=
    match co.1 with
    | 0 => if ci.1 = 1 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 1 => if ci.1 = 2 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 2 => if ci.1 = 3 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 3 => if ci.1 = 4 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 4 => if ci.1 = 5 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 5 => if ci.1 = 6 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0
    | 6 => if ci.1 = 0 then
             if kh.1 = 1 ∧ kw.1 = 1 then 1 else if kh.1 = 2 ∧ kw.1 = 1 then -1 else 0
           else 0
    | 7 => if ci.1 = 0 then
             if kh.1 = 1 ∧ kw.1 = 1 then 1 else if kh.1 = 1 ∧ kw.1 = 2 then -1 else 0
           else 0
    | 8 => if ci.1 = 0 then
             if kh.1 = 1 ∧ kw.1 = 1 then 2
             else if (kh.1 = 1 ∧ kw.1 = 2) ∨ (kh.1 = 0 ∧ kw.1 = 1) then -1 else 0
           else 0
    | 9 => if ci.1 = 0 then
             if kh.1 = 1 ∧ kw.1 = 1 then 1 else if kh.1 = 0 ∧ kw.1 = 1 then -1 else 0
           else 0
    | 10 => if ci.1 = 0 then
              if kh.1 = 1 ∧ kw.1 = 1 then 1 else if kh.1 = 1 ∧ kw.1 = 0 then -1 else 0
            else 0
    | _ => if ci.1 = 0 then
             if kh.1 = 1 ∧ kw.1 = 1 then 2
             else if (kh.1 = 1 ∧ kw.1 = 0) ∨ (kh.1 = 2 ∧ kw.1 = 1) then -1 else 0
           else 0
  bias _ := 0

private lemma eval_stiffnessGatherLayer {n : ℕ} (w : GridTensor 7 n n) (i j : Fin n) :
    let z := stiffnessGatherLayer.eval w
    (∀ k : Fin 6, z ⟨k.1, by omega⟩ i j = w ⟨k.1 + 1, by omega⟩ i j) ∧
    z 6 i j = Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
              Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 1 ∧
    z 7 i j = Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
              Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 2 ∧
    z 8 i j = 2 * Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
              Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 2 -
              Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 1 ∧
    z 9 i j = Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
              Conv2DLayer.samplePadded 1 1 w 0 i.1 0 j.1 1 ∧
    z 10 i j = Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
               Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 0 ∧
    z 11 i j = 2 * Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 1 -
               Conv2DLayer.samplePadded 1 1 w 0 i.1 1 j.1 0 -
               Conv2DLayer.samplePadded 1 1 w 0 i.1 2 j.1 1 := by
  intro z
  have hcenter : ∀ ci : Fin 7, Conv2DLayer.samplePadded 1 1 w ci i.1 1 j.1 1 = w ci i j :=
    fun ci ↦ Conv2DLayer.samplePadded_center w ci i j
  have hci0 : ∀ co : Fin 12, 6 ≤ co.1 →
      z co i j = ∑ kh : Fin 3, ∑ kw : Fin 3,
        stiffnessGatherLayer.weight co 0 kh kw *
          Conv2DLayer.samplePadded 1 1 w 0 i.1 kh.1 j.1 kw.1 := by
    intro co hco
    dsimp only [z]
    rw [Conv2DLayer.eval_apply]
    dsimp only [stiffnessGatherLayer]
    rw [zero_add, Finset.sum_eq_single (0 : Fin 7)]
    · intro ci _ hne
      have hci : ci.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      fin_cases co <;> simp at hco <;> simp [hci]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [z]
    rw [Conv2DLayer.eval_apply]
    dsimp only [stiffnessGatherLayer]
    rw [zero_add, Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
    · rw [Finset.sum_eq_single (1 : Fin 3)]
      · rw [Finset.sum_eq_single (1 : Fin 3)]
        · fin_cases k <;>
            · simp only [Fin.isValue, Fin.val_one, and_self, ↓reduceIte, one_mul]
              exact hcenter _
        · intro kw _ hne
          have hkw : kw.1 ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
          fin_cases k <;> simp [hkw]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro kh _ hne
        have hkh : kh.1 ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
        refine Finset.sum_eq_zero fun kw _ ↦ ?_
        fin_cases k <;> simp [hkh]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro ci _ hne
      have hci : ci.1 ≠ k.1 + 1 := fun h1 ↦ hne (Fin.ext h1)
      refine Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ ?_
      fin_cases k <;> simp [hci]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  all_goals
    rw [hci0 _ (by decide)]
    dsimp only [stiffnessGatherLayer]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring

private lemma abs_two_sub_sub_le (a b c : ℝ) : |2 * a - b - c| ≤ 2 * |a| + |b| + |c| := by
  have h1 : |2 * a - b - c| ≤ |2 * a - b| + |c| := abs_sub _ _
  have h2 : |2 * a - b| ≤ |2 * a| + |b| := abs_sub _ _
  have h3 : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma inBox_stiffnessGatherLayer {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {w : GridTensor 7 n n}
    (hw : w.inBox M) : (stiffnessGatherLayer.eval (hOut := n) (wOut := n) w).inBox (4 * M) := by
  intro co i j
  have hsample : ∀ kh kw : ℕ, |Conv2DLayer.samplePadded 1 1 w 0 i.1 kh j.1 kw| ≤ M :=
    fun kh kw ↦ Conv2DLayer.abs_samplePadded_le hM 1 1 hw 0 i.1 kh j.1 kw
  obtain ⟨hk, h6, h7, h8, h9, h10, h11⟩ := eval_stiffnessGatherLayer w i j
  fin_cases co
  · change |stiffnessGatherLayer.eval w ⟨(0 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 0]
    exact (hw 1 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w ⟨(1 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 1]
    exact (hw 2 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w ⟨(2 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 2]
    exact (hw 3 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w ⟨(3 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 3]
    exact (hw 4 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w ⟨(4 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 4]
    exact (hw 5 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w ⟨(5 : Fin 6).1, by omega⟩ i j| ≤ 4 * M
    rw [hk 5]
    exact (hw 6 i j).trans (by linarith [hM])
  · change |stiffnessGatherLayer.eval w 6 i j| ≤ 4 * M
    rw [h6]
    exact (abs_sub _ _).trans (by linarith [hM, hsample 1 1, hsample 2 1])
  · change |stiffnessGatherLayer.eval w 7 i j| ≤ 4 * M
    rw [h7]
    exact (abs_sub _ _).trans (by linarith [hM, hsample 1 1, hsample 1 2])
  · change |stiffnessGatherLayer.eval w 8 i j| ≤ 4 * M
    rw [h8]
    exact (abs_two_sub_sub_le _ _ _).trans (by linarith [hM, hsample 1 1, hsample 1 2, hsample 0 1])
  · change |stiffnessGatherLayer.eval w 9 i j| ≤ 4 * M
    rw [h9]
    exact (abs_sub _ _).trans (by linarith [hM, hsample 1 1, hsample 0 1])
  · change |stiffnessGatherLayer.eval w 10 i j| ≤ 4 * M
    rw [h10]
    exact (abs_sub _ _).trans (by linarith [hM, hsample 1 1, hsample 1 0])
  · change |stiffnessGatherLayer.eval w 11 i j| ≤ 4 * M
    rw [h11]
    exact (abs_two_sub_sub_le _ _ _).trans (by linarith [hM, hsample 1 1, hsample 1 0, hsample 2 1])

private def prepend3x3 {cIn cMid cOut : ℕ} :
    {Ψ : Conv2DNet cMid cOut} → Ψ.IsPointwise → Conv2DLayer cIn cMid 3 3 1 1 → Conv2DNet cIn cOut
  | .linear M₁, h, L => .linear ((M₁.castShape h.1 h.2.1 h.2.2.1 h.2.2.2).compLeft1x1 L)
  | .cons M₁ rest, h, L =>
      .cons ((M₁.castShape h.1 h.2.1 h.2.2.1 h.2.2.2.1).compLeft1x1 L) rest

private lemma realize_prepend3x3 (τ : ℝ → ℝ) {cIn cMid cOut H W : ℕ}
    {Ψ : Conv2DNet cMid cOut} (h : Ψ.IsPointwise) (L : Conv2DLayer cIn cMid 3 3 1 1)
    (x : GridTensor cIn H W) :
    (prepend3x3 h L).realize τ x = Ψ.realize τ (L.eval x) := by
  cases Ψ with
  | linear M₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [prepend3x3]
  | cons M₁ rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp [prepend3x3]

private lemma paramCount_prepend3x3_le {cIn cMid cOut : ℕ}
    {Ψ : Conv2DNet cMid cOut} (h : Ψ.IsPointwise) (L : Conv2DLayer cIn cMid 3 3 1 1) :
    (prepend3x3 h L).paramCount ≤ 9 * (cIn + 1) * Ψ.paramCount := by
  cases Ψ with
  | linear M₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [prepend3x3, Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq, mul_one]
    calc
      cOut * cIn * 3 * 3 + cOut ≤ 9 * (cIn + 1) * cOut := by nlinarith
      _ ≤ 9 * (cIn + 1) * (cOut * cMid + cOut) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  | cons M₁ rest =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := h
    simp only [prepend3x3, Conv2DNet.paramCount_cons, Conv2DLayer.paramCount_eq, mul_one]
    rw [Nat.mul_add]
    refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_left _ (by omega))
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    nlinarith

private def pairSelectLayer (c₁ c₂ : Fin 12) : Conv2DLayer 12 2 1 1 1 0 where
  weight co ci _ _ :=
    if (co.1 = 0 ∧ ci = c₁) ∨ (co.1 = 1 ∧ ci = c₂) then 1 else 0
  bias _ := 0

private lemma eval_pairSelectLayer {n : ℕ} (c₁ c₂ : Fin 12) (z : GridTensor 12 n n)
    (p q : Fin n) :
    (pairSelectLayer c₁ c₂).eval (hOut := n) (wOut := n) z 0 p q = z c₁ p q ∧
    (pairSelectLayer c₁ c₂).eval (hOut := n) (wOut := n) z 1 p q = z c₂ p q := by
  constructor
  · simp only [pairSelectLayer, Conv2DLayer.eval_1x1, zero_add]
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro b _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [pairSelectLayer, Conv2DLayer.eval_1x1, zero_add]
    rw [Finset.sum_eq_single c₂]
    · simp
    · intro b _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private noncomputable def stiffnessSumLayer : Conv2DLayer 6 1 1 1 1 0 where
  weight _ _ _ _ := (1 / 2 : ℝ)
  bias _ := 0

private def stiffnessDupLayer : Conv2DLayer 12 72 1 1 1 0 where
  weight co ci _ _ := if co.1 % 12 = ci.1 then 1 else 0
  bias _ := 0

private lemma eval_stiffnessDupLayer {n : ℕ} (z : GridTensor 12 n n) :
    stiffnessDupLayer.eval (hOut := n) (wOut := n) z =
      (((z.concat z).concat (z.concat z)).concat (z.concat z)) := by
  ext co p q
  simp only [stiffnessDupLayer, Conv2DLayer.eval_1x1, zero_add]
  rw [Finset.sum_eq_single ⟨co.1 % 12, Nat.mod_lt _ (by decide)⟩]
  · simp only [↓reduceIte, one_mul]
    have hstep (k : ℕ) (c₁₂ : Fin 12) (hmod : k % 12 = c₁₂.1) :
        z ⟨k % 12, Nat.mod_lt _ (by decide)⟩ p q = z c₁₂ p q := by
      congr 1
      exact Fin.ext hmod
    have hhelper : ∀ co' : Fin (12 + 12 + (12 + 12) + (12 + 12)),
        z ⟨co'.1 % 12, Nat.mod_lt _ (by decide)⟩ p q =
          (((z.concat z).concat (z.concat z)).concat (z.concat z)) co' p q := by
      intro co'
      refine Fin.addCases (fun c1234 ↦ ?_) (fun c56 ↦ ?_) co'
      · rw [GridTensor.concat_inl]
        refine Fin.addCases (fun c12 ↦ ?_) (fun c34 ↦ ?_) c1234
        · rw [GridTensor.concat_inl]
          refine Fin.addCases (fun c1 ↦ ?_) (fun c2 ↦ ?_) c12
          · rw [GridTensor.concat_inl]
            exact hstep _ c1 (by simp [Fin.val_castAdd])
          · rw [GridTensor.concat_inr]
            exact hstep _ c2 (by simp [Fin.val_castAdd])
        · rw [GridTensor.concat_inr]
          refine Fin.addCases (fun c3 ↦ ?_) (fun c4 ↦ ?_) c34
          · rw [GridTensor.concat_inl]
            exact hstep _ c3 (by simp [Fin.val_castAdd]; omega)
          · rw [GridTensor.concat_inr]
            exact hstep _ c4 (by simp [Fin.val_castAdd]; omega)
      · rw [GridTensor.concat_inr]
        refine Fin.addCases (fun c5 ↦ ?_) (fun c6 ↦ ?_) c56
        · rw [GridTensor.concat_inl]
          exact hstep _ c5 (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)
        · rw [GridTensor.concat_inr]
          exact hstep _ c6 (by simp [Fin.val_natAdd]; omega)
    exact hhelper co
  · intro ci _ hne
    have hne' : co.1 % 12 ≠ ci.1 := fun heq ↦ hne (Fin.ext heq.symm)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private def mul6ParallelNet {Ψ_mul : Conv2DNet 2 1} (hmul_pt : Ψ_mul.IsPointwise) :
    Conv2DNet (12 + 12 + (12 + 12) + (12 + 12)) (1 + 1 + (1 + 1) + (1 + 1)) :=
  let Ψ_k (c₁ c₂ : Fin 12) := Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)
  have hpt (c₁ c₂ : Fin 12) : (Ψ_k c₁ c₂).IsPointwise :=
    Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)
  have hd (c₁ c₂ : Fin 12) : (Ψ_k c₁ c₂).depth = Ψ_mul.depth :=
    Conv2DNet.depth_prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)
  let Ψ_01 := Conv2DNet.parallelPointwise (hpt 0 6) (hpt 1 7) ((hd 0 6).trans (hd 1 7).symm)
  let Ψ_23 := Conv2DNet.parallelPointwise (hpt 2 8) (hpt 3 9) ((hd 2 8).trans (hd 3 9).symm)
  let Ψ_45 := Conv2DNet.parallelPointwise (hpt 4 10) (hpt 5 11) ((hd 4 10).trans (hd 5 11).symm)
  have h01_pt : Ψ_01.IsPointwise := Conv2DNet.isPointwise_parallelPointwise _ _ _
  have h23_pt : Ψ_23.IsPointwise := Conv2DNet.isPointwise_parallelPointwise _ _ _
  have h45_pt : Ψ_45.IsPointwise := Conv2DNet.isPointwise_parallelPointwise _ _ _
  have h01_d : Ψ_01.depth = Ψ_mul.depth :=
    (Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 0 6)
  have h23_d : Ψ_23.depth = Ψ_mul.depth :=
    (Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 2 8)
  have h45_d : Ψ_45.depth = Ψ_mul.depth :=
    (Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 4 10)
  let Ψ_0123 := Conv2DNet.parallelPointwise h01_pt h23_pt (h01_d.trans h23_d.symm)
  have h0123_pt : Ψ_0123.IsPointwise := Conv2DNet.isPointwise_parallelPointwise _ _ _
  have h0123_d : Ψ_0123.depth = Ψ_mul.depth :=
    (Conv2DNet.depth_parallelPointwise _ _ _).trans h01_d
  Conv2DNet.parallelPointwise h0123_pt h45_pt (h0123_d.trans h45_d.symm)

private lemma isPointwise_mul6ParallelNet {Ψ_mul : Conv2DNet 2 1} (hmul_pt : Ψ_mul.IsPointwise) :
    (mul6ParallelNet hmul_pt).IsPointwise :=
  Conv2DNet.isPointwise_parallelPointwise _ _ _

private lemma depth_mul6ParallelNet {Ψ_mul : Conv2DNet 2 1} (hmul_pt : Ψ_mul.IsPointwise) :
    (mul6ParallelNet hmul_pt).depth = Ψ_mul.depth := by
  dsimp only [mul6ParallelNet]
  rw [Conv2DNet.depth_parallelPointwise, Conv2DNet.depth_parallelPointwise,
    Conv2DNet.depth_parallelPointwise, Conv2DNet.depth_prepend1x1]

private lemma paramCount_mul6ParallelNet_le {Ψ_mul : Conv2DNet 2 1}
    (hmul_pt : Ψ_mul.IsPointwise) {C_mul : ℕ} (hmul_param : Ψ_mul.paramCount ≤ C_mul) :
    let B₁ := 13 * C_mul
    let B₂ := (26 + 2 * B₁ + 2) * (2 * B₁)
    let B₃ := (74 + 2 * B₂ + 2) * (2 * B₂)
    (mul6ParallelNet hmul_pt).paramCount ≤ (100 + B₃ + B₂ + 2) * (B₃ + B₂) := by
  intro B₁ B₂ B₃
  have hΨk (c₁ c₂ : Fin 12) :
      (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)).paramCount ≤ B₁ := by
    have h1 := Conv2DNet.paramCount_prepend1x1_le hmul_pt (pairSelectLayer c₁ c₂)
    dsimp only [B₁]
    nlinarith
  have hpair (a₁ b₁ a₂ b₂ : Fin 12) (hd) :
      (Conv2DNet.parallelPointwise
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer a₁ b₁))
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer a₂ b₂)) hd).paramCount ≤
        B₂ := by
    have h1 := Conv2DNet.paramCount_parallelPointwise_le
      (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer a₁ b₁))
      (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer a₂ b₂)) hd
    have ha := hΨk a₁ b₁
    have hb := hΨk a₂ b₂
    dsimp only [B₂]
    nlinarith
  have hd (c₁ c₂ : Fin 12) :
      (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)).depth = Ψ_mul.depth :=
    Conv2DNet.depth_prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)
  dsimp only [mul6ParallelNet]
  have hd01 :
      (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 0 6)).depth =
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 1 7)).depth :=
    (hd 0 6).trans (hd 1 7).symm
  have hd23 :
      (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 2 8)).depth =
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 3 9)).depth :=
    (hd 2 8).trans (hd 3 9).symm
  have hd45 :
      (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 4 10)).depth =
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 5 11)).depth :=
    (hd 4 10).trans (hd 5 11).symm
  have h01 := hpair 0 6 1 7 hd01
  have h23 := hpair 2 8 3 9 hd23
  have h45 := hpair 4 10 5 11 hd45
  have hpt01 := Conv2DNet.isPointwise_parallelPointwise
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 0 6))
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 1 7)) hd01
  have hpt23 := Conv2DNet.isPointwise_parallelPointwise
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 2 8))
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 3 9)) hd23
  have hpt45 := Conv2DNet.isPointwise_parallelPointwise
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 4 10))
    (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 5 11)) hd45
  have hd0123 :
      (Conv2DNet.parallelPointwise
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 0 6))
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 1 7)) hd01).depth =
      (Conv2DNet.parallelPointwise
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 2 8))
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 3 9)) hd23).depth :=
    ((Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 0 6)).trans
      ((Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 2 8)).symm
  have h1 := Conv2DNet.paramCount_parallelPointwise_le hpt01 hpt23 hd0123
  have h0123 :
      (Conv2DNet.parallelPointwise hpt01 hpt23 hd0123).paramCount ≤ B₃ := by
    dsimp only [B₃]
    nlinarith
  have hdall :
      (Conv2DNet.parallelPointwise hpt01 hpt23 hd0123).depth =
      (Conv2DNet.parallelPointwise
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 4 10))
        (Conv2DNet.isPointwise_prepend1x1 hmul_pt (pairSelectLayer 5 11)) hd45).depth :=
    ((Conv2DNet.depth_parallelPointwise _ _ _).trans
      ((Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 0 6))).trans
      ((Conv2DNet.depth_parallelPointwise _ _ _).trans (hd 4 10)).symm
  have hall := Conv2DNet.paramCount_parallelPointwise_le
    (Conv2DNet.isPointwise_parallelPointwise hpt01 hpt23 hd0123) hpt45 hdall
  nlinarith

private noncomputable def bilinearStiffnessNet {Ψ_mul : Conv2DNet 2 1}
    (hmul_pt : Ψ_mul.IsPointwise) : Conv2DNet 7 1 :=
  let hsum_pt : (Conv2DNet.linear stiffnessSumLayer).IsPointwise :=
    (Conv2DNet.isPointwise_linear stiffnessSumLayer).mpr ⟨rfl, rfl, rfl, rfl⟩
  let h1x1_pt :
      (Conv2DNet.compPointwise hsum_pt
        (Conv2DNet.isPointwise_prepend1x1 (isPointwise_mul6ParallelNet hmul_pt)
          stiffnessDupLayer)).IsPointwise :=
    Conv2DNet.isPointwise_compPointwise hsum_pt
      (Conv2DNet.isPointwise_prepend1x1 (isPointwise_mul6ParallelNet hmul_pt) stiffnessDupLayer)
  prepend3x3 h1x1_pt stiffnessGatherLayer

private lemma isHead3x3BodyPointwise_prepend3x3 {cIn cMid cOut : ℕ}
    {Ψ : Conv2DNet cMid cOut} (h : Ψ.IsPointwise) (L : Conv2DLayer cIn cMid 3 3 1 1) :
    (prepend3x3 h L).IsHead3x3BodyPointwise := by
  cases Ψ with
  | linear _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ => exact ⟨rfl, rfl, rfl, rfl, h.2.2.2.2⟩

private lemma depth_prepend3x3 {cIn cMid cOut : ℕ}
    {Ψ : Conv2DNet cMid cOut} (h : Ψ.IsPointwise) (L : Conv2DLayer cIn cMid 3 3 1 1) :
    (prepend3x3 h L).depth = Ψ.depth := by
  cases Ψ <;> simp [prepend3x3]

/-- **Bilinear Stencil CNN Approximation (`[JMLR:v24:23-0421, Theorem 18]`)**:
for any activation `τ` satisfying `SatisfiesActivationAssump τ`, there exists `C_stiff : ℕ`
(independent of `M, ε, n`) such that for all `M, ε > 0` and `n : ℕ`, there exists
`Ψ : Conv2DNet 7 1` with `Ψ.paramCount ≤ C_stiff` approximating `bilinearStiffnessOp` within `ε`
in `supNorm` on `[-M, M]^{7 × n × n}`. -/
theorem exists_cnn_approx_bilinearStiffness {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_stiff : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n : ℕ),
      ∃ Ψ : Conv2DNet 7 1,
        Ψ.paramCount ≤ C_stiff ∧
        Ψ.IsHead3x3BodyPointwise ∧
        Ψ.depth = 2 ∧
        ∀ w : GridTensor 7 n n, w.inBox M →
          (Ψ.realize τ w - bilinearStiffnessOp w).supNorm ≤ ε := by
  obtain ⟨C_mul, hmul⟩ := exists_cnn_approx_mul hτ
  let B₁ : ℕ := 13 * C_mul
  let B₂ : ℕ := (26 + 2 * B₁ + 2) * (2 * B₁)
  let B₃ : ℕ := (74 + 2 * B₂ + 2) * (2 * B₂)
  let B₄ : ℕ := (100 + B₃ + B₂ + 2) * (B₃ + B₂)
  let B₅ : ℕ := 13 * B₄ + (12 + 13 * B₄ + 1) * 7
  refine ⟨72 * B₅, fun M ε hM hε n ↦ ?_⟩
  obtain ⟨Ψ_mul, hmul_param, hmul_pt, hmul_depth, hmul_approx⟩ :=
    hmul (4 * M) (ε / 3) (by positivity) (by positivity) n n
  refine ⟨bilinearStiffnessNet hmul_pt, ?_, isHead3x3BodyPointwise_prepend3x3 _ _, ?_,
    fun w hw ↦ ?_⟩
  · have hall_p : (mul6ParallelNet hmul_pt).paramCount ≤ B₄ :=
      paramCount_mul6ParallelNet_le hmul_pt hmul_param
    have hsum_pt : (Conv2DNet.linear stiffnessSumLayer).IsPointwise :=
      (Conv2DNet.isPointwise_linear stiffnessSumLayer).mpr ⟨rfl, rfl, rfl, rfl⟩
    have h1 := Conv2DNet.paramCount_compPointwise_le hsum_pt
      (Conv2DNet.isPointwise_prepend1x1 (isPointwise_mul6ParallelNet hmul_pt) stiffnessDupLayer)
    have h2 :
        (Conv2DNet.prepend1x1 (isPointwise_mul6ParallelNet hmul_pt) stiffnessDupLayer).paramCount ≤
          13 * B₄ :=
      (Conv2DNet.paramCount_prepend1x1_le
        (isPointwise_mul6ParallelNet hmul_pt) stiffnessDupLayer).trans (by nlinarith)
    have h3 : (Conv2DNet.linear stiffnessSumLayer).paramCount = 7 := by
      simp only [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq]
    have h1x1 :
        (Conv2DNet.compPointwise hsum_pt
          (Conv2DNet.isPointwise_prepend1x1 (isPointwise_mul6ParallelNet hmul_pt)
            stiffnessDupLayer)).paramCount ≤ B₅ := by
      dsimp only [B₅]
      nlinarith
    exact (paramCount_prepend3x3_le _ stiffnessGatherLayer).trans (by nlinarith)
  · dsimp only [bilinearStiffnessNet]
    rw [depth_prepend3x3, Conv2DNet.depth_compPointwise, Conv2DNet.depth_prepend1x1,
      depth_mul6ParallelNet, Conv2DNet.depth_linear, hmul_depth]
  · have hΨ_eval : (bilinearStiffnessNet hmul_pt).realize τ w =
        stiffnessSumLayer.eval (hOut := n) (wOut := n)
          ((mul6ParallelNet hmul_pt).realize τ
            (stiffnessDupLayer.eval (hOut := n) (wOut := n)
              (stiffnessGatherLayer.eval (hOut := n) (wOut := n) w))) := by
      dsimp only [bilinearStiffnessNet]
      rw [realize_prepend3x3, Conv2DNet.realize_compPointwise, Conv2DNet.realize_prepend1x1]
      rfl
    rw [hΨ_eval, GridTensor.supNorm_sub_le_iff hε.le]
    intro c i j
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    set z := stiffnessGatherLayer.eval (hOut := n) (wOut := n) w
    have hz_box : z.inBox (4 * M) := inBox_stiffnessGatherLayer hM.le hw
    rw [eval_stiffnessDupLayer z]
    simp only [mul6ParallelNet, Conv2DNet.realize_parallelPointwise,
      stiffnessSumLayer, Conv2DLayer.eval_1x1, zero_add]
    have hchan_out (c₁ c₂ : Fin 12) :
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer c₁ c₂)).realize τ z 0 i j =
          Ψ_mul.realize τ ((pairSelectLayer c₁ c₂).eval (hOut := n) (wOut := n) z) 0 i j := by
      rw [Conv2DNet.realize_prepend1x1]
    rw [Fin.sum_univ_six]
    change |(1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 0 6)).realize τ z 0 i j +
      (1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 1 7)).realize τ z 0 i j +
      (1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 2 8)).realize τ z 0 i j +
      (1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 3 9)).realize τ z 0 i j +
      (1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 4 10)).realize τ z 0 i j +
      (1 / 2 : ℝ) *
        (Conv2DNet.prepend1x1 hmul_pt (pairSelectLayer 5 11)).realize τ z 0 i j -
      bilinearStiffnessOp w 0 i j| ≤ ε
    rw [hchan_out 0 6, hchan_out 1 7, hchan_out 2 8, hchan_out 3 9, hchan_out 4 10, hchan_out 5 11]
    have hpair_err (c₁ c₂ : Fin 12) :
        |Ψ_mul.realize τ ((pairSelectLayer c₁ c₂).eval (hOut := n) (wOut := n) z) 0 i j -
          z c₁ i j * z c₂ i j| ≤ ε / 3 := by
      let u_ch : GridTensor 1 n n := fun _ p q ↦ z c₁ p q
      let v_ch : GridTensor 1 n n := fun _ p q ↦ z c₂ p q
      have hu_box : u_ch.inBox (4 * M) := fun _ p q ↦ hz_box c₁ p q
      have hv_box : v_ch.inBox (4 * M) := fun _ p q ↦ hz_box c₂ p q
      have hpair := eval_pairSelectLayer c₁ c₂ z
      have hLp_eq : (pairSelectLayer c₁ c₂).eval (hOut := n) (wOut := n) z = u_ch.concat v_ch := by
        ext ch p q
        obtain ⟨hp0, hp1⟩ := hpair p q
        fin_cases ch
        · exact hp0
        · exact hp1
      rw [hLp_eq]
      exact (GridTensor.supNorm_sub_le_iff (by positivity) _ _).mp
        (hmul_approx u_ch v_ch hu_box hv_box) 0 i j
    have e0 := hpair_err 0 6
    have e1 := hpair_err 1 7
    have e2 := hpair_err 2 8
    have e3 := hpair_err 3 9
    have e4 := hpair_err 4 10
    have e5 := hpair_err 5 11
    obtain ⟨hk, h6, h7, h8, h9, h10, h11⟩ := eval_stiffnessGatherLayer w i j
    have htarget : bilinearStiffnessOp w 0 i j =
        (1 / 2 : ℝ) * (z 0 i j * z 6 i j + z 1 i j * z 7 i j + z 2 i j * z 8 i j +
          z 3 i j * z 9 i j + z 4 i j * z 10 i j + z 5 i j * z 11 i j) := by
      have hk0 : z 0 i j = w 1 i j := hk 0
      have hk1 : z 1 i j = w 2 i j := hk 1
      have hk2 : z 2 i j = w 3 i j := hk 2
      have hk3 : z 3 i j = w 4 i j := hk 3
      have hk4 : z 4 i j = w 5 i j := hk 4
      have hk5 : z 5 i j = w 6 i j := hk 5
      rw [hk0, hk1, hk2, hk3, hk4, hk5]
      change bilinearStiffnessOp w 0 i j =
        (1 / 2 : ℝ) * (w 1 i j * stiffnessGatherLayer.eval w 6 i j +
          w 2 i j * stiffnessGatherLayer.eval w 7 i j +
          w 3 i j * stiffnessGatherLayer.eval w 8 i j +
          w 4 i j * stiffnessGatherLayer.eval w 9 i j +
          w 5 i j * stiffnessGatherLayer.eval w 10 i j +
          w 6 i j * stiffnessGatherLayer.eval w 11 i j)
      rw [h6, h7, h8, h9, h10, h11]
      rfl
    rw [htarget]
    set q0 := Ψ_mul.realize τ ((pairSelectLayer 0 6).eval (hOut := n) (wOut := n) z) 0 i j -
      z 0 i j * z 6 i j
    set q1 := Ψ_mul.realize τ ((pairSelectLayer 1 7).eval (hOut := n) (wOut := n) z) 0 i j -
      z 1 i j * z 7 i j
    set q2 := Ψ_mul.realize τ ((pairSelectLayer 2 8).eval (hOut := n) (wOut := n) z) 0 i j -
      z 2 i j * z 8 i j
    set q3 := Ψ_mul.realize τ ((pairSelectLayer 3 9).eval (hOut := n) (wOut := n) z) 0 i j -
      z 3 i j * z 9 i j
    set q4 := Ψ_mul.realize τ ((pairSelectLayer 4 10).eval (hOut := n) (wOut := n) z) 0 i j -
      z 4 i j * z 10 i j
    set q5 := Ψ_mul.realize τ ((pairSelectLayer 5 11).eval (hOut := n) (wOut := n) z) 0 i j -
      z 5 i j * z 11 i j
    have hrew :
        (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 0 6).eval (hOut := n) (wOut := n) z) 0 i j +
          (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 1 7).eval (hOut := n) (wOut := n) z) 0 i j +
          (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 2 8).eval (hOut := n) (wOut := n) z) 0 i j +
          (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 3 9).eval (hOut := n) (wOut := n) z) 0 i j +
          (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 4 10).eval (hOut := n) (wOut := n) z) 0 i j +
          (1 / 2 : ℝ) *
            Ψ_mul.realize τ ((pairSelectLayer 5 11).eval (hOut := n) (wOut := n) z) 0 i j -
          (1 / 2 : ℝ) * (z 0 i j * z 6 i j + z 1 i j * z 7 i j + z 2 i j * z 8 i j +
            z 3 i j * z 9 i j + z 4 i j * z 10 i j + z 5 i j * z 11 i j) =
        (1 / 2 : ℝ) * (q0 + q1 + q2 + q3 + q4 + q5) := by
      dsimp only [q0, q1, q2, q3, q4, q5]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le : |q0 + q1 + q2 + q3 + q4 + q5| ≤ 6 * (ε / 3) := by
      calc
        |q0 + q1 + q2 + q3 + q4 + q5| ≤ |q0 + q1 + q2 + q3 + q4| + |q5| := abs_add_le _ _
        _ ≤ |q0 + q1 + q2 + q3| + |q4| + |q5| := by gcongr; exact abs_add_le _ _
        _ ≤ |q0 + q1 + q2| + |q3| + |q4| + |q5| := by gcongr; exact abs_add_le _ _
        _ ≤ |q0 + q1| + |q2| + |q3| + |q4| + |q5| := by gcongr; exact abs_add_le _ _
        _ ≤ |q0| + |q1| + |q2| + |q3| + |q4| + |q5| := by gcongr; exact abs_add_le _ _
        _ ≤ 6 * (ε / 3) := by linarith
    linarith

end StiffnessAssembly

end Papers.arxiv_2504_05026
