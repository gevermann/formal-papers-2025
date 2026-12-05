module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20096.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization-Layer Kronecker Factors, Diagonal Catalog, and EMA Curvature

Formalization of Section 3.3 (`Chapter_3.tex`, lines 77–109) and Appendix A Proposition A.0.1
(`Appendix_A.tex`, lines 2–35) of `arXiv:2504.20096v1` (*Towards Practical Second-Order Optimizers
in Deep Learning: Insights from Fisher Information Analysis* by Damien Martins Gomes), under
standard Lean axioms.

## Main declarations

- **Normalization layer forward pass & backpropagation (`Appendix_A.tex`, lines 11–16)**:
  `normLayerOut`, `hasFDerivAt_normLayer_scale`, `hasFDerivAt_normLayer_shift`, and
  `hasFDerivAt_normLayer_input`.
- **Proposition 3.3.1 / Appendix A Proposition A.0.1 (`prop:proposition_normalization`)**:
  `normScaleKF`, `normShiftKF`, `normGradKF`, and `prop_normalization_layer_efim`.
- **Hadamard–Kronecker bridge, stochastic K-FAC identities & scaling counterexample
  (`Appendix_A.tex`, lines 17–35)**: `vecMulVec_mul_eq_hadamard`,
  `hadamard_eq_diagSubmatrix_kronecker`, `normShiftKF_hadamard_eq`,
  `normShiftKF_unit_kronecker_submatrix`, `normScale_expected_grad_outer_eq_card_smul_hadamard`,
  `normScale_expected_mean_grad_outer_eq_inv_card_smul_hadamard`,
  `normShift_expected_grad_outer_eq_card_smul_hadamard`, and
  `normLayer_appendix_kronecker_scaling_counterexample`.
- **Layer-wise diagonal KF catalog & EMA curvature (`Chapter_3.tex`, lines 88–109)**:
  `diagPart`, `fcActDiagKF`, `fcGradDiagKF`, `convActDiagKF`, `convGradDiagKF`,
  `otherLayerDiagKF`, `emaKF`, and `emaKFRollout`.
-/

public section

namespace Papers.arxiv_2504_20096

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder RealInnerProductSpace

/-! ### Section 1: Normalization Layer Forward Transformation & Backpropagation Gradients -/

/-- Affine channelwise scale-and-shift transformation `h_{i,x,c} = ν_c * h_{i-1,x,c} + β_c` of a
normalization layer across positions `x : T` and channels `c : C` (`Appendix_A.tex`, line 13). -/
def normLayerOut {T C : Type*} (ν β : C → ℝ) (h : T → C → ℝ) : T → C → ℝ :=
  fun x c ↦ ν c * h x c + β c

/-- Definitional unfolding of `normLayerOut`. -/
theorem normLayerOut_def {T C : Type*} (ν β : C → ℝ) (h : T → C → ℝ) :
    normLayerOut ν β h = fun x c ↦ ν c * h x c + β c := by rfl

/-- Entrywise evaluation of `normLayerOut` at position `x` and channel `c`. -/
@[simp] theorem normLayerOut_apply {T C : Type*} (ν β : C → ℝ) (h : T → C → ℝ) (x : T) (c : C) :
    normLayerOut ν β h x c = ν c * h x c + β c := by rfl

private noncomputable def normScaleCLM {T C : Type*} [Fintype T] [Fintype C] (h : T → C → ℝ) :
    EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ (T × C) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν ↦ WithLp.toLp 2 fun xc : T × C ↦ ν.ofLp xc.2 * h xc.1 xc.2
      map_add' := fun u v ↦ by ext ⟨x, c⟩; simp [add_mul]
      map_smul' := fun r u ↦ by ext ⟨x, c⟩; simp [mul_assoc] }

private noncomputable def normShiftCLM (T C : Type*) [Fintype T] [Fintype C] :
    EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ (T × C) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β ↦ WithLp.toLp 2 fun xc : T × C ↦ β.ofLp xc.2
      map_add' := fun u v ↦ by ext ⟨x, c⟩; simp
      map_smul' := fun r u ↦ by ext ⟨x, c⟩; simp }

private noncomputable def normInputCLM {T C : Type*} [Fintype T] [Fintype C] (ν : C → ℝ) :
    EuclideanSpace ℝ (T × C) →L[ℝ] EuclideanSpace ℝ (T × C) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ WithLp.toLp 2 fun xc : T × C ↦ ν xc.2 * h.ofLp xc
      map_add' := fun u v ↦ by ext ⟨x, c⟩; simp [mul_add]
      map_smul' := fun r u ↦ by ext ⟨x, c⟩; simp [mul_left_comm] }

/-- Backpropagation Fréchet derivative with respect to the scale vector `ν`, recovering
`∇_ν L = ∑_{x ∈ T} h_x ⊙ s_x` (`Appendix_A.tex`, line 15). -/
theorem hasFDerivAt_normLayer_scale {T C : Type*} [Fintype T] [Fintype C]
    {L : EuclideanSpace ℝ (T × C) → ℝ} (ν β : C → ℝ) (h s : T → C → ℝ)
    (hL : HasFDerivAt L (innerSL ℝ (WithLp.toLp 2 fun xc : T × C ↦ s xc.1 xc.2))
      (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β h xc.1 xc.2)) :
    HasFDerivAt
      (fun ν' : EuclideanSpace ℝ C ↦
        L (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν'.ofLp β h xc.1 xc.2))
      (innerSL ℝ (WithLp.toLp 2 fun c : C ↦ ∑ x : T, h x c * s x c)) (WithLp.toLp 2 ν) := by
  have hAff : (fun ν' : EuclideanSpace ℝ C ↦
      WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν'.ofLp β h xc.1 xc.2) =
      fun ν' ↦ normScaleCLM h ν' + WithLp.toLp 2 fun xc : T × C ↦ β xc.2 := by
    ext ν' ⟨x, c⟩; simp [normLayerOut, normScaleCLM]
  have hInner : HasFDerivAt
      (fun ν' : EuclideanSpace ℝ C ↦
        WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν'.ofLp β h xc.1 xc.2)
      (normScaleCLM h) (WithLp.toLp 2 ν) := by
    rw [hAff]; exact (normScaleCLM h).hasFDerivAt.add_const _
  refine (hL.comp (WithLp.toLp 2 ν) hInner).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, normScaleCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Backpropagation Fréchet derivative with respect to the shift vector `β`, recovering
`∇_β L = ∑_{x ∈ T} s_x` (`Appendix_A.tex`, line 15). -/
theorem hasFDerivAt_normLayer_shift {T C : Type*} [Fintype T] [Fintype C]
    {L : EuclideanSpace ℝ (T × C) → ℝ} (ν β : C → ℝ) (h s : T → C → ℝ)
    (hL : HasFDerivAt L (innerSL ℝ (WithLp.toLp 2 fun xc : T × C ↦ s xc.1 xc.2))
      (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β h xc.1 xc.2)) :
    HasFDerivAt
      (fun β' : EuclideanSpace ℝ C ↦
        L (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β'.ofLp h xc.1 xc.2))
      (innerSL ℝ (WithLp.toLp 2 fun c : C ↦ ∑ x : T, s x c)) (WithLp.toLp 2 β) := by
  have hAff : (fun β' : EuclideanSpace ℝ C ↦
      WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β'.ofLp h xc.1 xc.2) =
      fun β' ↦ (WithLp.toLp 2 fun xc : T × C ↦ ν xc.2 * h xc.1 xc.2) + normShiftCLM T C β' := by
    ext β' ⟨x, c⟩; simp [normLayerOut, normShiftCLM]
  have hInner : HasFDerivAt
      (fun β' : EuclideanSpace ℝ C ↦
        WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β'.ofLp h xc.1 xc.2)
      (normShiftCLM T C) (WithLp.toLp 2 β) := by
    rw [hAff]; exact (normShiftCLM T C).hasFDerivAt.const_add _
  refine (hL.comp (WithLp.toLp 2 β) hInner).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, normShiftCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]

/-- Backpropagation Fréchet derivative with respect to the pre-scale normalized activations `h`,
recovering `(∇_h L)_{x,c} = ν_c * s_{x,c}`. -/
theorem hasFDerivAt_normLayer_input {T C : Type*} [Fintype T] [Fintype C]
    {L : EuclideanSpace ℝ (T × C) → ℝ} (ν β : C → ℝ) (h s : T → C → ℝ)
    (hL : HasFDerivAt L (innerSL ℝ (WithLp.toLp 2 fun xc : T × C ↦ s xc.1 xc.2))
      (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β h xc.1 xc.2)) :
    HasFDerivAt
      (fun h' : EuclideanSpace ℝ (T × C) ↦
        L (WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β (fun x c ↦ h'.ofLp (x, c)) xc.1 xc.2))
      (innerSL ℝ (WithLp.toLp 2 fun xc : T × C ↦ ν xc.2 * s xc.1 xc.2))
      (WithLp.toLp 2 fun xc : T × C ↦ h xc.1 xc.2) := by
  have hAff : (fun h' : EuclideanSpace ℝ (T × C) ↦
      WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β (fun x c ↦ h'.ofLp (x, c)) xc.1 xc.2) =
      fun h' ↦ normInputCLM ν h' + WithLp.toLp 2 fun xc : T × C ↦ β xc.2 := by
    ext h' ⟨x, c⟩; simp [normLayerOut, normInputCLM]
  have hInner : HasFDerivAt
      (fun h' : EuclideanSpace ℝ (T × C) ↦
        WithLp.toLp 2 fun xc : T × C ↦ normLayerOut ν β (fun x c ↦ h'.ofLp (x, c)) xc.1 xc.2)
      (normInputCLM ν) (WithLp.toLp 2 fun xc : T × C ↦ h xc.1 xc.2) := by
    rw [hAff]; exact (normInputCLM ν).hasFDerivAt.add_const _
  refine (hL.comp (WithLp.toLp 2 fun xc : T × C ↦ h xc.1 xc.2) hInner).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, normInputCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun ⟨x, c⟩ _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (ν c * v.ofLp (x, c)) * s x c = v.ofLp (x, c) * (ν c * s x c); ring

/-! ### Section 2: Proposition 3.3.1 — Empirical Kronecker Factors for Normalization Layers -/

private lemma posSemidef_vecMulVec_self' {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (v i * v j) * xj) =
      (x.sum fun i xi ↦ xi * v i) * (x.sum fun j xj ↦ xj * v j) := by
    simp_rw [Finsupp.sum_mul, Finsupp.mul_sum, star_trivial]
    exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by ring
  simp only [Matrix.vecMulVec_apply]; rw [hsq]; exact mul_self_nonneg _

/-- All-ones activation KF `H_{i-1}|_{β_i} = 1 1ᵀ` (`Chapter_3.tex`, Proposition 3.3.1). -/
def normShiftKF (C : Type*) : Matrix C C ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `normShiftKF`. -/
theorem normShiftKF_def (C : Type*) : normShiftKF C = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Rank-one outer-product representation `normShiftKF C = 1 1ᵀ`. -/
theorem normShiftKF_eq_vecMulVec (C : Type*) :
    normShiftKF C = Matrix.vecMulVec (fun _ : C ↦ (1 : ℝ)) (fun _ : C ↦ 1) := by
  ext c c'; simp [normShiftKF, Matrix.vecMulVec_apply]

/-- Entrywise evaluation of `normShiftKF`. -/
@[simp] theorem normShiftKF_apply (C : Type*) (c c' : C) : normShiftKF C c c' = 1 := by rfl

/-- `normShiftKF` is symmetric. -/
theorem isSymm_normShiftKF (C : Type*) : (normShiftKF C).IsSymm := by ext c c'; rfl

/-- `normShiftKF` is positive semidefinite. -/
theorem posSemidef_normShiftKF (C : Type*) : (normShiftKF C).PosSemidef := by
  rw [normShiftKF_eq_vecMulVec]; exact posSemidef_vecMulVec_self' _

section NormEmpiricalKFs

variable {T C : Type*} [Fintype T]

/-- Empirical activation KF `H_{i-1}|_{ν_i} = |T_i|⁻¹ • ∑_x h_x h_xᵀ` (`Chapter_3.tex`). -/
noncomputable def normScaleKF (h : T → C → ℝ) : Matrix C C ℝ := empiricalSecondMoment h

/-- Definitional unfolding of `normScaleKF`. -/
theorem normScaleKF_def (h : T → C → ℝ) : normScaleKF h = empiricalSecondMoment h := by rfl

/-- Outer-product sum formula for `normScaleKF`. -/
theorem normScaleKF_eq_sum (h : T → C → ℝ) :
    normScaleKF h = (Fintype.card T : ℝ)⁻¹ • ∑ x : T, Matrix.vecMulVec (h x) (h x) :=
  empiricalSecondMoment_def h

/-- Entrywise evaluation of `normScaleKF`. -/
@[simp] theorem normScaleKF_apply (h : T → C → ℝ) (c c' : C) :
    normScaleKF h c c' = (Fintype.card T : ℝ)⁻¹ * ∑ x : T, h x c * h x c' :=
  empiricalSecondMoment_apply h c c'

/-- Diagonal entry formula for `normScaleKF`. -/
theorem normScaleKF_diag_apply (h : T → C → ℝ) (c : C) :
    normScaleKF h c c = (Fintype.card T : ℝ)⁻¹ * ∑ x : T, (h x c) ^ 2 :=
  empiricalSecondMoment_diag_apply h c

/-- `normScaleKF` is symmetric. -/
theorem isSymm_normScaleKF (h : T → C → ℝ) : (normScaleKF h).IsSymm :=
  isSymm_empiricalSecondMoment h

/-- `normScaleKF` is positive semidefinite. -/
theorem posSemidef_normScaleKF (h : T → C → ℝ) : (normScaleKF h).PosSemidef :=
  posSemidef_empiricalSecondMoment h

/-- Empirical gradient KF `S_i = |T_i|⁻¹ • ∑_x s_x s_xᵀ` (`Chapter_3.tex`, Proposition 3.3.1). -/
noncomputable def normGradKF (s : T → C → ℝ) : Matrix C C ℝ := empiricalSecondMoment s

/-- Definitional unfolding of `normGradKF`. -/
theorem normGradKF_def (s : T → C → ℝ) : normGradKF s = empiricalSecondMoment s := by rfl

/-- Outer-product sum formula for `normGradKF`. -/
theorem normGradKF_eq_sum (s : T → C → ℝ) :
    normGradKF s = (Fintype.card T : ℝ)⁻¹ • ∑ x : T, Matrix.vecMulVec (s x) (s x) :=
  empiricalSecondMoment_def s

/-- Entrywise evaluation of `normGradKF`. -/
@[simp] theorem normGradKF_apply (s : T → C → ℝ) (c c' : C) :
    normGradKF s c c' = (Fintype.card T : ℝ)⁻¹ * ∑ x : T, s x c * s x c' :=
  empiricalSecondMoment_apply s c c'

/-- Diagonal entry formula for `normGradKF`. -/
theorem normGradKF_diag_apply (s : T → C → ℝ) (c : C) :
    normGradKF s c c = (Fintype.card T : ℝ)⁻¹ * ∑ x : T, (s x c) ^ 2 :=
  empiricalSecondMoment_diag_apply s c

/-- `normGradKF` is symmetric. -/
theorem isSymm_normGradKF (s : T → C → ℝ) : (normGradKF s).IsSymm :=
  isSymm_empiricalSecondMoment s

/-- `normGradKF` is positive semidefinite. -/
theorem posSemidef_normGradKF (s : T → C → ℝ) : (normGradKF s).PosSemidef :=
  posSemidef_empiricalSecondMoment s

/-- **Proposition 3.3.1 / Proposition A.0.1** (`prop:proposition_normalization`): structural
summary of the empirical normalization-layer Kronecker factors
`(normScaleKF h, normShiftKF C, normGradKF s)`. -/
theorem prop_normalization_layer_efim (h s : T → C → ℝ) :
    normScaleKF h = (Fintype.card T : ℝ)⁻¹ • ∑ x : T, Matrix.vecMulVec (h x) (h x) ∧
      normShiftKF C = Matrix.vecMulVec (fun _ : C ↦ (1 : ℝ)) (fun _ : C ↦ 1) ∧
      normGradKF s = (Fintype.card T : ℝ)⁻¹ • ∑ x : T, Matrix.vecMulVec (s x) (s x) ∧
      (normScaleKF h).PosSemidef ∧ (normShiftKF C).PosSemidef ∧ (normGradKF s).PosSemidef :=
  ⟨normScaleKF_eq_sum h, normShiftKF_eq_vecMulVec C, normGradKF_eq_sum s,
    posSemidef_normScaleKF h, posSemidef_normShiftKF C, posSemidef_normGradKF s⟩

end NormEmpiricalKFs

/-! ### Section 3: Appendix A Hadamard–Kronecker Bridge & Scaling Counterexample -/

/-- Hadamard factorization `(u ⊙ v)(u ⊙ v)ᵀ = (u uᵀ) ⊙ (v vᵀ)` (`Appendix_A.tex`, L19–21). -/
theorem vecMulVec_mul_eq_hadamard {C : Type*} (u v : C → ℝ) :
    Matrix.vecMulVec (fun c ↦ u c * v c) (fun c ↦ u c * v c) =
      Matrix.vecMulVec u u ⊙ Matrix.vecMulVec v v := by
  ext c c'; simp only [Matrix.vecMulVec_apply, Matrix.hadamard_apply]; ring

/-- The `C × C` Hadamard product `A ⊙ B` is the diagonal-channel principal submatrix of `A ⊗ₖ B`
along `c ↦ (c, c)`. -/
theorem hadamard_eq_diagSubmatrix_kronecker {C : Type*} (A B : Matrix C C ℝ) :
    A ⊙ B = (A ⊗ₖ B).submatrix (fun c ↦ (c, c)) (fun c ↦ (c, c)) := by
  ext c c'; simp [Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- Hadamard identity `normShiftKF C ⊙ S = (1 1ᵀ) ⊙ S = S` for the shift curvature block. -/
@[simp] theorem normShiftKF_hadamard_eq {C : Type*} (S : Matrix C C ℝ) :
    normShiftKF C ⊙ S = S := by ext c c'; simp

/-- Scalar-unit Kronecker representation `1_{1×1} ⊗ₖ S` restricted along `c ↦ ((), c)` recovers
`S`, clarifying the bias-term Kronecker notation in `Appendix_A.tex`, line 30. -/
theorem normShiftKF_unit_kronecker_submatrix {C : Type*} (S : Matrix C C ℝ) :
    ((Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) ⊗ₖ S).submatrix (fun c ↦ ((), c)) (fun c ↦ ((), c)) =
      S := by ext c c'; simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- Exact stochastic K-FAC expectation identity for the scale gradient `∇_ν L = ∑_x h_x ⊙ s_x`:
under spatially uncorrelated cross-terms, position-wise activation–gradient independence, and
stationary second moments `H_bar, S_bar`, the expected outer product equals
`(card T) • (H_bar ⊙ S_bar)`. -/
theorem normScale_expected_grad_outer_eq_card_smul_hadamard {Ω T C : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Fintype T]
    (h s : Ω → T → C → ℝ) (H_bar S_bar : Matrix C C ℝ)
    (hIndep : ∀ x : T,
      IndepFun (fun ω ↦ Matrix.vecMulVec (h ω x) (h ω x))
        (fun ω ↦ Matrix.vecMulVec (s ω x) (s ω x)) μ)
    (hIntH : ∀ x : T, ∀ c c' : C, Integrable (fun ω ↦ h ω x c * h ω x c') μ)
    (hIntS : ∀ x : T, ∀ c c' : C, Integrable (fun ω ↦ s ω x c * s ω x c') μ)
    (hIntCross : ∀ x x' : T, x ≠ x' → ∀ c c' : C,
      Integrable (fun ω ↦ (h ω x c * s ω x c) * (h ω x' c' * s ω x' c')) μ)
    (hUncorr : ∀ x x' : T, x ≠ x' → ∀ c c' : C,
      ∫ ω, (h ω x c * s ω x c) * (h ω x' c' * s ω x' c') ∂μ = 0)
    (hStatH : ∀ x : T, ∀ c c' : C, ∫ ω, h ω x c * h ω x c' ∂μ = H_bar c c')
    (hStatS : ∀ x : T, ∀ c c' : C, ∫ ω, s ω x c * s ω x c' ∂μ = S_bar c c') :
    (∀ c c' : C,
      Integrable (fun ω ↦ (∑ x : T, h ω x c * s ω x c) * (∑ x' : T, h ω x' c' * s ω x' c')) μ) ∧
      Matrix.of (fun c c' : C ↦
        ∫ ω, (∑ x : T, h ω x c * s ω x c) * (∑ x' : T, h ω x' c' * s ω x' c') ∂μ) =
        (Fintype.card T : ℝ) • (H_bar ⊙ S_bar) := by
  classical
  have hPairInt : ∀ x x' : T, ∀ c c' : C,
      Integrable (fun ω ↦ (h ω x c * s ω x c) * (h ω x' c' * s ω x' c')) μ := by
    intro x x' c c'; by_cases hxx : x = x'
    · subst hxx
      have hK :=
        (kfac_indep_kronecker_expectation (hIndep x) (hIntH x) (hIntS x)).1 (c, c) (c', c')
      refine hK.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; ring
    · exact hIntCross x x' hxx c c'
  have hExpand : ∀ (c c' : C) (ω : Ω),
      (∑ x : T, h ω x c * s ω x c) * (∑ x' : T, h ω x' c' * s ω x' c') =
        ∑ x : T, ∑ x' : T, (h ω x c * s ω x c) * (h ω x' c' * s ω x' c') := by
    intro _ _ _; rw [Finset.sum_mul_sum]
  refine ⟨fun c c' ↦ ?_, ?_⟩
  · simp_rw [hExpand c c']
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun x' _ ↦ hPairInt x x' c c'
  · ext c c'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul,
      hExpand c c']
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun x' _ ↦ hPairInt x x' c c']
    have hDiag : ∀ x : T,
        ∫ ω, ∑ x' : T, (h ω x c * s ω x c) * (h ω x' c' * s ω x' c') ∂μ =
          H_bar c c' * S_bar c c' := by
      intro x
      rw [integral_finsetSum _ fun x' _ ↦ hPairInt x x' c c', Finset.sum_eq_single x]
      · have hK := congr_fun (congr_fun
            (kfac_indep_kronecker_expectation (hIndep x) (hIntH x) (hIntS x)).2 (c, c)) (c', c')
        simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply] at hK
        have hEq : (fun ω ↦ (h ω x c * s ω x c) * (h ω x c' * s ω x c')) =
            fun ω ↦ (h ω x c * h ω x c') * (s ω x c * s ω x c') := by ext ω; ring
        rw [hEq, hK, hStatH x c c', hStatS x c c']
      · intro x' _ hne; exact hUncorr x x' hne.symm c c'
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [hDiag]; simp [Finset.sum_const, nsmul_eq_mul]

/-- Normalized mean-loss counterpart of `normScale_expected_grad_outer_eq_card_smul_hadamard`:
for `(card T)⁻¹ • ∑_x (h_x ⊙ s_x)` with `[Nonempty T]`, the expected outer product equals
`(card T)⁻¹ • (H_bar ⊙ S_bar)`. -/
theorem normScale_expected_mean_grad_outer_eq_inv_card_smul_hadamard {Ω T C : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Fintype T] [Nonempty T]
    (h s : Ω → T → C → ℝ) (H_bar S_bar : Matrix C C ℝ)
    (hIndep : ∀ x : T,
      IndepFun (fun ω ↦ Matrix.vecMulVec (h ω x) (h ω x))
        (fun ω ↦ Matrix.vecMulVec (s ω x) (s ω x)) μ)
    (hIntH : ∀ x : T, ∀ c c' : C, Integrable (fun ω ↦ h ω x c * h ω x c') μ)
    (hIntS : ∀ x : T, ∀ c c' : C, Integrable (fun ω ↦ s ω x c * s ω x c') μ)
    (hIntCross : ∀ x x' : T, x ≠ x' → ∀ c c' : C,
      Integrable (fun ω ↦ (h ω x c * s ω x c) * (h ω x' c' * s ω x' c')) μ)
    (hUncorr : ∀ x x' : T, x ≠ x' → ∀ c c' : C,
      ∫ ω, (h ω x c * s ω x c) * (h ω x' c' * s ω x' c') ∂μ = 0)
    (hStatH : ∀ x : T, ∀ c c' : C, ∫ ω, h ω x c * h ω x c' ∂μ = H_bar c c')
    (hStatS : ∀ x : T, ∀ c c' : C, ∫ ω, s ω x c * s ω x c' ∂μ = S_bar c c') :
    Matrix.of (fun c c' : C ↦
      ∫ ω, ((Fintype.card T : ℝ)⁻¹ * ∑ x : T, h ω x c * s ω x c) *
        ((Fintype.card T : ℝ)⁻¹ * ∑ x' : T, h ω x' c' * s ω x' c') ∂μ) =
      (Fintype.card T : ℝ)⁻¹ • (H_bar ⊙ S_bar) := by
  have hMain := (normScale_expected_grad_outer_eq_card_smul_hadamard h s H_bar S_bar
    hIndep hIntH hIntS hIntCross hUncorr hStatH hStatS).2
  have hCard : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext c c'; have hEntry := congr_fun (congr_fun hMain c) c'
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul] at hEntry ⊢
  have hPull : (fun ω ↦ ((Fintype.card T : ℝ)⁻¹ * ∑ x : T, h ω x c * s ω x c) *
      ((Fintype.card T : ℝ)⁻¹ * ∑ x' : T, h ω x' c' * s ω x' c')) =
      fun ω ↦ ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) *
        ((∑ x : T, h ω x c * s ω x c) * (∑ x' : T, h ω x' c' * s ω x' c')) := by ext ω; ring
  rw [hPull, integral_const_mul, hEntry]; field_simp [hCard]

/-- Exact stochastic K-FAC expectation identity for the shift gradient `∇_β L = ∑_x s_x`:
under spatially uncorrelated sensitivities with stationary second moment `S_bar`, the expected
outer product equals `(card T) • (normShiftKF C ⊙ S_bar)`. -/
theorem normShift_expected_grad_outer_eq_card_smul_hadamard {Ω T C : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Fintype T]
    (s : Ω → T → C → ℝ) (S_bar : Matrix C C ℝ)
    (hIntS : ∀ x : T, ∀ c c' : C, Integrable (fun ω ↦ s ω x c * s ω x c') μ)
    (hIntCross : ∀ x x' : T, x ≠ x' → ∀ c c' : C, Integrable (fun ω ↦ s ω x c * s ω x' c') μ)
    (hUncorr : ∀ x x' : T, x ≠ x' → ∀ c c' : C, ∫ ω, s ω x c * s ω x' c' ∂μ = 0)
    (hStatS : ∀ x : T, ∀ c c' : C, ∫ ω, s ω x c * s ω x c' ∂μ = S_bar c c') :
    (∀ c c' : C, Integrable (fun ω ↦ (∑ x : T, s ω x c) * (∑ x' : T, s ω x' c')) μ) ∧
      Matrix.of (fun c c' : C ↦ ∫ ω, (∑ x : T, s ω x c) * (∑ x' : T, s ω x' c') ∂μ) =
        (Fintype.card T : ℝ) • (normShiftKF C ⊙ S_bar) := by
  classical
  have hPairInt : ∀ x x' : T, ∀ c c' : C, Integrable (fun ω ↦ s ω x c * s ω x' c') μ := by
    intro x x' c c'; by_cases hxx : x = x'
    · subst hxx; exact hIntS x c c'
    · exact hIntCross x x' hxx c c'
  have hExpand : ∀ (c c' : C) (ω : Ω),
      (∑ x : T, s ω x c) * (∑ x' : T, s ω x' c') = ∑ x : T, ∑ x' : T, s ω x c * s ω x' c' := by
    intro _ _ _; rw [Finset.sum_mul_sum]
  refine ⟨fun c c' ↦ ?_, ?_⟩
  · simp_rw [hExpand c c']
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun x' _ ↦ hPairInt x x' c c'
  · ext c c'
    simp only [Matrix.of_apply, Matrix.smul_apply, normShiftKF_hadamard_eq, smul_eq_mul,
      hExpand c c']
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun x' _ ↦ hPairInt x x' c c']
    have hDiag : ∀ x : T, ∫ ω, ∑ x' : T, s ω x c * s ω x' c' ∂μ = S_bar c c' := by
      intro x
      rw [integral_finsetSum _ fun x' _ ↦ hPairInt x x' c c', Finset.sum_eq_single x]
      · exact hStatS x c c'
      · intro x' _ hne; exact hUncorr x x' hne.symm c c'
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [hDiag]; simp [Finset.sum_const, nsmul_eq_mul]

private def rademacherSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

private def posSign (ω : Fin 2 × Fin 2) (x : Fin 2) : ℝ :=
  if x = 0 then rademacherSign ω.1 else rademacherSign ω.2

/-- **Counterexample to Appendix A lines 21–31** (`README.md#formalization-notes`): on a
`2`-channel, `2`-position
normalization layer (`C = Fin 2`, `T = Fin 2`) under a probability measure `μ` on `Fin 2 × Fin 2`
satisfying exact K-FAC independence (`IndepFun`), spatial uncorrelatedness, and constant-across-ω
empirical factors `H_bar, S_bar`: (1) `normScaleKF h ⊗ₖ normGradKF s` is `4 × 4` whereas the true
scale gradient covariance is `2 × 2`; and (2) even with `⊙` replacing `⊗`, both the per-sample sum
`∑_x (h_x h_xᵀ) ⊙ (s_x s_xᵀ)` and the exact expectations `E[∇_ν L (∇_ν L)ᵀ]`,
`E[∇_β L (∇_β L)ᵀ]` differ from `H_bar ⊙ S_bar` and `normShiftKF (Fin 2) ⊙ S_bar` by `|T| = 2`. -/
theorem normLayer_appendix_kronecker_scaling_counterexample :
    ∃ (μ : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure μ)
      (h_rv s_rv : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ) (H_bar S_bar : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x : Fin 2,
        IndepFun (fun ω ↦ Matrix.vecMulVec (h_rv ω x) (h_rv ω x))
          (fun ω ↦ Matrix.vecMulVec (s_rv ω x) (s_rv ω x)) μ) ∧
      (∀ x x' : Fin 2, x ≠ x' → ∀ c c' : Fin 2,
        ∫ ω, (h_rv ω x c * s_rv ω x c) * (h_rv ω x' c' * s_rv ω x' c') ∂μ = 0) ∧
      (∀ ω : Fin 2 × Fin 2, normScaleKF (h_rv ω) = H_bar ∧ normGradKF (s_rv ω) = S_bar) ∧
      (Fintype.card (Fin 2 × Fin 2) = 4 ∧ Fintype.card (Fin 2) = 2) ∧
      (∀ ω : Fin 2 × Fin 2,
        (∑ x : Fin 2,
          Matrix.vecMulVec (h_rv ω x) (h_rv ω x) ⊙ Matrix.vecMulVec (s_rv ω x) (s_rv ω x)) ≠
          normScaleKF (h_rv ω) ⊙ normGradKF (s_rv ω)) ∧
      Matrix.of (fun c c' : Fin 2 ↦
        ∫ ω, (∑ x : Fin 2, h_rv ω x c * s_rv ω x c) *
          (∑ x' : Fin 2, h_rv ω x' c' * s_rv ω x' c') ∂μ) ≠ H_bar ⊙ S_bar ∧
      Matrix.of (fun c c' : Fin 2 ↦
        ∫ ω, (∑ x : Fin 2, s_rv ω x c) * (∑ x' : Fin 2, s_rv ω x' c') ∂μ) ≠
        normShiftKF (Fin 2) ⊙ S_bar := by
  let μ : Measure (Fin 2 × Fin 2) := (4⁻¹ : ℝ≥0∞) • Measure.count
  have hProb : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  let hVec : Fin 2 → ℝ := ![1, 2]
  let sVec : Fin 2 → ℝ := ![1, 3]
  let h_rv : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ hVec
  let s_rv : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω x ↦ posSign ω x • sVec
  let H_bar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec hVec hVec
  let S_bar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec sVec sVec
  have hIntEval : ∀ f : Fin 2 × Fin 2 → ℝ,
      ∫ ω, f ω ∂μ = (4 : ℝ)⁻¹ * ∑ ω : Fin 2 × Fin 2, f ω := by
    intro f; rw [integral_fintype Integrable.of_finite]
    have hReal : ∀ ω : Fin 2 × Fin 2, μ.real {ω} = (4 : ℝ)⁻¹ := fun ω ↦ by
      simp [μ, Measure.real, Measure.count_singleton']
    simp_rw [hReal, smul_eq_mul, ← Finset.mul_sum]
  have hPosSignSq : ∀ (ω : Fin 2 × Fin 2) (x : Fin 2), posSign ω x * posSign ω x = 1 := by
    intro ⟨b₁, b₂⟩ x; fin_cases x <;> fin_cases b₁ <;> fin_cases b₂ <;>
      norm_num [posSign, rademacherSign]
  have hIndep : ∀ x : Fin 2,
      IndepFun (fun ω ↦ Matrix.vecMulVec (h_rv ω x) (h_rv ω x))
        (fun ω ↦ Matrix.vecMulVec (s_rv ω x) (s_rv ω x)) μ :=
    fun _ ↦ indepFun_const_left (Matrix.vecMulVec hVec hVec) _
  have hUncorr : ∀ x x' : Fin 2, x ≠ x' → ∀ c c' : Fin 2,
      ∫ ω, (h_rv ω x c * s_rv ω x c) * (h_rv ω x' c' * s_rv ω x' c') ∂μ = 0 := by
    intro x x' hne c c'; rw [hIntEval]
    fin_cases x <;> fin_cases x' <;>
      simp_all [h_rv, s_rv, posSign, rademacherSign, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hUncorrS : ∀ x x' : Fin 2, x ≠ x' → ∀ c c' : Fin 2,
      ∫ ω, s_rv ω x c * s_rv ω x' c' ∂μ = 0 := by
    intro x x' hne c c'; rw [hIntEval]
    fin_cases x <;> fin_cases x' <;>
      simp_all [s_rv, posSign, rademacherSign, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hSampleS : ∀ (ω : Fin 2 × Fin 2) (x c c' : Fin 2),
      s_rv ω x c * s_rv ω x c' = S_bar c c' := by
    intro ω x c c'; simp only [s_rv, Pi.smul_apply, smul_eq_mul, S_bar, Matrix.vecMulVec_apply]
    calc (posSign ω x * sVec c) * (posSign ω x * sVec c')
      = (posSign ω x * posSign ω x) * (sVec c * sVec c') := by ring
      _ = sVec c * sVec c' := by rw [hPosSignSq, one_mul]
  have hKF : ∀ ω : Fin 2 × Fin 2, normScaleKF (h_rv ω) = H_bar ∧ normGradKF (s_rv ω) = S_bar := by
    intro ω; refine ⟨?_, ?_⟩
    · ext c c'; simp [normScaleKF_apply, h_rv, H_bar, Matrix.vecMulVec_apply]
    · ext c c'; simp [normGradKF_apply, hSampleS]
  have hStatH : ∀ x c c' : Fin 2, ∫ ω, h_rv ω x c * h_rv ω x c' ∂μ = H_bar c c' :=
    fun _ _ _ ↦ by simp [h_rv, H_bar, Matrix.vecMulVec_apply]
  have hStatS : ∀ x c c' : Fin 2, ∫ ω, s_rv ω x c * s_rv ω x c' ∂μ = S_bar c c' :=
    fun _ _ _ ↦ by simp [hSampleS]
  refine ⟨μ, hProb, h_rv, s_rv, H_bar, S_bar, hIndep, hUncorr, hKF, ⟨by decide, by decide⟩,
    fun ω hEq ↦ ?_, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · rw [(hKF ω).1, (hKF ω).2] at hEq; have h00 := congr_fun (congr_fun hEq 0) 0
    simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, h_rv, hSampleS,
      H_bar, S_bar, hVec, sVec, Fin.sum_univ_two, Matrix.cons_val_zero] at h00
    norm_num at h00
  · have hExp := (normScale_expected_grad_outer_eq_card_smul_hadamard h_rv s_rv H_bar S_bar
      hIndep (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ _ ↦ Integrable.of_finite) hUncorr hStatH hStatS).2
    rw [hExp] at hEq; have h00 := congr_fun (congr_fun hEq 0) 0
    simp [H_bar, S_bar, hVec, sVec] at h00
  · have hExp := (normShift_expected_grad_outer_eq_card_smul_hadamard s_rv S_bar
      (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ _ _ ↦ Integrable.of_finite)
      hUncorrS hStatS).2
    rw [hExp] at hEq; have h00 := congr_fun (congr_fun hEq 0) 0; simp [S_bar, sVec] at h00

/-! ### Section 4: Layer-Wise Diagonal KF Catalog & Exponential Moving Average -/

section DiagPart

variable {n : Type*} [DecidableEq n]

/-- Main-diagonal projection `Diag(M)` retaining only the diagonal entries (`Chapter_3.tex`). -/
def diagPart (M : Matrix n n ℝ) : Matrix n n ℝ := Matrix.diagonal M.diag

/-- Definitional unfolding of `diagPart`. -/
theorem diagPart_def (M : Matrix n n ℝ) : diagPart M = Matrix.diagonal M.diag := by rfl

/-- Entrywise evaluation of `diagPart`. -/
@[simp] theorem diagPart_apply (M : Matrix n n ℝ) (i j : n) :
    diagPart M i j = if i = j then M i i else 0 := by simp [diagPart, Matrix.diagonal_apply]

/-- The diagonal vector of `diagPart M` equals `M.diag`. -/
@[simp] theorem diagPart_diag (M : Matrix n n ℝ) : (diagPart M).diag = M.diag := by
  simp [diagPart]

/-- Hadamard representation `diagPart M = M ⊙ 1`. -/
theorem diagPart_eq_hadamard_one (M : Matrix n n ℝ) : diagPart M = M ⊙ 1 := by
  rw [diagPart_def, Matrix.hadamard_one]

/-- `diagPart M` is symmetric for any matrix `M`. -/
theorem isSymm_diagPart (M : Matrix n n ℝ) : (diagPart M).IsSymm := Matrix.isSymm_diagonal M.diag

/-- `diagPart` preserves positive semidefiniteness. -/
theorem posSemidef_diagPart {M : Matrix n n ℝ} (hM : M.PosSemidef) : (diagPart M).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hM.diag_nonneg

/-- `diagPart` preserves positive definiteness. -/
theorem posDef_diagPart {M : Matrix n n ℝ} (hM : M.PosDef) : (diagPart M).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ ↦ hM.diag_pos

end DiagPart

/-- Diagonal activation KF `H_{D_{i-1}} = diag(h̄ h̄ᵀ)` for a fully connected layer. -/
def fcActDiagKF {p : Type*} [DecidableEq p] (hBar : p → ℝ) : Matrix p p ℝ :=
  diagPart (Matrix.vecMulVec hBar hBar)

/-- Definitional unfolding of `fcActDiagKF`. -/
theorem fcActDiagKF_def {p : Type*} [DecidableEq p] (hBar : p → ℝ) :
    fcActDiagKF hBar = diagPart (Matrix.vecMulVec hBar hBar) := by rfl

/-- Entrywise evaluation of `fcActDiagKF`. -/
@[simp] theorem fcActDiagKF_apply {p : Type*} [DecidableEq p] (hBar : p → ℝ) (i j : p) :
    fcActDiagKF hBar i j = if i = j then hBar i * hBar i else 0 := by
  simp [fcActDiagKF, Matrix.vecMulVec_apply]

/-- `fcActDiagKF` is positive semidefinite. -/
theorem posSemidef_fcActDiagKF {p : Type*} [DecidableEq p] (hBar : p → ℝ) :
    (fcActDiagKF hBar).PosSemidef := posSemidef_diagPart (posSemidef_vecMulVec_self' hBar)

/-- Diagonal gradient KF `S_{D_i} = diag(s sᵀ)` for a fully connected layer. -/
def fcGradDiagKF {m : Type*} [DecidableEq m] (s : m → ℝ) : Matrix m m ℝ :=
  diagPart (Matrix.vecMulVec s s)

/-- Definitional unfolding of `fcGradDiagKF`. -/
theorem fcGradDiagKF_def {m : Type*} [DecidableEq m] (s : m → ℝ) :
    fcGradDiagKF s = diagPart (Matrix.vecMulVec s s) := by rfl

/-- Entrywise evaluation of `fcGradDiagKF`. -/
@[simp] theorem fcGradDiagKF_apply {m : Type*} [DecidableEq m] (s : m → ℝ) (i j : m) :
    fcGradDiagKF s i j = if i = j then s i * s i else 0 := by
  simp [fcGradDiagKF, Matrix.vecMulVec_apply]

/-- `fcGradDiagKF` is positive semidefinite. -/
theorem posSemidef_fcGradDiagKF {m : Type*} [DecidableEq m] (s : m → ℝ) :
    (fcGradDiagKF s).PosSemidef := posSemidef_diagPart (posSemidef_vecMulVec_self' s)

/-- Diagonal activation KF `H_{D_{i-1}} = diag(⟦h̄_{i-1}⟧ ⟦h̄_{i-1}⟧ᵀ / |T|)` for a convolutional
layer with patch-expansion map `patchExpand : T → P_in → ℝ` (`Chapter_3.tex`, lines 95–97). -/
noncomputable def convActDiagKF {T P_in : Type*} [Fintype T] [DecidableEq P_in]
    (patchExpand : T → P_in → ℝ) : Matrix P_in P_in ℝ :=
  diagPart (empiricalSecondMoment patchExpand)

/-- Definitional unfolding of `convActDiagKF`. -/
theorem convActDiagKF_def {T P_in : Type*} [Fintype T] [DecidableEq P_in]
    (patchExpand : T → P_in → ℝ) :
    convActDiagKF patchExpand = diagPart (empiricalSecondMoment patchExpand) := by rfl

/-- Entrywise evaluation of `convActDiagKF`. -/
@[simp] theorem convActDiagKF_apply {T P_in : Type*} [Fintype T] [DecidableEq P_in]
    (patchExpand : T → P_in → ℝ) (p q : P_in) :
    convActDiagKF patchExpand p q = if p = q then
      (Fintype.card T : ℝ)⁻¹ * ∑ x : T, patchExpand x p * patchExpand x p else 0 := by
  simp [convActDiagKF]

/-- Unfolded patch-matrix Gram identity `convActDiagKF = diag(⟦h̄⟧ ⟦h̄⟧ᵀ / |T|)`. -/
theorem convActDiagKF_eq_patchMatrix_mul_transpose {T P_in : Type*} [Fintype T] [DecidableEq P_in]
    (patchExpand : T → P_in → ℝ) :
    let H_patch : Matrix P_in T ℝ := Matrix.of fun p x ↦ patchExpand x p
    convActDiagKF patchExpand = diagPart ((Fintype.card T : ℝ)⁻¹ • (H_patch * H_patchᵀ)) := by
  intro H_patch; ext p q; simp [convActDiagKF_apply, H_patch, Matrix.mul_apply]

/-- `convActDiagKF` is positive semidefinite. -/
theorem posSemidef_convActDiagKF {T P_in : Type*} [Fintype T] [DecidableEq P_in]
    (patchExpand : T → P_in → ℝ) : (convActDiagKF patchExpand).PosSemidef :=
  posSemidef_diagPart (posSemidef_empiricalSecondMoment patchExpand)

/-- Diagonal gradient KF `S_{D_i} = diag(s_i s_iᵀ / |T|)` for a convolutional layer. -/
noncomputable def convGradDiagKF {T C_out : Type*} [Fintype T] [DecidableEq C_out]
    (s : T → C_out → ℝ) : Matrix C_out C_out ℝ :=
  diagPart (empiricalSecondMoment s)

/-- Definitional unfolding of `convGradDiagKF`. -/
theorem convGradDiagKF_def {T C_out : Type*} [Fintype T] [DecidableEq C_out]
    (s : T → C_out → ℝ) : convGradDiagKF s = diagPart (empiricalSecondMoment s) := by rfl

/-- Entrywise evaluation of `convGradDiagKF`. -/
@[simp] theorem convGradDiagKF_apply {T C_out : Type*} [Fintype T] [DecidableEq C_out]
    (s : T → C_out → ℝ) (c d : C_out) :
    convGradDiagKF s c d =
      if c = d then (Fintype.card T : ℝ)⁻¹ * ∑ x : T, s x c * s x c else 0 := by
  simp [convGradDiagKF]

/-- `convGradDiagKF` is positive semidefinite. -/
theorem posSemidef_convGradDiagKF {T C_out : Type*} [Fintype T] [DecidableEq C_out]
    (s : T → C_out → ℝ) : (convGradDiagKF s).PosSemidef :=
  posSemidef_diagPart (posSemidef_empiricalSecondMoment s)

/-- Diagonal projection of `normScaleKF` is positive semidefinite. -/
theorem posSemidef_diagPart_normScaleKF {T C : Type*} [Fintype T] [DecidableEq C]
    (h : T → C → ℝ) : (diagPart (normScaleKF h)).PosSemidef :=
  posSemidef_diagPart (posSemidef_normScaleKF h)

/-- Diagonal projection of `normShiftKF C` is the identity matrix `1`. -/
@[simp] theorem diagPart_normShiftKF (C : Type*) [DecidableEq C] :
    diagPart (normShiftKF C) = 1 := by ext c c'; simp [Matrix.one_apply]

/-- Diagonal projection of `normGradKF` is positive semidefinite. -/
theorem posSemidef_diagPart_normGradKF {T C : Type*} [Fintype T] [DecidableEq C]
    (s : T → C → ℝ) : (diagPart (normGradKF s)).PosSemidef :=
  posSemidef_diagPart (posSemidef_normGradKF s)

/-- Identity diagonal Kronecker factor `I` assigned to all other layer types (`Chapter_3.tex`). -/
def otherLayerDiagKF (n : Type*) [DecidableEq n] : Matrix n n ℝ := 1

/-- Definitional unfolding of `otherLayerDiagKF`. -/
theorem otherLayerDiagKF_def (n : Type*) [DecidableEq n] : otherLayerDiagKF n = 1 := by rfl

/-- Entrywise evaluation of `otherLayerDiagKF`. -/
@[simp] theorem otherLayerDiagKF_apply (n : Type*) [DecidableEq n] (i j : n) :
    otherLayerDiagKF n i j = if i = j then 1 else 0 := Matrix.one_apply

/-- `otherLayerDiagKF` is strictly positive definite. -/
theorem posDef_otherLayerDiagKF (n : Type*) [DecidableEq n] : (otherLayerDiagKF n).PosDef :=
  Matrix.PosDef.one

section EMA

variable {n : Type*}

/-- Single-step Exponential Moving Average (EMA) update `γ • M_new + (1 - γ) • M_prev`
(`Chapter_3.tex`, Eq. (3.7) / `eq:expkronfactors`). -/
def emaKF (γ : ℝ) (M_new M_prev : Matrix n n ℝ) : Matrix n n ℝ := γ • M_new + (1 - γ) • M_prev

/-- Definitional unfolding of `emaKF`. -/
theorem emaKF_def (γ : ℝ) (M_new M_prev : Matrix n n ℝ) :
    emaKF γ M_new M_prev = γ • M_new + (1 - γ) • M_prev := by rfl

/-- Entrywise evaluation of `emaKF`. -/
@[simp] theorem emaKF_apply (γ : ℝ) (M_new M_prev : Matrix n n ℝ) (i j : n) :
    emaKF γ M_new M_prev i j = γ * M_new i j + (1 - γ) * M_prev i j := by simp [emaKF]

/-- At `γ = 1`, `emaKF` overwrites the state with `M_new`. -/
@[simp] theorem emaKF_one (M_new M_prev : Matrix n n ℝ) : emaKF 1 M_new M_prev = M_new := by
  simp [emaKF]

/-- Stationary fixed-point property `emaKF γ M M = M`. -/
@[simp] theorem emaKF_self (γ : ℝ) (M : Matrix n n ℝ) : emaKF γ M M = M := by
  rw [emaKF_def, ← add_smul, add_sub_cancel, one_smul]

/-- `emaKF` preserves matrix symmetry. -/
theorem isSymm_emaKF (γ : ℝ) {M_new M_prev : Matrix n n ℝ}
    (hNew : M_new.IsSymm) (hPrev : M_prev.IsSymm) : (emaKF γ M_new M_prev).IsSymm :=
  (hNew.smul γ).add (hPrev.smul (1 - γ))

/-- `emaKF` preserves positive semidefiniteness for `0 ≤ γ ≤ 1`. -/
theorem posSemidef_emaKF {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {M_new M_prev : Matrix n n ℝ}
    (hNew : M_new.PosSemidef) (hPrev : M_prev.PosSemidef) : (emaKF γ M_new M_prev).PosSemidef :=
  (hNew.smul hγ0).add (hPrev.smul (sub_nonneg.mpr hγ1))

/-- `emaKF` is strictly positive definite when `0 < γ ≤ 1`, `M_new` is positive definite, and
`M_prev` is positive semidefinite. -/
theorem posDef_emaKF {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {M_new M_prev : Matrix n n ℝ}
    (hNew : M_new.PosDef) (hPrev : M_prev.PosSemidef) : (emaKF γ M_new M_prev).PosDef :=
  (hNew.smul hγ0).add_posSemidef (hPrev.smul (sub_nonneg.mpr hγ1))

/-- `diagPart` commutes with `emaKF`. -/
theorem diagPart_emaKF [DecidableEq n] (γ : ℝ) (M_new M_prev : Matrix n n ℝ) :
    diagPart (emaKF γ M_new M_prev) = emaKF γ (diagPart M_new) (diagPart M_prev) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- `emaKF` preserves any Loewner-order interval `[A, B]` for `0 ≤ γ ≤ 1`. -/
theorem emaKF_loewner_mem_Icc {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A B M_new M_prev : Matrix n n ℝ} (hNewLo : A ≤ M_new) (hNewHi : M_new ≤ B)
    (hPrevLo : A ≤ M_prev) (hPrevHi : M_prev ≤ B) :
    A ≤ emaKF γ M_new M_prev ∧ emaKF γ M_new M_prev ≤ B := by
  rw [Matrix.le_iff] at hNewLo hNewHi hPrevLo hPrevHi ⊢
  rw [Matrix.le_iff]
  have hSubLo : emaKF γ M_new M_prev - A = γ • (M_new - A) + (1 - γ) • (M_prev - A) := by
    rw [emaKF_def, smul_sub, smul_sub]
    calc γ • M_new + (1 - γ) • M_prev - A
      = γ • M_new + (1 - γ) • M_prev - (γ • A + (1 - γ) • A) := by
          rw [← add_smul, add_sub_cancel, one_smul]
      _ = (γ • M_new - γ • A) + ((1 - γ) • M_prev - (1 - γ) • A) := by abel
  have hSubHi : B - emaKF γ M_new M_prev = γ • (B - M_new) + (1 - γ) • (B - M_prev) := by
    rw [emaKF_def, smul_sub, smul_sub]
    calc B - (γ • M_new + (1 - γ) • M_prev)
      = (γ • B + (1 - γ) • B) - (γ • M_new + (1 - γ) • M_prev) := by
          rw [← add_smul, add_sub_cancel, one_smul]
      _ = (γ • B - γ • M_new) + ((1 - γ) • B - (1 - γ) • M_prev) := by abel
  exact ⟨hSubLo ▸ (hNewLo.smul hγ0).add (hPrevLo.smul (sub_nonneg.mpr hγ1)),
    hSubHi ▸ (hNewHi.smul hγ0).add (hPrevHi.smul (sub_nonneg.mpr hγ1))⟩

/-- Multi-step EMA rollout across mini-batches `t = 0, ..., T - 1` starting from `M₀`. -/
def emaKFRollout (γ : ℝ) (M_seq : ℕ → Matrix n n ℝ) : ℕ → Matrix n n ℝ → Matrix n n ℝ
  | 0, M₀ => M₀
  | t + 1, M₀ => emaKF γ (M_seq t) (emaKFRollout γ M_seq t M₀)

/-- Definitional unfolding of `emaKFRollout` at step `0`. -/
@[simp] theorem emaKFRollout_zero (γ : ℝ) (M_seq : ℕ → Matrix n n ℝ) (M₀ : Matrix n n ℝ) :
    emaKFRollout γ M_seq 0 M₀ = M₀ := by rfl

/-- Definitional unfolding of `emaKFRollout` at step `t + 1`. -/
@[simp] theorem emaKFRollout_succ (γ : ℝ) (M_seq : ℕ → Matrix n n ℝ) (t : ℕ)
    (M₀ : Matrix n n ℝ) :
    emaKFRollout γ M_seq (t + 1) M₀ = emaKF γ (M_seq t) (emaKFRollout γ M_seq t M₀) := by rfl

/-- Multi-step EMA rollout preserves Loewner-order intervals `[a • 1, b • 1]` across all steps. -/
theorem emaKFRollout_loewner_mem_Icc [DecidableEq n] {γ a b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (M_seq : ℕ → Matrix n n ℝ) (M₀ : Matrix n n ℝ) (T : ℕ)
    (h₀ : a • (1 : Matrix n n ℝ) ≤ M₀ ∧ M₀ ≤ b • 1)
    (hSeq : ∀ t < T, a • (1 : Matrix n n ℝ) ≤ M_seq t ∧ M_seq t ≤ b • 1) :
    a • (1 : Matrix n n ℝ) ≤ emaKFRollout γ M_seq T M₀ ∧
      emaKFRollout γ M_seq T M₀ ≤ b • 1 := by
  induction T with
  | zero => exact h₀
  | succ t ih =>
    have hPrev := ih fun k hk ↦ hSeq k (Nat.lt_succ_of_lt hk)
    have hCur := hSeq t (Nat.lt_succ_self t)
    exact emaKF_loewner_mem_Icc hγ0 hγ1 hCur.1 hCur.2 hPrev.1 hPrev.2

end EMA

end Papers.arxiv_2504_20096
