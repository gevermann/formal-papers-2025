module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_20615.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Latent Twins for Linear Ordinary Differential Equations and POD Reduction

This module formalizes the linear ODE analysis from Section 3.1.1 ("Linear ODEs") of Chung et
al., *"Latent Twins"* (`arXiv:2509.20615v1`), under standard Lean
axioms:

1. **Exact linear ODE flow (`linearFlow`)**: `Φ(t₂, t₁, x₁) = exp((t₂ - t₁) M) x₁` on
   `EuclideanSpace ℝ n`, solving `x'(t) = M x(t)` with two-time cocycle structure.
2. **Orthogonal encoder–decoder Latent Twins (`linearLatentTwin`)**: `e(x) = Uᵀ x`,
   `d(z) = U z` for `U ∈ ℝ^{n × r}` with orthonormal columns `Uᵀ U = I_r`, and exponential latent
   map `m(z₁, t₁, t₂) = exp((t₂ - t₁) W) z₁` for `W ∈ ℝ^{r × r}`, yielding
   `Ψ_θ^{(t₁, x₁)}(t₂) = U exp((t₂ - t₁) W) Uᵀ x₁`.
3. **POD / Galerkin equivalence (`podGalerkinTrajectory`)**: when `W = Uᵀ M U` is the
   Galerkin-projected generator, `linearLatentTwin U (Uᵀ M U)` coincides identically with the
   Proper Orthogonal Decomposition (POD) Galerkin reduced flow and recovers the exact flow on
   `M`-invariant subspaces.
4. **Matrix-exponential perturbation bounds (Higham Theorem 10.18)**: constructive Duhamel-integral
   proof of `‖exp(h A) - exp(h B)‖ ≤ H exp(H (‖B‖ + ‖A - B‖)) ‖A - B‖` for `|h| ≤ H`, full-state
   (`U = I_n`) Latent Twin bound, general orthogonal-basis bound with projection residual
   `‖(I_n - U Uᵀ) x₁‖` and lifted generator mismatch `‖U W Uᵀ - M‖`, and a concrete `2 × 2`
   orthogonal-swap counterexample showing why `‖W - M‖` alone does not control the error when
   `U ≠ I_n`.

## Main declarations

- `Papers.arxiv_2509_20615.linearFlow`, `linearFlow_self`, `linearFlow_trans`,
  `hasDerivAt_linearFlow`.
- `Papers.arxiv_2509_20615.orthogonalEncode`, `Papers.arxiv_2509_20615.orthogonalDecode`,
  `Papers.arxiv_2509_20615.matrixLatentMap`, `Papers.arxiv_2509_20615.linearLatentTwin`,
  `eval_linearLatentTwin`, `eval_linearLatentTwin_trans`.
- `Papers.arxiv_2509_20615.podGalerkinTrajectory`, `podGalerkinTrajectory_eq_eval`,
  `hasDerivAt_podGalerkinTrajectory`, `podGalerkinTrajectory_eq_linearFlow_of_invariant`.
- `Papers.arxiv_2509_20615.norm_exp_smul_sub_exp_smul_le`,
  `norm_eval_linearLatentTwin_one_sub_linearFlow_le`,
  `norm_eval_linearLatentTwin_sub_linearFlow_le`,
  `norm_eval_linearLatentTwin_sub_linearFlow_le_of_square_orth`,
  `sSup_norm_eval_linearLatentTwin_one_sub_linearFlow_le`,
  `sSup_norm_eval_linearLatentTwin_sub_linearFlow_le`,
  `Papers.arxiv_2509_20615.linearODE_swap_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 3.1.1, Linear ODEs (lines 584–593): `linearFlow`, `hasDerivAt_linearFlow`,
    `linearFlow_trans`.
  - Section 3.1.1, `\label{eq:ltODE}` (lines 594–611): `orthogonalEncode`, `orthogonalDecode`,
    `matrixLatentMap`, `linearLatentTwin`, `eval_linearLatentTwin`.
  - Section 3.1.1, POD / Galerkin equivalence (lines 612–615): `podGalerkinTrajectory`,
    `podGalerkinTrajectory_eq_eval`, `hasDerivAt_podGalerkinTrajectory`,
    `podGalerkinTrajectory_eq_linearFlow_of_invariant`.
  - Section 3.1.1, Higham perturbation bound (lines 616–623):
    `norm_exp_smul_sub_exp_smul_le`,
    `norm_eval_linearLatentTwin_one_sub_linearFlow_le`,
    `norm_eval_linearLatentTwin_sub_linearFlow_le`,
    `sSup_norm_eval_linearLatentTwin_one_sub_linearFlow_le`,
    `sSup_norm_eval_linearLatentTwin_sub_linearFlow_le`,
    `linearODE_swap_counterexample`.

## Formalization Notes

- In Section 3.1.1 (lines 618–621) of `arXiv:2509.20615v1`, the matrix-exponential perturbation
  bound for `Ψ_θ^{(t₁, x₁)}(t₁ + h) = U exp(h W) Uᵀ x₁` is stated with generator mismatch `‖W - M‖`
  and no subspace-projection residual. When `r < n`, `W ∈ ℝ^{r × r}` and `M ∈ ℝ^{n × n}` do not
  share dimensions; even when `r = n` and `Uᵀ U = I_n`, `U exp(h W) Uᵀ = exp(h U W Uᵀ)` compares
  `U W Uᵀ` (not `W`) against `M`, and when `r < n` an additional projection residual
  `‖(I_n - U Uᵀ) x₁‖` appears. `Papers.arxiv_2509_20615.linearODE_swap_counterexample` constructs
  a `2 × 2` orthogonal swap matrix `U` with `W = M` (`‖W - M‖ = 0`) where the error at `h = 1` is
  `exp 1 - 1 > 0`, and `Papers.arxiv_2509_20615.norm_eval_linearLatentTwin_sub_linearFlow_le`
  establishes the sharp general bound.
-/

public section

namespace Papers.arxiv_2509_20615

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator NNReal

/-! ### 1. Exact Linear ODE Flow (`x' = M x`) -/

section LinearFlow

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Exact solution flow `Φ(t₂, t₁, x₁) = exp((t₂ - t₁) M) x₁` of `x'(t) = M x(t)` on
`EuclideanSpace ℝ n`. -/
noncomputable def linearFlow (M : Matrix n n ℝ) (t₂ t₁ : ℝ)
    (x₁ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • M) *ᵥ x₁.ofLp)

/-- Definitional unfolding of `linearFlow`. -/
theorem linearFlow_def (M : Matrix n n ℝ) (t₂ t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    linearFlow M t₂ t₁ x₁ = WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • M) *ᵥ x₁.ofLp) := by
  rfl

/-- Pointwise evaluation of `linearFlow`. -/
@[simp, grind =]
theorem linearFlow_apply (M : Matrix n n ℝ) (t₂ t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    linearFlow M t₂ t₁ x₁ = WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • M) *ᵥ x₁.ofLp) := by
  rfl

/-- At equal times `t₁ = t₁`, the linear flow is the identity. -/
theorem linearFlow_self (M : Matrix n n ℝ) (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    linearFlow M t₁ t₁ x₁ = x₁ := by
  ext i
  simp [linearFlow]

/-- Two-time cocycle property `Φ(t₃, t₂, Φ(t₂, t₁, x₁)) = Φ(t₃, t₁, x₁)` of `linearFlow`. -/
theorem linearFlow_trans (M : Matrix n n ℝ) (t₁ t₂ t₃ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    linearFlow M t₃ t₂ (linearFlow M t₂ t₁ x₁) = linearFlow M t₃ t₁ x₁ := by
  have hexp :
      NormedSpace.exp ((t₃ - t₂) • M) * NormedSpace.exp ((t₂ - t₁) • M) =
        NormedSpace.exp ((t₃ - t₁) • M) := by
    rw [← NormedSpace.exp_add_smul M (t₃ - t₂) (t₂ - t₁), sub_add_sub_cancel]
  ext i
  simp [linearFlow, Matrix.mulVec_mulVec, hexp]

private noncomputable def evalMatrixAt (x : EuclideanSpace ℝ n) :
    Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun A := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' A B := by
    ext i
    simp [Matrix.add_mulVec]
  map_smul' r A := by
    ext i
    simp [Matrix.smul_mulVec]

/-- Time derivative of `t ↦ linearFlow M t t₁ x₁`, solving `x'(t) = M x(t)`. -/
theorem hasDerivAt_linearFlow (M : Matrix n n ℝ) (t₁ t : ℝ) (x₁ : EuclideanSpace ℝ n) :
    HasDerivAt (fun s ↦ linearFlow M s t₁ x₁)
      (WithLp.toLp 2 (M *ᵥ (linearFlow M t t₁ x₁).ofLp)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₁) • M))
      (M * NormedSpace.exp ((t - t₁) • M)) t := by
    simpa using (hasDerivAt_exp_smul_const' M (t - t₁)).comp_sub_const t t₁
  have hlin := (evalMatrixAt x₁).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp
  have hlin' : HasDerivAt (fun s ↦ linearFlow M s t₁ x₁)
      (evalMatrixAt x₁ (M * NormedSpace.exp ((t - t₁) • M))) t := hlin
  convert hlin' using 1
  ext i
  simp [evalMatrixAt, linearFlow, Matrix.mulVec_mulVec]

end LinearFlow

section ConjDeriv

open scoped Matrix

variable {n r : Type*} [Fintype r]

private noncomputable def conjCLM (U : Matrix n r ℝ) :
    Matrix r r ℝ →L[ℝ] Matrix n n ℝ where
  toFun A := U * A * Uᵀ
  map_add' A B := by
    ext i j
    simp [Matrix.mul_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  cont := by
    classical
    have hsum : ∀ (s : Finset r) (g : r → Matrix r r ℝ → ℝ),
        (∀ k, Continuous (g k)) → Continuous fun A ↦ ∑ k ∈ s, g k A := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hadd : Continuous fun A ↦ g a A + ∑ k ∈ s, g k A := (hg a).add ih
        simpa only [Finset.sum_insert ha] using hadd
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine hsum _ _ fun k ↦ ?_
    exact (hsum _ _ fun l ↦
      continuous_const.mul ((continuous_apply k).comp (continuous_apply l))).mul continuous_const

private theorem hasDerivAt_conjMatrix (U : Matrix n r ℝ) (X : ℝ → Matrix r r ℝ)
    (X' : Matrix r r ℝ) (s : ℝ) (hX : HasDerivAt X X' s) :
    HasDerivAt (fun u : ℝ ↦ U * X u * Uᵀ) (U * X' * Uᵀ) s := by
  have hfd : HasFDerivAt (fun u : ℝ ↦ U * X u * Uᵀ)
      (ContinuousLinearMap.toSpanSingleton ℝ (U * X' * Uᵀ)) s := by
    refine HasFDerivAt.of_isLittleOTVS ?_
    have h1 : (fun x' : ℝ ↦ U * X x' * Uᵀ - U * X s * Uᵀ -
        (ContinuousLinearMap.toSpanSingleton ℝ (U * X' * Uᵀ)) (x' - s)) =
        (conjCLM U) ∘
          (fun x' : ℝ ↦ X x' - X s - (ContinuousLinearMap.toSpanSingleton ℝ X') (x' - s)) := by
      funext x'
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_sub,
        map_smul]
      rfl
    rw [h1]
    exact (conjCLM U).isBigOTVS_comp.trans_isLittleOTVS hX.hasFDerivAt.isLittleOTVS
  simpa using hfd.hasDerivAt

end ConjDeriv

/-! ### 2. Orthogonal Encoder–Decoder Latent Twins (`eq:ltODE`) -/

section OrthogonalLatentTwin

variable {n r : Type*}

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Linear orthogonal encoder `e(x) = Uᵀ x` from `EuclideanSpace ℝ n` to `EuclideanSpace ℝ r`. -/
noncomputable def orthogonalEncode [Fintype n] (U : Matrix n r ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ r :=
  WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp)

/-- Definitional unfolding of `orthogonalEncode`. -/
theorem orthogonalEncode_def [Fintype n] (U : Matrix n r ℝ) (x : EuclideanSpace ℝ n) :
    orthogonalEncode U x = WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp) := by
  rfl

/-- Pointwise evaluation of `orthogonalEncode`. -/
@[simp, grind =]
theorem orthogonalEncode_apply [Fintype n] (U : Matrix n r ℝ) (x : EuclideanSpace ℝ n) :
    orthogonalEncode U x = WithLp.toLp 2 (Uᵀ *ᵥ x.ofLp) := by
  rfl

/-- Linear orthogonal decoder `d(z) = U z` from `EuclideanSpace ℝ r` to `EuclideanSpace ℝ n`. -/
noncomputable def orthogonalDecode [Fintype r] (U : Matrix n r ℝ)
    (z : EuclideanSpace ℝ r) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (U *ᵥ z.ofLp)

/-- Definitional unfolding of `orthogonalDecode`. -/
theorem orthogonalDecode_def [Fintype r] (U : Matrix n r ℝ) (z : EuclideanSpace ℝ r) :
    orthogonalDecode U z = WithLp.toLp 2 (U *ᵥ z.ofLp) := by
  rfl

/-- Pointwise evaluation of `orthogonalDecode`. -/
@[simp, grind =]
theorem orthogonalDecode_apply [Fintype r] (U : Matrix n r ℝ) (z : EuclideanSpace ℝ r) :
    orthogonalDecode U z = WithLp.toLp 2 (U *ᵥ z.ofLp) := by
  rfl

/-- When `Uᵀ U = I_r`, the `ℓ²` operator norm of `U` is at most `1`. -/
theorem l2_opNorm_le_one_of_transpose_mul_self [Fintype n] [Fintype r] [DecidableEq r]
    {U : Matrix n r ℝ} (hU : Uᵀ * U = 1) :
    ‖U‖ ≤ 1 := by
  classical
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    calc
      ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
      _ = ‖(1 : Matrix r r ℝ)‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hU]
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- When `Uᵀ U = I_r`, `orthogonalDecode U` is `1`-Lipschitz (non-expansive). -/
theorem norm_orthogonalDecode_le [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (z : EuclideanSpace ℝ r) :
    ‖orthogonalDecode U z‖ ≤ ‖z‖ := by
  classical
  have hnorm : ‖orthogonalDecode U z‖ ≤ ‖U‖ * ‖z‖ := U.l2_opNorm_mulVec z
  calc
    ‖orthogonalDecode U z‖ ≤ ‖U‖ * ‖z‖ := hnorm
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_transpose_mul_self hU)
      (norm_nonneg z)
    _ = ‖z‖ := one_mul _

/-- When `Uᵀ U = I_r`, `orthogonalEncode U` is `1`-Lipschitz (non-expansive). -/
theorem norm_orthogonalEncode_le [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ n) :
    ‖orthogonalEncode U x‖ ≤ ‖x‖ := by
  classical
  have hUt : ‖Uᵀ‖ ≤ 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose U).le.trans (l2_opNorm_le_one_of_transpose_mul_self hU)
  calc
    ‖orthogonalEncode U x‖ ≤ ‖Uᵀ‖ * ‖x‖ := Uᵀ.l2_opNorm_mulVec x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hUt (norm_nonneg x)
    _ = ‖x‖ := one_mul _

section WithDims

variable [Fintype n] [Fintype r] [DecidableEq r]

/-- Exponential latent evolution map `m(z₁, t₁, t₂) = exp((t₂ - t₁) W) z₁`. -/
noncomputable def matrixLatentMap (W : Matrix r r ℝ)
    (z₁ : EuclideanSpace ℝ r) (t₁ t₂ : ℝ) : EuclideanSpace ℝ r :=
  WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W) *ᵥ z₁.ofLp)

/-- Definitional unfolding of `matrixLatentMap`. -/
theorem matrixLatentMap_def (W : Matrix r r ℝ) (z₁ : EuclideanSpace ℝ r) (t₁ t₂ : ℝ) :
    matrixLatentMap W z₁ t₁ t₂ = WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W) *ᵥ z₁.ofLp) := by
  rfl

/-- Pointwise evaluation of `matrixLatentMap`. -/
@[simp, grind =]
theorem matrixLatentMap_apply (W : Matrix r r ℝ) (z₁ : EuclideanSpace ℝ r) (t₁ t₂ : ℝ) :
    matrixLatentMap W z₁ t₁ t₂ = WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W) *ᵥ z₁.ofLp) := by
  rfl

/-- Structured linear-ODE Latent Twin with orthogonal basis `U` and latent generator `W`. -/
noncomputable def linearLatentTwin (U : Matrix n r ℝ) (W : Matrix r r ℝ) :
    DynamicalLatentTwin (EuclideanSpace ℝ n) (EuclideanSpace ℝ r) ℝ where
  encode := orthogonalEncode U
  decode := orthogonalDecode U
  latentMap := matrixLatentMap W

/-- Definitional unfolding of `linearLatentTwin`. -/
theorem linearLatentTwin_def (U : Matrix n r ℝ) (W : Matrix r r ℝ) :
    linearLatentTwin U W =
      { encode := orthogonalEncode U
        decode := orthogonalDecode U
        latentMap := matrixLatentMap W } := by
  rfl

/-- The encoder of `linearLatentTwin U W` is `orthogonalEncode U`. -/
theorem linearLatentTwin_encode (U : Matrix n r ℝ) (W : Matrix r r ℝ) :
    (linearLatentTwin U W).encode = orthogonalEncode U := by
  rfl

/-- The decoder of `linearLatentTwin U W` is `orthogonalDecode U`. -/
theorem linearLatentTwin_decode (U : Matrix n r ℝ) (W : Matrix r r ℝ) :
    (linearLatentTwin U W).decode = orthogonalDecode U := by
  rfl

/-- The latent map of `linearLatentTwin U W` is `matrixLatentMap W`. -/
theorem linearLatentTwin_latentMap (U : Matrix n r ℝ) (W : Matrix r r ℝ) :
    (linearLatentTwin U W).latentMap = matrixLatentMap W := by
  rfl

/-- When `Uᵀ U = I_r`, `e(d(z)) = z` on the latent space `EuclideanSpace ℝ r`. -/
theorem orthogonalEncode_orthogonalDecode {U : Matrix n r ℝ} (hU : Uᵀ * U = 1)
    (z : EuclideanSpace ℝ r) :
    orthogonalEncode U (orthogonalDecode U z) = z := by
  ext i
  simp [orthogonalEncode, orthogonalDecode, Matrix.mulVec_mulVec, hU]

/-- Closed-form matrix evaluation `Ψ_θ^{(t₁, x₁)}(t₂) = U exp((t₂ - t₁) W) Uᵀ x₁`. -/
theorem eval_linearLatentTwin (U : Matrix n r ℝ) (W : Matrix r r ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) (t₂ : ℝ) :
    (linearLatentTwin U W).eval t₁ x₁ t₂ =
      WithLp.toLp 2 ((U * NormedSpace.exp ((t₂ - t₁) • W) * Uᵀ) *ᵥ x₁.ofLp) := by
  ext i
  simp [linearLatentTwin, orthogonalEncode, orthogonalDecode,
    matrixLatentMap, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The exponential latent map `matrixLatentMap W` satisfies the two-time cocycle identity. -/
theorem matrixLatentMap_trans (W : Matrix r r ℝ) (z₁ : EuclideanSpace ℝ r) (t₁ t₂ t₃ : ℝ) :
    matrixLatentMap W (matrixLatentMap W z₁ t₁ t₂) t₂ t₃ = matrixLatentMap W z₁ t₁ t₃ := by
  exact linearFlow_trans W t₁ t₂ t₃ z₁

/-- When `Uᵀ U = I_r`, `linearLatentTwin U W` preserves the two-time cocycle identity. -/
theorem eval_linearLatentTwin_trans {U : Matrix n r ℝ} (hU : Uᵀ * U = 1)
    (W : Matrix r r ℝ) (t₁ t₂ t₃ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    (linearLatentTwin U W).eval t₂ ((linearLatentTwin U W).eval t₁ x₁ t₂) t₃ =
      (linearLatentTwin U W).eval t₁ x₁ t₃ := by
  exact (linearLatentTwin U W).eval_trans_of_cocycle
    (orthogonalEncode_orthogonalDecode hU) (matrixLatentMap_trans W) t₁ t₂ t₃ x₁

/-! ### 3. POD / Galerkin Equivalence (`W = Uᵀ M U`) -/

/-- Galerkin-projected POD reduced trajectory `U exp((t₂ - t₁) (Uᵀ M U)) Uᵀ x₁`. -/
noncomputable def podGalerkinTrajectory (U : Matrix n r ℝ) (M : Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) (t₂ : ℝ) : EuclideanSpace ℝ n :=
  orthogonalDecode U (linearFlow (Uᵀ * M * U) t₂ t₁ (orthogonalEncode U x₁))

/-- Definitional unfolding of `podGalerkinTrajectory`. -/
theorem podGalerkinTrajectory_def (U : Matrix n r ℝ) (M : Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) (t₂ : ℝ) :
    podGalerkinTrajectory U M t₁ x₁ t₂ =
      orthogonalDecode U (linearFlow (Uᵀ * M * U) t₂ t₁ (orthogonalEncode U x₁)) := by
  rfl

/-- Exact equivalence between the linear-ODE Latent Twin with `W = Uᵀ M U` and the POD Galerkin
reduced flow. -/
theorem podGalerkinTrajectory_eq_eval (U : Matrix n r ℝ) (M : Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) (t₂ : ℝ) :
    podGalerkinTrajectory U M t₁ x₁ t₂ = (linearLatentTwin U (Uᵀ * M * U)).eval t₁ x₁ t₂ := by
  rw [DynamicalLatentTwin.eval_apply]
  rfl

/-- At `t₂ = t₁`, `podGalerkinTrajectory` equals the orthogonal projection `U Uᵀ x₁`. -/
@[simp]
theorem podGalerkinTrajectory_self (U : Matrix n r ℝ) (M : Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) :
    podGalerkinTrajectory U M t₁ x₁ t₁ = WithLp.toLp 2 ((U * Uᵀ) *ᵥ x₁.ofLp) := by
  ext i
  simp [podGalerkinTrajectory, orthogonalDecode, orthogonalEncode, Matrix.mulVec_mulVec]

private noncomputable def mulLeftVec (U : Matrix n r ℝ) :
    EuclideanSpace ℝ r →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun z := orthogonalDecode U z
  map_add' z₁ z₂ := by
    ext i
    simp [orthogonalDecode, Matrix.mulVec_add]
  map_smul' c z := by
    ext i
    simp [orthogonalDecode, Matrix.mulVec_smul]

/-- `podGalerkinTrajectory` solves the Galerkin-projected linear ODE
`x_POD'(t) = (U Uᵀ M) x_POD(t)`. -/
theorem hasDerivAt_podGalerkinTrajectory (U : Matrix n r ℝ)
    (M : Matrix n n ℝ) (t₁ t : ℝ) (x₁ : EuclideanSpace ℝ n) :
    HasDerivAt (fun s ↦ podGalerkinTrajectory U M t₁ x₁ s)
      (WithLp.toLp 2 ((U * Uᵀ * M) *ᵥ (podGalerkinTrajectory U M t₁ x₁ t).ofLp)) t := by
  have hred := hasDerivAt_linearFlow (Uᵀ * M * U) t₁ t (orthogonalEncode U x₁)
  have hcomp := (mulLeftVec U).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hred
  have hcomp' : HasDerivAt (fun s ↦ podGalerkinTrajectory U M t₁ x₁ s)
      (mulLeftVec U (WithLp.toLp 2 ((Uᵀ * M * U) *ᵥ
        (linearFlow (Uᵀ * M * U) t t₁ (orthogonalEncode U x₁)).ofLp))) t := hcomp
  convert hcomp' using 1
  ext i
  simp [mulLeftVec, podGalerkinTrajectory, orthogonalDecode, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private theorem exp_conj_sub_proj_identity [DecidableEq n] {U : Matrix n r ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix r r ℝ) (t : ℝ) :
    U * NormedSpace.exp (t • A) * Uᵀ + (1 - U * Uᵀ) =
      NormedSpace.exp (t • (U * A * Uᵀ)) := by
  let B : Matrix n n ℝ := U * A * Uᵀ
  let f : ℝ → Matrix n n ℝ := fun s ↦ U * NormedSpace.exp (s • A) * Uᵀ + (1 - U * Uᵀ)
  let g : ℝ → Matrix n n ℝ := fun s ↦ f s * NormedSpace.exp ((-s) • B)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f s * B) s := by
    intro s
    have h1 := hasDerivAt_conjMatrix U (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (NormedSpace.exp (s • A) * A) s (hasDerivAt_exp_smul_const A s)
    have h2 : HasDerivAt f (U * (NormedSpace.exp (s • A) * A) * Uᵀ) s := by
      simpa [f] using h1.add_const (1 - U * Uᵀ)
    have halg : U * (NormedSpace.exp (s • A) * A) * Uᵀ = f s * B := by
      calc
        U * (NormedSpace.exp (s • A) * A) * Uᵀ =
            U * NormedSpace.exp (s • A) * (Uᵀ * U) * A * Uᵀ := by
          rw [hU]
          simp [Matrix.mul_assoc]
        _ = (U * NormedSpace.exp (s • A) * Uᵀ + (1 - U * Uᵀ)) * (U * A * Uᵀ) := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          have hcancel : U * (Uᵀ * (U * (A * Uᵀ))) = U * (A * Uᵀ) := by
            rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
          rw [hcancel]
          abel
        _ = f s * B := rfl
    rwa [← halg]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hexp_neg : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • B))
        (-(B * NormedSpace.exp ((-s) • B))) s := by
      convert hasDerivAt_exp_smul_const' (-B) s using 1
      · funext u
        rw [neg_smul, smul_neg]
      · rw [neg_mul, neg_smul, smul_neg]
    have hprod := (hf_deriv s).fun_mul hexp_neg
    convert hprod using 1
    simp only [mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, f]
  have hmul : f t * NormedSpace.exp ((-t) • B) = 1 := hconst.trans hg0
  calc
    f t = f t * (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) := by
      rw [← NormedSpace.exp_add_smul B (-t) t, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
        Matrix.mul_one]
    _ = (f t * NormedSpace.exp ((-t) • B)) * NormedSpace.exp (t • B) := by
      rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • B) := by
      rw [hmul, Matrix.one_mul]

/-- Exact recovery on an `M`-invariant column space: if `M U = U (Uᵀ M U)` and
`x₁` lies in the range of `U` (`(U Uᵀ) x₁ = x₁`), then `podGalerkinTrajectory` agrees identically
with the full-order `linearFlow M`. -/
theorem podGalerkinTrajectory_eq_linearFlow_of_invariant [DecidableEq n] (U : Matrix n r ℝ)
    (M : Matrix n n ℝ) (hInv : M * U = U * (Uᵀ * M * U))
    {x₁ : EuclideanSpace ℝ n} (hx₁ : (U * Uᵀ) *ᵥ x₁.ofLp = x₁.ofLp)
    (t₁ t₂ : ℝ) :
    podGalerkinTrajectory U M t₁ x₁ t₂ = linearFlow M t₂ t₁ x₁ := by
  let W : Matrix r r ℝ := Uᵀ * M * U
  let f : ℝ → Matrix n n ℝ :=
    fun s ↦ NormedSpace.exp ((-s) • M) * (U * NormedSpace.exp (s • W) * Uᵀ)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hleft : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • M))
        (-(M * NormedSpace.exp ((-s) • M))) s := by
      convert hasDerivAt_exp_smul_const' (-M) s using 1
      · funext u
        rw [neg_smul, smul_neg]
      · rw [neg_mul, neg_smul, smul_neg]
    have hright := hasDerivAt_conjMatrix U (fun u : ℝ ↦ NormedSpace.exp (u • W))
      (W * NormedSpace.exp (s • W)) s (hasDerivAt_exp_smul_const' W s)
    have hcomm : M * NormedSpace.exp ((-s) • M) = NormedSpace.exp ((-s) • M) * M :=
      ((Commute.refl M).smul_right (-s)).exp_right.eq
    have hprod := hleft.fun_mul hright
    convert hprod using 1
    calc
      (0 : Matrix n n ℝ) =
          -(NormedSpace.exp ((-s) • M) * M) * (U * NormedSpace.exp (s • W) * Uᵀ) +
            NormedSpace.exp ((-s) • M) * (M * (U * NormedSpace.exp (s • W) * Uᵀ)) := by
        simp [Matrix.mul_assoc]
      _ = -(M * NormedSpace.exp ((-s) • M)) * (U * NormedSpace.exp (s • W) * Uᵀ) +
            NormedSpace.exp ((-s) • M) * (U * (W * NormedSpace.exp (s • W)) * Uᵀ) := by
        rw [← hcomm]
        have hMW : M * (U * NormedSpace.exp (s • W) * Uᵀ) =
            U * (W * NormedSpace.exp (s • W)) * Uᵀ := by
          calc
            M * (U * NormedSpace.exp (s • W) * Uᵀ) =
                (M * U) * NormedSpace.exp (s • W) * Uᵀ := by
              simp [Matrix.mul_assoc]
            _ = (U * W) * NormedSpace.exp (s • W) * Uᵀ := by
              rw [hInv]
            _ = U * (W * NormedSpace.exp (s • W)) * Uᵀ := by
              simp [Matrix.mul_assoc]
        rw [hMW]
  let t : ℝ := t₂ - t₁
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have hf0 : f 0 = U * Uᵀ := by
    simp [f]
  have hconj : U * NormedSpace.exp (t • W) * Uᵀ = NormedSpace.exp (t • M) * (U * Uᵀ) := by
    calc
      U * NormedSpace.exp (t • W) * Uᵀ =
          (NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M)) *
            (U * NormedSpace.exp (t • W) * Uᵀ) := by
        rw [← NormedSpace.exp_add_smul M t (-t), add_neg_cancel, zero_smul, NormedSpace.exp_zero,
          Matrix.one_mul]
      _ = NormedSpace.exp (t • M) * f t := by
        simp [f, Matrix.mul_assoc]
      _ = NormedSpace.exp (t • M) * (U * Uᵀ) := by
        rw [hconst, hf0]
  have hvec :
      U *ᵥ (NormedSpace.exp (t • W) *ᵥ (Uᵀ *ᵥ x₁.ofLp)) =
        NormedSpace.exp (t • M) *ᵥ x₁.ofLp := by
    calc
      U *ᵥ (NormedSpace.exp (t • W) *ᵥ (Uᵀ *ᵥ x₁.ofLp)) =
          (U * NormedSpace.exp (t • W) * Uᵀ) *ᵥ x₁.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (NormedSpace.exp (t • M) * (U * Uᵀ)) *ᵥ x₁.ofLp := by
        rw [hconj]
      _ = NormedSpace.exp (t • M) *ᵥ ((U * Uᵀ) *ᵥ x₁.ofLp) := by
        rw [← Matrix.mulVec_mulVec]
      _ = NormedSpace.exp (t • M) *ᵥ x₁.ofLp := by
        rw [hx₁]
  ext i
  rw [podGalerkinTrajectory_def, orthogonalDecode_apply, linearFlow_apply,
    orthogonalEncode_apply, linearFlow_apply]
  exact congrFun hvec i

end WithDims
end OrthogonalLatentTwin

/-! ### 4. Matrix-Exponential Perturbation Bounds (Higham Theorem 10.18) -/

section PerturbationBounds

/-- Duhamel-integral exponential perturbation bound in any complete normed real algebra with
`‖1‖ ≤ 1`: `‖exp(h A) - exp(h B)‖ ≤ H exp(H (‖B‖ + ‖A - B‖)) ‖A - B‖` whenever `|h| ≤ H`. -/
theorem norm_exp_smul_sub_exp_smul_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (hOne : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) {h H : ℝ} (hh : |h| ≤ H) :
    ‖NormedSpace.exp (h • A) - NormedSpace.exp (h • B)‖ ≤
      H * Real.exp (H * (‖B‖ + ‖A - B‖)) * ‖A - B‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let Δ : 𝔸 := A - B
  have hsplit : h • A = h • B + h • Δ := by
    rw [← smul_add, add_sub_cancel]
  have hduhamel :
      NormedSpace.exp (h • A) - NormedSpace.exp (h • B) =
        ∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • (h • A)) * (h • Δ) * NormedSpace.exp (s • (h • B)) := by
    rw [hsplit]
    simpa [hsplit] using TauCeti.exp_add_sub_exp_eq_integral (h • B) (h • Δ)
  have hA_norm : ‖A‖ ≤ ‖B‖ + ‖Δ‖ := by
    simpa [Δ, sub_add_cancel] using norm_add_le B Δ
  have hpoint :
      ‖NormedSpace.exp (h • A) - NormedSpace.exp (h • B)‖ ≤
        |h| * Real.exp (|h| * (‖B‖ + ‖Δ‖)) * ‖Δ‖ := by
    rw [hduhamel]
    have hbound :
        ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖NormedSpace.exp ((1 - s) • (h • A)) * (h • Δ) * NormedSpace.exp (s • (h • B))‖ ≤
            |h| * Real.exp (|h| * (‖B‖ + ‖Δ‖)) * ‖Δ‖ := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs1 : s ≤ 1 := hs.2
      have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
      have h1 : ‖NormedSpace.exp ((1 - s) • (h • A))‖ ≤
          Real.exp ((1 - s) * |h| * (‖B‖ + ‖Δ‖)) := by
        calc
          ‖NormedSpace.exp ((1 - s) • (h • A))‖ ≤ Real.exp ‖(1 - s) • (h • A)‖ :=
            TauCeti.norm_exp_le_exp_norm hOne _
          _ = Real.exp ((1 - s) * (|h| * ‖A‖)) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_eq_abs]
          _ ≤ Real.exp ((1 - s) * |h| * (‖B‖ + ‖Δ‖)) := by
            rw [Real.exp_le_exp, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hA_norm (abs_nonneg h)) h1s
      have h2 : ‖h • Δ‖ = |h| * ‖Δ‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have h3 : ‖NormedSpace.exp (s • (h • B))‖ ≤
          Real.exp (s * |h| * (‖B‖ + ‖Δ‖)) := by
        calc
          ‖NormedSpace.exp (s • (h • B))‖ ≤ Real.exp ‖s • (h • B)‖ :=
            TauCeti.norm_exp_le_exp_norm hOne _
          _ = Real.exp (s * (|h| * ‖B‖)) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_eq_abs]
          _ ≤ Real.exp (s * |h| * (‖B‖ + ‖Δ‖)) := by
            rw [Real.exp_le_exp, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Δ))
                (abs_nonneg h)) hs0
      calc
        ‖NormedSpace.exp ((1 - s) • (h • A)) * (h • Δ) * NormedSpace.exp (s • (h • B))‖ ≤
            ‖NormedSpace.exp ((1 - s) • (h • A)) * (h • Δ)‖ *
              ‖NormedSpace.exp (s • (h • B))‖ := norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp ((1 - s) • (h • A))‖ * ‖h • Δ‖) *
              ‖NormedSpace.exp (s • (h • B))‖ := by
          gcongr
          exact norm_mul_le _ _
        _ ≤ (Real.exp ((1 - s) * |h| * (‖B‖ + ‖Δ‖)) * (|h| * ‖Δ‖)) *
              Real.exp (s * |h| * (‖B‖ + ‖Δ‖)) := by
          rw [h2]
          gcongr
        _ = |h| * (Real.exp ((1 - s) * |h| * (‖B‖ + ‖Δ‖)) *
              Real.exp (s * |h| * (‖B‖ + ‖Δ‖))) * ‖Δ‖ := by ring
        _ = |h| * Real.exp (|h| * (‖B‖ + ‖Δ‖)) * ‖Δ‖ := by
          rw [← Real.exp_add]
          have hexp_eq :
              (1 - s) * |h| * (‖B‖ + ‖Δ‖) + s * |h| * (‖B‖ + ‖Δ‖) =
                |h| * (‖B‖ + ‖Δ‖) := by ring
          rw [hexp_eq]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hrate : 0 ≤ ‖B‖ + ‖Δ‖ := add_nonneg (norm_nonneg B) (norm_nonneg Δ)
  have hH : 0 ≤ H := (abs_nonneg h).trans hh
  calc
    ‖NormedSpace.exp (h • A) - NormedSpace.exp (h • B)‖ ≤
        |h| * Real.exp (|h| * (‖B‖ + ‖Δ‖)) * ‖Δ‖ := hpoint
    _ ≤ H * Real.exp (H * (‖B‖ + ‖Δ‖)) * ‖Δ‖ := by
      gcongr

section MatrixBounds

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Full-state (`U = I_n`) linear ODE Latent Twin perturbation bound: for `|h| ≤ H`,
`‖Ψ_θ^{(t₁, x₁)}(t₁ + h) - Φ(t₁ + h, t₁, x₁)‖ ≤ H exp(H (‖M‖ + ‖W - M‖)) ‖W - M‖ ‖x₁‖`. -/
theorem norm_eval_linearLatentTwin_one_sub_linearFlow_le
    (M W : Matrix n n ℝ) (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) {h H : ℝ} (hh : |h| ≤ H) :
    ‖(linearLatentTwin (1 : Matrix n n ℝ) W).eval t₁ x₁ (t₁ + h) -
        linearFlow M (t₁ + h) t₁ x₁‖ ≤
      H * Real.exp (H * (‖M‖ + ‖W - M‖)) * ‖W - M‖ * ‖x₁‖ := by
  have heval :
      (linearLatentTwin (1 : Matrix n n ℝ) W).eval t₁ x₁ (t₁ + h) -
        linearFlow M (t₁ + h) t₁ x₁ =
        WithLp.toLp 2 ((NormedSpace.exp (h • W) - NormedSpace.exp (h • M)) *ᵥ x₁.ofLp) := by
    rw [eval_linearLatentTwin, linearFlow_apply]
    ext i
    simp [Matrix.sub_mulVec]
  rw [heval]
  calc
    ‖WithLp.toLp 2 ((NormedSpace.exp (h • W) - NormedSpace.exp (h • M)) *ᵥ x₁.ofLp)‖ ≤
        ‖NormedSpace.exp (h • W) - NormedSpace.exp (h • M)‖ * ‖x₁‖ :=
      (NormedSpace.exp (h • W) - NormedSpace.exp (h • M)).l2_opNorm_mulVec x₁
    _ ≤ (H * Real.exp (H * (‖M‖ + ‖W - M‖)) * ‖W - M‖) * ‖x₁‖ := by
      gcongr
      exact norm_exp_smul_sub_exp_smul_le Matrix.l2_opNorm_one_le W M hh

/-- General orthogonal-basis (`Uᵀ U = I_r`) linear ODE Latent Twin perturbation bound:
for `|h| ≤ H`,
`‖Ψ_θ^{(t₁, x₁)}(t₁ + h) - Φ(t₁ + h, t₁, x₁)‖ ≤
  ‖(I_n - U Uᵀ) x₁‖ + H exp(H (‖M‖ + ‖U W Uᵀ - M‖)) ‖U W Uᵀ - M‖ ‖x₁‖`. -/
theorem norm_eval_linearLatentTwin_sub_linearFlow_le
    {U : Matrix n r ℝ} (hU : Uᵀ * U = 1) (M : Matrix n n ℝ) (W : Matrix r r ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) {h H : ℝ} (hh : |h| ≤ H) :
    ‖(linearLatentTwin U W).eval t₁ x₁ (t₁ + h) - linearFlow M (t₁ + h) t₁ x₁‖ ≤
      ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ +
        H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖ * ‖x₁‖ := by
  let B : Matrix n n ℝ := U * W * Uᵀ
  have hmat :
      U * NormedSpace.exp (h • W) * Uᵀ - NormedSpace.exp (h • M) =
        (NormedSpace.exp (h • B) - NormedSpace.exp (h • M)) - (1 - U * Uᵀ) := by
    have hid := exp_conj_sub_proj_identity hU W h
    calc
      U * NormedSpace.exp (h • W) * Uᵀ - NormedSpace.exp (h • M) =
          (U * NormedSpace.exp (h • W) * Uᵀ + (1 - U * Uᵀ)) -
            NormedSpace.exp (h • M) - (1 - U * Uᵀ) := by abel
      _ = (NormedSpace.exp (h • B) - NormedSpace.exp (h • M)) - (1 - U * Uᵀ) := by
        rw [hid]
  have hvec :
      (linearLatentTwin U W).eval t₁ x₁ (t₁ + h) - linearFlow M (t₁ + h) t₁ x₁ =
        WithLp.toLp 2 ((NormedSpace.exp (h • B) - NormedSpace.exp (h • M)) *ᵥ x₁.ofLp) -
          WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp) := by
    rw [eval_linearLatentTwin, linearFlow_apply]
    ext i
    simp only [WithLp.ofLp_sub, add_sub_cancel_left, ← Matrix.sub_mulVec, hmat]
  rw [hvec]
  calc
    ‖WithLp.toLp 2 ((NormedSpace.exp (h • B) - NormedSpace.exp (h • M)) *ᵥ x₁.ofLp) -
        WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ ≤
        ‖WithLp.toLp 2 ((NormedSpace.exp (h • B) - NormedSpace.exp (h • M)) *ᵥ x₁.ofLp)‖ +
          ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ := norm_sub_le _ _
    _ ≤ ‖NormedSpace.exp (h • B) - NormedSpace.exp (h • M)‖ * ‖x₁‖ +
          ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ := by
      gcongr
      exact (NormedSpace.exp (h • B) - NormedSpace.exp (h • M)).l2_opNorm_mulVec x₁
    _ ≤ (H * Real.exp (H * (‖M‖ + ‖B - M‖)) * ‖B - M‖) * ‖x₁‖ +
          ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ := by
      gcongr
      exact norm_exp_smul_sub_exp_smul_le Matrix.l2_opNorm_one_le B M hh
    _ = ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ +
          H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖ * ‖x₁‖ := by
      ring

/-- Square-orthogonal (`r = n`, `Uᵀ U = I_n`) specialization where the projection residual
vanishes and the error is governed by `‖U W Uᵀ - M‖`. -/
theorem norm_eval_linearLatentTwin_sub_linearFlow_le_of_square_orth
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (M W : Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) {h H : ℝ} (hh : |h| ≤ H) :
    ‖(linearLatentTwin U W).eval t₁ x₁ (t₁ + h) - linearFlow M (t₁ + h) t₁ x₁‖ ≤
      H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖ * ‖x₁‖ := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.2 hU
  have hproj : WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp) = 0 := by
    ext i
    simp [hUU]
  simpa [hproj] using norm_eval_linearLatentTwin_sub_linearFlow_le hU M W t₁ x₁ hh

/-- Uniform supremum full-state (`U = I_n`) linear ODE Latent Twin perturbation bound over
`h ∈ [-H, H]` and nonempty bounded `X`:
`sup_{|h| ≤ H, x₁ ∈ X} ‖Ψ_θ^{(t₁, x₁)}(t₁ + h) - Φ(t₁ + h, t₁, x₁)‖ ≤
  H exp(H (‖M‖ + ‖W - M‖)) ‖W - M‖ R`. -/
theorem sSup_norm_eval_linearLatentTwin_one_sub_linearFlow_le
    (M W : Matrix n n ℝ) (t₁ : ℝ) {X : Set (EuclideanSpace ℝ n)} (hX_ne : X.Nonempty)
    {H R : ℝ} (hH : 0 ≤ H) (hX_bound : ∀ x ∈ X, ‖x‖ ≤ R) :
    sSup ((fun p : ℝ × EuclideanSpace ℝ n ↦
        ‖(linearLatentTwin (1 : Matrix n n ℝ) W).eval t₁ p.2 (t₁ + p.1) -
          linearFlow M (t₁ + p.1) t₁ p.2‖) '' (Set.Icc (-H) H ×ˢ X)) ≤
      H * Real.exp (H * (‖M‖ + ‖W - M‖)) * ‖W - M‖ * R := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  refine csSup_le ⟨_, ⟨(0, x₀), ⟨⟨by linarith, hH⟩, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨h, x₁⟩, ⟨hh, hx₁⟩, rfl⟩
  have h1 := norm_eval_linearLatentTwin_one_sub_linearFlow_le M W t₁ x₁ (abs_le.2 hh)
  have hcoef : 0 ≤ H * Real.exp (H * (‖M‖ + ‖W - M‖)) * ‖W - M‖ := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left (hX_bound x₁ hx₁) hcoef)

/-- Uniform supremum general orthogonal-basis (`Uᵀ U = I_r`) linear ODE Latent Twin perturbation
bound over `h ∈ [-H, H]` and nonempty bounded `X`:
`sup_{|h| ≤ H, x₁ ∈ X} ‖Ψ_θ^{(t₁, x₁)}(t₁ + h) - Φ(t₁ + h, t₁, x₁)‖ ≤
  (‖I_n - U Uᵀ‖ + H exp(H (‖M‖ + ‖U W Uᵀ - M‖)) ‖U W Uᵀ - M‖) R`. -/
theorem sSup_norm_eval_linearLatentTwin_sub_linearFlow_le
    {U : Matrix n r ℝ} (hU : Uᵀ * U = 1) (M : Matrix n n ℝ) (W : Matrix r r ℝ)
    (t₁ : ℝ) {X : Set (EuclideanSpace ℝ n)} (hX_ne : X.Nonempty)
    {H R : ℝ} (hH : 0 ≤ H) (hX_bound : ∀ x ∈ X, ‖x‖ ≤ R) :
    sSup ((fun p : ℝ × EuclideanSpace ℝ n ↦
        ‖(linearLatentTwin U W).eval t₁ p.2 (t₁ + p.1) -
          linearFlow M (t₁ + p.1) t₁ p.2‖) '' (Set.Icc (-H) H ×ˢ X)) ≤
      (‖(1 : Matrix n n ℝ) - U * Uᵀ‖ +
        H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖) * R := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  refine csSup_le ⟨_, ⟨(0, x₀), ⟨⟨by linarith, hH⟩, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨h, x₁⟩, ⟨hh, hx₁⟩, rfl⟩
  have h1 := norm_eval_linearLatentTwin_sub_linearFlow_le hU M W t₁ x₁ (abs_le.2 hh)
  have hproj : ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ x₁.ofLp)‖ ≤
      ‖(1 : Matrix n n ℝ) - U * Uᵀ‖ * ‖x₁‖ :=
    ((1 : Matrix n n ℝ) - U * Uᵀ).l2_opNorm_mulVec x₁
  have hcoef : 0 ≤ ‖(1 : Matrix n n ℝ) - U * Uᵀ‖ +
      H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖ := by positivity
  calc
    ‖(linearLatentTwin U W).eval t₁ x₁ (t₁ + h) - linearFlow M (t₁ + h) t₁ x₁‖ ≤
        ‖(1 : Matrix n n ℝ) - U * Uᵀ‖ * ‖x₁‖ +
          H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖ * ‖x₁‖ := by
      linarith
    _ = (‖(1 : Matrix n n ℝ) - U * Uᵀ‖ +
          H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖) * ‖x₁‖ := by ring
    _ ≤ (‖(1 : Matrix n n ℝ) - U * Uᵀ‖ +
          H * Real.exp (H * (‖M‖ + ‖U * W * Uᵀ - M‖)) * ‖U * W * Uᵀ - M‖) * R :=
      mul_le_mul_of_nonneg_left (hX_bound x₁ hx₁) hcoef

end MatrixBounds

/-! ### 5. Counterexample for Non-Identity Orthogonal Basis `U` -/

/-- Concrete `2 × 2` orthogonal-swap counterexample showing that when `U ≠ I_2` (`Uᵀ U = I_2`),
driving `‖W - M‖ = 0` (`W = M`) does not imply small Latent Twin trajectory error: with
`U = !![0, 1; 1, 0]` and `W = M = diag(1, 0)`, the literal `‖W - M‖`-based upper bound vanishes
while `‖Ψ_θ^{(0, e₁)}(1) - Φ(1, 0, e₁)‖ = exp 1 - 1 > 0`. -/
theorem linearODE_swap_counterexample :
    ∃ (U M W : Matrix (Fin 2) (Fin 2) ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)),
      Uᵀ * U = 1 ∧
      W = M ∧
      ‖(linearLatentTwin U W).eval 0 x₁ 1 - linearFlow M 1 0 x₁‖ = Real.exp 1 - 1 ∧
      0 < ‖(linearLatentTwin U W).eval 0 x₁ 1 - linearFlow M 1 0 x₁‖ := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnorm :
      ‖(linearLatentTwin U M).eval 0 x₁ 1 - linearFlow M 1 0 x₁‖ = Real.exp 1 - 1 := by
    have hexpM : NormedSpace.exp ((1 - 0 : ℝ) • M) = Matrix.diagonal ![Real.exp 1, 1] := by
      rw [sub_zero, one_smul]
      change NormedSpace.exp (Matrix.diagonal ![1, 0]) = Matrix.diagonal ![Real.exp 1, 1]
      rw [Matrix.exp_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [NormedSpace.exp_zero, Real.exp_eq_exp_ℝ]
    have hconj :
        U * NormedSpace.exp ((1 - 0 : ℝ) • M) * Uᵀ = Matrix.diagonal ![1, Real.exp 1] := by
      rw [hexpM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hdiff :
        (linearLatentTwin U M).eval 0 x₁ 1 - linearFlow M 1 0 x₁ =
          WithLp.toLp 2 ![1 - Real.exp 1, 0] := by
      ext i
      rw [eval_linearLatentTwin, linearFlow_apply, hconj, hexpM]
      fin_cases i <;> simp [x₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hdiff, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.2 (Real.one_lt_exp_iff.2 zero_lt_one))]
    ring
  refine ⟨U, M, M, x₁, ?_, rfl, hnorm, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith [hnorm, Real.one_lt_exp_iff.2 zero_lt_one]

end PerturbationBounds

end Papers.arxiv_2509_20615
