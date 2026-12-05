module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_09165.ResidualBounds
public import Papers.arxiv_2507_09165.SdpSymmetrization

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Three-Step SDP ADMM, Composite-Filter Perturbation Bounds, and KKT Residuals

Formalization of the three-step ADMM solver, inexact composite-filter ADMM step perturbation
analysis, KKT residual stopping metrics, and literal-formula counterexample from
`sections/evaluation.tex` (`arXiv:2507.09165`):
1. **Exact three-step ADMM**: `admmYUpdate`, `admmSUpdate`, `admmXUpdate`, `admmStep`, PSD
   membership of iterates, complementarity `inner ℝ X' S' = 0` and `X'.toMatrix * S'.toMatrix = 0`,
   primal residual identity `admm_primal_residual`, and fixed-point = KKT equivalence
   `admmStep_fixedPoint_iff_isSdpKkt`.
2. **Inexact composite-filter ADMM**: `admmFilterSUpdate`, `admmFilterStep`, Frobenius perturbation
   bounds against the exact ADMM updates (`norm_admmFilterSUpdate_sub_admmSUpdate_le`,
   `norm_admmFilterStep_fst_sub_le`), preserved primal residual identity, and complementarity
   perturbation `abs_inner_admmFilterStep_le`.
3. **KKT residuals and literal-formula analysis**: `symmMinEig`, `etaPrimal`, `etaDual`, `etaGap`,
   `etaSurrogate`, repaired `kktResidual`, literal `literalKktResidual`,
   `literalKktResidual_eq_etaSurrogate`, `kktResidual_eq_zero_iff_isSdpKkt`,
   `literalKktResidual_indefinite_fin_two_counterexample`, and `sdp_admm_positive_fin_two_witness`.

## Main declarations

`Papers.arxiv_2507_09165.admmYUpdate`, `Papers.arxiv_2507_09165.admmSUpdate`,
`Papers.arxiv_2507_09165.admmXUpdate`, `Papers.arxiv_2507_09165.admmStep`,
`Papers.arxiv_2507_09165.admm_inner_eq_zero`, `Papers.arxiv_2507_09165.admm_mul_eq_zero`,
`Papers.arxiv_2507_09165.admm_primal_residual`,
`Papers.arxiv_2507_09165.admmStep_fixedPoint_iff_isSdpKkt`,
`Papers.arxiv_2507_09165.admmFilterSUpdate`, `Papers.arxiv_2507_09165.admmFilterStep`,
`Papers.arxiv_2507_09165.norm_admmFilterSUpdate_sub_admmSUpdate_le`,
`Papers.arxiv_2507_09165.norm_admmFilterStep_fst_sub_le`,
`Papers.arxiv_2507_09165.admmFilterStep_primal_residual`,
`Papers.arxiv_2507_09165.abs_inner_admmFilterStep_le`,
`Papers.arxiv_2507_09165.symmMinEig`, `Papers.arxiv_2507_09165.etaPrimal`,
`Papers.arxiv_2507_09165.etaDual`, `Papers.arxiv_2507_09165.etaGap`,
`Papers.arxiv_2507_09165.etaSurrogate`, `Papers.arxiv_2507_09165.kktResidual`,
`Papers.arxiv_2507_09165.literalKktResidual`,
`Papers.arxiv_2507_09165.literalKktResidual_eq_etaSurrogate`,
`Papers.arxiv_2507_09165.kktResidual_eq_zero_iff_isSdpKkt`,
`Papers.arxiv_2507_09165.literalKktResidual_indefinite_fin_two_counterexample`,
`Papers.arxiv_2507_09165.sdp_admm_positive_fin_two_witness`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/evaluation.tex` (`\label{eq:exp:admm-three-step}`, lines 91–100): three-step ADMM
  scheme and replacement of exact PSD projection with composite polynomial filtering.
- `sections/evaluation.tex` (lines 104–125): KKT residual `η`, eigenvalue-free surrogate, and
  warm-starting switch condition.

## Formalization notes

In `evaluation.tex` (lines 111–112), the outer $\max$ uses $\min\{0, \lambda_{\min}(X)\} /
(1 + \lVert b \rVert_2)$ and $\min\{0, \lambda_{\min}(S)\} / (1 + \lVert C \rVert_{\mathrm{F}})$,
which are nonpositive and absorbed into `etaSurrogate` (`literalKktResidual_eq_etaSurrogate`);
`kktResidual` uses $\max\{0, -\lambda_{\min}(\cdot)\}$.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2507_09165

open Matrix (SymmFrobenius)
open ProperCone (psdCone mem_psdCone_iff mem_interior_psdCone_iff mem_polar_psdCone_iff
  inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone eq_proj_iff inner_sub_proj_self sub_proj_mem_polar)

/-! ### 1. Exact Three-Step ADMM Scheme -/

section ThreeStepAdmm

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Dual multiplier ADMM update
$y^{(k+1)} = (\mathcal{A}\mathcal{A}^*)^{-1}(\sigma^{-1} b - \mathcal{A}(\sigma^{-1} X^{(k)} +
S^{(k)} - C))$. -/
noncomputable def admmYUpdate [DecidableEq ι] (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ) (X S : SymmFrobenius n) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((sdpGramMatrix A)⁻¹ *ᵥ
    (σ⁻¹ • b.ofLp - (sdpForwardCLM A (σ⁻¹ • X + S - C)).ofLp))

/-- Definitional unfolding of `admmYUpdate`. -/
lemma admmYUpdate_def [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ) (X S : SymmFrobenius n) : admmYUpdate A b C σ X S =
      WithLp.toLp 2 ((sdpGramMatrix A)⁻¹ *ᵥ
        (σ⁻¹ • b.ofLp - (sdpForwardCLM A (σ⁻¹ • X + S - C)).ofLp)) := by rfl

/-- Dual slack ADMM update
$S^{(k+1)} = \Pi_{\mathbb{S}_+^n}(C - \mathcal{A}^* y^{(k+1)} - \sigma^{-1} X^{(k)})$. -/
noncomputable def admmSUpdate (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) : SymmFrobenius n :=
  (psdCone n).proj (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X)

/-- Definitional unfolding of `admmSUpdate`. -/
lemma admmSUpdate_def (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    admmSUpdate A C σ X y = (psdCone n).proj (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X) := by
  rfl

/-- Primal matrix ADMM update
$X^{(k+1)} = X^{(k)} + \sigma(S^{(k+1)} + \mathcal{A}^* y^{(k+1)} - C)$. -/
noncomputable def admmXUpdate (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) : SymmFrobenius n :=
  X + σ • (S + (sdpForwardCLM A).adjoint y - C)

/-- Definitional unfolding of `admmXUpdate`. -/
lemma admmXUpdate_def (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    admmXUpdate A C σ X y S = X + σ • (S + (sdpForwardCLM A).adjoint y - C) := by rfl

/-- One iteration `(X, y, S) ↦ (X', y', S')` of the exact three-step ADMM scheme for SDP. -/
noncomputable def admmStep [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n :=
  let y' := admmYUpdate A b C σ state.1 state.2.2
  let S' := admmSUpdate A C σ state.1 y'
  (admmXUpdate A C σ state.1 y' S', y', S')

/-- Definitional unfolding of `admmStep`. -/
lemma admmStep_def [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ) (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    admmStep A b C σ state = let y' := admmYUpdate A b C σ state.1 state.2.2
      let S' := admmSUpdate A C σ state.1 y'; (admmXUpdate A C σ state.1 y' S', y', S') := by rfl

/-- Primal output component of `admmStep`. -/
@[simp] lemma admmStep_fst [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ) (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).1 = admmXUpdate A C σ state.1
      (admmYUpdate A b C σ state.1 state.2.2)
      (admmSUpdate A C σ state.1 (admmYUpdate A b C σ state.1 state.2.2)) := by rfl

/-- Dual multiplier output component of `admmStep`. -/
@[simp] lemma admmStep_snd_fst [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ) (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).2.1 = admmYUpdate A b C σ state.1 state.2.2 := by rfl

/-- Dual slack output component of `admmStep`. -/
@[simp] lemma admmStep_snd_snd [DecidableEq ι] (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) (σ : ℝ) (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).2.2 =
      admmSUpdate A C σ state.1 (admmYUpdate A b C σ state.1 state.2.2) := by rfl

/-- Multiplying `admmYUpdate` by `sdpGramMatrix A` cancels the inverse under linear independence. -/
theorem sdpGramMatrix_mulVec_admmYUpdate [DecidableEq ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n)
    (σ : ℝ) (X S : SymmFrobenius n) :
    sdpGramMatrix A *ᵥ (admmYUpdate A b C σ X S).ofLp =
      σ⁻¹ • b.ofLp - (sdpForwardCLM A (σ⁻¹ • X + S - C)).ofLp := by
  have hunit : IsUnit (sdpGramMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sdpGramMatrix_of_linearIndependent hA)
  rw [admmYUpdate_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- Normal-equation identity
$\mathcal{A}(\mathcal{A}^* y^{(k+1)}) = \sigma^{-1} b - \mathcal{A}(\sigma^{-1} X^{(k)} +
S^{(k)} - C)$ for the ADMM multiplier update. -/
theorem sdpForwardCLM_adjoint_admmYUpdate [DecidableEq ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n)
    (σ : ℝ) (X S : SymmFrobenius n) :
    sdpForwardCLM A ((sdpForwardCLM A).adjoint (admmYUpdate A b C σ X S)) =
      σ⁻¹ • b - sdpForwardCLM A (σ⁻¹ • X + S - C) := by
  rw [sdpForwardCLM_adjoint_apply, sdpGramMatrix_mulVec_admmYUpdate hA]; ext i; simp

/-- The ADMM dual slack iterate `S'` always belongs to `ProperCone.psdCone n`. -/
theorem admmSUpdate_mem_psdCone (A : ι → SymmFrobenius n) (C : SymmFrobenius n)
    (σ : ℝ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    admmSUpdate A C σ X y ∈ psdCone n := (psdCone n).proj_mem _

private lemma admmXUpdate_eq_smul_sub_proj (A : ι → SymmFrobenius n) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : σ ≠ 0) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    let Z := C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X
    admmXUpdate A C σ X y (admmSUpdate A C σ X y) = σ • ((psdCone n).proj Z - Z) := by
  intro Z; rw [admmXUpdate_def, admmSUpdate_def]
  have hdiff : (psdCone n).proj Z + (sdpForwardCLM A).adjoint y - C =
      ((psdCone n).proj Z - Z) - σ⁻¹ • X := by dsimp [Z]; abel
  rw [hdiff, smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul]; abel

/-- When `0 < σ`, the ADMM primal iterate `X'` always belongs to `ProperCone.psdCone n`. -/
theorem admmXUpdate_mem_psdCone (A : ι → SymmFrobenius n) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    admmXUpdate A C σ X y (admmSUpdate A C σ X y) ∈ psdCone n := by
  set Z := C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X
  rw [admmXUpdate_eq_smul_sub_proj A C hσ.ne' X y]
  have hneg : (psdCone n).proj Z - Z ∈ psdCone n := by
    rw [show (psdCone n).proj Z - Z = -(Z - (psdCone n).proj Z) by abel]
    exact mem_polar_psdCone_iff.mp ((psdCone n).sub_proj_mem_polar Z)
  exact (psdCone n).smul_mem hneg hσ.le

/-- Every ADMM step maintains exact complementarity `inner ℝ X' S' = 0` when `0 < σ`. -/
theorem admm_inner_eq_zero (A : ι → SymmFrobenius n) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    inner ℝ (admmXUpdate A C σ X y (admmSUpdate A C σ X y)) (admmSUpdate A C σ X y) = 0 := by
  set Z := C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X
  rw [admmXUpdate_eq_smul_sub_proj A C hσ.ne' X y, admmSUpdate_def]
  change inner ℝ (σ • ((psdCone n).proj Z - Z)) ((psdCone n).proj Z) = 0
  rw [show (psdCone n).proj Z - Z = -(Z - (psdCone n).proj Z) by abel, smul_neg, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, inner_sub_proj_self, mul_zero, neg_zero]

/-- Every ADMM step maintains exact matrix product complementarity
`X'.toMatrix * S'.toMatrix = 0` when `0 < σ`. -/
theorem admm_mul_eq_zero (A : ι → SymmFrobenius n) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    (admmXUpdate A C σ X y (admmSUpdate A C σ X y)).toMatrix *
        (admmSUpdate A C σ X y).toMatrix = 0 :=
  (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone (admmXUpdate_mem_psdCone A C hσ X y)
    (admmSUpdate_mem_psdCone A C σ X y)).mp (admm_inner_eq_zero A C hσ X y)

/-- The primal output of `admmStep` belongs to `ProperCone.psdCone n` when `0 < σ`. -/
theorem admmStep_fst_mem_psdCone [DecidableEq ι] (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).1 ∈ psdCone n :=
  admmStep_fst A b C σ state ▸ admmXUpdate_mem_psdCone A C hσ state.1 _

/-- The dual slack output of `admmStep` belongs to `ProperCone.psdCone n`. -/
theorem admmStep_snd_snd_mem_psdCone [DecidableEq ι] (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).2.2 ∈ psdCone n :=
  admmStep_snd_snd A b C σ state ▸ admmSUpdate_mem_psdCone A C σ state.1 _

/-- The primal and dual slack outputs of `admmStep` satisfy `inner ℝ X' S' = 0`. -/
theorem admmStep_inner_eq_zero [DecidableEq ι] (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    inner ℝ (admmStep A b C σ state).1 (admmStep A b C σ state).2.2 = 0 :=
  admmStep_fst A b C σ state ▸ admmStep_snd_snd A b C σ state ▸ admm_inner_eq_zero A C hσ state.1 _

/-- The primal and dual slack outputs of `admmStep` satisfy
`X'.toMatrix * S'.toMatrix = 0`. -/
theorem admmStep_mul_eq_zero [DecidableEq ι] (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmStep A b C σ state).1.toMatrix * (admmStep A b C σ state).2.2.toMatrix = 0 :=
  admmStep_fst A b C σ state ▸ admmStep_snd_snd A b C σ state ▸ admm_mul_eq_zero A C hσ state.1 _

/-- **ADMM primal residual identity**: when `{A i}` is linearly independent and `0 < σ`,
$\mathcal{A} X' - b = \sigma \, \mathcal{A}(S' - S)$. -/
theorem admm_primal_residual [DecidableEq ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    sdpForwardCLM A (admmStep A b C σ (X, y, S)).1 - b =
      σ • sdpForwardCLM A ((admmStep A b C σ (X, y, S)).2.2 - S) := by
  rw [admmStep_fst, admmStep_snd_snd, admmXUpdate_def]
  simp only [map_add, map_smul, map_sub, sdpForwardCLM_adjoint_admmYUpdate hA,
    show σ⁻¹ • X + S - C = σ⁻¹ • X + (S - C) by abel, smul_add, smul_sub, smul_smul,
    mul_inv_cancel₀ hσ.ne', one_smul]
  abel

/-- Every SDP KKT triple `(X, y, S)` is a fixed point of `admmStep` whenever `{A i}` is linearly
independent and `0 < σ`. -/
theorem admmStep_eq_self_of_isSdpKkt [DecidableEq ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) {b : EuclideanSpace ℝ ι} {C X S : SymmFrobenius n}
    {y : EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ) (hKkt : IsSdpKkt A b C X y S) :
    admmStep A b C σ (X, y, S) = (X, y, S) := by
  obtain ⟨hX, hS, hP, hD, hcs⟩ := isSdpKkt_iff.mp hKkt
  have hy' : admmYUpdate A b C σ X S = y := by
    rw [admmYUpdate_def]
    have hSC : S - C = -(sdpForwardCLM A).adjoint y := by rw [← hD]; abel
    have hrhs : σ⁻¹ • b.ofLp - (sdpForwardCLM A (σ⁻¹ • X + S - C)).ofLp =
        sdpGramMatrix A *ᵥ y.ofLp := by
      rw [show σ⁻¹ • X + S - C = σ⁻¹ • X + (S - C) by abel, hSC, map_add, map_smul, map_neg,
        hP, sdpForwardCLM_adjoint_apply]
      ext i; simp [sub_eq_add_neg]
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sdpGramMatrix_of_linearIndependent hA)
    rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hS' : admmSUpdate A C σ X y = S := by
    rw [admmSUpdate_def, eq_comm, eq_proj_iff]
    have hsub : C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X - S = -(σ⁻¹ • X) := by rw [← hD]; abel
    exact ⟨hS,
      by rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real, hcs, mul_zero, neg_zero],
      by rw [hsub, mem_polar_psdCone_iff, neg_neg]; exact (psdCone n).smul_mem hX (by positivity)⟩
  have hX' : admmXUpdate A C σ X y S = X := by
    rw [admmXUpdate_def, add_comm S _, hD, sub_self, smul_zero, add_zero]
  rw [admmStep_def]; dsimp only; rw [hy', hS', hX']

/-- **ADMM fixed-point equivalence**: when `{A i}` is linearly independent and `0 < σ`,
`admmStep A b C σ (X, y, S) = (X, y, S) ↔ IsSdpKkt A b C X y S`. -/
theorem admmStep_fixedPoint_iff_isSdpKkt [DecidableEq ι] {A : ι → SymmFrobenius n}
    (hA : LinearIndependent ℝ A) {b : EuclideanSpace ℝ ι} {C X S : SymmFrobenius n}
    {y : EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ) :
    admmStep A b C σ (X, y, S) = (X, y, S) ↔ IsSdpKkt A b C X y S := by
  refine ⟨fun hfix ↦ ?_, fun hKkt ↦ admmStep_eq_self_of_isSdpKkt hA hσ hKkt⟩
  have hXeq : (admmStep A b C σ (X, y, S)).1 = X := congrArg Prod.fst hfix
  have hyeq : (admmStep A b C σ (X, y, S)).2.1 = y := congrArg (fun p ↦ p.2.1) hfix
  have hSeq : (admmStep A b C σ (X, y, S)).2.2 = S := congrArg (fun p ↦ p.2.2) hfix
  have hP : sdpForwardCLM A X = b := by
    have hres := admm_primal_residual hA b C hσ X y S
    rwa [hXeq, hSeq, sub_self, map_zero, smul_zero, sub_eq_zero] at hres
  have hD : (sdpForwardCLM A).adjoint y + S = C := by
    have hXupd := hXeq
    rw [admmStep_fst, ← admmStep_snd_snd A b C σ (X, y, S),
      ← admmStep_snd_fst A b C σ (X, y, S), hyeq, hSeq, admmXUpdate_def, add_eq_left] at hXupd
    rw [add_comm]; exact sub_eq_zero.mp ((smul_eq_zero.mp hXupd).resolve_left hσ.ne')
  exact isSdpKkt_iff.mpr ⟨hXeq ▸ admmStep_fst_mem_psdCone A b C hσ (X, y, S),
    hSeq ▸ admmStep_snd_snd_mem_psdCone A b C σ (X, y, S), hP, hD,
    by have hcs := admmStep_inner_eq_zero A b C hσ (X, y, S); rwa [hXeq, hSeq] at hcs⟩

end ThreeStepAdmm

/-! ### 2. Inexact Composite-Filter ADMM Step Perturbation Analysis -/

section CompositeFilterAdmm

variable {n ι : Type*} [Fintype n] [Fintype ι]

private lemma norm_symmFrobenius_eq_frobNorm (X : SymmFrobenius n) :
    ‖X‖ = frobNorm X.toMatrix :=
  (sq_eq_sq₀ (norm_nonneg X) (frobNorm_nonneg X.toMatrix)).mp <| by
    rw [SymmFrobenius.norm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]

/-- Composite-filter approximate dual slack ADMM update, replacing `(psdCone n).proj` with
`compositeFilterProj fs M` on the symmetric matrix `C - A^* y - σ⁻¹ X`. -/
noncomputable def admmFilterSUpdate [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ ι) : SymmFrobenius n :=
  let Z := C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X
  SymmFrobenius.ofIsSymm (compositeFilterProj fs M Z.toMatrix)
    (Matrix.isHermitian_iff_isSymm.mp
      (isHermitian_compositeFilterProj Z.isHermitian_toMatrix fs M))

/-- Definitional unfolding of `admmFilterSUpdate`. -/
lemma admmFilterSUpdate_def [DecidableEq n] (fs : List ℝ[X]) (M : ℝ) (A : ι → SymmFrobenius n)
    (C : SymmFrobenius n) (σ : ℝ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    admmFilterSUpdate fs M A C σ X y = SymmFrobenius.ofIsSymm
      (compositeFilterProj fs M (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X).toMatrix)
      (Matrix.isHermitian_iff_isSymm.mp (isHermitian_compositeFilterProj
        (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X).isHermitian_toMatrix fs M)) := by rfl

/-- Underlying matrix of `admmFilterSUpdate`. -/
@[simp, grind =] lemma toMatrix_admmFilterSUpdate [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ) (X : SymmFrobenius n)
    (y : EuclideanSpace ℝ ι) :
    (admmFilterSUpdate fs M A C σ X y).toMatrix =
      compositeFilterProj fs M (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X).toMatrix := by rfl

/-- One iteration `(X, y, S) ↦ (X_filt, y', S_filt)` of the composite-filter ADMM warm-start
step. -/
noncomputable def admmFilterStep [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n :=
  let y' := admmYUpdate A b C σ state.1 state.2.2
  let S' := admmFilterSUpdate fs M A C σ state.1 y'
  (admmXUpdate A C σ state.1 y' S', y', S')

/-- Definitional unfolding of `admmFilterStep`. -/
lemma admmFilterStep_def [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    admmFilterStep fs M A b C σ state =
      let y' := admmYUpdate A b C σ state.1 state.2.2
      let S' := admmFilterSUpdate fs M A C σ state.1 y'
      (admmXUpdate A C σ state.1 y' S', y', S') := by rfl

/-- Primal output component of `admmFilterStep`. -/
@[simp] lemma admmFilterStep_fst [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmFilterStep fs M A b C σ state).1 = admmXUpdate A C σ state.1
      (admmYUpdate A b C σ state.1 state.2.2)
      (admmFilterSUpdate fs M A C σ state.1 (admmYUpdate A b C σ state.1 state.2.2)) := by rfl

/-- Dual multiplier output component of `admmFilterStep` (identical to `admmStep`). -/
@[simp] lemma admmFilterStep_snd_fst [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmFilterStep fs M A b C σ state).2.1 = admmYUpdate A b C σ state.1 state.2.2 := by rfl

/-- Dual slack output component of `admmFilterStep`. -/
@[simp] lemma admmFilterStep_snd_snd [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n) (σ : ℝ)
    (state : SymmFrobenius n × EuclideanSpace ℝ ι × SymmFrobenius n) :
    (admmFilterStep fs M A b C σ state).2.2 =
      admmFilterSUpdate fs M A C σ state.1 (admmYUpdate A b C σ state.1 state.2.2) := by rfl

/-- Frobenius norm perturbation bound between the composite-filter dual slack update and the exact
PSD-cone projection update when `l2OpNorm (C - A^* y - σ⁻¹ X).toMatrix ≤ M` (`0 < M`). -/
theorem norm_admmFilterSUpdate_sub_admmSUpdate_le [DecidableEq n] (fs : List ℝ[X]) {M : ℝ}
    (hM : 0 < M) (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (σ : ℝ)
    (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι)
    (hbound : l2OpNorm (C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X).toMatrix ≤ M) :
    ‖admmFilterSUpdate fs M A C σ X y - admmSUpdate A C σ X y‖ ≤
      √(Fintype.card n : ℝ) * (M * compReluLoss fs) := by
  set Z := C - (sdpForwardCLM A).adjoint y - σ⁻¹ • X
  rw [norm_symmFrobenius_eq_frobNorm, map_sub, toMatrix_admmFilterSUpdate, admmSUpdate_def,
    ← psdConeProj_eq_properConeProj Z]
  exact frobNorm_compositeFilterProj_sub_psdConeProj_le Z.isHermitian_toMatrix hM hbound fs

/-- Frobenius norm perturbation bound between the composite-filter primal update and the exact
ADMM primal update. -/
theorem norm_admmFilterStep_fst_sub_le [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) {M : ℝ}
    (hM : 0 < M) (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n)
    (σ : ℝ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n)
    (hbound : l2OpNorm
      (C - (sdpForwardCLM A).adjoint (admmYUpdate A b C σ X S) - σ⁻¹ • X).toMatrix ≤ M) :
    ‖(admmFilterStep fs M A b C σ (X, y, S)).1 - (admmStep A b C σ (X, y, S)).1‖ ≤
      |σ| * (√(Fintype.card n : ℝ) * (M * compReluLoss fs)) := by
  set y' := admmYUpdate A b C σ X S
  have hdiff : (admmFilterStep fs M A b C σ (X, y, S)).1 - (admmStep A b C σ (X, y, S)).1 =
      σ • (admmFilterSUpdate fs M A C σ X y' - admmSUpdate A C σ X y') := by
    simp only [admmFilterStep_fst, admmStep_fst, admmXUpdate_def]
    rw [show (X + σ • (admmFilterSUpdate fs M A C σ X y' + (sdpForwardCLM A).adjoint y' - C)) -
        (X + σ • (admmSUpdate A C σ X y' + (sdpForwardCLM A).adjoint y' - C)) =
        σ • ((admmFilterSUpdate fs M A C σ X y' + (sdpForwardCLM A).adjoint y' - C) -
          (admmSUpdate A C σ X y' + (sdpForwardCLM A).adjoint y' - C)) by module]
    congr 1; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_admmFilterSUpdate_sub_admmSUpdate_le fs hM A C σ X y' hbound) (abs_nonneg σ)

/-- **Inexact ADMM primal residual identity**: even with composite-filter projection in place of
exact EVD, $\mathcal{A} X_{\mathrm{filt}}' - b = \sigma \, \mathcal{A}(S_{\mathrm{filt}}' - S)$.
-/
theorem admmFilterStep_primal_residual [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) (M : ℝ)
    {A : ι → SymmFrobenius n} (hA : LinearIndependent ℝ A) (b : EuclideanSpace ℝ ι)
    (C : SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι)
    (S : SymmFrobenius n) :
    sdpForwardCLM A (admmFilterStep fs M A b C σ (X, y, S)).1 - b =
      σ • sdpForwardCLM A ((admmFilterStep fs M A b C σ (X, y, S)).2.2 - S) := by
  rw [admmFilterStep_fst, admmFilterStep_snd_snd, admmXUpdate_def]
  simp only [map_add, map_smul, map_sub, sdpForwardCLM_adjoint_admmYUpdate hA,
    show σ⁻¹ • X + S - C = σ⁻¹ • X + (S - C) by abel, smul_add, smul_sub, smul_smul,
    mul_inv_cancel₀ hσ.ne', one_smul]
  abel

/-- **Complementarity perturbation bound for composite-filter ADMM**: when `0 < σ` and
`l2OpNorm (C - A^* y' - σ⁻¹ X).toMatrix ≤ M`, the inner product `inner ℝ X_filt' S_filt'` is
bounded linearly in `compReluLoss fs`. -/
theorem abs_inner_admmFilterStep_le [DecidableEq ι] [DecidableEq n] (fs : List ℝ[X]) {M : ℝ}
    (hM : 0 < M) (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C : SymmFrobenius n)
    {σ : ℝ} (hσ : 0 < σ) (X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n)
    (hbound : l2OpNorm
      (C - (sdpForwardCLM A).adjoint (admmYUpdate A b C σ X S) - σ⁻¹ • X).toMatrix ≤ M) :
    |inner ℝ (admmFilterStep fs M A b C σ (X, y, S)).1
        (admmFilterStep fs M A b C σ (X, y, S)).2.2| ≤
      (‖(admmFilterStep fs M A b C σ (X, y, S)).1‖ + σ * ‖(admmStep A b C σ (X, y, S)).2.2‖) *
        (√(Fintype.card n : ℝ) * (M * compReluLoss fs)) := by
  set stF := admmFilterStep fs M A b C σ (X, y, S)
  set stE := admmStep A b C σ (X, y, S)
  set ΔS := stF.2.2 - stE.2.2
  have hS_split : stF.2.2 = stE.2.2 + ΔS := by dsimp only [ΔS]; abel
  have hX_split : stF.1 = stE.1 + σ • ΔS := by
    dsimp only [ΔS, stF, stE]
    simp only [admmFilterStep_fst, admmStep_fst, admmFilterStep_snd_snd, admmStep_snd_snd,
      admmXUpdate_def]
    module
  have hcs0 : inner ℝ stE.1 stE.2.2 = 0 := admmStep_inner_eq_zero A b C hσ (X, y, S)
  have hdecomp : inner ℝ stF.1 stF.2.2 = inner ℝ stF.1 ΔS + σ * inner ℝ ΔS stE.2.2 := by
    calc inner ℝ stF.1 stF.2.2
        = inner ℝ stF.1 (stE.2.2 + ΔS) := by rw [hS_split]
      _ = inner ℝ stF.1 stE.2.2 + inner ℝ stF.1 ΔS := inner_add_right _ _ _
      _ = inner ℝ (stE.1 + σ • ΔS) stE.2.2 + inner ℝ stF.1 ΔS := by rw [hX_split]
      _ = (inner ℝ stE.1 stE.2.2 + σ * inner ℝ ΔS stE.2.2) + inner ℝ stF.1 ΔS := by
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      _ = inner ℝ stF.1 ΔS + σ * inner ℝ ΔS stE.2.2 := by rw [hcs0, zero_add, add_comm]
  have hΔS : ‖ΔS‖ ≤ √(Fintype.card n : ℝ) * (M * compReluLoss fs) :=
    norm_admmFilterSUpdate_sub_admmSUpdate_le fs hM A C σ X (admmYUpdate A b C σ X S) hbound
  calc |inner ℝ stF.1 stF.2.2|
      = |inner ℝ stF.1 ΔS + σ * inner ℝ ΔS stE.2.2| := by rw [hdecomp]
    _ ≤ |inner ℝ stF.1 ΔS| + |σ * inner ℝ ΔS stE.2.2| := abs_add_le _ _
    _ = |inner ℝ stF.1 ΔS| + σ * |inner ℝ ΔS stE.2.2| := by rw [abs_mul, abs_of_pos hσ]
    _ ≤ ‖stF.1‖ * ‖ΔS‖ + σ * (‖ΔS‖ * ‖stE.2.2‖) := by
          gcongr
          · exact abs_real_inner_le_norm stF.1 ΔS
          · exact abs_real_inner_le_norm ΔS stE.2.2
    _ = (‖stF.1‖ + σ * ‖stE.2.2‖) * ‖ΔS‖ := by ring
    _ ≤ (‖stF.1‖ + σ * ‖stE.2.2‖) * (√(Fintype.card n : ℝ) * (M * compReluLoss fs)) := by
          gcongr

end CompositeFilterAdmm

/-! ### 3. Minimum Eigenvalue, KKT Residuals, and Literal-Formula Counterexample -/

section MinEig

variable {n : Type*} [Fintype n] [Nonempty n]

/-- Smallest eigenvalue $\lambda_{\min}(X)$ of `X : Matrix.SymmFrobenius n` (`Nonempty n`). -/
noncomputable def symmMinEig (X : SymmFrobenius n) : ℝ := by
  classical
  exact X.isHermitian_toMatrix.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `symmMinEig`. -/
lemma symmMinEig_def (X : SymmFrobenius n) : let _ := Classical.decEq n
    symmMinEig X = X.isHermitian_toMatrix.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by rfl

/-- Agreement of `symmMinEig X` with `IsHermitian.eigenvalues₀` for any `[DecidableEq n]`. -/
theorem symmMinEig_eq_eigenvalues₀ [DecidableEq n] (X : SymmFrobenius n) :
    symmMinEig X = X.isHermitian_toMatrix.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  dsimp only [symmMinEig]
  exact congrArg (fun d : DecidableEq n ↦
    @Matrix.IsHermitian.eigenvalues₀ ℝ _ n _ X.toMatrix d X.isHermitian_toMatrix
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) (Subsingleton.elim _ _)

/-- The smallest eigenvalue of `0 : Matrix.SymmFrobenius n` is `0`. -/
@[simp] theorem symmMinEig_zero : symmMinEig (0 : SymmFrobenius n) = 0 := by
  classical
  rw [symmMinEig_eq_eigenvalues₀]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let v : EuclideanSpace ℝ n := EuclideanSpace.single i₀ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hlo :=
    (0 : SymmFrobenius n).isHermitian_toMatrix.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
      v
  have hzero : (0 : SymmFrobenius n).toMatrix.toEuclideanLin v = 0 := by simp [map_zero]
  rw [hv, one_pow, mul_one, hzero, inner_zero_right] at hlo
  exact le_antisymm hlo (Matrix.PosSemidef.eigenvalues₀_nonneg Matrix.PosSemidef.zero _)

/-- Nonnegativity of `symmMinEig X` characterizes `X ∈ ProperCone.psdCone n`. -/
theorem symmMinEig_nonneg_iff_mem_psdCone {X : SymmFrobenius n} :
    0 ≤ symmMinEig X ↔ X ∈ psdCone n := by
  classical
  rw [symmMinEig_eq_eigenvalues₀, mem_psdCone_iff]
  refine ⟨fun h ↦ ?_, fun hX ↦ hX.eigenvalues₀_nonneg _⟩
  rw [SymmFrobenius.posSemidef_toMatrix_iff]
  exact fun v ↦ (mul_nonneg h (sq_nonneg _)).trans
    (X.isHermitian_toMatrix.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v)

/-- Strict positivity of `symmMinEig X` characterizes membership in
`interior (ProperCone.psdCone n)`. -/
theorem symmMinEig_pos_iff_mem_interior_psdCone {X : SymmFrobenius n} :
    0 < symmMinEig X ↔ X ∈ interior (psdCone n : Set (SymmFrobenius n)) := by
  classical
  rw [symmMinEig_eq_eigenvalues₀, mem_interior_psdCone_iff]
  refine ⟨fun h ↦ X.isHermitian_toMatrix.posDef_of_eigenvalues₀_last_pos h, fun hpd ↦ ?_⟩
  rw [← X.isHermitian_toMatrix.eigenvalues_apply_equivOfCardEq]; exact hpd.eigenvalues_pos _

end MinEig

section KktResiduals

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Primal feasibility residual $\lVert \mathcal{A} X - b \rVert_2 / (1 + \lVert b \rVert_2)$. -/
noncomputable def etaPrimal (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (X : SymmFrobenius n) : ℝ := ‖sdpForwardCLM A X - b‖ / (1 + ‖b‖)

/-- Definitional unfolding of `etaPrimal`. -/
lemma etaPrimal_def (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (X : SymmFrobenius n) :
    etaPrimal A b X = ‖sdpForwardCLM A X - b‖ / (1 + ‖b‖) := by rfl

/-- Dual feasibility residual
$\lVert \mathcal{A}^* y + S - C \rVert_{\mathrm{F}} / (1 + \lVert C \rVert_{\mathrm{F}})$. -/
noncomputable def etaDual (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (y : EuclideanSpace ℝ ι)
    (S : SymmFrobenius n) : ℝ := ‖(sdpForwardCLM A).adjoint y + S - C‖ / (1 + ‖C‖)

/-- Definitional unfolding of `etaDual`. -/
lemma etaDual_def (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (y : EuclideanSpace ℝ ι)
    (S : SymmFrobenius n) :
    etaDual A C y S = ‖(sdpForwardCLM A).adjoint y + S - C‖ / (1 + ‖C‖) := by rfl

/-- Duality gap residual
$|\langle C, X \rangle - \langle b, y \rangle| /
(1 + |\langle C, X \rangle| + |\langle b, y \rangle|)$. -/
noncomputable def etaGap (b : EuclideanSpace ℝ ι) (C X : SymmFrobenius n)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  |inner ℝ C X - inner ℝ b y| / (1 + |inner ℝ C X| + |inner ℝ b y|)

/-- Definitional unfolding of `etaGap`. -/
lemma etaGap_def (b : EuclideanSpace ℝ ι) (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    etaGap b C X y = |inner ℝ C X - inner ℝ b y| / (1 + |inner ℝ C X| + |inner ℝ b y|) := by rfl

/-- Eigenvalue-free KKT residual surrogate `max etaPrimal (max etaDual etaGap)`. -/
noncomputable def etaSurrogate (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) : ℝ :=
  max (etaPrimal A b X) (max (etaDual A C y S) (etaGap b C X y))

/-- Definitional unfolding of `etaSurrogate`. -/
lemma etaSurrogate_def (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    etaSurrogate A b C X y S =
      max (etaPrimal A b X) (max (etaDual A C y S) (etaGap b C X y)) := by rfl

/-- `etaPrimal` is nonnegative. -/
theorem etaPrimal_nonneg (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (X : SymmFrobenius n) : 0 ≤ etaPrimal A b X := by rw [etaPrimal_def]; positivity

/-- `etaDual` is nonnegative. -/
theorem etaDual_nonneg (A : ι → SymmFrobenius n) (C : SymmFrobenius n) (y : EuclideanSpace ℝ ι)
    (S : SymmFrobenius n) : 0 ≤ etaDual A C y S := by rw [etaDual_def]; positivity

/-- `etaGap` is nonnegative. -/
theorem etaGap_nonneg (b : EuclideanSpace ℝ ι) (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) :
    0 ≤ etaGap b C X y := by rw [etaGap_def]; positivity

/-- `etaSurrogate` is nonnegative. -/
theorem etaSurrogate_nonneg (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    0 ≤ etaSurrogate A b C X y S := le_max_of_le_left (etaPrimal_nonneg A b X)

variable [Nonempty n]

/-- Repaired KKT residual `η` using $\max\{0, -\lambda_{\min}(X)\} / (1 + \lVert b \rVert_2)$
and $\max\{0, -\lambda_{\min}(S)\} / (1 + \lVert C \rVert_{\mathrm{F}})$. -/
noncomputable def kktResidual (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) : ℝ :=
  max (etaSurrogate A b C X y S)
    (max (max 0 (-symmMinEig X) / (1 + ‖b‖)) (max 0 (-symmMinEig S) / (1 + ‖C‖)))

/-- Definitional unfolding of `kktResidual`. -/
lemma kktResidual_def (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι) (C X : SymmFrobenius n)
    (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    kktResidual A b C X y S = max (etaSurrogate A b C X y S)
      (max (max 0 (-symmMinEig X) / (1 + ‖b‖)) (max 0 (-symmMinEig S) / (1 + ‖C‖))) := by rfl

/-- Literal source expression for `η` using $\min\{0, \lambda_{\min}(\cdot)\}$ inside $\max$. -/
noncomputable def literalKktResidual (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) : ℝ :=
  max (etaSurrogate A b C X y S)
    (max (min 0 (symmMinEig X) / (1 + ‖b‖)) (min 0 (symmMinEig S) / (1 + ‖C‖)))

/-- Definitional unfolding of `literalKktResidual`. -/
lemma literalKktResidual_def (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    literalKktResidual A b C X y S = max (etaSurrogate A b C X y S)
      (max (min 0 (symmMinEig X) / (1 + ‖b‖)) (min 0 (symmMinEig S) / (1 + ‖C‖))) := by rfl

/-- `kktResidual` is nonnegative. -/
theorem kktResidual_nonneg (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    0 ≤ kktResidual A b C X y S := le_max_of_le_left (etaSurrogate_nonneg A b C X y S)

/-- `etaSurrogate` always bounds `kktResidual` from below. -/
theorem etaSurrogate_le_kktResidual (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    etaSurrogate A b C X y S ≤ kktResidual A b C X y S := le_max_left _ _

/-- On positive semidefinite iterates `X, S ∈ ProperCone.psdCone n`, `etaSurrogate` equals
`kktResidual`. -/
theorem etaSurrogate_eq_kktResidual_of_mem_psdCone (A : ι → SymmFrobenius n)
    (b : EuclideanSpace ℝ ι) {C X S : SymmFrobenius n} (y : EuclideanSpace ℝ ι)
    (hX : X ∈ psdCone n) (hS : S ∈ psdCone n) :
    etaSurrogate A b C X y S = kktResidual A b C X y S := by
  have hXnn := neg_nonpos.mpr (symmMinEig_nonneg_iff_mem_psdCone.mpr hX)
  have hSnn := neg_nonpos.mpr (symmMinEig_nonneg_iff_mem_psdCone.mpr hS)
  rw [kktResidual_def, max_eq_left hXnn, max_eq_left hSnn, zero_div, zero_div, max_self,
    max_eq_left (etaSurrogate_nonneg A b C X y S)]

/-- Because `min 0 (symmMinEig ·) ≤ 0` while `0 ≤ etaSurrogate`, `literalKktResidual` identically
equals `etaSurrogate`. -/
theorem literalKktResidual_eq_etaSurrogate (A : ι → SymmFrobenius n) (b : EuclideanSpace ℝ ι)
    (C X : SymmFrobenius n) (y : EuclideanSpace ℝ ι) (S : SymmFrobenius n) :
    literalKktResidual A b C X y S = etaSurrogate A b C X y S := by
  have hXle : min 0 (symmMinEig X) / (1 + ‖b‖) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (by positivity)
  have hSle : min 0 (symmMinEig S) / (1 + ‖C‖) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (by positivity)
  rw [literalKktResidual_def, max_eq_left (le_trans (max_le hXle hSle)
    (etaSurrogate_nonneg A b C X y S))]

private lemma nonneg_of_div_pos_le_zero {a d : ℝ} (hd : 0 < d) (h : a / d ≤ 0) : a ≤ 0 :=
  ((div_le_iff₀ hd).mp h).trans_eq (zero_mul d)

/-- Exact characterization of SDP KKT optimality by `kktResidual A b C X y S = 0`. -/
theorem kktResidual_eq_zero_iff_isSdpKkt {A : ι → SymmFrobenius n} {b : EuclideanSpace ℝ ι}
    {C X S : SymmFrobenius n} {y : EuclideanSpace ℝ ι} :
    kktResidual A b C X y S = 0 ↔ IsSdpKkt A b C X y S := by
  have hbpos : 0 < 1 + ‖b‖ := by positivity
  have hCpos : 0 < 1 + ‖C‖ := by positivity
  have hgpos : 0 < 1 + |inner ℝ C X| + |inner ℝ b y| := by positivity
  refine ⟨fun hzero ↦ ?_, fun hKkt ↦ ?_⟩
  · have hle : kktResidual A b C X y S ≤ 0 := hzero.le
    rw [kktResidual_def, etaSurrogate_def] at hle
    have hP : sdpForwardCLM A X = b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonneg_of_div_pos_le_zero hbpos ((le_max_left _ _).trans ((le_max_left _ _).trans hle)))
      (norm_nonneg _)))
    have hD : (sdpForwardCLM A).adjoint y + S = C := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonneg_of_div_pos_le_zero hCpos
        (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hle)))
      (norm_nonneg _)))
    have h3 := nonneg_of_div_pos_le_zero hgpos
      (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hle))
    have h4 := nonneg_of_div_pos_le_zero hbpos
      ((le_max_left _ _).trans ((le_max_right _ _).trans hle))
    have h5 := nonneg_of_div_pos_le_zero hCpos
      ((le_max_right _ _).trans ((le_max_right _ _).trans hle))
    exact isSdpKkt_iff.mpr
      ⟨symmMinEig_nonneg_iff_mem_psdCone.mp (neg_nonpos.mp ((le_max_right 0 _).trans h4)),
        symmMinEig_nonneg_iff_mem_psdCone.mp (neg_nonpos.mp ((le_max_right 0 _).trans h5)),
        hP, hD, (sdp_duality_gap_eq hP hD).symm.trans (abs_nonpos_iff.mp h3)⟩
  · obtain ⟨hXmem, hSmem, hP, hD, hcs⟩ := isSdpKkt_iff.mp hKkt
    rw [← etaSurrogate_eq_kktResidual_of_mem_psdCone A b y hXmem hSmem, etaSurrogate_def,
      etaPrimal_def, etaDual_def, etaGap_def, hP, hD, sdp_duality_gap_eq hP hD, hcs]
    simp only [sub_self, norm_zero, abs_zero, zero_div, max_self]

end KktResiduals

/-! ### 4. Counterexample for Literal Formula and Positive `Fin 2` Witness -/

section Witnesses

private noncomputable def finTwoId : SymmFrobenius (Fin 2) :=
  SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one

private noncomputable def finTwoDiag (a b : ℝ) : SymmFrobenius (Fin 2) :=
  SymmFrobenius.ofIsSymm (Matrix.diagonal ![a, b])
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_diagonal ![a, b]))

private lemma fin_one_unique_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Fin 1 → E} (hA0 : A 0 ≠ 0) : LinearIndependent ℝ A := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_one] at hc
  exact (Fin.eq_zero i) ▸ (smul_eq_zero.mp hc).resolve_right hA0

private lemma finTwoId_ne_zero : finTwoId ≠ 0 := fun h0 ↦ by
  have h00 : finTwoId.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
  simp [finTwoId] at h00

private lemma finTwoDiag_ne_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) : finTwoDiag a b ≠ 0 := fun h0 ↦ by
  have hdiag : ∀ i : Fin 2, (finTwoDiag a b).toMatrix i i = 0 := fun i ↦ by rw [h0, map_zero]; rfl
  rcases hab with ha | hb
  · exact ha (by simpa [finTwoDiag] using hdiag 0)
  · exact hb (by simpa [finTwoDiag] using hdiag 1)

private lemma symmMinEig_diag_fin_two_of_right_le {a b : ℝ} (hba : b ≤ a) :
    symmMinEig (finTwoDiag a b) = b := by
  rw [symmMinEig_eq_eigenvalues₀ (finTwoDiag a b)]
  have hlo : b ≤ (finTwoDiag a b).isHermitian_toMatrix.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    simpa [finTwoDiag] using
      Matrix.le_eigenvalues₀_last_diagonal (d := ![a, b]) (fun i ↦ by fin_cases i <;> simp [hba])
  have hup : (finTwoDiag a b).isHermitian_toMatrix.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ b := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hDe₁ : (finTwoDiag a b).toMatrix.toEuclideanLin e₁ = b • e₁ := by
      ext j; fin_cases j <;> simp [finTwoDiag, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hray :=
      (finTwoDiag a b).isHermitian_toMatrix.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
    rwa [he₁, one_pow, mul_one, hDe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁,
      one_pow, mul_one] at hray
  exact le_antisymm hup hlo

/-- **Literal KKT residual counterexample on `Fin 2`**: on the SDP with `ι = Fin 1`,
$A_0 = I_2$ (linearly independent), $b = 0$, $C = I_2$, the indefinite matrix
$X = \mathrm{diag}(1, -1)$ with $y = 1$, $S = 0$ satisfies $\mathcal{A} X = b$,
$\mathcal{A}^* y + S = C$, and zero duality gap, yet $X \notin \mathbb{S}_+^2$ and
`¬ IsSdpKkt A b C X y S`. `kktResidual` equals `1` (`> 0`), while `literalKktResidual` is `0`. -/
theorem literalKktResidual_indefinite_fin_two_counterexample :
    let I₂ := SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    let A : Fin 1 → SymmFrobenius (Fin 2) := fun _ ↦ I₂
    let b : EuclideanSpace ℝ (Fin 1) := 0; let C := I₂
    let X := SymmFrobenius.ofIsSymm (Matrix.diagonal ![(1 : ℝ), -1])
      (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_diagonal ![1, -1]))
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let S : SymmFrobenius (Fin 2) := 0
    LinearIndependent ℝ A ∧ sdpForwardCLM A X = b ∧ (sdpForwardCLM A).adjoint y + S = C ∧
      inner ℝ C X - inner ℝ b y = 0 ∧ X ∉ psdCone (Fin 2) ∧ ¬ IsSdpKkt A b C X y S ∧
      kktResidual A b C X y S = 1 ∧ 0 < kktResidual A b C X y S ∧
      literalKktResidual A b C X y S = 0 := by
  dsimp only
  let A : Fin 1 → SymmFrobenius (Fin 2) := fun _ ↦ finTwoId
  let b : EuclideanSpace ℝ (Fin 1) := 0; let C := finTwoId; let X := finTwoDiag 1 (-1)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let S : SymmFrobenius (Fin 2) := 0
  have hCX : inner ℝ C X = 0 := by
    rw [SymmFrobenius.inner_eq_trace_mul]; simp [C, finTwoId, X, finTwoDiag, Matrix.trace]
  have hP : sdpForwardCLM A X = b := by
    ext i; rw [Fin.eq_zero i, sdpForwardCLM_apply, WithLp.ofLp_toLp]; simpa [A, C, b] using hCX
  have hD : (sdpForwardCLM A).adjoint y + S = C := by
    rw [adjoint_sdpForwardCLM_apply, Fin.sum_univ_one]; simp [y, A, C, S]
  have hgap : inner ℝ C X - inner ℝ b y = 0 := by rw [hCX]; simp [b]
  have hXmin : symmMinEig X = -1 :=
    symmMinEig_diag_fin_two_of_right_le (show (-1 : ℝ) ≤ 1 by norm_num)
  have hXnot : X ∉ psdCone (Fin 2) :=
    fun hm ↦ by linarith [symmMinEig_nonneg_iff_mem_psdCone.mpr hm]
  have hsurr : etaSurrogate A b C X y S = 0 := by
    rw [etaSurrogate_def, etaPrimal_def, etaDual_def, etaGap_def, hP, hD, hgap]
    simp only [sub_self, norm_zero, abs_zero, zero_div, max_self]
  have hkktRes : kktResidual A b C X y S = 1 := by
    rw [kktResidual_def, hsurr, hXmin, symmMinEig_zero]; simp [b]
  exact ⟨fin_one_unique_linearIndependent finTwoId_ne_zero, hP, hD, hgap, hXnot,
    fun hk ↦ hXnot (isSdpKkt_iff.mp hk).1, hkktRes,
    show 0 < kktResidual A b C X y S by rw [hkktRes]; exact zero_lt_one,
    show literalKktResidual A b C X y S = 0 by rw [literalKktResidual_eq_etaSurrogate, hsurr]⟩

/-- **Positive `Fin 2` SDP and ADMM non-vacuity witness**: on the SDP with `n = Fin 2`,
`ι = Fin 1`, $A_0 = I_2$, $b = (2)$, $C = I_2$:
1. `(X*, y*, S*) = (I_2, (1), 0)` satisfies `IsSdpKkt`, `kktResidual = 0`, and is a fixed point of
   `admmStep` with `σ = 1`.
2. Starting from `(diag(4, 0), (0), 0)` with `σ = 1`, `admmStep` yields a distinct iterate
   `(diag(3, 0), (0), diag(0, 1))` with `X' ≠ 0`, `S' ≠ 0`, `X', S' ∈ psdCone (Fin 2)`, and
   `X'.toMatrix * S'.toMatrix = 0`. -/
theorem sdp_admm_positive_fin_two_witness :
    let I₂ := SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    let A : Fin 1 → SymmFrobenius (Fin 2) := fun _ ↦ I₂
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let C := I₂; let Xstar := I₂; let ystar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Sstar : SymmFrobenius (Fin 2) := 0
    let X₀ := SymmFrobenius.ofIsSymm (Matrix.diagonal ![(4 : ℝ), 0])
      (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_diagonal ![4, 0]))
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0; let S₀ : SymmFrobenius (Fin 2) := 0
    let step := admmStep A b C 1 (X₀, y₀, S₀)
    LinearIndependent ℝ A ∧ IsSdpKkt A b C Xstar ystar Sstar ∧
      kktResidual A b C Xstar ystar Sstar = 0 ∧
      admmStep A b C 1 (Xstar, ystar, Sstar) = (Xstar, ystar, Sstar) ∧
      step ≠ (X₀, y₀, S₀) ∧ step.1 ∈ psdCone (Fin 2) ∧ step.2.2 ∈ psdCone (Fin 2) ∧
      step.1 ≠ 0 ∧ step.2.2 ≠ 0 ∧ step.1.toMatrix * step.2.2.toMatrix = 0 := by
  dsimp only
  let A : Fin 1 → SymmFrobenius (Fin 2) := fun _ ↦ finTwoId
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]; let C := finTwoId
  let ystar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let X₀ := finTwoDiag 4 0; let S1 := finTwoDiag 0 1; let X1 := finTwoDiag 3 0
  have hA : LinearIndependent ℝ A := fin_one_unique_linearIndependent finTwoId_ne_zero
  have hkkt : IsSdpKkt A b C finTwoId ystar 0 := by
    refine isSdpKkt_iff.mpr ⟨mem_psdCone_iff.mpr Matrix.PosSemidef.one,
      (psdCone (Fin 2)).zero_mem, ?_, ?_, by simp⟩
    · ext i; rw [Fin.eq_zero i, sdpForwardCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        SymmFrobenius.inner_eq_trace_mul]; simp [A, finTwoId, Matrix.trace]
    · rw [adjoint_sdpForwardCLM_apply, Fin.sum_univ_one]; simp [ystar, A, C]
  have hy' : admmYUpdate A b C 1 X₀ 0 = 0 := by
    rw [admmYUpdate_def, show (1 : ℝ)⁻¹ • b.ofLp -
        (sdpForwardCLM A ((1 : ℝ)⁻¹ • X₀ + 0 - C)).ofLp = 0 by
      ext i; rw [Fin.eq_zero i, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, inv_one, one_smul,
        sdpForwardCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, SymmFrobenius.inner_eq_trace_mul]
      simp only [A, finTwoId, X₀, finTwoDiag, C, one_smul, add_zero, map_sub,
        SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_diagonal,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]; norm_num, Matrix.mulVec_zero]; rfl
  have hS' : admmSUpdate A C 1 X₀ 0 = S1 := by
    rw [admmSUpdate_def, map_zero, sub_zero, inv_one, one_smul, eq_comm, eq_proj_iff]
    have hZsub : C - X₀ - S1 = -X1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, finTwoId, X₀, S1, X1, finTwoDiag]; norm_num
    exact ⟨mem_psdCone_iff.mpr (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num),
      by rw [hZsub, inner_neg_left, SymmFrobenius.inner_eq_trace_mul]
         simp [S1, X1, finTwoDiag, Matrix.trace, Fin.sum_univ_two],
      by rw [hZsub, mem_polar_psdCone_iff, neg_neg, mem_psdCone_iff]
         exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  have hX' : admmXUpdate A C 1 X₀ 0 S1 = X1 := by
    rw [admmXUpdate_def, map_zero, add_zero, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, finTwoId, X₀, S1, X1, finTwoDiag]; norm_num
  have hstep_fst : (admmStep A b C 1 (X₀, 0, 0)).1 = X1 := by rw [admmStep_fst, hy', hS', hX']
  have hstep_snd : (admmStep A b C 1 (X₀, 0, 0)).2.2 = S1 := by rw [admmStep_snd_snd, hy', hS']
  have hS1_ne : S1 ≠ 0 := finTwoDiag_ne_zero (Or.inr (by norm_num))
  exact ⟨hA, hkkt, kktResidual_eq_zero_iff_isSdpKkt.mpr hkkt,
    admmStep_eq_self_of_isSdpKkt hA zero_lt_one hkkt,
    fun heq ↦ hS1_ne (hstep_snd ▸ congrArg (fun p ↦ p.2.2) heq),
    admmStep_fst_mem_psdCone A b C zero_lt_one _, admmStep_snd_snd_mem_psdCone A b C 1 _,
    hstep_fst ▸ finTwoDiag_ne_zero (Or.inl (by norm_num)), hstep_snd ▸ hS1_ne,
    admmStep_mul_eq_zero A b C zero_lt_one _⟩

end Witnesses

end Papers.arxiv_2507_09165
