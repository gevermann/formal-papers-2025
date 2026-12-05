module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13012.Representer
public import Papers.arxiv_2507_13012.WolfeDual

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Decision Function, Alternating Projection Algorithm, and Convergence Theory

This module formalizes the Representer–Wolfe dual bridge, the nearest-hyperplane binary decision
function, the cyclic alternating projection algorithm, and its monotone objective convergence
theory from Section 3 of Zhuolin Du and Yisheng Song, *A Nonparallel Support Tensor Machine for
Binary Classification based Large Margin Distribution and Iterative Optimization*
(`arXiv:2507.13012v1`).

## Main declarations

* `Papers.arxiv_2507_13012.coeffSubObj_eq_canonPrimalObj`,
  `Papers.arxiv_2507_13012.isCoeffSubFeasible_iff_canon`,
  `Papers.arxiv_2507_13012.isCoeffSubOpt_iff_canon`,
  `Papers.arxiv_2507_13012.wolfeDual_coeffSubOpt`,
  `Papers.arxiv_2507_13012.wolfeDual_modeSubOpt_representer`: end-to-end bridge connecting
  Wolfe dual maximizers to coefficient-space, vectorized, and mode-`j` CP primal optimizers.
* `Papers.arxiv_2507_13012.hyperplaneDist`,
  `Papers.arxiv_2507_13012.hyperplaneDist_le_frobeniusNorm_sub`,
  `Papers.arxiv_2507_13012.exists_mem_hyperplane_frobeniusNorm_sub_eq`,
  `Papers.arxiv_2507_13012.testSampleKernelVec`,
  `Papers.arxiv_2507_13012.hyperplaneDist_cpTensor_eq_tilde`,
  `Papers.arxiv_2507_13012.hyperplaneDist_cpTensor_eq_coeff`,
  `Papers.arxiv_2507_13012.hyperplaneDist_cpTensor_sameSample`,
  `Papers.arxiv_2507_13012.hyperplaneDist_cpTensor_oppSample`,
  `Papers.arxiv_2507_13012.classifyTensor`,
  `Papers.arxiv_2507_13012.classifyTensor_cpTensor_eq_tilde`,
  `Papers.arxiv_2507_13012.classifyTensor_cpTensor_eq_coeff`: perpendicular Frobenius
  hyperplane distance and repaired binary decision rule in transformed and kernel-coefficient
  coordinates.
* `Papers.arxiv_2507_13012.marginGradTensor`,
  `Papers.arxiv_2507_13012.lmdPrimalObj_lower_bound`,
  `Papers.arxiv_2507_13012.exists_isModeSubOpt_unconditional`: uniform global lower bound and
  unconditional existence of mode-`j` CP subproblem minimizers.
* `Papers.arxiv_2507_13012.cyclicMode`,
  `Papers.arxiv_2507_13012.IsAlternatingProjectionSeq`,
  `Papers.arxiv_2507_13012.exists_isAlternatingProjectionSeq`,
  `Papers.arxiv_2507_13012.seqObj`,
  `Papers.arxiv_2507_13012.antitone_seqObj`,
  `Papers.arxiv_2507_13012.bddBelow_seqObj`,
  `Papers.arxiv_2507_13012.tendsto_seqObj`,
  `Papers.arxiv_2507_13012.tendsto_seqObj_mode`,
  `Papers.arxiv_2507_13012.tendsto_seqObj_sweep`,
  `Papers.arxiv_2507_13012.tendsto_seqObj_trueVar`,
  `Papers.arxiv_2507_13012.tendsto_seqObj_paperDiag`: cyclic alternating projection trajectories
  and monotone objective convergence for the full sequence, per-mode subsequences, and full-sweep
  subsequences.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Theorem 3.3 (L729–742): `hyperplaneDist`,
  `hyperplaneDist_le_frobeniusNorm_sub`, `exists_mem_hyperplane_frobeniusNorm_sub_eq`,
  `hyperplaneDist_cpTensor_eq_tilde`, `hyperplaneDist_cpTensor_eq_coeff`,
  `hyperplaneDist_cpTensor_sameSample`, `hyperplaneDist_cpTensor_oppSample`, `classifyTensor`,
  `classifyTensor_cpTensor_eq_tilde`, `classifyTensor_cpTensor_eq_coeff`.
* Algorithm 1 (L872–906): `cyclicMode`, `IsAlternatingProjectionSeq`,
  `exists_isAlternatingProjectionSeq`.
* Section 3.2 Theorem 3.1 (L936–980): `lmdPrimalObj_lower_bound`, `antitone_seqObj`,
  `bddBelow_seqObj`, `tendsto_seqObj`, `tendsto_seqObj_mode`, `tendsto_seqObj_sweep`,
  `tendsto_seqObj_trueVar`, `tendsto_seqObj_paperDiag`.
-/

public section

namespace Papers.arxiv_2507_13012

open scoped Matrix

/-! ### 1. Full Representer–Wolfe Dual Bridge -/

section RepresenterWolfeBridge
variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}
  (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)

/-- Reduced coefficient-space objective coincides with `canonPrimalObj`. -/
theorem coeffSubObj_eq_canonPrimalObj (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ =
      canonPrimalObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ := by
  rw [coeffSubObj_def, canonPrimalObj_def, smul_dotProduct, smul_eq_mul]
/-- Reduced coefficient-space feasibility coincides with `IsCanonPrimalFeasible`. -/
theorem isCoeffSubFeasible_iff_canon (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsCoeffSubFeasible X_vec Y_vec β ξ ↔ IsCanonPrimalFeasible (oppKernelMat X_vec Y_vec) β ξ := by
  rw [isCoeffSubFeasible_iff, isCanonPrimalFeasible_iff]
/-- Reduced coefficient-space optimality coincides with `IsCanonPrimalOpt`. -/
theorem isCoeffSubOpt_iff_canon (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ↔
      IsCanonPrimalOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack β ξ := by
  rw [isCoeffSubOpt_def, isCanonPrimalOpt_iff, isCoeffSubFeasible_iff_canon]
  exact and_congr_right fun _ ↦ forall₂_congr fun β' η ↦ imp_congr
    (isCoeffSubFeasible_iff_canon X_vec Y_vec β' η) (by simp only [coeffSubObj_eq_canonPrimalObj])
/-- Direct bridge between `IsCoeffSubOpt` and `IsCanonDualOpt`. -/
theorem wolfeDual_coeffSubOpt (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ)
    (hinj : Function.Injective (sampleMatrix X_vec Y_vec).mulVec) :
    (∃ (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ α : Fin m_opp → ℝ),
      IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ∧
      IsCanonDualOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α ∧
      β = (coeffHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
          ((oppKernelMat X_vec Y_vec)ᵀ *ᵥ ((lam_mean / (m_opp : ℝ)) • y_opp - α)) ∧
      coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ =
        canonDualObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) ∧
    (∀ (α : Fin m_opp → ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ),
      IsCanonDualOpt (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
        ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α →
      β = (coeffHessian X_vec Y_vec S c_reg lam_var)⁻¹ *ᵥ
          ((oppKernelMat X_vec Y_vec)ᵀ *ᵥ ((lam_mean / (m_opp : ℝ)) • y_opp - α)) →
      IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β
        (optSlack (oppKernelMat X_vec Y_vec *ᵥ β)) ∧
      coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β
          (optSlack (oppKernelMat X_vec Y_vec *ᵥ β)) =
        canonDualObj (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec)
          ((lam_mean / (m_opp : ℝ)) • y_opp) α - (1 / 2) * (((lam_mean / (m_opp : ℝ)) • y_opp) ⬝ᵥ
            (canonDualMat (coeffHessian X_vec Y_vec S c_reg lam_var) (oppKernelMat X_vec Y_vec) *ᵥ
              ((lam_mean / (m_opp : ℝ)) • y_opp)))) := by
  obtain ⟨⟨β, ξ, α, hP, hD, hβ, hgap⟩, hrec⟩ :=
    wolfeDual_coeffSpace X_vec Y_vec y_opp hS hc_reg hc_slack hlam_var lam_mean hinj
  refine ⟨⟨β, ξ, α, (isCoeffSubOpt_iff_canon ..).mpr hP, hD,
      hβ.trans (canonPrimalFromDual_def ..), (coeffSubObj_eq_canonPrimalObj ..).trans hgap⟩,
    fun α β hα hβ' ↦ ?_⟩
  obtain ⟨hP', hgap'⟩ := hrec α β hα (hβ'.trans (canonPrimalFromDual_def ..).symm)
  exact ⟨(isCoeffSubOpt_iff_canon ..).mpr hP', (coeffSubObj_eq_canonPrimalObj ..).trans hgap'⟩
end RepresenterWolfeBridge

/-- End-to-end dual-to-mode-factor recovery: any coefficient-space Wolfe dual maximizer `α`
recovers `β`, `w = V^{(j)} β`, `Uj = unvec(w) A^{-1/2}`, and `ξ`. -/
theorem wolfeDual_modeSubOpt_representer {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ)
    {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ}
    (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack) (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (hinj : Function.Injective (sampleMatrix (fun p ↦ tildeSampleVec U j (X_same p))
      (fun q ↦ tildeSampleVec U j (X_opp q))).mulVec) {α : Fin m_opp → ℝ}
    (hα : IsCanonDualOpt
      (coeffHessian (fun p ↦ tildeSampleVec U j (X_same p))
        (fun q ↦ tildeSampleVec U j (X_opp q)) S c_reg lam_var)
      (oppKernelMat (fun p ↦ tildeSampleVec U j (X_same p))
        (fun q ↦ tildeSampleVec U j (X_opp q))) ((lam_mean / (m_opp : ℝ)) • y_opp) c_slack α) :
    let X_vec := fun p ↦ tildeSampleVec U j (X_same p)
    let Y_vec := fun q ↦ tildeSampleVec U j (X_opp q)
    let β := canonPrimalFromDual (coeffHessian X_vec Y_vec S c_reg lam_var)
      (oppKernelMat X_vec Y_vec) ((lam_mean / (m_opp : ℝ)) • y_opp) α
    let w := sampleMatrix X_vec Y_vec *ᵥ β
    let Uj := (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).symm w *
      gramInvSqrt (otherModesKhatriRao U j)
    let ξ := optSlack (oppKernelMat X_vec Y_vec *ᵥ β)
    IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ∧
      IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ ∧
      (tildeFactor (otherModesKhatriRao U j) Uj).vec = w ∧
      IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ := by
  intro X_vec Y_vec β w Uj ξ
  have hcoeff : IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ :=
    ((wolfeDual_coeffSubOpt X_vec Y_vec y_opp hS hc_reg hc_slack hlam_var lam_mean hinj).2
      α β hα (canonPrimalFromDual_def ..)).1
  have hvec : IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ :=
    (isCoeffSubOpt_iff_isVecSubOpt hc_reg).mp hcoeff
  have htilde : (tildeFactor (otherModesKhatriRao U j) Uj).vec = w := by
    rw [tildeFactor_of_mul_gramInvSqrt hA, ← Matrix.coe_vecLinearEquiv (R := ℝ)]
    exact (Matrix.vecLinearEquiv ℝ (Fin (I j)) (Fin R)).apply_symm_apply w
  exact ⟨hcoeff, hvec, htilde, (isModeSubOpt_iff_isVecSubOpt X_same X_opp y_opp S c_reg c_slack
    lam_var lam_mean hA Uj ξ).mpr (by rwa [htilde])⟩

/-! ### 2. Geometric Hyperplane Distance and Repaired Decision Function -/

/-- Perpendicular Frobenius distance `|⟨𝒲, 𝒳⟩_F| / ‖𝒲‖_F` to `{𝒵 | ⟨𝒲, 𝒵⟩_F = 0}`. -/
noncomputable def hyperplaneDist {M : ℕ} {I : Fin M → ℕ} (𝒲 𝒳 : Tensor I) : ℝ :=
  |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusNorm 𝒲
/-- Definitional expansion of `hyperplaneDist`. -/
theorem hyperplaneDist_def {M : ℕ} {I : Fin M → ℕ} (𝒲 𝒳 : Tensor I) :
    hyperplaneDist 𝒲 𝒳 = |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusNorm 𝒲 := by rfl
/-- For `𝒲 ≠ 0`, every `𝒵` on `⟨𝒲, 𝒵⟩_F = 0` has Frobenius distance `≥ hyperplaneDist 𝒲 𝒳`. -/
theorem hyperplaneDist_le_frobeniusNorm_sub {M : ℕ} {I : Fin M → ℕ} {𝒲 : Tensor I} (h𝒲 : 𝒲 ≠ 0)
    (𝒳 : Tensor I) {𝒵 : Tensor I} (h𝒵 : Matrix.frobeniusInner 𝒲 𝒵 = 0) :
    hyperplaneDist 𝒲 𝒳 ≤ Matrix.frobeniusNorm (𝒳 - 𝒵) := by
  have hpos : 0 < Matrix.frobeniusNorm 𝒲 := lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg 𝒲)
    (Ne.symm ((Matrix.frobeniusNorm_eq_zero 𝒲).not.mpr h𝒲))
  rw [hyperplaneDist_def, div_le_iff₀ hpos, mul_comm, show Matrix.frobeniusInner 𝒲 𝒳 =
    Matrix.frobeniusInner 𝒲 (𝒳 - 𝒵) by rw [Matrix.frobeniusInner_sub_right, h𝒵, sub_zero]]
  exact Matrix.abs_frobeniusInner_le_mul_frobeniusNorm 𝒲 (𝒳 - 𝒵)
/-- For `𝒲 ≠ 0`, orthogonal projection onto `{𝒵 | ⟨𝒲, 𝒵⟩_F = 0}` attains `hyperplaneDist 𝒲 𝒳`. -/
theorem exists_mem_hyperplane_frobeniusNorm_sub_eq {M : ℕ} {I : Fin M → ℕ} {𝒲 : Tensor I}
    (h𝒲 : 𝒲 ≠ 0) (𝒳 : Tensor I) : ∃ 𝒵 : Tensor I,
      Matrix.frobeniusInner 𝒲 𝒵 = 0 ∧ Matrix.frobeniusNorm (𝒳 - 𝒵) = hyperplaneDist 𝒲 𝒳 := by
  set c : ℝ := Matrix.frobeniusInner 𝒲 𝒳 / Matrix.frobeniusNorm 𝒲 ^ 2
  have hnorm_ne : Matrix.frobeniusNorm 𝒲 ≠ 0 := (Matrix.frobeniusNorm_eq_zero 𝒲).not.mpr h𝒲
  refine ⟨𝒳 - c • 𝒲, ?_, ?_⟩
  · rw [Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_smul_right,
      ← Matrix.sq_frobeniusNorm 𝒲, div_mul_cancel₀ _ (pow_ne_zero 2 hnorm_ne), sub_self]
  · rw [sub_sub_cancel, Matrix.frobeniusNorm_smul, hyperplaneDist_def,
      show c = Matrix.frobeniusInner 𝒲 𝒳 / Matrix.frobeniusNorm 𝒲 ^ 2 from rfl,
      abs_div, abs_pow, abs_of_nonneg (Matrix.frobeniusNorm_nonneg 𝒲)]; field_simp [hnorm_ne]

section TestSampleKernel
variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}

/-- Test-sample kernel vector `(V^{(j)})ᵀ x_test` against `sampleMatrix X_vec Y_vec`. -/
def testSampleKernelVec (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (x_test : ι → ℝ) : Fin m_same ⊕ Fin m_opp → ℝ := (sampleMatrix X_vec Y_vec)ᵀ *ᵥ x_test
/-- Definitional expansion of `testSampleKernelVec`. -/
theorem testSampleKernelVec_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (x_test : ι → ℝ) :
    testSampleKernelVec X_vec Y_vec x_test = (sampleMatrix X_vec Y_vec)ᵀ *ᵥ x_test := by rfl
/-- Entrywise evaluation of `testSampleKernelVec`. -/
@[simp, grind =] theorem testSampleKernelVec_apply (X_vec : Fin m_same → ι → ℝ)
    (Y_vec : Fin m_opp → ι → ℝ) (x_test : ι → ℝ) (s : Fin m_same ⊕ Fin m_opp) :
    testSampleKernelVec X_vec Y_vec x_test s = Sum.elim X_vec Y_vec s ⬝ᵥ x_test := by
  rw [testSampleKernelVec_def, sampleMatrix_def]; simp [Matrix.mulVec, dotProduct]
/-- Pairing `testSampleKernelVec X_vec Y_vec x_test` with `β` equals `(V^{(j)} β) ⬝ᵥ x_test`. -/
theorem dotProduct_testSampleKernelVec (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (x_test : ι → ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    testSampleKernelVec X_vec Y_vec x_test ⬝ᵥ β = (sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ x_test := by
  rw [testSampleKernelVec_def, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
end TestSampleKernel

section DecisionTheorem
variable {M R : ℕ} {I : Fin M → ℕ}

/-- Transformed-factor hyperplane distance identity for a CP weight tensor `cpTensor U`. -/
theorem hyperplaneDist_cpTensor_eq_tilde {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ}
    {j : Fin M} (hA : (gramOther (otherModesKhatriRao U j)).PosDef) (𝒳 : Tensor I) :
    hyperplaneDist (cpTensor U) 𝒳 =
      |(tildeFactor (otherModesKhatriRao U j) (U j)).vec ⬝ᵥ tildeSampleVec U j 𝒳| /
        Real.sqrt ((tildeFactor (otherModesKhatriRao U j) (U j)).vec ⬝ᵥ
          (tildeFactor (otherModesKhatriRao U j) (U j)).vec) := by
  have hupd : Function.update U j (U j) = U := Function.update_eq_self j U
  rw [hyperplaneDist_def, show Matrix.frobeniusInner (cpTensor U) 𝒳 =
      (tildeFactor (otherModesKhatriRao U j) (U j)).vec ⬝ᵥ tildeSampleVec U j 𝒳 by
      rw [← frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA (U j) 𝒳, hupd],
    ← Real.sqrt_sq (Matrix.frobeniusNorm_nonneg (cpTensor U)),
    ← sq_frobeniusNorm_cpTensor_update_eq_dotProduct_tilde U j (U j), hupd]
/-- Kernel-coefficient hyperplane distance identity under a Representer expansion `w = V β`. -/
theorem hyperplaneDist_cpTensor_eq_coeff {m_same m_opp : ℕ}
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    {X_vec : Fin m_same → Fin R × Fin (I j) → ℝ} {Y_vec : Fin m_opp → Fin R × Fin (I j) → ℝ}
    {β : Fin m_same ⊕ Fin m_opp → ℝ} (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (hw : (tildeFactor (otherModesKhatriRao U j) (U j)).vec = sampleMatrix X_vec Y_vec *ᵥ β)
    (𝒳 : Tensor I) : hyperplaneDist (cpTensor U) 𝒳 =
      |testSampleKernelVec X_vec Y_vec (tildeSampleVec U j 𝒳) ⬝ᵥ β| /
        Real.sqrt (β ⬝ᵥ (gramSampleMat X_vec Y_vec *ᵥ β)) := by
  rw [hyperplaneDist_cpTensor_eq_tilde hA 𝒳, hw, dotProduct_testSampleKernelVec,
    dotProduct_sampleMatrix_mulVec]
/-- Same-class training sample hyperplane distance `|(K_i β_i)_p| / √(β_iᵀ K β_i)`. -/
theorem hyperplaneDist_cpTensor_sameSample {m_same m_opp : ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M} {β : Fin m_same ⊕ Fin m_opp → ℝ}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (hw : (tildeFactor (otherModesKhatriRao U j) (U j)).vec = sampleMatrix
      (fun p' ↦ tildeSampleVec U j (X_same p')) (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β)
    (p : Fin m_same) : hyperplaneDist (cpTensor U) (X_same p) =
      |(sameKernelMat (fun p' ↦ tildeSampleVec U j (X_same p'))
          (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β) p| /
        Real.sqrt (β ⬝ᵥ (gramSampleMat (fun p' ↦ tildeSampleVec U j (X_same p'))
          (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β)) := by
  rw [hyperplaneDist_cpTensor_eq_tilde hA (X_same p), hw, ← sameKernelMat_mulVec_apply,
    dotProduct_sampleMatrix_mulVec]
/-- Opposite-class training sample hyperplane distance `|(M_i β_i)_q| / √(β_iᵀ K β_i)`. -/
theorem hyperplaneDist_cpTensor_oppSample {m_same m_opp : ℕ}
    (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M} {β : Fin m_same ⊕ Fin m_opp → ℝ}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef)
    (hw : (tildeFactor (otherModesKhatriRao U j) (U j)).vec = sampleMatrix
      (fun p' ↦ tildeSampleVec U j (X_same p')) (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β)
    (q : Fin m_opp) : hyperplaneDist (cpTensor U) (X_opp q) =
      |(oppKernelMat (fun p' ↦ tildeSampleVec U j (X_same p'))
          (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β) q| /
        Real.sqrt (β ⬝ᵥ (gramSampleMat (fun p' ↦ tildeSampleVec U j (X_same p'))
          (fun q' ↦ tildeSampleVec U j (X_opp q')) *ᵥ β)) := by
  rw [hyperplaneDist_cpTensor_eq_tilde hA (X_opp q), hw, ← oppKernelMat_mulVec_apply,
    dotProduct_sampleMatrix_mulVec]
/-- Nearest-hyperplane binary decision function comparing `hyperplaneDist 𝒲₁ 𝒳` and
`hyperplaneDist 𝒲₂ 𝒳`. -/
noncomputable def classifyTensor (𝒲₁ 𝒲₂ 𝒳 : Tensor I) : Fin 2 :=
  if hyperplaneDist 𝒲₁ 𝒳 ≤ hyperplaneDist 𝒲₂ 𝒳 then 0 else 1
/-- Definitional expansion of `classifyTensor`. -/
theorem classifyTensor_def (𝒲₁ 𝒲₂ 𝒳 : Tensor I) :
    classifyTensor 𝒲₁ 𝒲₂ 𝒳 = if hyperplaneDist 𝒲₁ 𝒳 ≤ hyperplaneDist 𝒲₂ 𝒳 then 0 else 1 := by rfl
/-- Nearest-hyperplane decision rule in transformed mode-factor coordinates. -/
theorem classifyTensor_cpTensor_eq_tilde {U₁ U₂ : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ}
    {j₁ j₂ : Fin M} (hA₁ : (gramOther (otherModesKhatriRao U₁ j₁)).PosDef)
    (hA₂ : (gramOther (otherModesKhatriRao U₂ j₂)).PosDef) (𝒳 : Tensor I) :
    classifyTensor (cpTensor U₁) (cpTensor U₂) 𝒳 =
      if |(tildeFactor (otherModesKhatriRao U₁ j₁) (U₁ j₁)).vec ⬝ᵥ tildeSampleVec U₁ j₁ 𝒳| /
            Real.sqrt ((tildeFactor (otherModesKhatriRao U₁ j₁) (U₁ j₁)).vec ⬝ᵥ
              (tildeFactor (otherModesKhatriRao U₁ j₁) (U₁ j₁)).vec) ≤
          |(tildeFactor (otherModesKhatriRao U₂ j₂) (U₂ j₂)).vec ⬝ᵥ tildeSampleVec U₂ j₂ 𝒳| /
            Real.sqrt ((tildeFactor (otherModesKhatriRao U₂ j₂) (U₂ j₂)).vec ⬝ᵥ
              (tildeFactor (otherModesKhatriRao U₂ j₂) (U₂ j₂)).vec)
      then 0 else 1 := by
  rw [classifyTensor_def, hyperplaneDist_cpTensor_eq_tilde hA₁,
    hyperplaneDist_cpTensor_eq_tilde hA₂]
/-- Nearest-hyperplane decision rule in Representer kernel-coefficient coordinates. -/
theorem classifyTensor_cpTensor_eq_coeff {m_same₁ m_opp₁ m_same₂ m_opp₂ : ℕ}
    {U₁ U₂ : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j₁ j₂ : Fin M}
    {X_vec₁ : Fin m_same₁ → Fin R × Fin (I j₁) → ℝ} {Y_vec₁ : Fin m_opp₁ → Fin R × Fin (I j₁) → ℝ}
    {X_vec₂ : Fin m_same₂ → Fin R × Fin (I j₂) → ℝ} {Y_vec₂ : Fin m_opp₂ → Fin R × Fin (I j₂) → ℝ}
    {β₁ : Fin m_same₁ ⊕ Fin m_opp₁ → ℝ} {β₂ : Fin m_same₂ ⊕ Fin m_opp₂ → ℝ}
    (hA₁ : (gramOther (otherModesKhatriRao U₁ j₁)).PosDef)
    (hA₂ : (gramOther (otherModesKhatriRao U₂ j₂)).PosDef)
    (hw₁ : (tildeFactor (otherModesKhatriRao U₁ j₁) (U₁ j₁)).vec = sampleMatrix X_vec₁ Y_vec₁ *ᵥ β₁)
    (hw₂ : (tildeFactor (otherModesKhatriRao U₂ j₂) (U₂ j₂)).vec = sampleMatrix X_vec₂ Y_vec₂ *ᵥ β₂)
    (𝒳 : Tensor I) : classifyTensor (cpTensor U₁) (cpTensor U₂) 𝒳 =
      if |testSampleKernelVec X_vec₁ Y_vec₁ (tildeSampleVec U₁ j₁ 𝒳) ⬝ᵥ β₁| /
            Real.sqrt (β₁ ⬝ᵥ (gramSampleMat X_vec₁ Y_vec₁ *ᵥ β₁)) ≤
          |testSampleKernelVec X_vec₂ Y_vec₂ (tildeSampleVec U₂ j₂ 𝒳) ⬝ᵥ β₂| /
            Real.sqrt (β₂ ⬝ᵥ (gramSampleMat X_vec₂ Y_vec₂ *ᵥ β₂))
      then 0 else 1 := by
  rw [classifyTensor_def, hyperplaneDist_cpTensor_eq_coeff hA₁ hw₁,
    hyperplaneDist_cpTensor_eq_coeff hA₂ hw₂]
end DecisionTheorem

/-! ### 3. Global Lower Bound and Unconditional Mode Subproblem Existence -/

section LowerBoundAndExistence
variable {M m_same m_opp : ℕ} {I : Fin M → ℕ}

/-- Linear margin-mean gradient tensor `(λ_mean / m_opp) ∑_q y_opp_q X_opp_q`. -/
noncomputable def marginGradTensor (y_opp : Fin m_opp → ℝ) (X_opp : Fin m_opp → Tensor I)
    (lam_mean : ℝ) : Tensor I := (lam_mean / (m_opp : ℝ)) • ∑ q : Fin m_opp, y_opp q • X_opp q
/-- Definitional expansion of `marginGradTensor`. -/
theorem marginGradTensor_def (y_opp : Fin m_opp → ℝ) (X_opp : Fin m_opp → Tensor I)
    (lam_mean : ℝ) : marginGradTensor y_opp X_opp lam_mean =
      (lam_mean / (m_opp : ℝ)) • ∑ q : Fin m_opp, y_opp q • X_opp q := by rfl
/-- Pairing any weight tensor `𝒲` against `marginGradTensor` yields `λ_mean * marginMean`. -/
theorem frobeniusInner_marginGradTensor (y_opp : Fin m_opp → ℝ) (X_opp : Fin m_opp → Tensor I)
    (lam_mean : ℝ) (𝒲 : Tensor I) :
    Matrix.frobeniusInner 𝒲 (marginGradTensor y_opp X_opp lam_mean) =
      lam_mean * marginMean y_opp X_opp 𝒲 := by
  rw [marginGradTensor_def, marginMean_def, Matrix.frobeniusInner_smul_right,
    Matrix.frobeniusInner_sum_right, show (∑ q : Fin m_opp, Matrix.frobeniusInner 𝒲
      (y_opp q • X_opp q)) = ∑ q : Fin m_opp, marginVec y_opp X_opp 𝒲 q from Finset.sum_congr rfl
      fun q _ ↦ by rw [Matrix.frobeniusInner_smul_right, marginVec_apply]]; ring

private lemma coercive_le_lmdPrimalObj (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) (c_reg : ℝ) {c_slack lam_var : ℝ} (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) (𝒲 : Tensor I) (ξ : Fin m_opp → ℝ)
    (hξ : ∀ q, 0 ≤ ξ q) :
    (c_reg / 2) * Matrix.frobeniusNorm 𝒲 ^ 2 -
        Matrix.frobeniusNorm 𝒲 * Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean) ≤
      lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean 𝒲 ξ := by
  have hsame : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin m_same, Matrix.frobeniusInner 𝒲 (X_same p) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hvar : 0 ≤ lam_var * (innerVec X_opp 𝒲 ⬝ᵥ (S *ᵥ innerVec X_opp 𝒲)) := mul_nonneg hlam_var
    (by simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (innerVec X_opp 𝒲))
  have hslack : 0 ≤ c_slack * ∑ q : Fin m_opp, ξ q :=
    mul_nonneg hc_slack (Finset.sum_nonneg fun q _ ↦ hξ q)
  have hmean : lam_mean * marginMean y_opp X_opp 𝒲 ≤
      Matrix.frobeniusNorm 𝒲 * Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean) := by
    rw [← frobeniusInner_marginGradTensor]
    exact (le_abs_self _).trans (Matrix.abs_frobeniusInner_le_mul_frobeniusNorm _ _)
  rw [lmdPrimalObj_def]; linarith
/-- Uniform global lower bound on `lmdPrimalObj` over all `𝒲` and `ξ ≥ 0`. -/
theorem lmdPrimalObj_lower_bound (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ} (hS : S.PosSemidef)
    {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) (𝒲 : Tensor I) {ξ : Fin m_opp → ℝ}
    (hξ : ∀ q, 0 ≤ ξ q) :
    -(1 / (2 * c_reg)) * Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean) ^ 2 ≤
      lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean 𝒲 ξ := by
  let t := Matrix.frobeniusNorm 𝒲
  let g := Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean)
  have hsq : 0 ≤ (c_reg / 2) * (t - g / c_reg) ^ 2 := mul_nonneg (half_pos hc_reg).le (sq_nonneg _)
  have hexp : (c_reg / 2) * (t - g / c_reg) ^ 2 =
      (c_reg / 2) * t ^ 2 - t * g + (1 / (2 * c_reg)) * g ^ 2 := by field_simp [hc_reg.ne']; ring
  linarith [coercive_le_lmdPrimalObj X_same X_opp y_opp hS c_reg hc_slack hlam_var lam_mean 𝒲 ξ hξ]
/-- Unconditional existence of a mode-`j` CP subproblem minimizer `(Uj, ξ)`. -/
theorem exists_isModeSubOpt_unconditional {R : ℕ} (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ)
    (j : Fin M) : ∃ (Uj : Matrix (Fin (I j)) (Fin R) ℝ) (ξ : Fin m_opp → ℝ),
      IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ := by
  let L : Matrix (Fin (I j)) (Fin R) ℝ →ₗ[ℝ] EuclideanSpace ℝ ((k : Fin M) → Fin (I k)) :=
    { toFun := fun Vj ↦ Matrix.tensorEuclideanEquiv (cpTensor (Function.update U j Vj))
      map_add' := fun A B ↦ by rw [cpTensor_update_add, map_add]
      map_smul' := fun c A ↦ by rw [cpTensor_update_smul, map_smul]; rfl }
  let f : EuclideanSpace ℝ ((k : Fin M) → Fin (I k)) → Tensor I := Matrix.tensorEuclideanEquiv.symm
  let Φ : EuclideanSpace ℝ ((k : Fin M) → Fin (I k)) → ℝ := fun x ↦
    lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean (f x)
      (optSlack (innerVec X_opp (f x)))
  have hΦ : Continuous Φ := by
    have hf : ∀ idx, Continuous (fun x ↦ f x idx) := fun idx ↦ by
      simpa [f] using PiLp.continuous_apply 2 (fun _ : (k : Fin M) → Fin (I k) ↦ ℝ) idx
    have hinner : ∀ 𝒜 : Tensor I, Continuous (fun x ↦ Matrix.frobeniusInner (f x) 𝒜) := fun 𝒜 ↦ by
      simp only [Matrix.frobeniusInner_def]
      exact continuous_finsetSum _ fun idx _ ↦ (hf idx).mul continuous_const
    have hnorm_sq : Continuous (fun x ↦ Matrix.frobeniusNorm (f x) ^ 2) := by
      simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
      exact continuous_finsetSum _ fun idx _ ↦ (hf idx).mul (hf idx)
    simp only [Φ, lmdPrimalObj_def, dotProduct, Matrix.mulVec, innerVec_apply, marginMean_def,
      marginVec_apply, optSlack_apply]
    exact ((((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        (hinner (X_same p)).pow 2)).add (continuous_const.mul hnorm_sq)).add
      (continuous_const.mul (continuous_finsetSum _ fun q _ ↦ (hinner (X_opp q)).mul
        (continuous_finsetSum _ fun r _ ↦ continuous_const.mul (hinner (X_opp r)))))).sub
      (continuous_const.mul (continuous_const.mul
        (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hinner (X_opp q)))))).add
      (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.max (continuous_const.add (hinner (X_opp q)))))
  set g := Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean)
  set R₀ : ℝ := max 1 ((2 / c_reg) * (g + max 0 (Φ 0)))
  have hcoerc : ∀ x, R₀ < ‖x‖ → Φ 0 ≤ Φ x := fun x hx ↦ by
    have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
    have hmul : g + max 0 (Φ 0) < (c_reg / 2) * ‖x‖ := by
      have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hx) (half_pos hc_reg)
      rwa [← mul_assoc, show (c_reg / 2) * (2 / c_reg) = 1 by field_simp [hc_reg.ne'], one_mul] at h
    have hquad : (c_reg / 2) * ‖x‖ - g ≤ (c_reg / 2) * ‖x‖ ^ 2 - ‖x‖ * g := by
      nlinarith [le_max_left (0 : ℝ) (Φ 0)]
    have hlow := coercive_le_lmdPrimalObj X_same X_opp y_opp hS c_reg hc_slack hlam_var lam_mean
      (f x) (optSlack (innerVec X_opp (f x))) fun q ↦ by rw [optSlack_apply]; exact le_max_left 0 _
    rw [show Matrix.frobeniusNorm (f x) = ‖x‖ by
      rw [Matrix.frobeniusNorm_eq_norm, LinearEquiv.apply_symm_apply]] at hlow
    linarith [le_max_right (0 : ℝ) (Φ 0)]
  have h0K : (0 : EuclideanSpace ℝ ((k : Fin M) → Fin (I k))) ∈
      (LinearMap.range L : Set _) ∩ Metric.closedBall 0 R₀ :=
    ⟨(LinearMap.range L).zero_mem, Metric.mem_closedBall_self (zero_le_one.trans (le_max_left _ _))⟩
  obtain ⟨xStar, ⟨⟨Uj, hLUj⟩, _⟩, hxMin⟩ := ((isCompact_closedBall 0 R₀).inter_left
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range L))).exists_isMinOn ⟨0, h0K⟩
    hΦ.continuousOn
  have hsymm_Uj : f xStar = cpTensor (Function.update U j Uj) := by
    rw [← hLUj]; exact Matrix.tensorEuclideanEquiv.symm_apply_apply _
  refine ⟨Uj, optSlack (innerVec X_opp (cpTensor (Function.update U j Uj))), ?_⟩
  rw [isModeSubOpt_def]; refine ⟨isLmdPrimalFeasible_optSlack X_opp _, fun Vj η hfeas ↦ ?_⟩
  rcases isLmdPrimalFeasible_iff.mp hfeas with ⟨hfeas1, hfeas2⟩
  have hx_le : Φ xStar ≤ Φ (L Vj) := if hball : ‖L Vj‖ ≤ R₀ then
      hxMin ⟨⟨Vj, rfl⟩, by simpa [Metric.mem_closedBall] using hball⟩
    else (hxMin h0K).trans (hcoerc (L Vj) (lt_of_not_ge hball))
  have hsymm_Vj : f (L Vj) = cpTensor (Function.update U j Vj) :=
    Matrix.tensorEuclideanEquiv.symm_apply_apply _
  have hslack_le : Φ (L Vj) ≤ lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
      (cpTensor (Function.update U j Vj)) η := by
    dsimp only [Φ]; rw [hsymm_Vj, lmdPrimalObj_def, lmdPrimalObj_def]
    gcongr with q; rw [innerVec_def]; exact optSlack_le_of_feasible hfeas1 hfeas2 q
  exact (show lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
      (cpTensor (Function.update U j Uj))
      (optSlack (innerVec X_opp (cpTensor (Function.update U j Uj)))) = Φ xStar by
    dsimp only [Φ]; rw [hsymm_Uj]).le.trans (hx_le.trans hslack_le)
end LowerBoundAndExistence

/-! ### 4. Cyclic Alternating Projection Algorithm and Monotone Convergence -/

/-- Cyclic mode schedule `(t mod M) : Fin M` for alternating mode optimization. -/
def cyclicMode {M : ℕ} (hM : 0 < M) (t : ℕ) : Fin M := ⟨t % M, Nat.mod_lt t hM⟩
/-- Definitional expansion of `cyclicMode`. -/
theorem cyclicMode_def {M : ℕ} (hM : 0 < M) (t : ℕ) :
    cyclicMode hM t = ⟨t % M, Nat.mod_lt t hM⟩ := by rfl
/-- Step `k * M + j.1` in sweep `k` updates mode `j`. -/
@[simp] theorem cyclicMode_mul_add {M : ℕ} (hM : 0 < M) (k : ℕ) (j : Fin M) :
    cyclicMode hM (k * M + j.1) = j := by
  apply Fin.ext; simp [cyclicMode_def, Nat.mod_eq_of_lt j.2]

section AlternatingConvergence
variable {M R m_same m_opp : ℕ} {I : Fin M → ℕ}

/-- Gauss–Seidel cyclic alternating-projection trajectory updating mode `cyclicMode hM t` at step
`t`. -/
def IsAlternatingProjectionSeq (hM : 0 < M) (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (ξ : ℕ → Fin m_opp → ℝ) : Prop :=
  IsLmdPrimalFeasible X_opp (cpTensor (U 0)) (ξ 0) ∧
  ∀ t : ℕ, ∃ Uj_new : Matrix (Fin (I (cyclicMode hM t))) (Fin R) ℝ,
    U (t + 1) = Function.update (U t) (cyclicMode hM t) Uj_new ∧
    IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
      (U t) (cyclicMode hM t) Uj_new (ξ (t + 1))
/-- Definitional expansion of `IsAlternatingProjectionSeq`. -/
theorem isAlternatingProjectionSeq_def (hM : 0 < M) (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (ξ : ℕ → Fin m_opp → ℝ) :
    IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ =
      (IsLmdPrimalFeasible X_opp (cpTensor (U 0)) (ξ 0) ∧
        ∀ t : ℕ, ∃ Uj_new : Matrix (Fin (I (cyclicMode hM t))) (Fin R) ℝ,
          U (t + 1) = Function.update (U t) (cyclicMode hM t) Uj_new ∧
          IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
            (U t) (cyclicMode hM t) Uj_new (ξ (t + 1))) := by rfl
/-- Characterization of `IsAlternatingProjectionSeq`. -/
@[simp] theorem isAlternatingProjectionSeq_iff {hM : 0 < M} {X_same : Fin m_same → Tensor I}
    {X_opp : Fin m_opp → Tensor I} {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    {c_reg c_slack lam_var lam_mean : ℝ}
    {U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {ξ : ℕ → Fin m_opp → ℝ} :
    IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ ↔
      IsLmdPrimalFeasible X_opp (cpTensor (U 0)) (ξ 0) ∧
      ∀ t : ℕ, ∃ Uj_new : Matrix (Fin (I (cyclicMode hM t))) (Fin R) ℝ,
        U (t + 1) = Function.update (U t) (cyclicMode hM t) Uj_new ∧
        IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
          (U t) (cyclicMode hM t) Uj_new (ξ (t + 1)) := by rfl
/-- Unconditional existence of a cyclic alternating-projection trajectory from any initial factor
tuple `U₀`. -/
theorem exists_isAlternatingProjectionSeq (hM : 0 < M) (X_same : Fin m_same → Tensor I)
    (X_opp : Fin m_opp → Tensor I) (y_opp : Fin m_opp → ℝ) {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    (hS : S.PosSemidef) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) (lam_mean : ℝ) (U₀ : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) :
    ∃ (U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (ξ : ℕ → Fin m_opp → ℝ),
      U 0 = U₀ ∧
      IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ := by
  let traj : ℕ → ((k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) × (Fin m_opp → ℝ) :=
    Nat.rec (U₀, optSlack (innerVec X_opp (cpTensor U₀))) fun t st ↦
      let h := exists_isModeSubOpt_unconditional X_same X_opp y_opp hS hc_reg hc_slack hlam_var
        lam_mean st.1 (cyclicMode hM t)
      (Function.update st.1 (cyclicMode hM t) h.choose, h.choose_spec.choose)
  refine ⟨fun t ↦ (traj t).1, fun t ↦ (traj t).2, rfl, isLmdPrimalFeasible_optSlack X_opp _,
    fun t ↦ ?_⟩
  let h := exists_isModeSubOpt_unconditional X_same X_opp y_opp hS hc_reg hc_slack hlam_var
    lam_mean (traj t).1 (cyclicMode hM t)
  exact ⟨h.choose, rfl, h.choose_spec.choose_spec⟩
/-- Primal objective sequence `t ↦ f(cpTensor (U t), ξ t)` along an alternating trajectory. -/
noncomputable def seqObj (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (ξ : ℕ → Fin m_opp → ℝ) (t : ℕ) : ℝ :=
  lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean (cpTensor (U t)) (ξ t)
/-- Definitional expansion of `seqObj`. -/
theorem seqObj_def (X_same : Fin m_same → Tensor I) (X_opp : Fin m_opp → Tensor I)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (ξ : ℕ → Fin m_opp → ℝ) (t : ℕ) :
    seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ t =
      lmdPrimalObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean (cpTensor (U t)) (ξ t) := by
  rfl

section Trajectory
variable {hM : 0 < M} {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I}
  {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
  {c_reg c_slack lam_var lam_mean : ℝ}
  {U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {ξ : ℕ → Fin m_opp → ℝ}

private lemma isLmdPrimalFeasible_of_alternatingProjectionSeq
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ)
    (t : ℕ) : IsLmdPrimalFeasible X_opp (cpTensor (U t)) (ξ t) := by
  rcases t with _ | s; · exact hseq.1
  obtain ⟨Uj_new, hU, hopt⟩ := hseq.2 s; rw [hU]; exact ((isModeSubOpt_def ..).mp hopt).1
/-- Along any cyclic alternating-projection trajectory, `seqObj` is `Antitone`. -/
theorem antitone_seqObj
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) :
    Antitone (seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  obtain ⟨Uj_new, hU, hopt⟩ := hseq.2 t
  have hfeas := isLmdPrimalFeasible_of_alternatingProjectionSeq hseq t
  have hupd := Function.update_eq_self (cyclicMode hM t) (U t); rw [← hupd] at hfeas
  have hle := ((isModeSubOpt_def ..).mp hopt).2 (U t (cyclicMode hM t)) (ξ t) hfeas
  rwa [← hU, hupd, ← seqObj_def, ← seqObj_def] at hle
/-- Along any cyclic alternating-projection trajectory, `seqObj` is bounded below. -/
theorem bddBelow_seqObj (hS : S.PosSemidef) (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var)
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) :
    BddBelow (Set.range (seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ)) := by
  refine ⟨-(1 / (2 * c_reg)) * Matrix.frobeniusNorm (marginGradTensor y_opp X_opp lam_mean) ^ 2, ?_⟩
  rintro _ ⟨t, rfl⟩; rw [seqObj_def]
  exact lmdPrimalObj_lower_bound X_same X_opp y_opp hS hc_reg hc_slack hlam_var lam_mean
    (cpTensor (U t))
    (isLmdPrimalFeasible_iff.mp (isLmdPrimalFeasible_of_alternatingProjectionSeq hseq t)).2
/-- Monotone objective convergence of the full step sequence `seqObj` to its infimum. -/
theorem tendsto_seqObj (hS : S.PosSemidef) (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var)
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) :
    Filter.Tendsto (seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) Filter.atTop
      (nhds (⨅ t, seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ t)) :=
  tendsto_atTop_ciInf (antitone_seqObj hseq) (bddBelow_seqObj hS hc_reg hc_slack hlam_var hseq)
/-- For every mode `j : Fin M`, the post-mode-`j` objective subsequence is `Antitone`. -/
theorem antitone_seqObj_mode
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ)
    (j : Fin M) : Antitone (fun k : ℕ ↦
      seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ (k * M + j.1 + 1)) :=
  (antitone_seqObj hseq).comp_monotone fun _ _ hab ↦
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right M hab) j.1) 1
/-- Convergence of each per-mode objective subsequence to `⨅ t, seqObj ... t`. -/
theorem tendsto_seqObj_mode (hS : S.PosSemidef) (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var)
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ)
    (j : Fin M) : Filter.Tendsto
      (fun k : ℕ ↦ seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ (k * M + j.1 + 1))
      Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ t)) :=
  (tendsto_seqObj hS hc_reg hc_slack hlam_var hseq).comp
    (StrictMono.tendsto_atTop fun _ _ hab ↦
      Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hab hM) j.1) 1)
/-- Full-sweep objective subsequence `k ↦ seqObj ... ((k + 1) * M)` is `Antitone`. -/
theorem antitone_seqObj_sweep
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) :
    Antitone (fun k : ℕ ↦
      seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ ((k + 1) * M)) :=
  (antitone_seqObj hseq).comp_monotone fun _ _ hab ↦
    Nat.mul_le_mul_right M (Nat.add_le_add_right hab 1)
/-- Convergence of the full-sweep objective subsequence to `⨅ t, seqObj ... t`. -/
theorem tendsto_seqObj_sweep (hS : S.PosSemidef) (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var)
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ) :
    Filter.Tendsto
      (fun k : ℕ ↦ seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ ((k + 1) * M))
      Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U ξ t)) :=
  (tendsto_seqObj hS hc_reg hc_slack hlam_var hseq).comp
    (StrictMono.tendsto_atTop fun _ _ hab ↦
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hM)
end Trajectory

/-- Monotone objective convergence instantiated to the exact empirical margin variance matrix
`centeringMat m_opp`. -/
theorem tendsto_seqObj_trueVar {hM : 0 < M}
    {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I} {y_opp : Fin m_opp → ℝ}
    {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) {lam_mean : ℝ}
    {U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {ξ : ℕ → Fin m_opp → ℝ}
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp (centeringMat m_opp)
      c_reg c_slack lam_var lam_mean U ξ) :
    Filter.Tendsto
      (seqObj X_same X_opp y_opp (centeringMat m_opp) c_reg c_slack lam_var lam_mean U ξ)
      Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp (centeringMat m_opp)
        c_reg c_slack lam_var lam_mean U ξ t)) :=
  tendsto_seqObj (posSemidef_centeringMat m_opp) hc_reg hc_slack hlam_var hseq
/-- Monotone objective convergence instantiated to the diagonal variance matrix
`diagVarMat m_opp`. -/
theorem tendsto_seqObj_paperDiag {hM : 0 < M}
    {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I} {y_opp : Fin m_opp → ℝ}
    (hm_opp : 1 ≤ m_opp) {c_reg c_slack lam_var : ℝ} (hc_reg : 0 < c_reg) (hc_slack : 0 ≤ c_slack)
    (hlam_var : 0 ≤ lam_var) {lam_mean : ℝ}
    {U : ℕ → (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {ξ : ℕ → Fin m_opp → ℝ}
    (hseq : IsAlternatingProjectionSeq hM X_same X_opp y_opp (diagVarMat m_opp)
      c_reg c_slack lam_var lam_mean U ξ) :
    Filter.Tendsto
      (seqObj X_same X_opp y_opp (diagVarMat m_opp) c_reg c_slack lam_var lam_mean U ξ)
      Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp (diagVarMat m_opp)
        c_reg c_slack lam_var lam_mean U ξ t)) :=
  tendsto_seqObj (posSemidef_diagVarMat hm_opp) hc_reg hc_slack hlam_var hseq

end AlternatingConvergence

end Papers.arxiv_2507_13012
