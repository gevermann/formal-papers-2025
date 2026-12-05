module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Ahmet Hasim Gokceoglu, Li
   Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo, "Cluster-wise processing in
   fronthaul-aware cell-free massive MIMO systems", arXiv:2510.16432 (v1),
   https://arxiv.org/abs/2510.16432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16432.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Statistical CSI-Based Cluster-Wise Sum Pseudo-SE Maximization

Formalizes Section IV (`Final_Submission.tex` lines 837–1042) of Zahra Mobini, Ahmet Hasim
Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin, and Hien Quoc Ngo, "Cluster-wise processing in
fronthaul-aware cell-free massive MIMO systems", `arXiv:2510.16432v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16432.statSinr`, `statSE`, `statB`, `statF`, `statSlinr`, `statPseudoSE`:
  Hardening-based SE/SLINR and statistical matrices.
* `Papers.arxiv_2510_16432.statB_posSemidef`, `statF_posSemidef`, `IsPhaseAligned`,
  `phaseAligned_statB_ge_dotProduct_sq`, `statSlinrDenom_ge_sigmaSq`, `statSlinr_nonneg`:
  Positive semidefiniteness and phase-aligned SLINR denominator positivity.
* `Papers.arxiv_2510_16432.collectiveEstChannel`, `collectivePowerMatrix`, `hermitianMMSEKernel`,
  `userUniformMMSEKernel`, `hermitianMMSEKernel_posDef`, `userUniformMMSEKernel_isUnit`:
  Cluster-wise MMSE precoding kernels and nonsingularity theorems.
* `Papers.arxiv_2510_16432.statProb44_l0_equiv`, `statMse`, `statUOpt`, `statRhoOpt`,
  `statWmmseObj`, `stat_wmmse_equiv`, `convexOn_statQcqpObj`, `convex_stat_feasible`,
  `algorithm2_bcd_monotone`: Mixed-integer `\ell_0` equivalence, WMMSE equivalence, QCQP
  convexity, and Algorithm 2 BCD monotonicity.
* `Papers.arxiv_2510_16432.erratum_stat_slinr_denom_neg`,
  `erratum_literal_mmse_kernel_singular`, `erratum_stat_wmmse_missing_nonneg`: Section IV
  errata counterexamples.

## Source correspondence

* Section IV (`Final_Submission.tex` lines 837–1042).

## Formalization Notes

* Eq. (40) SLINR denominator can be negative without phase alignment because
  `\tilde{d}_{mk} = |\mathbb{E}[g_{mk}^H q_{mk}]|`; Eq. (42) literal MMSE
  kernel can be singular; Problems (45) and (50) omit `\tilde{p}_{mk} \ge 0`. See
  `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2510_16432
open MeasureTheory Complex
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### Hardening-based SE, SLINR, and statistical matrices -/

section StatDefs
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M K S L : ℕ}
variable (P : ClusterPartition M K S) (g q : Ω → Fin M → Fin K → EuclideanSpace ℂ (Fin L))
variable (s : Fin S)

/-- Network-wide expected desired gain `d_{mk} = |\mathbb{E}[g_{mk}^H q_{mk}]|`. -/
noncomputable def netStatD (k : Fin K) (m : Fin M) : ℝ := ‖∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ‖
theorem netStatD_def (k : Fin K) (m : Fin M) :
    netStatD μ g q k m = ‖∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ‖ := by rw [netStatD]
/-- Network-wide effective power coefficient `p_{mk} = a_{mk}\sqrt{\eta_{mk}}`. -/
noncomputable def netStatP (a η : Fin M → Fin K → ℝ) (k : Fin K) (m : Fin M) : ℝ :=
  a m k * Real.sqrt (η m k)
theorem netStatP_def (a η : Fin M → Fin K → ℝ) (k : Fin K) (m : Fin M) :
    netStatP a η k m = a m k * Real.sqrt (η m k) := by rw [netStatP]
/-- Network-wide statistical cross-interference matrix `[B_{kj}]_{ℓm}`. -/
noncomputable def netStatB (k j : Fin K) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun ℓ m ↦ (∫ ω, ⟪g ω ℓ k, q ω ℓ j⟫_ℂ * star ⟪g ω m k, q ω m j⟫_ℂ ∂μ).re
theorem netStatB_def (k j : Fin K) : netStatB μ g q k j = Matrix.of fun ℓ m ↦
    (∫ ω, ⟪g ω ℓ k, q ω ℓ j⟫_ℂ * star ⟪g ω m k, q ω m j⟫_ℂ ∂μ).re := by rw [netStatB]
@[simp] theorem netStatB_apply (k j : Fin K) (ℓ m : Fin M) : netStatB μ g q k j ℓ m =
    (∫ ω, ⟪g ω ℓ k, q ω ℓ j⟫_ℂ * star ⟪g ω m k, q ω m j⟫_ℂ ∂μ).re := by
  rw [netStatB_def, Matrix.of_apply]
/-- Network-wide hardening-based effective SINR `\widetilde{\mathrm{SINR}}_k`. -/
noncomputable def statSinr (σ2 : ℝ) (p : Fin K → Fin M → ℝ) (k : Fin K) : ℝ :=
  (netStatD μ g q k ⬝ᵥ p k) ^ 2 /
    (∑ j : Fin K, p j ⬝ᵥ (netStatB μ g q k j *ᵥ p j) - (netStatD μ g q k ⬝ᵥ p k) ^ 2 + σ2)
theorem statSinr_def (σ2 : ℝ) (p : Fin K → Fin M → ℝ) (k : Fin K) : statSinr μ g q σ2 p k =
    (netStatD μ g q k ⬝ᵥ p k) ^ 2 / (∑ j : Fin K, p j ⬝ᵥ (netStatB μ g q k j *ᵥ p j) -
      (netStatD μ g q k ⬝ᵥ p k) ^ 2 + σ2) := by rw [statSinr]
/-- Network-wide hardening-based achievable SE `\tilde{R}_k = \log_2(1 + \widetilde{SINR}_k)`. -/
noncomputable def statSE (σ2 : ℝ) (p : Fin K → Fin M → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + statSinr μ g q σ2 p k)
theorem statSE_def (σ2 : ℝ) (p : Fin K → Fin M → ℝ) (k : Fin K) :
    statSE μ g q σ2 p k = Real.logb 2 (1 + statSinr μ g q σ2 p k) := by rw [statSE]
/-- Cluster-restricted desired-signal vector `\tilde{d}_{mk}` for `m \in \mathcal{C}_s`. -/
noncomputable def statD (k : Fin K) (m : ↥(P.cluster s)) : ℝ :=
  ‖∫ ω, ⟪g ω m.1 k, q ω m.1 k⟫_ℂ ∂μ‖
theorem statD_def (k : Fin K) (m : ↥(P.cluster s)) :
    statD μ P g q s k m = ‖∫ ω, ⟪g ω m.1 k, q ω m.1 k⟫_ℂ ∂μ‖ := by rw [statD]
/-- Cluster-restricted effective power coefficient `\tilde{p}_{mk} = a_{mk}\sqrt{\eta_{mk}}`. -/
noncomputable def statP (a η : Fin M → Fin K → ℝ) (k : Fin K) (m : ↥(P.cluster s)) : ℝ :=
  a m.1 k * Real.sqrt (η m.1 k)
theorem statP_def (a η : Fin M → Fin K → ℝ) (k : Fin K) (m : ↥(P.cluster s)) :
    statP P s a η k m = a m.1 k * Real.sqrt (η m.1 k) := by rw [statP]
/-- Cluster-restricted intra-cluster second-moment matrix `\tilde{B}_{kj}`. -/
noncomputable def statB (k j : Fin K) : Matrix ↥(P.cluster s) ↥(P.cluster s) ℝ :=
  Matrix.of fun ℓ o ↦ (∫ ω, ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ ∂μ).re
theorem statB_def (k j : Fin K) : statB μ P g q s k j = Matrix.of fun ℓ o ↦
    (∫ ω, ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ ∂μ).re := by rw [statB]
@[simp] theorem statB_apply (k j : Fin K) (ℓ o : ↥(P.cluster s)) : statB μ P g q s k j ℓ o =
    (∫ ω, ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ ∂μ).re := by
  rw [statB_def, Matrix.of_apply]
/-- Cluster-restricted leakage second-moment matrix `\tilde{F}_{kj}`. -/
noncomputable def statF (k j : Fin K) : Matrix ↥(P.cluster s) ↥(P.cluster s) ℝ :=
  Matrix.of fun ℓ o ↦ (∫ ω, ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ ∂μ).re
theorem statF_def (k j : Fin K) : statF μ P g q s k j = Matrix.of fun ℓ o ↦
    (∫ ω, ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ ∂μ).re := by rw [statF]
@[simp] theorem statF_apply (k j : Fin K) (ℓ o : ↥(P.cluster s)) : statF μ P g q s k j ℓ o =
    (∫ ω, ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ ∂μ).re := by
  rw [statF_def, Matrix.of_apply]
/-- Denominator of the hardening-based cluster-wise SLINR `\widetilde{\mathrm{SLINR}}_k`. -/
noncomputable def statSlinrDenom (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
    ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) - (statD μ P g q s k ⬝ᵥ p k) ^ 2 + σ2
theorem statSlinrDenom_def (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statSlinrDenom μ P g q s σ2 p k = ∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
      ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) -
      (statD μ P g q s k ⬝ᵥ p k) ^ 2 + σ2 := by rw [statSlinrDenom]
/-- Hardening-based cluster-wise SLINR `\widetilde{\mathrm{SLINR}}_k`. -/
noncomputable def statSlinr (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  (statD μ P g q s k ⬝ᵥ p k) ^ 2 / statSlinrDenom μ P g q s σ2 p k
theorem statSlinr_def (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statSlinr μ P g q s σ2 p k =
      (statD μ P g q s k ⬝ᵥ p k) ^ 2 / statSlinrDenom μ P g q s σ2 p k := by rw [statSlinr]
/-- Hardening-based pseudo-SE `\tilde{\zeta}_k = \log_2(1 + \widetilde{\mathrm{SLINR}}_k)`. -/
noncomputable def statPseudoSE (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + statSlinr μ P g q s σ2 p k)
theorem statPseudoSE_def (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statPseudoSE μ P g q s σ2 p k = Real.logb 2 (1 + statSlinr μ P g q s σ2 p k) := by
  rw [statPseudoSE]
end StatDefs

/-! ### Symmetry, positive semidefiniteness, and phase-aligned positivity -/

private lemma complex_sum_norm_sq_eq {α : Type*} (S : Finset α) (v : α → ℂ) (p : α → ℝ) :
    ‖∑ ℓ ∈ S, (p ℓ : ℂ) * v ℓ‖ ^ 2 = ∑ ℓ ∈ S, ∑ o ∈ S, p ℓ * p o * (v ℓ * star (v o)).re := by
  rw [show ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re from fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re],
    star_sum, Finset.sum_mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun o _ ↦ by simp [Complex.mul_re]; ring
private lemma gramRe_sum_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Finset α)
    (v : Ω → α → ℂ) (p : α → ℝ) (hInt : ∀ ℓ o, Integrable (fun ω ↦ v ω ℓ * star (v ω o)) μ) :
    ∑ ℓ ∈ S, ∑ o ∈ S, p ℓ * (∫ ω, v ω ℓ * star (v ω o) ∂μ).re * p o =
      ∫ ω, ‖∑ ℓ ∈ S, (p ℓ : ℂ) * v ω ℓ‖ ^ 2 ∂μ := by
  have hRe ℓ o := (Complex.reCLM.integrable_comp (hInt ℓ o)).const_mul (p ℓ * p o)
  have hre ℓ o := (Complex.reCLM.integral_comp_comm (hInt ℓ o)).symm
  simp only [Complex.reCLM_apply] at hRe hre; simp_rw [complex_sum_norm_sq_eq S]
  rw [integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun o _ ↦ hRe ℓ o]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_finsetSum _ fun o _ ↦ hRe ℓ o]
  exact Finset.sum_congr rfl fun o _ ↦ by rw [integral_const_mul, ← hre ℓ o]; ring
private lemma gramRe_posSemidef {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Matrix α α ℝ) (v : Ω → α → ℂ) (hM : ∀ ℓ o, M ℓ o = (∫ ω, v ω ℓ * star (v ω o) ∂μ).re)
    (hInt : ∀ ℓ o, Integrable (fun ω ↦ v ω ℓ * star (v ω o)) μ) : M.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ℓ o; have hre a b := (Complex.reCLM.integral_comp_comm (hInt a b)).symm
    simp only [Complex.reCLM_apply] at hre
    simp only [Matrix.conjTranspose_apply, star_trivial, hM]
    rw [hre o ℓ, hre ℓ o]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star, mul_comm]
  · simp only [Finsupp.sum, star_trivial, hM, gramRe_sum_eq x.support v x hInt]
    exact integral_nonneg fun _ ↦ sq_nonneg _
private lemma gramRe_quadForm_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype α]
    (M : Matrix α α ℝ) (v : Ω → α → ℂ) (p : α → ℝ)
    (hM : ∀ ℓ o, M ℓ o = (∫ ω, v ω ℓ * star (v ω o) ∂μ).re)
    (hInt : ∀ ℓ o, Integrable (fun ω ↦ v ω ℓ * star (v ω o)) μ) :
    p ⬝ᵥ (M *ᵥ p) = ∫ ω, ‖∑ ℓ : α, (p ℓ : ℂ) * v ω ℓ‖ ^ 2 ∂μ := by
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, hM, ← mul_assoc] using
    gramRe_sum_eq Finset.univ v p hInt

section StatResults
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M K S L : ℕ}
variable (P : ClusterPartition M K S) (g q : Ω → Fin M → Fin K → EuclideanSpace ℂ (Fin L))
variable (s : Fin S)

/-- Quadratic form identity for `statB`. -/
theorem statB_quadForm_eq (k j : Fin K) (p : ↥(P.cluster s) → ℝ)
    (hInt : ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ) :
    p ⬝ᵥ (statB μ P g q s k j *ᵥ p) =
      ∫ ω, ‖∑ ℓ : ↥(P.cluster s), (p ℓ : ℂ) * ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ‖ ^ 2 ∂μ :=
  gramRe_quadForm_eq _ _ p (statB_apply μ P g q s k j) hInt
/-- Quadratic form identity for `statF`. -/
theorem statF_quadForm_eq (k j : Fin K) (p : ↥(P.cluster s) → ℝ)
    (hInt : ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    p ⬝ᵥ (statF μ P g q s k j *ᵥ p) =
      ∫ ω, ‖∑ ℓ : ↥(P.cluster s), (p ℓ : ℂ) * ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ‖ ^ 2 ∂μ :=
  gramRe_quadForm_eq _ _ p (statF_apply μ P g q s k j) hInt
/-- Every cluster-wise intra-cluster statistical matrix `\tilde{B}_{kj}` is PSD. -/
theorem statB_posSemidef (k j : Fin K) (hInt : ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ) :
    (statB μ P g q s k j).PosSemidef := gramRe_posSemidef _ _ (statB_apply μ P g q s k j) hInt
/-- Every cluster-wise leakage statistical matrix `\tilde{F}_{kj}` is positive semidefinite. -/
theorem statF_posSemidef (k j : Fin K) (hInt : ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    (statF μ P g q s k j).PosSemidef := gramRe_posSemidef _ _ (statF_apply μ P g q s k j) hInt
/-- Phase alignment for `k` in cluster `s`: `\mathbb{E}[g_{mk}^H q_{mk}]` is real & nonneg. -/
def IsPhaseAligned (k : Fin K) : Prop := ∀ m ∈ P.cluster s,
  (∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ).im = 0 ∧ 0 ≤ (∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ).re
@[simp] theorem isPhaseAligned_iff (k : Fin K) : IsPhaseAligned μ P g q s k ↔
    ∀ m ∈ P.cluster s,
      (∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ).im = 0 ∧ 0 ≤ (∫ ω, ⟪g ω m k, q ω m k⟫_ℂ ∂μ).re := by
  rw [IsPhaseAligned]
/-- Variance inequality under phase alignment: `(\tilde{d}_k^T p)^2 \le p^T \tilde{B}_{kk} p`. -/
theorem phaseAligned_statB_ge_dotProduct_sq [IsProbabilityMeasure μ] (k : Fin K)
    (p : ↥(P.cluster s) → ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hInt2 : ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 k⟫_ℂ) μ) :
    (statD μ P g q s k ⬝ᵥ p) ^ 2 ≤ p ⬝ᵥ (statB μ P g q s k k *ᵥ p) := by
  rw [isPhaseAligned_iff] at hAlign
  let Z ω := ∑ ℓ : ↥(P.cluster s), (p ℓ : ℂ) * ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ
  let mZ := statD μ P g q s k ⬝ᵥ p
  have hZInt : Integrable Z μ := integrable_finsetSum _ fun ℓ _ ↦ (hInt1 ℓ).const_mul _
  have hZMean : ∫ ω, Z ω ∂μ = (mZ : ℂ) := by
    simp only [Z, mZ, dotProduct, integral_finsetSum _ fun ℓ _ ↦ (hInt1 ℓ).const_mul _]
    push_cast; exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rcases hAlign ℓ.1 ℓ.2 with ⟨hIm, hRe⟩
      rw [integral_const_mul, statD_def, show ∫ ω, ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ ∂μ =
          ((∫ ω, ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ ∂μ).re : ℂ) from Complex.ext rfl hIm,
        Complex.norm_real, Real.norm_of_nonneg hRe, mul_comm]
  have hZNormInt : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
    simp_rw [Z, complex_sum_norm_sq_eq Finset.univ]; exact integrable_finsetSum _ fun ℓ _ ↦
      integrable_finsetSum _ fun o _ ↦ (Complex.reCLM.integrable_comp (hInt2 ℓ o)).const_mul _
  have hReZInt := (Complex.reCLM.integrable_comp hZInt).const_mul (2 * mZ)
  have hReMean := (Complex.reCLM.integral_comp_comm hZInt).symm
  simp only [Complex.reCLM_apply] at hReZInt hReMean
  have hVar : 0 ≤ ∫ ω, ((‖Z ω‖ ^ 2 - 2 * mZ * (Z ω).re) + mZ ^ 2) ∂μ := integral_nonneg fun ω ↦ by
    rw [← show ‖Z ω - (mZ : ℂ)‖ ^ 2 = (‖Z ω‖ ^ 2 - 2 * mZ * (Z ω).re) + mZ ^ 2 by
      simp [Complex.sq_norm, Complex.normSq_apply]; ring]; exact sq_nonneg _
  rw [integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 - 2 * mZ * (Z ω).re) (g := fun _ ↦ mZ ^ 2)
      (hZNormInt.sub hReZInt) (integrable_const _), integral_sub hZNormInt hReZInt,
    integral_const_mul, ← hReMean, hZMean, Complex.ofReal_re, integral_const, smul_eq_mul,
    show μ.real Set.univ = 1 by simp [measureReal_def], one_mul] at hVar
  rw [statB_quadForm_eq μ P g q s k k p hInt2]; change (mZ ^ 2 : ℝ) ≤ _; linarith
/-- Under phase alignment, the SLINR denominator is at least `\sigma^2`. -/
theorem statSlinrDenom_ge_sigmaSq [IsProbabilityMeasure μ] {k : Fin K} (hk : k ∈ P.usersIn s)
    (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    σ2 ≤ statSlinrDenom μ P g q s σ2 p k := by
  rw [statSlinrDenom_def]
  linarith [phaseAligned_statB_ge_dotProduct_sq μ P g q s k (p k) hAlign hInt1 (hIntB k hk),
    Finset.add_sum_erase (P.usersIn s) (fun j ↦ p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j)) hk,
    Finset.sum_nonneg (s := (P.usersIn s).erase k) fun j hj ↦ by
      simpa only [star_trivial] using (statB_posSemidef μ P g q s k j
        (hIntB j (Finset.mem_of_mem_erase hj))).dotProduct_mulVec_nonneg (p j),
    Finset.sum_nonneg (s := P.usersOut s) fun j hj ↦ by
      simpa only [star_trivial] using (statF_posSemidef μ P g q s k j
        (hIntF j hj)).dotProduct_mulVec_nonneg (p k)]
/-- Under phase alignment and positive noise variance, `\widetilde{\mathrm{SLINR}}_k \ge 0`. -/
theorem statSlinr_nonneg [IsProbabilityMeasure μ] {k : Fin K} (hk : k ∈ P.usersIn s) {σ2 : ℝ}
    (hσ : 0 < σ2) (p : Fin K → ↥(P.cluster s) → ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    0 ≤ statSlinr μ P g q s σ2 p k :=
  (statSlinr_def μ P g q s σ2 p k).symm ▸ div_nonneg (sq_nonneg _)
    (hσ.le.trans (statSlinrDenom_ge_sigmaSq μ P g q s hk σ2 p hAlign hInt1 hIntB hIntF))
/-- Under phase alignment and positive noise variance, `\tilde{\zeta}_k \ge 0`. -/
theorem statPseudoSE_nonneg [IsProbabilityMeasure μ] {k : Fin K} (hk : k ∈ P.usersIn s) {σ2 : ℝ}
    (hσ : 0 < σ2) (p : Fin K → ↥(P.cluster s) → ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    0 ≤ statPseudoSE μ P g q s σ2 p k :=
  (statPseudoSE_def μ P g q s σ2 p k).symm ▸ Real.logb_nonneg one_lt_two
    (by linarith [statSlinr_nonneg μ P g q s hk hσ p hAlign hInt1 hIntB hIntF])
end StatResults

/-! ### Cluster-wise MMSE precoding -/

/-- Collective cluster channel-estimate matrix `\widehat{G}_s`. -/
def collectiveEstChannel {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (ghat : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) :
    Matrix (↥(P.cluster s) × Fin L) ↥(P.usersIn s) ℂ := Matrix.of fun i k ↦ ghat i.1.1 k.1 i.2
theorem collectiveEstChannel_def {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (ghat : Fin M → Fin K → EuclideanSpace ℂ (Fin L)) :
    collectiveEstChannel P s ghat = Matrix.of fun i k ↦ ghat i.1.1 k.1 i.2 := by
  rw [collectiveEstChannel]
/-- Collective repeated power-scaling matrix `\widetilde{P}_s`. -/
def collectivePowerMatrix {M K S : ℕ} (L : ℕ) (P : ClusterPartition M K S) (s : Fin S)
    (p : Fin M → Fin K → ℝ) : Matrix (↥(P.cluster s) × Fin L) ↥(P.usersIn s) ℂ :=
  Matrix.of fun i k ↦ (p i.1.1 k.1 : ℂ)
theorem collectivePowerMatrix_def {M K S : ℕ} (L : ℕ) (P : ClusterPartition M K S) (s : Fin S)
    (p : Fin M → Fin K → ℝ) :
    collectivePowerMatrix L P s p = Matrix.of fun i k ↦ (p i.1.1 k.1 : ℂ) := by
  rw [collectivePowerMatrix]
/-- Literal MMSE kernel `(\widetilde{P}_s \circ \widehat{G}_s)^H \widehat{G}_s + \sigma^2 I`. -/
def literalMMSEKernel {ι κ : Type*} [Fintype ι] [DecidableEq κ] (Ghat Ptilde : Matrix ι κ ℂ)
    (σ2 : ℝ) : Matrix κ κ ℂ := (Ptilde ⊙ Ghat)ᴴ * Ghat + (σ2 : ℂ) • 1
theorem literalMMSEKernel_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (Ghat Ptilde : Matrix ι κ ℂ) (σ2 : ℝ) : literalMMSEKernel Ghat Ptilde σ2 =
    (Ptilde ⊙ Ghat)ᴴ * Ghat + (σ2 : ℂ) • (1 : Matrix κ κ ℂ) := by rw [literalMMSEKernel]
/-- Symmetric regularized MMSE matrix kernel `A^H A + \sigma^2 I`. -/
def hermitianMMSEKernel {ι κ : Type*} [Fintype ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (σ2 : ℝ) :
    Matrix κ κ ℂ := Aᴴ * A + (σ2 : ℂ) • 1
theorem hermitianMMSEKernel_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (A : Matrix ι κ ℂ)
    (σ2 : ℝ) : hermitianMMSEKernel A σ2 = Aᴴ * A + (σ2 : ℂ) • (1 : Matrix κ κ ℂ) := by
  rw [hermitianMMSEKernel]
/-- User-uniform MMSE kernel `\mathrm{diag}(p) \widehat{G}_s^H \widehat{G}_s + \sigma^2 I`. -/
def userUniformMMSEKernel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Ghat : Matrix ι κ ℂ) (p : κ → ℝ) (σ2 : ℝ) : Matrix κ κ ℂ :=
  Matrix.diagonal (fun j ↦ (p j : ℂ)) * (Ghatᴴ * Ghat) + (σ2 : ℂ) • 1
theorem userUniformMMSEKernel_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Ghat : Matrix ι κ ℂ) (p : κ → ℝ) (σ2 : ℝ) : userUniformMMSEKernel Ghat p σ2 =
    Matrix.diagonal (fun j ↦ (p j : ℂ)) * (Ghatᴴ * Ghat) + (σ2 : ℂ) • (1 : Matrix κ κ ℂ) := by
  rw [userUniformMMSEKernel]
/-- Normalized precoder `\mathbf{q}_{mk} = \tilde{\mathbf{q}}_{mk}/\|\tilde{\mathbf{q}}_{mk}\|`
(`0` at `0`). -/
noncomputable def normalizedMMSEPrecoder {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin L) := if v = 0 then 0 else (‖v‖⁻¹ : ℂ) • v
theorem normalizedMMSEPrecoder_def {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    normalizedMMSEPrecoder v = if v = 0 then 0 else (‖v‖⁻¹ : ℂ) • v := by
  rw [normalizedMMSEPrecoder]
/-- For any nonzero vector `v`, `normalizedMMSEPrecoder v` has Euclidean norm `1`. -/
theorem norm_normalizedMMSEPrecoder_of_ne_zero {L : ℕ} {v : EuclideanSpace ℂ (Fin L)}
    (hv : v ≠ 0) : ‖normalizedMMSEPrecoder v‖ = 1 := by
  rw [normalizedMMSEPrecoder_def, ite_eq_right_iff.mpr fun h ↦ (hv h).elim, norm_smul,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
/-- For `\sigma^2 > 0`, `A^H A + \sigma^2 I` is strictly positive definite. -/
theorem hermitianMMSEKernel_posDef {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {σ2 : ℝ} (hσ : 0 < σ2) : (hermitianMMSEKernel A σ2).PosDef := by
  rw [hermitianMMSEKernel_def]
  have h1 := Matrix.posSemidef_conjTranspose_mul_self A
  have h2 := Matrix.PosDef.one (R := ℂ) (n := κ).smul (Complex.zero_lt_real.mpr hσ)
  refine ⟨h1.1.add h2.1, fun x hx ↦ ?_⟩
  simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  exact add_pos_of_nonneg_of_pos (h1.2 x) (h2.2 hx)
/-- For `\sigma^2 > 0`, `hermitianMMSEKernel A \sigma^2` has a unit determinant. -/
theorem hermitianMMSEKernel_isUnit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {σ2 : ℝ} (hσ : 0 < σ2) : IsUnit (hermitianMMSEKernel A σ2).det :=
  (hermitianMMSEKernel_posDef A hσ).det_pos.ne'.isUnit
/-- For `\sigma^2 > 0` and `p_j \ge 0`, `userUniformMMSEKernel` has a unit determinant. -/
theorem userUniformMMSEKernel_isUnit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Ghat : Matrix ι κ ℂ) {p : κ → ℝ} (hp : ∀ j, 0 ≤ p j) {σ2 : ℝ} (hσ : 0 < σ2) :
    IsUnit (userUniformMMSEKernel Ghat p σ2).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_zero⟩
  rw [userUniformMMSEKernel_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hv_zero
  set y := Ghat *ᵥ v; set z := Ghatᴴ *ᵥ y
  have hrow j : (p j : ℂ) * z j + (σ2 : ℂ) * v j = 0 := by
    simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using congrFun hv_zero j
  have hcross : ∑ j, star (z j) * v j = ∑ i, star (y i) * y i := by
    simp only [z, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
      star_star, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
  have hre (r : ℝ) (w : ℂ) : ((r : ℂ) * (star w * w)).re = r * ‖w‖ ^ 2 := by
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  have hz0 : ∑ j, p j * ‖z j‖ ^ 2 + σ2 * ∑ i, ‖y i‖ ^ 2 = 0 := by
    have h0 : (∑ j, star (z j) * ((p j : ℂ) * z j) + ∑ j, star (z j) * ((σ2 : ℂ) * v j)).re = 0 :=
      by rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, hrow]; simp
    rw [Complex.add_re, Finset.sum_congr rfl fun j _ ↦ mul_left_comm (star (z j)) (p j : ℂ) (z j),
      Finset.sum_congr rfl fun j _ ↦ mul_left_comm (star (z j)) (σ2 : ℂ) (v j),
      ← Finset.mul_sum, hcross, Finset.mul_sum, Complex.re_sum, Complex.re_sum] at h0
    simpa only [hre, ← Finset.mul_sum] using h0
  have hy0 : y = 0 := funext fun i ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have h1 : 0 ≤ ∑ j, p j * ‖z j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)
    have h2 := Finset.single_le_sum (f := fun t ↦ ‖y t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg ‖y i‖]
  exact hv_ne (funext fun j ↦ (mul_eq_zero.mp <| by
    simpa [z, hy0] using hrow j).resolve_left (Complex.ofReal_ne_zero.mpr hσ.ne'))

/-! ### Statistical Problem (44) ↔ ℓ₀ equivalence, WMMSE, convexity & Algorithm 2 -/

private lemma rho_mul_mse_sub_log_ge {ρ e : ℝ} (hρ : 0 < ρ) (he : 0 < e) :
    1 + Real.log e ≤ ρ * e - Real.log ρ := by
  linarith [Real.log_le_sub_one_of_pos (mul_pos hρ he), Real.log_mul hρ.ne' he.ne']
private lemma convexOn_quadForm_of_posSemidef {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.PosSemidef) : ConvexOn ℝ Set.univ (fun x : α → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hSym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Mᵀ = M from by simpa using hM.isHermitian.eq, dotProduct_comm]
  have hId : a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y)) -
      (a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y)) = a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hSym]
    linear_combination (a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y))) * hab.symm
  dsimp only; rw [smul_eq_mul, smul_eq_mul]
  linarith [hId, mul_nonneg (mul_nonneg ha hb)
    (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (x - y))]
private lemma sum_quad_convex {α ι : Type*} [Fintype α] (S : Finset ι) (M : ι → Matrix α α ℝ)
    (hM : ∀ j ∈ S, (M j).PosSemidef) (x y : ι → α → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ∑ j ∈ S, (a • x + b • y) j ⬝ᵥ (M j *ᵥ (a • x + b • y) j) ≤
      a * ∑ j ∈ S, x j ⬝ᵥ (M j *ᵥ x j) + b * ∑ j ∈ S, y j ⬝ᵥ (M j *ᵥ y j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦
    (convexOn_quadForm_of_posSemidef (hM j hj)).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
private lemma statMse_quad_aux (D b A : ℝ) (hD : 0 < D) (hA : A = D + b ^ 2) :
    0 < A ∧ (∀ u : ℝ, (b / A) ^ 2 * A - 2 * (b / A) * b + 1 ≤ u ^ 2 * A - 2 * u * b + 1) ∧
      (b / A) ^ 2 * A - 2 * (b / A) * b + 1 = (1 + b ^ 2 / D)⁻¹ := by
  have hApos : 0 < A := by linarith [sq_nonneg b]
  refine ⟨hApos, fun u ↦ ?_, by rw [hA]; field_simp [hD.ne', hApos.ne']; ring⟩
  linarith [mul_nonneg hApos.le (sq_nonneg (u - b / A)),
    show A * (u - b / A) ^ 2 = u ^ 2 * A - 2 * u * b + 1 -
      ((b / A) ^ 2 * A - 2 * (b / A) * b + 1) by field_simp [hApos.ne']; ring]

section StatWmmse
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M K S L : ℕ}
variable (P : ClusterPartition M K S) (g q : Ω → Fin M → Fin K → EuclideanSpace ℂ (Fin L))
variable (s : Fin S)

/-- Modified statistical MSE `\tilde{e}_k` for receiver weight `u : ℝ` (Eq. (47)). -/
noncomputable def statMse (σ2 u : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  u ^ 2 * (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
    ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2) -
    2 * u * (statD μ P g q s k ⬝ᵥ p k) + 1
theorem statMse_def (σ2 u : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statMse μ P g q s σ2 u p k = u ^ 2 * (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
      ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2) -
      2 * u * (statD μ P g q s k ⬝ᵥ p k) + 1 := by rw [statMse]
/-- Optimal MMSE receiver scalar `\tilde{u}_k^{\mathrm{opt}}` (Eq. (48)). -/
noncomputable def statUOpt (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  (statD μ P g q s k ⬝ᵥ p k) / (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
    ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2)
theorem statUOpt_def (σ2 : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statUOpt μ P g q s σ2 p k = (statD μ P g q s k ⬝ᵥ p k) /
      (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
        ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2) := by rw [statUOpt]
/-- Optimal MSE weight `\tilde{\rho}_k^{\mathrm{opt}} = \tilde{e}_k^{-1}` (Eq. (49)). -/
noncomputable def statRhoOpt (σ2 u : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) : ℝ :=
  (statMse μ P g q s σ2 u p k)⁻¹
theorem statRhoOpt_def (σ2 u : ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) (k : Fin K) :
    statRhoOpt μ P g q s σ2 u p k = (statMse μ P g q s σ2 u p k)⁻¹ := by rw [statRhoOpt]
/-- Statistical WMMSE objective `\sum \tilde{w}_k(\tilde{\rho}_k\tilde{e}_k - \log\tilde{\rho}_k)`
(Problem (45)). -/
noncomputable def statWmmseObj (σ2 : ℝ) (w ρ u : Fin K → ℝ)
    (p : Fin K → ↥(P.cluster s) → ℝ) : ℝ :=
  ∑ k ∈ P.usersIn s, w k * (ρ k * statMse μ P g q s σ2 (u k) p k - Real.log (ρ k))
theorem statWmmseObj_def (σ2 : ℝ) (w ρ u : Fin K → ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) :
    statWmmseObj μ P g q s σ2 w ρ u p =
      ∑ k ∈ P.usersIn s, w k * (ρ k * statMse μ P g q s σ2 (u k) p k - Real.log (ρ k)) := by
  rw [statWmmseObj]
/-- Statistical QCQP subproblem objective `\tilde{f}(\tilde{p})` (Problem (50), Eq. (51)). -/
noncomputable def statQcqpObj (σ2 : ℝ) (w ρ u : Fin K → ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) : ℝ :=
  ∑ k ∈ P.usersIn s, (w k * ρ k * u k ^ 2 *
    (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
      ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2) -
    2 * w k * ρ k * u k * (statD μ P g q s k ⬝ᵥ p k))
theorem statQcqpObj_def (σ2 : ℝ) (w ρ u : Fin K → ℝ) (p : Fin K → ↥(P.cluster s) → ℝ) :
    statQcqpObj μ P g q s σ2 w ρ u p = ∑ k ∈ P.usersIn s, (w k * ρ k * u k ^ 2 *
      (∑ j ∈ P.usersIn s, p j ⬝ᵥ (statB μ P g q s k j *ᵥ p j) +
        ∑ j ∈ P.usersOut s, p k ⬝ᵥ (statF μ P g q s k j *ᵥ p k) + σ2) -
      2 * w k * ρ k * u k * (statD μ P g q s k ⬝ᵥ p k)) := by rw [statQcqpObj]

/-- Equivalence between Problem (44) over `(\eta, a)` and `\ell_0`-constrained `p_{mk} \ge 0`. -/
theorem statProb44_l0_equiv (σ2 : ℝ) (w : Fin K → ℝ) (Kmax Pmax V : ℝ) :
    (∃ η a : Fin M → Fin K → ℝ,
      (∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, 0 ≤ η m k ∧ (a m k = 0 ∨ a m k = 1)) ∧
      (∀ m : ↥(P.cluster s),
        ∑ k ∈ P.usersIn s, a m.1 k ≤ Kmax ∧ ∑ k ∈ P.usersIn s, statP P s a η k m ^ 2 ≤ Pmax) ∧
      ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 (statP P s a η) k = V) ↔
    (∃ p : Fin K → ↥(P.cluster s) → ℝ,
      (∀ k ∈ P.usersIn s, ∀ m : ↥(P.cluster s), 0 ≤ p k m) ∧
      (∀ m : ↥(P.cluster s), ∑ k ∈ P.usersIn s, (if p k m = 0 then (0 : ℝ) else 1) ≤ Kmax ∧
        ∑ k ∈ P.usersIn s, p k m ^ 2 ≤ Pmax) ∧
      ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p k = V) := by
  classical
  constructor
  · rintro ⟨η, a, hB, hF, hV⟩
    refine ⟨statP P s a η, fun k hk m ↦ ?_,
      fun m ↦ ⟨le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (hF m).1, (hF m).2⟩, hV⟩
    · rw [statP_def]; rcases (hB m.1 m.2 k hk).2 with h0 | h1 <;> simp [*, Real.sqrt_nonneg]
    · rcases (hB m.1 m.2 k hk).2 with h0 | h1 <;> [simp [statP_def, h0]; (split_ifs <;> linarith)]
  · rintro ⟨p, hp, hF, hV⟩
    let η m k : ℝ := if hm : m ∈ P.cluster s then p k ⟨m, hm⟩ ^ 2 else 0
    let a m k : ℝ :=
      if hm : m ∈ P.cluster s then (if k ∈ P.usersIn s ∧ p k ⟨m, hm⟩ ≠ 0 then 1 else 0) else 0
    have ha m (hm : m ∈ P.cluster s) k (hk : k ∈ P.usersIn s) :
        a m k = if p k ⟨m, hm⟩ = 0 then 0 else 1 := by
      dsimp only [a]; simp only [hm, ↓reduceDIte, hk, true_and]; split_ifs <;> simp_all
    have hpk j (hj : j ∈ P.usersIn s) : statP P s a η j = p j := by
      ext m; rw [statP_def, ha _ m.2 _ hj]; dsimp only [η]
      simp only [m.2, ↓reduceDIte, Real.sqrt_sq (hp j hj m)]; split_ifs <;> simp [*]
    refine ⟨η, a, fun m hm k hk ↦ ⟨by simp [η, hm, sq_nonneg], by
        rw [ha m hm k hk]; split_ifs <;> simp⟩,
      fun m ↦ ⟨le_trans (Finset.sum_le_sum fun k hk ↦ (ha m.1 m.2 k hk).le) (hF m).1,
        le_trans (Finset.sum_le_sum fun k hk ↦ le_of_eq (by rw [hpk k hk])) (hF m).2⟩, ?_⟩
    rw [← hV]; refine Finset.sum_congr rfl fun k hk ↦ congrArg (w k * ·) ?_
    simp only [statPseudoSE_def, statSlinr_def, statSlinrDenom_def, hpk k hk]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hpk j hj]]
/-- Pointwise optimality of `statUOpt`: `statMse ... (statUOpt ... p k) p k ≤ statMse ... u`. -/
theorem statMse_uOpt_le [IsProbabilityMeasure μ] {k : Fin K} (hk : k ∈ P.usersIn s) {σ2 : ℝ}
    (hσ : 0 < σ2) (p : Fin K → ↥(P.cluster s) → ℝ) (u : ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    statMse μ P g q s σ2 (statUOpt μ P g q s σ2 p k) p k ≤ statMse μ P g q s σ2 u p k := by
  rw [statMse_def, statMse_def, statUOpt_def]
  exact (statMse_quad_aux _ _ _ (lt_of_lt_of_le hσ
    (statSlinrDenom_ge_sigmaSq μ P g q s hk σ2 p hAlign hInt1 hIntB hIntF))
    (by simp [statSlinrDenom_def]; ring)).2.1 u
/-- Exact optimal MMSE identity: `statMse ... (statUOpt ... p k) p k = (1 + statSlinr ...)⁻¹`. -/
theorem statMse_uOpt_eq [IsProbabilityMeasure μ] {k : Fin K} (hk : k ∈ P.usersIn s) {σ2 : ℝ}
    (hσ : 0 < σ2) (p : Fin K → ↥(P.cluster s) → ℝ) (hAlign : IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ ℓ : ↥(P.cluster s), Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    statMse μ P g q s σ2 (statUOpt μ P g q s σ2 p k) p k =
      (1 + statSlinr μ P g q s σ2 p k)⁻¹ := by
  rw [statMse_def, statUOpt_def, statSlinr_def]
  exact (statMse_quad_aux _ _ _ (lt_of_lt_of_le hσ
    (statSlinrDenom_ge_sigmaSq μ P g q s hk σ2 p hAlign hInt1 hIntB hIntF))
    (by simp [statSlinrDenom_def]; ring)).2.2
/-- Exact WMMSE equivalence: `statWmmseObj` is bounded below by `(∑ w_k) - log 2 ∑ w_k ζ_k`
with equality at `(statRhoOpt, statUOpt)`. -/
theorem stat_wmmse_equiv [IsProbabilityMeasure μ] {σ2 : ℝ} (hσ : 0 < σ2) (w ρ u : Fin K → ℝ)
    (p : Fin K → ↥(P.cluster s) → ℝ) (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k)
    (hρ : ∀ k ∈ P.usersIn s, 0 < ρ k) (hAlign : ∀ k ∈ P.usersIn s, IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ k ∈ P.usersIn s, ∀ ℓ : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    (∑ k ∈ P.usersIn s, w k) - Real.log 2 * ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p k
        ≤ statWmmseObj μ P g q s σ2 w ρ u p ∧
      statWmmseObj μ P g q s σ2 w
        (fun k ↦ statRhoOpt μ P g q s σ2 (statUOpt μ P g q s σ2 p k) p k)
        (fun k ↦ statUOpt μ P g q s σ2 p k) p =
        (∑ k ∈ P.usersIn s, w k) -
          Real.log 2 * ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p k := by
  have hMseOpt k (hk : k ∈ P.usersIn s) :=
    statMse_uOpt_eq μ P g q s hk hσ p (hAlign k hk) (hInt1 k hk) (hIntB k hk) (hIntF k hk)
  have hOptPos k (hk : k ∈ P.usersIn s) :
      0 < statMse μ P g q s σ2 (statUOpt μ P g q s σ2 p k) p k :=
    (hMseOpt k hk).symm ▸ inv_pos.mpr (by
      linarith [statSlinr_nonneg μ P g q s hk hσ p (hAlign k hk) (hInt1 k hk) (hIntB k hk)
        (hIntF k hk)])
  have hTermOpt k (hk : k ∈ P.usersIn s) :
      1 + Real.log (statMse μ P g q s σ2 (statUOpt μ P g q s σ2 p k) p k) =
        1 - Real.log 2 * statPseudoSE μ P g q s σ2 p k := by
    rw [hMseOpt k hk, Real.log_inv, statPseudoSE_def, Real.logb]
    field_simp [(Real.log_pos one_lt_two).ne']; ring
  rw [show (∑ k ∈ P.usersIn s, w k) -
      Real.log 2 * ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p k =
      ∑ k ∈ P.usersIn s, w k * (1 - Real.log 2 * statPseudoSE μ P g q s σ2 p k) by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm (Real.log 2)], statWmmseObj_def, statWmmseObj_def]
  refine ⟨Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw k hk),
    Finset.sum_congr rfl fun k hk ↦ ?_⟩
  · rw [← hTermOpt k hk]
    linarith [mul_le_mul_of_nonneg_left (statMse_uOpt_le μ P g q s hk hσ p (u k)
      (hAlign k hk) (hInt1 k hk) (hIntB k hk) (hIntF k hk)) (hρ k hk).le,
      rho_mul_mse_sub_log_ge (hρ k hk) (hOptPos k hk)]
  · rw [statRhoOpt_def, inv_mul_cancel₀ (hOptPos k hk).ne', Real.log_inv, ← hTermOpt k hk]; ring
/-- Convexity of `statQcqpObj` on `Set.univ` (Section IV-A, Problem (50), Eq. (51)). -/
theorem convexOn_statQcqpObj (σ2 : ℝ) (w ρ u : Fin K → ℝ) (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k)
    (hρ : ∀ k ∈ P.usersIn s, 0 ≤ ρ k)
    (hIntB : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ) :
    ConvexOn ℝ Set.univ (fun p : Fin K → ↥(P.cluster s) → ℝ ↦
      statQcqpObj μ P g q s σ2 w ρ u p) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [smul_eq_mul, smul_eq_mul, statQcqpObj_def, statQcqpObj_def, statQcqpObj_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hc : 0 ≤ w k * ρ k * u k ^ 2 := mul_nonneg (mul_nonneg (hw k hk) (hρ k hk)) (sq_nonneg _)
  have hSumB := sum_quad_convex (P.usersIn s) (statB μ P g q s k)
    (fun j hj ↦ statB_posSemidef μ P g q s k j (hIntB k hk j hj)) p₁ p₂ ha hb hab
  have hSumF := sum_quad_convex (P.usersOut s) (statF μ P g q s k)
    (fun j hj ↦ statF_posSemidef μ P g q s k j (hIntF k hk j hj))
    (fun _ ↦ p₁ k) (fun _ ↦ p₂ k) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
    at hSumB hSumF ⊢
  linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add hSumB hSumF)
    (show σ2 ≤ a * σ2 + b * σ2 by linear_combination σ2 * hab.symm)) hc]
/-- Convexity of the QCQP feasible set (nonnegativity, power, weighted fronthaul). -/
theorem convex_stat_feasible (ϑ : ↥(P.cluster s) → Fin K → ℝ) (hϑ : ∀ m k, 0 ≤ ϑ m k)
    (Pmax Kmax : ℝ) :
    Convex ℝ {p : Fin K → ↥(P.cluster s) → ℝ |
      (∀ k ∈ P.usersIn s, ∀ m : ↥(P.cluster s), 0 ≤ p k m) ∧
      (∀ m : ↥(P.cluster s), ∑ k ∈ P.usersIn s, p k m ^ 2 ≤ Pmax) ∧
      (∀ m : ↥(P.cluster s), ∑ k ∈ P.usersIn s, ϑ m k * p k m ^ 2 ≤ Kmax)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hsq x y : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    linarith [show a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 by
      linear_combination (a * x ^ 2 + b * y ^ 2) * hab.symm,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  refine ⟨fun k hk m ↦ add_nonneg (mul_nonneg ha (hp₁.1 k hk m)) (mul_nonneg hb (hp₂.1 k hk m)),
    fun m ↦ (Finset.sum_le_sum fun k _ ↦ hsq (p₁ k m) (p₂ k m)).trans ?_,
    fun m ↦ (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hsq (p₁ k m) (p₂ k m)) (hϑ m k)).trans ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hp₁.2.1 m) ha, mul_le_mul_of_nonneg_left (hp₂.2.1 m) hb,
      show a * Pmax + b * Pmax = Pmax by linear_combination Pmax * hab]
  · simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (ϑ m _) a, mul_left_comm (ϑ m _) b,
      ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hp₁.2.2 m) ha, mul_le_mul_of_nonneg_left (hp₂.2.2 m) hb,
      show a * Kmax + b * Kmax = Kmax by linear_combination Kmax * hab]
/-- Monotonicity of one Algorithm 2 BCD cycle `(p₀, u₀, \rho₀) \to (u₁, \rho₁, p₁)`. -/
theorem algorithm2_bcd_monotone [IsProbabilityMeasure μ] {σ2 : ℝ} (hσ : 0 < σ2)
    (w ρ₀ u₀ : Fin K → ℝ) (p₀ p₁ : Fin K → ↥(P.cluster s) → ℝ)
    (hw : ∀ k ∈ P.usersIn s, 0 ≤ w k) (hρ₀ : ∀ k ∈ P.usersIn s, 0 < ρ₀ k)
    (hAlign : ∀ k ∈ P.usersIn s, IsPhaseAligned μ P g q s k)
    (hInt1 : ∀ k ∈ P.usersIn s, ∀ ℓ : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 k⟫_ℂ) μ)
    (hIntB : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersIn s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 k, q ω ℓ.1 j⟫_ℂ * star ⟪g ω o.1 k, q ω o.1 j⟫_ℂ) μ)
    (hIntF : ∀ k ∈ P.usersIn s, ∀ j ∈ P.usersOut s, ∀ ℓ o : ↥(P.cluster s),
      Integrable (fun ω ↦ ⟪g ω ℓ.1 j, q ω ℓ.1 k⟫_ℂ * star ⟪g ω o.1 j, q ω o.1 k⟫_ℂ) μ)
    (hQcqp : statQcqpObj μ P g q s σ2 w
      (fun k ↦ statRhoOpt μ P g q s σ2 (statUOpt μ P g q s σ2 p₀ k) p₀ k)
      (fun k ↦ statUOpt μ P g q s σ2 p₀ k) p₁ ≤
      statQcqpObj μ P g q s σ2 w
        (fun k ↦ statRhoOpt μ P g q s σ2 (statUOpt μ P g q s σ2 p₀ k) p₀ k)
        (fun k ↦ statUOpt μ P g q s σ2 p₀ k) p₀) :
    let u₁ := fun k ↦ statUOpt μ P g q s σ2 p₀ k
    let ρ₁ := fun k ↦ statRhoOpt μ P g q s σ2 (u₁ k) p₀ k
    statWmmseObj μ P g q s σ2 w ρ₁ u₁ p₁ ≤ statWmmseObj μ P g q s σ2 w ρ₀ u₀ p₀ ∧
    ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p₀ k ≤
      ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P g q s σ2 p₁ k := by
  intro u₁ ρ₁
  have hDiff u ρ p : statWmmseObj μ P g q s σ2 w ρ u p =
      statQcqpObj μ P g q s σ2 w ρ u p + ∑ k ∈ P.usersIn s, w k * (ρ k - Real.log (ρ k)) := by
    rw [statWmmseObj_def, statQcqpObj_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [statMse_def]; ring
  have hEquiv₀ := stat_wmmse_equiv μ P g q s hσ w ρ₀ u₀ p₀ hw hρ₀ hAlign hInt1 hIntB hIntF
  have hEquiv₁ := stat_wmmse_equiv μ P g q s hσ w ρ₁ u₁ p₁ hw (fun k hk ↦ by
    dsimp only [ρ₁, u₁]; rw [statRhoOpt_def, statMse_uOpt_eq μ P g q s hk hσ p₀ (hAlign k hk)
      (hInt1 k hk) (hIntB k hk) (hIntF k hk), inv_inv]
    linarith [statSlinr_nonneg μ P g q s hk hσ p₀ (hAlign k hk) (hInt1 k hk) (hIntB k hk)
      (hIntF k hk)]) hAlign hInt1 hIntB hIntF
  have hWmmse₀₁ : statWmmseObj μ P g q s σ2 w ρ₁ u₁ p₁ ≤
      statWmmseObj μ P g q s σ2 w ρ₁ u₁ p₀ := by rw [hDiff, hDiff]; linarith
  exact ⟨hWmmse₀₁.trans (hEquiv₀.2.trans_le hEquiv₀.1),
    le_of_mul_le_mul_left (by linarith [hEquiv₀.2, hEquiv₁.1, hWmmse₀₁])
      (Real.log_pos one_lt_two)⟩
end StatWmmse

/-! ### Section IV errata disproofs -/

private lemma centralized_2_1_sum (f : ↥((centralizedPartition 2 1).cluster 0) → ℝ) :
    ∑ m, f m = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ :=
  (Fintype.sum_equiv ⟨fun m ↦ m.1, fun m ↦ ⟨m, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    f (fun m ↦ f ⟨m, by simp⟩) (fun ⟨_, _⟩ ↦ rfl)).trans (Fin.sum_univ_two _)
private lemma dirac4_prob_integral (μ : Measure (Fin 4)) (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : w 0 + w 1 + w 2 + w 3 = 1)
    (hμ : μ = ∑ ω : Fin 4, ENNReal.ofReal (w ω) • Measure.dirac ω) : IsProbabilityMeasure μ ∧
      ∀ f : Fin 4 → ℂ, ∫ ω, f ω ∂μ = w 0 • f 0 + w 1 • f 1 + w 2 • f 2 + w 3 • f 3 := by
  have hProb : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Fin.sum_univ_four]; simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (hw 0) (hw 1),
      ← ENNReal.ofReal_add (by linarith [hw 0, hw 1]) (hw 2),
      ← ENNReal.ofReal_add (by linarith [hw 0, hw 1, hw 2]) (hw 3), h1, ENNReal.ofReal_one]⟩
  exact ⟨hProb, fun f ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
    simp [Measure.real, hμ, Fin.sum_univ_four, ENNReal.toReal_ofReal (hw _)]⟩
/-- Section IV Erratum 1: Eq. (40) without phase alignment can yield a negative denominator. -/
theorem erratum_stat_slinr_denom_neg :
    let P := centralizedPartition 2 1
    let μ : Measure Unit := Measure.dirac ()
    let g : Unit → Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ _ ↦ WithLp.toLp 2 (fun _ ↦ (10 : ℂ))
    let q : Unit → Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ m _ ↦ WithLp.toLp 2 (fun _ ↦ if m = 0 then (1 : ℂ) else (-1 : ℂ))
    let p : Fin 1 → ↥(P.cluster 0) → ℝ := fun _ _ ↦ 1
    (∀ ω m k, ‖q ω m k‖ = 1) ∧ (∀ k m, 0 ≤ p k m) ∧
      statSlinrDenom μ P g q 0 1 p 0 = -399 ∧ statSlinrDenom μ P g q 0 1 p 0 < 0 := by
  intro P μ g q p
  have hSum : ∀ f : ↥(P.cluster 0) → ℝ, ∑ m, f m = f ⟨0, by simp [P]⟩ + f ⟨1, by simp [P]⟩ :=
    centralized_2_1_sum
  have hd : statD μ P g q 0 0 ⬝ᵥ p 0 = 20 := by
    simp only [dotProduct, p, mul_one]; rw [hSum]
    simp [statD_def, g, q, PiLp.inner_apply]; norm_num
  have hB : p 0 ⬝ᵥ (statB μ P g q 0 0 0 *ᵥ p 0) = 0 := by
    simp only [dotProduct, Matrix.mulVec, p, mul_one, one_mul]
    rw [hSum]; simp only [hSum]; simp [statB_apply, g, q, PiLp.inner_apply]
  have hDen : statSlinrDenom μ P g q 0 1 p 0 = -399 := by
    rw [statSlinrDenom_def, show P.usersIn 0 = {0} by ext k; fin_cases k; simp [P],
      show P.usersOut 0 = ∅ by ext k; fin_cases k; simp [P], Finset.sum_singleton,
      Finset.sum_empty, hB, hd]; norm_num
  exact ⟨fun ω m k ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, EuclideanSpace.norm_sq_eq]; fin_cases m <;> simp [q]),
    fun _ _ ↦ zero_le_one, hDen, by linarith⟩
/-- Section IV Erratum 2: Eq. (42) literal MMSE kernel `(Ptilde ∘ Ghat)^H Ghat + \sigma^2 I`
can be singular for binary nonnegative `p` (`collectivePowerMatrix`), nonzero multi-antenna
channel estimates (`L = 2`), and `\sigma^2 = 2 > 0`. -/
theorem erratum_literal_mmse_kernel_singular :
    let P := centralizedPartition 2 2
    let ghat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun m k ↦ WithLp.toLp 2 (fun _ ↦ if m = k then (1 : ℂ) else (2 : ℂ))
    let p : Fin 2 → Fin 2 → ℝ := fun m k ↦ if m = k then 1 else 0
    let Ghat := collectiveEstChannel P 0 ghat
    let Ptilde := collectivePowerMatrix 2 P 0 p
    IsBinaryAssociation p ∧ (∀ m k, 0 ≤ p m k) ∧ (∀ m k, ghat m k ≠ 0) ∧ (0 : ℝ) < 2 ∧
      (literalMMSEKernel Ghat Ptilde 2).det = 0 := by
  intro P ghat p Ghat Ptilde
  have hBin : IsBinaryAssociation p := by
    rw [isBinaryAssociation_iff]; intro m k; dsimp [p]; split_ifs <;> [right; left] <;> rfl
  have hgNe : ∀ m k, ghat m k ≠ 0 := fun m k h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    dsimp [ghat] at h0'; split_ifs at h0' <;> norm_num at h0'
  have hEnt (k₁ k₂ : ↥(P.usersIn 0)) : literalMMSEKernel Ghat Ptilde 2 k₁ k₂ = 4 := by
    rw [literalMMSEKernel_def, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hSumM (m : ↥(P.cluster 0)) :
        ∑ ℓ : Fin 2, (Ptilde ⊙ Ghat)ᴴ k₁ (m, ℓ) * Ghat (m, ℓ) k₂ =
          if m.1 = k₁.1 then (if k₁.1 = k₂.1 then (2 : ℂ) else 4) else 0 := by
      simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Ptilde, Ghat,
        collectivePowerMatrix_def, collectiveEstChannel_def, Matrix.of_apply, Fin.sum_univ_two,
        ghat, p]
      by_cases h1 : m.1 = k₁.1 <;> by_cases h2 : m.1 = k₂.1 <;> simp_all <;> norm_num
    simp_rw [hSumM]
    have hSumC : ∀ f : ↥(P.cluster 0) → ℂ, ∑ m, f m = f ⟨0, by simp [P]⟩ + f ⟨1, by simp [P]⟩ :=
      fun f ↦ (Fintype.sum_equiv ⟨fun m ↦ m.1, fun m ↦ ⟨m, by simp [P]⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ f (fun m ↦ f ⟨m, by simp [P]⟩)
        (fun ⟨_, _⟩ ↦ rfl)).trans (Fin.sum_univ_two _)
    rw [hSumC]
    rcases k₁ with ⟨k₁, _⟩; rcases k₂ with ⟨k₂, _⟩
    fin_cases k₁ <;> fin_cases k₂ <;> simp <;> norm_num
  have hDet : (literalMMSEKernel Ghat Ptilde 2).det = 0 := by
    let e : ↥(P.usersIn 0) ≃ Fin 2 := ⟨fun k ↦ k.1, fun k ↦ ⟨k, by simp [P]⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, hEnt]
  exact ⟨hBin, fun m k ↦ by dsimp [p]; split_ifs <;> norm_num, hgNe, by norm_num, hDet⟩
/-- Section IV Erratum 3: Problems (45) and (50) omit `\tilde{p}_{mk} \ge 0`; a negative entry
strictly beats every nonnegative allocation in SLINR and optimal MSE on a phase-aligned system.
-/
theorem erratum_stat_wmmse_missing_nonneg :
    let P := centralizedPartition 2 1
    let w4 : Fin 4 → ℝ := ![19 / 40, 19 / 40, 1 / 40, 1 / 40]
    let μ : Measure (Fin 4) := ∑ ω : Fin 4, ENNReal.ofReal (w4 ω) • Measure.dirac ω
    let g : Fin 4 → Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) := fun ω m _ ↦
      WithLp.toLp 2 (fun _ ↦ if m = 0 then
        (if ω = 0 ∨ ω = 2 then (11 / 10 : ℂ) else (-9 / 10 : ℂ))
      else (if ω = 0 ∨ ω = 3 then (2 : ℂ) else (0 : ℂ)))
    let q : Fin 4 → Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let p_neg : Fin 1 → ↥(P.cluster 0) → ℝ := fun _ m ↦ if m.1 = 0 then (-9 / 10 : ℝ) else 1
    IsProbabilityMeasure μ ∧ IsPhaseAligned μ P g q 0 0 ∧ (∀ ω m k, ‖q ω m k‖ = 1) ∧
      (∀ m, ∑ k ∈ P.usersIn 0, p_neg k m ^ 2 ≤ 1) ∧
      (∀ (p : Fin 1 → ↥(P.cluster 0) → ℝ) (u : ℝ), (∀ m, 0 ≤ p 0 m) →
        statSlinr μ P g q 0 (1 / 100) p 0 < statSlinr μ P g q 0 (1 / 100) p_neg 0 ∧
        statMse μ P g q 0 (1 / 100) (statUOpt μ P g q 0 (1 / 100) p_neg 0) p_neg 0 <
          statMse μ P g q 0 (1 / 100) u p 0) := by
  intro P w4 μ g q p_neg
  have hSum : ∀ f : ↥(P.cluster 0) → ℝ, ∑ m, f m = f ⟨0, by simp [P]⟩ + f ⟨1, by simp [P]⟩ :=
    centralized_2_1_sum
  have hUIn : P.usersIn 0 = {0} := by ext k; fin_cases k; simp [P]
  have hUOut : P.usersOut 0 = ∅ := by ext k; fin_cases k; simp [P]
  obtain ⟨hProb, hIntC⟩ := dirac4_prob_integral μ w4
    (fun i ↦ by fin_cases i <;> simp [w4] <;> norm_num) (by simp [w4]; norm_num) rfl
  have hcj (z : ℂ) (hz : z.im = 0) : (starRingEnd ℂ) z = z := Complex.ext rfl (by simp [hz])
  have hInn m ω : ⟪g ω m 0, q ω m 0⟫_ℂ = (g ω m 0).ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]; dsimp [g, q]; rw [one_mul]
    fin_cases m <;> split_ifs <;> exact hcj _ (by norm_num)
  have hE0 : ∫ ω, ⟪g ω 0 0, q ω 0 0⟫_ℂ ∂μ = (1 / 10 : ℂ) := by
    simp_rw [hInn]; rw [hIntC]; simp [g, w4]; norm_num
  have hE1 : ∫ ω, ⟪g ω 1 0, q ω 1 0⟫_ℂ ∂μ = 1 := by
    simp_rw [hInn]; rw [hIntC]; simp [g, w4]; norm_num
  have hAlign : IsPhaseAligned μ P g q 0 0 := by
    rw [isPhaseAligned_iff]; intro m _
    fin_cases m <;> dsimp <;> [rw [hE0]; rw [hE1]] <;> norm_num
  have hForm r : statD μ P g q 0 0 ⬝ᵥ r 0 = r 0 ⟨0, by simp [P]⟩ / 10 + r 0 ⟨1, by simp [P]⟩ ∧
      statSlinrDenom μ P g q 0 (1 / 100) r 0 = r 0 ⟨0, by simp [P]⟩ ^ 2 +
        (9 / 5) * r 0 ⟨0, by simp [P]⟩ * r 0 ⟨1, by simp [P]⟩ +
        r 0 ⟨1, by simp [P]⟩ ^ 2 + 1 / 100 := by
    have hdot : statD μ P g q 0 0 ⬝ᵥ r 0 = r 0 ⟨0, by simp [P]⟩ / 10 + r 0 ⟨1, by simp [P]⟩ := by
      simp only [dotProduct]; rw [hSum]; simp [statD_def, hE0, hE1]; ring
    refine ⟨hdot, ?_⟩
    rw [statSlinrDenom_def, hUIn, hUOut, Finset.sum_singleton, Finset.sum_empty, hdot]
    simp only [dotProduct, Matrix.mulVec]; rw [hSum]; simp only [hSum, statB_apply, hInn]
    simp_rw [hIntC]; simp [g, w4]; norm_num; ring
  have hSlinrNeg : statSlinr μ P g q 0 (1 / 100) p_neg 0 = 8281 / 2000 := by
    rw [statSlinr_def, (hForm p_neg).1, (hForm p_neg).2]; simp [p_neg]; norm_num
  refine ⟨hProb, hAlign, fun ω m k ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, EuclideanSpace.norm_sq_eq]; simp [q]),
    fun m ↦ by rw [hUIn, Finset.sum_singleton]; dsimp [p_neg]; split_ifs <;> norm_num,
    fun p u hp ↦ ?_⟩
  have hDenPos : 0 < statSlinrDenom μ P g q 0 (1 / 100) p 0 := by
    rw [(hForm p).2]; nlinarith [hp ⟨0, by simp [P]⟩, hp ⟨1, by simp [P]⟩,
      sq_nonneg (p 0 ⟨0, by simp [P]⟩), sq_nonneg (p 0 ⟨1, by simp [P]⟩)]
  have hSlinrNn : 0 ≤ statSlinr μ P g q 0 (1 / 100) p 0 :=
    (statSlinr_def μ P g q 0 (1 / 100) p 0).symm ▸ div_nonneg (sq_nonneg _) hDenPos.le
  have hSlinrLt : statSlinr μ P g q 0 (1 / 100) p 0 < 2 := by
    rw [statSlinr_def, div_lt_iff₀ hDenPos, (hForm p).1, (hForm p).2]
    nlinarith [hp ⟨0, by simp [P]⟩, hp ⟨1, by simp [P]⟩,
      sq_nonneg (p 0 ⟨0, by simp [P]⟩), sq_nonneg (p 0 ⟨1, by simp [P]⟩)]
  have hMse r := statMse_uOpt_eq μ P g q 0 (by simp [P]) (σ2 := 1 / 100) (by norm_num) r
    hAlign (fun _ ↦ .of_finite) (fun _ _ _ _ ↦ .of_finite) (fun _ _ _ _ ↦ .of_finite)
  have hMseLe := (hMse p).symm ▸ statMse_uOpt_le μ P g q 0 (by simp [P]) (σ2 := 1 / 100)
    (by norm_num) p u hAlign (fun _ ↦ .of_finite) (fun _ _ _ _ ↦ .of_finite)
    (fun _ _ _ _ ↦ .of_finite)
  exact ⟨by linarith, lt_of_eq_of_lt (hMse p_neg) <| lt_of_lt_of_le
    ((inv_lt_inv₀ (by linarith [hSlinrNeg]) (by linarith)).mpr (by linarith)) hMseLe⟩

end Papers.arxiv_2510_16432

end
