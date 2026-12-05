module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2504_04308.GaussianModel
public import Papers.arxiv_2504_04308.GlaLandscape

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Satisfiability Witnesses for WPGD and GLA Landscape Theorems

This module constructs concrete, non-degenerate intended-domain probability spaces, context-gate
encodings, activation functions, and multi-layer parameterizations verifying joint satisfiability
and non-vacuity of all main WPGD and Gated Linear Attention theorems in `arXiv:2504.04308v1`, under
standard Lean axioms.

## Main declarations

* `witnessContextZero`, `witnessContextDelim`, `witness_isDelimiterGateAssum`: linearly
  independent `K = 2, p = 3` context/delimiter vectors satisfying `IsDelimiterGateAssum` with
  canonical `Real.sigmoid`.
* `witnessLoadingEqual`, `witnessCovX`, `witnessNonIsoSpace`, `witnessNonIsoSpace_joint`:
  non-isotropic equal-block Gaussian multitask witness (`d = 2, K = 2, n = 4, σ = 1`) jointly
  satisfying `IsMultitaskLaw`, `IsBlockMultitask`, `IsTaskOrderAssum`, positive feature spectral
  gap, unique WPGD fixed-point and global-minimizer characterization, and scalar/vector GLA risk
  optimality.
* `witnessLoadingBothGaps`, `witnessBothGapsSpace`, `witnessBothGaps_thm_unique_wpgd`: unequal-block
  Gaussian multitask witness (`d = 2, K = 2, n = 3, σ = 1`) where both `specGap` and `nzSpecGap`
  are strictly positive and the strict contraction inequality holds, instantiating
  `thm_unique_wpgd` and `thm_gla_optim_vector`.
* `witnessIsoSpace`, `witnessIsoSpace_corollaries`: isotropic equal-block witness (`d = 2, K = 2,
  n = 4, σ = 1`) instantiating `coroll_unique`, `corol_att`, and `corol_att_vs_gla` with exact
  rational optimal risks `7 / 3 < 176 / 75`, demonstrating a strictly positive gating benefit over
  linear attention.
* `witnessMultiLayer_repaired`: non-degenerate two-layer GLA witness (`d = 2, n = 2, ℓ = 2`) with
  `(0, 1)`-valued gates and distinct nonzero parameter updates across layers.

## Source correspondence

* Section `Capabilities of multi-layer GLA` (`sec/gla_to_gd.tex`): multi-layer GLA recurrence and
  WPGD trajectory.
* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): `thm:station:wpgd`, `thm:unique:wpgd`,
  and `coroll:unique`.
* Section `Optimization landscape of GLA` (`sec/gla_landscape.tex`): `assum delimiter gate`,
  `assum order`, `thm:gla optim`, `thm:gla optim vector`, `corol:att`, and `corol:att vs gla`.
-/

namespace Papers.arxiv_2504_04308

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. Logistic Sigmoid and Context-Vector Witness (`K = 2, p = 3`) -/

/-- Sample/query context vector `[1, 0, 0] ∈ ℝ^3` for `K = 2` tasks. -/
def witnessContextZero : Fin 3 → ℝ := ![1, 0, 0]

/-- Defining formula for `witnessContextZero`. -/
theorem witnessContextZero_def : witnessContextZero = ![1, 0, 0] := by rfl

/-- Coordinate evaluation of `witnessContextZero`. -/
@[simp, grind =]
theorem witnessContextZero_apply (i : Fin 3) :
    witnessContextZero i = (![1, 0, 0] : Fin 3 → ℝ) i := by rfl

/-- Delimiter context vectors `![![0, 1, 0], ![0, 0, 1]]` in `ℝ^3` for `K = 2` tasks. -/
def witnessContextDelim : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1]]

/-- Defining formula for `witnessContextDelim`. -/
theorem witnessContextDelim_def : witnessContextDelim = ![![0, 1, 0], ![0, 0, 1]] := by rfl

/-- Coordinate evaluation of `witnessContextDelim`. -/
@[simp, grind =]
theorem witnessContextDelim_apply (k : Fin 2) (i : Fin 3) :
    witnessContextDelim k i = (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℝ) k i := by rfl

/-- Joint delimiter-gate regularity of
`(witnessContextZero, witnessContextDelim, Real.sigmoid)`. -/
theorem witness_isDelimiterGateAssum :
    IsDelimiterGateAssum witnessContextZero witnessContextDelim Real.sigmoid := by
  rw [isDelimiterGateAssum_iff]
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_,
    continuous_sigmoid,
    fun z ↦ ⟨(Real.sigmoid_pos z).le, (Real.sigmoid_lt_one z).le⟩,
    Real.tendsto_sigmoid_atBot,
    Real.tendsto_sigmoid_atTop⟩
  have hi := congrFun hg i
  simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  fin_cases i <;> simpa using hi

/-! ### 2. Non-Isotropic Equal-Block Multi-Task Witness (`d = 2, K = 2, n = 4, σ = 1`) -/

/-- Factor-loading matrix for two equal-sized task blocks (`n = 4`) with distinct query correlations
`3 / 5` and `4 / 5`. -/
def witnessLoadingEqual : Matrix (Fin 5) (Fin 3) ℝ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![3 / 5, 4 / 5, 0]]

/-- Defining formula for `witnessLoadingEqual`. -/
theorem witnessLoadingEqual_def :
    witnessLoadingEqual =
      ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![3 / 5, 4 / 5, 0]] := by rfl

/-- Entry evaluation of `witnessLoadingEqual`. -/
@[simp, grind =]
theorem witnessLoadingEqual_apply (i : Fin 5) (j : Fin 3) :
    witnessLoadingEqual i j =
      (![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![3 / 5, 4 / 5, 0]] :
        Matrix (Fin 5) (Fin 3) ℝ) i j := by rfl

/-- Non-isotropic positive-definite feature covariance `diag(1, 3 / 2)` in `ℝ^{2 × 2}`. -/
def witnessCovX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3 / 2]

/-- Defining formula for `witnessCovX`. -/
theorem witnessCovX_def : witnessCovX = Matrix.diagonal ![(1 : ℝ), 3 / 2] := by rfl

/-- Entry evaluation of `witnessCovX`. -/
@[simp, grind =]
theorem witnessCovX_apply (i j : Fin 2) :
    witnessCovX i j = Matrix.diagonal ![(1 : ℝ), 3 / 2] i j := by rfl

/-- Non-isotropic equal-block Gaussian `MultitaskSpace` (`d = 2, K = 2, n = 4, σ = 1`). -/
def witnessNonIsoSpace : MultitaskSpace 4 2 (GaussianMultitaskCarrier 3 4 2) :=
  mkGaussianMultitaskSpace witnessLoadingEqual witnessCovX 1

/-- Defining formula for `witnessNonIsoSpace`. -/
theorem witnessNonIsoSpace_def :
    witnessNonIsoSpace = mkGaussianMultitaskSpace witnessLoadingEqual witnessCovX 1 := by rfl

private lemma witnessLoadingEqual_row_norm (i : Fin 5) :
    witnessLoadingEqual i ⬝ᵥ witnessLoadingEqual i = 1 := by
  fin_cases i
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; norm_num

private lemma witnessCovX_posDef : witnessCovX.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma taskOfSample_two_two :
    let hn : ∑ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k = 4 := by decide
    taskOfSample ![2, 2] hn 0 = 0 ∧
      taskOfSample ![2, 2] hn 1 = 0 ∧
      taskOfSample ![2, 2] hn 2 = 1 ∧
      taskOfSample ![2, 2] hn 3 = 1 := by
  intro hn
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hoff0 : sampleOffset (![2, 2] : Fin 2 → ℕ) 0 = 0 := by simp [sampleOffset_def, hIio0]
  have hoff1 : sampleOffset (![2, 2] : Fin 2 → ℕ) 1 = 2 := by simp [sampleOffset_def, hIio1]
  refine ⟨(taskOfSample_eq_iff ![2, 2] hn).mpr ⟨by simp [hoff0], by simp [hoff0]⟩,
    (taskOfSample_eq_iff ![2, 2] hn).mpr ⟨by simp [hoff0], by simp [hoff0]⟩,
    (taskOfSample_eq_iff ![2, 2] hn).mpr ⟨by simp [hoff1], by simp [hoff1]⟩,
    (taskOfSample_eq_iff ![2, 2] hn).mpr ⟨by simp [hoff1], by simp [hoff1]⟩⟩

private lemma isBlockMultitask_witnessLoadingEqual (covX : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) :
    IsBlockMultitask (mkGaussianMultitaskSpace witnessLoadingEqual covX σ) ![2, 2] (by decide) := by
  rw [isBlockMultitask_iff]
  obtain ⟨h0, h1, h2, h3⟩ := taskOfSample_two_two
  intro i j hij
  have hrow : witnessLoadingEqual i.castSucc = witnessLoadingEqual j.castSucc := by
    fin_cases i <;> fin_cases j <;> simp_all [witnessLoadingEqual_def]
  ext ω a
  rw [mkGaussianMultitaskSpace_θ, mkGaussianMultitaskSpace_θ, hrow]

private lemma isTaskOrderAssum_witnessLoadingEqual {covX : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ}
    (hS : IsMultitaskLaw (mkGaussianMultitaskSpace witnessLoadingEqual covX σ)) :
    IsTaskOrderAssum (mkGaussianMultitaskSpace witnessLoadingEqual covX σ) ![2, 2] (by decide) := by
  let S := mkGaussianMultitaskSpace witnessLoadingEqual covX σ
  have hint : ∀ u v : Fin 5,
      ∫ ω, S.θ u ω ⬝ᵥ S.θ v ω ∂S.μ = 2 * (witnessLoadingEqual u ⬝ᵥ witnessLoadingEqual v) := by
    intro u v
    have hcorr := hS.correlatedTask.taskCorrFull_eq u v
    rw [show S.taskCorrFull u v = witnessLoadingEqual u ⬝ᵥ witnessLoadingEqual v from
      mkGaussianMultitaskSpace_taskCorrFull_apply witnessLoadingEqual covX σ u v,
      Nat.cast_ofNat] at hcorr
    linarith
  obtain ⟨h0, h1, h2, h3⟩ := taskOfSample_two_two
  rw [isTaskOrderAssum_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hint]
    fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three]
  · rw [hint]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three] <;> norm_num
  · rw [hint, hint]
    fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct, Fin.sum_univ_three] <;> norm_num

private lemma taskCorrVec_witnessLoadingEqual (covX : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) :
    (mkGaussianMultitaskSpace witnessLoadingEqual covX σ).taskCorrVec =
      ![3 / 5, 3 / 5, 4 / 5, 4 / 5] := by
  ext i
  rw [mkGaussianMultitaskSpace_taskCorrVec_apply]
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]

private lemma specMin_pair {a b : ℝ} (hab : a ≤ b) : specMin ![a, b] = a := by
  refine le_antisymm (specMin_le ![a, b] 0) (le_specMin_iff.mpr fun i ↦ ?_)
  fin_cases i <;> simp [hab]

private lemma specMax_pair {a b : ℝ} (hab : a ≤ b) : specMax ![a, b] = b := by
  refine le_antisymm (specMax_le_iff.mpr fun i ↦ ?_) (le_specMax ![a, b] 1)
  fin_cases i <;> simp [hab]

private lemma specGap_pair {a b : ℝ} (hab : a ≤ b) : specGap ![a, b] = b - a := by
  rw [specGap_def, specMax_pair hab, specMin_pair hab]

private lemma nzSpecGap_two_zero_two_zero : nzSpecGap ![(2 : ℝ), 0, 2, 0] = 0 := by
  let lam : Fin 4 → ℝ := ![2, 0, 2, 0]
  have h0 : (0 : Fin 4) ∈ nzSupp lam := by simp [lam]
  have hne : (nzSupp lam).Nonempty := ⟨0, h0⟩
  have hval : ∀ i ∈ nzSupp lam, lam i = 2 := by
    intro i hi
    rw [mem_nzSupp] at hi
    fin_cases i <;> simp_all [lam]
  have hsup : (nzSupp lam).sup' hne lam = 2 :=
    le_antisymm (Finset.sup'_le _ _ fun i hi ↦ (hval i hi).le)
      (Finset.le_sup' (f := lam) h0)
  have hinf : (nzSupp lam).inf' hne lam = 2 :=
    le_antisymm (Finset.inf'_le (f := lam) h0)
      (Finset.le_inf' _ _ fun i hi ↦ (hval i hi).ge)
  rw [nzSpecGap_of_nonempty _ hne, hsup, hinf, sub_self]

private lemma nzSpecGap_witnessNonIsoSpace
    (hLaw : IsMultitaskLaw witnessNonIsoSpace) :
    nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 0 := by
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s * s = 1 / 2 := by
    dsimp [s]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![s, s, 0, 0], ![s, -s, 0, 0], ![0, 0, s, s], ![0, 0, s, -s]]
  have hU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hs2]
  have hdiag : witnessNonIsoSpace.taskCorrMat = U * Matrix.diagonal ![(2 : ℝ), 0, 2, 0] * Uᵀ := by
    ext i j
    rw [witnessNonIsoSpace_def, mkGaussianMultitaskSpace_taskCorrMat_apply, Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hs2]
  rw [nzSpecGap_eq_of_orth_diag hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian hU hdiag,
    nzSpecGap_two_zero_two_zero]

/-- Joint non-vacuity of `IsMultitaskLaw`, `IsBlockMultitask`, `IsTaskOrderAssum`, non-isotropic
feature covariance, WPGD global landscape uniqueness, and scalar/vector GLA risk optimality on
`witnessNonIsoSpace` (`d = 2, K = 2, n = 4, σ = 1`). -/
theorem witnessNonIsoSpace_joint :
    ∃ hLaw : IsMultitaskLaw witnessNonIsoSpace,
      IsBlockMultitask witnessNonIsoSpace ![2, 2] (by decide) ∧
      IsTaskOrderAssum witnessNonIsoSpace ![2, 2] (by decide) ∧
      (∀ k₁ k₂ : Fin 2, (![2, 2] : Fin 2 → ℕ) k₁ = (![2, 2] : Fin 2 → ℕ) k₂) ∧
      witnessNonIsoSpace.taskCorrVec = ![3 / 5, 3 / 5, 4 / 5, 4 / 5] ∧
      witnessNonIsoSpace.taskCorrVec ≠ 0 ∧
      witnessNonIsoSpace.taskCorrVec 0 ≠ witnessNonIsoSpace.taskCorrVec 2 ∧
      specGap hLaw.covX_posDef.isHermitian.eigenvalues = 1 / 2 ∧
      nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 0 ∧
      specGap hLaw.covX_posDef.isHermitian.eigenvalues *
          nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
        (witnessNonIsoSpace.noiseStd ^ 2 + witnessNonIsoSpace.covX.trace) +
          specMin hLaw.covX_posDef.isHermitian.eigenvalues ∧
      (∃! γStar : ℝ, 1 ≤ γStar ∧
        h1Mat witnessNonIsoSpace.taskCorrMat witnessNonIsoSpace.taskCorrVec
          (h2Mat witnessNonIsoSpace.covX witnessNonIsoSpace.noiseStd γStar) + 1 = γStar) ∧
      (∀ γStar : ℝ, 1 ≤ γStar →
        h1Mat witnessNonIsoSpace.taskCorrMat witnessNonIsoSpace.taskCorrVec
          (h2Mat witnessNonIsoSpace.covX witnessNonIsoSpace.noiseStd γStar) + 1 = γStar →
        let PStar := wpgdPrecondOfGamma witnessNonIsoSpace γStar
        let ωStar := wpgdWeightOfGamma witnessNonIsoSpace γStar
        let cStar := wpgdScaleConst witnessNonIsoSpace ωStar
        0 < cStar ∧ IsWpgdGlobalMin witnessNonIsoSpace (cStar • PStar) ωStar ∧
          (∀ P ω, IsWpgdGlobalMin witnessNonIsoSpace P ω ↔
            ∃ α β : ℝ, α * β = cStar ∧ P = α • PStar ∧ ω = β • ωStar)) ∧
      glaScalarOptRisk witnessNonIsoSpace ![2, 2] (by decide)
          witnessContextZero witnessContextDelim Real.sigmoid =
        wpgdOptRisk witnessNonIsoSpace ∧
      glaVectorOptRisk witnessNonIsoSpace ![2, 2] (by decide)
          witnessContextZero witnessContextDelim Real.sigmoid =
        wpgdOptRisk witnessNonIsoSpace := by
  have hLaw : IsMultitaskLaw witnessNonIsoSpace := by
    rw [witnessNonIsoSpace_def]
    exact mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) witnessCovX_posDef
      (by norm_num) witnessLoadingEqual_row_norm
  have hBlk : IsBlockMultitask witnessNonIsoSpace ![2, 2] (by decide) := by
    rw [witnessNonIsoSpace_def]
    exact isBlockMultitask_witnessLoadingEqual witnessCovX 1
  have hOrd : IsTaskOrderAssum witnessNonIsoSpace ![2, 2] (by decide) := by
    rw [witnessNonIsoSpace_def] at hLaw ⊢
    exact isTaskOrderAssum_witnessLoadingEqual hLaw
  have heq : ∀ k₁ k₂ : Fin 2, (![2, 2] : Fin 2 → ℕ) k₁ = (![2, 2] : Fin 2 → ℕ) k₂ := by
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> rfl
  have hr_eq : witnessNonIsoSpace.taskCorrVec = ![3 / 5, 3 / 5, 4 / 5, 4 / 5] := by
    rw [witnessNonIsoSpace_def]
    exact taskCorrVec_witnessLoadingEqual witnessCovX 1
  have hr_ne : witnessNonIsoSpace.taskCorrVec ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    rw [hr_eq] at h
    norm_num at h
  have hr_nonconst : witnessNonIsoSpace.taskCorrVec 0 ≠ witnessNonIsoSpace.taskCorrVec 2 := by
    rw [hr_eq]; norm_num
  have hdiag_cov : witnessNonIsoSpace.covX = 1 * Matrix.diagonal ![(1 : ℝ), 3 / 2] * 1ᵀ := by
    simp [witnessNonIsoSpace_def, witnessCovX_def]
  have hspec : specGap hLaw.covX_posDef.isHermitian.eigenvalues = 1 / 2 := by
    rw [specGap_eq_of_orth_diag hLaw.covX_posDef.isHermitian (by simp) hdiag_cov,
      specGap_pair (by norm_num)]
    norm_num
  have hsmin : specMin hLaw.covX_posDef.isHermitian.eigenvalues = 1 := by
    rw [specMin_eq_of_orth_diag hLaw.covX_posDef.isHermitian (by simp) hdiag_cov,
      specMin_pair (by norm_num)]
  have hnz : nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 0 :=
    nzSpecGap_witnessNonIsoSpace hLaw
  have htr : witnessNonIsoSpace.covX.trace = 5 / 2 := by
    simp [witnessNonIsoSpace_def, witnessCovX_def, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hσ : witnessNonIsoSpace.noiseStd = 1 := by simp [witnessNonIsoSpace_def]
  have hgap : specGap hLaw.covX_posDef.isHermitian.eigenvalues *
      nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (witnessNonIsoSpace.noiseStd ^ 2 + witnessNonIsoSpace.covX.trace) +
        specMin hLaw.covX_posDef.isHermitian.eigenvalues := by
    rw [hspec, hnz, hσ, htr, hsmin]
    norm_num
  obtain ⟨huniq_fp, _, huniq_min⟩ := thm_unique_wpgd hLaw hr_ne hgap
  have hgla_s :=
    (thm_gla_optim hLaw hBlk witness_isDelimiterGateAssum).2 hOrd heq
  have hgla_v :=
    (thm_gla_optim_vector hLaw hBlk witness_isDelimiterGateAssum).1
  exact ⟨hLaw, hBlk, hOrd, heq, hr_eq, hr_ne, hr_nonconst, hspec, hnz, hgap,
    huniq_fp, huniq_min, hgla_s, hgla_v⟩

/-! ### 3. Strictly Positive Both-Gaps Witness (`d = 2, K = 2, n = 3, σ = 1`) -/

/-- Factor-loading matrix for unequal task blocks `[1, 2]` (`n = 3`) giving context correlation
eigenvalues `1, 2, 0`. -/
def witnessLoadingBothGaps : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1], ![0, 1], ![3 / 5, 4 / 5]]

/-- Defining formula for `witnessLoadingBothGaps`. -/
theorem witnessLoadingBothGaps_def :
    witnessLoadingBothGaps = ![![1, 0], ![0, 1], ![0, 1], ![3 / 5, 4 / 5]] := by rfl

/-- Entry evaluation of `witnessLoadingBothGaps`. -/
@[simp, grind =]
theorem witnessLoadingBothGaps_apply (i : Fin 4) (j : Fin 2) :
    witnessLoadingBothGaps i j =
      (![![1, 0], ![0, 1], ![0, 1], ![3 / 5, 4 / 5]] : Matrix (Fin 4) (Fin 2) ℝ) i j := by rfl

/-- Gaussian `MultitaskSpace` (`d = 2, K = 2, n = 3, σ = 1`) with both `specGap > 0` and
`nzSpecGap > 0`. -/
def witnessBothGapsSpace : MultitaskSpace 3 2 (GaussianMultitaskCarrier 2 3 2) :=
  mkGaussianMultitaskSpace witnessLoadingBothGaps (Matrix.diagonal ![(1 : ℝ), 5 / 4]) 1

/-- Defining formula for `witnessBothGapsSpace`. -/
theorem witnessBothGapsSpace_def :
    witnessBothGapsSpace =
      mkGaussianMultitaskSpace witnessLoadingBothGaps (Matrix.diagonal ![(1 : ℝ), 5 / 4]) 1 := by
  rfl

private lemma witnessLoadingBothGaps_row_norm (i : Fin 4) :
    witnessLoadingBothGaps i ⬝ᵥ witnessLoadingBothGaps i = 1 := by
  fin_cases i
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

private lemma taskOfSample_one_two :
    let hn : ∑ k : Fin 2, (![1, 2] : Fin 2 → ℕ) k = 3 := by decide
    taskOfSample ![1, 2] hn 0 = 0 ∧
      taskOfSample ![1, 2] hn 1 = 1 ∧
      taskOfSample ![1, 2] hn 2 = 1 := by
  intro hn
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hoff0 : sampleOffset (![1, 2] : Fin 2 → ℕ) 0 = 0 := by simp [sampleOffset_def, hIio0]
  have hoff1 : sampleOffset (![1, 2] : Fin 2 → ℕ) 1 = 1 := by simp [sampleOffset_def, hIio1]
  exact ⟨(taskOfSample_eq_iff ![1, 2] hn).mpr ⟨by simp [hoff0], by simp [hoff0]⟩,
    (taskOfSample_eq_iff ![1, 2] hn).mpr ⟨by simp [hoff1], by simp [hoff1]⟩,
    (taskOfSample_eq_iff ![1, 2] hn).mpr ⟨by simp [hoff1], by simp [hoff1]⟩⟩

private lemma nzSpecGap_one_two_zero : nzSpecGap ![(1 : ℝ), 2, 0] = 1 := by
  let lam : Fin 3 → ℝ := ![1, 2, 0]
  have h0 : (0 : Fin 3) ∈ nzSupp lam := by simp [lam]
  have h1 : (1 : Fin 3) ∈ nzSupp lam := by simp [lam]
  have hne : (nzSupp lam).Nonempty := ⟨0, h0⟩
  have hsup : (nzSupp lam).sup' hne lam = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.le_sup' (f := lam) h1)
    rw [mem_nzSupp] at hi
    fin_cases i <;> simp_all [lam]
  have hinf : (nzSupp lam).inf' hne lam = 1 := by
    refine le_antisymm (Finset.inf'_le (f := lam) h0) (Finset.le_inf' _ _ fun i hi ↦ ?_)
    rw [mem_nzSupp] at hi
    fin_cases i <;> simp_all [lam]
  rw [nzSpecGap_of_nonempty _ hne, hsup, hinf]
  norm_num

private lemma nzSpecGap_witnessBothGapsSpace
    (hLaw : IsMultitaskLaw witnessBothGapsSpace) :
    nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 1 := by
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s * s = 1 / 2 := by
    dsimp [s]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, s, s], ![0, s, -s]]
  have hE : Eᵀ * E = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [E, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hs2]
  have hdiag : witnessBothGapsSpace.taskCorrMat = E * Matrix.diagonal ![(1 : ℝ), 2, 0] * Eᵀ := by
    ext i j
    rw [witnessBothGapsSpace_def, mkGaussianMultitaskSpace_taskCorrMat_apply, Matrix.mul_apply]
    simp only [E, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hs2]
  rw [nzSpecGap_eq_of_orth_diag hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian hE hdiag,
    nzSpecGap_one_two_zero]

/-- Strictly positive feature and correlation spectral gaps (`specGap = 1 / 4 > 0` and
`nzSpecGap = 1 > 0`) on `witnessBothGapsSpace`, instantiating `thm_unique_wpgd` and
`thm_gla_optim_vector` under unequal block sizes `[1, 2]`. -/
theorem witnessBothGaps_thm_unique_wpgd :
    ∃ hLaw : IsMultitaskLaw witnessBothGapsSpace,
      IsBlockMultitask witnessBothGapsSpace ![1, 2] (by decide) ∧
      witnessBothGapsSpace.taskCorrVec = ![3 / 5, 4 / 5, 4 / 5] ∧
      witnessBothGapsSpace.taskCorrVec ≠ 0 ∧
      specGap hLaw.covX_posDef.isHermitian.eigenvalues = 1 / 4 ∧
      0 < specGap hLaw.covX_posDef.isHermitian.eigenvalues ∧
      nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 1 ∧
      0 < nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues ∧
      specGap hLaw.covX_posDef.isHermitian.eigenvalues *
          nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
        (witnessBothGapsSpace.noiseStd ^ 2 + witnessBothGapsSpace.covX.trace) +
          specMin hLaw.covX_posDef.isHermitian.eigenvalues ∧
      (∃! γStar : ℝ, 1 ≤ γStar ∧
        h1Mat witnessBothGapsSpace.taskCorrMat witnessBothGapsSpace.taskCorrVec
          (h2Mat witnessBothGapsSpace.covX witnessBothGapsSpace.noiseStd γStar) + 1 = γStar) ∧
      (∀ γStar : ℝ, 1 ≤ γStar →
        h1Mat witnessBothGapsSpace.taskCorrMat witnessBothGapsSpace.taskCorrVec
          (h2Mat witnessBothGapsSpace.covX witnessBothGapsSpace.noiseStd γStar) + 1 = γStar →
        let PStar := wpgdPrecondOfGamma witnessBothGapsSpace γStar
        let ωStar := wpgdWeightOfGamma witnessBothGapsSpace γStar
        let cStar := wpgdScaleConst witnessBothGapsSpace ωStar
        0 < cStar ∧ IsWpgdGlobalMin witnessBothGapsSpace (cStar • PStar) ωStar ∧
          (∀ P ω, IsWpgdGlobalMin witnessBothGapsSpace P ω ↔
            ∃ α β : ℝ, α * β = cStar ∧ P = α • PStar ∧ ω = β • ωStar)) ∧
      glaVectorOptRisk witnessBothGapsSpace ![1, 2] (by decide)
          witnessContextZero witnessContextDelim Real.sigmoid =
        wpgdOptRisk witnessBothGapsSpace := by
  have hcov_pos : (Matrix.diagonal ![(1 : ℝ), 5 / 4]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLaw : IsMultitaskLaw witnessBothGapsSpace := by
    rw [witnessBothGapsSpace_def]
    exact mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) hcov_pos
      (by norm_num) witnessLoadingBothGaps_row_norm
  have hBlk : IsBlockMultitask witnessBothGapsSpace ![1, 2] (by decide) := by
    rw [isBlockMultitask_iff]
    obtain ⟨h0, h1, h2⟩ := taskOfSample_one_two
    intro i j hij
    have hrow : witnessLoadingBothGaps i.castSucc = witnessLoadingBothGaps j.castSucc := by
      fin_cases i <;> fin_cases j <;> simp_all [witnessLoadingBothGaps_def]
    ext ω a
    rw [witnessBothGapsSpace_def, mkGaussianMultitaskSpace_θ, mkGaussianMultitaskSpace_θ, hrow]
  have hr_eq : witnessBothGapsSpace.taskCorrVec = ![3 / 5, 4 / 5, 4 / 5] := by
    ext i
    rw [witnessBothGapsSpace_def, mkGaussianMultitaskSpace_taskCorrVec_apply]
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have hr_ne : witnessBothGapsSpace.taskCorrVec ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    rw [hr_eq] at h
    norm_num at h
  have hdiag_cov : witnessBothGapsSpace.covX = 1 * Matrix.diagonal ![(1 : ℝ), 5 / 4] * 1ᵀ := by
    simp [witnessBothGapsSpace_def]
  have hspec : specGap hLaw.covX_posDef.isHermitian.eigenvalues = 1 / 4 := by
    rw [specGap_eq_of_orth_diag hLaw.covX_posDef.isHermitian (by simp) hdiag_cov,
      specGap_pair (by norm_num)]
    norm_num
  have hsmin : specMin hLaw.covX_posDef.isHermitian.eigenvalues = 1 := by
    rw [specMin_eq_of_orth_diag hLaw.covX_posDef.isHermitian (by simp) hdiag_cov,
      specMin_pair (by norm_num)]
  have hnz : nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues = 1 :=
    nzSpecGap_witnessBothGapsSpace hLaw
  have htr : witnessBothGapsSpace.covX.trace = 9 / 4 := by
    simp [witnessBothGapsSpace_def, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hσ : witnessBothGapsSpace.noiseStd = 1 := by simp [witnessBothGapsSpace_def]
  have hgap : specGap hLaw.covX_posDef.isHermitian.eigenvalues *
      nzSpecGap hLaw.correlatedTask.taskCorrMat_posSemidef.isHermitian.eigenvalues <
      (witnessBothGapsSpace.noiseStd ^ 2 + witnessBothGapsSpace.covX.trace) +
        specMin hLaw.covX_posDef.isHermitian.eigenvalues := by
    rw [hspec, hnz, hσ, htr, hsmin]
    norm_num
  obtain ⟨huniq_fp, _, huniq_min⟩ := thm_unique_wpgd hLaw hr_ne hgap
  have hgla_v := (thm_gla_optim_vector hLaw hBlk witness_isDelimiterGateAssum).1
  exact ⟨hLaw, hBlk, hr_eq, hr_ne, hspec, by linarith, hnz, by linarith, hgap,
    huniq_fp, huniq_min, hgla_v⟩

/-! ### 4. Isotropic Equal-Block Witness with Strict Gating Benefit (`d = 2, K = 2, n = 4`) -/

/-- Isotropic equal-block Gaussian `MultitaskSpace` (`d = 2, K = 2, n = 4, σ = 1`). -/
def witnessIsoSpace : MultitaskSpace 4 2 (GaussianMultitaskCarrier 3 4 2) :=
  mkGaussianMultitaskSpace witnessLoadingEqual (1 : Matrix (Fin 2) (Fin 2) ℝ) 1

/-- Defining formula for `witnessIsoSpace`. -/
theorem witnessIsoSpace_def :
    witnessIsoSpace =
      mkGaussianMultitaskSpace witnessLoadingEqual (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by rfl

/-- Exact closed-form evaluation of `coroll_unique`, `corol_att`, and `corol_att_vs_gla` on
`witnessIsoSpace`, proving `glaScalarOptRisk = 7 / 3 < 176 / 75 = linearAttOptRisk` with exact
gating risk benefit `1 / 75 > 0`. -/
theorem witnessIsoSpace_corollaries :
    let Rplus := witnessIsoSpace.taskCorrMat +
      (((2 : ℕ) : ℝ) + witnessIsoSpace.noiseStd ^ 2 + 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    IsMultitaskLaw witnessIsoSpace ∧
      wpgdOptRisk witnessIsoSpace = 7 / 3 ∧
      glaScalarOptRisk witnessIsoSpace ![2, 2] (by decide)
          witnessContextZero witnessContextDelim Real.sigmoid = 7 / 3 ∧
      linearAttOptRisk witnessIsoSpace = 176 / 75 ∧
      ((2 : ℕ) : ℝ) * (witnessIsoSpace.taskCorrVec ⬝ᵥ
        ((Rplus⁻¹ - ((1 : Fin 4 → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
          witnessIsoSpace.taskCorrVec)) = 1 / 75 ∧
      linearAttOptRisk witnessIsoSpace -
          glaScalarOptRisk witnessIsoSpace ![2, 2] (by decide)
            witnessContextZero witnessContextDelim Real.sigmoid = 1 / 75 ∧
      glaScalarOptRisk witnessIsoSpace ![2, 2] (by decide)
          witnessContextZero witnessContextDelim Real.sigmoid <
        linearAttOptRisk witnessIsoSpace := by
  have hLaw : IsMultitaskLaw witnessIsoSpace := by
    rw [witnessIsoSpace_def]
    exact mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) Matrix.PosDef.one
      (by norm_num) witnessLoadingEqual_row_norm
  have hBlk : IsBlockMultitask witnessIsoSpace ![2, 2] (by decide) := by
    rw [witnessIsoSpace_def]
    exact isBlockMultitask_witnessLoadingEqual 1 1
  have hOrd : IsTaskOrderAssum witnessIsoSpace ![2, 2] (by decide) := by
    rw [witnessIsoSpace_def] at hLaw ⊢
    exact isTaskOrderAssum_witnessLoadingEqual hLaw
  have heq : ∀ k₁ k₂ : Fin 2, (![2, 2] : Fin 2 → ℕ) k₁ = (![2, 2] : Fin 2 → ℕ) k₂ := by
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> rfl
  have hcov : witnessIsoSpace.covX = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [witnessIsoSpace_def]
  have hσ : witnessIsoSpace.noiseStd = 1 := by simp [witnessIsoSpace_def]
  have hr_eq : witnessIsoSpace.taskCorrVec = ![3 / 5, 3 / 5, 4 / 5, 4 / 5] := by
    rw [witnessIsoSpace_def]
    exact taskCorrVec_witnessLoadingEqual 1 1
  have hR_one : (1 : Fin 4 → ℝ) ⬝ᵥ (witnessIsoSpace.taskCorrMat *ᵥ 1) = 8 := by
    have hmul : witnessIsoSpace.taskCorrMat *ᵥ (1 : Fin 4 → ℝ) = ![2, 2, 2, 2] := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, witnessIsoSpace_def,
        mkGaussianMultitaskSpace_taskCorrMat_apply]
      fin_cases i <;> simp [Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num
    rw [hmul]
    simp [dotProduct, Fin.sum_univ_four]
    norm_num
  have h1_r : (1 : Fin 4 → ℝ) ⬝ᵥ witnessIsoSpace.taskCorrVec = 14 / 5 := by
    rw [hr_eq]
    simp [dotProduct, Fin.sum_univ_four]
    norm_num
  have hatt_eq : linearAttOptRisk witnessIsoSpace = 176 / 75 := by
    have hatt := (corol_att hLaw hcov).2.1
    rw [hatt, hσ, hR_one, h1_r]
    norm_num
  let Rplus : Matrix (Fin 4) (Fin 4) ℝ :=
    witnessIsoSpace.taskCorrMat +
      (((2 : ℕ) : ℝ) + witnessIsoSpace.noiseStd ^ 2 + 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hRplus_pos : Rplus.PosDef :=
    Matrix.PosDef.posSemidef_add hLaw.correlatedTask.taskCorrMat_posSemidef
      (Matrix.PosDef.one.smul (by rw [hσ]; norm_num))
  let _ := hRplus_pos.isUnit.invertible
  have hRr : witnessIsoSpace.taskCorrMat *ᵥ witnessIsoSpace.taskCorrVec =
      (2 : ℝ) • witnessIsoSpace.taskCorrVec := by
    simpa using taskCorrMat_mulVec_taskCorrVec_eq hLaw.correlatedTask hBlk hOrd heq (by decide)
  have hRplus_r : Rplus *ᵥ ((1 / 6 : ℝ) • witnessIsoSpace.taskCorrVec) =
      witnessIsoSpace.taskCorrVec := by
    simp only [Rplus, hσ, Nat.cast_ofNat, Matrix.mulVec_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hRr]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hωId : Rplus⁻¹ *ᵥ witnessIsoSpace.taskCorrVec =
      (1 / 6 : ℝ) • witnessIsoSpace.taskCorrVec := by
    calc
      Rplus⁻¹ *ᵥ witnessIsoSpace.taskCorrVec =
          Rplus⁻¹ *ᵥ (Rplus *ᵥ ((1 / 6 : ℝ) • witnessIsoSpace.taskCorrVec)) := by rw [hRplus_r]
      _ = (1 / 6 : ℝ) • witnessIsoSpace.taskCorrVec := by
          rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hrr : witnessIsoSpace.taskCorrVec ⬝ᵥ witnessIsoSpace.taskCorrVec = 2 := by
    rw [hr_eq]
    simp [dotProduct, Fin.sum_univ_four]
    norm_num
  have hwpgd_eq : wpgdOptRisk witnessIsoSpace = 7 / 3 := by
    have hw := (coroll_unique hLaw hcov).2.2.1
    change wpgdOptRisk witnessIsoSpace =
      ((2 : ℕ) : ℝ) + witnessIsoSpace.noiseStd ^ 2 -
        ((2 : ℕ) : ℝ) * (witnessIsoSpace.taskCorrVec ⬝ᵥ (Rplus⁻¹ *ᵥ witnessIsoSpace.taskCorrVec))
      at hw
    rw [hw, hωId, hσ, dotProduct_smul, hrr, smul_eq_mul]
    norm_num
  have hgla_eq : glaScalarOptRisk witnessIsoSpace ![2, 2] (by decide)
      witnessContextZero witnessContextDelim Real.sigmoid = 7 / 3 := by
    rw [(thm_gla_optim hLaw hBlk witness_isDelimiterGateAssum).2 hOrd heq, hwpgd_eq]
  have hgap_formula :=
    ((corol_att_vs_gla hLaw hcov hBlk witness_isDelimiterGateAssum).2 hOrd heq).2
  exact ⟨hLaw, hwpgd_eq, hgla_eq, hatt_eq, by linarith, by linarith, by linarith⟩

/-! ### 5. Non-Degenerate Multi-Layer GLA Witness (`d = 2, n = 2, ℓ = 2`) -/

/-- Non-unit feature-dependent gate map in `ℝ^{3 × 3}` with entries `1 / 2` and `1 / 3` in
`(0, 1)`. -/
def witnessMultiGateFeat (_v : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ b ↦ if b.val = 0 then (1 / 2 : ℝ) else 1 / 3

/-- Defining formula for `witnessMultiGateFeat`. -/
theorem witnessMultiGateFeat_def :
    witnessMultiGateFeat =
      fun _ ↦ Matrix.of fun _ b ↦ if b.val = 0 then (1 / 2 : ℝ) else 1 / 3 := by rfl

/-- Entry evaluation of `witnessMultiGateFeat`. -/
@[simp, grind =]
theorem witnessMultiGateFeat_apply (v : Fin 2 → ℝ) (a b : Fin 3) :
    witnessMultiGateFeat v a b = if b.val = 0 then (1 / 2 : ℝ) else 1 / 3 := by rfl

/-- Token-level gate map for the two-layer GLA witness, factoring through `Fin.init`. -/
def witnessMultiGate (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  witnessMultiGateFeat (Fin.init z)

/-- Defining formula for `witnessMultiGate`. -/
theorem witnessMultiGate_def :
    witnessMultiGate = fun z ↦ witnessMultiGateFeat (Fin.init z) := by rfl

/-- Entry evaluation of `witnessMultiGate`. -/
@[simp, grind =]
theorem witnessMultiGate_apply (z : Fin 3 → ℝ) (a b : Fin 3) :
    witnessMultiGate z a b = if b.val = 0 then (1 / 2 : ℝ) else 1 / 3 := by rfl

/-- Non-degenerate two-layer GLA witness (`d = 2, n = 2, ℓ = 2`) with `(0, 1)`-valued gates
(`1 / 2` and `1 / 3`), instantiating `multiLayerGLA_repaired` with `thetaHat ... 1 ≠ 0` and
`thetaHat ... 2 ≠ thetaHat ... 1`. -/
theorem witnessMultiLayer_repaired :
    let P_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let P_q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 4 : ℝ) • 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, 1]
    let Z := multiLayerGLA P_k P_q witnessMultiGate (inputPrompt X y x)
    let g : Fin 3 → Fin 2 → ℝ :=
      fun j r ↦ witnessMultiGate (inputPrompt X y x j) (Fin.last 2) r.castSucc
    (∀ (j : Fin 3) (r : Fin 2), g j r ∈ Set.Ioo 0 1) ∧
      (∀ i : Fin 2, Z 2 i.castSucc (Fin.last 2) = y i - X i ⬝ᵥ thetaTrajDiv P_k P_q g X y i 2) ∧
      Z 2 (Fin.last 2) (Fin.last 2) = -(x ⬝ᵥ thetaHat P_k P_q g X y x 2) ∧
      thetaHat P_k P_q g X y x 1 ≠ 0 ∧
      thetaHat P_k P_q g X y x 2 ≠ thetaHat P_k P_q g X y x 1 := by
  let P_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let P_q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 4 : ℝ) • 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := ![1, 1]
  let g : Fin 3 → Fin 2 → ℝ :=
    fun j r ↦ witnessMultiGate (inputPrompt X y x j) (Fin.last 2) r.castSucc
  have hg_val : ∀ (j : Fin 3) (r : Fin 2), g j r = if r.val = 0 then (1 / 2 : ℝ) else 1 / 3 :=
    fun _ _ ↦ rfl
  have hg_Ioo : ∀ (j : Fin 3) (r : Fin 2), g j r ∈ Set.Ioo 0 1 := by
    intro j r
    rw [hg_val]
    fin_cases r <;> norm_num
  have hg_nz : ∀ (k : Fin 3) (r : Fin 2), 0 < k.val →
      witnessMultiGate (inputPrompt X y x k) (Fin.last 2) r.castSucc ≠ 0 :=
    fun k r _ ↦ (hg_Ioo k r).1.ne'
  have hrep := multiLayerGLA_repaired P_k P_q witnessMultiGate witnessMultiGateFeat
    (fun _ ↦ rfl) X y x hg_nz 2
  have hprod00 : ∏ k ∈ Finset.Ioc (0 : Fin 3) 2, g k 0 = 1 / 4 := by
    have hIoc : Finset.Ioc (0 : Fin 3) 2 = {1, 2} := by decide
    rw [hIoc, Finset.prod_pair (by decide)]
    simp [hg_val]
    norm_num
  have hΩ00 : gateWeightMatrix g 0 0 = 1 / 4 := by
    rw [gateWeightMatrix_apply, gateCumProd_apply]
    exact hprod00
  have hθ1_0 : thetaHat P_k P_q g X y x 1 0 = 1 / 16 := by
    simp only [thetaHat_succ, thetaHat_zero, smul_zero, zero_sub, Pi.neg_apply, P_k, P_q, X, y,
      Matrix.mul_one, thetaTraj_zero, dotProduct_zero]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.one_apply, Pi.sub_apply, hΩ00]
    norm_num
  have htraj1_0 : thetaTraj P_k P_q g X y 0 1 = ![1 / 4, 0] := by
    have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
    rw [thetaTraj_succ, thetaTraj_zero, hIic, Finset.sum_singleton, gateCumProd_self]
    ext r
    fin_cases r <;>
      simp [P_k, P_q, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hθ2_0 : thetaHat P_k P_q g X y x 2 0 = 5 / 64 := by
    rw [thetaHat_succ]
    have hα : x ⬝ᵥ (P_q 1 * (P_k 1)ᵀ) *ᵥ x = 1 / 2 := by
      simp [P_k, P_q, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hy0 : (X 0 ⬝ᵥ thetaTraj P_k P_q g X y 0 1) - y 0 = -3 / 4 := by
      rw [htraj1_0]
      simp [X, y, dotProduct, Fin.sum_univ_two]
      norm_num
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hα, hθ1_0]
    let rVec : Fin 2 → ℝ := (fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j 1) - y
    have hr0 : rVec 0 = -3 / 4 := hy0
    have hrhs : (P_q 1 *ᵥ (((X * P_k 1) ⊙ gateWeightMatrix g)ᵀ *ᵥ rVec)) 0 = -3 / 64 := by
      rw [show P_q 1 = (1 / 4 : ℝ) • 1 from rfl, show P_k 1 = 1 from rfl, Matrix.mul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, Matrix.hadamard_apply]
      rw [show X 0 0 = 1 from rfl, show X 1 0 = 0 from rfl, hΩ00, hr0]
      norm_num
    rw [show ((fun j ↦ X j ⬝ᵥ thetaTraj P_k P_q g X y j 1) - y) = rVec from rfl, hrhs]
    norm_num
  refine ⟨hg_Ioo, hrep.1, hrep.2, fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have h := congrFun h0 0
    rw [hθ1_0] at h
    norm_num at h
  · have h := congrFun heq 0
    rw [hθ2_0, hθ1_0] at h
    norm_num at h

end

end

end Papers.arxiv_2504_04308
