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

public import Papers.arxiv_2504_04308.GaussianModel
public import Papers.arxiv_2504_04308.GlaLandscape

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples for Gated Linear Attention Landscape Hypotheses

This module constructs genuine `IsMultitaskLaw` probability-space counterexamples establishing the
necessity of the repaired hypotheses in the one-layer Gated Linear Attention (GLA) landscape and
linear-attention comparison results of `sec/gla_landscape.tex` and `supp/supp_gla_optim.tex` in
`arXiv:2504.04308v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.rampAct`, `Papers.arxiv_2504_04308.isDelimiterGateAssum_rampAct`:
  continuous `[0, 1]`-valued ramp activation tending to `0` at `-∞` and `1` at `+∞`, providing
  explicit `IsDelimiterGateAssum` realizations.
* `Papers.arxiv_2504_04308.assum_order_diagonal_false`,
  `Papers.arxiv_2504_04308.assum_order_literal_le_false`: proof that `E[θ_iᵀ θ_i] = d ≠ 0` on
  every `IsCorrelatedTaskLaw` model, refuting the literal `i ≤ j` orthogonality indexing.
* `Papers.arxiv_2504_04308.ceMixedLoading`, `Papers.arxiv_2504_04308.ceMixedSignSpace`,
  `Papers.arxiv_2504_04308.ceMixedSignSpace_isMultitaskLaw`,
  `Papers.arxiv_2504_04308.thm_gla_optim_mixed_sign_r_false`: two-task equal-block model with
  orthogonal context tasks and monotone mixed-sign query correlations `(-1 / √2, 1 / √2)` where
  `wpgdOptRisk = 2 / 3` while `glaScalarOptRisk = 5 / 6` for every delimiter gate.
* `Papers.arxiv_2504_04308.ceUnequalLoading`, `Papers.arxiv_2504_04308.ceUnequalBlockSpace`,
  `Papers.arxiv_2504_04308.ceUnequalBlockSpace_isMultitaskLaw`,
  `Papers.arxiv_2504_04308.corol_att_vs_gla_unequal_blocks_false`: unequal-block model
  (`taskLen = ![1, 2]`) satisfying `IsMultitaskLaw`, `covX = 1`, `IsBlockMultitask`, and
  `IsTaskOrderAssum`, where `linearAttOptRisk - glaScalarOptRisk = 0` while the equal-block gap
  formula evaluates to `1 / 132`.
* `Papers.arxiv_2504_04308.ceUnrestrictedGateSpace`,
  `Papers.arxiv_2504_04308.ceUnrestrictedGateSpace_isMultitaskLaw`,
  `Papers.arxiv_2504_04308.thm_gla_optim_unrestricted_gating_false`: single-task model where
  context-only scalar and vector GLA have optimal risk `wpgdOptRisk = 1 / 2`, whereas unrestricted
  token-dependent scalar and vector gating reading the label coordinate achieve risk strictly below
  `1 / 2`.

## Source correspondence

* Section `Optimization landscape of GLA` (`sec/gla_landscape.tex`): `assum order`,
  `thm:gla optim`, `thm:gla optim vector`, and `corol:att vs gla`.
* Appendix `Loss landscape of 1-layer GLA` (`supp/supp_gla_optim.tex`): `app:proof gla optim` and
  `app:gla optim vector`.

## Formalization Notes

* In `assum order`, writing `E[θ_iᵀ θ_j] = 0` for `1 ≤ i ≤ j ≤ K` fails at `i = j`
  (`assum_order_diagonal_false`), and omitting `0 ≤ E[θ_iᵀ θ]` breaks global WPGD optimality of
  scalar gating even with equal block sizes (`thm_gla_optim_mixed_sign_r_false`).
* In `corol:att vs gla`, omitting equal block sizes `n_i = n_j` invalidates the closed-form risk
  gap identity between linear attention and scalar-gated GLA
  (`corol_att_vs_gla_unequal_blocks_false`).
* In `thm:gla optim` and `thm:gla optim vector`, omitting the restriction that gating depends only
  on contextual/delimiter coordinates allows full-token gates to outperform sample-wise WPGD via
  data-dependent label weighting (`thm_gla_optim_unrestricted_gating_false`).
-/

namespace Papers.arxiv_2504_04308

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal MatrixOrder

/-! ### 1. Ramp Activation and Diagonal Refutation of Literal Order Indexing -/

/-- Continuous piecewise-linear ramp activation `min 1 (max 0 (z + 1))` valued in `[0, 1]`. -/
def rampAct (z : ℝ) : ℝ := min 1 (max 0 (z + 1))

/-- Unapplied defining formula for `rampAct`. -/
theorem rampAct_def : rampAct = fun z ↦ min 1 (max 0 (z + 1)) := by rfl

/-- Pointwise evaluation formula for `rampAct`. -/
@[simp]
theorem rampAct_apply (z : ℝ) : rampAct z = min 1 (max 0 (z + 1)) := by rfl

private lemma rampAct_mem_Icc (z : ℝ) : rampAct z ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left 0 (z + 1)), min_le_left 1 _⟩

private lemma rampAct_eq_zero_of_le {z : ℝ} (hz : z ≤ -1) : rampAct z = 0 := by
  rw [rampAct_apply, max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma rampAct_eq_one_of_nonneg {z : ℝ} (hz : 0 ≤ z) : rampAct z = 1 := by
  rw [rampAct_apply, min_eq_left (le_trans (by linarith) (le_max_right 0 (z + 1)))]

/-- Any linearly independent context-delimiter family `(c₀, cDelim)` paired with `rampAct`
satisfies `IsDelimiterGateAssum`. -/
theorem isDelimiterGateAssum_rampAct {K p : ℕ} {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ}
    (hli : LinearIndependent ℝ (Fin.cons c₀ cDelim)) :
    IsDelimiterGateAssum c₀ cDelim rampAct := by
  rw [isDelimiterGateAssum_iff]
  refine ⟨hli, ?_, rampAct_mem_Icc, ?_, ?_⟩
  · rw [rampAct_def]; fun_prop
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with z hz
    exact (rampAct_eq_zero_of_le hz).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
    exact (rampAct_eq_one_of_nonneg hz).symm

/-- On every `IsCorrelatedTaskLaw` space, each task vector `θ_i` satisfies `E[θ_iᵀ θ_i] = d ≠ 0`,
so pairwise orthogonality `E[θ_iᵀ θ_j] = 0` cannot hold on the diagonal `i = j`. -/
theorem assum_order_diagonal_false {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) :
    ∫ ω, S.θ i ω ⬝ᵥ S.θ i ω ∂S.μ = (d : ℝ) ∧
      ∫ ω, S.θ i ω ⬝ᵥ S.θ i ω ∂S.μ ≠ 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.pos_d.ne'
  have h1 := hS.taskCorrFull_eq i i
  rw [hS.taskCorrFull_diag i, eq_div_iff hd, one_mul] at h1
  exact ⟨h1.symm, h1.symm ▸ hd⟩

/-- On every `IsMultitaskLaw` space, the literal non-strict block orthogonality condition
`taskOfSample ... i ≤ taskOfSample ... j → E[θ_iᵀ θ_j] = 0` is false. -/
theorem assum_order_literal_le_false {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    ¬ ∀ i j : Fin n, taskOfSample taskLen hn i ≤ taskOfSample taskLen hn j →
      ∫ ω, S.θ i.castSucc ω ⬝ᵥ S.θ j.castSucc ω ∂S.μ = 0 := by
  intro hall
  let i₀ : Fin n := ⟨0, hS.pos_n⟩
  exact (assum_order_diagonal_false hS.correlatedTask i₀.castSucc).2 (hall i₀ i₀ le_rfl)

/-! ### 2. Mixed-Sign Query Correlations Counterexample -/

/-- Factor-loading matrix with orthogonal context rows and mixed-sign query correlations
`(-1 / √2, 1 / √2)`. -/
def ceMixedLoading : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1], ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2]]

/-- Defining formula for `ceMixedLoading`. -/
theorem ceMixedLoading_def :
    ceMixedLoading = ![![1, 0], ![0, 1], ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2]] := by rfl

/-- Two-task Gaussian multitask model (`m = 2, n = 2, d = 1, σ = 0`) with mixed-sign query
correlations `(-1 / √2, 1 / √2)`. -/
def ceMixedSignSpace : MultitaskSpace 2 1 (GaussianMultitaskCarrier 2 2 1) :=
  mkGaussianMultitaskSpace ceMixedLoading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Defining formula for `ceMixedSignSpace`. -/
theorem ceMixedSignSpace_def :
    ceMixedSignSpace =
      mkGaussianMultitaskSpace ceMixedLoading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by rfl

private lemma ceMixedLoading_row_unit (i : Fin 3) : ceMixedLoading i ⬝ᵥ ceMixedLoading i = 1 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases i
  · simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]
  · simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]
  · simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]
    field_simp [hne]; linarith

/-- `ceMixedSignSpace` satisfies `IsMultitaskLaw`. -/
theorem ceMixedSignSpace_isMultitaskLaw : IsMultitaskLaw ceMixedSignSpace :=
  mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) Matrix.PosDef.one le_rfl
    ceMixedLoading_row_unit

private lemma taskOfSample_one_one (i : Fin 2) :
    taskOfSample ![1, 1] (by decide) i = i := by
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [taskOfSample_eq_iff]
  fin_cases i <;> simp [sampleOffset_def, hIio0, hIio1]

private lemma ceMixedSignSpace_taskCorrMat :
    ceMixedSignSpace.taskCorrMat = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [ceMixedSignSpace_def, mkGaussianMultitaskSpace_taskCorrMat_apply]
  fin_cases i <;> fin_cases j <;> simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]

private lemma ceMixedSignSpace_taskCorrVec :
    ceMixedSignSpace.taskCorrVec = ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2] := by
  ext i
  rw [ceMixedSignSpace_def, mkGaussianMultitaskSpace_taskCorrVec_apply]
  fin_cases i <;> simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]

private lemma isDelimiterGateAssum_std3 :
    IsDelimiterGateAssum (![1, 0, 0] : Fin 3 → ℝ) ![![0, 1, 0], ![0, 0, 1]] rampAct := by
  refine isDelimiterGateAssum_rampAct (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [Fin.sum_univ_succ] at h0 h1 h2
  fin_cases i <;> simp_all

/-- Counterexample establishing the necessity of nonnegativity `0 ≤ E[θ_iᵀ θ]` for scalar-gated
GLA to match unconstrained WPGD: `ceMixedSignSpace` has equal block sizes, uncorrelated distinct
context tasks, and monotonically nondecreasing query correlations, yet `wpgdOptRisk = 2 / 3` while
`glaScalarOptRisk = 5 / 6` for every delimiter gate. -/
theorem thm_gla_optim_mixed_sign_r_false :
    IsMultitaskLaw ceMixedSignSpace ∧
      IsBlockMultitask ceMixedSignSpace ![1, 1] (by decide) ∧
      (∀ k₁ k₂ : Fin 2, (![1, 1] : Fin 2 → ℕ) k₁ = (![1, 1] : Fin 2 → ℕ) k₂) ∧
      (∀ i j : Fin 2, i ≠ j →
        ∫ ω, ceMixedSignSpace.θ i.castSucc ω ⬝ᵥ ceMixedSignSpace.θ j.castSucc ω
          ∂ceMixedSignSpace.μ = 0) ∧
      (∀ i j : Fin 2, i ≤ j →
        (∫ ω, ceMixedSignSpace.θ i.castSucc ω ⬝ᵥ ceMixedSignSpace.θ (Fin.last 2) ω
          ∂ceMixedSignSpace.μ) ≤
        ∫ ω, ceMixedSignSpace.θ j.castSucc ω ⬝ᵥ ceMixedSignSpace.θ (Fin.last 2) ω
          ∂ceMixedSignSpace.μ) ∧
      wpgdOptRisk ceMixedSignSpace = 2 / 3 ∧
      IsDelimiterGateAssum (![1, 0, 0] : Fin 3 → ℝ) ![![0, 1, 0], ![0, 0, 1]] rampAct ∧
      (∀ {p : ℕ} (c₀ : Fin p → ℝ) (cDelim : Fin 2 → Fin p → ℝ) (ϕ : ℝ → ℝ),
        IsDelimiterGateAssum c₀ cDelim ϕ →
          glaScalarOptRisk ceMixedSignSpace ![1, 1] (by decide) c₀ cDelim ϕ = 5 / 6 ∧
          glaScalarOptRisk ceMixedSignSpace ![1, 1] (by decide) c₀ cDelim ϕ ≠
            wpgdOptRisk ceMixedSignSpace) := by
  have hS := ceMixedSignSpace_isMultitaskLaw
  have hB : IsBlockMultitask ceMixedSignSpace ![1, 1] (by decide) := by
    rw [isBlockMultitask_iff]
    intro i j hij
    rw [taskOfSample_one_one, taskOfSample_one_one] at hij
    rw [hij]
  have heq_blk : ∀ k₁ k₂ : Fin 2, (![1, 1] : Fin 2 → ℕ) k₁ = (![1, 1] : Fin 2 → ℕ) k₂ := by
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> rfl
  have hint_eq : ∀ a b : Fin 3,
      ∫ ω, ceMixedSignSpace.θ a ω ⬝ᵥ ceMixedSignSpace.θ b ω ∂ceMixedSignSpace.μ =
        ceMixedLoading a ⬝ᵥ ceMixedLoading b := fun a b ↦ by
    have h1 := hS.correlatedTask.taskCorrFull_eq a b
    rw [Nat.cast_one, div_one, ceMixedSignSpace_def,
      mkGaussianMultitaskSpace_taskCorrFull_apply] at h1
    exact h1.symm
  have horth : ∀ i j : Fin 2, i ≠ j →
      ∫ ω, ceMixedSignSpace.θ i.castSucc ω ⬝ᵥ ceMixedSignSpace.θ j.castSucc ω
        ∂ceMixedSignSpace.μ = 0 := by
    intro i j hij
    rw [hint_eq]
    fin_cases i <;> fin_cases j <;> simp_all [ceMixedLoading, dotProduct, Fin.sum_univ_two]
  have hmono_r : ∀ i j : Fin 2, i ≤ j →
      (∫ ω, ceMixedSignSpace.θ i.castSucc ω ⬝ᵥ ceMixedSignSpace.θ (Fin.last 2) ω
        ∂ceMixedSignSpace.μ) ≤
      ∫ ω, ceMixedSignSpace.θ j.castSucc ω ⬝ᵥ ceMixedSignSpace.θ (Fin.last 2) ω
        ∂ceMixedSignSpace.μ := by
    intro i j hij
    rw [hint_eq, hint_eq]
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp [ceMixedLoading, dotProduct, Fin.sum_univ_two]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hcov : ceMixedSignSpace.covX = 1 := by simp [ceMixedSignSpace_def]
  have hσ : ceMixedSignSpace.noiseStd = 0 := by simp [ceMixedSignSpace_def]
  have hwpgd : wpgdOptRisk ceMixedSignSpace = 2 / 3 := by
    have hc := (coroll_unique hS hcov).2.2.1
    rw [hc, hσ, ceMixedSignSpace_taskCorrMat, ceMixedSignSpace_taskCorrVec]
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((1 : ℕ) + (0 : ℝ) ^ 2 + 1) • 1 =
        (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hinv : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [Nat.cast_one, one_mul, Pi.smul_def, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp [hne]; linarith
  have hw_on : wpgdOptRiskOn ceMixedSignSpace (scalarGateWeightSet ![1, 1] (by decide)) =
      5 / 6 := by
    have hR_psd := hS.correlatedTask.taskCorrMat_posSemidef
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [wpgdOptRiskOn_def]
    refine le_antisymm ?_ ?_
    · let ω₁ : Fin 2 → ℝ := blockExpand ![1, 1] (by decide) ![0, 1]
      have hω₁_mem : ω₁ ∈ scalarGateWeightSet ![1, 1] (by decide) := by
        rw [mem_scalarGateWeightSet_iff]
        refine ⟨![0, 1], fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, rfl⟩
        · fin_cases k <;> simp
        · fin_cases k₁ <;> fin_cases k₂ <;> simp_all
      have hω₁_eq : ω₁ = ![0, 1] := by
        ext i; simp only [ω₁, blockExpand_apply, taskOfSample_one_one]
      have hω₁_ne : ω₁ ≠ 0 := fun h0 ↦ by
        have := congrFun (hω₁_eq.symm.trans h0) 1; norm_num at this
      have hid := (wpgdRiskPoly_optP_identity (d := 1) ceMixedSignSpace.taskCorrVec
        ceMixedSignSpace.noiseStd hR_psd (0 : Matrix (Fin 1) (Fin 1) ℝ) hω₁_ne).1
      set P₁ := ((ω₁ ⬝ᵥ ceMixedSignSpace.taskCorrVec) /
        (((1 : ℕ) + ceMixedSignSpace.noiseStd ^ 2 + 1) * (ω₁ ⬝ᵥ ω₁) +
          ω₁ ⬝ᵥ (ceMixedSignSpace.taskCorrMat *ᵥ ω₁))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      have hval : wpgdRisk ceMixedSignSpace P₁ ω₁ = 5 / 6 := by
        rw [wpgdRisk_eq_wpgdRiskPoly hS, hcov, hid, hσ, ceMixedSignSpace_taskCorrMat,
          ceMixedSignSpace_taskCorrVec, hω₁_eq, Matrix.one_mulVec]
        simp only [Nat.cast_one, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hne2]; linarith
      rw [← hval]
      exact csInf_le (bddBelow_wpgdRisk_set ceMixedSignSpace _) ⟨P₁, ω₁, hω₁_mem, rfl⟩
    · refine le_csInf ⟨wpgdRisk ceMixedSignSpace 0 0, 0, 0,
        zero_mem_scalarGateWeightSet _ _, rfl⟩ ?_
      rintro _ ⟨P, ω, hω_mem, rfl⟩
      by_cases hω0 : ω = 0
      · subst hω0
        rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_right, hcov, hσ, Matrix.trace_one,
          Fintype.card_fin]
        norm_num
      · obtain ⟨w, hw_icc, _, hw_eq⟩ := (mem_scalarGateWeightSet_iff _ _).mp hω_mem
        have hω_coord : ω = ![w 0, w 1] := by
          ext i; rw [hw_eq, blockExpand_apply, taskOfSample_one_one]
          fin_cases i <;> rfl
        have hid := (wpgdRiskPoly_optP_identity (d := 1) ceMixedSignSpace.taskCorrVec
          ceMixedSignSpace.noiseStd hR_psd P hω0).2
        rw [wpgdRisk_eq_wpgdRiskPoly hS, hcov]
        refine le_trans ?_ hid
        rw [hσ, ceMixedSignSpace_taskCorrMat, ceMixedSignSpace_taskCorrVec, hω_coord,
          Matrix.one_mulVec]
        simp only [Nat.cast_one, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hpos_sq : 0 < w 0 * w 0 + w 1 * w 1 := by
          by_contra hle
          apply hω0; rw [hω_coord]; ext i
          have hw0 : w 0 = 0 := by nlinarith
          have hw1 : w 1 = 0 := by nlinarith
          fin_cases i <;> simp [hw0, hw1]
        have hden : 0 < (1 + 0 ^ 2 + 1) * (w 0 * w 0 + w 1 * w 1) +
            (w 0 * w 0 + w 1 * w 1) := by linarith
        have hw0_nn : 0 ≤ w 0 := (hw_icc 0).1
        have hw1_nn : 0 ≤ w 1 := (hw_icc 1).1
        have hnum_eq : (w 0 * -(1 / Real.sqrt 2) + w 1 * (1 / Real.sqrt 2)) ^ 2 =
            (w 1 - w 0) ^ 2 / 2 := by
          field_simp [hne2]; nlinarith [hsq2]
        rw [hnum_eq, one_mul, le_sub_iff_add_le, ← le_sub_iff_add_le',
          show (1 : ℝ) + 0 ^ 2 - 5 / 6 = 1 / 6 by norm_num, div_le_iff₀ hden]
        nlinarith
  refine ⟨hS, hB, heq_blk, horth, hmono_r, hwpgd, isDelimiterGateAssum_std3, ?_⟩
  intro p c₀ cDelim ϕ hGate
  have hgla : glaScalarOptRisk ceMixedSignSpace ![1, 1] (by decide) c₀ cDelim ϕ = 5 / 6 :=
    (thm_gla_optim_part1 hS hB hGate).1.trans hw_on
  exact ⟨hgla, by rw [hgla, hwpgd]; norm_num⟩

/-! ### 3. Unequal Task Block Sizes Counterexample -/

/-- Factor-loading matrix for two orthogonal tasks of unequal block lengths `1` and `2` with
uniform positive query correlations `1 / √2`. -/
def ceUnequalLoading : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1], ![0, 1], ![1 / Real.sqrt 2, 1 / Real.sqrt 2]]

/-- Defining formula for `ceUnequalLoading`. -/
theorem ceUnequalLoading_def :
    ceUnequalLoading = ![![1, 0], ![0, 1], ![0, 1], ![1 / Real.sqrt 2, 1 / Real.sqrt 2]] := by
  rfl

/-- Two-task Gaussian multitask model (`m = 2, n = 3, d = 1, σ = 0`) with unequal block lengths
`![1, 2]`. -/
def ceUnequalBlockSpace : MultitaskSpace 3 1 (GaussianMultitaskCarrier 2 3 1) :=
  mkGaussianMultitaskSpace ceUnequalLoading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Defining formula for `ceUnequalBlockSpace`. -/
theorem ceUnequalBlockSpace_def :
    ceUnequalBlockSpace =
      mkGaussianMultitaskSpace ceUnequalLoading (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
  rfl

private lemma ceUnequalLoading_row_unit (i : Fin 4) :
    ceUnequalLoading i ⬝ᵥ ceUnequalLoading i = 1 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases i
  · simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
  · simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
  · simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
  · simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
    field_simp [hne]; linarith

/-- `ceUnequalBlockSpace` satisfies `IsMultitaskLaw`. -/
theorem ceUnequalBlockSpace_isMultitaskLaw : IsMultitaskLaw ceUnequalBlockSpace :=
  mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) Matrix.PosDef.one le_rfl
    ceUnequalLoading_row_unit

private lemma taskOfSample_one_two_zero :
    taskOfSample ![1, 2] (by decide) (0 : Fin 3) = 0 := by
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  rw [taskOfSample_eq_iff]; simp [sampleOffset_def, hIio0]

private lemma taskOfSample_one_two_one :
    taskOfSample ![1, 2] (by decide) (1 : Fin 3) = 1 := by
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [taskOfSample_eq_iff]; simp [sampleOffset_def, hIio1]

private lemma taskOfSample_one_two_two :
    taskOfSample ![1, 2] (by decide) (2 : Fin 3) = 1 := by
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [taskOfSample_eq_iff]; simp [sampleOffset_def, hIio1]

private lemma ceUnequalBlockSpace_taskCorrMat :
    ceUnequalBlockSpace.taskCorrMat = Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 1, 1]] := by
  ext i j
  rw [ceUnequalBlockSpace_def, mkGaussianMultitaskSpace_taskCorrMat_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]

private lemma ceUnequalBlockSpace_taskCorrVec :
    ceUnequalBlockSpace.taskCorrVec =
      ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  ext i
  rw [ceUnequalBlockSpace_def, mkGaussianMultitaskSpace_taskCorrVec_apply]
  fin_cases i <;> simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]

/-- Counterexample establishing the necessity of equal task block sizes in the linear-attention vs
scalar-gated GLA risk-gap formula: on `ceUnequalBlockSpace` with `taskLen = ![1, 2]`,
`IsMultitaskLaw`, `covX = 1`, `IsBlockMultitask`, and `IsTaskOrderAssum` all hold, yet
`linearAttOptRisk = glaScalarOptRisk = 13 / 22` (gap `0`) whereas `wpgdOptRisk = 7 / 12` and the
equal-block gap expression evaluates to `1 / 132`. -/
theorem corol_att_vs_gla_unequal_blocks_false :
    let Rplus := ceUnequalBlockSpace.taskCorrMat +
      (1 + ceUnequalBlockSpace.noiseStd ^ 2 + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    IsMultitaskLaw ceUnequalBlockSpace ∧
      ceUnequalBlockSpace.covX = 1 ∧
      IsBlockMultitask ceUnequalBlockSpace ![1, 2] (by decide) ∧
      IsTaskOrderAssum ceUnequalBlockSpace ![1, 2] (by decide) ∧
      linearAttOptRisk ceUnequalBlockSpace = 13 / 22 ∧
      wpgdOptRisk ceUnequalBlockSpace = 7 / 12 ∧
      1 * (ceUnequalBlockSpace.taskCorrVec ⬝ᵥ
        ((Rplus⁻¹ - ((1 : Fin 3 → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
          ceUnequalBlockSpace.taskCorrVec)) = 1 / 132 ∧
      IsDelimiterGateAssum (![1, 0, 0] : Fin 3 → ℝ) ![![0, 1, 0], ![0, 0, 1]] rampAct ∧
      (∀ {p : ℕ} (c₀ : Fin p → ℝ) (cDelim : Fin 2 → Fin p → ℝ) (ϕ : ℝ → ℝ),
        IsDelimiterGateAssum c₀ cDelim ϕ →
          glaScalarOptRisk ceUnequalBlockSpace ![1, 2] (by decide) c₀ cDelim ϕ = 13 / 22 ∧
          linearAttOptRisk ceUnequalBlockSpace -
            glaScalarOptRisk ceUnequalBlockSpace ![1, 2] (by decide) c₀ cDelim ϕ = 0 ∧
          linearAttOptRisk ceUnequalBlockSpace -
            glaScalarOptRisk ceUnequalBlockSpace ![1, 2] (by decide) c₀ cDelim ϕ ≠
            1 * (ceUnequalBlockSpace.taskCorrVec ⬝ᵥ
              ((Rplus⁻¹ - ((1 : Fin 3 → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
                ceUnequalBlockSpace.taskCorrVec))) := by
  let Rplus := ceUnequalBlockSpace.taskCorrMat +
    (1 + ceUnequalBlockSpace.noiseStd ^ 2 + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hS := ceUnequalBlockSpace_isMultitaskLaw
  have hcov : ceUnequalBlockSpace.covX = 1 := by simp [ceUnequalBlockSpace_def]
  have hσ : ceUnequalBlockSpace.noiseStd = 0 := by simp [ceUnequalBlockSpace_def]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hB : IsBlockMultitask ceUnequalBlockSpace ![1, 2] (by decide) := by
    have hSame : ceUnequalBlockSpace.θ 1 = ceUnequalBlockSpace.θ 2 := by
      ext ω a
      rw [ceUnequalBlockSpace_def, mkGaussianMultitaskSpace_θ, mkGaussianMultitaskSpace_θ]
      simp [ceUnequalLoading]
    rw [isBlockMultitask_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [taskOfSample_one_two_zero, taskOfSample_one_two_one, taskOfSample_one_two_two,
        hSame] at hij ⊢
  have hint_eq : ∀ a b : Fin 4,
      ∫ ω, ceUnequalBlockSpace.θ a ω ⬝ᵥ ceUnequalBlockSpace.θ b ω ∂ceUnequalBlockSpace.μ =
        ceUnequalLoading a ⬝ᵥ ceUnequalLoading b := fun a b ↦ by
    have h1 := hS.correlatedTask.taskCorrFull_eq a b
    rw [Nat.cast_one, div_one, ceUnequalBlockSpace_def,
      mkGaussianMultitaskSpace_taskCorrFull_apply] at h1
    exact h1.symm
  have hOrd : IsTaskOrderAssum ceUnequalBlockSpace ![1, 2] (by decide) := by
    rw [isTaskOrderAssum_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · rw [hint_eq]
      fin_cases i <;> fin_cases j <;>
        simp_all [taskOfSample_one_two_zero, taskOfSample_one_two_one, taskOfSample_one_two_two,
          ceUnequalLoading, dotProduct, Fin.sum_univ_two]
    · rw [hint_eq]
      fin_cases i <;>
        simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
    · rw [hint_eq, hint_eq]
      fin_cases i <;> fin_cases j <;>
        simp [ceUnequalLoading, dotProduct, Fin.sum_univ_two]
  have hatt : linearAttOptRisk ceUnequalBlockSpace = 13 / 22 := by
    have hc := (corol_att hS hcov).2.1
    rw [hc, hσ, ceUnequalBlockSpace_taskCorrMat, ceUnequalBlockSpace_taskCorrVec]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hne2]; linarith
  let RplusMat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3, 0, 0], ![0, 3, 1], ![0, 1, 3]]
  let RplusInv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 3, 0, 0], ![0, 3 / 8, -(1 / 8)], ![0, -(1 / 8), 3 / 8]]
  have hRplus_eq : Rplus = RplusMat := by
    ext i j
    simp only [Rplus, RplusMat, ceUnequalBlockSpace_taskCorrMat, hσ, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hRplus_inv : Rplus⁻¹ = RplusInv := by
    rw [hRplus_eq]
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [RplusMat, RplusInv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hr_Rplus_r : ceUnequalBlockSpace.taskCorrVec ⬝ᵥ
      (Rplus⁻¹ *ᵥ ceUnequalBlockSpace.taskCorrVec) = 5 / 12 := by
    rw [hRplus_inv, ceUnequalBlockSpace_taskCorrVec]
    simp only [RplusInv, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp [hne2]; linarith
  have hwpgd : wpgdOptRisk ceUnequalBlockSpace = 7 / 12 := by
    have hc := (coroll_unique hS hcov).2.2.1
    have hRplus' : ceUnequalBlockSpace.taskCorrMat +
        ((1 : ℕ) + ceUnequalBlockSpace.noiseStd ^ 2 + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Rplus := by simp [Rplus]
    rw [hc, hRplus', hr_Rplus_r, hσ]; norm_num
  have hgap_val : 1 * (ceUnequalBlockSpace.taskCorrVec ⬝ᵥ
      ((Rplus⁻¹ - ((1 : Fin 3 → ℝ) ⬝ᵥ (Rplus *ᵥ 1))⁻¹ • Matrix.vecMulVec 1 1) *ᵥ
        ceUnequalBlockSpace.taskCorrVec)) = 1 / 132 := by
    have h1R1 : (1 : Fin 3 → ℝ) ⬝ᵥ (Rplus *ᵥ 1) = 11 := by
      rw [hRplus_eq]
      simp only [RplusMat, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
    have hvec : ceUnequalBlockSpace.taskCorrVec ⬝ᵥ
        (Matrix.vecMulVec (1 : Fin 3 → ℝ) 1 *ᵥ ceUnequalBlockSpace.taskCorrVec) = 9 / 2 := by
      rw [ceUnequalBlockSpace_taskCorrVec]
      simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul]
      field_simp [hne2]; linarith
    simp only [one_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hr_Rplus_r, h1R1, hvec]
    norm_num
  have hw_on : wpgdOptRiskOn ceUnequalBlockSpace (scalarGateWeightSet ![1, 2] (by decide)) =
      13 / 22 := by
    have hR_psd := hS.correlatedTask.taskCorrMat_posSemidef
    refine le_antisymm ?_ ?_
    · rw [← hatt, linearAttOptRisk_eq_wpgdOptRiskOn]
      exact wpgdOptRiskOn_mono ceUnequalBlockSpace
        (Set.singleton_subset_iff.mpr (one_mem_scalarGateWeightSet _ _)) ⟨1, rfl⟩
    · rw [wpgdOptRiskOn_def]
      refine le_csInf ⟨wpgdRisk ceUnequalBlockSpace 0 0, 0, 0,
        zero_mem_scalarGateWeightSet _ _, rfl⟩ ?_
      rintro _ ⟨P, ω, hω_mem, rfl⟩
      by_cases hω0 : ω = 0
      · subst hω0
        rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_zero_right, hcov, hσ, Matrix.trace_one,
          Fintype.card_fin]
        norm_num
      · obtain ⟨w, hw_icc, hw_mono, hw_eq⟩ := (mem_scalarGateWeightSet_iff _ _).mp hω_mem
        have hω_coord : ω = ![w 0, w 1, w 1] := by
          ext i; rw [hw_eq, blockExpand_apply]
          fin_cases i
          · simp [taskOfSample_one_two_zero]
          · simp [taskOfSample_one_two_one]
          · simp [taskOfSample_one_two_two]
        have hid := (wpgdRiskPoly_optP_identity (d := 1) ceUnequalBlockSpace.taskCorrVec
          ceUnequalBlockSpace.noiseStd hR_psd P hω0).2
        rw [wpgdRisk_eq_wpgdRiskPoly hS, hcov]
        refine le_trans ?_ hid
        rw [hσ, ceUnequalBlockSpace_taskCorrMat, ceUnequalBlockSpace_taskCorrVec, hω_coord]
        simp only [Nat.cast_one, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have hw0_nn : 0 ≤ w 0 := (hw_icc 0).1
        have hw01 : w 0 ≤ w 1 := hw_mono (by decide)
        have hpos_sq : 0 < w 0 * w 0 + w 1 * w 1 + w 1 * w 1 := by
          by_contra hle
          apply hω0; rw [hω_coord]; ext i
          have hw0 : w 0 = 0 := by nlinarith
          have hw1 : w 1 = 0 := by nlinarith
          fin_cases i <;> simp [hw0, hw1]
        have hden_eq : (1 + 0 ^ 2 + 1) * (w 0 * w 0 + w 1 * w 1 + w 1 * w 1) +
            (w 0 * (1 * w 0 + 0 * w 1 + 0 * w 1) + w 1 * (0 * w 0 + 1 * w 1 + 1 * w 1) +
              w 1 * (0 * w 0 + 1 * w 1 + 1 * w 1)) = 3 * w 0 ^ 2 + 8 * w 1 ^ 2 := by ring
        have hden : 0 < 3 * w 0 ^ 2 + 8 * w 1 ^ 2 := by nlinarith
        have hnum_eq :
            (w 0 * (1 / Real.sqrt 2) + w 1 * (1 / Real.sqrt 2) + w 1 * (1 / Real.sqrt 2)) ^ 2 =
            (w 0 + 2 * w 1) ^ 2 / 2 := by
          field_simp [hne2]; nlinarith [hsq2]
        rw [hden_eq, hnum_eq, one_mul, le_sub_iff_add_le, ← le_sub_iff_add_le',
          show (1 : ℝ) + 0 ^ 2 - 13 / 22 = 9 / 22 by norm_num, div_le_iff₀ hden]
        have hdiff : 9 * (3 * w 0 ^ 2 + 8 * w 1 ^ 2) - 11 * (w 0 + 2 * w 1) ^ 2 =
            4 * (w 1 - w 0) * (7 * w 1 - 4 * w 0) := by ring
        have h74 : 0 ≤ 7 * w 1 - 4 * w 0 := by linarith
        nlinarith
  refine ⟨hS, hcov, hB, hOrd, hatt, hwpgd, hgap_val, isDelimiterGateAssum_std3, ?_⟩
  intro p c₀ cDelim ϕ hGate
  have hgla : glaScalarOptRisk ceUnequalBlockSpace ![1, 2] (by decide) c₀ cDelim ϕ = 13 / 22 :=
    (thm_gla_optim_part1 hS hB hGate).1.trans hw_on
  have hsub0 : linearAttOptRisk ceUnequalBlockSpace -
      glaScalarOptRisk ceUnequalBlockSpace ![1, 2] (by decide) c₀ cDelim ϕ = 0 := by
    rw [hatt, hgla, sub_self]
  exact ⟨hgla, hsub0, by rw [hsub0, hgap_val]; norm_num⟩

/-! ### 4. Unrestricted Token-Dependent Gating Counterexample -/

/-- Single-task noiseless Gaussian model (`m = 1, n = 2, d = 1, σ = 0`) with identical standard
Gaussian tasks `θ_0 = θ_1 = θ_2` and unit feature variance. -/
def ceUnrestrictedGateSpace : MultitaskSpace 2 1 (GaussianMultitaskCarrier 1 2 1) :=
  mkGaussianMultitaskSpace (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Defining formula for `ceUnrestrictedGateSpace`. -/
theorem ceUnrestrictedGateSpace_def :
    ceUnrestrictedGateSpace =
      mkGaussianMultitaskSpace (Matrix.of fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by rfl

/-- `ceUnrestrictedGateSpace` satisfies `IsMultitaskLaw`. -/
theorem ceUnrestrictedGateSpace_isMultitaskLaw : IsMultitaskLaw ceUnrestrictedGateSpace :=
  mkGaussianMultitaskSpace_isMultitaskLaw (by decide) (by decide) Matrix.PosDef.one le_rfl
    fun _ ↦ by simp [dotProduct]

private def unresF (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * (rampAct (16 + p.1 * p.2) - 1) * (2 * p.2 ^ 2 + 3 * rampAct (16 + p.1 * p.2) - 5)

private def unresG (r : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  r.2.2 ^ 2 * (r.1.1 ^ 2 * (1 - (1 / 4) * (rampAct (16 + r.1.1 * r.1.2) * r.2.1 ^ 2 +
    r.1.2 ^ 2)) ^ 2)

private lemma integrable_pow_two_stdGauss :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hexp : Integrable (fun x : ℝ ↦ 4 * (Real.exp (1 * x) + Real.exp ((-1) * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))).const_mul 4
  refine hexp.mono' ((continuous_id.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have h1 : |x| / 2 + 1 ≤ Real.exp (|x| / 2) := Real.add_one_le_exp (|x| / 2)
  have h2 : (|x| / 2) ^ 2 ≤ (Real.exp (|x| / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) 2
  have h3 : (Real.exp (|x| / 2)) ^ 2 = Real.exp |x| := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h4 : x ^ 2 ≤ 4 * Real.exp |x| := by
    have : (|x| / 2) ^ 2 = x ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
    linarith
  have h5 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos ((-1) * x), show Real.exp x = Real.exp (1 * x) by ring_nf]
    · rw [abs_of_neg hx]
      linarith [Real.exp_pos (1 * x), show Real.exp (-x) = Real.exp ((-1) * x) by ring_nf]
  linarith

private lemma integrable_pow_four_stdGauss :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  have hexp : Integrable (fun x : ℝ ↦ 256 * (Real.exp (1 * x) + Real.exp ((-1) * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))).const_mul 256
  refine hexp.mono' ((continuous_id.pow 4).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx4_nn : 0 ≤ x ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hx4_nn]
  have h1 : |x| / 4 + 1 ≤ Real.exp (|x| / 4) := Real.add_one_le_exp (|x| / 4)
  have h2 : (|x| / 4) ^ 4 ≤ (Real.exp (|x| / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) 4
  have h3 : (Real.exp (|x| / 4)) ^ 4 = Real.exp |x| := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : x ^ 4 ≤ 256 * Real.exp |x| := by
    have habs4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    have : (|x| / 4) ^ 4 = x ^ 4 / 256 := by rw [div_pow, habs4]; norm_num
    linarith
  have h5 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos ((-1) * x), show Real.exp x = Real.exp (1 * x) by ring_nf]
    · rw [abs_of_neg hx]
      linarith [Real.exp_pos (1 * x), show Real.exp (-x) = Real.exp ((-1) * x) by ring_nf]
  linarith

private lemma integral_sq_stdGauss : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integral_pow_four_stdGauss : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integrable_unresF :
    Integrable unresF ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure (gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have hdom : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (2 * p.2 ^ 2 + 5))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_pow_two_stdGauss.mul_prod
      ((integrable_pow_two_stdGauss.const_mul 2).add (integrable_const 5))
  have hcont : Continuous unresF := by
    have hr : Continuous rampAct := by rw [rampAct_def]; fun_prop
    unfold unresF; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, unresF, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.1)]
  have hU := rampAct_mem_Icc (16 + p.1 * p.2)
  have h1 : |rampAct (16 + p.1 * p.2) - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hU.1], by linarith [hU.2]⟩
  have h2 : |2 * p.2 ^ 2 + 3 * rampAct (16 + p.1 * p.2) - 5| ≤ 2 * p.2 ^ 2 + 5 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg p.2, hU.1], by nlinarith [sq_nonneg p.2, hU.2]⟩
  calc
    p.1 ^ 2 * |rampAct (16 + p.1 * p.2) - 1| *
        |2 * p.2 ^ 2 + 3 * rampAct (16 + p.1 * p.2) - 5|
        ≤ p.1 ^ 2 * 1 * (2 * p.2 ^ 2 + 5) := by
          gcongr
    _ = p.1 ^ 2 * (2 * p.2 ^ 2 + 5) := by ring

private lemma integrable_unresG :
    Integrable unresG
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  have : IsProbabilityMeasure (gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have h1p : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) = fun x ↦ (1 + 2 * x ^ 2) + x ^ 4 := by
      ext x; ring
    rw [heq]
    exact ((integrable_const 1).add (integrable_pow_two_stdGauss.const_mul 2)).add
      integrable_pow_four_stdGauss
  have hM1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (1 + p.2 ^ 2) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_pow_two_stdGauss.mul_prod h1p
  have hM2 : Integrable (fun q : ℝ × ℝ ↦ (1 + q.1 ^ 2) ^ 2 * q.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h1p.mul_prod integrable_pow_two_stdGauss
  have hcont : Continuous unresG := by
    have hr : Continuous rampAct := by rw [rampAct_def]; fun_prop
    unfold unresG; fun_prop
  refine (hM1.mul_prod hM2).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  have hnn : 0 ≤ unresG r := by unfold unresG; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold unresG
  have hU := rampAct_mem_Icc (16 + r.1.1 * r.1.2)
  set t := (1 / 4 : ℝ) * (rampAct (16 + r.1.1 * r.1.2) * r.2.1 ^ 2 + r.1.2 ^ 2)
  have ht0 : 0 ≤ t :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hU.1 (sq_nonneg _)) (sq_nonneg _))
  have ht_le : t ≤ r.2.1 ^ 2 + r.1.2 ^ 2 := by
    have : rampAct (16 + r.1.1 * r.1.2) * r.2.1 ^ 2 ≤ 1 * r.2.1 ^ 2 :=
      mul_le_mul_of_nonneg_right hU.2 (sq_nonneg _)
    dsimp only [t]; nlinarith [sq_nonneg r.2.1, sq_nonneg r.1.2]
  have hsq_le : (1 - t) ^ 2 ≤ ((1 + r.2.1 ^ 2) * (1 + r.1.2 ^ 2)) ^ 2 := by
    have hprod : 1 + r.2.1 ^ 2 + r.1.2 ^ 2 ≤ (1 + r.2.1 ^ 2) * (1 + r.1.2 ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg r.2.1) (sq_nonneg r.1.2)]
    nlinarith
  calc
    r.2.2 ^ 2 * (r.1.1 ^ 2 * (1 - t) ^ 2)
        ≤ r.2.2 ^ 2 * (r.1.1 ^ 2 * ((1 + r.2.1 ^ 2) * (1 + r.1.2 ^ 2)) ^ 2) := by gcongr
    _ = (r.1.1 ^ 2 * (1 + r.1.2 ^ 2) ^ 2) * ((1 + r.2.1 ^ 2) ^ 2 * r.2.2 ^ 2) := by ring

private lemma integral_unresG_eq :
    ∫ r, unresG r ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      1 / 2 + (1 / 16) * ∫ p, unresF p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ₁ := gaussianReal 0 1
  have : IsProbabilityMeasure γ₁ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  rw [integral_prod _ integrable_unresG]
  let H₀ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * (11 / 16 - (3 / 8) * p.2 ^ 2 + (1 / 16) * p.2 ^ 4)
  have hinner : ∀ p : ℝ × ℝ,
      ∫ q : ℝ × ℝ, unresG (p, q) ∂(γ₁.prod γ₁) = H₀ p + (1 / 16) * unresF p := fun p ↦ by
    let U := rampAct (16 + p.1 * p.2)
    let f₀ : ℝ → ℝ := fun x₀ ↦ p.1 ^ 2 * (1 - (1 / 4) * (U * x₀ ^ 2 + p.2 ^ 2)) ^ 2
    have hmul : (fun q : ℝ × ℝ ↦ unresG (p, q)) =
        fun q ↦ f₀ q.1 * (fun x : ℝ ↦ x ^ 2) q.2 := by
      ext q; simp only [unresG, f₀, U]; ring
    rw [hmul, integral_prod_mul f₀ (fun x : ℝ ↦ x ^ 2), integral_sq_stdGauss, mul_one]
    have hf₀_poly : f₀ = fun x₀ ↦
        (p.1 ^ 2 * (1 - (1 / 4) * p.2 ^ 2) ^ 2 +
          (-(1 / 2) * p.1 ^ 2 * U * (1 - (1 / 4) * p.2 ^ 2)) * x₀ ^ 2) +
          ((1 / 16) * p.1 ^ 2 * U ^ 2) * x₀ ^ 4 := by
      ext x₀; dsimp only [f₀]; ring
    have hint1 : Integrable (fun x₀ : ℝ ↦
        p.1 ^ 2 * (1 - (1 / 4) * p.2 ^ 2) ^ 2 +
          (-(1 / 2) * p.1 ^ 2 * U * (1 - (1 / 4) * p.2 ^ 2)) * x₀ ^ 2) γ₁ :=
      (integrable_const _).add (integrable_pow_two_stdGauss.const_mul _)
    have hint2 : Integrable (fun x₀ : ℝ ↦ ((1 / 16) * p.1 ^ 2 * U ^ 2) * x₀ ^ 4) γ₁ :=
      integrable_pow_four_stdGauss.const_mul _
    rw [hf₀_poly, integral_add hint1 hint2,
      integral_add (integrable_const _) (integrable_pow_two_stdGauss.const_mul _),
      integral_const, integral_const_mul, integral_const_mul,
      integral_sq_stdGauss, integral_pow_four_stdGauss]
    simp only [probReal_univ, smul_eq_mul, one_mul, H₀, unresF, U]
    ring
  dsimp only [γ₁] at hinner
  simp_rw [hinner]
  have hH₀_int : Integrable H₀ (γ₁.prod γ₁) :=
    integrable_pow_two_stdGauss.mul_prod
      (((integrable_const (11 / 16 : ℝ)).sub
        (integrable_pow_two_stdGauss.const_mul (3 / 8))).add
          (integrable_pow_four_stdGauss.const_mul (1 / 16)))
  rw [integral_add hH₀_int (integrable_unresF.const_mul (1 / 16)), integral_const_mul]
  congr 1
  dsimp only [γ₁]
  have hint_sub : Integrable (fun x : ℝ ↦ 11 / 16 - (3 / 8) * x ^ 2) (gaussianReal 0 1) :=
    (integrable_const (11 / 16 : ℝ)).sub (integrable_pow_two_stdGauss.const_mul (3 / 8))
  rw [integral_prod_mul (fun x : ℝ ↦ x ^ 2)
      (fun x : ℝ ↦ (11 / 16 - (3 / 8) * x ^ 2) + (1 / 16) * x ^ 4),
    integral_sq_stdGauss, one_mul,
    integral_add hint_sub (integrable_pow_four_stdGauss.const_mul (1 / 16)),
    integral_sub (integrable_const (11 / 16 : ℝ))
      (integrable_pow_two_stdGauss.const_mul (3 / 8)),
    integral_const, integral_const_mul, integral_const_mul,
    integral_sq_stdGauss, integral_pow_four_stdGauss]
  simp only [probReal_univ, smul_eq_mul]; norm_num

private lemma integral_unresF_neg :
    ∫ p, unresF p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) < 0 := by
  let γ₁ := gaussianReal 0 1
  let ν₂ := γ₁.prod γ₁
  have : IsProbabilityMeasure γ₁ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  let B_bad : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 < -16 ∧ p.2 ^ 2 < 5 / 2}
  have hB_bad_meas : MeasurableSet B_bad :=
    ((isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_snd.pow 2) continuous_const)).measurableSet
  rw [← integral_add_compl hB_bad_meas integrable_unresF]
  -- Upper bound on `B_bad`
  let g_tail : ℝ → ℝ := fun θ ↦ 20 * Real.exp (-40) * (Real.exp (5 * θ) + Real.exp ((-5) * θ))
  have hg_tail_int : Integrable g_tail γ₁ :=
    ((integrable_exp_mul_gaussianReal 5).add
      (integrable_exp_mul_gaussianReal (-5))).const_mul (20 * Real.exp (-40))
  have hbad_le : ∫ p in B_bad, unresF p ∂ν₂ ≤ 40 * Real.exp (-55 / 2) := by
    rw [← integral_indicator hB_bad_meas]
    have hpt : ∀ p : ℝ × ℝ, Set.indicator B_bad unresF p ≤
        g_tail p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 := fun p ↦ by
      dsimp only; rw [mul_one]
      by_cases hp : p ∈ B_bad
      · rw [Set.indicator_of_mem hp]
        obtain ⟨hpx, hx2⟩ := hp
        have hθ2_gt : 100 < p.1 ^ 2 := by
          have h256 : 256 < (p.1 * p.2) ^ 2 := by nlinarith
          rw [mul_pow] at h256
          nlinarith [sq_nonneg p.1]
        have habs_ge : 10 ≤ |p.1| := by
          by_contra hlt
          have : p.1 ^ 2 < 100 := by
            rw [← sq_abs]; nlinarith [abs_nonneg p.1]
          linarith
        have hU := rampAct_mem_Icc (16 + p.1 * p.2)
        have hF_le : unresF p ≤ 5 * p.1 ^ 2 := by
          unfold unresF
          have hfac : (rampAct (16 + p.1 * p.2) - 1) *
              (2 * p.2 ^ 2 + 3 * rampAct (16 + p.1 * p.2) - 5) ≤ 5 := by
            nlinarith [sq_nonneg p.2, hU.1, hU.2]
          nlinarith [sq_nonneg p.1]
        have hsq_exp : p.1 ^ 2 ≤ 4 * Real.exp |p.1| := by
          have h1 := Real.add_one_le_exp (|p.1| / 2)
          have h2 : (|p.1| / 2) ^ 2 ≤ (Real.exp (|p.1| / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg p.1]) 2
          have h3 : (Real.exp (|p.1| / 2)) ^ 2 = Real.exp |p.1| := by
            rw [sq, ← Real.exp_add]; ring_nf
          have h4 : (|p.1| / 2) ^ 2 = p.1 ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
          linarith
        have hexp_shift : Real.exp |p.1| ≤ Real.exp (-40) * Real.exp (5 * |p.1|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hexp_abs : Real.exp (5 * |p.1|) ≤ Real.exp (5 * p.1) + Real.exp ((-5) * p.1) := by
          rcases le_or_gt 0 p.1 with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-5) * p.1)]
          · rw [abs_of_neg h0]
            linarith [Real.exp_pos (5 * p.1),
              show Real.exp (5 * -p.1) = Real.exp ((-5) * p.1) by ring_nf]
        dsimp only [g_tail]
        have hpos40 : 0 < Real.exp (-40) := Real.exp_pos _
        calc
          unresF p ≤ 5 * p.1 ^ 2 := hF_le
          _ ≤ 20 * Real.exp |p.1| := by linarith
          _ ≤ 20 * (Real.exp (-40) * Real.exp (5 * |p.1|)) := by linarith
          _ ≤ 20 * Real.exp (-40) * (Real.exp (5 * p.1) + Real.exp ((-5) * p.1)) := by nlinarith
      · rw [Set.indicator_of_notMem hp]
        dsimp only [g_tail]; positivity
    have hmono := integral_mono (integrable_unresF.indicator hB_bad_meas)
      (hg_tail_int.mul_prod (integrable_const 1)) hpt
    refine hmono.trans ?_
    change ∫ p : ℝ × ℝ, g_tail p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂(γ₁.prod γ₁) ≤ _
    rw [integral_prod_mul g_tail (fun _ : ℝ ↦ (1 : ℝ)), integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one, g_tail]
    rw [integral_const_mul, integral_add (integrable_exp_mul_gaussianReal 5)
      (integrable_exp_mul_gaussianReal (-5))]
    have hmgf5 : ∫ θ : ℝ, Real.exp (5 * θ) ∂γ₁ = Real.exp (25 / 2) := by
      have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 5
      rw [mgf] at h
      exact h.trans (by congr 1; simp; norm_num)
    have hmgf_neg5 : ∫ θ : ℝ, Real.exp ((-5) * θ) ∂γ₁ = Real.exp (25 / 2) := by
      have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-5)
      rw [mgf] at h
      exact h.trans (by congr 1; simp; norm_num)
    rw [hmgf5, hmgf_neg5]
    have hexp_eq : 20 * Real.exp (-40) * (Real.exp (25 / 2) + Real.exp (25 / 2)) =
        40 * Real.exp (-55 / 2) := by
      calc
        20 * Real.exp (-40) * (Real.exp (25 / 2) + Real.exp (25 / 2))
            = 40 * (Real.exp (-40) * Real.exp (25 / 2)) := by ring
        _ = 40 * Real.exp (-55 / 2) := by rw [← Real.exp_add]; norm_num
    exact hexp_eq.le
  -- Upper bound on `B_badᶜ` via compact box `B_good`
  let I_pos : Set ℝ := Set.Icc (17 / 4) (19 / 4)
  let I_neg : Set ℝ := Set.Icc (-19 / 4) (-17 / 4)
  let B_good : Set (ℝ × ℝ) := I_pos ×ˢ I_neg
  have hB_good_meas : MeasurableSet B_good := measurableSet_Icc.prod measurableSet_Icc
  have hI_pos_lb : (1 / 6) * Real.exp (-361 / 32) ≤ (γ₁ I_pos).toReal := by
    have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    have hmeas_eq : γ₁ I_pos = ENNReal.ofReal (∫ x in I_pos, gaussianPDFReal 0 1 x) :=
      gaussianReal_apply_eq_integral 0 hv1 I_pos
    have hint_nn : 0 ≤ ∫ x in I_pos, gaussianPDFReal 0 1 x :=
      setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
    rw [hmeas_eq, ENNReal.toReal_ofReal hint_nn]
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hsqrt_pos hsqrt_le
    have hpdf_lb : ∀ x ∈ I_pos, (1 / 3) * Real.exp (-361 / 32) ≤ gaussianPDFReal 0 1 x := by
      rintro x ⟨hx1, hx2⟩
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp_ge : Real.exp (-361 / 32) ≤ Real.exp (-x ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hinv_ge hexp_ge (Real.exp_nonneg _) (by positivity)
    have hvol_lt : volume I_pos < ⊤ := by simp [I_pos, Real.volume_Icc]
    have hmono := setIntegral_mono_on (integrableOn_const hvol_lt.ne)
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf_lb
    rw [setIntegral_const, Measure.real_def, show I_pos = Set.Icc (17 / 4 : ℝ) (19 / 4) from rfl,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hmono
    linarith
  have hI_neg_eq : γ₁ I_neg = γ₁ I_pos := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' I_pos = I_neg := by
      ext x; simp only [Set.mem_preimage, I_pos, I_neg, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmap : γ₁.map (fun x : ℝ ↦ -x) = γ₁ := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    calc
      γ₁ I_neg = γ₁ ((fun x : ℝ ↦ -x) ⁻¹' I_pos) := by rw [hpre]
      _ = (γ₁.map (fun x : ℝ ↦ -x)) I_pos :=
            (Measure.map_apply measurable_neg measurableSet_Icc).symm
      _ = γ₁ I_pos := by rw [hmap]
  have hcompl_le : ∫ p in B_badᶜ, unresF p ∂ν₂ ≤ -13 * Real.exp (-23) := by
    rw [← integral_indicator hB_bad_meas.compl]
    have hpt : ∀ p : ℝ × ℝ,
        Set.indicator B_badᶜ unresF p ≤ Set.indicator B_good (fun _ ↦ (-500 : ℝ)) p := fun p ↦ by
      by_cases hg : p ∈ B_good
      · have ⟨⟨hθ1, _⟩, ⟨_, hx2⟩⟩ := hg
        have hnot_bad : p ∈ B_badᶜ := by
          simp only [Set.mem_compl_iff, B_bad, Set.mem_ofPred_eq, not_and_or, not_lt]
          exact Or.inr (by nlinarith)
        rw [Set.indicator_of_mem hnot_bad, Set.indicator_of_mem hg]
        have hprod_le : p.1 * p.2 ≤ -289 / 16 := by nlinarith
        have hr0 : rampAct (16 + p.1 * p.2) = 0 :=
          rampAct_eq_zero_of_le (by linarith)
        unfold unresF; rw [hr0]
        have hθ_sq : 289 / 16 ≤ p.1 ^ 2 := by nlinarith
        have hx_sq : 289 / 16 ≤ p.2 ^ 2 := by nlinarith
        nlinarith
      · rw [Set.indicator_of_notMem hg]
        by_cases hc : p ∈ B_badᶜ
        · rw [Set.indicator_of_mem hc]
          simp only [Set.mem_compl_iff, B_bad, Set.mem_ofPred_eq, not_and_or, not_lt] at hc
          unfold unresF
          rcases hc with h16 | hx52
          · rw [rampAct_eq_one_of_nonneg (by linarith)]; ring_nf; exact le_rfl
          · have hU := rampAct_mem_Icc (16 + p.1 * p.2)
            have h1 : rampAct (16 + p.1 * p.2) - 1 ≤ 0 := by linarith [hU.2]
            have h2 : 0 ≤ 2 * p.2 ^ 2 + 3 * rampAct (16 + p.1 * p.2) - 5 := by
              linarith [hU.1]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p.1) h1) h2
        · rw [Set.indicator_of_notMem hc]
    have hmono := integral_mono (integrable_unresF.indicator hB_bad_meas.compl)
      ((integrable_const (-500 : ℝ)).indicator hB_good_meas) hpt
    rw [integral_indicator hB_good_meas, setIntegral_const, smul_eq_mul] at hmono
    have hprod_real : ν₂.real B_good = (γ₁ I_pos).toReal * (γ₁ I_pos).toReal := by
      rw [Measure.real_def, show ν₂ B_good = γ₁ I_pos * γ₁ I_neg from Measure.prod_prod I_pos I_neg,
        hI_neg_eq, ENNReal.toReal_mul]
    have hbox_lb : (1 / 36) * Real.exp (-361 / 16) ≤ ν₂.real B_good := by
      rw [hprod_real]
      have hpos : 0 ≤ (1 / 6) * Real.exp (-361 / 32) := by positivity
      calc
        (1 / 36) * Real.exp (-361 / 16)
            = ((1 / 6) * Real.exp (-361 / 32)) * ((1 / 6) * Real.exp (-361 / 32)) := by
              rw [show (1 / 36 : ℝ) = (1 / 6) * (1 / 6) by norm_num,
                show (-361 / 16 : ℝ) = -361 / 32 + (-361 / 32) by norm_num, Real.exp_add]
              ring
        _ ≤ (γ₁ I_pos).toReal * (γ₁ I_pos).toReal :=
              mul_le_mul hI_pos_lb hI_pos_lb hpos (le_trans hpos hI_pos_lb)
    have hexp_cmp : Real.exp (-23) ≤ Real.exp (-361 / 16) := Real.exp_le_exp.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-23) := Real.exp_pos _
    nlinarith
  -- Combine `B_bad` and `B_badᶜ`
  have hsum_neg : 40 * Real.exp (-55 / 2) + (-13 * Real.exp (-23)) < 0 := by
    have hexp23 : Real.exp (-23) = Real.exp (-55 / 2) * Real.exp (9 / 2) := by
      rw [← Real.exp_add]; norm_num
    have hexp92 : 11 / 2 ≤ Real.exp (9 / 2) := by linarith [Real.add_one_le_exp (9 / 2 : ℝ)]
    have hexp_pos : 0 < Real.exp (-55 / 2) := Real.exp_pos _
    rw [hexp23]; nlinarith
  linarith

private lemma coord4_measurePreserving :
    MeasurePreserving
      (fun a : GaussianMultitaskCarrier 1 2 1 ↦
        (((a.1 0).ofLp 0, (a.2.1 1).ofLp 0), ((a.2.1 0).ofLp 0, (a.2.1 2).ofLp 0)))
      ceUnrestrictedGateSpace.μ
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  let γ₁ := gaussianReal 0 1
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let ν₁ := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have : IsProbabilityMeasure γ₁ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have : IsProbabilityMeasure (stdGaussian E₁) := inferInstance
  have : IsProbabilityMeasure ν₁ := inferInstance
  have : ∀ _ : Fin 1, IsProbabilityMeasure (stdGaussian E₁) := fun _ ↦ inferInstance
  have : ∀ _ : Fin 3, IsProbabilityMeasure ν₁ := fun _ ↦ inferInstance
  have : ∀ _ : Fin 3, IsProbabilityMeasure (gaussianReal 0 ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hev : MeasurePreserving (fun v : E₁ ↦ v 0) ν₁ γ₁ := by
    simpa [γ₁, ν₁] using
      measurePreserving_eval_multivariateGaussian (μ := (0 : E₁))
        (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := (0 : Fin 1))
  have hev_std : MeasurePreserving (fun v : E₁ ↦ v 0) (stdGaussian E₁) γ₁ := by
    dsimp only [ν₁] at hev
    rwa [multivariateGaussian_zero_one] at hev
  have hmp_θ : MeasurePreserving (fun u : Fin 1 → E₁ ↦ (u 0).ofLp 0)
      (Measure.pi fun _ : Fin 1 ↦ stdGaussian E₁) γ₁ :=
    hev_std.comp (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ stdGaussian E₁) 0)
  have hmp_pi : MeasurePreserving (fun (v : Fin 3 → E₁) (i : Fin 3) ↦ (v i).ofLp 0)
      (Measure.pi fun _ : Fin 3 ↦ ν₁) (Measure.pi fun _ : Fin 3 ↦ γ₁) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hev
  have hmp_split : MeasurePreserving
      (fun w : Fin 3 → ℝ ↦ (w 1, (w 0, w 2)))
      (Measure.pi fun _ : Fin 3 ↦ γ₁) (γ₁.prod (γ₁.prod γ₁)) := by
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ γ₁) 1
    have h2 := (MeasurePreserving.id γ₁).prod
      (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ γ₁))
    have hcomp := h2.comp h1
    have hfun : ((Prod.map id ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ)) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1)) =
        fun w : Fin 3 → ℝ ↦ (w 1, (w 0, w 2)) := by
      ext w <;> rfl
    rwa [hfun] at hcomp
  have hmp_x : MeasurePreserving
      (fun v : Fin 3 → E₁ ↦ ((v 1).ofLp 0, ((v 0).ofLp 0, (v 2).ofLp 0)))
      (Measure.pi fun _ : Fin 3 ↦ ν₁) (γ₁.prod (γ₁.prod γ₁)) :=
    hmp_split.comp hmp_pi
  have hmp_12 : MeasurePreserving
      (fun a : GaussianMultitaskCarrier 1 2 1 ↦
        ((a.1 0).ofLp 0, ((a.2.1 1).ofLp 0, ((a.2.1 0).ofLp 0, (a.2.1 2).ofLp 0))))
      ceUnrestrictedGateSpace.μ (γ₁.prod (γ₁.prod (γ₁.prod γ₁))) := by
    rw [ceUnrestrictedGateSpace_def, mkGaussianMultitaskSpace_μ, gaussianMultitaskMeasure_def]
    exact hmp_θ.prod (hmp_x.comp MeasureTheory.measurePreserving_fst)
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))).symm
      (γ₁.prod (γ₁.prod (γ₁.prod γ₁))) ((γ₁.prod γ₁).prod (γ₁.prod γ₁)) :=
    (MeasureTheory.measurePreserving_prodAssoc γ₁ γ₁ (γ₁.prod γ₁)).symm _
  exact hassoc.comp hmp_12

/-- Counterexample establishing the necessity of restricting gating to contextual/delimiter
coordinates: on `ceUnrestrictedGateSpace`, both unconstrained WPGD and context-only scalar and
vector GLA have optimal population risk `1 / 2`, whereas unrestricted token-dependent scalar gating
(and hence unrestricted vector gating) reading the label coordinate achieves population risk
strictly less than `1 / 2`. -/
theorem thm_gla_optim_unrestricted_gating_false :
    let c₀ : Fin 2 → ℝ := ![1, 0]
    let cDelim : Fin 1 → Fin 2 → ℝ := ![![0, 1]]
    let w_full : Fin ((1 + 1) + 2) → ℝ := ![0, 1, 16, 0]
    let G_unrest : (Fin ((1 + 1) + 2) → ℝ) →
        Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
      fun z ↦ Matrix.of fun _ _ ↦ rampAct (w_full ⬝ᵥ z)
    let W_full : Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
      Matrix.of fun _ ↦ w_full
    let G_vec : (Fin ((1 + 1) + 2) → ℝ) →
        Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
      fun z ↦ Matrix.of fun a _ ↦ rampAct ((W_full *ᵥ z) a)
    let u : Fin ((1 + 1) + 2) → ℝ := Pi.single (Fin.castAdd 2 (Fin.last 1)) 1
    let h : Fin ((1 + 1) + 2) → ℝ := Pi.single (Fin.castAdd 2 (Fin.last 1)) 1
    let P_k : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P_q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    IsMultitaskLaw ceUnrestrictedGateSpace ∧
      IsBlockMultitask ceUnrestrictedGateSpace ![2] rfl ∧
      IsDelimiterGateAssum c₀ cDelim rampAct ∧
      IsTaskOrderAssum ceUnrestrictedGateSpace ![2] rfl ∧
      (∀ k₁ k₂ : Fin 1, (![2] : Fin 1 → ℕ) k₁ = (![2] : Fin 1 → ℕ) k₂) ∧
      wpgdOptRisk ceUnrestrictedGateSpace = 1 / 2 ∧
      wpgdOptRiskOn ceUnrestrictedGateSpace (scalarGateWeightSet ![2] rfl) = 1 / 2 ∧
      glaScalarOptRisk ceUnrestrictedGateSpace ![2] rfl c₀ cDelim rampAct = 1 / 2 ∧
      glaVectorOptRisk ceUnrestrictedGateSpace ![2] rfl c₀ cDelim rampAct = 1 / 2 ∧
      (∫ a, (ceUnrestrictedGateSpace.queryLabel a -
        glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix G_unrest
          (mtlPrompt ![2] rfl c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
            (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
          (Fin.last 3) (Fin.castAdd 2 (Fin.last 1))) ^ 2 ∂ceUnrestrictedGateSpace.μ) <
        wpgdOptRisk ceUnrestrictedGateSpace ∧
      (∫ a, (ceUnrestrictedGateSpace.queryLabel a -
        h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u) G_vec
          (mtlPrompt ![2] rfl c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
            (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
          (Fin.last 3)) ^ 2 ∂ceUnrestrictedGateSpace.μ) <
        wpgdOptRisk ceUnrestrictedGateSpace := by
  let c₀ : Fin 2 → ℝ := ![1, 0]
  let cDelim : Fin 1 → Fin 2 → ℝ := ![![0, 1]]
  let w_full : Fin ((1 + 1) + 2) → ℝ := ![0, 1, 16, 0]
  let G_unrest : (Fin ((1 + 1) + 2) → ℝ) →
      Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
    fun z ↦ Matrix.of fun _ _ ↦ rampAct (w_full ⬝ᵥ z)
  let W_full : Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
    Matrix.of fun _ ↦ w_full
  let G_vec : (Fin ((1 + 1) + 2) → ℝ) →
      Matrix (Fin ((1 + 1) + 2)) (Fin ((1 + 1) + 2)) ℝ :=
    fun z ↦ Matrix.of fun a _ ↦ rampAct ((W_full *ᵥ z) a)
  let u : Fin ((1 + 1) + 2) → ℝ := Pi.single (Fin.castAdd 2 (Fin.last 1)) 1
  let h : Fin ((1 + 1) + 2) → ℝ := Pi.single (Fin.castAdd 2 (Fin.last 1)) 1
  let P_k : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P_q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  have hn2 : ∑ k : Fin 1, (![2] : Fin 1 → ℕ) k = 2 := by decide
  have hS := ceUnrestrictedGateSpace_isMultitaskLaw
  have hB : IsBlockMultitask ceUnrestrictedGateSpace ![2] hn2 := by
    rw [isBlockMultitask_iff]
    intro i j _; ext ω a; simp [ceUnrestrictedGateSpace_def]
  have hGate : IsDelimiterGateAssum c₀ cDelim rampAct := by
    refine isDelimiterGateAssum_rampAct (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Fin.sum_univ_succ, c₀, cDelim] at h0 h1
    fin_cases i <;> simp_all
  have hint_one : ∀ a b : Fin 3,
      ∫ ω, ceUnrestrictedGateSpace.θ a ω ⬝ᵥ ceUnrestrictedGateSpace.θ b ω
        ∂ceUnrestrictedGateSpace.μ = 1 := fun a b ↦ by
    have h1 := hS.correlatedTask.taskCorrFull_eq a b
    have htf : ceUnrestrictedGateSpace.taskCorrFull a b = 1 := by
      rw [ceUnrestrictedGateSpace_def, mkGaussianMultitaskSpace_taskCorrFull_apply]
      simp [dotProduct]
    rw [Nat.cast_one, div_one, htf] at h1
    exact h1.symm
  have hOrd : IsTaskOrderAssum ceUnrestrictedGateSpace ![2] hn2 := by
    rw [isTaskOrderAssum_iff]
    refine ⟨fun i j hij ↦ absurd (Subsingleton.elim _ _) hij,
      fun i ↦ by rw [hint_one]; norm_num,
      fun i j _ ↦ by rw [hint_one, hint_one]⟩
  have heq_blk : ∀ k₁ k₂ : Fin 1, (![2] : Fin 1 → ℕ) k₁ = (![2] : Fin 1 → ℕ) k₂ :=
    fun k₁ k₂ ↦ congrArg _ (Subsingleton.elim k₁ k₂)
  have hcov : ceUnrestrictedGateSpace.covX = 1 := by simp [ceUnrestrictedGateSpace_def]
  have hσ : ceUnrestrictedGateSpace.noiseStd = 0 := by simp [ceUnrestrictedGateSpace_def]
  have hwpgd : wpgdOptRisk ceUnrestrictedGateSpace = 1 / 2 := by
    have hc := (coroll_unique hS hcov).2.2.1
    rw [hc, hσ]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
    let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 8, -(1 / 8)], ![-(1 / 8), 3 / 8]]
    have hmat : ceUnrestrictedGateSpace.taskCorrMat +
        ((1 : ℕ) + (0 : ℝ) ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = B := by
      ext i j
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
      rw [ceUnrestrictedGateSpace_def, mkGaussianMultitaskSpace_taskCorrMat_apply]
      fin_cases i <;> fin_cases j <;> simp [dotProduct] <;> norm_num
    have hinv : B⁻¹ = Binv := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [B, Binv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hr : ceUnrestrictedGateSpace.taskCorrVec = ![1, 1] := by
      ext i; rw [ceUnrestrictedGateSpace_def, mkGaussianMultitaskSpace_taskCorrVec_apply]
      fin_cases i <;> simp [dotProduct]
    rw [hmat, hinv, hr]
    simp only [Binv, Nat.cast_one, one_mul, Matrix.mulVec, Matrix.of_apply, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hw_on : wpgdOptRiskOn ceUnrestrictedGateSpace (scalarGateWeightSet ![2] hn2) = 1 / 2 :=
    (thm_gla_optim_part2 hS hB hGate hOrd heq_blk).1.trans hwpgd
  have hgla_s : glaScalarOptRisk ceUnrestrictedGateSpace ![2] hn2 c₀ cDelim rampAct = 1 / 2 :=
    (thm_gla_optim_part2 hS hB hGate hOrd heq_blk).2.trans hwpgd
  have hgla_v : glaVectorOptRisk ceUnrestrictedGateSpace ![2] hn2 c₀ cDelim rampAct = 1 / 2 :=
    (thm_gla_optim_vector hS hB hGate).1.trans hwpgd
  -- Noise `ξ = 0` almost everywhere
  have hξ_ae : ∀ᵐ a ∂ceUnrestrictedGateSpace.μ, ∀ i : Fin 3,
      ceUnrestrictedGateSpace.ξ i a = 0 := by
    rw [ae_all_iff]
    intro i
    have hlaw := hS.ξ_law i
    have hvar : gaussianReal 0 ⟨ceUnrestrictedGateSpace.noiseStd ^ 2,
        sq_nonneg ceUnrestrictedGateSpace.noiseStd⟩ = gaussianReal 0 0 := by
      congr 1; ext; simp [hσ]; rfl
    rw [hvar, gaussianReal_zero_var] at hlaw
    change ceUnrestrictedGateSpace.μ {a | ceUnrestrictedGateSpace.ξ i a ≠ 0} = 0
    have hpre : {a | ceUnrestrictedGateSpace.ξ i a ≠ 0} =
        ceUnrestrictedGateSpace.ξ i ⁻¹' ({0}ᶜ : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_singleton (0 : ℝ)).compl, hlaw.map_eq,
      Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)).compl]
    simp
  -- Pointwise evaluation of the unrestricted scalar-gated squared error when `ξ = 0`
  let coord4 : GaussianMultitaskCarrier 1 2 1 → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun a ↦ (((a.1 0).ofLp 0, (a.2.1 1).ofLp 0), ((a.2.1 0).ofLp 0, (a.2.1 2).ofLp 0))
  let p0 : Fin (2 + 1 + 1) := 0
  let p1 : Fin (2 + 1 + 1) := 1
  let p2 : Fin (2 + 1 + 1) := 2
  let p3 : Fin (2 + 1 + 1) := Fin.last (2 + 1)
  have htask_zero : ∀ i : Fin 2, taskOfSample ![2] hn2 i = 0 :=
    fun i ↦ Subsingleton.elim _ _
  have hspos0 : samplePos ![2] hn2 (0 : Fin 2) = p0 := by
    ext; simp [p0, samplePos_val, htask_zero]
  have hspos1 : samplePos ![2] hn2 (1 : Fin 2) = p1 := by
    ext; simp [p1, samplePos_val, htask_zero]
  have hdpos0 : delimPos ![2] hn2 (0 : Fin 1) = p2 := by
    ext; simp [p2, delimPos_val]
  have hIoc0 : Finset.Ioc p0 p3 = {p1, p2, p3} := by decide
  have hIoc1 : Finset.Ioc p1 p3 = {p2, p3} := by decide
  have hw_append : ∀ (v₁ : Fin (1 + 1) → ℝ) (v₂ : Fin 2 → ℝ),
      w_full ⬝ᵥ Fin.append v₁ v₂ = v₁ (Fin.last 1) + 16 * v₂ 0 := fun v₁ v₂ ↦ by
    rw [dotProduct, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hw0 : w_full (Fin.castAdd 2 0) = 0 := rfl
    have hw1 : w_full (Fin.castAdd 2 (Fin.succ 0)) = 1 := rfl
    have hw2 : w_full (Fin.natAdd (1 + 1) 0) = 16 := rfl
    have hw3 : w_full (Fin.natAdd (1 + 1) (Fin.succ 0)) = 0 := rfl
    rw [hw0, hw1, hw2, hw3]
    change 0 * v₁ 0 + 1 * v₁ (Fin.last 1) + (16 * v₂ 0 + 0 * v₂ (Fin.succ 0)) =
      v₁ (Fin.last 1) + 16 * v₂ 0
    ring
  have hpt_ae : ∀ᵐ a ∂ceUnrestrictedGateSpace.μ,
      (ceUnrestrictedGateSpace.queryLabel a -
        glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix G_unrest
          (mtlPrompt ![2] hn2 c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
            (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
          (Fin.last 3) (Fin.castAdd 2 (Fin.last 1))) ^ 2 = unresG (coord4 a) := by
    filter_upwards [hξ_ae] with a ha0
    have hlabel : ∀ i : Fin 3, ceUnrestrictedGateSpace.label i a =
        (a.1 0).ofLp 0 * (a.2.1 i).ofLp 0 := fun i ↦ by
      rw [MultitaskSpace.label_def, ha0 i, add_zero, ceUnrestrictedGateSpace_def]
      simp [dotProduct]
    have hy0 : ceUnrestrictedGateSpace.labelVec a 0 = (a.1 0).ofLp 0 * (a.2.1 0).ofLp 0 := by
      rw [MultitaskSpace.labelVec_apply]; exact hlabel 0
    have hy1 : ceUnrestrictedGateSpace.labelVec a 1 = (a.1 0).ofLp 0 * (a.2.1 1).ofLp 0 := by
      rw [MultitaskSpace.labelVec_apply]; exact hlabel 1
    have hql : ceUnrestrictedGateSpace.queryLabel a = (a.1 0).ofLp 0 * (a.2.1 2).ofLp 0 := by
      rw [MultitaskSpace.queryLabel_def]; exact hlabel 2
    let Z := mtlPrompt ![2] hn2 c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
      (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a)
    let gs : (Fin ((1 + 1) + 2) → ℝ) → ℝ := fun z ↦ rampAct (w_full ⬝ᵥ z)
    have hout := glaOutput_mtlPrompt_scalar ![2] hn2 c₀ cDelim P_k P_q gs
      (ceUnrestrictedGateSpace.featureMatrix a) (ceUnrestrictedGateSpace.labelVec a)
      (ceUnrestrictedGateSpace.queryFeature a)
    dsimp only at hout
    rw [show G_unrest = fun z ↦ Matrix.of fun _ _ ↦ gs z from rfl,
      show Fin.last 3 = p3 from rfl, hout]
    have hZ1 : gs (Z p1) = rampAct (16 + (a.1 0).ofLp 0 * (a.2.1 1).ofLp 0) := by
      rw [← hspos1]; dsimp only [Z, gs]
      rw [mtlPrompt_samplePos, hw_append, Fin.snoc_last, hy1]
      simp only [c₀, Fin.isValue, Matrix.cons_val_zero, mul_one]
      rw [add_comm]
    have hZ2 : gs (Z p2) = 1 := by
      rw [← hdpos0]; dsimp only [Z, gs]
      rw [mtlPrompt_delimPos, hw_append]
      have hc0 : cDelim 0 0 = 0 := rfl
      rw [Pi.zero_apply, hc0, mul_zero, add_zero]
      exact rampAct_eq_one_of_nonneg le_rfl
    have hZ3 : gs (Z p3) = 1 := by
      dsimp only [Z, gs, p3]
      rw [mtlPrompt_last, hw_append, Fin.snoc_last]
      have hc0 : c₀ 0 = 1 := rfl
      rw [hc0, mul_one, zero_add]
      exact rampAct_eq_one_of_nonneg (by norm_num)
    have hprod_w : (fun i : Fin 2 ↦
        ∏ t ∈ Finset.Ioc (samplePos ![2] hn2 i) p3, gs (Z t)) =
        ![rampAct (16 + (a.1 0).ofLp 0 * (a.2.1 1).ofLp 0), 1] := by
      ext i; fin_cases i
      · change ∏ t ∈ Finset.Ioc (samplePos ![2] hn2 0) p3, gs (Z t) = _
        rw [hspos0, hIoc0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton, hZ1, hZ2, hZ3, mul_one, mul_one]
        rfl
      · change ∏ t ∈ Finset.Ioc (samplePos ![2] hn2 1) p3, gs (Z t) = _
        rw [hspos1, hIoc1, Finset.prod_insert (by decide), Finset.prod_singleton, hZ2, hZ3,
          mul_one]
        rfl
    rw [hprod_w, sampleWpgdPred_def]
    have hPqPk : P_q * P_kᵀ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [P_q, P_k]
    rw [hPqPk, hql]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, MultitaskSpace.queryFeature_apply, MultitaskSpace.featureMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.mul_apply,
      hy0, hy1]
    rw [show Fin.castSucc (0 : Fin 2) = (0 : Fin 3) from rfl,
      show Fin.castSucc (1 : Fin 2) = (1 : Fin 3) from rfl,
      show Fin.last 2 = (2 : Fin 3) from rfl, ceUnrestrictedGateSpace_def]
    simp only [mkGaussianMultitaskSpace_x, unresG, coord4]
    ring
  have hlt_scalar : (∫ a, (ceUnrestrictedGateSpace.queryLabel a -
      glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix G_unrest
        (mtlPrompt ![2] hn2 c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
          (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
        (Fin.last 3) (Fin.castAdd 2 (Fin.last 1))) ^ 2 ∂ceUnrestrictedGateSpace.μ) <
      wpgdOptRisk ceUnrestrictedGateSpace := by
    have hunresG_cont : Continuous unresG := by
      have : Continuous rampAct := by rw [rampAct_def]; fun_prop
      unfold unresG; fun_prop
    have hint_eq := coord4_measurePreserving.hasLaw.integral_comp hunresG_cont.aestronglyMeasurable
    dsimp only [Function.comp_def] at hint_eq
    rw [integral_congr_ae hpt_ae]
    dsimp only [coord4]
    rw [hint_eq, integral_unresG_eq, hwpgd]
    linarith [integral_unresF_neg]
  have hvec_eq_scalar : (∫ a, (ceUnrestrictedGateSpace.queryLabel a -
      h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u) G_vec
        (mtlPrompt ![2] hn2 c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
          (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
        (Fin.last 3)) ^ 2 ∂ceUnrestrictedGateSpace.μ) =
      ∫ a, (ceUnrestrictedGateSpace.queryLabel a -
        glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix G_unrest
          (mtlPrompt ![2] hn2 c₀ cDelim (ceUnrestrictedGateSpace.featureMatrix a)
            (ceUnrestrictedGateSpace.labelVec a) (ceUnrestrictedGateSpace.queryFeature a))
          (Fin.last 3) (Fin.castAdd 2 (Fin.last 1))) ^ 2 ∂ceUnrestrictedGateSpace.μ := by
    have hG : G_vec = G_unrest := by
      ext z a b; simp [G_vec, G_unrest, W_full, Matrix.mulVec]
    have hu : extColLastMatrix u = extUnitLastMatrix :=
      extUnitLastMatrix_eq_extColLastMatrix.symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [hG, hu, single_dotProduct, one_mul]
  exact ⟨hS, hB, hGate, hOrd, heq_blk, hwpgd, hw_on, hgla_s, hgla_v,
    hlt_scalar, hvec_eq_scalar ▸ hlt_scalar⟩

end

end

end Papers.arxiv_2504_04308
