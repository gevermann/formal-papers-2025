module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "An Iterative Problem-Driven Scenario Reduction Framework for
   Stochastic Optimization with Conditional Value-at-Risk", arXiv:2510.15251,
   https://arxiv.org/abs/2510.15251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SBSO-CVaR Objective, VaR Index Characterization, Scenario Reduction Gap, and Evaluation Indices

This module formalizes the mathematical foundations of Scenario-Based Stochastic Optimization with
Conditional Value-at-Risk (SBSO-CVaR) and its problem-driven scenario reduction evaluation indices
from Zhuang, Cheng, Qi, Almassalkhi, and Liu (arXiv:2510.15251), all proved under standard Lean
axioms.

## Main declarations

- **SBSO-CVaR objective & Rockafellar--Uryasev theory**: `sbsoCVaR`, `sbsoRUObj`,
  `sbsoCVaR_eq_expectation_add_finCVaR`, `sbsoCVaR_le_sbsoRUObj`, `isLeast_range_sbsoRUObj`,
  `sbsoCVaR_eq_sInf_rockafellarUryasev`, `sbsoCVaR_const_add`, `sbsoCVaR_mono_f`,
  `sbsoCVaR_comp_equiv`, `sbsoCVaR_eq_sum_add_lam_finVaR`.
- **Sorted scenarios & VaR crossing index**: `IsVaRIndex`, `existsUnique_isVaRIndex`, `varIndex`,
  `isVaRIndex_varIndex`, `eq_finVaR_of_isVaRIndex`, `finVaR_eq_orderStatistic_varIndex`,
  `max_sub_finVaR_eq_of_gt`, `max_sub_finVaR_eq_zero_of_le`, `sbsoCVaR_sorted_eq_indicator`,
  `sbsoCVaR_sorted_eq_sum_indicator_add`.
- **Reduced scenario set & optimality gap**: `reducedWeight`, `isProbDist_reducedWeight`,
  `sbsoCVaRReduced`, `sbsoCVaRReduced_singletonPartition`, `optimalityGap`, `optimalityGap_nonneg`,
  `isMinOn_optimalityGap_iff`, `optimalityGap_le_abs_sub_add_abs_sub`.
- **Problem-driven evaluation indices**: `validationWD`, `orderedValidationWD`,
  `orderedValidationWD_uniformWeights_eq_wassersteinEDist`, `relOptimalityGap`,
  `relOptimalityGap_eq_neg_relativeOptimalityGap`, `removeWeight`, `isProbDist_removeWeight`,
  `sbsoCVaRRemove`, `scenarioEffectiveness`, `scenarioEffectiveness_nonneg_of_le`.
- **Witness**: `exists_sbsocvar_fin3_witness`.

## Source correspondence

Corresponds to `pscc2026.tex` (compiled sections):

- Section II.A (`\eqref{eq:CVaR_original}`, lines 519--567): `sbsoCVaR`, `reducedWeight`,
  `sbsoCVaRReduced`.
- Section II.B (`\eqref{eq:optimality gap}`, lines 575--596, 613--614): `optimalityGap`,
  `optimalityGap_nonneg`, `isMinOn_optimalityGap_iff`.
- Section II.D.2 and Appendix A (lines 680--690, 1263--1292, 1358): `IsVaRIndex`,
  `existsUnique_isVaRIndex`, `varIndex`, `eq_finVaR_of_isVaRIndex`,
  `sbsoCVaR_sorted_eq_indicator`, `optimalityGap_le_abs_sub_add_abs_sub`.
- Section II.G (`\eqref{eval:Wasserstein}`, `\eqref{OG in eval index}`, lines 839--883):
  `validationWD`, `orderedValidationWD`,
  `orderedValidationWD_uniformWeights_eq_wassersteinEDist`, `relOptimalityGap`, `removeWeight`,
  `sbsoCVaRRemove`, `scenarioEffectiveness`.

## Formalization Notes

None for the definitions and theorems formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_15251

/-! ### 1. SBSO-CVaR Objective and Rockafellar--Uryasev Characterization -/

section SBSOCVaRObjective

/-- Equivalence between `ProbabilityTheory.IsProbDist` and `Optimization.IsProbWeights` on a
finite scenario type. -/
lemma isProbDist_iff_isProbWeights {Ω : Type*} [Fintype Ω] {γ : Ω → ℝ} :
    ProbabilityTheory.IsProbDist γ ↔ Optimization.IsProbWeights γ := by
  rw [ProbabilityTheory.isProbDist_iff, Optimization.isProbWeights_iff]

/-- The Scenario-Based Stochastic Optimization with Conditional Value-at-Risk (SBSO-CVaR)
objective `F(z, ξ)` combining expected cost and `lam`-weighted discrete CVaR at confidence level
`α`. -/
noncomputable def sbsoCVaR {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) : ℝ :=
  (∑ i : Ω, γ i * f z i) +
    lam * (ProbabilityTheory.finVaR γ α (f z) +
      (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0)

/-- Unfolding formula for `sbsoCVaR`. -/
lemma sbsoCVaR_def {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      (∑ i : Ω, γ i * f z i) +
        lam * (ProbabilityTheory.finVaR γ α (f z) +
          (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0) :=
  rfl

/-- Evaluation formula for `sbsoCVaR`. -/
@[simp, grind =]
lemma sbsoCVaR_apply {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      (∑ i : Ω, γ i * f z i) +
        lam * (ProbabilityTheory.finVaR γ α (f z) +
          (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0) :=
  rfl

/-- Auxiliary Rockafellar--Uryasev variational objective associated with `sbsoCVaR` at threshold
`η : ℝ`. -/
noncomputable def sbsoRUObj {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) (η : ℝ) : ℝ :=
  (∑ i : Ω, γ i * f z i) +
    lam * (η + (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - η) 0)

/-- Unfolding formula for `sbsoRUObj`. -/
lemma sbsoRUObj_def {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) (η : ℝ) :
    sbsoRUObj γ f α lam z η =
      (∑ i : Ω, γ i * f z i) +
        lam * (η + (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - η) 0) :=
  rfl

/-- Evaluation formula for `sbsoRUObj`. -/
@[simp, grind =]
lemma sbsoRUObj_apply {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) (η : ℝ) :
    sbsoRUObj γ f α lam z η =
      (∑ i : Ω, γ i * f z i) +
        lam * (η + (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - η) 0) :=
  rfl

/-- At `η = ProbabilityTheory.finVaR γ α (f z)`, `sbsoRUObj` coincides with `sbsoCVaR`. -/
lemma sbsoCVaR_eq_sbsoRUObj_finVaR {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z = sbsoRUObj γ f α lam z (ProbabilityTheory.finVaR γ α (f z)) :=
  rfl

/-- For interior confidence levels `α ∈ (0, 1)`, `sbsoCVaR` equals expected recourse plus
`lam * ProbabilityTheory.finCVaR`. -/
theorem sbsoCVaR_eq_expectation_add_finCVaR {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      Optimization.recourseObjective γ (fun i y ↦ f y i) z +
        lam * ProbabilityTheory.finCVaR γ α (f z) := by
  rw [sbsoCVaR_apply, Optimization.recourseObjective_apply,
    ProbabilityTheory.finCVaR_of_mem_Ioo γ hα (f z)]

private lemma bddBelow_range_ruInner {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (val : Ω → ℝ) :
    BddBelow (Set.range fun η : ℝ ↦ η + (1 - α)⁻¹ * ∑ i : Ω, γ i * max (val i - η) 0) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty val
  refine ⟨m, ?_⟩
  rintro _ ⟨η, rfl⟩
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hinv_ge : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α_pos).mpr (by linarith [hα.1])
  have hsum_nn : 0 ≤ ∑ i : Ω, γ i * max (val i - η) 0 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ.nonneg i) (le_max_right _ _)
  rcases le_or_gt m η with hle | hlt
  · have hmul_nn : 0 ≤ (1 - α)⁻¹ * ∑ i : Ω, γ i * max (val i - η) 0 :=
      mul_nonneg (inv_nonneg.mpr h1α_pos.le) hsum_nn
    linarith
  · have hm_le : ∀ i : Ω, m - η ≤ max (val i - η) 0 := fun i ↦
      (sub_le_sub_right (Finset.inf'_le val (Finset.mem_univ i)) η).trans (le_max_left _ _)
    have hsum_ge : m - η ≤ ∑ i : Ω, γ i * max (val i - η) 0 := by
      calc m - η = ∑ i : Ω, γ i * (m - η) := by
            rw [← Finset.sum_mul, hγ.sum_eq_one, one_mul]
        _ ≤ ∑ i : Ω, γ i * max (val i - η) 0 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm_le i) (hγ.nonneg i)
    have hm_pos : 0 ≤ m - η := sub_nonneg.mpr hlt.le
    have hinv_ge' : m - η ≤ (1 - α)⁻¹ * ∑ i : Ω, γ i * max (val i - η) 0 :=
      calc m - η = 1 * (m - η) := (one_mul _).symm
        _ ≤ (1 - α)⁻¹ * (m - η) := mul_le_mul_of_nonneg_right hinv_ge hm_pos
        _ ≤ (1 - α)⁻¹ * ∑ i : Ω, γ i * max (val i - η) 0 :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h1α_pos.le)
    linarith

/-- Lower boundedness of the range of `sbsoRUObj` over `η : ℝ` when `0 ≤ lam`. -/
theorem bddBelow_range_sbsoRUObj {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    BddBelow (Set.range fun η : ℝ ↦ sbsoRUObj γ f α lam z η) := by
  obtain ⟨m, hm⟩ := bddBelow_range_ruInner hγ hα (f z)
  refine ⟨(∑ i : Ω, γ i * f z i) + lam * m, ?_⟩
  rintro _ ⟨η, rfl⟩
  dsimp only
  rw [sbsoRUObj_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hm ⟨η, rfl⟩) hlam) _

/-- Rockafellar--Uryasev variational equality for `sbsoCVaR`. -/
theorem sbsoCVaR_eq_sInf_rockafellarUryasev {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      (∑ i : Ω, γ i * f z i) +
        lam * sInf (Set.range fun η : ℝ ↦
          η + (1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - η) 0) := by
  rw [sbsoCVaR_eq_expectation_add_finCVaR γ f hα lam z, Optimization.recourseObjective_apply,
    ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hγ hα (f z)]

/-- Variational upper bound: `sbsoCVaR` never exceeds `sbsoRUObj` at any threshold `η : ℝ`. -/
theorem sbsoCVaR_le_sbsoRUObj {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) (η : ℝ) :
    sbsoCVaR γ f α lam z ≤ sbsoRUObj γ f α lam z η := by
  rw [sbsoCVaR_eq_sInf_rockafellarUryasev hγ f hα lam z, sbsoRUObj_apply]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hlam) _
  exact csInf_le (bddBelow_range_ruInner hγ hα (f z)) ⟨η, rfl⟩

/-- `sbsoCVaR` is the least value of the Rockafellar--Uryasev objective `sbsoRUObj γ f α lam z`. -/
theorem isLeast_range_sbsoRUObj {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    IsLeast (Set.range fun η : ℝ ↦ sbsoRUObj γ f α lam z η) (sbsoCVaR γ f α lam z) := by
  refine ⟨⟨ProbabilityTheory.finVaR γ α (f z), (sbsoCVaR_eq_sbsoRUObj_finVaR γ f α lam z).symm⟩,
    ?_⟩
  rintro _ ⟨η, rfl⟩
  exact sbsoCVaR_le_sbsoRUObj hγ f hα hlam z η

/-- Infimum formulation of `sbsoCVaR` in terms of `sbsoRUObj`. -/
theorem sbsoCVaR_eq_sInf_sbsoRUObj {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (z : Z) :
    sbsoCVaR γ f α lam z = sInf (Set.range fun η : ℝ ↦ sbsoRUObj γ f α lam z η) :=
  (isLeast_range_sbsoRUObj hγ f hα hlam z).csInf_eq.symm

/-- Risk-neutral specialization: at `lam = 0`, `sbsoCVaR` reduces to expected cost. -/
@[grind =]
lemma sbsoCVaR_zero_lam {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α : ℝ) (z : Z) :
    sbsoCVaR γ f α 0 z = ∑ i : Ω, γ i * f z i := by
  simp [sbsoCVaR_apply]

/-- Cash-translation equivariance of `sbsoCVaR` under shifting all scenario costs by `c : ℝ`. -/
theorem sbsoCVaR_const_add {Ω Z : Type*} [Fintype Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) (f : Z → Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (lam c : ℝ) (z : Z) :
    sbsoCVaR γ (fun y i ↦ c + f y i) α lam z = sbsoCVaR γ f α lam z + (1 + lam) * c := by
  rw [sbsoCVaR_apply, sbsoCVaR_apply,
    ProbabilityTheory.finVaR_const_add hγ ⟨hα.1, hα.2.le⟩ c (f z)]
  have hexp : ∑ i : Ω, γ i * (c + f z i) = c + ∑ i : Ω, γ i * f z i := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ.sum_eq_one, one_mul]
  have hmax : ∑ i : Ω, γ i * max (c + f z i - (c + ProbabilityTheory.finVaR γ α (f z))) 0 =
      ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0 :=
    Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [hexp, hmax]
  ring

/-- Monotonicity of `sbsoCVaR` with respect to pointwise scenario cost domination. -/
theorem sbsoCVaR_mono_f {Ω Z : Type*} [Fintype Ω] [Nonempty Ω]
    {γ : Ω → ℝ} (hγ : ProbabilityTheory.IsProbDist γ) {f₁ f₂ : Z → Ω → ℝ}
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (z : Z)
    (hle : ∀ i : Ω, f₁ z i ≤ f₂ z i) :
    sbsoCVaR γ f₁ α lam z ≤ sbsoCVaR γ f₂ α lam z := by
  have hbound := sbsoCVaR_le_sbsoRUObj hγ f₁ hα hlam z (ProbabilityTheory.finVaR γ α (f₂ z))
  refine hbound.trans ?_
  rw [sbsoRUObj_apply, sbsoCVaR_apply]
  have hexp : ∑ i : Ω, γ i * f₁ z i ≤ ∑ i : Ω, γ i * f₂ z i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hγ.nonneg i)
  have htail : ∑ i : Ω, γ i * max (f₁ z i - ProbabilityTheory.finVaR γ α (f₂ z)) 0 ≤
      ∑ i : Ω, γ i * max (f₂ z i - ProbabilityTheory.finVaR γ α (f₂ z)) 0 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max_right 0 (sub_le_sub_right (hle i) _)) (hγ.nonneg i)
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hcvar := add_le_add_right (mul_le_mul_of_nonneg_left htail h1α)
    (ProbabilityTheory.finVaR γ α (f₂ z))
  exact add_le_add hexp (mul_le_mul_of_nonneg_left hcvar hlam)

/-- Invariance of `sbsoCVaR` under reindexing the finite scenario space by an equivalence. -/
theorem sbsoCVaR_comp_equiv {Ω Ω' Z : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω' ≃ Ω) (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaR (γ ∘ e) (fun y i ↦ f y (e i)) α lam z = sbsoCVaR γ f α lam z := by
  have hcdf : ∀ η : ℝ, ProbabilityTheory.finCdf (γ ∘ e) (fun i ↦ f z (e i)) η =
      ProbabilityTheory.finCdf γ (f z) η := fun η ↦ by
    rw [ProbabilityTheory.finCdf_apply, ProbabilityTheory.finCdf_apply]
    refine Equiv.sum_comp e fun i ↦ {i | f z i ≤ η}.indicator γ i
  have hvar : ProbabilityTheory.finVaR (γ ∘ e) α (fun i ↦ f z (e i)) =
      ProbabilityTheory.finVaR γ α (f z) := by
    rw [ProbabilityTheory.finVaR_def, ProbabilityTheory.finVaR_def]
    congr 1
    ext η
    simp only [Set.mem_ofPred_eq, hcdf η]
  have hsum1 : ∑ i : Ω', (γ ∘ e) i * f z (e i) = ∑ i : Ω, γ i * f z i :=
    Equiv.sum_comp e fun i ↦ γ i * f z i
  have hsum2 : ∑ i : Ω', (γ ∘ e) i *
        max (f z (e i) - ProbabilityTheory.finVaR (γ ∘ e) α (fun i ↦ f z (e i))) 0 =
      ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0 := by
    rw [hvar]
    exact Equiv.sum_comp e fun i ↦ γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0
  rw [sbsoCVaR_apply, sbsoCVaR_apply, hsum1, hsum2, hvar]

/-- Decomposition of `sbsoCVaR` into the weighted sum of tail-adjusted scenario costs plus
`lam * finVaR`. -/
theorem sbsoCVaR_eq_sum_add_lam_finVaR {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaR γ f α lam z =
      (∑ i : Ω, γ i *
        (f z i + lam * (1 - α)⁻¹ * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0)) +
        lam * ProbabilityTheory.finVaR γ α (f z) := by
  rw [sbsoCVaR_apply]
  have hdist : ∑ i : Ω, γ i *
      (f z i + lam * (1 - α)⁻¹ * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0) =
      (∑ i : Ω, γ i * f z i) +
        lam * ((1 - α)⁻¹ * ∑ i : Ω, γ i * max (f z i - ProbabilityTheory.finVaR γ α (f z)) 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdist]
  ring

end SBSOCVaRObjective

/-! ### 2. Ordered Scenarios and VaR Crossing Index -/

section OrderedVaRIndex

/-- Predicate characterizing the VaR crossing index `idx : Fin N` for ordered scenario weights
`γ : Fin N → ℝ` at confidence level `α : ℝ`: prefix mass strictly below `idx` is `< α`, and
cumulative mass up to `idx` is `≥ α`. -/
def IsVaRIndex {N : ℕ} (γ : Fin N → ℝ) (α : ℝ) (idx : Fin N) : Prop :=
  (∑ i : Fin N, if i < idx then γ i else 0) < α ∧
    α ≤ ∑ i : Fin N, if i ≤ idx then γ i else 0

/-- Unfolding formula for `IsVaRIndex`. -/
lemma isVaRIndex_def {N : ℕ} (γ : Fin N → ℝ) (α : ℝ) (idx : Fin N) :
    IsVaRIndex γ α idx =
      ((∑ i : Fin N, if i < idx then γ i else 0) < α ∧
        α ≤ ∑ i : Fin N, if i ≤ idx then γ i else 0) :=
  rfl

/-- Equivalence characterization for `IsVaRIndex`. -/
@[simp, grind =]
lemma isVaRIndex_iff {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {idx : Fin N} :
    IsVaRIndex γ α idx ↔
      (∑ i : Fin N, if i < idx then γ i else 0) < α ∧
        α ≤ ∑ i : Fin N, if i ≤ idx then γ i else 0 :=
  Iff.rfl

/-- Strict prefix mass bound from `IsVaRIndex`. -/
lemma IsVaRIndex.lt_alpha {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {idx : Fin N}
    (h : IsVaRIndex γ α idx) : (∑ i : Fin N, if i < idx then γ i else 0) < α :=
  h.1

/-- Cumulative mass lower bound up to `idx` from `IsVaRIndex`. -/
lemma IsVaRIndex.alpha_le {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {idx : Fin N}
    (h : IsVaRIndex γ α idx) : α ≤ ∑ i : Fin N, if i ≤ idx then γ i else 0 :=
  h.2

/-- Existence and uniqueness of the VaR crossing index for any probability distribution `γ` on
`Fin N` and any confidence level `α ∈ (0, 1]`. -/
theorem existsUnique_isVaRIndex {N : ℕ} {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! idx : Fin N, IsVaRIndex γ α idx := by
  classical
  have hne : Nonempty (Fin N) := hγ.nonempty
  have hNpos : 0 < N := Fin.pos (Classical.arbitrary (Fin N))
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N ↦ α ≤ ∑ i : Fin N, if i ≤ j then γ i else 0)
  have hS_ne : S.Nonempty := by
    let last : Fin N := ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, ?_⟩⟩
    have hle : ∀ i : Fin N, i ≤ last := fun i ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
    have hsum : ∑ i : Fin N, (if i ≤ last then γ i else 0) = 1 := by
      simpa [hle] using hγ.sum_eq_one
    exact hsum ▸ hα.2
  let idx : Fin N := S.min' hS_ne
  have hidx_mem : idx ∈ S := Finset.min'_mem S hS_ne
  have hidx_ge : α ≤ ∑ i : Fin N, if i ≤ idx then γ i else 0 :=
    (Finset.mem_filter.mp hidx_mem).2
  have hidx_lt : (∑ i : Fin N, if i < idx then γ i else 0) < α := by
    rcases Nat.eq_zero_or_pos idx.val with hz | hpos
    · have h0 : ∀ i : Fin N, ¬ i < idx := fun i hi ↦ by
        have hlt := Fin.lt_def.mp hi
        omega
      simp only [h0, ↓reduceIte, Finset.sum_const_zero]
      exact hα.1
    · let prev : Fin N := ⟨idx.val - 1, by omega⟩
      have hprev_lt : prev < idx := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hprev_not : prev ∉ S := fun hp ↦ (Finset.min'_le S prev hp).not_gt hprev_lt
      have hiff : ∀ i : Fin N, i < idx ↔ i ≤ prev := fun i ↦ by
        simp only [Fin.lt_def, Fin.le_def, prev]
        omega
      have hsum_eq : ∑ i : Fin N, (if i < idx then γ i else 0) =
          ∑ i : Fin N, (if i ≤ prev then γ i else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [hiff i]
      rw [hsum_eq]
      exact lt_of_not_ge fun hge ↦ hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hge⟩)
  refine ⟨idx, ⟨hidx_lt, hidx_ge⟩, fun j hj ↦ ?_⟩
  rcases lt_trichotomy idx j with hlt | rfl | hgt
  · have hsum_le : (∑ i : Fin N, if i ≤ idx then γ i else 0) ≤
        ∑ i : Fin N, if i < j then γ i else 0 := Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt h1 hlt) h2
      · exact hγ.nonneg i
      · exact le_rfl
    linarith [hidx_ge, hj.1]
  · rfl
  · have hsum_le : (∑ i : Fin N, if i ≤ j then γ i else 0) ≤
        ∑ i : Fin N, if i < idx then γ i else 0 := Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt h1 hgt) h2
      · exact hγ.nonneg i
      · exact le_rfl
    linarith [hj.2, hidx_lt]

/-- Canonical VaR crossing index `N^α_ξ` on `Fin N` (returning `0` outside valid inputs). -/
noncomputable def varIndex {N : ℕ} [NeZero N] (γ : Fin N → ℝ) (α : ℝ) : Fin N :=
  @dite (Fin N) (∃ idx : Fin N, IsVaRIndex γ α idx) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolding formula for `varIndex`. -/
lemma varIndex_def {N : ℕ} [NeZero N] (γ : Fin N → ℝ) (α : ℝ) :
    varIndex γ α =
      @dite (Fin N) (∃ idx : Fin N, IsVaRIndex γ α idx) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- For any probability distribution `γ` and `α ∈ (0, 1]`, `varIndex γ α` satisfies `IsVaRIndex`. -/
theorem isVaRIndex_varIndex {N : ℕ} [NeZero N] {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsVaRIndex γ α (varIndex γ α) := by
  classical
  have hex : ∃ idx : Fin N, IsVaRIndex γ α idx := (existsUnique_isVaRIndex hγ hα).exists
  rw [varIndex_def]
  split_ifs
  exact Classical.choose_spec _

/-- Uniqueness characterization of `varIndex γ α`. -/
theorem varIndex_eq_of_isVaRIndex {N : ℕ} [NeZero N] {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {idx : Fin N} (hidx : IsVaRIndex γ α idx) :
    varIndex γ α = idx :=
  (existsUnique_isVaRIndex hγ hα).unique (isVaRIndex_varIndex hγ hα) hidx

/-- For nondecreasing scenario costs `val : Fin N → ℝ`, `val idx` at the VaR crossing index
`IsVaRIndex γ α idx` equals `ProbabilityTheory.finVaR γ α val`. -/
theorem eq_finVaR_of_isVaRIndex {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {val : Fin N → ℝ}
    {idx : Fin N} (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hval : Monotone val) (hidx : IsVaRIndex γ α idx) :
    val idx = ProbabilityTheory.finVaR γ α val := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hle_sum : ProbabilityTheory.finCdf γ val (ProbabilityTheory.finVaR γ α val) ≤
        ∑ i : Fin N, if i < idx then γ i else 0 := by
      rw [ProbabilityTheory.finCdf_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : val i ≤ ProbabilityTheory.finVaR γ α val
      · have hval_lt : val i < val idx := hi.trans_lt hlt
        have hi_lt : i < idx := by
          by_contra! hge
          exact (hval hge).not_gt hval_lt
        rw [Set.indicator_of_mem (show i ∈ {j | val j ≤ ProbabilityTheory.finVaR γ α val} from hi)]
        split_ifs
        exact le_rfl
      · rw [Set.indicator_of_notMem
          (show i ∉ {j | val j ≤ ProbabilityTheory.finVaR γ α val} from hi)]
        split_ifs
        · exact hγ.nonneg i
        · exact le_rfl
    have hcdf := ProbabilityTheory.le_finCdf_finVaR hγ hα val
    linarith [hidx.lt_alpha]
  · by_contra! hlt
    have hle_sum : (∑ i : Fin N, if i ≤ idx then γ i else 0) ≤
        ∑ i : Fin N, {i | val i < ProbabilityTheory.finVaR γ α val}.indicator γ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · have hmem : val i < ProbabilityTheory.finVaR γ α val := (hval hi).trans_lt hlt
        rw [Set.indicator_of_mem
          (show i ∈ {j | val j < ProbabilityTheory.finVaR γ α val} from hmem)]
      · exact Set.indicator_nonneg (fun _ _ ↦ hγ.nonneg _) i
    have hlt_var := ProbabilityTheory.sum_lt_finVaR_lt hγ hα val
    linarith [hidx.alpha_le]

/-- Evaluation of `ProbabilityTheory.finVaR γ α val` at `varIndex γ α` for monotone `val`. -/
theorem finVaR_eq_apply_varIndex {N : ℕ} [NeZero N] {γ : Fin N → ℝ} {α : ℝ} {val : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hval : Monotone val) :
    ProbabilityTheory.finVaR γ α val = val (varIndex γ α) :=
  (eq_finVaR_of_isVaRIndex hγ hα hval (isVaRIndex_varIndex hγ hα)).symm

/-- General (unsorted) identification of `ProbabilityTheory.finVaR γ α val` as the order statistic
at the VaR crossing index of the `val`-sorted weight tuple `γ ∘ Tuple.sort val`. -/
theorem finVaR_eq_orderStatistic_varIndex {N : ℕ} [NeZero N] {γ : Fin N → ℝ} {α : ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (val : Fin N → ℝ) :
    ProbabilityTheory.finVaR γ α val =
      TauCeti.orderStatistic (varIndex (γ ∘ Tuple.sort val) α) val := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort val
  have hcdf : ∀ η : ℝ, ProbabilityTheory.finCdf (γ ∘ σ) (val ∘ σ) η =
      ProbabilityTheory.finCdf γ val η := fun η ↦ by
    rw [ProbabilityTheory.finCdf_apply, ProbabilityTheory.finCdf_apply]
    exact Equiv.sum_comp σ fun i ↦ {i | val i ≤ η}.indicator γ i
  have hvar : ProbabilityTheory.finVaR γ α val =
      ProbabilityTheory.finVaR (γ ∘ σ) α (val ∘ σ) := by
    rw [ProbabilityTheory.finVaR_def, ProbabilityTheory.finVaR_def]
    congr 1
    ext η
    simp only [Set.mem_ofPred_eq, hcdf η]
  rw [hvar, finVaR_eq_apply_varIndex (hγ.comp_equiv σ) hα (Tuple.monotone_sort val),
    TauCeti.orderStatistic_def]
  rfl

/-- Above the VaR crossing index `idx < i`, the positive excess over `finVaR` equals
`val i - val idx`. -/
lemma max_sub_finVaR_eq_of_gt {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {val : Fin N → ℝ}
    {idx i : Fin N} (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hval : Monotone val) (hidx : IsVaRIndex γ α idx) (hi : idx < i) :
    max (val i - ProbabilityTheory.finVaR γ α val) 0 = val i - val idx := by
  rw [← eq_finVaR_of_isVaRIndex hγ hα hval hidx]
  exact max_eq_left (sub_nonneg.mpr (hval hi.le))

/-- At or below the VaR crossing index `i ≤ idx`, the positive excess over `finVaR` vanishes. -/
lemma max_sub_finVaR_eq_zero_of_le {N : ℕ} {γ : Fin N → ℝ} {α : ℝ} {val : Fin N → ℝ}
    {idx i : Fin N} (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hval : Monotone val) (hidx : IsVaRIndex γ α idx) (hi : i ≤ idx) :
    max (val i - ProbabilityTheory.finVaR γ α val) 0 = 0 := by
  rw [← eq_finVaR_of_isVaRIndex hγ hα hval hidx]
  exact max_eq_right (sub_nonpos.mpr (hval hi))

/-- Sorted indicator formula for `sbsoCVaR` in terms of the VaR crossing index `idx`. -/
theorem sbsoCVaR_sorted_eq_indicator {N : ℕ} {Z : Type*} {γ : Fin N → ℝ}
    {f : Z → Fin N → ℝ} {α lam : ℝ} {z : Z} {idx : Fin N}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hmono : Monotone (f z)) (hidx : IsVaRIndex γ α idx) :
    sbsoCVaR γ f α lam z =
      (∑ i : Fin N, γ i * f z i) +
        lam * (f z idx + (1 - α)⁻¹ *
          ∑ i : Fin N, if idx < i then γ i * (f z i - f z idx) else 0) := by
  rw [sbsoCVaR_apply, ← eq_finVaR_of_isVaRIndex hγ ⟨hα.1, hα.2.le⟩ hmono hidx]
  congr 2
  congr 1
  refine congrArg (fun s ↦ (1 - α)⁻¹ * s) (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs with hi
  · rw [max_eq_left (sub_nonneg.mpr (hmono hi.le))]
  · rw [max_eq_right (sub_nonpos.mpr (hmono (not_lt.mp hi))), mul_zero]

/-- Sorted indicator decomposition of `sbsoCVaR` separating tail-adjusted scenario costs from
`lam * f z idx`. -/
theorem sbsoCVaR_sorted_eq_sum_indicator_add {N : ℕ} {Z : Type*} {γ : Fin N → ℝ}
    {f : Z → Fin N → ℝ} {α lam : ℝ} {z : Z} {idx : Fin N}
    (hγ : ProbabilityTheory.IsProbDist γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hmono : Monotone (f z)) (hidx : IsVaRIndex γ α idx) :
    sbsoCVaR γ f α lam z =
      (∑ i : Fin N, γ i *
        (f z i + if idx < i then lam * (1 - α)⁻¹ * (f z i - f z idx) else 0)) +
        lam * f z idx := by
  rw [sbsoCVaR_sorted_eq_indicator hγ hα hmono hidx]
  have hsplit : ∑ i : Fin N, γ i *
      (f z i + if idx < i then lam * (1 - α)⁻¹ * (f z i - f z idx) else 0) =
      (∑ i : Fin N, γ i * f z i) +
        lam * ((1 - α)⁻¹ * ∑ i : Fin N, if idx < i then γ i * (f z i - f z idx) else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  ring

end OrderedVaRIndex

/-! ### 3. Reduced Scenario Set, Partition Weights, and Optimality Gap -/

section ReducedScenarioAndOG

/-- Probability weight assigned to cluster `k` in a scenario partition `C : Γ → Finset Ω`. -/
def reducedWeight {Ω Γ : Type*} (γ : Ω → ℝ) (C : Γ → Finset Ω) (k : Γ) : ℝ :=
  Optimization.groupWeight γ (C k)

/-- Unfolding formula for `reducedWeight`. -/
lemma reducedWeight_def {Ω Γ : Type*} (γ : Ω → ℝ) (C : Γ → Finset Ω) :
    reducedWeight γ C = fun k ↦ Optimization.groupWeight γ (C k) :=
  rfl

/-- Evaluation formula for `reducedWeight`. -/
@[simp, grind =]
lemma reducedWeight_apply {Ω Γ : Type*} (γ : Ω → ℝ) (C : Γ → Finset Ω) (k : Γ) :
    reducedWeight γ C k = ∑ i ∈ C k, γ i :=
  Optimization.groupWeight_apply γ (C k)

/-- Every reduced cluster weight is nonnegative when the underlying weights `γ` are nonnegative. -/
lemma reducedWeight_nonneg {Ω Γ : Type*} {γ : Ω → ℝ} (hγ : ∀ i : Ω, 0 ≤ γ i)
    (C : Γ → Finset Ω) (k : Γ) : 0 ≤ reducedWeight γ C k :=
  Optimization.groupWeight_nonneg fun i _ ↦ hγ i

/-- Reduced cluster weights of a scenario partition sum to `1` under `ProbabilityTheory.IsProbDist`.
-/
lemma sum_reducedWeight_eq_one {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {γ : Ω → ℝ}
    {C : Γ → Finset Ω} (hγ : ProbabilityTheory.IsProbDist γ)
    (hC : Optimization.IsScenarioPartition C) :
    ∑ k : Γ, reducedWeight γ C k = 1 := by
  simpa only [reducedWeight_def] using
    Optimization.sum_groupWeight_eq_one (isProbDist_iff_isProbWeights.mp hγ) hC

/-- Reduced cluster weights form a finite probability distribution. -/
theorem isProbDist_reducedWeight {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {γ : Ω → ℝ}
    {C : Γ → Finset Ω} (hγ : ProbabilityTheory.IsProbDist γ)
    (hC : Optimization.IsScenarioPartition C) :
    ProbabilityTheory.IsProbDist (reducedWeight γ C) :=
  ⟨reducedWeight_nonneg hγ.nonneg C, sum_reducedWeight_eq_one hγ hC⟩

/-- Reduced cluster weights satisfy `Optimization.IsProbWeights`. -/
theorem isProbWeights_reducedWeight {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {γ : Ω → ℝ}
    {C : Γ → Finset Ω} (hγ : ProbabilityTheory.IsProbDist γ)
    (hC : Optimization.IsScenarioPartition C) :
    Optimization.IsProbWeights (reducedWeight γ C) :=
  isProbDist_iff_isProbWeights.mp (isProbDist_reducedWeight hγ hC)

/-- Reduced SBSO-CVaR objective `F(z, ζ)` built from cluster partition `C` and cluster
representatives `rep : Γ → Ω`. -/
noncomputable def sbsoCVaRReduced {Ω Γ Z : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) : ℝ :=
  sbsoCVaR (reducedWeight γ C) (fun y k ↦ f y (rep k)) α lam z

/-- Unfolding formula for `sbsoCVaRReduced`. -/
lemma sbsoCVaRReduced_def {Ω Γ Z : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    sbsoCVaRReduced γ C rep f α lam z =
      sbsoCVaR (reducedWeight γ C) (fun y k ↦ f y (rep k)) α lam z :=
  rfl

/-- Evaluation formula for `sbsoCVaRReduced`. -/
@[simp, grind =]
lemma sbsoCVaRReduced_apply {Ω Γ Z : Type*} [Fintype Γ]
    (γ : Ω → ℝ) (C : Γ → Finset Ω) (rep : Γ → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    sbsoCVaRReduced γ C rep f α lam z =
      (∑ k : Γ, reducedWeight γ C k * f z (rep k)) +
        lam * (ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k)) +
          (1 - α)⁻¹ * ∑ k : Γ, reducedWeight γ C k *
            max (f z (rep k) -
              ProbabilityTheory.finVaR (reducedWeight γ C) α (fun k ↦ f z (rep k))) 0) := by
  rw [sbsoCVaRReduced_def, sbsoCVaR_apply]

/-- On the finest singleton partition with representative map `id`, `sbsoCVaRReduced` equals
`sbsoCVaR`. -/
lemma sbsoCVaRReduced_singletonPartition {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) (z : Z) :
    sbsoCVaRReduced γ (Optimization.singletonPartition Ω) id f α lam z =
      sbsoCVaR γ f α lam z := by
  have hw : reducedWeight γ (Optimization.singletonPartition Ω) = γ := by
    ext i
    simp [reducedWeight_apply, Optimization.singletonPartition_apply]
  rw [sbsoCVaRReduced_def, hw]
  rfl

/-- Scenario-reduction optimality gap `OG = F(z*_ζ, ξ) - F(z*_ξ, ξ)`. -/
noncomputable def optimalityGap {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) : ℝ :=
  sbsoCVaR γ f α lam zStarZeta - sbsoCVaR γ f α lam zStarXi

/-- Unfolding formula for `optimalityGap`. -/
lemma optimalityGap_def {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) :
    optimalityGap γ f α lam zStarZeta zStarXi =
      sbsoCVaR γ f α lam zStarZeta - sbsoCVaR γ f α lam zStarXi :=
  rfl

/-- Evaluation formula for `optimalityGap`. -/
@[simp, grind =]
lemma optimalityGap_apply {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) :
    optimalityGap γ f α lam zStarZeta zStarXi =
      sbsoCVaR γ f α lam zStarZeta - sbsoCVaR γ f α lam zStarXi :=
  rfl

/-- Self-gap vanishes: `optimalityGap γ f α lam z z = 0`. -/
lemma optimalityGap_self {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    optimalityGap γ f α lam z z = 0 :=
  sub_self _

/-- Nonnegativity of `optimalityGap` whenever `zStarXi` minimizes `sbsoCVaR γ f α lam` over
`Zset` and `zStarZeta ∈ Zset`. -/
theorem optimalityGap_nonneg {Ω Z : Type*} [Fintype Ω] {γ : Ω → ℝ} {f : Z → Ω → ℝ}
    {α lam : ℝ} {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hMin : IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi) (hz : zStarZeta ∈ Zset) :
    0 ≤ optimalityGap γ f α lam zStarZeta zStarXi :=
  sub_nonneg.mpr (isMinOn_iff.mp hMin zStarZeta hz)

/-- For fixed `zStarXi`, minimizing `optimalityGap γ f α lam z zStarXi` over `Zset` is equivalent
to minimizing `sbsoCVaR γ f α lam z` over `Zset`. -/
theorem isMinOn_optimalityGap_iff {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (Zset : Set Z) (zStarXi zStar : Z) :
    IsMinOn (fun z ↦ optimalityGap γ f α lam z zStarXi) Zset zStar ↔
      IsMinOn (sbsoCVaR γ f α lam) Zset zStar := by
  simp only [isMinOn_iff, optimalityGap_apply, sub_le_sub_iff_right]

/-- Two-term approximation bound on `optimalityGap` via any surrogate objective `objRed`
minimized at `zStarZeta` on `Zset` with `zStarXi ∈ Zset`. -/
theorem optimalityGap_le_abs_sub_add_abs_sub {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) {objRed : Z → ℝ} {Zset : Set Z}
    {zStarZeta zStarXi : Z} (hMinRed : IsMinOn objRed Zset zStarZeta) (hXi : zStarXi ∈ Zset) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      |sbsoCVaR γ f α lam zStarZeta - objRed zStarZeta| +
        |sbsoCVaR γ f α lam zStarXi - objRed zStarXi| := by
  have hred : objRed zStarZeta ≤ objRed zStarXi := isMinOn_iff.mp hMinRed zStarXi hXi
  have h1 : sbsoCVaR γ f α lam zStarZeta - objRed zStarZeta ≤
      |sbsoCVaR γ f α lam zStarZeta - objRed zStarZeta| := le_abs_self _
  have h2 : objRed zStarXi - sbsoCVaR γ f α lam zStarXi ≤
      |sbsoCVaR γ f α lam zStarXi - objRed zStarXi| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [optimalityGap_apply]
  linarith

end ReducedScenarioAndOG

/-! ### 4. Problem-Driven Evaluation Indices -/

section EvaluationIndices

/-- Paired validation Wasserstein-1 distance `∑ i, γ i * |v₁ i - v₂ i|` between two validation
cost vectors indexed in common order. -/
def validationWD {Ω : Type*} [Fintype Ω] (γ : Ω → ℝ) (v₁ v₂ : Ω → ℝ) : ℝ :=
  ∑ i : Ω, γ i * |v₁ i - v₂ i|

/-- Unfolding formula for `validationWD`. -/
lemma validationWD_def {Ω : Type*} [Fintype Ω] (γ : Ω → ℝ) (v₁ v₂ : Ω → ℝ) :
    validationWD γ v₁ v₂ = ∑ i : Ω, γ i * |v₁ i - v₂ i| :=
  rfl

/-- Evaluation formula for `validationWD`. -/
@[simp, grind =]
lemma validationWD_apply {Ω : Type*} [Fintype Ω] (γ : Ω → ℝ) (v₁ v₂ : Ω → ℝ) :
    validationWD γ v₁ v₂ = ∑ i : Ω, γ i * |v₁ i - v₂ i| :=
  rfl

/-- Nonnegativity of `validationWD` under nonnegative weights. -/
lemma validationWD_nonneg {Ω : Type*} [Fintype Ω] {γ : Ω → ℝ} (hγ : ∀ i : Ω, 0 ≤ γ i)
    (v₁ v₂ : Ω → ℝ) : 0 ≤ validationWD γ v₁ v₂ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (abs_nonneg _)

/-- Self-distance vanishes for `validationWD`. -/
lemma validationWD_self {Ω : Type*} [Fintype Ω] (γ : Ω → ℝ) (v : Ω → ℝ) :
    validationWD γ v v = 0 := by
  simp [validationWD_apply]

/-- Symmetry of `validationWD`. -/
lemma validationWD_comm {Ω : Type*} [Fintype Ω] (γ : Ω → ℝ) (v₁ v₂ : Ω → ℝ) :
    validationWD γ v₁ v₂ = validationWD γ v₂ v₁ := by
  simp only [validationWD_apply, abs_sub_comm]

/-- Triangle inequality for `validationWD` under nonnegative weights. -/
lemma validationWD_triangle {Ω : Type*} [Fintype Ω] {γ : Ω → ℝ} (hγ : ∀ i : Ω, 0 ≤ γ i)
    (v₁ v₂ v₃ : Ω → ℝ) :
    validationWD γ v₁ v₃ ≤ validationWD γ v₁ v₂ + validationWD γ v₂ v₃ := by
  rw [validationWD_apply, validationWD_apply, validationWD_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le (v₁ i) (v₂ i) (v₃ i)) (hγ i)

/-- Ordered validation Wasserstein distance `∑ i, γ i * |orderStatistic i v₁ - orderStatistic i v₂|`
comparing the sorted empirical distributions of `v₁` and `v₂`. -/
noncomputable def orderedValidationWD {N : ℕ} (γ : Fin N → ℝ) (v₁ v₂ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, γ i * |TauCeti.orderStatistic i v₁ - TauCeti.orderStatistic i v₂|

/-- Unfolding formula for `orderedValidationWD`. -/
lemma orderedValidationWD_def {N : ℕ} (γ : Fin N → ℝ) (v₁ v₂ : Fin N → ℝ) :
    orderedValidationWD γ v₁ v₂ =
      ∑ i : Fin N, γ i * |TauCeti.orderStatistic i v₁ - TauCeti.orderStatistic i v₂| :=
  rfl

/-- Evaluation formula for `orderedValidationWD`. -/
@[simp, grind =]
lemma orderedValidationWD_apply {N : ℕ} (γ : Fin N → ℝ) (v₁ v₂ : Fin N → ℝ) :
    orderedValidationWD γ v₁ v₂ =
      ∑ i : Fin N, γ i * |TauCeti.orderStatistic i v₁ - TauCeti.orderStatistic i v₂| :=
  rfl

/-- Nonnegativity of `orderedValidationWD` under nonnegative weights. -/
lemma orderedValidationWD_nonneg {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i)
    (v₁ v₂ : Fin N → ℝ) : 0 ≤ orderedValidationWD γ v₁ v₂ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (abs_nonneg _)

/-- Self-distance vanishes for `orderedValidationWD`. -/
lemma orderedValidationWD_self {N : ℕ} (γ : Fin N → ℝ) (v : Fin N → ℝ) :
    orderedValidationWD γ v v = 0 := by
  simp [orderedValidationWD_apply]

/-- Symmetry of `orderedValidationWD`. -/
lemma orderedValidationWD_comm {N : ℕ} (γ : Fin N → ℝ) (v₁ v₂ : Fin N → ℝ) :
    orderedValidationWD γ v₁ v₂ = orderedValidationWD γ v₂ v₁ := by
  simp only [orderedValidationWD_apply, abs_sub_comm]

/-- Triangle inequality for `orderedValidationWD` under nonnegative weights. -/
lemma orderedValidationWD_triangle {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i)
    (v₁ v₂ v₃ : Fin N → ℝ) :
    orderedValidationWD γ v₁ v₃ ≤
      orderedValidationWD γ v₁ v₂ + orderedValidationWD γ v₂ v₃ := by
  rw [orderedValidationWD_apply, orderedValidationWD_apply, orderedValidationWD_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_le (TauCeti.orderStatistic i v₁) (TauCeti.orderStatistic i v₂)
      (TauCeti.orderStatistic i v₃))
    (hγ i)

/-- Permutation invariance of `orderedValidationWD` under independent scenario permutations. -/
lemma orderedValidationWD_comp_perm {N : ℕ} (γ : Fin N → ℝ) (v₁ v₂ : Fin N → ℝ)
    (σ₁ σ₂ : Equiv.Perm (Fin N)) :
    orderedValidationWD γ (v₁ ∘ σ₁) (v₂ ∘ σ₂) = orderedValidationWD γ v₁ v₂ := by
  simp only [orderedValidationWD_apply, TauCeti.orderStatistic_comp_perm]

private lemma orderStatistic_eq_of_monotone {N : ℕ} {v : Fin N → ℝ} (hv : Monotone v)
    (i : Fin N) : TauCeti.orderStatistic i v = v i := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff]
  constructor
  · intro hcard
    by_contra! hlt
    have hsub : Finset.univ.filter (fun j : Fin N ↦ v j ≤ t) ⊆
        Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra! hge
      exact (hv (Fin.le_def.mpr hge)).not_gt (hj.2.trans_lt hlt)
    have hle := Finset.card_le_card hsub
    have hcard_lt : (Finset.univ.filter (fun j : Fin N ↦ j.val < i.val)).card ≤ i.val := by
      have himg : Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) =
          (Finset.range i.val).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_range.mp k.2).trans i.isLt⟩, fun a b h ↦ by
              ext
              exact congrArg Fin.val h⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    omega
  · intro hle
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin N ↦ v j ≤ t) := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, (hv (Finset.mem_Iic.mp hj)).trans hle⟩
    have hle_card := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle_card
    omega

/-- When both validation vectors `v₁` and `v₂` are already nondecreasing, `orderedValidationWD`
coincides with `validationWD`. -/
lemma orderedValidationWD_eq_validationWD_of_monotone {N : ℕ} (γ : Fin N → ℝ)
    {v₁ v₂ : Fin N → ℝ} (hv₁ : Monotone v₁) (hv₂ : Monotone v₂) :
    orderedValidationWD γ v₁ v₂ = validationWD γ v₁ v₂ := by
  rw [orderedValidationWD_apply, validationWD_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderStatistic_eq_of_monotone hv₁ i, orderStatistic_eq_of_monotone hv₂ i]

private lemma quantile_uniform_map_eq_orderStatistic {N : ℕ} [NeZero N]
    [MeasurableSpace (Fin N)] [MeasurableSingletonClass (Fin N)]
    (v : Fin N → ℝ) (k : Fin N) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (ht_lo : (k : ℝ) / (N : ℝ) < t) (ht_hi : t ≤ ((k : ℕ) + 1 : ℝ) / (N : ℝ)) :
    let hp : ProbabilityTheory.IsProbDist (Optimization.uniformWeights (Fin N)) :=
      isProbDist_iff_isProbWeights.mpr (Optimization.isProbWeights_uniformWeights (Fin N))
    (hp.toPMF.toMeasure.map v).quantile t = TauCeti.orderStatistic k v := by
  intro hp
  let μ : Measure ℝ := hp.toPMF.toMeasure.map v
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff μ ht0 ht1, ← ProbabilityTheory.finCdf_eq_cdf_map hp v x,
    ProbabilityTheory.finCdf_apply, TauCeti.orderStatistic_le_iff]
  let m : ℕ := (Finset.univ.filter (fun i : Fin N ↦ v i ≤ x)).card
  have hcdf_eq : (∑ i : Fin N, {i | v i ≤ x}.indicator (Optimization.uniformWeights (Fin N)) i) =
      (m : ℝ) / (N : ℝ) := by
    have hsum_ite : ∑ i : Fin N,
        {i | v i ≤ x}.indicator (Optimization.uniformWeights (Fin N)) i =
        ∑ i : Fin N, if v i ≤ x then (N : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hvi : v i ≤ x
        · simp [hvi, Optimization.uniformWeights_apply]
        · simp [hvi]
    rw [hsum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    change (m : ℝ) * (N : ℝ)⁻¹ = (m : ℝ) / (N : ℝ)
    ring
  change t ≤ _ ↔ (k : ℕ) < m
  rw [hcdf_eq]
  constructor
  · intro htm
    by_contra! hmk
    have hle : (m : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmk) hNpos.le
    linarith
  · intro hkm
    have hge : ((k : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkm) hNpos.le
    exact ht_hi.trans hge

/-- Under uniform weights on `Fin N` (`0 < N`), `orderedValidationWD` equals the exact
1-Wasserstein distance `TauCeti.wassersteinEDist 1` between the empirical pushforward laws of
`v₁` and `v₂`. -/
theorem orderedValidationWD_uniformWeights_eq_wassersteinEDist {N : ℕ} [NeZero N]
    [MeasurableSpace (Fin N)] [MeasurableSingletonClass (Fin N)] (v₁ v₂ : Fin N → ℝ) :
    ENNReal.ofReal (orderedValidationWD (Optimization.uniformWeights (Fin N)) v₁ v₂) =
      TauCeti.wassersteinEDist 1
        (((isProbDist_iff_isProbWeights.mpr
          (Optimization.isProbWeights_uniformWeights (Fin N))).toPMF.toMeasure).map v₁)
        (((isProbDist_iff_isProbWeights.mpr
          (Optimization.isProbWeights_uniformWeights (Fin N))).toPMF.toMeasure).map v₂) := by
  let hp : ProbabilityTheory.IsProbDist (Optimization.uniformWeights (Fin N)) :=
    isProbDist_iff_isProbWeights.mpr (Optimization.isProbWeights_uniformWeights (Fin N))
  let μ₀ : Measure (Fin N) := hp.toPMF.toMeasure
  have hμ₀ : IsProbabilityMeasure μ₀ := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  let μ₁ : Measure ℝ := μ₀.map v₁
  let μ₂ : Measure ℝ := μ₀.map v₂
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite v₁).aemeasurable).mpr hμ₀
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite v₂).aemeasurable).mpr hμ₀
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ₁ μ₂,
    ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub μ₁ μ₂]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let I : Fin N → Set ℝ := fun k ↦
    Set.Ioc ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ)) ∩ Set.Ioo (0 : ℝ) 1
  have hI_meas : ∀ k : Fin N, MeasurableSet (I k) := fun _ ↦
    measurableSet_Ioc.inter measurableSet_Ioo
  have hI_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) I := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro t htj htk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hjk_le : ((j : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hlt) hNpos.le
      linarith [htj.1.2, htk.1.1]
    · have hkj_le : ((k : ℕ) + 1 : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hgt) hNpos.le
      linarith [htk.1.2, htj.1.1]
  have hI_union : ⋃ k ∈ (Finset.univ : Finset (Fin N)), I k = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_Ioo]
    constructor
    · rintro ⟨k, ht⟩
      exact ht.2
    · intro ⟨ht0, ht1⟩
      have htN_pos : 0 < t * (N : ℝ) := mul_pos ht0 hNpos
      have htN_lt : t * (N : ℝ) < (N : ℝ) := (mul_lt_iff_lt_one_left hNpos).mpr ht1
      have hceil_pos : 1 ≤ ⌈t * (N : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr htN_pos
      have hceil_le : ⌈t * (N : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr htN_lt.le
      let k : Fin N := ⟨⌈t * (N : ℝ)⌉₊ - 1, by omega⟩
      have hk_succ : (k : ℕ) + 1 = ⌈t * (N : ℝ)⌉₊ := by
        dsimp [k]
        omega
      refine ⟨k, ⟨?_, ?_⟩, ht0, ht1⟩
      · have hceil_lt : (⌈t * (N : ℝ)⌉₊ : ℝ) < t * (N : ℝ) + 1 :=
          Nat.ceil_lt_add_one htN_pos.le
        have hk_cast : (k : ℝ) = (⌈t * (N : ℝ)⌉₊ : ℝ) - 1 := by
          have : (k : ℕ) + 1 = ⌈t * (N : ℝ)⌉₊ := hk_succ
          have hcast : ((k : ℕ) : ℝ) + 1 = (⌈t * (N : ℝ)⌉₊ : ℝ) := by exact_mod_cast this
          linarith
        rw [hk_cast, div_lt_iff₀ hNpos]
        linarith
      · have hk_cast : ((k : ℕ) + 1 : ℝ) = (⌈t * (N : ℝ)⌉₊ : ℝ) := by exact_mod_cast hk_succ
        rw [hk_cast, le_div_iff₀ hNpos]
        exact Nat.le_ceil _
  have hI_vol : ∀ k : Fin N, volume (I k) = ENNReal.ofReal ((N : ℝ)⁻¹) := fun k ↦ by
    have hsub1 : Set.Ioo ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ)) ⊆ I k := by
      intro t ⟨ht1, ht2⟩
      have h0_le : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
      have h1_ge : ((k : ℕ) + 1 : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hNpos).mpr (by exact_mod_cast k.isLt)
      exact ⟨⟨ht1, ht2.le⟩, h0_le.trans_lt ht1, ht2.trans_le h1_ge⟩
    have hsub2 : I k ⊆ Set.Ioc ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ)) :=
      Set.inter_subset_left
    have hdiff : ((k : ℕ) + 1 : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      rw [← sub_div, add_sub_cancel_left, one_div]
    have hvol_ioo : volume (Set.Ioo ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ))) =
        ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [Real.volume_Ioo, hdiff]
    have hvol_ioc : volume (Set.Ioc ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ))) =
        ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [Real.volume_Ioc, hdiff]
    exact le_antisymm ((measure_mono hsub2).trans_eq hvol_ioc)
      (hvol_ioo.symm.trans_le (measure_mono hsub1))
  rw [← hI_union, lintegral_biUnion_finset hI_disj (fun k _ ↦ hI_meas k)]
  have hterm : ∀ k : Fin N,
      ∫⁻ t in I k, ‖μ₁.quantile t - μ₂.quantile t‖ₑ =
        ENNReal.ofReal ((N : ℝ)⁻¹ *
          |TauCeti.orderStatistic k v₁ - TauCeti.orderStatistic k v₂|) := fun k ↦ by
    have hcongr : ∫⁻ t in I k, ‖μ₁.quantile t - μ₂.quantile t‖ₑ =
        ∫⁻ _t in I k, ‖TauCeti.orderStatistic k v₁ - TauCeti.orderStatistic k v₂‖ₑ := by
      refine setLIntegral_congr_fun (hI_meas k) fun t ht ↦ ?_
      have hq1 := quantile_uniform_map_eq_orderStatistic v₁ k ht.2.1 ht.2.2 ht.1.1 ht.1.2
      have hq2 := quantile_uniform_map_eq_orderStatistic v₂ k ht.2.1 ht.2.2 ht.1.1 ht.1.2
      change ‖μ₁.quantile t - μ₂.quantile t‖ₑ = _
      rw [hq1, hq2]
    rw [hcongr, setLIntegral_const, hI_vol k, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hNpos.le)
    (abs_nonneg _)), orderedValidationWD_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Optimization.uniformWeights_apply, Fintype.card_fin]

/-- Relative optimality gap `OG_ζ(%) = (F(z*_ζ, ξ) - F(z*_ξ, ξ)) / F(z*_ξ, ξ)`. -/
noncomputable def relOptimalityGap {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) : ℝ :=
  optimalityGap γ f α lam zStarZeta zStarXi / sbsoCVaR γ f α lam zStarXi

/-- Unfolding formula for `relOptimalityGap`. -/
lemma relOptimalityGap_def {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) :
    relOptimalityGap γ f α lam zStarZeta zStarXi =
      optimalityGap γ f α lam zStarZeta zStarXi / sbsoCVaR γ f α lam zStarXi :=
  rfl

/-- Evaluation formula for `relOptimalityGap`. -/
@[simp, grind =]
lemma relOptimalityGap_apply {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (zStarZeta zStarXi : Z) :
    relOptimalityGap γ f α lam zStarZeta zStarXi =
      (sbsoCVaR γ f α lam zStarZeta - sbsoCVaR γ f α lam zStarXi) /
        sbsoCVaR γ f α lam zStarXi :=
  rfl

/-- Self-gap vanishes for `relOptimalityGap`. -/
lemma relOptimalityGap_self {Ω Z : Type*} [Fintype Ω] (γ : Ω → ℝ) (f : Z → Ω → ℝ)
    (α lam : ℝ) (z : Z) :
    relOptimalityGap γ f α lam z z = 0 := by
  simp [relOptimalityGap_apply]

/-- Nonnegativity of `relOptimalityGap` when `zStarXi` minimizes `sbsoCVaR γ f α lam` over `Zset`,
`zStarZeta ∈ Zset`, and `0 < sbsoCVaR γ f α lam zStarXi`. -/
theorem relOptimalityGap_nonneg {Ω Z : Type*} [Fintype Ω] {γ : Ω → ℝ} {f : Z → Ω → ℝ}
    {α lam : ℝ} {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hMin : IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi) (hz : zStarZeta ∈ Zset)
    (hPos : 0 < sbsoCVaR γ f α lam zStarXi) :
    0 ≤ relOptimalityGap γ f α lam zStarZeta zStarXi :=
  div_nonneg (optimalityGap_nonneg hMin hz) hPos.le

/-- Identity expressing `relOptimalityGap` in terms of `Optimization.relativeOptimalityGap` with
swapped arguments and negated sign. -/
theorem relOptimalityGap_eq_neg_relativeOptimalityGap {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ) (zStarZeta zStarXi : Z) :
    relOptimalityGap γ f α lam zStarZeta zStarXi =
      -Optimization.relativeOptimalityGap (sbsoCVaR γ f α lam zStarXi)
        (sbsoCVaR γ f α lam zStarZeta) := by
  rw [relOptimalityGap_apply, Optimization.relativeOptimalityGap_apply]
  ring

/-- Comparison with `Optimization.relativeOptimalityGap`: dividing by the smaller optimal value
yields at least dividing by the incumbent value when both are positive. -/
theorem relativeOptimalityGap_le_relOptimalityGap {Ω Z : Type*} [Fintype Ω]
    {γ : Ω → ℝ} {f : Z → Ω → ℝ} {α lam : ℝ} {Zset : Set Z} {zStarZeta zStarXi : Z}
    (hMin : IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi) (hz : zStarZeta ∈ Zset)
    (hPos : 0 < sbsoCVaR γ f α lam zStarXi) :
    Optimization.relativeOptimalityGap (sbsoCVaR γ f α lam zStarZeta)
        (sbsoCVaR γ f α lam zStarXi) ≤
      relOptimalityGap γ f α lam zStarZeta zStarXi := by
  have hle : sbsoCVaR γ f α lam zStarXi ≤ sbsoCVaR γ f α lam zStarZeta :=
    isMinOn_iff.mp hMin zStarZeta hz
  rw [Optimization.relativeOptimalityGap_apply, relOptimalityGap_apply]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hPos hle

/-- Renormalized weight vector obtained by deleting representative scenario `k : Fin (K + 1)` from
a reduced probability distribution `ω : Fin (K + 1) → ℝ`. -/
noncomputable def removeWeight {K : ℕ} (ω : Fin (K + 1) → ℝ) (k : Fin (K + 1))
    (j : Fin K) : ℝ :=
  (1 - ω k)⁻¹ * ω (k.succAbove j)

/-- Unfolding formula for `removeWeight`. -/
lemma removeWeight_def {K : ℕ} (ω : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    removeWeight ω k = fun j ↦ (1 - ω k)⁻¹ * ω (k.succAbove j) :=
  rfl

/-- Evaluation formula for `removeWeight`. -/
@[simp, grind =]
lemma removeWeight_apply {K : ℕ} (ω : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (j : Fin K) :
    removeWeight ω k j = (1 - ω k)⁻¹ * ω (k.succAbove j) :=
  rfl

/-- Nonnegativity of `removeWeight` when `ω` is a probability distribution. -/
lemma removeWeight_nonneg {K : ℕ} {ω : Fin (K + 1) → ℝ}
    (hω : ProbabilityTheory.IsProbDist ω) (k : Fin (K + 1)) (j : Fin K) :
    0 ≤ removeWeight ω k j :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hω.le_one k))) (hω.nonneg _)

/-- Total mass of `removeWeight ω k` equals `1` whenever `ω k < 1`. -/
lemma sum_removeWeight_eq_one {K : ℕ} {ω : Fin (K + 1) → ℝ}
    (hω : ProbabilityTheory.IsProbDist ω) {k : Fin (K + 1)} (hk : ω k < 1) :
    ∑ j : Fin K, removeWeight ω k j = 1 := by
  have hsum_succ : (∑ j : Fin K, ω (k.succAbove j)) + ω k = 1 := by
    rw [add_comm, ← Fin.sum_univ_succAbove ω k, hω.sum_eq_one]
  have hrem : ∑ j : Fin K, ω (k.succAbove j) = 1 - ω k := eq_sub_of_add_eq hsum_succ
  have hne : 1 - ω k ≠ 0 := (sub_pos.mpr hk).ne'
  rw [removeWeight_def, ← Finset.mul_sum, hrem, inv_mul_cancel₀ hne]

/-- Renormalized weights `removeWeight ω k` form a probability distribution whenever `ω k < 1`. -/
theorem isProbDist_removeWeight {K : ℕ} {ω : Fin (K + 1) → ℝ}
    (hω : ProbabilityTheory.IsProbDist ω) {k : Fin (K + 1)} (hk : ω k < 1) :
    ProbabilityTheory.IsProbDist (removeWeight ω k) :=
  ⟨removeWeight_nonneg hω k, sum_removeWeight_eq_one hω hk⟩

/-- Reduced SBSO-CVaR objective after removing representative scenario `k` from
`rep : Fin (K + 1) → Ω`. -/
noncomputable def sbsoCVaRRemove {Ω Z : Type*} {K : ℕ}
    (ω : Fin (K + 1) → ℝ) (rep : Fin (K + 1) → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (k : Fin (K + 1)) (z : Z) : ℝ :=
  sbsoCVaR (removeWeight ω k) (fun y j ↦ f y (rep (k.succAbove j))) α lam z

/-- Unfolding formula for `sbsoCVaRRemove`. -/
lemma sbsoCVaRRemove_def {Ω Z : Type*} {K : ℕ}
    (ω : Fin (K + 1) → ℝ) (rep : Fin (K + 1) → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (k : Fin (K + 1)) (z : Z) :
    sbsoCVaRRemove ω rep f α lam k z =
      sbsoCVaR (removeWeight ω k) (fun y j ↦ f y (rep (k.succAbove j))) α lam z :=
  rfl

/-- Evaluation formula for `sbsoCVaRRemove`. -/
@[simp, grind =]
lemma sbsoCVaRRemove_apply {Ω Z : Type*} {K : ℕ}
    (ω : Fin (K + 1) → ℝ) (rep : Fin (K + 1) → Ω) (f : Z → Ω → ℝ)
    (α lam : ℝ) (k : Fin (K + 1)) (z : Z) :
    sbsoCVaRRemove ω rep f α lam k z =
      (∑ j : Fin K, removeWeight ω k j * f z (rep (k.succAbove j))) +
        lam * (ProbabilityTheory.finVaR (removeWeight ω k) α
            (fun j ↦ f z (rep (k.succAbove j))) +
          (1 - α)⁻¹ * ∑ j : Fin K, removeWeight ω k j *
            max (f z (rep (k.succAbove j)) -
              ProbabilityTheory.finVaR (removeWeight ω k) α
                (fun j ↦ f z (rep (k.succAbove j)))) 0) := by
  rw [sbsoCVaRRemove_def, sbsoCVaR_apply]

/-- Representative scenario effectiveness `SE_{ζ_k}(%) = OG_{ζ_{-k}}(%) - OG_ζ(%)`. -/
noncomputable def scenarioEffectiveness {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ)
    (zStarZetaWithout zStarZeta zStarXi : Z) : ℝ :=
  relOptimalityGap γ f α lam zStarZetaWithout zStarXi -
    relOptimalityGap γ f α lam zStarZeta zStarXi

/-- Unfolding formula for `scenarioEffectiveness`. -/
lemma scenarioEffectiveness_def {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ)
    (zStarZetaWithout zStarZeta zStarXi : Z) :
    scenarioEffectiveness γ f α lam zStarZetaWithout zStarZeta zStarXi =
      relOptimalityGap γ f α lam zStarZetaWithout zStarXi -
        relOptimalityGap γ f α lam zStarZeta zStarXi :=
  rfl

/-- Evaluation formula for `scenarioEffectiveness`. -/
@[simp, grind =]
lemma scenarioEffectiveness_apply {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ)
    (zStarZetaWithout zStarZeta zStarXi : Z) :
    scenarioEffectiveness γ f α lam zStarZetaWithout zStarZeta zStarXi =
      relOptimalityGap γ f α lam zStarZetaWithout zStarXi -
        relOptimalityGap γ f α lam zStarZeta zStarXi :=
  rfl

/-- Normalized difference form for `scenarioEffectiveness`: the optimal baseline value `F(z*_ξ, ξ)`
cancels in the numerator. -/
theorem scenarioEffectiveness_eq_sub_div {Ω Z : Type*} [Fintype Ω]
    (γ : Ω → ℝ) (f : Z → Ω → ℝ) (α lam : ℝ)
    (zStarZetaWithout zStarZeta zStarXi : Z) :
    scenarioEffectiveness γ f α lam zStarZetaWithout zStarZeta zStarXi =
      (sbsoCVaR γ f α lam zStarZetaWithout - sbsoCVaR γ f α lam zStarZeta) /
        sbsoCVaR γ f α lam zStarXi := by
  rw [scenarioEffectiveness_apply, relOptimalityGap_apply, relOptimalityGap_apply]
  ring

/-- `scenarioEffectiveness` is nonnegative whenever removing the representative scenario does not
improve the original objective and `0 < F(z*_ξ, ξ)`. -/
theorem scenarioEffectiveness_nonneg_of_le {Ω Z : Type*} [Fintype Ω]
    {γ : Ω → ℝ} {f : Z → Ω → ℝ} {α lam : ℝ}
    {zStarZetaWithout zStarZeta zStarXi : Z}
    (hle : sbsoCVaR γ f α lam zStarZeta ≤ sbsoCVaR γ f α lam zStarZetaWithout)
    (hPos : 0 < sbsoCVaR γ f α lam zStarXi) :
    0 ≤ scenarioEffectiveness γ f α lam zStarZetaWithout zStarZeta zStarXi := by
  rw [scenarioEffectiveness_eq_sub_div]
  exact div_nonneg (sub_nonneg.mpr hle) hPos.le

end EvaluationIndices

/-! ### 5. Concrete Non-Degenerate `Fin 3` Intended-Domain Witness -/

section Witness

private lemma finCdf_fin3_witness {γ : Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hγ0 : γ 0 = 1 / 4) (hγ1 : γ 1 = 1 / 2) (hγ2 : γ 2 = 1 / 4)
    (hv01 : v 0 ≤ v 1) (hv12 : v 1 ≤ v 2) :
    ProbabilityTheory.finVaR γ (1 / 2) v = v 1 := by
  have hγ : ProbabilityTheory.IsProbDist γ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ γ 0; linarith
      · change 0 ≤ γ 1; linarith
      · change 0 ≤ γ 2; linarith
    · rw [Fin.sum_univ_three, hγ0, hγ1, hγ2]
      norm_num
  have hmono : Monotone v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact hv01 | exact hv12 | exact hv01.trans hv12 |
        exact absurd hij (by decide)
  have hidx : IsVaRIndex γ (1 / 2) 1 := by
    rw [isVaRIndex_iff, Fin.sum_univ_three, Fin.sum_univ_three, hγ0, hγ1, hγ2]
    norm_num
  exact (eq_finVaR_of_isVaRIndex hγ ⟨by norm_num, by norm_num⟩ hmono hidx).symm

/-- Concrete three-scenario witness on `Zset = [0, 1]` exercising `IsVaRIndex`,
`eq_finVaR_of_isVaRIndex`, `sbsoCVaR`, `IsScenarioPartition`, `reducedWeight`, `sbsoCVaRReduced`,
`optimalityGap`, `relOptimalityGap`, `orderedValidationWD`, and `scenarioEffectiveness` with
strictly positive optimality gap and nonzero Wasserstein validation distance. -/
theorem exists_sbsocvar_fin3_witness :
    let γ : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 / 2 else 1 / 4
    let f : ℝ → Fin 3 → ℝ := fun z i ↦
      if i = 0 then 1 + 2 * z else if i = 1 then 4 + z else 10 - 4 * z
    let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
    let rep : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 0 else 1
    let Zset : Set ℝ := Set.Icc 0 1
    let zStarXi : ℝ := 1
    let zStarZeta : ℝ := 0
    ProbabilityTheory.IsProbDist γ ∧
      Optimization.IsScenarioPartition C ∧
      IsVaRIndex γ (1 / 2) 1 ∧
      IsMinOn (sbsoCVaR γ f (1 / 2) 1) Zset zStarXi ∧
      IsMinOn (sbsoCVaRReduced γ C rep f (1 / 2) 1) Zset zStarZeta ∧
      sbsoCVaR γ f (1 / 2) 1 zStarXi = 41 / 4 ∧
      sbsoCVaR γ f (1 / 2) 1 zStarZeta = 47 / 4 ∧
      optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi = 3 / 2 ∧
      relOptimalityGap γ f (1 / 2) 1 zStarZeta zStarXi = 6 / 41 ∧
      orderedValidationWD γ (f zStarZeta) (f zStarXi) = 2 ∧
      0 < scenarioEffectiveness γ f (1 / 2) 1 zStarZeta zStarXi zStarXi ∧
      sbsoCVaRRemove (reducedWeight γ C) rep f (1 / 2) 1 1 zStarZeta = 2 ∧
      zStarXi ∈ Zset ∧ zStarZeta ∈ Zset ∧ rep 0 ∈ C 0 ∧ rep 1 ∈ C 1 := by
  intro γ f C rep Zset zStarXi zStarZeta
  have hγ0 : γ 0 = 1 / 4 := by simp [γ]
  have hγ1 : γ 1 = 1 / 2 := by simp [γ]
  have hγ2 : γ 2 = 1 / 4 := by simp [γ]
  have hγ : ProbabilityTheory.IsProbDist γ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [γ]
    · rw [Fin.sum_univ_three, hγ0, hγ1, hγ2]
      norm_num
  have hC : Optimization.IsScenarioPartition C := by
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun i ↦ ?_⟩
    · fin_cases k <;> simp [C]
    · fin_cases k₁ <;> fin_cases k₂ <;> simp [C] at hne ⊢
    · fin_cases i
      · exact ⟨0, by simp [C]⟩
      · exact ⟨1, by simp [C]⟩
      · exact ⟨1, by simp [C]⟩
  have hidx : IsVaRIndex γ (1 / 2) 1 := by
    rw [isVaRIndex_iff, Fin.sum_univ_three, Fin.sum_univ_three, hγ0, hγ1, hγ2]
    norm_num
  have hF_formula : ∀ z ∈ Zset, sbsoCVaR γ f (1 / 2) 1 z = 47 / 4 - 3 / 2 * z := by
    intro z hz
    have hvar : ProbabilityTheory.finVaR γ (1 / 2) (f z) = 4 + z := by
      have hv01 : f z 0 ≤ f z 1 := by simp only [f]; norm_num; linarith [hz.1, hz.2]
      have hv12 : f z 1 ≤ f z 2 := by simp only [f]; norm_num; linarith [hz.1, hz.2]
      have heq := finCdf_fin3_witness hγ0 hγ1 hγ2 hv01 hv12
      simpa [f] using heq
    rw [sbsoCVaR_apply, hvar, Fin.sum_univ_three, Fin.sum_univ_three, hγ0, hγ1, hγ2]
    simp only [f]
    have h0 : max (1 + 2 * z - (4 + z)) 0 = 0 := max_eq_right (by linarith [hz.2])
    have h1 : max (4 + z - (4 + z)) 0 = 0 := by simp
    have h2 : max (10 - 4 * z - (4 + z)) 0 = 6 - 5 * z := by
      rw [max_eq_left (by linarith [hz.2])]
      ring
    norm_num [h0, h1, h2]
    ring
  have hMinXi : IsMinOn (sbsoCVaR γ f (1 / 2) 1) Zset zStarXi := by
    rw [isMinOn_iff]
    intro z hz
    rw [hF_formula z hz, hF_formula zStarXi ⟨by norm_num, le_rfl⟩]
    dsimp [zStarXi]
    linarith [hz.2]
  have hw0 : reducedWeight γ C 0 = 1 / 4 := by
    rw [reducedWeight_apply]
    simp [C, hγ0]
  have hw1 : reducedWeight γ C 1 = 3 / 4 := by
    rw [reducedWeight_apply]
    simp [C, hγ1, hγ2]
    norm_num
  have hFred_formula : ∀ z ∈ Zset,
      sbsoCVaRReduced γ C rep f (1 / 2) 1 z = 29 / 4 + 9 / 4 * z := by
    intro z hz
    have hred_var : ProbabilityTheory.finVaR (reducedWeight γ C) (1 / 2)
        (fun k ↦ f z (rep k)) = 4 + z := by
      have hprob := isProbDist_reducedWeight hγ hC
      have hmono : Monotone (fun k : Fin 2 ↦ f z (rep k)) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [Fin.reduceFinMk, Fin.isValue] at hab ⊢
        · exact le_rfl
        · simp [rep, f]; linarith [hz.2]
        · exact absurd hab (by decide)
        · exact le_rfl
      have hidx_red : IsVaRIndex (reducedWeight γ C) (1 / 2) 1 := by
        rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
        norm_num
      have heq := eq_finVaR_of_isVaRIndex hprob ⟨by norm_num, by norm_num⟩ hmono hidx_red
      simpa [rep, f] using heq.symm
    rw [sbsoCVaRReduced_apply, hred_var, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, rep, f]
    have h0 : max (1 + 2 * z - (4 + z)) 0 = 0 := max_eq_right (by linarith [hz.2])
    have h1 : max (4 + z - (4 + z)) 0 = 0 := by simp
    norm_num [h0, h1]
    ring
  have hMinZeta : IsMinOn (sbsoCVaRReduced γ C rep f (1 / 2) 1) Zset zStarZeta := by
    rw [isMinOn_iff]
    intro z hz
    rw [hFred_formula z hz, hFred_formula zStarZeta ⟨le_rfl, by norm_num⟩]
    dsimp [zStarZeta]
    linarith [hz.1]
  have hFXi : sbsoCVaR γ f (1 / 2) 1 zStarXi = 41 / 4 := by
    rw [hF_formula zStarXi ⟨by norm_num, le_rfl⟩]
    dsimp [zStarXi]
    norm_num
  have hFZeta : sbsoCVaR γ f (1 / 2) 1 zStarZeta = 47 / 4 := by
    rw [hF_formula zStarZeta ⟨le_rfl, by norm_num⟩]
    dsimp [zStarZeta]
    norm_num
  have hOG : optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi = 3 / 2 := by
    rw [optimalityGap_apply, hFZeta, hFXi]
    norm_num
  have hRelOG : relOptimalityGap γ f (1 / 2) 1 zStarZeta zStarXi = 6 / 41 := by
    rw [relOptimalityGap_apply, hFZeta, hFXi]
    norm_num
  have hWD : orderedValidationWD γ (f zStarZeta) (f zStarXi) = 2 := by
    have hmZeta : Monotone (f zStarZeta) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact absurd hij (by decide) |
          (simp only [Fin.reduceFinMk, Fin.isValue, f, zStarZeta]; norm_num)
    have hmXi : Monotone (f zStarXi) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact absurd hij (by decide) |
          (simp only [Fin.reduceFinMk, Fin.isValue, f, zStarXi]; norm_num)
    rw [orderedValidationWD_eq_validationWD_of_monotone γ hmZeta hmXi, validationWD_apply,
      Fin.sum_univ_three, hγ0, hγ1, hγ2]
    simp only [f, zStarZeta, zStarXi]
    norm_num
  have hSE : 0 < scenarioEffectiveness γ f (1 / 2) 1 zStarZeta zStarXi zStarXi := by
    rw [scenarioEffectiveness_eq_sub_div, hFZeta, hFXi]
    norm_num
  have hRem : sbsoCVaRRemove (reducedWeight γ C) rep f (1 / 2) 1 1 zStarZeta = 2 := by
    have hprob := isProbDist_removeWeight (isProbDist_reducedWeight hγ hC) (k := (1 : Fin 2))
      (by rw [hw1]; norm_num)
    have hmono : Monotone (fun j : Fin 1 ↦ f zStarZeta (rep ((1 : Fin 2).succAbove j))) :=
      Subsingleton.monotone _
    have hsuc : (1 : Fin 2).succAbove 0 = 0 := by decide
    have hidx_rem : IsVaRIndex (removeWeight (reducedWeight γ C) 1) (1 / 2) 0 := by
      rw [isVaRIndex_iff, Fin.sum_univ_one, Fin.sum_univ_one, removeWeight_apply, hsuc, hw0, hw1]
      norm_num
    have hvar_rem := (eq_finVaR_of_isVaRIndex hprob ⟨by norm_num, by norm_num⟩ hmono hidx_rem).symm
    rw [sbsoCVaRRemove_apply, hvar_rem, Fin.sum_univ_one, Fin.sum_univ_one, removeWeight_apply,
      hsuc, hw0, hw1]
    simp only [↓reduceIte, rep, f, zStarZeta]
    norm_num
  exact ⟨hγ, hC, hidx, hMinXi, hMinZeta, hFXi, hFZeta, hOG, hRelOG, hWD, hSE, hRem,
    ⟨by norm_num [zStarXi], le_rfl⟩, ⟨le_rfl, by norm_num [zStarZeta]⟩,
    by simp [C, rep], by simp [C, rep]⟩

end Witness

end Papers.arxiv_2510_15251
