module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.MPCC
public import Papers.arxiv_2501_06353.ChanceApprox
public import Papers.arxiv_2501_06353.GDPFormulation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite-Domain CVaR and MPCC Event-Constrained Reformulations

Formalization of infinite-domain conditional value-at-risk (CVaR) and mathematical programming
with complementarity constraints (MPCC) continuous approximations for event-constrained
`InfiniteOpt` problems from Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher,
*Event Constrained Programming* (`arXiv:2501.06353v1` / `arXiv:2501.06353`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Infinite-domain CVaR reformulation and printed-system discrepancies**:
  `IsPrintedInfiniteCVaR`, `isPrintedInfiniteCVaR_const_one_inv`,
  `isPrintedInfiniteCVaR_const_one_two`, `printedInfiniteCVaR_unitInterval_counterexample`,
  `printedInfiniteCVaR_one_nonneg_unitInterval_counterexample`, `IsInfiniteCVaRFeasible`,
  `IsInfiniteCVaRFeasible.lam_nonpos`, `isInfiniteCVaRFeasible_and_lam_nonpos_iff`,
  `isInfiniteCVaRFeasible_rvValueAtRisk`,
  `exists_isInfiniteCVaRFeasible_iff_rvExpectedShortfall_le_zero`,
  `IsInfiniteCVaRFeasible.isMeasureEventFeasible`,
  `IsInfiniteCVaRFeasible.isEventProgramFeasible`,
  `exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_ae`,
  `exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_event`.
- **Nonsmooth Big-$M$ MPCC infinite-domain event reformulation**:
  `eq_ite_and_isBinary_of_isEventLogicCoupledMIP`, `isEventLogicCoupledMIP_logicAll_one_iff`,
  `IsInfiniteBMMPCC`, `IsInfiniteBMMPCC.isOneSidedEventBigM`,
  `exists_isInfiniteBMMPCC_iff_exists_isOneSidedEventBigM`,
  `IsInfiniteBMMPCC.isMeasureEventFeasible`, `exists_isInfiniteBMMPCC_iff_isMeasureEventFeasible`,
  `exists_isInfiniteBMMPCC_not_isMeasureEventFeasible_logicNot`.
- **Smooth-max relaxed infinite MPCC, tolerance bounds, and non-conservativeness**:
  `IsRelaxedInfiniteBMMPCC`, `isRelaxedInfiniteBMMPCC_zero_iff`,
  `IsInfiniteBMMPCC.isRelaxedInfiniteBMMPCC`, `IsRelaxedInfiniteBMMPCC.le_or_le_mul_tolerance`,
  `IsRelaxedInfiniteBMMPCC.isMeasureEventFeasible_relaxed_of_le`,
  `IsRelaxedInfiniteBMMPCC.isMeasureEventFeasible_relaxed_single`,
  `isRelaxedInfiniteBMMPCC_unitInterval_nonconservative`,
  `exists_isRelaxedInfiniteBMMPCC_not_isMeasureEventFeasible`.
- **Two-sided GDP-MPCC exactness for arbitrary event logics**:
  `isMPCCBinary_twoSidedBigM_on_iff`, `IsTwoSidedGDPMPCC`,
  `isTwoSidedGDPMPCC_iff_isTwoSidedGDPBigM`, `IsTwoSidedGDPMPCC.isEventProgramFeasible`,
  `exists_isTwoSidedGDPMPCC_iff_isEventProgramFeasible`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.06353v1`):
- `\label{sec:CVaR}`, `\eqref{eq:cvar_chance_constr_general}`, `\eqref{eq:infinite_cvar}`
  (lines 725--746): `IsPrintedInfiniteCVaR`, `IsInfiniteCVaRFeasible`,
  `exists_isInfiniteCVaRFeasible_iff_rvExpectedShortfall_le_zero`,
  `IsInfiniteCVaRFeasible.isMeasureEventFeasible`,
  `IsInfiniteCVaRFeasible.isEventProgramFeasible`,
  `exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_ae`.
- `\label{sec:infinte_mpcc}`, `\eqref{eq:bigm_mpcc}`, `\eqref{eq:infinite_BM_MPCC}`, and smooth
  relaxation / non-conservativeness / GDP-MPCC discussion (lines 791--818):
  `IsInfiniteBMMPCC`, `exists_isInfiniteBMMPCC_iff_exists_isOneSidedEventBigM`,
  `exists_isInfiniteBMMPCC_iff_isMeasureEventFeasible`, `IsRelaxedInfiniteBMMPCC`,
  `isRelaxedInfiniteBMMPCC_zero_iff`, `IsInfiniteBMMPCC.isRelaxedInfiniteBMMPCC`,
  `IsRelaxedInfiniteBMMPCC.isMeasureEventFeasible_relaxed_single`,
  `isRelaxedInfiniteBMMPCC_unitInterval_nonconservative`, `IsTwoSidedGDPMPCC`,
  `exists_isTwoSidedGDPMPCC_iff_isEventProgramFeasible`.

## Formalization Notes

- **Omitted nonnegativity `0 ≤ φ(d)` and boundary `α = 1` sign of `λ` in
  `\eqref{eq:infinite_cvar}` (`main.tex`, lines 738--744)**:
  Formulation `\eqref{eq:infinite_cvar}` prints `φ(d) ≥ h(d) - λ` and `E_d[φ(d)] ≤ -λ(1 - α)`
  with unconstrained `λ ∈ ℝ`, omitting `φ(d) ≥ 0`. Without `0 ≤ φ(d)`, on
  `volume.restrict (Set.Icc 0 1)` with `h ≡ 1 > 0` and any `α ∈ (0, 1]`, setting `λ = 1 / α` and
  `φ ≡ 1 - 1 / α` (e.g. `λ = 2`, `φ ≡ -1` at `α = 1 / 2`) satisfies `IsPrintedInfiniteCVaR`
  while `h(d) > 0` everywhere (`printedInfiniteCVaR_unitInterval_counterexample`). At `α = 1`,
  even with `0 ≤ φ(d)` enforced, `λ = 2` and `φ ≡ 0` satisfy `IsInfiniteCVaRFeasible` while
  `h ≡ 1 > 0` everywhere (`printedInfiniteCVaR_one_nonneg_unitInterval_counterexample`).
  Restoring `0 ≤ φ(d)` (`IsInfiniteCVaRFeasible`) forces `λ ≤ 0` and Rockafellar--Uryasev
  exactness on `α ∈ (0, 1)`, while `λ ≤ 0` makes `α = 1` exact.
-/

public section

namespace Papers.arxiv_2501_06353

open Filter MeasureTheory ProbabilityTheory Set

private lemma isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma not_isMeasureEventFeasible_const_one {D : Type*} [MeasurableSpace D]
    (P : Measure D) {α : ℝ} (hα : 0 < α) :
    ¬ IsMeasureEventFeasible P logicAll ![fun _ ↦ (1 : ℝ)] α := by
  have hempty : eventSatisfiedSet logicAll (![fun _ : D ↦ (1 : ℝ)]) = ∅ := by
    ext d; simp [mem_eventSatisfiedSet_iff, logicAll_apply, constraintBool_apply]
  rw [isMeasureEventFeasible_iff, hempty, measureReal_empty]; linarith

/-! ### 1. Infinite-Domain CVaR Reformulation and Discrepancies -/

section InfiniteCVaR
variable {D : Type*} [MeasurableSpace D] {P : Measure D} {α lam : ℝ} {h φ : D → ℝ}

/-- Literal infinite-domain CVaR epigraph constraints omitting `0 ≤ φ d`. -/
def IsPrintedInfiniteCVaR (P : Measure D) (α : ℝ) (h φ : D → ℝ) (lam : ℝ) : Prop :=
  (∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ -lam * (1 - α)
lemma isPrintedInfiniteCVaR_def : IsPrintedInfiniteCVaR P α h φ lam =
    ((∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ -lam * (1 - α)) := by rfl
@[simp, grind =] theorem isPrintedInfiniteCVaR_iff : IsPrintedInfiniteCVaR P α h φ lam ↔
    (∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ -lam * (1 - α) := by exact Iff.rfl
/-- Without `0 ≤ φ d`, `h ≡ 1` satisfies `IsPrintedInfiniteCVaR` on any probability space for
every `α ≠ 0` via `lam = 1 / α` and `φ ≡ 1 - 1 / α`. -/
theorem isPrintedInfiniteCVaR_const_one_inv (P : Measure D) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ≠ 0) :
    IsPrintedInfiniteCVaR P α (fun _ ↦ 1) (fun _ ↦ 1 - 1 / α) (1 / α) :=
  ⟨fun _ ↦ le_rfl, integrable_const _, by
    rw [integral_const, probReal_univ, one_smul]
    linarith [show -(1 / α) * (1 - α) = 1 - 1 / α by field_simp [hα]; ring]⟩
/-- For `1 / 2 ≤ α`, choosing `lam = 2` and `φ ≡ -1` satisfies `IsPrintedInfiniteCVaR` for
`h ≡ 1` on any probability space. -/
theorem isPrintedInfiniteCVaR_const_one_two (P : Measure D) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 / 2 ≤ α) : IsPrintedInfiniteCVaR P α (fun _ ↦ 1) (fun _ ↦ -1) 2 :=
  ⟨fun _ ↦ by norm_num, integrable_const _,
    by rw [integral_const, probReal_univ, one_smul]; linarith⟩
/-- Counterexample on `volume.restrict (Set.Icc 0 1)`: for every `α ∈ (0, 1]`, `h ≡ 1` admits
`(φ, lam) = (1 - 1 / α, 1 / α)` for `IsPrintedInfiniteCVaR` (and `(-1, 2)` when `1 / 2 ≤ α`),
yet fails `IsMeasureEventFeasible` at level `α`. -/
theorem printedInfiniteCVaR_unitInterval_counterexample {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let P := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsProbabilityMeasure P ∧
      IsPrintedInfiniteCVaR P α (fun _ ↦ 1) (fun _ ↦ 1 - 1 / α) (1 / α) ∧
      (1 / 2 ≤ α → IsPrintedInfiniteCVaR P α (fun _ ↦ 1) (fun _ ↦ -1) 2) ∧
      ¬ IsMeasureEventFeasible P logicAll ![fun _ ↦ (1 : ℝ)] α := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  exact ⟨this, isPrintedInfiniteCVaR_const_one_inv _ hα.1.ne',
    fun hle ↦ isPrintedInfiniteCVaR_const_one_two _ hle,
    not_isMeasureEventFeasible_const_one _ hα.1⟩
/-- Boundary `α = 1` counterexample on `volume.restrict (Set.Icc 0 1)` even with `0 ≤ φ d`:
for `h ≡ 1`, `lam = 2 > 0` and `φ ≡ 0 ≥ 0` satisfy `IsPrintedInfiniteCVaR` at `α = 1` while
`h d = 1 > 0` everywhere and `IsMeasureEventFeasible` fails. -/
theorem printedInfiniteCVaR_one_nonneg_unitInterval_counterexample :
    let P := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsProbabilityMeasure P ∧ (∀ _ : ℝ, (0 : ℝ) ≤ 0) ∧
      IsPrintedInfiniteCVaR P 1 (fun _ ↦ 1) (fun _ ↦ 0) 2 ∧ (∀ _ : ℝ, (0 : ℝ) < 1) ∧
      ¬ IsMeasureEventFeasible P logicAll ![fun _ ↦ (1 : ℝ)] 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  exact ⟨this, fun _ ↦ le_rfl, ⟨fun _ ↦ by norm_num, integrable_zero _ _ _, by simp⟩,
    fun _ ↦ zero_lt_one, not_isMeasureEventFeasible_const_one _ zero_lt_one⟩

/-- Repaired infinite-domain CVaR epigraph system enforcing `0 ≤ φ d`, `h d - lam ≤ φ d`,
`Integrable φ P`, and `∫ d, φ d ∂P ≤ -lam * (1 - α)`. -/
def IsInfiniteCVaRFeasible (P : Measure D) (α : ℝ) (h φ : D → ℝ) (lam : ℝ) : Prop :=
  (∀ d, 0 ≤ φ d) ∧ (∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ -lam * (1 - α)
lemma isInfiniteCVaRFeasible_def : IsInfiniteCVaRFeasible P α h φ lam = ((∀ d, 0 ≤ φ d) ∧
    (∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ -lam * (1 - α)) := by rfl
@[simp, grind =] theorem isInfiniteCVaRFeasible_iff : IsInfiniteCVaRFeasible P α h φ lam ↔
    (∀ d, 0 ≤ φ d) ∧ (∀ d, h d - lam ≤ φ d) ∧ Integrable φ P ∧
      ∫ d, φ d ∂P ≤ -lam * (1 - α) := by exact Iff.rfl
/-- Every `IsInfiniteCVaRFeasible` solution satisfies `IsPrintedInfiniteCVaR`. -/
theorem IsInfiniteCVaRFeasible.isPrintedInfiniteCVaR
    (hfeas : IsInfiniteCVaRFeasible P α h φ lam) : IsPrintedInfiniteCVaR P α h φ lam := hfeas.2
/-- When `α < 1`, nonnegativity `0 ≤ φ d` and `∫ d, φ d ∂P ≤ -lam * (1 - α)` force `lam ≤ 0`. -/
theorem IsInfiniteCVaRFeasible.lam_nonpos (hfeas : IsInfiniteCVaRFeasible P α h φ lam)
    (hα : α < 1) : lam ≤ 0 := by
  have h0 := (integral_nonneg hfeas.1).trans hfeas.2.2.2
  linarith [nonneg_of_mul_nonneg_left h0 (sub_pos.mpr hα)]
/-- Adding `lam ≤ 0` to `IsInfiniteCVaRFeasible` is redundant for all `α < 1`. -/
theorem isInfiniteCVaRFeasible_and_lam_nonpos_iff (hα : α < 1) :
    (IsInfiniteCVaRFeasible P α h φ lam ∧ lam ≤ 0) ↔ IsInfiniteCVaRFeasible P α h φ lam :=
  ⟨And.left, fun hfeas ↦ ⟨hfeas, hfeas.lam_nonpos hα⟩⟩
/-- Explicit Rockafellar--Uryasev attainment at `lam = rvValueAtRisk P α h` and
`φ d = max (h d - lam) 0` when `rvExpectedShortfall P α h ≤ 0` for `α ∈ (0, 1)`. -/
theorem isInfiniteCVaRFeasible_rvValueAtRisk (P : Measure D) [IsProbabilityMeasure P]
    {h : D → ℝ} (hint : Integrable h P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcvar : rvExpectedShortfall P α h ≤ 0) :
    IsInfiniteCVaRFeasible P α h (fun d ↦ max (h d - rvValueAtRisk P α h) 0)
      (rvValueAtRisk P α h) := by
  set lam := rvValueAtRisk P α h
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmap_prob : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hint.aemeasurable).mpr ‹_›
  have hid_int : Integrable id (P.map h) :=
    (integrable_map_measure aestronglyMeasurable_id hint.aemeasurable).mpr hint
  refine ⟨fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_left _ 0,
    (hint.sub (integrable_const lam)).sup (integrable_zero D ℝ P), ?_⟩
  have hru : rockafellarUryasevObj (P.map h) α lam ≤ 0 := by
    rwa [show lam = valueAtRisk (P.map h) α from rvValueAtRisk_apply P α h,
      rockafellarUryasevObj_valueAtRisk hid_int hα, ← rvExpectedShortfall_apply]
  rw [rockafellarUryasevObj_apply,
    integral_map hint.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  have hmul := mul_nonpos_of_nonneg_of_nonpos h1α.le hru
  rw [mul_add, mul_inv_cancel_left₀ h1α.ne'] at hmul; linarith
/-- Exact Rockafellar--Uryasev equivalence on probability spaces: for `Integrable h P` and
`α ∈ (0, 1)`, `(∃ φ lam, IsInfiniteCVaRFeasible P α h φ lam) ↔ rvExpectedShortfall P α h ≤ 0`. -/
theorem exists_isInfiniteCVaRFeasible_iff_rvExpectedShortfall_le_zero (P : Measure D)
    [IsProbabilityMeasure P] {h : D → ℝ} (hint : Integrable h P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ φ lam, IsInfiniteCVaRFeasible P α h φ lam) ↔ rvExpectedShortfall P α h ≤ 0 := by
  refine ⟨fun ⟨φ, lam, hφ0, hφ_ge, hφ_int, hφ_le⟩ ↦ ?_,
    fun hcvar ↦ ⟨_, _, isInfiniteCVaRFeasible_rvValueAtRisk P hint hα hcvar⟩⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmap_prob : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hint.aemeasurable).mpr ‹_›
  have hid_int : Integrable id (P.map h) :=
    (integrable_map_measure aestronglyMeasurable_id hint.aemeasurable).mpr hint
  have hint_le : ∫ d, max (h d - lam) 0 ∂P ≤ -lam * (1 - α) :=
    (integral_mono ((hint.sub (integrable_const lam)).sup (integrable_zero D ℝ P)) hφ_int
      fun d ↦ max_le (hφ_ge d) (hφ0 d)).trans hφ_le
  have hru : rockafellarUryasevObj (P.map h) α lam ≤ 0 := by
    rw [rockafellarUryasevObj_apply,
      integral_map hint.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    linarith [(mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h1α.le)).trans_eq
      (by field_simp [h1α.ne'] : (1 - α)⁻¹ * (-lam * (1 - α)) = -lam)]
  exact rvExpectedShortfall_apply P α h ▸
    (expectedShortfall_le_rockafellarUryasevObj hid_int hα lam).trans hru
/-- Conservative soundness of `IsInfiniteCVaRFeasible`: on a probability space with measurable
`h` and `α < 1`, feasibility implies `IsMeasureEventFeasible P logicAll ![h] α`. -/
theorem IsInfiniteCVaRFeasible.isMeasureEventFeasible [IsProbabilityMeasure P]
    (hh : Measurable h) (hα : α < 1) (hfeas : IsInfiniteCVaRFeasible P α h φ lam) :
    IsMeasureEventFeasible P logicAll ![h] α := by
  rcases (hfeas.lam_nonpos hα).lt_or_eq with hlam_neg | rfl
  · rcases hfeas with ⟨hφ0, hφ_ge, hφ_int, hφ_le⟩
    have ht : 0 < -lam := neg_pos.mpr hlam_neg
    have hmS : MeasurableSet {d : D | 0 < h d} := measurableSet_lt measurable_const hh
    have hpt : ∀ d, {d : D | 0 < h d}.indicator (1 : D → ℝ) d ≤ (-lam)⁻¹ * φ d := fun d ↦ by
      by_cases hd : 0 < h d
      · simp only [Set.mem_ofPred_eq, hd, indicator_of_mem, Pi.one_apply]
        exact (le_inv_mul_iff₀ ht).mpr (by linarith [hφ_ge d])
      · simp only [Set.mem_ofPred_eq, hd, not_false_eq_true, indicator_of_notMem]
        exact mul_nonneg (inv_nonneg.mpr ht.le) (hφ0 d)
    have hind_le : P.real {d : D | 0 < h d} ≤ 1 - α := by
      rw [← integral_indicator_one hmS]
      have hmono := integral_mono
        ((integrable_indicator_iff hmS).mpr (integrableOn_const (measure_ne_top P _)))
        (hφ_int.const_mul (-lam)⁻¹) hpt
      rw [integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left hφ_le (inv_nonneg.mpr ht.le)).trans_eq
        (inv_mul_cancel_left₀ ht.ne' (1 - α)))
    rw [isMeasureEventFeasible_iff, show eventSatisfiedSet logicAll ![h] = {d : D | 0 < h d}ᶜ by
      ext d; simp [mem_eventSatisfiedSet_iff, logicAll_apply, constraintBool_apply, not_lt],
      measureReal_compl hmS, probReal_univ]; linarith
  · rcases hfeas with ⟨hφ0, hφ_ge, hφ_int, hφ_le⟩
    have hint0 : ∫ d, φ d ∂P = 0 := le_antisymm (by simpa using hφ_le) (integral_nonneg hφ0)
    have hh_ae : ∀ᵐ d ∂P, ∀ i : Fin 1, (![h] i) d ≤ 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hφ0 hφ_int).mp hint0] with d hd i
      fin_cases i; change h d ≤ 0; simp only [Pi.zero_apply] at hd; linarith [hφ_ge d]
    exact ((isMeasureEventFeasible_logicAll_one_iff_ae P
      (fun i ↦ by fin_cases i; exact hh)).mpr hh_ae).mono_alpha hα.le
/-- Program-level conservative soundness of `IsInfiniteCVaRFeasible` for single-constraint
(`Fin 1`) event-constrained `InfiniteOpt` programs. -/
theorem IsInfiniteCVaRFeasible.isEventProgramFeasible {Z Q : Type*} {m : ℕ}
    [IsProbabilityMeasure P] {Zset : Set Z} {Qset : Set (D → Q)}
    {g : Fin m → Z → (D → Q) → D → ℝ} {h : Z → (D → Q) → Fin 1 → D → ℝ} {z : Z} {q : D → Q}
    (hz : z ∈ Zset) (hq : q ∈ Qset) (hg : ∀ j d, g j z q d ≤ 0) (hh : Measurable (h z q 0))
    (hα : α < 1) (hfeas : IsInfiniteCVaRFeasible P α (h z q 0) φ lam) :
    IsEventProgramFeasible P Zset Qset g logicAll h α z q :=
  isEventProgramFeasible_iff.mpr ⟨hz, hq, hg,
    (show h z q = ![h z q 0] by ext i d; fin_cases i; rfl) ▸ hfeas.isMeasureEventFeasible hh hα⟩
/-- At `α = 1`, augmenting `IsInfiniteCVaRFeasible` with `lam ≤ 0` characterizes
`∀ᵐ d ∂P, h d ≤ 0`. -/
theorem exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_ae (P : Measure D) (h : D → ℝ) :
    (∃ φ lam, IsInfiniteCVaRFeasible P 1 h φ lam ∧ lam ≤ 0) ↔ ∀ᵐ d ∂P, h d ≤ 0 := by
  refine ⟨fun ⟨φ, lam, ⟨hφ0, hφ_ge, hφ_int, hφ_le⟩, hlam⟩ ↦ ?_, fun hae ↦ ?_⟩
  · have hint0 : ∫ d, φ d ∂P = 0 := le_antisymm (by simpa using hφ_le) (integral_nonneg hφ0)
    filter_upwards [(integral_eq_zero_iff_of_nonneg hφ0 hφ_int).mp hint0] with d hd
    simp only [Pi.zero_apply] at hd; linarith [hφ_ge d]
  · have hφ0 : (fun d ↦ max (h d) 0) =ᵐ[P] (0 : D → ℝ) := by
      filter_upwards [hae] with d hd; exact max_eq_right hd
    exact ⟨fun d ↦ max (h d) 0, 0, ⟨fun d ↦ le_max_right (h d) 0, fun _ ↦ by simp,
      (integrable_zero D ℝ P).congr hφ0.symm, by simp [integral_congr_ae hφ0]⟩, le_rfl⟩
/-- Probability-space event equivalence at `α = 1`: under `Measurable h`, `IsInfiniteCVaRFeasible`
with `lam ≤ 0` is exact for `IsMeasureEventFeasible P logicAll ![h] 1`. -/
theorem exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_event (P : Measure D)
    [IsProbabilityMeasure P] {h : D → ℝ} (hh : Measurable h) :
    (∃ φ lam, IsInfiniteCVaRFeasible P 1 h φ lam ∧ lam ≤ 0) ↔
      IsMeasureEventFeasible P logicAll ![h] 1 :=
  (exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_ae P h).trans
    ((eventually_congr (Eventually.of_forall fun _ ↦
      ⟨fun hd i ↦ by fin_cases i; exact hd, fun hall ↦ hall 0⟩)).trans
      (isMeasureEventFeasible_logicAll_one_iff_ae P (fun i ↦ by fin_cases i; exact hh)).symm)

end InfiniteCVaR

/-! ### 2. Infinite-Domain Nonsmooth Big-$M$ MPCC Event Reformulation -/

section InfiniteBMMPCC

private lemma tail_clauseMIPEval_eq_zero {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) (w : ℝ) (l : List (Fin n)) :
    clauseMIPEval (n + 1) (Fin.cons w y)
      (l.map fun j ↦ ((j.succ : Fin (n + 1)).1, !(decide (y j = 1)))) = 0 := by
  induction l with
  | nil => simp
  | cons j tail ih =>
    rw [List.map_cons, clauseMIPEval_cons, ih, add_zero]
    rcases (Optimization.isBinary_iff _).mp (hy j) with h0 | h1
    · have hj : (!decide (y j = 1)) = true := by simp [h0]
      rw [hj, literalMIPEval_fin_true, Fin.cons_succ, h0]
    · have hj : (!decide (y j = 1)) = false := by simp [h1]
      rw [hj, literalMIPEval_fin_false, Fin.cons_succ, h1, sub_self]

private lemma head_le_of_isEventLogicCoupledMIP {n : ℕ} {Ω : EventLogic n} {y : Fin n → ℝ}
    {w : ℝ} (hy : ∀ i, Optimization.IsBinary (y i)) (hmip : IsEventLogicCoupledMIP Ω y w)
    (b₀ : Bool) (hΩ : Ω (fun i ↦ decide (y i = 1)) = !b₀) :
    1 ≤ literalMIPEval (n + 1) (Fin.cons w y) ((0 : Fin (n + 1)).1, !b₀) := by
  let Q : (Fin (n + 1) → Bool) → Bool := logicIff (logicVar 0) fun b ↦ Ω (fun i ↦ b i.succ)
  let a : Fin (n + 1) → Bool := Fin.cons b₀ fun i ↦ decide (y i = 1)
  have hQa : (!Q a) = true := by cases b₀ <;> simp [Q, a, hΩ]
  rw [isEventLogicCoupledMIP_def, isEventLogicMIP_iff] at hmip
  have hcl := isMIPClauseSatisfied_iff.mp (hmip ((List.finRange (n + 1)).map
    fun i ↦ (i.1, !(a i))) (by rw [Computability.boolPredToCNF_def, List.mem_map]; exact
      ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hQa⟩), rfl⟩))
  rw [List.finRange_succ, List.map_cons, List.map_map, clauseMIPEval_cons,
    show clauseMIPEval (n + 1) (Fin.cons w y)
      (List.map ((fun i : Fin (n + 1) ↦ (i.1, !(a i))) ∘ Fin.succ) (List.finRange n)) = 0 from
      tail_clauseMIPEval_eq_zero hy w (List.finRange n), add_zero] at hcl
  simpa [a] using hcl

/-- When every `y i` is binary and `w ∈ [0, 1]`, `IsEventLogicCoupledMIP Ω y w` uniquely forces
`w` to equal the binary truth indicator of `Ω`. -/
theorem eq_ite_and_isBinary_of_isEventLogicCoupledMIP {n : ℕ} {Ω : EventLogic n}
    {y : Fin n → ℝ} {w : ℝ} (hy : ∀ i, Optimization.IsBinary (y i))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hmip : IsEventLogicCoupledMIP Ω y w) :
    w = (if Ω (fun i ↦ decide (y i = 1)) = true then 1 else 0) ∧ Optimization.IsBinary w := by
  cases hΩ : Ω (fun i ↦ decide (y i = 1))
  · have hcl := head_le_of_isEventLogicCoupledMIP hy hmip true (by simp [hΩ])
    simp only [Bool.not_true, literalMIPEval_fin_false, Fin.cons_zero] at hcl
    have hw0 : w = 0 := le_antisymm (by linarith) hw.1
    exact ⟨by simp [hw0], (Optimization.isBinary_iff w).mpr (Or.inl hw0)⟩
  · have hcl := head_le_of_isEventLogicCoupledMIP hy hmip false (by simp [hΩ])
    simp only [Bool.not_false, literalMIPEval_fin_true, Fin.cons_zero] at hcl
    have hw1 : w = 1 := le_antisymm hw.2 hcl
    exact ⟨by simp [hw1], (Optimization.isBinary_iff w).mpr (Or.inr hw1)⟩
/-- For `Fin 1` under `logicAll`, `IsEventLogicCoupledMIP logicAll y w` holds iff `w = y 0`. -/
theorem isEventLogicCoupledMIP_logicAll_one_iff {y : Fin 1 → ℝ} {w : ℝ} :
    IsEventLogicCoupledMIP (logicAll : EventLogic 1) y w ↔ w = y 0 := by
  let Q : (Fin 2 → Bool) → Bool :=
    logicIff (logicVar 0) fun b ↦ logicAll (fun i : Fin 1 ↦ b i.succ)
  have hfin2 : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := rfl
  rw [isEventLogicCoupledMIP_def, isEventLogicMIP_iff]
  refine ⟨fun hmip ↦ ?_, fun hwy c hc ↦ ?_⟩
  · have hc1 := isMIPClauseSatisfied_iff.mp (hmip [(0, false), (1, true)] (by
      rw [Computability.boolPredToCNF_def, List.mem_map]
      exact ⟨![true, false], Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [logicAll_apply]⟩), by rw [hfin2]; rfl⟩))
    have hc2 := isMIPClauseSatisfied_iff.mp (hmip [(0, true), (1, false)] (by
      rw [Computability.boolPredToCNF_def, List.mem_map]
      exact ⟨![false, true], Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [logicAll_apply]⟩), by rw [hfin2]; rfl⟩))
    simp only [clauseMIPEval_cons, clauseMIPEval_nil, literalMIPEval_def] at hc1 hc2
    norm_num at hc1 hc2; linarith
  · subst hwy; rw [Computability.boolPredToCNF_def, List.mem_map] at hc
    rcases hc with ⟨a, ha, rfl⟩
    have hQa : (!Q a) = true := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    rw [hfin2, isMIPClauseSatisfied_iff]
    cases ha0 : a 0 <;> cases ha1 : a 1
    · exfalso; revert hQa; simp [Q, logicAll_apply, ha0, ha1]
    · simp [ha0, ha1, clauseMIPEval_cons, literalMIPEval_def]
    · simp [ha0, ha1, clauseMIPEval_cons, literalMIPEval_def]
    · exfalso; revert hQa; simp [Q, logicAll_apply, ha0, ha1]

section MeasureMPCC
variable {D : Type*} [MeasurableSpace D] {n : ℕ} {P : Measure D} {Ω : EventLogic n}
  {M : Fin n → ℝ} {h : Fin n → D → ℝ} {α : ℝ} {y₀ y₁ : D → Fin n → ℝ} {w : D → ℝ}

/-- Infinite-domain nonsmooth Big-$M$ MPCC event-constraint predicate coupling Big-$M$ bounds
with `IsMPCCBinary (y₀ d i) (y₁ d i)` and `IsEventLogicCoupledMIP Ω (y₁ d) (w d)`. -/
def IsInfiniteBMMPCC (P : Measure D) (Ω : EventLogic n) (M : Fin n → ℝ) (h : Fin n → D → ℝ)
    (α : ℝ) (y₀ y₁ : D → Fin n → ℝ) (w : D → ℝ) : Prop :=
  (∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧ (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧
    (∀ d, Optimization.IsBinary (w d)) ∧ (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧
    Measurable w ∧ Integrable w P ∧ α ≤ ∫ d, w d ∂P
lemma isInfiniteBMMPCC_def : IsInfiniteBMMPCC P Ω M h α y₀ y₁ w =
    ((∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧ (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧
      (∀ d, Optimization.IsBinary (w d)) ∧ (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧
      Measurable w ∧ Integrable w P ∧ α ≤ ∫ d, w d ∂P) := by rfl
@[simp, grind =] theorem isInfiniteBMMPCC_iff : IsInfiniteBMMPCC P Ω M h α y₀ y₁ w ↔
    (∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧ (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧
      (∀ d, Optimization.IsBinary (w d)) ∧ (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧
      Measurable w ∧ Integrable w P ∧ α ≤ ∫ d, w d ∂P := by exact Iff.rfl
/-- Every feasible `(y₀, y₁, w)` of `IsInfiniteBMMPCC` projects to `IsOneSidedEventBigM` with
`y₀ d i = 1 - y₁ d i`. -/
theorem IsInfiniteBMMPCC.isOneSidedEventBigM (hmpcc : IsInfiniteBMMPCC P Ω M h α y₀ y₁ w) :
    IsOneSidedEventBigM P Ω M h α y₁ ∧ y₀ = fun d i ↦ 1 - y₁ d i := by
  rcases hmpcc with ⟨hbigM, hcomp, hw_bin, hmip, hw_meas, _, hα⟩
  have hy_bin : ∀ d i, Optimization.IsBinary (y₁ d i) := fun d i ↦ (hcomp d i).isBinary_right
  have hw_eq : (fun d ↦ if Ω (fun i ↦ decide (y₁ d i = 1)) = true then (1 : ℝ) else 0) = w := by
    ext d; have hiff := (isEventLogicCoupledMIP_iff (hy_bin d) (hw_bin d)).mp (hmip d)
    rcases (Optimization.isBinary_iff _).mp (hw_bin d) with h0 | h1
    · have hfalse : ¬ Ω (fun i ↦ decide (y₁ d i = 1)) = true := fun ht ↦ by linarith [hiff.mpr ht]
      simp [h0, hfalse]
    · simp [h1, hiff.mp h1]
  exact ⟨isOneSidedEventBigM_iff.mpr ⟨hy_bin,
    fun i d ↦ by linarith [hbigM i d, mul_comm (M i) (1 - y₁ d i)],
    hw_eq.symm ▸ hw_meas, hw_eq.symm ▸ hα⟩,
    funext fun d ↦ funext fun i ↦ (isMPCCBinary_iff_isBinary.mp (hcomp d i)).2⟩
/-- Exact equivalence between existential feasibility of `IsInfiniteBMMPCC` and
`IsOneSidedEventBigM` on any finite measure space. -/
theorem exists_isInfiniteBMMPCC_iff_exists_isOneSidedEventBigM (P : Measure D)
    [IsFiniteMeasure P] (Ω : EventLogic n) (M : Fin n → ℝ) (h : Fin n → D → ℝ) (α : ℝ) :
    (∃ y₀ y₁ w, IsInfiniteBMMPCC P Ω M h α y₀ y₁ w) ↔ ∃ y, IsOneSidedEventBigM P Ω M h α y := by
  refine ⟨fun ⟨_, y₁, _, hmpcc⟩ ↦ ⟨y₁, hmpcc.isOneSidedEventBigM.1⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  rcases isOneSidedEventBigM_iff.mp hy with ⟨hy_bin, hbigM, hw_meas, hα⟩
  let w : D → ℝ := fun d ↦ if Ω (fun i ↦ decide (y d i = 1)) = true then 1 else 0
  have hw_bin : ∀ d, Optimization.IsBinary (w d) := fun _ ↦ Optimization.isBinary_ite _
  have hw_int : Integrable w P := (integrable_const (1 : ℝ)).mono' hw_meas.aestronglyMeasurable
    (Eventually.of_forall fun d ↦ by dsimp [w]; split_ifs <;> norm_num)
  refine ⟨fun d i ↦ 1 - y d i, y, w,
    fun i d ↦ by linarith [hbigM i d, mul_comm (1 - y d i) (M i)],
    fun d i ↦ isMPCCBinary_iff_isBinary.mpr ⟨hy_bin d i, rfl⟩, hw_bin, fun d ↦ ?_,
    hw_meas, hw_int, hα⟩
  rw [isEventLogicCoupledMIP_iff (hy_bin d) (hw_bin d)]
  dsimp [w]; split_ifs with hΩ <;> simp [hΩ]
/-- Conservative soundness of `IsInfiniteBMMPCC` on finite measures under `IsMonotoneLogic Ω`. -/
theorem IsInfiniteBMMPCC.isMeasureEventFeasible [IsFiniteMeasure P] (hΩ : IsMonotoneLogic Ω)
    (hmpcc : IsInfiniteBMMPCC P Ω M h α y₀ y₁ w) : IsMeasureEventFeasible P Ω h α :=
  hmpcc.isOneSidedEventBigM.1.isMeasureEventFeasible hΩ
/-- Projection exactness of `IsInfiniteBMMPCC` on finite measure spaces whenever `Ω` is monotone,
each `h i` is measurable, and `M i` upper-bounds `h i` across `D`. -/
theorem exists_isInfiniteBMMPCC_iff_isMeasureEventFeasible (P : Measure D) [IsFiniteMeasure P]
    (hΩ : IsMonotoneLogic Ω) (hh : ∀ i, Measurable (h i)) (hM : ∀ i d, h i d ≤ M i) (α : ℝ) :
    (∃ y₀ y₁ w, IsInfiniteBMMPCC P Ω M h α y₀ y₁ w) ↔ IsMeasureEventFeasible P Ω h α :=
  (exists_isInfiniteBMMPCC_iff_exists_isOneSidedEventBigM P Ω M h α).trans
    (exists_isOneSidedEventBigM_iff hΩ hh hM)

end MeasureMPCC

/-- One-sided `IsInfiniteBMMPCC` fails conservativeness for non-monotone `logicNot logicAll` on
`volume.restrict (Set.Icc 0 1)`. -/
theorem exists_isInfiniteBMMPCC_not_isMeasureEventFeasible_logicNot :
    let P := volume.restrict (Set.Icc (0 : ℝ) 1)
    (∃ y₀ y₁ w, IsInfiniteBMMPCC P (logicNot (logicAll : EventLogic 1))
      (fun _ ↦ 1) (fun _ _ ↦ -1) 1 y₀ y₁ w) ∧
      ¬ IsMeasureEventFeasible P (logicNot (logicAll : EventLogic 1)) (fun _ _ ↦ -1) 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rcases isOneSidedEventBigM_not_isMeasureEventFeasible_logicNot with ⟨hbm, hnot⟩
  exact ⟨(exists_isInfiniteBMMPCC_iff_exists_isOneSidedEventBigM _ _ _ _ _).mpr ⟨_, hbm⟩, hnot⟩

end InfiniteBMMPCC

/-! ### 3. Smooth-Max Relaxed Infinite MPCC, Tolerance Bounds, and Non-Conservativeness -/

section RelaxedInfiniteBMMPCC
variable {D : Type*} [MeasurableSpace D] {n : ℕ} {P : Measure D} {Ω : EventLogic n}
  {M : Fin n → ℝ} {δ ε : ℝ} {h : Fin n → D → ℝ} {α : ℝ} {y₀ y₁ : D → Fin n → ℝ} {w : D → ℝ}

/-- Smooth-max relaxed infinite-domain Big-$M$ MPCC event-constraint predicate replacing
`IsMPCCBinary` by `IsSmoothMaxMPCC δ ε` and relaxing `w d` to `[0, 1]`. -/
def IsRelaxedInfiniteBMMPCC (P : Measure D) (Ω : EventLogic n) (M : Fin n → ℝ) (δ ε : ℝ)
    (h : Fin n → D → ℝ) (α : ℝ) (y₀ y₁ : D → Fin n → ℝ) (w : D → ℝ) : Prop :=
  (∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧ (∀ d i, IsSmoothMaxMPCC δ ε (y₀ d i) (y₁ d i)) ∧
    (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧
    Measurable w ∧ Integrable w P ∧ α ≤ ∫ d, w d ∂P
lemma isRelaxedInfiniteBMMPCC_def : IsRelaxedInfiniteBMMPCC P Ω M δ ε h α y₀ y₁ w =
    ((∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧ (∀ d i, IsSmoothMaxMPCC δ ε (y₀ d i) (y₁ d i)) ∧
      (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧
      Measurable w ∧ Integrable w P ∧ α ≤ ∫ d, w d ∂P) := by rfl
@[simp, grind =] theorem isRelaxedInfiniteBMMPCC_iff :
    IsRelaxedInfiniteBMMPCC P Ω M δ ε h α y₀ y₁ w ↔ (∀ i d, h i d ≤ M i * (1 - y₁ d i)) ∧
      (∀ d i, IsSmoothMaxMPCC δ ε (y₀ d i) (y₁ d i)) ∧ (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧ Measurable w ∧ Integrable w P ∧
      α ≤ ∫ d, w d ∂P := by exact Iff.rfl
/-- Exact recovery at `(δ, ε) = (0, 0)`: `IsRelaxedInfiniteBMMPCC` at zero tolerances is
equivalent to `IsInfiniteBMMPCC`, automatically forcing `w d ∈ {0, 1}`. -/
theorem isRelaxedInfiniteBMMPCC_zero_iff :
    IsRelaxedInfiniteBMMPCC P Ω M 0 0 h α y₀ y₁ w ↔ IsInfiniteBMMPCC P Ω M h α y₀ y₁ w := by
  rw [isRelaxedInfiniteBMMPCC_iff, isInfiniteBMMPCC_iff]
  refine ⟨fun ⟨hbigM, hsm, hw_icc, hmip, hw_meas, hw_int, hα⟩ ↦ ?_,
    fun ⟨hbigM, hbin, hw_bin, hmip, hw_meas, hw_int, hα⟩ ↦ ?_⟩
  · have hcomp : ∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i) :=
      fun d i ↦ isSmoothMaxMPCC_zero_iff_isMPCCBinary.mp (hsm d i)
    exact ⟨hbigM, hcomp, fun d ↦ (eq_ite_and_isBinary_of_isEventLogicCoupledMIP
      (fun i ↦ (hcomp d i).isBinary_right) (hw_icc d) (hmip d)).2, hmip, hw_meas, hw_int, hα⟩
  · exact ⟨hbigM, fun d i ↦ isSmoothMaxMPCC_zero_iff_isMPCCBinary.mpr (hbin d i),
      fun d ↦ by rcases (Optimization.isBinary_iff _).mp (hw_bin d) with h0 | h1 <;>
        [simp [h0]; simp [h1]], hmip, hw_meas, hw_int, hα⟩
/-- Feasibility inclusion: whenever `|δ| / 2 ≤ ε`, every exact `IsInfiniteBMMPCC` solution
satisfies `IsRelaxedInfiniteBMMPCC P Ω M δ ε`. -/
theorem IsInfiniteBMMPCC.isRelaxedInfiniteBMMPCC (hmpcc : IsInfiniteBMMPCC P Ω M h α y₀ y₁ w)
    (hδε : |δ| / 2 ≤ ε) : IsRelaxedInfiniteBMMPCC P Ω M δ ε h α y₀ y₁ w := by
  rcases hmpcc with ⟨hbigM, hcomp, hw_bin, hmip, hw_meas, hw_int, hα⟩
  exact ⟨hbigM, fun d i ↦ (hcomp d i).isSmoothMaxMPCC_of_abs_div_two_le hδε,
    fun d ↦ by rcases (Optimization.isBinary_iff _).mp (hw_bin d) with h0 | h1 <;>
      [simp [h0]; simp [h1]], hmip, hw_meas, hw_int, hα⟩
/-- Monotonicity of `IsRelaxedInfiniteBMMPCC` in the relaxation tolerance `ε₁ ≤ ε₂`. -/
theorem IsRelaxedInfiniteBMMPCC.mono_eps {ε₁ ε₂ : ℝ}
    (hrel : IsRelaxedInfiniteBMMPCC P Ω M δ ε₁ h α y₀ y₁ w) (hε : ε₁ ≤ ε₂) :
    IsRelaxedInfiniteBMMPCC P Ω M δ ε₂ h α y₀ y₁ w :=
  ⟨hrel.1, fun d i ↦ (hrel.2.1 d i).mono_eps hε, hrel.2.2⟩
/-- Pointwise tolerance-relaxation dichotomy: at every `d : D` and `i : Fin n` with `0 ≤ M i`,
either `y₁ d i ≤ ε + |δ| / 2` or `h i d ≤ M i * (2 * ε + |δ| / 2)`. -/
theorem IsRelaxedInfiniteBMMPCC.le_or_le_mul_tolerance
    (hrel : IsRelaxedInfiniteBMMPCC P Ω M δ ε h α y₀ y₁ w) (i : Fin n) (hM : 0 ≤ M i) (d : D) :
    y₁ d i ≤ ε + |δ| / 2 ∨ h i d ≤ M i * (2 * ε + |δ| / 2) :=
  IsPointwiseMPCCBigM.le_or_le_mul_tolerance
    ((isPointwiseMPCCBigM_iff _ _ _ _ _ _).mpr ⟨hrel.1 i d, hrel.2.1 d i⟩) hM
/-- Quantitative measure-theoretic relaxed-threshold event bound: on a probability space with
`0 < n`, `0 ≤ M i`, and `w d ≤ y₁ d i`, any `IsRelaxedInfiniteBMMPCC` solution satisfies the
shifted joint event constraint `h i d - M i * (2 * ε + |δ| / 2) ≤ 0` with probability at least
`α - (ε + |δ| / 2)`. -/
theorem IsRelaxedInfiniteBMMPCC.isMeasureEventFeasible_relaxed_of_le [IsProbabilityMeasure P]
    (hn : 0 < n) (hh : ∀ i, Measurable (h i)) (hM : ∀ i, 0 ≤ M i) (hw_le : ∀ i d, w d ≤ y₁ d i)
    (hrel : IsRelaxedInfiniteBMMPCC P Ω M δ ε h α y₀ y₁ w) :
    IsMeasureEventFeasible P logicAll (fun i d ↦ h i d - M i * (2 * ε + |δ| / 2))
      (α - (ε + |δ| / 2)) := by
  let htol : Fin n → D → ℝ := fun i d ↦ h i d - M i * (2 * ε + |δ| / 2)
  have hmS : MeasurableSet (eventSatisfiedSet logicAll htol) :=
    measurableSet_eventSatisfiedSet logicAll htol fun i ↦ (hh i).sub measurable_const
  obtain ⟨d₀⟩ : Nonempty D := Measure.nonempty_of_neZero P
  have hε_nn : 0 ≤ ε + |δ| / 2 := by linarith [(hrel.2.1 d₀ ⟨0, hn⟩).eps_nonneg, abs_nonneg δ]
  have hint_ind : Integrable ((eventSatisfiedSet logicAll htol).indicator (1 : D → ℝ)) P :=
    (integrable_indicator_iff hmS).mpr (integrableOn_const (measure_ne_top P _))
  have hint_le := integral_mono hrel.2.2.2.2.2.1
    (hint_ind.add (integrable_const (ε + |δ| / 2))) fun d ↦ by
      simp only [Pi.add_apply]
      by_cases hd : d ∈ eventSatisfiedSet logicAll htol
      · simp only [hd, indicator_of_mem, Pi.one_apply]; linarith [(hrel.2.2.1 d).2]
      · simp only [hd, not_false_eq_true, indicator_of_notMem, zero_add]
        rw [mem_eventSatisfiedSet_iff, logicAll_eq_true_iff] at hd; push Not at hd
        rcases hd with ⟨i, hi⟩
        have hgt : ¬ h i d ≤ M i * (2 * ε + |δ| / 2) := fun hle ↦
          hi (by simp only [constraintBool_apply, decide_eq_true_eq, htol]; linarith)
        exact (hrel.le_or_le_mul_tolerance i (hM i) d).elim (hw_le i d).trans fun hh_le ↦
          (hgt hh_le).elim
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hint_ind (integrable_const _), integral_indicator_one hmS,
    integral_const, probReal_univ, one_smul] at hint_le
  rw [isMeasureEventFeasible_iff]; linarith [hrel.2.2.2.2.2.2.trans hint_le]
/-- Single-constraint (`Fin 1`) quantitative relaxed-threshold event bound: under `logicAll`,
`IsEventLogicCoupledMIP` forces `w d = y₁ d 0`, yielding shifted event feasibility at threshold
`α - (ε + |δ| / 2)`. -/
theorem IsRelaxedInfiniteBMMPCC.isMeasureEventFeasible_relaxed_single [IsProbabilityMeasure P]
    {M : Fin 1 → ℝ} {h : Fin 1 → D → ℝ} {y₀ y₁ : D → Fin 1 → ℝ}
    (hh : ∀ i, Measurable (h i)) (hM : ∀ i, 0 ≤ M i)
    (hrel : IsRelaxedInfiniteBMMPCC P logicAll M δ ε h α y₀ y₁ w) :
    IsMeasureEventFeasible P logicAll (fun i d ↦ h i d - M i * (2 * ε + |δ| / 2))
      (α - (ε + |δ| / 2)) :=
  hrel.isMeasureEventFeasible_relaxed_of_le Nat.zero_lt_one hh hM fun i d ↦ by
    fin_cases i; exact (isEventLogicCoupledMIP_logicAll_one_iff.mp (hrel.2.2.2.1 d)).le

end RelaxedInfiniteBMMPCC

section NonConservativeness

/-- Explicit non-conservativeness of smooth-max infinite MPCC on `volume.restrict (Set.Icc 0 1)`:
for any `0 < M`, `ε ∈ (0, 1)`, `|δ| / 2 ≤ ε`, and `α ∈ (0, 1 - ε]`, setting `h 0 _ = M * ε > 0`,
`y₀ _ 0 = ε`, `y₁ _ 0 = 1 - ε`, and `w _ = 1 - ε` satisfies `IsRelaxedInfiniteBMMPCC` while
violating `h 0 d ≤ 0` everywhere with magnitude `M * ε` (`P.real {d | h 0 d ≤ 0} = 0 < α`). -/
theorem isRelaxedInfiniteBMMPCC_unitInterval_nonconservative {M δ ε α : ℝ} (hM : 0 < M)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : |δ| / 2 ≤ ε) (hα : α ∈ Set.Ioc (0 : ℝ) (1 - ε)) :
    let P := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : Fin 1 → ℝ → ℝ := fun _ _ ↦ M * ε
    IsProbabilityMeasure P ∧
      IsRelaxedInfiniteBMMPCC P logicAll (fun _ ↦ M) δ ε h α
        (fun _ _ ↦ ε) (fun _ _ ↦ 1 - ε) (fun _ ↦ 1 - ε) ∧
      (∀ d, h 0 d = M * ε ∧ 0 < h 0 d) ∧ P.real {d | h 0 d ≤ 0} = 0 ∧
      ¬ IsMeasureEventFeasible P logicAll h α := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hpos : 0 < M * ε := mul_pos hM hε.1
  have hsm : IsSmoothMaxMPCC δ ε ε (1 - ε) := ((isPointwiseMPCCBigM_iff _ _ _ _ _ _).mp
    (isPointwiseMPCCBigM_mul_eps_of_abs_div_two_le (M := M) ⟨hε.1.le, hε.2.le⟩ hδ)).2
  refine ⟨hprob, ⟨fun _ _ ↦ by linarith, fun _ _ ↦ hsm,
    fun _ ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩,
    fun _ ↦ isEventLogicCoupledMIP_logicAll_one_iff.mpr rfl, measurable_const, integrable_const _,
    by rw [integral_const, probReal_univ, one_smul]; exact hα.2⟩, fun _ ↦ ⟨rfl, hpos⟩, ?_, ?_⟩
  · rw [show {d : ℝ | M * ε ≤ 0} = ∅ by ext d; simp [not_le.mpr hpos], measureReal_empty]
  · have hempty : eventSatisfiedSet logicAll (fun _ : Fin 1 ↦ fun _ : ℝ ↦ M * ε) = ∅ := by
      ext d
      simp [mem_eventSatisfiedSet_iff, logicAll_apply, constraintBool_apply, not_le.mpr hpos]
    rw [isMeasureEventFeasible_iff, hempty, measureReal_empty]; linarith [hα.1]
/-- Existential summary of smooth-max infinite MPCC non-conservativeness on
`volume.restrict (Set.Icc 0 1)` with violation proportional to `M * ε`. -/
theorem exists_isRelaxedInfiniteBMMPCC_not_isMeasureEventFeasible {M δ ε α : ℝ} (hM : 0 < M)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : |δ| / 2 ≤ ε) (hα : α ∈ Set.Ioc (0 : ℝ) (1 - ε)) :
    let P := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (h : Fin 1 → ℝ → ℝ) (y₀ y₁ : ℝ → Fin 1 → ℝ) (w : ℝ → ℝ),
      IsRelaxedInfiniteBMMPCC P logicAll (fun _ ↦ M) δ ε h α y₀ y₁ w ∧
        (∀ d, h 0 d = M * ε ∧ 0 < h 0 d) ∧ P.real {d | h 0 d ≤ 0} = 0 ∧
        ¬ IsMeasureEventFeasible P logicAll h α :=
  let ⟨_, hrel, hviol, hzero, hnot⟩ :=
    isRelaxedInfiniteBMMPCC_unitInterval_nonconservative hM hε hδ hα
  ⟨_, _, _, _, hrel, hviol, hzero, hnot⟩

end NonConservativeness

/-! ### 4. Two-Sided GDP-MPCC Exactness for Arbitrary Event Logics -/

section TwoSidedGDPMPCC

/-- Domain-level exactness of coupling two-sided `δ`-Big-$M$ inequalities with `IsMPCCBinary`:
for `0 < δ` and valid bounds `-M i + δ ≤ f i d ≤ M i`, the complementarity system holds at `d`
iff `∀ i, f i d ∉ Set.Ioo 0 δ`, `y₁ d i = if f i d ≤ 0 then 1 else 0`, and
`y₀ d i = 1 - y₁ d i`. -/
theorem isMPCCBinary_twoSidedBigM_on_iff {D : Type*} {n : ℕ} {δ : ℝ} {M : Fin n → ℝ}
    {f : Fin n → D → ℝ} {y₀ y₁ : D → Fin n → ℝ} (hδ : 0 < δ)
    (hM_lo : ∀ i d, -M i + δ ≤ f i d) (hM_hi : ∀ i d, f i d ≤ M i) (d : D) :
    ((∀ i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧ (∀ i, f i d ≤ M i * (1 - y₁ d i)) ∧
      (∀ i, δ - f i d ≤ M i * y₁ d i)) ↔
      (∀ i, f i d ∉ Set.Ioo 0 δ) ∧ (∀ i, y₁ d i = if f i d ≤ 0 then 1 else 0) ∧
        ∀ i, y₀ d i = 1 - y₁ d i := by
  refine ⟨fun ⟨hbin, hup, hlo⟩ ↦ ⟨fun i hm ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hsep, hy₁, hy₀⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases isMPCCBinary_iff_eq_pairs.mp (hbin i) with ⟨_, hy₁0⟩ | ⟨_, hy₁1⟩
    · linarith [hm.2, show δ - f i d ≤ 0 by simpa [hy₁0] using hlo i]
    · linarith [hm.1, show f i d ≤ 0 by simpa [hy₁1] using hup i]
  · rcases isMPCCBinary_iff_eq_pairs.mp (hbin i) with ⟨_, hy₁0⟩ | ⟨_, hy₁1⟩
    · have hge : δ ≤ f i d := by linarith [show δ - f i d ≤ 0 by simpa [hy₁0] using hlo i]
      simp [hy₁0, not_le.mpr (hδ.trans_le hge)]
    · simp [hy₁1, show f i d ≤ 0 by simpa [hy₁1] using hup i]
  · exact (isMPCCBinary_iff_isBinary.mp (hbin i)).2
  · rw [hy₀ i, hy₁ i]; by_cases hh : f i d ≤ 0 <;> simp [hh]
  · rw [hy₁ i]; by_cases hh : f i d ≤ 0 <;> simp [hh, hM_hi i d]
  · rw [hy₁ i]; by_cases hh : f i d ≤ 0
    · simp only [hh, ↓reduceIte, mul_one]; linarith [hM_lo i d]
    · have hge : δ ≤ f i d := le_of_not_gt fun hlt ↦ hsep i ⟨not_le.mp hh, hlt⟩
      simp only [hh, ↓reduceIte, mul_zero]; linarith

variable {Z Q D : Type*} [MeasurableSpace D] {m n : ℕ} {P : Measure D} {δ : ℝ} {Zset : Set Z}
  {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ} {Ω : EventLogic n} {M : Fin n → ℝ}
  {h : Z → (D → Q) → Fin n → D → ℝ} {α : ℝ} {z : Z} {q : D → Q}
  {y₀ y₁ : D → Fin n → ℝ} {w : D → ℝ}

/-- Two-sided GDP-MPCC infinite-dimensional event-program reformulation coupling two-sided
`δ`-Big-$M$ inequalities with `IsMPCCBinary (y₀ d i) (y₁ d i)` and `w d ∈ [0, 1]`. -/
def IsTwoSidedGDPMPCC (P : Measure D) (δ : ℝ) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (M : Fin n → ℝ)
    (h : Z → (D → Q) → Fin n → D → ℝ) (α : ℝ) (z : Z) (q : D → Q)
    (y₀ y₁ : D → Fin n → ℝ) (w : D → ℝ) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
    (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧ (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i d, h z q i d ≤ M i * (1 - y₁ d i)) ∧ (∀ i d, δ - h z q i d ≤ M i * y₁ d i) ∧
    (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧ Measurable w ∧ α ≤ ∫ d, w d ∂P
lemma isTwoSidedGDPMPCC_def : IsTwoSidedGDPMPCC P δ Zset Qset g Ω M h α z q y₀ y₁ w =
    (z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
      (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧ (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i d, h z q i d ≤ M i * (1 - y₁ d i)) ∧ (∀ i d, δ - h z q i d ≤ M i * y₁ d i) ∧
      (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧ Measurable w ∧ α ≤ ∫ d, w d ∂P) := by rfl
@[simp, grind =] theorem isTwoSidedGDPMPCC_iff :
    IsTwoSidedGDPMPCC P δ Zset Qset g Ω M h α z q y₀ y₁ w ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
        (∀ d i, IsMPCCBinary (y₀ d i) (y₁ d i)) ∧ (∀ d, w d ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i d, h z q i d ≤ M i * (1 - y₁ d i)) ∧ (∀ i d, δ - h z q i d ≤ M i * y₁ d i) ∧
        (∀ d, IsEventLogicCoupledMIP Ω (y₁ d) (w d)) ∧ Measurable w ∧ α ≤ ∫ d, w d ∂P := by
  exact Iff.rfl
/-- Exact equivalence between continuous complementarity `IsTwoSidedGDPMPCC` and mixed-integer
`IsTwoSidedGDPBigM`. -/
theorem isTwoSidedGDPMPCC_iff_isTwoSidedGDPBigM :
    IsTwoSidedGDPMPCC P δ Zset Qset g Ω M h α z q y₀ y₁ w ↔
      y₀ = (fun d i ↦ 1 - y₁ d i) ∧ IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y₁ w := by
  rw [isTwoSidedGDPMPCC_iff, isTwoSidedGDPBigM_iff]
  refine ⟨fun ⟨hz, hq, hg, hcomp, hw_icc, hup, hlo, hmip, hw_meas, hα⟩ ↦ ?_,
    fun ⟨hy₀, hz, hq, hg, hy_bin, hw_bin, hup, hlo, hmip, hw_meas, hα⟩ ↦ ?_⟩
  · have hy_bin : ∀ d i, Optimization.IsBinary (y₁ d i) := fun d i ↦ (hcomp d i).isBinary_right
    exact ⟨funext fun d ↦ funext fun i ↦ (isMPCCBinary_iff_isBinary.mp (hcomp d i)).2,
      hz, hq, hg, hy_bin, fun d ↦ (eq_ite_and_isBinary_of_isEventLogicCoupledMIP (hy_bin d)
        (hw_icc d) (hmip d)).2, hup, hlo, hmip, hw_meas, hα⟩
  · subst hy₀; exact ⟨hz, hq, hg, fun d i ↦ isMPCCBinary_iff_isBinary.mpr ⟨hy_bin d i, rfl⟩,
      fun d ↦ by rcases (Optimization.isBinary_iff _).mp (hw_bin d) with h0 | h1 <;>
        [simp [h0]; simp [h1]], hup, hlo, hmip, hw_meas, hα⟩
/-- Unconditional soundness of `IsTwoSidedGDPMPCC` for arbitrary (even non-monotone) event logics
`Ω : EventLogic n` whenever `0 < δ`. -/
theorem IsTwoSidedGDPMPCC.isEventProgramFeasible (hδ : 0 < δ)
    (hmpcc : IsTwoSidedGDPMPCC P δ Zset Qset g Ω M h α z q y₀ y₁ w) :
    IsEventProgramFeasible P Zset Qset g Ω h α z q :=
  (isTwoSidedGDPMPCC_iff_isTwoSidedGDPBigM.mp hmpcc).2.isEventProgramFeasible hδ
/-- Exactness of `IsTwoSidedGDPMPCC` outside `Set.Ioo 0 δ` for arbitrary (even non-monotone)
event logics `Ω : EventLogic n` when `0 < δ`, each `h z q i` is measurable, and
`-M i + δ ≤ h z q i d ≤ M i`. -/
theorem exists_isTwoSidedGDPMPCC_iff_isEventProgramFeasible (hδ : 0 < δ)
    (hh : ∀ i, Measurable (h z q i)) (hM_lo : ∀ i d, -M i + δ ≤ h z q i d)
    (hM_hi : ∀ i d, h z q i d ≤ M i) :
    (∃ y₀ y₁ w, IsTwoSidedGDPMPCC P δ Zset Qset g Ω M h α z q y₀ y₁ w) ↔
      (∀ i d, h z q i d ∉ Set.Ioo 0 δ) ∧ IsEventProgramFeasible P Zset Qset g Ω h α z q := by
  rw [← exists_isTwoSidedGDPBigM_iff_isEventProgramFeasible hδ hh hM_lo hM_hi]
  exact ⟨fun ⟨_, y₁, w, hmpcc⟩ ↦ ⟨y₁, w, (isTwoSidedGDPMPCC_iff_isTwoSidedGDPBigM.mp hmpcc).2⟩,
    fun ⟨y₁, w, hbm⟩ ↦ ⟨fun d i ↦ 1 - y₁ d i, y₁, w,
      isTwoSidedGDPMPCC_iff_isTwoSidedGDPBigM.mpr ⟨rfl, hbm⟩⟩⟩

end TwoSidedGDPMPCC

end Papers.arxiv_2501_06353
