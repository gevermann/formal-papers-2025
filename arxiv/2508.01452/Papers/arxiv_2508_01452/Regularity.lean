module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the regularity of
   generic Hausdorff-type transformations", arXiv:2508.01452, https://arxiv.org/abs/2508.01452,
   DOI: https://doi.org/10.1134/S1995080225616108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2508_01452.Basic

import PaperLib.Analysis.SequenceSpace.MatrixClass
import PaperLib.MeasureTheory.Integral.VitaliFilter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regularity Theorem for Generic Hausdorff-Type Operators and Second-Kind Operators

This module formalizes the regularity characterization for generic Hausdorff-type operators and
second-kind operators over countably generated filters on measurable spaces, plus all supporting
remarks and non-degenerate witnesses, under standard Lean axioms.

## Main declarations

- Conditions (`_def`/`_iff` APIs): `HasHausdorffCondIa`, `HasHausdorffCondIb`,
  `HasHausdorffCondI`, `HasHausdorffCondII`, `HasHausdorffCondIII`, `HasHausdorffCondV`.
- Regularity (`\ref{th:2}`, `\ref{cor:T}`): `hausdorff_isRegular_of_conds`,
  `isRegularHausdorff_iff_tendsto_integral_one_of_nontrivial`,
  `isRegularHausdorff_iff_tendsto_integral_one`, `hausdorffSecondKind_isRegular_of_conds`,
  `isRegularHausdorffSecondKind_iff_tendsto_integral_of_nontrivial`,
  `isRegularHausdorffSecondKind_iff_tendsto_integral`.
- Remarks (`\ref{on(agree)}`, `\ref{on(i)}`, `\ref{on(ii)}`, `\ref{on(iii)}`, `(v) ⇒ (i)–(iii)`):
  `agreesWithFilters_mul_Icc_zero_one_iff`, `agreesWithFilter_mul_Icc_zero_one_iff`,
  `rogosinski_regularity_iff_agreesWithFilters`,
  `exists_not_agreesWithFilter_not_isRegularHausdorff`,
  `hasHausdorffCondIa_of_isFiniteMeasure_of_isAtomless`, `hausdorff_isRegular_of_isAtomless`,
  `hausdorff_isRegular_of_isFiniteMeasure_of_isAtomless`,
  `isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless_of_nontrivial`,
  `isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless`,
  `condI_of_isRegularHausdorff_count`, `condI_of_isRegularMatrixTransform`,
  `exists_discrete_not_condIa_not_isRegularHausdorff`, `hasHausdorffCondII_of_isFiniteMeasure`,
  `hasHausdorffCondIII_of_bdd`, `hasHausdorffCond_of_dominated`, `hausdorff_isRegular_of_dominated`.
- Non-degenerate joint-hypothesis witnesses: `hausdorff_isRegular_nontrivial_witness`,
  `hausdorffSecondKind_nontrivial_witness`.

## Source correspondence

Corresponds to Section 2 of A. R. Mirotin (`arXiv:2508.01452v1`): `\ref{th:2}`, `\ref{cor:T}`,
`\ref{on(agree)}`, `\ref{on(i)}`, `\ref{on(ii)}`, `\ref{on(iii)}`, and `(v) ⇒ (i)–(iii)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01452

open Filter MeasureTheory Set
open scoped ENNReal Topology

section KernelConditions

section CondIb

variable {Ω S 𝕜 : Type*} [NormedAddCommGroup 𝕜]

/-- Kernel condition `(i)(b)`: pointwise-in-`u` uniform boundedness in `x`,
`∀ u : Ω, ⨆ x : S, ‖Φ u x‖ₑ < ∞`. -/
def HasHausdorffCondIb (Φ : Ω → S → 𝕜) : Prop := ∀ u : Ω, (⨆ x : S, ‖Φ u x‖ₑ) < ∞

/-- Definitional unfolding of `HasHausdorffCondIb`. -/
theorem hasHausdorffCondIb_def (Φ : Ω → S → 𝕜) : HasHausdorffCondIb Φ =
    (∀ u : Ω, (⨆ x : S, ‖Φ u x‖ₑ) < ∞) := rfl

/-- Characterization of `HasHausdorffCondIb`. -/
@[simp, grind =] theorem hasHausdorffCondIb_iff (Φ : Ω → S → 𝕜) :
    HasHausdorffCondIb Φ ↔ ∀ u : Ω, (⨆ x : S, ‖Φ u x‖ₑ) < ∞ := Iff.rfl

/-- Existential real-bound characterization of `HasHausdorffCondIb`. -/
theorem hasHausdorffCondIb_iff_exists (Φ : Ω → S → 𝕜) :
    HasHausdorffCondIb Φ ↔ ∀ u : Ω, ∃ M : ℝ, ∀ x : S, ‖Φ u x‖ ≤ M := by
  refine forall_congr' fun u ↦ ⟨fun h ↦ ⟨(⨆ x : S, ‖Φ u x‖ₑ).toReal, fun x ↦ ?_⟩,
    fun ⟨M, hM⟩ ↦ (iSup_le fun x ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := max M 0))⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal h.ne]
    exact le_iSup (fun y ↦ ‖Φ u y‖ₑ) x
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left M 0))

/-- `BddAbove` characterization of `HasHausdorffCondIb`. -/
theorem hasHausdorffCondIb_iff_bddAbove (Φ : Ω → S → 𝕜) :
    HasHausdorffCondIb Φ ↔ ∀ u : Ω, BddAbove (Set.range fun x : S ↦ ‖Φ u x‖) := by
  rw [hasHausdorffCondIb_iff_exists]
  exact forall_congr' fun u ↦
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, Set.forall_mem_range.mpr hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun x ↦ hM ⟨x, rfl⟩⟩⟩

end CondIb

variable {Ω S 𝕜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝕜]

/-- Kernel condition `(i)(a)`: uniform $L^1(\mu)$ bound
`sup_{x ∈ S} ∫⁻ u, ‖Φ u x‖ₑ ∂μ < ∞`. -/
def HasHausdorffCondIa (Φ : Ω → S → 𝕜) (μ : Measure Ω) : Prop :=
  (⨆ x : S, ∫⁻ u, ‖Φ u x‖ₑ ∂μ) < ∞

/-- Definitional unfolding of `HasHausdorffCondIa`. -/
theorem hasHausdorffCondIa_def (Φ : Ω → S → 𝕜) (μ : Measure Ω) : HasHausdorffCondIa Φ μ =
    ((⨆ x : S, ∫⁻ u, ‖Φ u x‖ₑ ∂μ) < ∞) := rfl

/-- Characterization of `HasHausdorffCondIa`. -/
@[simp, grind =] theorem hasHausdorffCondIa_iff (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondIa Φ μ ↔ (⨆ x : S, ∫⁻ u, ‖Φ u x‖ₑ ∂μ) < ∞ := Iff.rfl

/-- Real-bound characterization of `HasHausdorffCondIa`. -/
theorem hasHausdorffCondIa_iff_exists (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondIa Φ μ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : S, ∫⁻ u, ‖Φ u x‖ₑ ∂μ ≤ ENNReal.ofReal M := by
  refine ⟨fun h ↦ ⟨(⨆ x : S, ∫⁻ u, ‖Φ u x‖ₑ ∂μ).toReal, ENNReal.toReal_nonneg, fun x ↦ ?_⟩,
    fun ⟨M, _, hM⟩ ↦ (iSup_le hM).trans_lt ENNReal.ofReal_lt_top⟩
  rw [ENNReal.ofReal_toReal h.ne]; exact le_iSup (fun y ↦ ∫⁻ u, ‖Φ u y‖ₑ ∂μ) x

/-- Under `μ`-measurability of `u ↦ Φ u x`, `HasHausdorffCondIa` implies `Integrable (Φ · x) μ`
for every `x : S`. -/
theorem HasHausdorffCondIa.integrable {Φ : Ω → S → 𝕜} {μ : Measure Ω}
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (x : S) : Integrable (fun u ↦ Φ u x) μ :=
  ⟨hΦ_meas x,
    (le_iSup (fun y ↦ ∫⁻ u, ‖Φ u y‖ₑ ∂μ) x).trans_lt ((hasHausdorffCondIa_iff Φ μ).mp hi_a)⟩

/-- Under `μ`-measurability of `u ↦ Φ u x`, `HasHausdorffCondIa` is equivalent to every slice
`Φ · x` being Bochner integrable with uniformly bounded `∫ u, ‖Φ u x‖ ∂μ`. -/
theorem hasHausdorffCondIa_iff_integrable {Φ : Ω → S → 𝕜} {μ : Measure Ω}
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ) :
    HasHausdorffCondIa Φ μ ↔
      (∀ x : S, Integrable (fun u ↦ Φ u x) μ) ∧ ∃ M : ℝ, ∀ x : S, ∫ u, ‖Φ u x‖ ∂μ ≤ M := by
  refine ⟨fun hi ↦ ⟨fun x ↦ hi.integrable hΦ_meas x, ?_⟩, fun ⟨hint, M, hM⟩ ↦ ?_⟩
  · obtain ⟨M, hM0, hM⟩ := (hasHausdorffCondIa_iff_exists Φ μ).mp hi
    exact ⟨M, fun x ↦ by
      rw [integral_norm_eq_lintegral_eNorm (hΦ_meas x)]
      exact ENNReal.toReal_le_of_le_ofReal hM0 (hM x)⟩
  · exact (hasHausdorffCondIa_iff_exists Φ μ).mpr ⟨max M 0, le_max_right M 0, fun x ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint x)]
      exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left M 0))⟩

/-- Combined kernel condition `(i)`: both `(i)(a)` and `(i)(b)`. -/
def HasHausdorffCondI (Φ : Ω → S → 𝕜) (μ : Measure Ω) : Prop :=
  HasHausdorffCondIa Φ μ ∧ HasHausdorffCondIb Φ

/-- Definitional unfolding of `HasHausdorffCondI`. -/
theorem hasHausdorffCondI_def (Φ : Ω → S → 𝕜) (μ : Measure Ω) : HasHausdorffCondI Φ μ =
    (HasHausdorffCondIa Φ μ ∧ HasHausdorffCondIb Φ) := rfl

/-- Characterization of `HasHausdorffCondI`. -/
@[simp, grind =] theorem hasHausdorffCondI_iff (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondI Φ μ ↔ HasHausdorffCondIa Φ μ ∧ HasHausdorffCondIb Φ := Iff.rfl

/-- Kernel condition `(ii)`: uniform eventual tightness outside finite-measure sets along `F`. -/
def HasHausdorffCondII (Φ : Ω → S → 𝕜) (μ : Measure Ω) (F : Filter S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, μ K < ∞ ∧
    ∃ E ∈ F, (⨆ x ∈ E, ∫⁻ u in Kᶜ, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε

/-- Definitional unfolding of `HasHausdorffCondII`. -/
theorem hasHausdorffCondII_def (Φ : Ω → S → 𝕜) (μ : Measure Ω) (F : Filter S) :
    HasHausdorffCondII Φ μ F = (∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, μ K < ∞ ∧
      ∃ E ∈ F, (⨆ x ∈ E, ∫⁻ u in Kᶜ, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε) := rfl

/-- Characterization of `HasHausdorffCondII`. -/
@[simp, grind =] theorem hasHausdorffCondII_iff (Φ : Ω → S → 𝕜) (μ : Measure Ω) (F : Filter S) :
    HasHausdorffCondII Φ μ F ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, μ K < ∞ ∧
      ∃ E ∈ F, (⨆ x ∈ E, ∫⁻ u in Kᶜ, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε := Iff.rfl

/-- Measurable-set characterization of `HasHausdorffCondII`. -/
theorem hasHausdorffCondII_iff_measurable (Φ : Ω → S → 𝕜) (μ : Measure Ω) (F : Filter S) :
    HasHausdorffCondII Φ μ F ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, MeasurableSet K ∧ μ K < ∞ ∧
      ∃ E ∈ F, (⨆ x ∈ E, ∫⁻ u in Kᶜ, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨K, _, hf, E, hE, hb⟩ := h ε hε; ⟨K, hf, E, hE, hb⟩⟩
  obtain ⟨K, hKf, E, hEF, hb⟩ := h ε hε
  obtain ⟨K', hKK', hK'm, hμK'⟩ := exists_measurable_superset μ K
  exact ⟨K', hK'm, hμK'.symm ▸ hKf, E, hEF, lt_of_le_of_lt (iSup₂_le fun x hx ↦
    (lintegral_mono' (μ.restrict_mono_set (compl_subset_compl.mpr hKK')) le_rfl).trans
      (le_iSup₂ (f := fun y (_ : y ∈ E) ↦ ∫⁻ u in Kᶜ, ‖Φ u y‖ₑ ∂μ) x hx)) hb⟩

/-- Pointwise-on-`E` characterization of `HasHausdorffCondII`. -/
theorem hasHausdorffCondII_iff_forall_le (Φ : Ω → S → 𝕜) (μ : Measure Ω) (F : Filter S) :
    HasHausdorffCondII Φ μ F ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, MeasurableSet K ∧ μ K < ∞ ∧
      ∃ E ∈ F, ∀ x ∈ E, ∫⁻ u in Kᶜ, ‖Φ u x‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
  rw [hasHausdorffCondII_iff_measurable]
  refine ⟨fun h ε hε ↦ let ⟨K, hm, hf, E, hE, hb⟩ := h ε hε;
      ⟨K, hm, hf, E, hE, fun x hx ↦ (le_iSup₂ x hx).trans hb.le⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨K, hm, hf, E, hE, hb⟩ := h (ε / 2) (half_pos hε); exact ⟨K, hm, hf, E, hE,
    (iSup₂_le hb).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩

/-- Bochner set-integral characterization of `HasHausdorffCondII` for integrable slices. -/
theorem hasHausdorffCondII_iff_setIntegral {Φ : Ω → S → 𝕜} {μ : Measure Ω} {F : Filter S}
    (hint : ∀ x : S, Integrable (fun u ↦ Φ u x) μ) :
    HasHausdorffCondII Φ μ F ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, MeasurableSet K ∧ μ K < ∞ ∧
      ∃ E ∈ F, ∀ x ∈ E, ∫ u in Kᶜ, ‖Φ u x‖ ∂μ < ε := by
  rw [hasHausdorffCondII_iff_forall_le]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨K, hKm, hKf, E, hEF, hb⟩ := h (ε / 2) (half_pos hε)
    exact ⟨K, hKm, hKf, E, hEF, fun x hx ↦ by
      rw [integral_norm_eq_lintegral_eNorm (hint x).aestronglyMeasurable.restrict]
      exact ENNReal.toReal_lt_of_lt_ofReal
        ((hb x hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))⟩
  · obtain ⟨K, hKm, hKf, E, hEF, hb⟩ := h ε hε; exact ⟨K, hKm, hKf, E, hEF, fun x hx ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint x).integrableOn]
      exact ENNReal.ofReal_le_ofReal (hb x hx).le⟩

/-- Kernel condition `(iii)`: uniform absolute continuity of `∫⁻ u in E, ‖Φ u x‖ₑ ∂μ` across
all `x : S`. -/
def HasHausdorffCondIII (Φ : Ω → S → 𝕜) (μ : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ E : Set Ω, μ E < ENNReal.ofReal δ → (⨆ x : S, ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε

/-- Definitional unfolding of `HasHausdorffCondIII`. -/
theorem hasHausdorffCondIII_def (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondIII Φ μ = (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Set Ω, μ E < ENNReal.ofReal δ →
        (⨆ x : S, ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε) := rfl

/-- Characterization of `HasHausdorffCondIII`. -/
@[simp, grind =] theorem hasHausdorffCondIII_iff (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondIII Φ μ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Set Ω, μ E < ENNReal.ofReal δ →
        (⨆ x : S, ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε := Iff.rfl

/-- Measurable-set characterization of `HasHausdorffCondIII`. -/
theorem hasHausdorffCondIII_iff_measurable (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondIII Φ μ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Set Ω, MeasurableSet E → μ E < ENNReal.ofReal δ →
        (⨆ x : S, ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ) < ENNReal.ofReal ε := by
  refine ⟨fun h ε hε ↦ let ⟨δ, hδ, hb⟩ := h ε hε; ⟨δ, hδ, fun E _ hE ↦ hb E hE⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := h ε hε; refine ⟨δ, hδ, fun E hE ↦ ?_⟩
  obtain ⟨E', hEE', hE'm, hμE'⟩ := exists_measurable_superset μ E
  exact lt_of_le_of_lt (iSup_le fun x ↦ (lintegral_mono' (μ.restrict_mono_set hEE') le_rfl).trans
    (le_iSup (fun y ↦ ∫⁻ u in E', ‖Φ u y‖ₑ ∂μ) x)) (hb E' hE'm (hμE'.symm ▸ hE))

/-- Under `μ`-measurability of `u ↦ Φ u x`, `HasHausdorffCondIII` is equivalent to
`UnifIntegrable (fun x u ↦ Φ u x) 1 μ`. -/
theorem hasHausdorffCondIII_iff_unifIntegrable {Φ : Ω → S → 𝕜} {μ : Measure Ω}
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ) :
    HasHausdorffCondIII Φ μ ↔ UnifIntegrable (fun x u ↦ Φ u x) 1 μ := by
  rw [hasHausdorffCondIII_iff_measurable, unifIntegrable_one_iff_setLIntegral_real hΦ_meas]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ / 2, half_pos hδ, fun x s hs hμs ↦ (le_iSup (fun y ↦ ∫⁻ u in s, ‖Φ u y‖ₑ ∂μ) x).trans
      (hb s hs (hμs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)))).le⟩
  · obtain ⟨δ, hδ, hb⟩ := h (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun E hEm hμE ↦ (iSup_le fun x ↦ hb x E hEm hμE.le).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩

/-- Kernel condition `(v)`: existence of an integrable majorant `φ ∈ L¹(μ)` dominating
`‖Φ u x‖` for all `u` and `x`. -/
def HasHausdorffCondV (Φ : Ω → S → 𝕜) (μ : Measure Ω) : Prop :=
  ∃ φ : Ω → ℝ, Integrable φ μ ∧ ∀ u : Ω, ∀ x : S, ‖Φ u x‖ ≤ φ u

/-- Definitional unfolding of `HasHausdorffCondV`. -/
theorem hasHausdorffCondV_def (Φ : Ω → S → 𝕜) (μ : Measure Ω) : HasHausdorffCondV Φ μ =
    (∃ φ : Ω → ℝ, Integrable φ μ ∧ ∀ u : Ω, ∀ x : S, ‖Φ u x‖ ≤ φ u) := rfl

/-- Characterization of `HasHausdorffCondV`. -/
@[simp, grind =] theorem hasHausdorffCondV_iff (Φ : Ω → S → 𝕜) (μ : Measure Ω) :
    HasHausdorffCondV Φ μ ↔ ∃ φ : Ω → ℝ, Integrable φ μ ∧ ∀ u : Ω, ∀ x : S, ‖Φ u x‖ ≤ φ u := Iff.rfl

end KernelConditions

section VitaliCoreAndTheorem2

section

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

omit [NormedSpace ℝ V] in
private lemma integrable_norm_mul_sub_const {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    {f : S' → V} {l : V} {x : S} (hΦ_int : Integrable (fun u ↦ Φ u x) μ)
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) (hf_meas : AEStronglyMeasurable (fun u ↦ f (A u x)) μ) :
    Integrable (fun u ↦ ‖Φ u x‖ * ‖f (A u x) - l‖) μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact (integrable_hausdorffTypeOp_integrand hΦ_int ⟨C + ‖l‖, fun y ↦
    (norm_sub_le (f y) l).trans (add_le_add (hC y) le_rfl)⟩
    (hf_meas.sub aestronglyMeasurable_const)).norm.congr
    (ae_of_all _ fun u ↦ norm_smul (Φ u x) (f (A u x) - l))

/-- Core Lebesgue-Vitali convergence lemma for `∫ u, Φ u x • (f (A u x) - l) ∂μ → 0` along a
countably generated filter `F`, requiring only eventual integrability
`∀ᶠ x in F, Integrable (Φ · x) μ` rather than global `(i)(a)`. -/
theorem tendsto_integral_smul_sub_zero_of_eventually_integrable {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hΦ_int : ∀ᶠ x in F, Integrable (fun u ↦ Φ u x) μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (hA : AgreesWithFilters A μ F F')
    {f : S' → V} (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ)
    {l : V} (hfl : Tendsto f F' (𝓝 l)) :
    Tendsto (fun x : S ↦ ∫ u, Φ u x • (f (A u x) - l) ∂μ) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨C, hC⟩ := hf_bdd; let M₀ : ℝ := max (C + ‖l‖) 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ 1)
  have hf_sub_bdd : ∀ y : S', ‖f y - l‖ ≤ M₀ := fun y ↦
    ((norm_sub_le (f y) l).trans (add_le_add (hC y) le_rfl)).trans (le_max_left _ 1)
  obtain ⟨K, hK_meas, hK_fin, E, hEF, hK_tail⟩ :=
    (hasHausdorffCondII_iff_measurable Φ μ F).mp hii (ε / (3 * M₀)) (by positivity)
  have hfin_K : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
  let g : S → Ω → ℝ := fun x u ↦ ‖Φ u x‖ * ‖f (A u x) - l‖
  have hg_meas : ∀ x : S, AEStronglyMeasurable (g x) (μ.restrict K) := fun x ↦
    ((hΦ_meas x).norm.mul ((hf_meas x).sub aestronglyMeasurable_const).norm).restrict
  have hg_ui : UnifIntegrable g 1 (μ.restrict K) := by
    refine (unifIntegrable_one_iff_setLIntegral_real hg_meas).mpr fun η hη ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hiii (η / M₀) (div_pos hη hM₀_pos)
    refine ⟨δ / 2, half_pos hδ_pos, fun x s hs hμs ↦ ?_⟩
    have hΦ_s : ∫⁻ u in s ∩ K, ‖Φ u x‖ₑ ∂μ ≤ ENNReal.ofReal (η / M₀) := by
      refine (le_iSup (fun y ↦ ∫⁻ u in s ∩ K, ‖Φ u y‖ₑ ∂μ) x).trans (hδ_bound (s ∩ K) ?_).le
      rw [← Measure.restrict_apply hs]
      exact hμs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
    rw [Measure.restrict_restrict hs]
    calc ∫⁻ u in s ∩ K, ‖g x u‖ₑ ∂μ
        ≤ ∫⁻ u in s ∩ K, ENNReal.ofReal M₀ * ‖Φ u x‖ₑ ∂μ := lintegral_mono fun u ↦ by
          rw [Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ← ofReal_norm, ← ENNReal.ofReal_mul hM₀_pos.le]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (hf_sub_bdd (A u x)) (norm_nonneg _)).trans_eq
              (mul_comm _ _))
      _ = ENNReal.ofReal M₀ * ∫⁻ u in s ∩ K, ‖Φ u x‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (η / M₀) := mul_le_mul_right hΦ_s _
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_mul hM₀_pos.le, mul_div_cancel₀ _ hM₀_pos.ne']
  have hg_ae : ∀ᵐ u ∂(μ.restrict K), Tendsto (fun x ↦ g x u) F (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (hA.ae_tendsto_comp hfl)] with u hu
    obtain ⟨Bu, hBu⟩ := (hasHausdorffCondIb_iff_exists Φ).mp hi_b u
    refine squeeze_zero (fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right ((hBu x).trans (le_max_left Bu 0)) (norm_nonneg _)) ?_
    simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)).const_mul
        (max Bu 0)
  have hB : {x : S | ∫ u in K, g x u ∂μ < ε / 3} ∈ F :=
    ((tendsto_integral_norm_zero_of_unifIntegrable hg_meas hg_ui hg_ae).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).mono fun x hx ↦ by
        simpa only [show (fun u ↦ ‖g x u‖) = g x from funext fun u ↦
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hx
  filter_upwards [hΦ_int, hEF, hB] with x hx_int hxE hxB
  have htail_lt : ∫ u in Kᶜ, g x u ∂μ < ε / 3 := calc
    ∫ u in Kᶜ, g x u ∂μ ≤ ∫ u in Kᶜ, M₀ * ‖Φ u x‖ ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun u ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hx_int.norm.const_mul M₀).integrableOn (ae_of_all _ fun u ↦
        (mul_le_mul_of_nonneg_left (hf_sub_bdd (A u x)) (norm_nonneg _)).trans_eq (mul_comm _ _))
    _ = M₀ * ∫ u in Kᶜ, ‖Φ u x‖ ∂μ := integral_const_mul _ _
    _ < M₀ * (ε / (3 * M₀)) := mul_lt_mul_of_pos_left (by
        rw [integral_norm_eq_lintegral_eNorm (hΦ_meas x).restrict]
        exact ENNReal.toReal_lt_of_lt_ofReal ((le_iSup₂ x hxE).trans_lt hK_tail)) hM₀_pos
    _ = ε / 3 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖∫ u, Φ u x • (f (A u x) - l) ∂μ‖
      ≤ ∫ u, g x u ∂μ := by simpa only [g, norm_smul] using
        norm_integral_le_integral_norm (μ := μ) fun u ↦ Φ u x • (f (A u x) - l)
    _ = ∫ u in K, g x u ∂μ + ∫ u in Kᶜ, g x u ∂μ :=
        (integral_add_compl hK_meas (integrable_norm_mul_sub_const hx_int ⟨C, hC⟩ (hf_meas x))).symm
    _ < ε / 3 + ε / 3 := add_lt_add hxB htail_lt
    _ < ε := by linarith

/-- Global `(i)(a)` specialization of `tendsto_integral_smul_sub_zero_of_eventually_integrable`. -/
theorem tendsto_integral_smul_sub_zero {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ)
    (hA : AgreesWithFilters A μ F F') {f : S' → V} (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ)
    {l : V} (hfl : Tendsto f F' (𝓝 l)) :
    Tendsto (fun x : S ↦ ∫ u, Φ u x • (f (A u x) - l) ∂μ) F (𝓝 0) :=
  tendsto_integral_smul_sub_zero_of_eventually_integrable hΦ_meas
    (Eventually.of_forall fun x ↦ hi_a.integrable hΦ_meas x) hi_b hii hiii hA hf_bdd hf_meas hfl

private lemma integral_smul_sub_const_eq [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {f : S' → V} {l : V} {x : S} (hx : Integrable (fun u ↦ Φ u x) μ)
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) (hf_meas : AEStronglyMeasurable (fun u ↦ f (A u x)) μ) :
    ∫ u, Φ u x • (f (A u x) - l) ∂μ = hausdorffTypeOp Φ A μ f x - (∫ u, Φ u x ∂μ) • l := by
  simp only [smul_sub]
  rw [integral_sub (integrable_hausdorffTypeOp_integrand hx hf_bdd hf_meas) (hx.smul_const l),
    hausdorffTypeOp_apply, integral_smul_const]

/-- Regularity from eventual integrability `∀ᶠ x in F, Integrable (Φ · x) μ` together with
`(i)(b)`, `(ii)`, `(iii)`, `(iv)`, and filter agreement. -/
theorem hausdorff_isRegular_of_eventually_integrable [CompleteSpace V] {Φ : Ω → S → 𝕜}
    {A : Ω → S → S'} {μ : Measure Ω} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hΦ_int : ∀ᶠ x in F, Integrable (fun u ↦ Φ u x) μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (hA : AgreesWithFilters A μ F F')
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)) : IsRegularHausdorff Φ A μ F F' V := by
  rw [isRegularHausdorff_iff]; intro f hf_bdd hf_meas l hfl
  have h1 := tendsto_integral_smul_sub_zero_of_eventually_integrable hΦ_meas hΦ_int
    hi_b hii hiii hA hf_bdd hf_meas hfl
  have h2 : Tendsto (fun x ↦ (∫ u, Φ u x ∂μ - 1) • l) F (𝓝 0) := by
    simpa only [sub_self, zero_smul] using
      (hiv.sub (tendsto_const_nhds (x := (1 : 𝕜)))).smul_const l
  rw [← tendsto_sub_nhds_zero_iff]
  refine (by simpa only [add_zero] using h1.add h2 : Tendsto
    (fun x ↦ ∫ u, Φ u x • (f (A u x) - l) ∂μ + (∫ u, Φ u x ∂μ - 1) • l) F (𝓝 0)).congr' ?_
  filter_upwards [hΦ_int] with x hx_int
  rw [integral_smul_sub_const_eq hx_int hf_bdd (hf_meas x), sub_smul, one_smul]; abel

/-- **Main regularity theorem (`\ref{th:2}`, sufficiency direction)**: under kernel measurability,
countable base of `F`, filter agreement, and kernel conditions `(i)`–`(iv)`, `hausdorffTypeOp` is
regular with respect to `F`, `F'`, and every Banach space `V`. -/
theorem hausdorff_isRegular_of_conds [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)) :
    IsRegularHausdorff Φ A μ F F' V :=
  hausdorff_isRegular_of_eventually_integrable hΦ_meas
    (Eventually.of_forall fun x ↦ hi_a.integrable hΦ_meas x) hi_b hii hiii hA hiv

/-- **Main regularity characterization (`\ref{th:2}`) for any fixed nontrivial Banach space `V`**:
`IsRegularHausdorff Φ A μ F F' V ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)`. -/
theorem isRegularHausdorff_iff_tendsto_integral_one_of_nontrivial [CompleteSpace V] [Nontrivial V]
    {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω} {F : Filter S} {F' : Filter S'}
    [F.IsCountablyGenerated] (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) :
    IsRegularHausdorff Φ A μ F F' V ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) :=
  ⟨fun hreg ↦ hreg.tendsto_integral_one,
    fun hiv ↦ hausdorff_isRegular_of_conds hΦ_meas hA hi_a hi_b hii hiii hiv⟩

end

universe u_k in
/-- **Main regularity characterization (`\ref{th:2}`) across all Banach spaces `V`**:
`(∀ V, IsRegularHausdorff Φ A μ F F' V) ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)`. -/
theorem isRegularHausdorff_iff_tendsto_integral_one {Ω S S' : Type*} {𝕜 : Type u_k}
    [MeasurableSpace Ω] [RCLike 𝕜] {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_k) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularHausdorff Φ A μ F F' V) ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) :=
  ⟨fun h ↦ (h 𝕜).tendsto_integral_one,
    fun hiv V _ _ _ _ ↦ hausdorff_isRegular_of_conds (V := V) hΦ_meas hA hi_a hi_b hii hiii hiv⟩

end VitaliCoreAndTheorem2

section SecondKind

section

variable {Ω S 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

/-- **Second-kind operator regularity (`\ref{cor:T}`, sufficiency)**: if `A` agrees with `F`,
`Φ` satisfies `(i)`–`(iii)`, `a` is bounded with `a x → α` along `F`, and
`∫ u, Φ u x ∂μ → 1 - α`, then `hausdorffTypeSecondKindOp a Φ A μ` is regular. -/
theorem hausdorffSecondKind_isRegular_of_conds [CompleteSpace V] {a : S → 𝕜} {α : 𝕜}
    {Φ : Ω → S → 𝕜} {A : Ω → S → S} {μ : Measure Ω} {F : Filter S} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilter A μ F) (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (ha_bdd : ∃ C : ℝ, ∀ x : S, ‖a x‖ ≤ C)
    (ha_lim : Tendsto a F (𝓝 α)) (hiv' : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 (1 - α))) :
    IsRegularHausdorffSecondKind a Φ A μ F V := by
  rw [isRegularHausdorffSecondKind_iff]; intro f hf_bdd hf_meas l hfl; obtain ⟨Ca, hCa⟩ := ha_bdd
  have h1 : Tendsto (fun x ↦ a x • (f x - l)) F (𝓝 0) :=
    squeeze_zero_norm (a := fun x ↦ max Ca 0 * ‖f x - l‖) (fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hCa x).trans (le_max_left Ca 0)) (norm_nonneg _)) (by
      simpa only [mul_zero] using
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hfl)).const_mul
          (max Ca 0))
  have h2 := tendsto_integral_smul_sub_zero hΦ_meas hi_a hi_b hii hiii
    ((agreesWithFilter_eq_agreesWithFilters A μ F).mp hA) hf_bdd hf_meas hfl
  have h3 : Tendsto (fun x ↦ (∫ u, Φ u x ∂μ - (1 - a x)) • l) F (𝓝 0) := by
    simpa only [sub_self, zero_smul] using
      (hiv'.sub ((tendsto_const_nhds (x := (1 : 𝕜))).sub ha_lim)).smul_const l
  rw [← tendsto_sub_nhds_zero_iff]
  refine (by simpa only [add_zero] using (h1.add h2).add h3 : Tendsto (fun x ↦ a x • (f x - l) +
    ∫ u, Φ u x • (f (A u x) - l) ∂μ + (∫ u, Φ u x ∂μ - (1 - a x)) • l) F (𝓝 0)).congr fun x ↦ ?_
  rw [hausdorffTypeSecondKindOp_eq_add_hausdorffTypeOp, integral_smul_sub_const_eq
    (hi_a.integrable hΦ_meas x) hf_bdd (hf_meas x), smul_sub, sub_smul, sub_smul, one_smul]; abel

/-- **Second-kind operator regularity (`\ref{cor:T}`) for any fixed nontrivial Banach space `V`**:
`IsRegularHausdorffSecondKind a Φ A μ F V ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 (1 - α))`. -/
theorem isRegularHausdorffSecondKind_iff_tendsto_integral_of_nontrivial [CompleteSpace V]
    [Nontrivial V] {a : S → 𝕜} {α : 𝕜} {Φ : Ω → S → 𝕜} {A : Ω → S → S} {μ : Measure Ω}
    {F : Filter S} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilter A μ F) (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (ha_bdd : ∃ C : ℝ, ∀ x : S, ‖a x‖ ≤ C)
    (ha_lim : Tendsto a F (𝓝 α)) : IsRegularHausdorffSecondKind a Φ A μ F V ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 (1 - α)) :=
  ⟨fun hreg ↦ by simpa only [add_sub_cancel_left] using hreg.tendsto_add_integral_one.sub ha_lim,
    fun hiv' ↦ hausdorffSecondKind_isRegular_of_conds hΦ_meas hA hi_a hi_b hii hiii ha_bdd
      ha_lim hiv'⟩

end

universe u_s in
/-- **Second-kind operator regularity (`\ref{cor:T}`) across all Banach spaces `V`**. -/
theorem isRegularHausdorffSecondKind_iff_tendsto_integral {Ω S : Type*} {𝕜 : Type u_s}
    [MeasurableSpace Ω] [RCLike 𝕜] {a : S → 𝕜} {α : 𝕜} {Φ : Ω → S → 𝕜} {A : Ω → S → S}
    {μ : Measure Ω} {F : Filter S} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilter A μ F) (hi_a : HasHausdorffCondIa Φ μ)
    (hi_b : HasHausdorffCondIb Φ) (hii : HasHausdorffCondII Φ μ F)
    (hiii : HasHausdorffCondIII Φ μ) (ha_bdd : ∃ C : ℝ, ∀ x : S, ‖a x‖ ≤ C)
    (ha_lim : Tendsto a F (𝓝 α)) :
    (∀ (V : Type u_s) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularHausdorffSecondKind a Φ A μ F V) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 (1 - α)) :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_left] using (h 𝕜).tendsto_add_integral_one.sub ha_lim,
    fun hiv' V _ _ _ _ ↦ hausdorffSecondKind_isRegular_of_conds (V := V) hΦ_meas hA hi_a hi_b
      hii hiii ha_bdd ha_lim hiv'⟩

end SecondKind

section RemarksOnConditions

variable {Ω S 𝕜 V : Type*} [MeasurableSpace Ω]

/-- **Remark (`\ref{on(ii)}`)**: every finite measure satisfies `(ii)` via `K_ε = univ`. -/
theorem hasHausdorffCondII_of_isFiniteMeasure [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Φ : Ω → S → 𝕜) (F : Filter S) : HasHausdorffCondII Φ μ F := fun _ hε ↦
  ⟨univ, measure_lt_top μ univ, univ, Filter.univ_mem, by simpa using ENNReal.ofReal_pos.mpr hε⟩

/-- **Remark (`\ref{on(iii)}`)**: every globally bounded kernel `Φ` satisfies `(iii)`. -/
theorem hasHausdorffCondIII_of_bdd [NormedAddCommGroup 𝕜] {μ : Measure Ω} {Φ : Ω → S → 𝕜}
    (hΦ : ∃ M : ℝ, ∀ u : Ω, ∀ x : S, ‖Φ u x‖ ≤ M) : HasHausdorffCondIII Φ μ := by
  obtain ⟨M, hM⟩ := hΦ; let M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right M 1)
  intro ε hε; refine ⟨ε / M₀, div_pos hε hM₀, fun E hE ↦
    (iSup_le (a := ENNReal.ofReal M₀ * μ E) fun x ↦ ?_).trans_lt ?_⟩
  · calc ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ ≤ ∫⁻ _ in E, ENNReal.ofReal M₀ ∂μ := lintegral_mono fun u ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((hM u x).trans (le_max_left M 1))
      _ = ENNReal.ofReal M₀ * μ E := setLIntegral_const E (ENNReal.ofReal M₀)
  · calc ENNReal.ofReal M₀ * μ E < ENNReal.ofReal M₀ * ENNReal.ofReal (ε / M₀) :=
          (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hM₀).ne'
            ENNReal.ofReal_ne_top).mpr hE
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul hM₀.le, mul_div_cancel₀ _ hM₀.ne']

/-- **Dominated majorant implication `(v) ⇒ (i)(a)`**. -/
theorem HasHausdorffCondV.hasHausdorffCondIa [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    {Φ : Ω → S → 𝕜} (hv : HasHausdorffCondV Φ μ) : HasHausdorffCondIa Φ μ := by
  obtain ⟨φ, hφ_int, hφ⟩ := hv
  refine (iSup_le fun x ↦ lintegral_mono fun u ↦ ?_).trans_lt hφ_int.hasFiniteIntegral
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hφ u x).trans (le_abs_self (φ u)))

/-- **Dominated majorant implication `(v) ⇒ (i)(b)`**. -/
theorem HasHausdorffCondV.hasHausdorffCondIb [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    {Φ : Ω → S → 𝕜} (hv : HasHausdorffCondV Φ μ) : HasHausdorffCondIb Φ :=
  (hasHausdorffCondIb_iff_exists Φ).mpr fun u ↦ ⟨hv.choose u, hv.choose_spec.2 u⟩

/-- **Dominated majorant implication `(v) ⇒ (i)`**. -/
theorem HasHausdorffCondV.hasHausdorffCondI [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    {Φ : Ω → S → 𝕜} (hv : HasHausdorffCondV Φ μ) : HasHausdorffCondI Φ μ :=
  ⟨hv.hasHausdorffCondIa, hv.hasHausdorffCondIb⟩

/-- **Dominated majorant implication `(v) ⇒ (ii)`**. -/
theorem HasHausdorffCondV.hasHausdorffCondII [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    {Φ : Ω → S → 𝕜} (hv : HasHausdorffCondV Φ μ) (F : Filter S) : HasHausdorffCondII Φ μ F := by
  obtain ⟨φ, hφ_int, hφ⟩ := hv; let φ₀ := hφ_int.aestronglyMeasurable.mk φ
  have hφ₀_sm := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hφ_ae := hφ_int.aestronglyMeasurable.ae_eq_mk
  have hφ₀_int := hφ_int.congr hφ_ae
  let K : ℕ → Set Ω := fun n ↦ {u | 1 / ((n : ℝ) + 1) ≤ ‖φ₀ u‖}
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦
    measurableSet_le measurable_const hφ₀_sm.norm.measurable
  have hK_fin : ∀ n, μ (K n) < ∞ := fun n ↦ by
    have hmarkov : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (K n) ≤ ∫⁻ u, ‖φ₀ u‖ₑ ∂μ :=
      (mul_meas_ge_le_lintegral₀ hφ₀_sm.eNorm.aemeasurable _).trans' (mul_le_mul_right
        (measure_mono fun u (hu : u ∈ K n) ↦ by
          simpa only [mem_ofPred_eq, K, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hu) _)
    exact (ENNReal.mul_lt_top_iff.mp (hmarkov.trans_lt hφ₀_int.hasFiniteIntegral)).elim
      (fun ⟨_, h⟩ ↦ h) fun h0 ↦ (h0.elim (fun h ↦
        ((ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne' h).elim)
        fun h ↦ by simp [h])
  have htend_tail : Tendsto (fun n ↦ ∫ u in (K n)ᶜ, ‖φ₀ u‖ ∂μ) atTop (𝓝 0) := by
    have hconv : Tendsto (fun n ↦ ∫ u, (K n)ᶜ.indicator (fun v ↦ ‖φ₀ v‖) u ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (F := fun n v ↦ (K n)ᶜ.indicator (fun w ↦ ‖φ₀ w‖) v) (f := fun _ ↦ (0 : ℝ))
        (fun v ↦ ‖φ₀ v‖) (fun n ↦ hφ₀_sm.norm.aestronglyMeasurable.indicator (hK_meas n).compl)
        hφ₀_int.norm (fun n ↦ ae_of_all _ fun u ↦ by by_cases h : u ∈ (K n)ᶜ <;> simp [h])
        (ae_of_all _ fun u ↦ by
          by_cases hu : ‖φ₀ u‖ = 0
          · simp only [Real.norm_eq_abs] at hu
            exact tendsto_const_nhds.congr fun n ↦ by by_cases hn : u ∈ (K n)ᶜ <;> simp [hn, hu]
          · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
            have hnot : u ∉ (K n)ᶜ := by
              simpa only [mem_compl_iff, mem_ofPred_eq, not_not, K] using
                (one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
            simp [hnot])
    exact hconv.congr fun n ↦ integral_indicator (hK_meas n).compl
  rw [hasHausdorffCondII_iff_forall_le]; intro ε hε
  obtain ⟨N, hN⟩ := (htend_tail.eventually (gt_mem_nhds hε)).exists
  refine ⟨K N, hK_meas N, hK_fin N, univ, Filter.univ_mem, fun x _ ↦ ?_⟩
  calc ∫⁻ u in (K N)ᶜ, ‖Φ u x‖ₑ ∂μ ≤ ∫⁻ u in (K N)ᶜ, ‖φ₀ u‖ₑ ∂μ := by
        rw [← lintegral_congr_ae ((hφ_ae.filter_mono ae_restrict_le).mono fun _ hu ↦
          congrArg eNorm hu)]
        exact lintegral_mono fun u ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hφ u x).trans (le_abs_self (φ u)))
    _ ≤ ENNReal.ofReal ε := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hφ₀_int.integrableOn]
        exact ENNReal.ofReal_le_ofReal hN.le

/-- **Dominated majorant implication `(v) ⇒ (iii)`**. -/
theorem HasHausdorffCondV.hasHausdorffCondIII [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    {Φ : Ω → S → 𝕜} (hv : HasHausdorffCondV Φ μ) : HasHausdorffCondIII Φ μ := by
  obtain ⟨φ, hφ_int, hφ⟩ := hv
  have hui' := (unifIntegrable_one_iff_setLIntegral_real
    (fun _ : Unit ↦ hφ_int.aestronglyMeasurable)).mp
    (unifIntegrable_finite le_rfl ENNReal.one_ne_top fun _ ↦ memLp_one_iff_integrable.mpr hφ_int)
  intro ε hε; obtain ⟨δ, hδ, hbound⟩ := hui' (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun E hE ↦ ?_⟩
  obtain ⟨E', hEE', hE'_meas, hμE'⟩ := exists_measurable_superset μ E
  refine (iSup_le (a := ENNReal.ofReal (ε / 2)) fun x ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  calc ∫⁻ u in E, ‖Φ u x‖ₑ ∂μ ≤ ∫⁻ u in E', ‖φ u‖ₑ ∂μ :=
        (lintegral_mono' (μ.restrict_mono_set hEE') le_rfl).trans (lintegral_mono fun u ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hφ u x).trans (le_abs_self (φ u))))
    _ ≤ ENNReal.ofReal (ε / 2) := hbound () E' hE'_meas (hμE'.symm ▸ hE.le)

/-- **Unnumbered remark (`(v) ⇒ (i)–(iii)`)**: existence of an integrable majorant `φ ∈ L¹(μ)`
for `‖Φ u x‖` implies all three conditions `(i)`, `(ii)`, `(iii)` simultaneously. -/
theorem hasHausdorffCond_of_dominated [NormedAddCommGroup 𝕜] {μ : Measure Ω} {Φ : Ω → S → 𝕜}
    (F : Filter S) (hv : HasHausdorffCondV Φ μ) :
    HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ F ∧ HasHausdorffCondIII Φ μ :=
  ⟨hv.hasHausdorffCondI, hv.hasHausdorffCondII F, hv.hasHausdorffCondIII⟩

/-- Regularity under the dominated kernel condition `(v)` and condition `(iv)`. -/
theorem hausdorff_isRegular_of_dominated {S' : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hv : HasHausdorffCondV Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)) :
    IsRegularHausdorff Φ A μ F F' V :=
  hausdorff_isRegular_of_conds hΦ_meas hA hv.hasHausdorffCondIa hv.hasHausdorffCondIb
    (hv.hasHausdorffCondII F) hv.hasHausdorffCondIII hiv

end RemarksOnConditions

section RemarkOnI

section

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω]

/-- **Remark (`\ref{on(i)}`, atomless uniform $L^1$ bound)**: on an atomless finite measure space,
`HasHausdorffCondIII` together with `μ`-measurability of each `Φ · x` automatically implies
`HasHausdorffCondIa` (via Bogachev Proposition 4.5.3). -/
theorem hasHausdorffCondIa_of_isFiniteMeasure_of_isAtomless [NormedAddCommGroup 𝕜] {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {Φ : Ω → S → 𝕜}
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hiii : HasHausdorffCondIII Φ μ) : HasHausdorffCondIa Φ μ := by
  obtain ⟨δ, hδ, hbound⟩ := hiii 1 zero_lt_one
  obtain ⟨C, hC⟩ := integrable_and_integral_norm_le_of_setLIntegral_of_isAtomless
    (f := fun x u ↦ Φ u x) hΦ_meas (ENNReal.ofReal_pos.mpr (half_pos hδ)) (M := 1)
    fun x s _ hμs ↦ by
      simpa using (le_iSup (fun y ↦ ∫⁻ u in s, ‖Φ u y‖ₑ ∂μ) x).trans (hbound s
        (hμs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)))).le
  exact (hasHausdorffCondIa_iff_integrable hΦ_meas).mpr ⟨fun x ↦ (hC x).1, C, fun x ↦ (hC x).2⟩

/-- **Remark (`\ref{on(i)}`, atomless regularity)**: when `μ` is atomless, condition `(i)(a)` can
be omitted from the main regularity theorem. -/
theorem hausdorff_isRegular_of_isAtomless [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace 𝕜 V] [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    [IsAtomless μ] {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)) :
    IsRegularHausdorff Φ A μ F F' V := by
  obtain ⟨K₁, hK₁_meas, hK₁_fin, F₁, hF₁, hK₁_tail⟩ :=
    (hasHausdorffCondII_iff_measurable Φ μ F).mp hii 1 zero_lt_one
  have : IsFiniteMeasure (μ.restrict K₁) := isFiniteMeasure_restrict.mpr hK₁_fin.ne
  have : IsAtomless (μ.restrict K₁) := IsAtomless.restrict hK₁_meas
  have hi_a_K₁ := hasHausdorffCondIa_of_isFiniteMeasure_of_isAtomless
    (fun x ↦ (hΦ_meas x).restrict) ((hasHausdorffCondIII_iff_measurable Φ (μ.restrict K₁)).mpr
      fun ε hε ↦ let ⟨δ, hδ, hbound⟩ := (hasHausdorffCondIII_iff_measurable Φ μ).mp hiii ε hε
        ⟨δ, hδ, fun E hEm hμE ↦ by
          rw [Measure.restrict_apply hEm] at hμE; rw [Measure.restrict_restrict hEm]
          exact hbound (E ∩ K₁) (hEm.inter hK₁_meas) hμE⟩)
  have hΦ_int : ∀ᶠ x in F, Integrable (fun u ↦ Φ u x) μ := by
    filter_upwards [hF₁] with x hx
    exact integrableOn_univ.mp ((union_compl_self K₁) ▸ IntegrableOn.union
      (hi_a_K₁.integrable (fun y ↦ (hΦ_meas y).restrict) x)
      ⟨(hΦ_meas x).restrict, lt_trans ((le_iSup₂ x hx).trans_lt hK₁_tail)
        (by rw [ENNReal.ofReal_one]; exact ENNReal.one_lt_top)⟩)
  exact hausdorff_isRegular_of_eventually_integrable hΦ_meas hΦ_int hi_b hii hiii hA hiv

/-- Finite atomless specialization of `hausdorff_isRegular_of_isAtomless`: both `(i)(a)` and
`(ii)` are automatic and may be omitted. -/
theorem hausdorff_isRegular_of_isFiniteMeasure_of_isAtomless [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ] {F : Filter S} {F' : Filter S'}
    [F.IsCountablyGenerated] (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_b : HasHausdorffCondIb Φ)
    (hiii : HasHausdorffCondIII Φ μ) (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)) :
    IsRegularHausdorff Φ A μ F F' V :=
  hausdorff_isRegular_of_conds hΦ_meas hA
    (hasHausdorffCondIa_of_isFiniteMeasure_of_isAtomless hΦ_meas hiii) hi_b
    (hasHausdorffCondII_of_isFiniteMeasure Φ F) hiii hiv

/-- **Remark (`\ref{on(i)}`, atomless regularity characterization for a fixed nontrivial Banach
space `V`)**: when `μ` is atomless, `IsRegularHausdorff Φ A μ F F' V ↔
Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)` holds without condition `(i)(a)`. -/
theorem isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless_of_nontrivial [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] [Nontrivial V]
    {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω} [IsAtomless μ]
    {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ) :
    IsRegularHausdorff Φ A μ F F' V ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) :=
  ⟨fun hreg ↦ hreg.tendsto_integral_one,
    fun hiv ↦ hausdorff_isRegular_of_isAtomless hΦ_meas hA hi_b hii hiii hiv⟩

end

universe u_k in
/-- **Remark (`\ref{on(i)}`, atomless regularity characterization across all Banach spaces `V`)**:
when `μ` is atomless, `(∀ V, IsRegularHausdorff Φ A μ F F' V) ↔
Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1)` holds without condition `(i)(a)`. -/
theorem isRegularHausdorff_iff_tendsto_integral_one_of_isAtomless {Ω S S' : Type*} {𝕜 : Type u_k}
    [MeasurableSpace Ω] [RCLike 𝕜] {Φ : Ω → S → 𝕜} {A : Ω → S → S'} {μ : Measure Ω}
    [IsAtomless μ] {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hA : AgreesWithFilters A μ F F') (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_k) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularHausdorff Φ A μ F F' V) ↔ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) :=
  ⟨fun h ↦ (h 𝕜).tendsto_integral_one,
    fun hiv V _ _ _ _ ↦ hausdorff_isRegular_of_isAtomless (V := V) hΦ_meas hA hi_b hii hiii hiv⟩

section

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω]

private lemma hausdorffTypeOp_count_id_apply [RCLike 𝕜] (c : ℕ → ℕ → 𝕜) (f : ℕ → 𝕜) (m : ℕ)
    (hsum : Summable fun n ↦ ‖c n m • f n‖) :
    hausdorffTypeOp c (fun k _ ↦ k) Measure.count f m = ∑' n, c n m • f n := by
  have hint : Integrable (fun k ↦ c k m • f k) Measure.count := integrable_count_iff.mpr hsum
  rw [hausdorffTypeOp_nat_eq_discrete c (fun k _ ↦ k) Measure.count f m hint,
    discreteHausdorffTypeOp_apply]
  simp_rw [show ∀ k : ℕ, (Measure.count : Measure ℕ).real {k} = 1 from fun k ↦ by
    simp [Measure.real], one_smul]

private lemma lintegral_count_enorm_eq {E : Type*} [NormedAddCommGroup E] (g : ℕ → E)
    (hg : Summable fun n ↦ ‖g n‖) :
    ∫⁻ n, ‖g n‖ₑ ∂Measure.count = ENNReal.ofReal (∑' n, ‖g n‖) := by
  rw [lintegral_count, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hg]
  exact tsum_congr fun n ↦ (ofReal_norm (g n)).symm

/-- **Remark (`\ref{on(i)}`, discrete necessity via Toeplitz–Schur–Silverman)**: for
`Ω = S = S' = ℕ`, `μ = Measure.count`, `F = F' = atTop`, and `A n _ = n`, if every row `c · m` is
absolutely summable, regularity of `hausdorffTypeOp c A Measure.count` forces `(i)`. -/
theorem condI_of_isRegularHausdorff_count [RCLike 𝕜] {c : ℕ → ℕ → 𝕜}
    (hc_sum : ∀ m : ℕ, Summable fun n ↦ ‖c n m‖)
    (hreg : IsRegularHausdorff c (fun n _ ↦ n) Measure.count atTop atTop 𝕜) :
    HasHausdorffCondI c Measure.count := by
  let M : ℕ → ℕ → 𝕜 := fun m n ↦ c n m
  have hmem_beta (m : ℕ) :
      M m ∈ SequenceSpace.betaDual (Set.range (SequenceSpace.c0ToSeqLM 𝕜)) := by
    rw [SequenceSpace.mem_betaDual_iff]; rintro _ ⟨x, rfl⟩
    exact (SequenceSpace.memL1Seq_def _ |>.mpr
      (((hc_sum m).mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, SequenceSpace.c0ToSeqLM_apply]
        exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm n) (norm_nonneg _))).memCSSeq
  have hM_class : SequenceSpace.MemMatrixClass M
      (Set.range (SequenceSpace.c0ToSeqLM 𝕜)) (Set.range (SequenceSpace.lpToSeqLM 𝕜 ∞)) := by
    rw [SequenceSpace.memMatrixClass_iff]; refine ⟨hmem_beta, ?_⟩; rintro _ ⟨x, rfl⟩
    let f : ℕ → 𝕜 := SequenceSpace.c0ToSeqLM 𝕜 x
    have htf := (isRegularHausdorff_iff _ _ _ _ _ _).mp hreg f
      ⟨‖x‖, fun y ↦ by
        dsimp only [f]; rw [SequenceSpace.c0ToSeqLM_apply]; exact x.norm_coe_le_norm y⟩
      (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable) 0 (by
        rw [show f = ⇑x from funext fun n ↦ SequenceSpace.c0ToSeqLM_apply 𝕜 x n,
          ← Nat.cofinite_eq_atTop]; exact x.tendsto_cofinite)
    rw [show hausdorffTypeOp c (fun n _ ↦ n) Measure.count f = SequenceSpace.matrixTransform M f
      from funext fun m ↦ by
        have hsm : Summable fun n ↦ ‖c n m • f n‖ :=
          ((hc_sum m).mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
            dsimp only [f]; rw [smul_eq_mul, norm_mul, SequenceSpace.c0ToSeqLM_apply]
            exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm n) (norm_nonneg _)
        rw [hausdorffTypeOp_count_id_apply c f m hsm, SequenceSpace.matrixTransform_apply]
        exact (SequenceSpace.seriesLim_eq_tsum_of_summable
          (by simpa only [smul_eq_mul] using hsm.of_norm)).symm] at htf
    rw [SequenceSpace.range_lpToSeqLM_infty]
    exact (SequenceSpace.memConvergentSeq_def _ |>.mpr ⟨0, htf⟩).memLInftySeq
  obtain ⟨B, hB⟩ := SequenceSpace.bddAbove_betaDualNorm_of_memMatrixClass_lp_infty
    (SequenceSpace.isBKSpace_c0 𝕜) hM_class
  refine ⟨(hasHausdorffCondIa_iff_exists c Measure.count).mpr
      ⟨max B 0, le_max_right B 0, fun m ↦ ?_⟩, (hasHausdorffCondIb_iff_exists c).mpr fun n ↦ ?_⟩
  · have hbeta_eq :
        SequenceSpace.betaDualNorm (SequenceSpace.c0ToSeqLM 𝕜) (M m) = ∑' n, ‖c n m‖ := by
      rw [SequenceSpace.betaDualNorm_eq_norm_betaDualCLM (SequenceSpace.isBKSpace_c0 𝕜)
          (hmem_beta m), ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
      refine tsum_congr fun n ↦ congrArg norm ?_
      rw [SequenceSpace.betaDualCLM_apply, show (fun k ↦ M m k * SequenceSpace.c0ToSeqLM 𝕜
          (ZeroAtInftyContinuousMap.single n 1) k) = fun k ↦ M m k * SequenceSpace.unitSeq n k from
        funext fun k ↦ by simp [ZeroAtInftyContinuousMap.single_apply, SequenceSpace.unitSeq_apply]]
      exact SequenceSpace.seriesLim_mul_unitSeq (M m) n
    rw [lintegral_count_enorm_eq (c · m) (hc_sum m)]
    exact ENNReal.ofReal_le_ofReal
      (((hB ⟨m, rfl⟩).trans' (le_of_eq hbeta_eq.symm)).trans (le_max_left B 0))
  · let f : ℕ → 𝕜 := Pi.single n (1 : 𝕜)
    have htf := (isRegularHausdorff_iff _ _ _ _ _ _).mp hreg f
      ⟨1, fun y ↦ by by_cases hy : y = n <;> simp [f, hy]⟩
      (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable) 0 (tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨n + 1, fun k hk ↦ by
          simp [f, Pi.single_eq_of_ne (Nat.ne_of_gt hk)]⟩))
    rw [show hausdorffTypeOp c (fun k _ ↦ k) Measure.count f = fun m ↦ c n m from funext fun m ↦ by
      rw [hausdorffTypeOp_count_id_apply c f m (summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
          simp [f, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk)]),
        tsum_eq_single n (fun k hk ↦ by simp [f, Pi.single_eq_of_ne hk])]; simp [f]] at htf
    obtain ⟨Bn, hBn⟩ := (SequenceSpace.memLInftySeq_def _).mp
      ((SequenceSpace.memConvergentSeq_def _ |>.mpr ⟨0, htf⟩).memLInftySeq)
    exact ⟨Bn, fun m ↦ hBn ⟨m, rfl⟩⟩

/-- **Remark (`\ref{on(i)}`, full Toeplitz–Schur–Silverman necessity on series transforms)**:
for `Ω = S = S' = ℕ` and `μ = Measure.count`, if every row `c · m` lies in `c^β` and the
actual series transform `SequenceSpace.matrixTransform (fun m n ↦ c n m)` preserves limits of
every convergent sequence `f : ℕ → 𝕜`, then every row is absolutely summable, `c` satisfies `(i)`,
every column tends to `0`, and the row sums tend to `1` (without pre-assuming absolute
summability). -/
theorem condI_of_isRegularMatrixTransform [RCLike 𝕜] {c : ℕ → ℕ → 𝕜}
    (hc_beta : ∀ m : ℕ,
      (fun n ↦ c n m) ∈ SequenceSpace.betaDual {x : ℕ → 𝕜 | SequenceSpace.MemConvergentSeq x})
    (hreg : ∀ (f : ℕ → 𝕜) (l : 𝕜), Tendsto f atTop (𝓝 l) →
      Tendsto (SequenceSpace.matrixTransform (fun m n ↦ c n m) f) atTop (𝓝 l)) :
    (∀ m : ℕ, Summable fun n ↦ ‖c n m‖) ∧ HasHausdorffCondI c Measure.count ∧
      (∀ n : ℕ, Tendsto (fun m ↦ c n m) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ ∑' n, c n m) atTop (𝓝 1) := by
  let M : ℕ → ℕ → 𝕜 := fun m n ↦ c n m
  have hM_class : SequenceSpace.MemMatrixClass M
      {x : ℕ → 𝕜 | SequenceSpace.MemConvergentSeq x}
      {x : ℕ → 𝕜 | SequenceSpace.MemConvergentSeq x} := by
    rw [SequenceSpace.memMatrixClass_iff]
    refine ⟨hc_beta, fun x hx ↦ ?_⟩
    obtain ⟨l, hl⟩ := (SequenceSpace.memConvergentSeq_def x).mp hx
    exact (SequenceSpace.memConvergentSeq_def _).mpr ⟨l, hreg x l hl⟩
  obtain ⟨hrow, hcol, _⟩ := (SequenceSpace.memMatrixClass_c_c_iff M).mp hM_class
  obtain ⟨hc_sum, B, hB⟩ := (SequenceSpace.hasBoundedRowL1_def M).mp hrow
  refine ⟨hc_sum, ⟨(hasHausdorffCondIa_iff_exists c Measure.count).mpr
    ⟨max B 0, le_max_right B 0, fun m ↦ ?_⟩, (hasHausdorffCondIb_iff_exists c).mpr fun n ↦ ?_⟩,
    fun n ↦ ?_, ?_⟩
  · rw [lintegral_count_enorm_eq (c · m) (hc_sum m)]
    exact ENNReal.ofReal_le_ofReal ((hB m).trans (le_max_left B 0))
  · obtain ⟨Bn, hBn⟩ := (SequenceSpace.memLInftySeq_def _).mp (hcol n).memLInftySeq
    exact ⟨Bn, fun m ↦ hBn ⟨m, rfl⟩⟩
  · have htend_unit : Tendsto (SequenceSpace.unitSeq n : ℕ → 𝕜) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n + 1, fun k hk ↦
        (SequenceSpace.unitSeq_ne (Nat.ne_of_gt hk)).symm⟩)
    simpa only [M, SequenceSpace.matrixTransform_unitSeq] using
      hreg (SequenceSpace.unitSeq n) 0 htend_unit
  · have hsum_row : SequenceSpace.matrixTransform M (fun _ ↦ (1 : 𝕜)) = fun m ↦ ∑' n, c n m :=
      funext fun m ↦ by
        rw [SequenceSpace.matrixTransform_apply]
        simpa only [M, mul_one] using
          SequenceSpace.seriesLim_eq_tsum_of_summable (hc_sum m).of_norm
    rw [← hsum_row]
    exact hreg (fun _ ↦ (1 : 𝕜)) 1 tendsto_const_nhds

private lemma sum_range_two_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), g n = ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

/-- **Remark (`\ref{on(i)}`, explicit discrete counterexample)**: on `Ω = S = S' = ℕ` with counting
measure `μ = Measure.count`, `F = F' = atTop`, and `A n _ = n`, there exists a finitely-supported
kernel `c` satisfying `(i)(b)`, `(iii)`, and `(iv)` for which `(i)(a)` fails and `hausdorffTypeOp`
is not regular. -/
theorem exists_discrete_not_condIa_not_isRegularHausdorff :
    ∃ c : ℕ → ℕ → ℝ, (∀ m, Summable fun n ↦ ‖c n m‖) ∧
      HasHausdorffCondIb c ∧ HasHausdorffCondIII c Measure.count ∧
      Tendsto (fun m ↦ ∫ n, c n m ∂Measure.count) atTop (𝓝 1) ∧
      ¬ HasHausdorffCondIa c Measure.count ∧
      ¬ IsRegularHausdorff c (fun n _ ↦ n) Measure.count atTop atTop ℝ := by
  let c : ℕ → ℕ → ℝ := fun n m ↦
    if n = 0 then 1 else if 2 ≤ n ∧ n ≤ 2 * m + 1 then (-1 : ℝ) ^ n else 0
  have hc_bdd : ∀ n m, ‖c n m‖ ≤ 1 := fun n m ↦ by simp only [c]; split_ifs <;> norm_num
  have hc_supp : ∀ m n, 2 * (m + 1) ≤ n → c n m = 0 := fun m n hn ↦ by
    simp only [c, ite_eq_right (show n ≠ 0 by omega)]; exact ite_eq_right (by omega)
  have hc_sum : ∀ m, Summable fun n ↦ ‖c n m‖ := fun m ↦
    summable_of_ne_finset_zero (s := Finset.range (2 * (m + 1))) fun n hn ↦ by
      rw [hc_supp m n (by simpa [Finset.mem_range, not_lt] using hn), norm_zero]
  have hc_pair {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) :
      c (2 * k) m = (-1 : ℝ) ^ (2 * k) ∧ c (2 * k + 1) m = (-1 : ℝ) ^ (2 * k + 1) :=
    ⟨by simp only [c, ite_eq_right (show 2 * k ≠ 0 by omega)]; exact ite_eq_left (by omega),
      by simp only [c, ite_eq_right (show 2 * k + 1 ≠ 0 by omega)]; exact ite_eq_left (by omega)⟩
  have hc_int_one : ∀ m, ∫ n, c n m ∂Measure.count = 1 := fun m ↦ by
    rw [integral_countable (integrable_count_iff.mpr (hc_sum m))]
    simp_rw [show ∀ n : ℕ, (Measure.count : Measure ℕ).real {n} = 1 from fun n ↦ by
      simp [Measure.real], one_smul]
    rw [tsum_eq_sum (s := Finset.range (2 * (m + 1))) fun n hn ↦
        hc_supp m n (by simpa [Finset.mem_range, not_lt] using hn), sum_range_two_mul,
      ← Finset.sum_erase_add (s := Finset.range (m + 1)) (a := 0) _ (by simp),
      Finset.sum_eq_zero (fun k hk ↦ by
        obtain ⟨h1, h2⟩ := hc_pair (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.erase_subset _ _ hk)))
        rw [h1, h2, pow_succ]; ring), zero_add, mul_zero,
      show c 0 m = 1 from ite_eq_left rfl, show c 1 m = 0 by simp [c], add_zero]
  have hnot_ia : ¬ HasHausdorffCondIa c Measure.count := fun hia ↦ by
    obtain ⟨M, hM0, hM⟩ := (hasHausdorffCondIa_iff_exists c Measure.count).mp hia
    obtain ⟨m, hm⟩ := exists_nat_gt (max M 1 / 2)
    have hsum_ge : (2 : ℝ) * m ≤ ∑' n, ‖c n m‖ := by
      rw [tsum_eq_sum (s := Finset.range (2 * (m + 1))) fun n hn ↦ by
          rw [hc_supp m n (by simpa [Finset.mem_range, not_lt] using hn), norm_zero],
        sum_range_two_mul]
      have hico : ∑ k ∈ Finset.Ico 1 (m + 1), (‖c (2 * k) m‖ + ‖c (2 * k + 1) m‖) = 2 * m := by
        have hterm : ∀ k ∈ Finset.Ico 1 (m + 1), ‖c (2 * k) m‖ + ‖c (2 * k + 1) m‖ = (2 : ℝ) :=
          fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            obtain ⟨h1, h2⟩ := hc_pair hk.1 (Nat.lt_succ_iff.mp hk.2); rw [h1, h2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
          show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_comm]
      exact hico.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega) fun _ _ _ ↦ by positivity)
    linarith [(ENNReal.ofReal_le_ofReal_iff hM0).mp (lintegral_count_enorm_eq (c · m) (hc_sum m) ▸
      hM m), le_max_left M 1]
  exact ⟨c, hc_sum, (hasHausdorffCondIb_iff_exists c).mpr fun n ↦ ⟨1, fun m ↦ hc_bdd n m⟩,
    hasHausdorffCondIII_of_bdd ⟨1, hc_bdd⟩, tendsto_const_nhds.congr fun m ↦ (hc_int_one m).symm,
    hnot_ia, fun hreg ↦ hnot_ia (condI_of_isRegularHausdorff_count hc_sum hreg).1⟩

end

end RemarkOnI

section RemarkOnAgree

private lemma neBot_comap_val_atTop {P : ℝ → Prop} (hP : ∀ r : ℝ, 1 ≤ r → P r) :
    (Filter.comap (Subtype.val : {x : ℝ // P x} → ℝ) atTop).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨⟨max M 1, hP _ (le_max_right M 1)⟩, hM _ (le_max_left M 1)⟩

private lemma agreesWithFilters_mul_Icc_aux {P₁ P₂ : ℝ → Prop} (hP₁ : ∀ r : ℝ, 1 ≤ r → P₁ r)
    (hP₀ : P₂ 0) (A : Set.Icc (0 : ℝ) 1 → {x : ℝ // P₁ x} → {y : ℝ // P₂ y})
    (hA : ∀ u x, (A u x).1 = u.1 * x.1) (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    AgreesWithFilters A μ (Filter.comap Subtype.val atTop) (Filter.comap Subtype.val atTop) ↔
      μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  let F : Filter {x : ℝ // P₁ x} := Filter.comap Subtype.val atTop
  let F' : Filter {y : ℝ // P₂ y} := Filter.comap Subtype.val atTop
  have : F.NeBot := neBot_comap_val_atTop hP₁
  have hmap (u : Set.Icc (0 : ℝ) 1) : Filter.map (A u) F = F' ↔ u.1 ≠ 0 := by
    constructor
    · intro heq hu0
      rw [show A u = fun _ ↦ ⟨0, hP₀⟩ from funext fun x ↦ Subtype.ext (by simp [hA, hu0]),
        Filter.map_const] at heq
      have hmem : {y : {y : ℝ // P₂ y} | (1 : ℝ) ≤ y.1} ∈ F' :=
        Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun _ hy ↦ hy⟩
      rw [← heq, Filter.mem_pure] at hmem; norm_num at hmem
    · intro hu_ne; have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu_ne)
      refine le_antisymm (Filter.tendsto_comap_iff.mpr <| by
        simpa only [Function.comp_def, hA] using
          (Filter.tendsto_comap : Tendsto Subtype.val F atTop).const_mul_atTop hu_pos) fun s hs ↦ ?_
      rw [Filter.mem_map, Filter.mem_comap] at hs
      obtain ⟨t, ht, hsub⟩ := hs; obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp ht
      refine Filter.mem_comap.mpr
        ⟨Set.Ici (max (u.1 * M) u.1), Filter.Ici_mem_atTop _, fun y hy ↦ ?_⟩
      let x : {x : ℝ // P₁ x} := ⟨y.1 / u.1,
        hP₁ _ ((le_div_iff₀ hu_pos).mpr (by simpa using (le_max_right _ _).trans hy))⟩
      exact (Subtype.ext (by rw [hA, mul_div_cancel₀ y.1 hu_pos.ne']) : A u x = y) ▸ hsub (hM x.1
        ((le_div_iff₀ hu_pos).mpr (by simpa [mul_comm] using (le_max_left _ _).trans hy)))
  rw [agreesWithFilters_iff, ae_iff, show {u : Set.Icc (0 : ℝ) 1 | ¬ Filter.map (A u) F = F'} =
      {⟨0, left_mem_Icc.mpr zero_le_one⟩} from Set.ext fun u ↦ by
    simp only [mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]; exact (hmap u).not.trans not_not]

/-- **Remark (`\ref{on(agree)}`, filter agreement on `[0, 1]`)**: for the multiplicative
dilation family `A u x = u * x` from `(0, ∞)` to `[0, ∞)` with filters `(x → +∞)`, `A` agrees
with the filters under a measure `μ` on `[0, 1]` if and only if `μ {0} = 0`. -/
theorem agreesWithFilters_mul_Icc_zero_one_iff (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    AgreesWithFilters (fun (u : Set.Icc (0 : ℝ) 1) (x : Set.Ioi (0 : ℝ)) ↦
        (⟨u.1 * x.1, mul_nonneg u.2.1 x.2.le⟩ : Set.Ici (0 : ℝ)))
      μ (Filter.comap Subtype.val atTop) (Filter.comap Subtype.val atTop) ↔
      μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 :=
  agreesWithFilters_mul_Icc_aux (fun _ hr ↦ zero_lt_one.trans_le hr) le_rfl _ (fun _ _ ↦ rfl) μ

/-- Single-space filter agreement characterization on `[0, ∞)` for `A u x = u * x` (`u ∈ [0, 1]`).
-/
theorem agreesWithFilter_mul_Icc_zero_one_iff (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    AgreesWithFilter (fun (u : Set.Icc (0 : ℝ) 1) (x : Set.Ici (0 : ℝ)) ↦
        (⟨u.1 * x.1, mul_nonneg u.2.1 x.2⟩ : Set.Ici (0 : ℝ)))
      μ (Filter.comap Subtype.val atTop) ↔ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  rw [agreesWithFilter_eq_agreesWithFilters]
  exact agreesWithFilters_mul_Icc_aux (fun _ hr ↦ zero_le_one.trans hr) le_rfl _ (fun _ _ ↦ rfl) μ

private lemma tendsto_ite_zero_comap (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun y : Set.Ici (0 : ℝ) ↦ if y.1 = 0 then (1 : 𝕜) else 0)
      (Filter.comap Subtype.val atTop) (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun _ h ↦ h⟩] with y hy
    simp [(by linarith [show (1 : ℝ) ≤ y.1 from hy] : y.1 ≠ 0)]

private lemma hasHausdorffCond_const_one_Icc (𝕜 : Type*) {S : Type*} [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] (F : Filter S) :
    let Φ : Set.Icc (0 : ℝ) 1 → S → 𝕜 := fun _ _ ↦ 1
    (∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ) ∧ HasHausdorffCondIa Φ μ ∧
      HasHausdorffCondIb Φ ∧ HasHausdorffCondII Φ μ F ∧ HasHausdorffCondIII Φ μ ∧
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) := by
  intro Φ
  refine ⟨fun _ ↦ aestronglyMeasurable_const, ?_,
    (hasHausdorffCondIb_iff_exists _).mpr fun _ ↦ ⟨1, fun _ ↦ by simp [Φ]⟩,
    hasHausdorffCondII_of_isFiniteMeasure _ F,
    hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp [Φ]⟩,
    by simp only [Φ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
       exact tendsto_const_nhds⟩
  rw [hasHausdorffCondIa_iff]; dsimp only [Φ]
  simp only [eNorm_one, lintegral_const, measure_univ, mul_one]
  exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top

/-- **Remark (`\ref{on(agree)}`, Rogosinski regularity equivalence)**: for any probability measure
`μ` on `[0, 1]`, the continuous Hausdorff operator with kernel `Φ ≡ 1` and dilation `A u x = u * x`
is regular if and only if `A` agrees with the filters `(x → +∞)`, equivalently `μ {0} = 0`. -/
theorem rogosinski_regularity_iff_agreesWithFilters (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    let F : Filter (Set.Ioi (0 : ℝ)) := Filter.comap Subtype.val atTop
    let F' : Filter (Set.Ici (0 : ℝ)) := Filter.comap Subtype.val atTop
    let A : Set.Icc (0 : ℝ) 1 → Set.Ioi (0 : ℝ) → Set.Ici (0 : ℝ) :=
      fun u x ↦ ⟨u.1 * x.1, mul_nonneg u.2.1 x.2.le⟩
    (IsRegularHausdorff (fun _ _ ↦ (1 : 𝕜)) A μ F F' 𝕜 ↔ AgreesWithFilters A μ F F') ∧
      (AgreesWithFilters A μ F F' ↔ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0) := by
  intro F F' A
  refine ⟨⟨fun hreg ↦ ?_, fun hagree ↦ ?_⟩, agreesWithFilters_mul_Icc_zero_one_iff μ⟩
  · rw [agreesWithFilters_mul_Icc_zero_one_iff]; by_contra hne
    let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hpos : 0 < μ.real {z₀} := ENNReal.toReal_pos hne (measure_ne_top μ {z₀})
    let f : Set.Ici (0 : ℝ) → 𝕜 := fun y ↦ if y.1 = 0 then 1 else 0
    have hind (x : Set.Ioi (0 : ℝ)) : (fun u ↦ f (A u x)) =
        ({z₀} : Set (Set.Icc (0 : ℝ) 1)).indicator fun _ ↦ (1 : 𝕜) := by
      ext u; by_cases hu : u = z₀
      · subst hu; rw [Set.indicator_singleton, Pi.single_eq_same]; simp [f, A, z₀]
      · rw [Set.indicator_singleton, Pi.single_eq_of_ne hu]
        simp [f, A, mul_ne_zero (fun h ↦ hu (Subtype.ext h)) x.2.ne']
    have htf := (isRegularHausdorff_iff _ _ _ _ _ _).mp hreg f
      ⟨1, fun y ↦ by by_cases hy : y.1 = 0 <;> simp [f, hy]⟩
      (fun x ↦ (hind x).symm ▸ aestronglyMeasurable_const.indicator (measurableSet_singleton z₀))
      0 (tendsto_ite_zero_comap 𝕜)
    rw [show hausdorffTypeOp (fun _ _ ↦ (1 : 𝕜)) A μ f = fun _ ↦ (μ.real {z₀}) • (1 : 𝕜) from
      funext fun x ↦ by simp_rw [hausdorffTypeOp_apply, one_smul, hind x,
        integral_indicator (measurableSet_singleton z₀), setIntegral_const]] at htf
    have : F.NeBot := neBot_comap_val_atTop fun _ hr ↦ zero_lt_one.trans_le hr
    have hnorm := congrArg norm (tendsto_nhds_unique tendsto_const_nhds htf)
    rw [norm_smul, norm_one, mul_one, norm_zero, Real.norm_of_nonneg measureReal_nonneg] at hnorm
    exact hpos.ne' hnorm
  · let ⟨hm, hia, hib, hii, hiii, hiv⟩ := hasHausdorffCond_const_one_Icc 𝕜 μ F
    exact hausdorff_isRegular_of_conds hm hagree hia hib hii hiii hiv

/-- **Remark (`\ref{on(agree)}`, explicit counterexample without filter agreement)**: on
`Ω = [0, 1]`, `S = S' = [0, ∞)`, `μ = dirac 0`, `Φ ≡ 1`, `A u x = u * x`, and `F = (x → +∞)`,
all hypotheses of the main regularity theorem except `AgreesWithFilter` hold, yet `hausdorffTypeOp`
is not regular. -/
theorem exists_not_agreesWithFilter_not_isRegularHausdorff :
    let Ω := Set.Icc (0 : ℝ) 1; let S := Set.Ici (0 : ℝ)
    let μ : Measure Ω := Measure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let F : Filter S := Filter.comap Subtype.val atTop
    let Φ : Ω → S → ℝ := fun _ _ ↦ 1
    let A : Ω → S → S := fun u x ↦ ⟨u.1 * x.1, mul_nonneg u.2.1 x.2⟩
    (∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ) ∧ F.IsCountablyGenerated ∧
      HasHausdorffCondIa Φ μ ∧ HasHausdorffCondIb Φ ∧ HasHausdorffCondII Φ μ F ∧
      HasHausdorffCondIII Φ μ ∧ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) ∧
      ¬ AgreesWithFilter A μ F ∧ ¬ IsRegularHausdorff Φ A μ F F ℝ := by
  intro Ω S μ F Φ A; let z₀ : Ω := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let ⟨hm, hia, hib, hii, hiii, hiv⟩ := hasHausdorffCond_const_one_Icc ℝ μ F
  refine ⟨hm, inferInstance, hia, hib, hii, hiii, hiv,
    by rw [agreesWithFilter_mul_Icc_zero_one_iff]; simp [μ], fun hreg ↦ ?_⟩
  let f : S → ℝ := fun y ↦ if y.1 = 0 then 1 else 0
  have hf_sm : ∀ x : S, StronglyMeasurable (fun u ↦ f (A u x)) := fun x ↦ StronglyMeasurable.ite
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_subtype_coe.mul_const x.1))
    stronglyMeasurable_const stronglyMeasurable_const
  have htf := (isRegularHausdorff_iff _ _ _ _ _ _).mp hreg f
    ⟨1, fun y ↦ by by_cases hy : y.1 = 0 <;> simp [f, hy]⟩
    (fun x ↦ (hf_sm x).aestronglyMeasurable) 0 (tendsto_ite_zero_comap ℝ)
  rw [show hausdorffTypeOp Φ A μ f = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
    rw [hausdorffTypeOp_apply]; simp only [Φ, smul_eq_mul, one_mul]
    rw [integral_dirac' _ z₀ (hf_sm x)]; simp [f, A, z₀]] at htf
  have : F.NeBot := neBot_comap_val_atTop fun _ hr ↦ zero_le_one.trans hr
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htf)

end RemarkOnAgree

section NontrivialWitnesses

private lemma agreesWithFilter_add_real_atTop :
    AgreesWithFilter (fun u x : ℝ ↦ x + u) volume atTop := by
  rw [agreesWithFilter_iff]
  refine Eventually.of_forall fun u ↦ le_antisymm
    (tendsto_atTop_add_const_right atTop u tendsto_id) fun s hs ↦ ?_
  obtain ⟨M, hM⟩ := mem_atTop_sets.mp (mem_map.mp hs)
  refine mem_atTop_sets.mpr ⟨M + u, fun y hy ↦ ?_⟩
  have hyu : (y - u) + u ∈ s := hM (y - u) (by linarith)
  rwa [sub_add_cancel] at hyu

private lemma tendsto_inv_one_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun x : ℝ ↦ show x ≤ 1 + x ^ 2 by nlinarith [sq_nonneg (x - 1 / 2)])
      tendsto_id)

private lemma norm_one_add_inv_one_add_sq_le (x : ℝ) : ‖1 + (1 + x ^ 2)⁻¹‖ ≤ 2 := by
  have hpos : 0 ≤ 1 + (1 + x ^ 2)⁻¹ := by positivity
  have hinv : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  rw [Real.norm_of_nonneg hpos]
  linarith

private lemma aestronglyMeasurable_mul_indicator_Icc (g : ℝ → ℝ) (x : ℝ) :
    AEStronglyMeasurable
      (fun u ↦ g x * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u) volume :=
  (aestronglyMeasurable_const.indicator measurableSet_Icc).const_mul (g x)

private lemma hasHausdorffCondV_mul_indicator_Icc {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ x : ℝ, ‖g x‖ ≤ C) :
    HasHausdorffCondV
      (fun u x : ℝ ↦ g x * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u) volume := by
  refine ⟨(Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ C),
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc,
    fun u x ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hu, mul_one]
    exact hg x
  · simp [Set.indicator_of_notMem hu]

private lemma integral_mul_indicator_Icc (g : ℝ → ℝ) (x : ℝ) :
    ∫ u, g x * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u ∂volume = g x := by
  rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const,
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    smul_eq_mul, mul_one, mul_one]

/-- Non-degenerate joint-hypothesis witness for the main regularity theorem (`\ref{th:2}`) and
the dominated regularity criterion `(v) ⇒ (i)–(iii)` on the infinite atomless measure space
`(ℝ, volume)` with `S = S' = ℝ`, `F = F' = atTop`, non-constant kernel
`Φ u x = (1 + (1 + x ^ 2)⁻¹) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u`, and
nontrivial shift family `A u x = x + u`. -/
theorem hausdorff_isRegular_nontrivial_witness :
    let Φ : ℝ → ℝ → ℝ := fun u x ↦
      (1 + (1 + x ^ 2)⁻¹) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u
    let A : ℝ → ℝ → ℝ := fun u x ↦ x + u
    (∀ x, AEStronglyMeasurable (fun u ↦ Φ u x) volume) ∧
      AgreesWithFilter A volume atTop ∧
      HasHausdorffCondV Φ volume ∧
      HasHausdorffCondI Φ volume ∧
      HasHausdorffCondII Φ volume atTop ∧
      HasHausdorffCondIII Φ volume ∧
      Tendsto (fun x ↦ ∫ u, Φ u x ∂volume) atTop (𝓝 1) ∧
      IsRegularHausdorff Φ A volume atTop atTop ℝ := by
  intro Φ A
  let g : ℝ → ℝ := fun x ↦ 1 + (1 + x ^ 2)⁻¹
  have hmeas : ∀ x, AEStronglyMeasurable (fun u ↦ Φ u x) volume :=
    aestronglyMeasurable_mul_indicator_Icc g
  have hagree : AgreesWithFilter A volume atTop := agreesWithFilter_add_real_atTop
  have hv : HasHausdorffCondV Φ volume :=
    hasHausdorffCondV_mul_indicator_Icc norm_one_add_inv_one_add_sq_le
  have hi : HasHausdorffCondI Φ volume := hv.hasHausdorffCondI
  have hii : HasHausdorffCondII Φ volume atTop := hv.hasHausdorffCondII atTop
  have hiii : HasHausdorffCondIII Φ volume := hv.hasHausdorffCondIII
  have hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂volume) atTop (𝓝 1) := by
    rw [show (fun x ↦ ∫ u, Φ u x ∂volume) = g from funext fun x ↦ integral_mul_indicator_Icc g x]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_one_add_sq_atTop
    rwa [add_zero] at hlim
  exact ⟨hmeas, hagree, hv, hi, hii, hiii, hiv,
    hausdorff_isRegular_of_conds hmeas
      ((agreesWithFilter_eq_agreesWithFilters A volume atTop).mp hagree)
      hi.1 hi.2 hii hiii hiv⟩

/-- Non-degenerate joint-hypothesis witness for the second-kind regularity characterization
(`\ref{cor:T}`) on `(ℝ, volume)` with `S = ℝ`, `F = atTop`, non-constant bounded function
`a x = (1 / 3 : ℝ) + (1 / 3) * (1 + x ^ 2)⁻¹` tending to `1 / 3`, non-constant kernel
`Φ u x = (2 / 3 : ℝ) * (1 + (1 + x ^ 2)⁻¹) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u`,
and nontrivial shift family `A u x = x + u`. -/
theorem hausdorffSecondKind_nontrivial_witness :
    let a : ℝ → ℝ := fun x ↦ (1 / 3 : ℝ) + (1 / 3) * (1 + x ^ 2)⁻¹
    let Φ : ℝ → ℝ → ℝ := fun u x ↦
      (2 / 3 : ℝ) * (1 + (1 + x ^ 2)⁻¹) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) u
    let A : ℝ → ℝ → ℝ := fun u x ↦ x + u
    (∀ x, AEStronglyMeasurable (fun u ↦ Φ u x) volume) ∧
      AgreesWithFilter A volume atTop ∧
      HasHausdorffCondI Φ volume ∧
      HasHausdorffCondII Φ volume atTop ∧
      HasHausdorffCondIII Φ volume ∧
      (∃ C : ℝ, ∀ x, ‖a x‖ ≤ C) ∧
      Tendsto a atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun x ↦ ∫ u, Φ u x ∂volume) atTop (𝓝 (1 - 1 / 3)) ∧
      IsRegularHausdorffSecondKind a Φ A volume atTop ℝ := by
  intro a Φ A
  let g : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * (1 + (1 + x ^ 2)⁻¹)
  have hmeas : ∀ x, AEStronglyMeasurable (fun u ↦ Φ u x) volume :=
    aestronglyMeasurable_mul_indicator_Icc g
  have hagree : AgreesWithFilter A volume atTop := agreesWithFilter_add_real_atTop
  have hv : HasHausdorffCondV Φ volume := by
    refine hasHausdorffCondV_mul_indicator_Icc (C := 4 / 3) fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_one_add_inv_one_add_sq_le x]
  have hi : HasHausdorffCondI Φ volume := hv.hasHausdorffCondI
  have hii : HasHausdorffCondII Φ volume atTop := hv.hasHausdorffCondII atTop
  have hiii : HasHausdorffCondIII Φ volume := hv.hasHausdorffCondIII
  have ha_bdd : ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C := by
    refine ⟨2 / 3, fun x ↦ ?_⟩
    have hpos : 0 ≤ a x := by dsimp only [a]; positivity
    have hinv : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    rw [Real.norm_of_nonneg hpos]
    dsimp only [a]
    linarith
  have ha_lim : Tendsto a atTop (𝓝 (1 / 3)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
        ((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul tendsto_inv_one_add_sq_atTop)
  have hiv' : Tendsto (fun x ↦ ∫ u, Φ u x ∂volume) atTop (𝓝 (1 - 1 / 3)) := by
    rw [show (fun x ↦ ∫ u, Φ u x ∂volume) = g from funext fun x ↦ integral_mul_indicator_Icc g x]
    have hlim : Tendsto g atTop (𝓝 ((2 / 3 : ℝ) * (1 + 0))) :=
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_one_add_sq_atTop)
    rwa [show (2 / 3 : ℝ) * (1 + 0) = 1 - 1 / 3 by norm_num] at hlim
  exact ⟨hmeas, hagree, hi, hii, hiii, ha_bdd, ha_lim, hiv',
    hausdorffSecondKind_isRegular_of_conds hmeas hagree hi.1 hi.2 hii hiii ha_bdd ha_lim hiv'⟩

end NontrivialWitnesses

end Papers.arxiv_2508_01452
