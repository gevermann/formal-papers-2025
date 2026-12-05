module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Baheri, Marzieh Amiri Shahbazi,
   "Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees",
   arXiv:2502.05565, https://arxiv.org/abs/2502.05565. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05565.Basic
public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.Dependence.Quadrant.Basic
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Conformal Prediction: Coverage Validity and Positive Dependence

This module formalizes finite-sample marginal coverage validity and conservative coverage under
positive dependence from `main.tex` (`arXiv:2502.05565`) under
standard Lean axioms:

- **Single-scale conformal rank bound and marginal coverage (Section 2, Eq. 160; Theorem 1,
  Step 1, lines 241–258)**: `Papers.«arxiv-2502.05565».conformalUpwardRank`,
  `Papers.«arxiv-2502.05565».card_conformalUpwardRank_le`,
  `Papers.«arxiv-2502.05565».measureReal_conformalPValue_le`,
  `Papers.«arxiv-2502.05565».singleScale_coverage_valid`, and
  `Papers.«arxiv-2502.05565».singleScale_coverage_valid_of_exchangeableAt`.
- **Multi-scale marginal coverage validity (Section 4, Theorem 1, lines 208–321)**:
  `Papers.«arxiv-2502.05565».measureReal_multiScale_miscoverage_le`,
  `Papers.«arxiv-2502.05565».multiScale_coverage_valid`, and
  `Papers.«arxiv-2502.05565».multiScale_coverage_valid_of_exchangeableAt`.
- **Conservative coverage under positive dependence (Section 4, Theorem 4, lines 570–725)**:
  `Papers.«arxiv-2502.05565».depMiscoverageBound`,
  `Papers.«arxiv-2502.05565».prod_one_sub_ge_one_sub_sum`,
  `Papers.«arxiv-2502.05565».prod_one_sub_gt_one_sub_sum`,
  `Papers.«arxiv-2502.05565».prod_measureReal_Ioi_le_of_isAssociated`,
  `Papers.«arxiv-2502.05565».multiScale_conservative_coverage_of_isAssociated`,
  `Papers.«arxiv-2502.05565».multiScale_conservative_coverage_of_isPosQuadrantDepFun`, and
  `Papers.«arxiv-2502.05565».exists_strict_conservative_coverage`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2502_05565

section SingleScaleValidity

private lemma probReal_compl_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measureReal_def, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma measureReal_preimage_compl_eq_one_sub {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → α}
    (hZ : AEMeasurable Z μ) {E : Set α} (hE : MeasurableSet E) :
    μ.real (Z ⁻¹' Eᶜ) = 1 - μ.real (Z ⁻¹' E) := by
  have h1 : Z ⁻¹' Eᶜ =ᵐ[μ] (hZ.mk Z) ⁻¹' Eᶜ := by
    filter_upwards [hZ.ae_eq_mk] with ω hω
    simp [hω]
  have h2 : Z ⁻¹' E =ᵐ[μ] (hZ.mk Z) ⁻¹' E := by
    filter_upwards [hZ.ae_eq_mk] with ω hω
    simp [hω]
  have hpre : (hZ.mk Z) ⁻¹' Eᶜ = ((hZ.mk Z) ⁻¹' E)ᶜ := rfl
  rw [measureReal_congr h1, measureReal_congr h2, hpre,
    probReal_compl_set (hE.preimage hZ.measurable_mk)]

private lemma measurableSet_multiScale_cov_event {ι 𝒳 𝒴 : Type*} [Finite ι]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {A : ι → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : ι, Measurable (Function.uncurry (A k))) (α : ι → ℝ) :
    MeasurableSet {z : Fin (n + 1) → 𝒳 × 𝒴 | ∀ k : ι,
      α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
        (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2} := by
  have hE_eq : {z : Fin (n + 1) → 𝒳 × 𝒴 | ∀ k : ι,
      α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
        (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2} =
      ⋂ k : ι, {z : Fin (n + 1) → 𝒳 × 𝒴 |
        α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
          (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2} := by
    ext z
    simp
  rw [hE_eq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_lt (measurable_const (a := α k)) (measurable_conformalPValue_realized (hA k))

private lemma preimage_multiScale_cov_event {ι 𝒳 𝒴 Ω : Type*} {n : ℕ}
    (Z : Ω → Fin (n + 1) → 𝒳 × 𝒴) (A : ι → 𝒳 → 𝒴 → ℝ) (α : ι → ℝ) :
    Z ⁻¹' {z : Fin (n + 1) → 𝒳 × 𝒴 | ∀ k : ι,
      α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
        (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2} =
      {ω | (Z ω (Fin.last n)).2 ∈ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} := by
  ext ω
  simp [mem_multiScalePredSet_iff, mem_scalePredSet_iff, multiScalePValue_def]

private lemma preimage_compl_multiScale_cov_event {ι 𝒳 𝒴 Ω : Type*} {n : ℕ}
    (Z : Ω → Fin (n + 1) → 𝒳 × 𝒴) (A : ι → 𝒳 → 𝒴 → ℝ) (α : ι → ℝ) :
    Z ⁻¹' {z : Fin (n + 1) → 𝒳 × 𝒴 | ∀ k : ι,
      α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
        (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2}ᶜ =
      {ω | (Z ω (Fin.last n)).2 ∉ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} := by
  ext ω
  simp [mem_multiScalePredSet_iff, mem_scalePredSet_iff, multiScalePValue_def]

/-- Upward rank of coordinate `r` among a tuple `s : Fin (n + 1) → ℝ`: the number of indices
`j : Fin (n + 1)` with `s r ≤ s j`. -/
noncomputable def conformalUpwardRank {n : ℕ} (s : Fin (n + 1) → ℝ) (r : Fin (n + 1)) : ℕ :=
  (@Finset.filter _ (fun j : Fin (n + 1) ↦ s r ≤ s j) (fun _ ↦ Classical.propDecidable _)
    Finset.univ).card

/-- Definitional unfolding of `conformalUpwardRank`. -/
theorem conformalUpwardRank_def {n : ℕ} (s : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    conformalUpwardRank s r =
      (@Finset.filter _ (fun j : Fin (n + 1) ↦ s r ≤ s j) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).card :=
  rfl

/-- Every coordinate has upward rank at least `1`. -/
theorem one_le_conformalUpwardRank {n : ℕ} (s : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    1 ≤ conformalUpwardRank s r := by
  rw [conformalUpwardRank_def]
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩⟩

/-- Deterministic conformal rank-cardinality bound: for any score vector `s : Fin (n + 1) → ℝ`
and threshold `t ≥ 0`, at most `t` indices `r : Fin (n + 1)` satisfy
`(conformalUpwardRank s r : ℝ) ≤ t`. -/
theorem card_conformalUpwardRank_le {n : ℕ} (s : Fin (n + 1) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((@Finset.filter _ (fun r : Fin (n + 1) ↦ (conformalUpwardRank s r : ℝ) ≤ t)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) ≤ t := by
  classical
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun r : Fin (n + 1) ↦ (conformalUpwardRank s r : ℝ) ≤ t
  change (S.card : ℝ) ≤ t
  by_cases hS : S.Nonempty
  · obtain ⟨r₀, hr₀, hr₀_min⟩ := Finset.exists_min_image S s hS
    have hr₀_le : (conformalUpwardRank s r₀ : ℝ) ≤ t := (Finset.mem_filter.mp hr₀).2
    have hsub : S ⊆ Finset.univ.filter fun j : Fin (n + 1) ↦ s r₀ ≤ s j := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr₀_min r hr⟩
    have hcard_le : (S.card : ℝ) ≤ (conformalUpwardRank s r₀ : ℝ) := by
      rw [conformalUpwardRank_def]
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_le.trans hr₀_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa using ht

/-- Permuting `s` by swapping `r` and `Fin.last n` sends the upward rank at `Fin.last n` to the
upward rank of `s` at `r`. -/
theorem conformalUpwardRank_comp_swap_last {n : ℕ} (s : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    conformalUpwardRank (fun j ↦ s (Equiv.swap r (Fin.last n) j)) (Fin.last n) =
      conformalUpwardRank s r := by
  classical
  simp only [conformalUpwardRank_def, Equiv.swap_apply_right]
  refine Finset.card_bij (fun j _ ↦ Equiv.swap r (Fin.last n) j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact (Equiv.swap r (Fin.last n)).injective h
  · intro j' hj'
    refine ⟨Equiv.swap r (Fin.last n) j', ?_, Equiv.swap_apply_self r (Fin.last n) j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.swap_apply_self] at hj' ⊢
    exact hj'

/-- Representation of the realized conformal $p$-value at `(Z (Fin.last n)).2` as the normalized
upward rank at `Fin.last n`. -/
theorem conformalPValue_eq_conformalUpwardRank_div {𝒳 𝒴 : Type*} {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (Z : Fin (n + 1) → 𝒳 × 𝒴) :
    conformalPValue A (fun i : Fin n ↦ (Z i.castSucc).1) (fun i : Fin n ↦ (Z i.castSucc).2)
      (Z (Fin.last n)).1 (Z (Fin.last n)).2 =
      (conformalUpwardRank (fun j ↦ A (Z j).1 (Z j).2) (Fin.last n) : ℝ) / (n + 1 : ℝ) := by
  classical
  rw [conformalPValue_eq_card_div, conformalUpwardRank_def]
  congr 1
  let T₀ : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦
      A (Z (Fin.last n)).1 (Z (Fin.last n)).2 ≤ A (Z i.castSucc).1 (Z i.castSucc).2
  let T : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦
      A (Z (Fin.last n)).1 (Z (Fin.last n)).2 ≤ A (Z j).1 (Z j).2
  have hT_eq : T = insert (Fin.last n) (T₀.map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [T]
    · simp [T, T₀, Fin.castSucc_ne_last]
  have hnot_mem : Fin.last n ∉ T₀.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  have hcard : T.card = T₀.card + 1 := by
    rw [hT_eq, Finset.card_insert_of_notMem hnot_mem, Finset.card_map]
  exact_mod_cast hcard.symm

/-- Swapping coordinate `r` into the test slot `Fin.last n` expresses the realized conformal
$p$-value as `(conformalUpwardRank (fun j ↦ A (Z j).1 (Z j).2) r : ℝ) / (n + 1 : ℝ)`. -/
theorem conformalPValue_comp_swap_last {𝒳 𝒴 : Type*} {n : ℕ} (A : 𝒳 → 𝒴 → ℝ)
    (Z : Fin (n + 1) → 𝒳 × 𝒴) (r : Fin (n + 1)) :
    conformalPValue A
      (fun i : Fin n ↦ (Z (Equiv.swap r (Fin.last n) i.castSucc)).1)
      (fun i : Fin n ↦ (Z (Equiv.swap r (Fin.last n) i.castSucc)).2)
      (Z (Equiv.swap r (Fin.last n) (Fin.last n))).1
      (Z (Equiv.swap r (Fin.last n) (Fin.last n))).2 =
      (conformalUpwardRank (fun j ↦ A (Z j).1 (Z j).2) r : ℝ) / (n + 1 : ℝ) := by
  rw [conformalPValue_eq_conformalUpwardRank_div A (fun j ↦ Z (Equiv.swap r (Fin.last n) j)),
    conformalUpwardRank_comp_swap_last (fun j ↦ A (Z j).1 (Z j).2) r]

/-- **Sub-uniformity of conformal $p$-values under exchangeability**: if
`Z : Ω → Fin (n + 1) → 𝒳 × 𝒴` is exchangeable and `AEMeasurable` under a probability measure `μ`
and `A` is jointly measurable, then for every `α ≥ 0`,
`μ.real {ω | conformalPValue A ... ≤ α} ≤ α`. -/
theorem measureReal_conformalPValue_le {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : ProbabilityTheory.IsExchangeable Z μ)
    (hZ_meas : AEMeasurable Z μ) {A : 𝒳 → 𝒴 → ℝ} (hA : Measurable (Function.uncurry A))
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | conformalPValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
      (fun i : Fin n ↦ (Z ω i.castSucc).2) (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 ≤ α} ≤
      α := by
  classical
  let E : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
    {z | conformalPValue A (fun i : Fin n ↦ (z i.castSucc).1) (fun i : Fin n ↦ (z i.castSucc).2)
      (z (Fin.last n)).1 (z (Fin.last n)).2 ≤ α}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_conformalPValue_realized hA) measurable_const
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun r ↦ Equiv.swap r (Fin.last n)
  let T : Fin (n + 1) → Set Ω := fun r ↦ {ω | (fun j ↦ hZ_meas.mk Z ω (σ r j)) ∈ E}
  have hT_meas (r : Fin (n + 1)) : MeasurableSet (T r) :=
    hE.preimage (ProbabilityTheory.measurable_comp_perm hZ_meas.measurable_mk (σ r))
  have hT_ae (r : Fin (n + 1)) :
      T r =ᵐ[μ] {ω | (fun j ↦ Z ω (σ r j)) ∈ E} := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    simp [T, hω]
  have hT_real (r : Fin (n + 1)) : μ.real (T r) = μ.real {ω | Z ω ∈ E} := by
    rw [measureReal_congr (hT_ae r)]
    exact hZ.measureReal_preimage_comp_perm hZ_meas (σ r) hE
  let f : Ω → ℝ := fun ω ↦
    ((Finset.univ.filter fun r : Fin (n + 1) ↦
      (conformalUpwardRank (fun j ↦ A (Z ω j).1 (Z ω j).2) r : ℝ) ≤ α * (n + 1 : ℝ)).card : ℝ)
  have hf_le (ω : Ω) : f ω ≤ α * (n + 1 : ℝ) :=
    card_conformalUpwardRank_le (fun j ↦ A (Z ω j).1 (Z ω j).2) (by positivity)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hf_sum_Z (ω : Ω) :
      f ω = ∑ r : Fin (n + 1), ({ω' | (fun j ↦ Z ω' (σ r j)) ∈ E}.indicator (1 : Ω → ℝ) ω) := by
    have hind (r : Fin (n + 1)) :
        ({ω' | (fun j ↦ Z ω' (σ r j)) ∈ E}.indicator (1 : Ω → ℝ) ω) =
          if (fun j ↦ Z ω (σ r j)) ∈ E then (1 : ℝ) else 0 := by
      by_cases hr : (fun j ↦ Z ω (σ r j)) ∈ E <;> simp [hr]
    simp_rw [hind]
    rw [Finset.sum_boole]
    simp only [f]
    congr 1
    refine Finset.card_bij (fun r _ ↦ r) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E, σ,
        conformalPValue_comp_swap_last A (Z ω) r, div_le_iff₀ hn_pos] at hr ⊢
      exact hr
    · intro r hr
      refine ⟨r, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E, σ,
        conformalPValue_comp_swap_last A (Z ω) r, div_le_iff₀ hn_pos] at hr ⊢
      exact hr
  have hf_ae :
      f =ᵐ[μ] fun ω ↦ ∑ r : Fin (n + 1), (T r).indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    rw [hf_sum_Z ω]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : (fun j ↦ hZ_meas.mk Z ω (σ r j)) ∈ E
    · have hr' : (fun j ↦ Z ω (σ r j)) ∈ E := by simpa [hω] using hr
      simp [T, hr, hr']
    · have hr' : (fun j ↦ Z ω (σ r j)) ∉ E := by simpa [hω] using hr
      simp [T, hr, hr']
  have h_ind_int (r : Fin (n + 1)) : Integrable ((T r).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hT_meas r)
  have hf_int : Integrable f μ :=
    (integrable_finsetSum _ fun r _ ↦ h_ind_int r).congr hf_ae.symm
  have h_int_eq : ∫ ω, f ω ∂μ = (n + 1 : ℝ) * μ.real {ω | Z ω ∈ E} := by
    rw [integral_congr_ae hf_ae, integral_finsetSum _ fun r _ ↦ h_ind_int r]
    simp_rw [integral_indicator_one (hT_meas _), hT_real, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h_int_le : ∫ ω, f ω ∂μ ≤ α * (n + 1 : ℝ) :=
    (integral_mono hf_int (integrable_const (α * (n + 1 : ℝ))) hf_le).trans_eq (by simp)
  rw [h_int_eq, mul_comm] at h_int_le
  exact (le_div_iff₀ hn_pos).mpr h_int_le |>.trans_eq (mul_div_cancel_right₀ α hn_pos.ne')

/-- **Single-scale conformal coverage validity**: under exchangeability of
`Z : Ω → Fin (n + 1) → 𝒳 × 𝒴` and joint measurability of `A`, for any `0 < α < 1`,
`1 - α ≤ μ.real {ω | (Z ω (Fin.last n)).2 ∈ conformalPredSet A ...}`. -/
theorem singleScale_coverage_valid {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : ProbabilityTheory.IsExchangeable Z μ)
    (hZ_meas : AEMeasurable Z μ) {A : 𝒳 → 𝒴 → ℝ} (hA : Measurable (Function.uncurry A))
    {α : ℝ} (hα_pos : 0 < α) (_hα_lt : α < 1) :
    1 - α ≤ μ.real {ω | (Z ω (Fin.last n)).2 ∈ conformalPredSet A
      (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
      (Z ω (Fin.last n)).1} := by
  let E : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
    {z | α < conformalPValue A (fun i : Fin n ↦ (z i.castSucc).1)
      (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const (a := α)) (measurable_conformalPValue_realized hA)
  have hcov_eq :
      {ω | (Z ω (Fin.last n)).2 ∈ conformalPredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} = Z ⁻¹' E := by
    ext ω
    simp [E, mem_conformalPredSet_iff]
  have hmiscov_eq :
      Z ⁻¹' Eᶜ = {ω | conformalPValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
        (fun i : Fin n ↦ (Z ω i.castSucc).2) (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 ≤ α} := by
    ext ω
    simp [E]
  have hle : μ.real (Z ⁻¹' Eᶜ) ≤ α := by
    rw [hmiscov_eq]
    exact measureReal_conformalPValue_le hZ hZ_meas hA hα_pos.le
  rw [measureReal_preimage_compl_eq_one_sub hZ_meas hE] at hle
  rw [hcov_eq]
  linarith

/-- Bridge from finite-prefix process exchangeability `TauCeti.Probability.ExchangeableAt μ Z m`
to coordinate-vector exchangeability `ProbabilityTheory.IsExchangeable` on `Fin m`. -/
theorem isExchangeable_fin_of_exchangeableAt {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {Z : ℕ → Ω → 𝒳 × 𝒴} (hZ : TauCeti.Probability.ExchangeableAt μ Z m) :
    ProbabilityTheory.IsExchangeable (fun ω (i : Fin m) ↦ Z i.val ω) μ := by
  rw [ProbabilityTheory.isExchangeable_iff]
  intro σ
  simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using
    hZ.permute σ

/-- **Single-scale conformal coverage validity from `TauCeti.Probability.ExchangeableAt`**. -/
theorem singleScale_coverage_valid_of_exchangeableAt {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : ℕ → Ω → 𝒳 × 𝒴} (hZ : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z i.val) μ)
    {A : 𝒳 → 𝒴 → ℝ} (hA : Measurable (Function.uncurry A))
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    1 - α ≤ μ.real {ω | (Z n ω).2 ∈ conformalPredSet A
      (fun i : Fin n ↦ (Z i.val ω).1) (fun i : Fin n ↦ (Z i.val ω).2) α (Z n ω).1} :=
  singleScale_coverage_valid (isExchangeable_fin_of_exchangeableAt hZ)
    (AEMeasurable.of_eval hZ_meas) hA hα_pos hα_lt

end SingleScaleValidity

section MultiScaleValidity

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ k ∈ s, f k) ≤ ∑ k ∈ s, μ.real (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (f a) (⋃ k ∈ s, f k)).trans
      (add_le_add_right ih (μ.real (f a)))

/-- **Theorem 1, miscoverage bound (`arXiv:2502.05565`)**: under exchangeability of
`Z : Ω → Fin (n + 1) → 𝒳 × 𝒴` and a valid miscoverage split `IsValidMiscoverageSplit α α_tot`,
the multi-scale miscoverage probability is at most `α_tot`. -/
theorem measureReal_multiScale_miscoverage_le {ι 𝒳 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : ProbabilityTheory.IsExchangeable Z μ) (hZ_meas : AEMeasurable Z μ)
    {A : ι → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : ι, Measurable (Function.uncurry (A k)))
    {α : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    μ.real {ω | (Z ω (Fin.last n)).2 ∉ multiScalePredSet A
      (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
      (Z ω (Fin.last n)).1} ≤ α_tot := by
  let E_k : ι → Set Ω := fun k ↦
    {ω | conformalPValue (A k) (fun i : Fin n ↦ (Z ω i.castSucc).1)
      (fun i : Fin n ↦ (Z ω i.castSucc).2) (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 ≤ α k}
  have h_eq :
      {ω | (Z ω (Fin.last n)).2 ∉ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} =
        ⋃ k ∈ (Finset.univ : Finset ι), E_k k := by
    ext ω
    simp [E_k, mem_multiScalePredSet_iff, mem_scalePredSet_iff, multiScalePValue_def]
  rw [h_eq]
  refine (measureReal_biUnion_finset_le Finset.univ E_k).trans ?_
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), μ.real (E_k k) ≤ α k := fun k _ ↦
    measureReal_conformalPValue_le hZ hZ_meas (hA k) (le_of_lt (hsplit.2.2.1 k))
  exact (Finset.sum_le_sum hterm).trans_eq hsplit.2.2.2

/-- **Theorem 1 (`arXiv:2502.05565`, Coverage Validity of Multi-Scale Prediction Set)**: under
exchangeability of `Z : Ω → Fin (n + 1) → 𝒳 × 𝒴`, joint measurability of each scale conformity
score `A k`, and `IsValidMiscoverageSplit α α_tot`, the multi-scale prediction set achieves
marginal coverage at least `1 - α_tot`. -/
theorem multiScale_coverage_valid {ι 𝒳 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : ProbabilityTheory.IsExchangeable Z μ) (hZ_meas : AEMeasurable Z μ)
    {A : ι → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : ι, Measurable (Function.uncurry (A k)))
    {α : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    1 - α_tot ≤ μ.real {ω | (Z ω (Fin.last n)).2 ∈ multiScalePredSet A
      (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
      (Z ω (Fin.last n)).1} := by
  let E : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
    {z | ∀ k : ι, α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
      (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2}
  have hE : MeasurableSet E := measurableSet_multiScale_cov_event hA α
  have hcov_eq := (preimage_multiScale_cov_event Z A α).symm
  have hmiscov_eq := preimage_compl_multiScale_cov_event Z A α
  have hle : μ.real (Z ⁻¹' Eᶜ) ≤ α_tot := by
    rw [hmiscov_eq]
    exact measureReal_multiScale_miscoverage_le hZ hZ_meas hA hsplit
  rw [measureReal_preimage_compl_eq_one_sub hZ_meas hE] at hle
  rw [hcov_eq]
  linarith

/-- **Theorem 1 (`arXiv:2502.05565`) from `TauCeti.Probability.ExchangeableAt`**. -/
theorem multiScale_coverage_valid_of_exchangeableAt {ι 𝒳 𝒴 Ω : Type*} [Fintype ι]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : ℕ → Ω → 𝒳 × 𝒴}
    (hZ : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z i.val) μ)
    {A : ι → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : ι, Measurable (Function.uncurry (A k)))
    {α : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    1 - α_tot ≤ μ.real {ω | (Z n ω).2 ∈ multiScalePredSet A
      (fun i : Fin n ↦ (Z i.val ω).1) (fun i : Fin n ↦ (Z i.val ω).2) α (Z n ω).1} :=
  multiScale_coverage_valid (isExchangeable_fin_of_exchangeableAt hZ)
    (AEMeasurable.of_eval hZ_meas) hA hsplit

end MultiScaleValidity

section ConservativeCoverageUnderPositiveDependence

/-- Dependence-improved miscoverage upper bound
$$\alpha_{\mathrm{dep}} = 1 - \prod_{k \in \iota} (1 - \alpha_k).$$ -/
def depMiscoverageBound {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  1 - ∏ k : ι, (1 - α k)

/-- Definitional unfolding of `depMiscoverageBound`. -/
theorem depMiscoverageBound_def {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    depMiscoverageBound α = 1 - ∏ k : ι, (1 - α k) :=
  rfl

/-- **Weierstrass / Bernoulli product inequality**: for `0 ≤ α k ≤ 1` on `s`,
`1 - ∑ k ∈ s, α k ≤ ∏ k ∈ s, (1 - α k)`. -/
theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (hα : ∀ k ∈ s, 0 ≤ α k ∧ α k ≤ 1) :
    1 - ∑ k ∈ s, α k ≤ ∏ k ∈ s, (1 - α k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have ha0 : 0 ≤ α a := (hα a ha_mem).1
    have ha1 : α a ≤ 1 := (hα a ha_mem).2
    have hs_sub : ∀ k ∈ s, 0 ≤ α k ∧ α k ≤ 1 := fun k hk ↦
      hα k (Finset.mem_insert_of_mem hk)
    have hsum_nonneg : 0 ≤ ∑ k ∈ s, α k := Finset.sum_nonneg fun k hk ↦ (hs_sub k hk).1
    have hprod_ge := ih hs_sub
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- **Strict Weierstrass / Bernoulli product inequality**: when `2 ≤ s.card` and `0 < α k ≤ 1` for
all `k ∈ s`, `1 - ∑ k ∈ s, α k < ∏ k ∈ s, (1 - α k)`. -/
theorem prod_one_sub_gt_one_sub_sum {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (hs : 2 ≤ s.card) (hα : ∀ k ∈ s, 0 < α k ∧ α k ≤ 1) :
    1 - ∑ k ∈ s, α k < ∏ k ∈ s, (1 - α k) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have ha0 : 0 < α a := (hα a ha).1
  have ha1 : α a ≤ 1 := (hα a ha).2
  have herase_card : 1 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have herase_mem : ∀ k ∈ s.erase a, 0 < α k ∧ α k ≤ 1 := fun k hk ↦
    hα k (Finset.mem_of_mem_erase hk)
  have hsum_pos : 0 < ∑ k ∈ s.erase a, α k :=
    Finset.sum_pos (fun k hk ↦ (herase_mem k hk).1) ⟨b, hb⟩
  have hprod_ge := prod_one_sub_ge_one_sub_sum (s.erase a) α fun k hk ↦
    ⟨le_of_lt (herase_mem k hk).1, (herase_mem k hk).2⟩
  have hnot_mem : a ∉ s.erase a := Finset.notMem_erase a s
  rw [← Finset.insert_erase ha, Finset.sum_insert hnot_mem, Finset.prod_insert hnot_mem]
  have hprod_nonneg : 0 ≤ 1 - α a := sub_nonneg.mpr ha1
  have hmul : (1 - α a) * (1 - ∑ k ∈ s.erase a, α k) ≤
      (1 - α a) * ∏ k ∈ s.erase a, (1 - α k) :=
    mul_le_mul_of_nonneg_left hprod_ge hprod_nonneg
  have hcross : 0 < α a * ∑ k ∈ s.erase a, α k := mul_pos ha0 hsum_pos
  linarith

/-- Under any valid miscoverage split, `depMiscoverageBound α ≤ α_tot`. -/
theorem depMiscoverageBound_le {ι : Type*} [Fintype ι] {α : ι → ℝ} {α_tot : ℝ}
    (hsplit : IsValidMiscoverageSplit α α_tot) :
    depMiscoverageBound α ≤ α_tot := by
  rw [depMiscoverageBound_def]
  have h := prod_one_sub_ge_one_sub_sum Finset.univ α fun k _ ↦
    ⟨le_of_lt (hsplit.2.2.1 k), le_of_lt (hsplit.lt_one k)⟩
  linarith [hsplit.2.2.2]

/-- When there are at least two scales (`2 ≤ Fintype.card ι`) and `IsValidMiscoverageSplit α α_tot`,
`depMiscoverageBound α < α_tot` strictly. -/
theorem depMiscoverageBound_lt {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {α : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    depMiscoverageBound α < α_tot := by
  rw [depMiscoverageBound_def]
  have h := prod_one_sub_gt_one_sub_sum Finset.univ α hcard fun k _ ↦
    ⟨hsplit.2.2.1 k, le_of_lt (hsplit.lt_one k)⟩
  linarith [hsplit.2.2.2]

/-- **Positive-association joint upper-orthant bound**: if `P : Ω → ι → ℝ` is positively
associated under a probability measure `μ` and coordinatewise measurable, then
`∏ k : ι, μ.real {ω | α k < P ω k} ≤ μ.real {ω | ∀ k : ι, α k < P ω k}`. -/
theorem prod_measureReal_Ioi_le_of_isAssociated {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → ι → ℝ} (hP_assoc : ProbabilityTheory.IsAssociated P μ)
    (hP_meas : ∀ k : ι, Measurable (fun ω ↦ P ω k)) (α : ι → ℝ) :
    ∏ k : ι, μ.real {ω | α k < P ω k} ≤ μ.real {ω | ∀ k : ι, α k < P ω k} := by
  classical
  have hP_all : Measurable P := Measurable.of_eval hP_meas
  suffices h : ∀ s : Finset ι,
      ∏ k ∈ s, μ.real {ω | α k < P ω k} ≤ μ.real {ω | ∀ k ∈ s, α k < P ω k} by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    let Uj : Set (ι → ℝ) := {u | α j < u j}
    let Us : Set (ι → ℝ) := {u | ∀ k ∈ s, α k < u k}
    have hUj_meas : MeasurableSet Uj := measurableSet_lt measurable_const (measurable_pi_apply j)
    have hUs_eq : Us = ⋂ k ∈ s, {u : ι → ℝ | α k < u k} := by
      ext u
      simp [Us]
    have hUs_meas : MeasurableSet Us := by
      rw [hUs_eq]
      exact Finset.measurableSet_biInter s fun k _ ↦
        measurableSet_lt measurable_const (measurable_pi_apply k)
    let f : (ι → ℝ) → ℝ := Uj.indicator (1 : (ι → ℝ) → ℝ)
    let g : (ι → ℝ) → ℝ := Us.indicator (1 : (ι → ℝ) → ℝ)
    have hf_mono : Monotone f := by
      intro u v huv
      simp only [f, Uj, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs with hu hv hv
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le hu (huv j)) hv
      · exact zero_le_one
      · exact le_rfl
    have hg_mono : Monotone g := by
      intro u v huv
      simp only [g, Us, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs with hu hv hv
      · exact le_rfl
      · exact absurd (fun k hk ↦ lt_of_lt_of_le (hu k hk) (huv k)) hv
      · exact zero_le_one
      · exact le_rfl
    have hf_meas : Measurable f := measurable_const.indicator hUj_meas
    have hg_meas : Measurable g := measurable_const.indicator hUs_meas
    have hfP_Lp : MemLp (f ∘ P) 2 μ := by
      refine MemLp.of_bound (hf_meas.comp hP_all).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, f, Uj, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> norm_num
    have hgP_Lp : MemLp (g ∘ P) 2 μ := by
      refine MemLp.of_bound (hg_meas.comp hP_all).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, g, Us, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> norm_num
    have hcov : 0 ≤ cov[f ∘ P, g ∘ P; μ] :=
      hP_assoc.covariance_comp_nonneg hf_mono hg_mono hf_meas hg_meas hfP_Lp hgP_Lp
    rw [ProbabilityTheory.covariance_eq_sub hfP_Lp hgP_Lp] at hcov
    have hfP_eq : f ∘ P = ({ω | α j < P ω j}).indicator (1 : Ω → ℝ) := by
      ext ω
      simp only [Function.comp_apply, f, Uj, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    have hgP_eq : g ∘ P = ({ω | ∀ k ∈ s, α k < P ω k}).indicator (1 : Ω → ℝ) := by
      ext ω
      simp only [Function.comp_apply, g, Us, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    have hfgP_eq : (f ∘ P) * (g ∘ P) =
        ({ω | ∀ k ∈ insert j s, α k < P ω k}).indicator (1 : Ω → ℝ) := by
      ext ω
      simp only [Pi.mul_apply, hfP_eq, hgP_eq, Finset.forall_mem_insert, Set.indicator_apply,
        Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp_all
    have hset_fg : {ω | ∀ k ∈ insert j s, α k < P ω k} = P ⁻¹' (Uj ∩ Us) := by
      ext ω
      simp [Uj, Us]
    have h_int_f : μ[f ∘ P] = μ.real {ω | α j < P ω j} := by
      rw [hfP_eq]
      exact integral_indicator_one (hUj_meas.preimage hP_all)
    have h_int_g : μ[g ∘ P] = μ.real {ω | ∀ k ∈ s, α k < P ω k} := by
      rw [hgP_eq]
      exact integral_indicator_one (hUs_meas.preimage hP_all)
    have h_int_fg : μ[(f ∘ P) * (g ∘ P)] = μ.real {ω | ∀ k ∈ insert j s, α k < P ω k} := by
      rw [hfgP_eq, hset_fg]
      exact integral_indicator_one ((hUj_meas.inter hUs_meas).preimage hP_all)
    rw [h_int_fg, h_int_f, h_int_g] at hcov
    rw [Finset.prod_insert hj]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans (sub_nonneg.mp hcov)

/-- **Theorem 4 (`arXiv:2502.05565`, Conservative Coverage Under Positive Dependence)**: if
`Z : Ω → Fin (n + 1) → 𝒳 × 𝒴` is exchangeable, there are at least two scales (`2 ≤ Fintype.card ι`),
`IsValidMiscoverageSplit α α_tot`, and the realized multi-scale $p$-value vector is positively
associated under `μ`, then the miscoverage probability is bounded by `depMiscoverageBound α < α_tot`
and the actual coverage probability exceeds `1 - α_tot`. -/
theorem multiScale_conservative_coverage_of_isAssociated {ι 𝒳 𝒴 Ω : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : ProbabilityTheory.IsExchangeable Z μ) (hZ_meas : AEMeasurable Z μ)
    {A : ι → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : ι, Measurable (Function.uncurry (A k)))
    (hP_assoc : ProbabilityTheory.IsAssociated
      (fun ω (k : ι) ↦ multiScalePValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
        (fun i : Fin n ↦ (Z ω i.castSucc).2) k (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2) μ)
    {α : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    μ.real {ω | (Z ω (Fin.last n)).2 ∉ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} ≤ depMiscoverageBound α ∧
      depMiscoverageBound α < α_tot ∧
      1 - α_tot < 1 - depMiscoverageBound α ∧
      1 - depMiscoverageBound α ≤ μ.real {ω | (Z ω (Fin.last n)).2 ∈ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} := by
  classical
  have hlt : depMiscoverageBound α < α_tot := depMiscoverageBound_lt hcard hsplit
  let E : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
    {z | ∀ k : ι, α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
      (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2}
  have hE : MeasurableSet E := measurableSet_multiScale_cov_event hA α
  let P : Ω → ι → ℝ := fun ω k ↦
    multiScalePValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
      (fun i : Fin n ↦ (Z ω i.castSucc).2) k (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2
  have hcov_eq := (preimage_multiScale_cov_event Z A α).symm
  have hmiscov_eq := (preimage_compl_multiScale_cov_event Z A α).symm
  have hZE_eq : Z ⁻¹' E = {ω | ∀ k : ι, α k < P ω k} := by
    ext ω
    simp [E, P, multiScalePValue_def]
  let P' : Ω → ι → ℝ := fun ω k ↦
    multiScalePValue A (fun i : Fin n ↦ (hZ_meas.mk Z ω i.castSucc).1)
      (fun i : Fin n ↦ (hZ_meas.mk Z ω i.castSucc).2) k
      (hZ_meas.mk Z ω (Fin.last n)).1 (hZ_meas.mk Z ω (Fin.last n)).2
  have hP_ae : P =ᵐ[μ] P' := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    ext k
    simp [P, P', hω]
  have hP'_assoc : ProbabilityTheory.IsAssociated P' μ := hP_assoc.congr_ae hP_ae
  have hP'_meas (k : ι) : Measurable (fun ω ↦ P' ω k) :=
    (measurable_conformalPValue_realized (hA k)).comp hZ_meas.measurable_mk
  have horth' : ∏ k : ι, μ.real {ω | α k < P' ω k} ≤ μ.real {ω | ∀ k : ι, α k < P' ω k} :=
    prod_measureReal_Ioi_le_of_isAssociated hP'_assoc hP'_meas α
  have hmarg_eq (k : ι) : {ω | α k < P ω k} =ᵐ[μ] {ω | α k < P' ω k} := by
    filter_upwards [hP_ae] with ω hω
    simp [hω]
  have hall_eq : {ω | ∀ k : ι, α k < P ω k} =ᵐ[μ] {ω | ∀ k : ι, α k < P' ω k} := by
    filter_upwards [hP_ae] with ω hω
    simp [hω]
  have horth : ∏ k : ι, μ.real {ω | α k < P ω k} ≤ μ.real (Z ⁻¹' E) := by
    rw [hZE_eq, measureReal_congr hall_eq]
    calc
      ∏ k : ι, μ.real {ω | α k < P ω k}
        = ∏ k : ι, μ.real {ω | α k < P' ω k} :=
          Finset.prod_congr rfl fun k _ ↦ measureReal_congr (hmarg_eq k)
      _ ≤ μ.real {ω | ∀ k : ι, α k < P' ω k} := horth'
  have hmarg : ∀ k ∈ (Finset.univ : Finset ι), 1 - α k ≤ μ.real {ω | α k < P ω k} := by
    intro k _
    simpa [P, multiScalePValue_def, mem_conformalPredSet_iff] using
      singleScale_coverage_valid hZ hZ_meas (hA k) (hsplit.2.2.1 k) (hsplit.lt_one k)
  have hprod_le : ∏ k : ι, (1 - α k) ≤ μ.real (Z ⁻¹' E) := by
    have hprod_mono : ∀ s : Finset ι, ∏ k ∈ s, (1 - α k) ≤ ∏ k ∈ s, μ.real {ω | α k < P ω k} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hmarg a (Finset.mem_univ a)) ih
          (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (le_of_lt (hsplit.lt_one k)))
          measureReal_nonneg
    exact (hprod_mono Finset.univ).trans horth
  have hcov : 1 - depMiscoverageBound α ≤ μ.real (Z ⁻¹' E) := by
    rw [depMiscoverageBound_def, sub_sub_cancel]
    exact hprod_le
  have hmiscov : μ.real (Z ⁻¹' Eᶜ) ≤ depMiscoverageBound α := by
    rw [measureReal_preimage_compl_eq_one_sub hZ_meas hE]
    linarith
  rw [hmiscov_eq, hcov_eq]
  exact ⟨hmiscov, hlt, sub_lt_sub_left hlt 1, hcov⟩

/-- Bivariate upper-quadrant survival product inequality under `IsPosQuadrantDepFun`. -/
theorem measureReal_Ioi_mul_Ioi_le_of_isPosQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P₀ P₁ : Ω → ℝ} (hP₀ : Measurable P₀)
    (hP₁ : Measurable P₁) (hPQD : ProbabilityTheory.IsPosQuadrantDepFun P₀ P₁ μ) (a₀ a₁ : ℝ) :
    μ.real {ω | a₀ < P₀ ω} * μ.real {ω | a₁ < P₁ ω} ≤
      μ.real {ω | a₀ < P₀ ω ∧ a₁ < P₁ ω} := by
  let A₀ : Set Ω := {ω | P₀ ω ≤ a₀}
  let A₁ : Set Ω := {ω | P₁ ω ≤ a₁}
  have hA₀ : MeasurableSet A₀ := measurableSet_le hP₀ measurable_const
  have hA₁ : MeasurableSet A₁ := measurableSet_le hP₁ measurable_const
  have h0c : A₀ᶜ = {ω | a₀ < P₀ ω} := by ext ω; simp [A₀]
  have h1c : A₁ᶜ = {ω | a₁ < P₁ ω} := by ext ω; simp [A₁]
  have h01c : (A₀ ∪ A₁)ᶜ = {ω | a₀ < P₀ ω ∧ a₁ < P₁ ω} := by
    ext ω
    simp [A₀, A₁]
  have hadd := measureReal_union_add_inter (μ := μ) (s := A₀) (t := A₁) hA₁
  have hpqd : μ.real A₀ * μ.real A₁ ≤ μ.real (A₀ ∩ A₁) :=
    ProbabilityTheory.isPosQuadrantDepFun_iff.mp hPQD a₀ a₁
  rw [← h0c, ← h1c, ← h01c, probReal_compl_set hA₀, probReal_compl_set hA₁,
    probReal_compl_set (hA₀.union hA₁)]
  nlinarith

/-- **Theorem 4, bivariate form (`arXiv:2502.05565`)**: for two scales (`ι = Fin 2`), positive
quadrant dependence `ProbabilityTheory.IsPosQuadrantDepFun` of the two realized conformal $p$-values
implies conservative coverage `1 - α_tot < 1 - depMiscoverageBound α ≤ μ.real {coverage}`. -/
theorem multiScale_conservative_coverage_of_isPosQuadrantDepFun {𝒳 𝒴 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴}
    (hZ : ProbabilityTheory.IsExchangeable Z μ) (hZ_meas : AEMeasurable Z μ)
    {A : Fin 2 → 𝒳 → 𝒴 → ℝ} (hA : ∀ k : Fin 2, Measurable (Function.uncurry (A k)))
    (hPQD : ProbabilityTheory.IsPosQuadrantDepFun
      (fun ω ↦ multiScalePValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
        (fun i : Fin n ↦ (Z ω i.castSucc).2) 0 (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2)
      (fun ω ↦ multiScalePValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
        (fun i : Fin n ↦ (Z ω i.castSucc).2) 1 (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2) μ)
    {α : Fin 2 → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α α_tot) :
    μ.real {ω | (Z ω (Fin.last n)).2 ∉ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} ≤ depMiscoverageBound α ∧
      depMiscoverageBound α < α_tot ∧
      1 - α_tot < 1 - depMiscoverageBound α ∧
      1 - depMiscoverageBound α ≤ μ.real {ω | (Z ω (Fin.last n)).2 ∈ multiScalePredSet A
        (fun i : Fin n ↦ (Z ω i.castSucc).1) (fun i : Fin n ↦ (Z ω i.castSucc).2) α
        (Z ω (Fin.last n)).1} := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hlt : depMiscoverageBound α < α_tot := depMiscoverageBound_lt hcard hsplit
  let E : Set (Fin (n + 1) → 𝒳 × 𝒴) :=
    {z | ∀ k : Fin 2, α k < conformalPValue (A k) (fun i : Fin n ↦ (z i.castSucc).1)
      (fun i : Fin n ↦ (z i.castSucc).2) (z (Fin.last n)).1 (z (Fin.last n)).2}
  have hE : MeasurableSet E := measurableSet_multiScale_cov_event hA α
  let P : Ω → Fin 2 → ℝ := fun ω k ↦
    multiScalePValue A (fun i : Fin n ↦ (Z ω i.castSucc).1)
      (fun i : Fin n ↦ (Z ω i.castSucc).2) k (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2
  let P' : Ω → Fin 2 → ℝ := fun ω k ↦
    multiScalePValue A (fun i : Fin n ↦ (hZ_meas.mk Z ω i.castSucc).1)
      (fun i : Fin n ↦ (hZ_meas.mk Z ω i.castSucc).2) k
      (hZ_meas.mk Z ω (Fin.last n)).1 (hZ_meas.mk Z ω (Fin.last n)).2
  have hP_ae (k : Fin 2) : (fun ω ↦ P ω k) =ᵐ[μ] fun ω ↦ P' ω k := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    simp [P, P', hω]
  have hP'_PQD : ProbabilityTheory.IsPosQuadrantDepFun (fun ω ↦ P' ω 0) (fun ω ↦ P' ω 1) μ :=
    hPQD.congr_ae (hP_ae 0) (hP_ae 1)
  have hP'_meas (k : Fin 2) : Measurable (fun ω ↦ P' ω k) :=
    (measurable_conformalPValue_realized (hA k)).comp hZ_meas.measurable_mk
  have hcov_eq := (preimage_multiScale_cov_event Z A α).symm
  have hmiscov_eq := (preimage_compl_multiScale_cov_event Z A α).symm
  have hZE_eq : Z ⁻¹' E = {ω | α 0 < P ω 0 ∧ α 1 < P ω 1} := by
    ext ω
    simp [E, P, multiScalePValue_def, Fin.forall_fin_two]
  have h0_eq : {ω | α 0 < P ω 0} =ᵐ[μ] {ω | α 0 < P' ω 0} := by
    filter_upwards [hP_ae 0] with ω hω; simp [hω]
  have h1_eq : {ω | α 1 < P ω 1} =ᵐ[μ] {ω | α 1 < P' ω 1} := by
    filter_upwards [hP_ae 1] with ω hω; simp [hω]
  have h01_eq : {ω | α 0 < P ω 0 ∧ α 1 < P ω 1} =ᵐ[μ] {ω | α 0 < P' ω 0 ∧ α 1 < P' ω 1} := by
    filter_upwards [hP_ae 0, hP_ae 1] with ω h0 h1; simp [h0, h1]
  have horth : μ.real {ω | α 0 < P ω 0} * μ.real {ω | α 1 < P ω 1} ≤ μ.real (Z ⁻¹' E) := by
    rw [hZE_eq, measureReal_congr h0_eq, measureReal_congr h1_eq, measureReal_congr h01_eq]
    exact measureReal_Ioi_mul_Ioi_le_of_isPosQuadrantDepFun
      (hP'_meas 0) (hP'_meas 1) hP'_PQD (α 0) (α 1)
  have hm0 : 1 - α 0 ≤ μ.real {ω | α 0 < P ω 0} := by
    simpa [P, multiScalePValue_def, mem_conformalPredSet_iff] using
      singleScale_coverage_valid hZ hZ_meas (hA 0) (hsplit.2.2.1 0) (hsplit.lt_one 0)
  have hm1 : 1 - α 1 ≤ μ.real {ω | α 1 < P ω 1} := by
    simpa [P, multiScalePValue_def, mem_conformalPredSet_iff] using
      singleScale_coverage_valid hZ hZ_meas (hA 1) (hsplit.2.2.1 1) (hsplit.lt_one 1)
  have hprod_le : (1 - α 0) * (1 - α 1) ≤ μ.real (Z ⁻¹' E) :=
    (mul_le_mul hm0 hm1 (sub_nonneg.mpr (le_of_lt (hsplit.lt_one 1))) measureReal_nonneg).trans
      horth
  have hcov : 1 - depMiscoverageBound α ≤ μ.real (Z ⁻¹' E) := by
    rw [depMiscoverageBound_def, Fin.prod_univ_two, sub_sub_cancel]
    exact hprod_le
  have hmiscov : μ.real (Z ⁻¹' Eᶜ) ≤ depMiscoverageBound α := by
    rw [measureReal_preimage_compl_eq_one_sub hZ_meas hE]
    linarith
  rw [hmiscov_eq, hcov_eq]
  exact ⟨hmiscov, hlt, sub_lt_sub_left hlt 1, hcov⟩

private lemma map_not_fairBoolMeasure :
    ProbabilityTheory.fairBoolMeasure.map Bool.not = ProbabilityTheory.fairBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  cases b
  · have hpre : Bool.not ⁻¹' {false} = {true} := by ext x; cases x <;> simp
    rw [hpre, ProbabilityTheory.fairBoolMeasure_def]
    simp
  · have hpre : Bool.not ⁻¹' {true} = {false} := by ext x; cases x <;> simp
    rw [hpre, ProbabilityTheory.fairBoolMeasure_def]
    simp

/-- **Strict conservative coverage witness under positive dependence**: on `(Bool, fairBoolMeasure)`
with two distinct conformity scores on `Fin 2` and valid miscoverage split `α₀ = α₁ = 1/4`
(`α_tot = 1/2`), there exists an exchangeable sample `Z : Bool → Fin 2 → Unit × Fin 2` whose
realized multi-scale $p$-values are positively associated and positively quadrant dependent, with
`depMiscoverageBound α = 7/16 < 1/2` and actual coverage `1 ≥ 9/16 > 1/2`. -/
theorem exists_strict_conservative_coverage :
    ∃ (μ : Measure Bool) (Z : Bool → Fin 2 → Unit × Fin 2)
      (A : Fin 2 → Unit → Fin 2 → ℝ) (α : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsExchangeable Z μ ∧
      IsValidMiscoverageSplit α (1 / 2) ∧
      ProbabilityTheory.IsAssociated
        (fun b (k : Fin 2) ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
          (fun i : Fin 1 ↦ (Z b i.castSucc).2) k (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2) μ ∧
      ProbabilityTheory.IsPosQuadrantDepFun
        (fun b ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
          (fun i : Fin 1 ↦ (Z b i.castSucc).2) 0 (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2)
        (fun b ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
          (fun i : Fin 1 ↦ (Z b i.castSucc).2) 1 (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2) μ ∧
      depMiscoverageBound α < 1 / 2 ∧
      μ.real {b | (Z b (Fin.last 1)).2 ∉ multiScalePredSet A
        (fun i : Fin 1 ↦ (Z b i.castSucc).1) (fun i : Fin 1 ↦ (Z b i.castSucc).2) α
        (Z b (Fin.last 1)).1} ≤ depMiscoverageBound α ∧
      1 - depMiscoverageBound α ≤ μ.real {b | (Z b (Fin.last 1)).2 ∈ multiScalePredSet A
        (fun i : Fin 1 ↦ (Z b i.castSucc).1) (fun i : Fin 1 ↦ (Z b i.castSucc).2) α
        (Z b (Fin.last 1)).1} := by
  let μ := ProbabilityTheory.fairBoolMeasure
  have hprob : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasureFairBoolMeasure
  let Z : Bool → Fin 2 → Unit × Fin 2 := fun b j ↦
    ((), if b then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1))
  let A : Fin 2 → Unit → Fin 2 → ℝ := fun k _ y ↦
    if k = 0 then (y.val : ℝ) else 2 * (y.val : ℝ)
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hZ_exch : ProbabilityTheory.IsExchangeable Z μ := by
    rw [ProbabilityTheory.isExchangeable_iff]
    intro σ
    have hσ_cases : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by
      match h0 : σ 0, h1 : σ 1 with
      | 0, 0 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      | 0, 1 =>
        left
        ext j
        fin_cases j <;> simp [h0, h1]
      | 1, 0 =>
        right
        ext j
        fin_cases j <;> simp [h0, h1]
      | 1, 1 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ_cases with rfl | rfl
    · have hfun : (fun b j ↦ Z b (Equiv.refl (Fin 2) j)) = Z := by
        ext b j
        simp
      rw [hfun]
    · have hcomp : (fun b j ↦ Z b (Equiv.swap 0 1 j)) = Z ∘ Bool.not := by
        ext b j
        fin_cases j <;> cases b <;> simp [Z]
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        map_not_fairBoolMeasure]
  have hP_val : ∀ (b : Bool) (k : Fin 2),
      multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
        (fun i : Fin 1 ↦ (Z b i.castSucc).2) k (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2 =
        (ProbabilityTheory.rademacherBool b + 3) / 4 := by
    intro b k
    rw [multiScalePValue_def, conformalPValue_eq_card_div]
    fin_cases k <;> cases b <;> simp [Z, A] <;> norm_num
  have hP_assoc : ProbabilityTheory.IsAssociated
      (fun b (k : Fin 2) ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
        (fun i : Fin 1 ↦ (Z b i.castSucc).2) k (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2) μ := by
    have hfun : (fun b (k : Fin 2) ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
        (fun i : Fin 1 ↦ (Z b i.castSucc).2) k (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2) =
        (fun x : ℝ ↦ fun _ : Fin 2 ↦ (x + 3) / 4) ∘ ProbabilityTheory.rademacherBool := by
      ext b k
      exact hP_val b k
    rw [hfun]
    exact (ProbabilityTheory.isAssociated_of_linearOrder
      ProbabilityTheory.rademacherBool).comp_monotone
      (fun _ _ h _ ↦ by linarith) (Measurable.of_eval fun _ ↦ by fun_prop)
  have hPQD : ProbabilityTheory.IsPosQuadrantDepFun
      (fun b ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
        (fun i : Fin 1 ↦ (Z b i.castSucc).2) 0 (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2)
      (fun b ↦ multiScalePValue A (fun i : Fin 1 ↦ (Z b i.castSucc).1)
        (fun i : Fin 1 ↦ (Z b i.castSucc).2) 1 (Z b (Fin.last 1)).1 (Z b (Fin.last 1)).2) μ :=
    (hP_assoc.comp_monotone (φ := fun u : Fin 2 → ℝ ↦ (u 0, u 1))
      (fun _ _ h ↦ Prod.mk_le_mk.mpr ⟨h 0, h 1⟩)
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).isPosQuadrantDepFun
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hsplit : IsValidMiscoverageSplit α (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, ?_⟩
    simp [α]
    norm_num
  have hcons := multiScale_conservative_coverage_of_isAssociated
    (by simp : 2 ≤ Fintype.card (Fin 2))
    hZ_exch Measurable.of_discrete.aemeasurable (fun _ ↦ Measurable.of_discrete) hP_assoc hsplit
  exact ⟨μ, Z, A, α, hprob, hZ_exch, hsplit, hP_assoc, hPQD, hcons.2.1, hcons.1, hcons.2.2.2⟩

end ConservativeCoverageUnderPositiveDependence

end Papers.arxiv_2502_05565
