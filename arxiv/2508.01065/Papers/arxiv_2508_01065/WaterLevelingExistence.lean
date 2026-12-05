module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.WaterLeveling

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.OrderClosed

/-!
# Bayes Error Optimality and Unconditional Water-Leveling Existence

Formalizes Bayes classification error optimality (Section 2, Remark 9, Definition 5) and
unconditional existence of balanced binary water-leveling optimal partitions (Section 4, Lemma 2)
in Patrone and Kearsley (`arXiv:2508.01065v1`).
-/

public section

open Filter Function Matrix MeasureTheory Set Topology

namespace Papers.arxiv_2508_01065

/-! ### 1. Bayes Classification Error Optimality (Section 2, Remark 9, Definition 5) -/

private lemma measurableSet_binaryStrictSet₁' {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryStrictSet₁ p₁ p₂ t) :=
  binaryStrictSet₁_def p₁ p₂ t ▸ measurableSet_lt (measurable_const.mul hp₂) hp₁

private lemma measurableSet_binaryStrictSet₂' {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryStrictSet₂ p₁ p₂ t) :=
  binaryStrictSet₂_def p₁ p₂ t ▸ measurableSet_lt hp₁ (measurable_const.mul hp₂)

private lemma measurableSet_binaryBoundarySet' {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryBoundarySet p₁ p₂ t) :=
  binaryBoundarySet_def p₁ p₂ t ▸ measurableSet_eq_fun hp₁ (measurable_const.mul hp₂)

private lemma disjoint_binaryStrictSet_boundary' {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    Disjoint (binaryStrictSet₁ p₁ p₂ t) (binaryBoundarySet p₁ p₂ t) ∧
      Disjoint (binaryStrictSet₂ p₁ p₂ t) (binaryBoundarySet p₁ p₂ t) :=
  ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ((mem_binaryStrictSet₁_iff p₁ p₂ t _).mp h₁).ne'
      ((mem_binaryBoundarySet_iff p₁ p₂ t _).mp h₂),
   Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ((mem_binaryStrictSet₂_iff p₁ p₂ t _).mp h₁).ne
      ((mem_binaryBoundarySet_iff p₁ p₂ t _).mp h₂)⟩

private lemma weighted_diag_sum_le_of_ae_max {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    {μ : Measure Γ} {q : ι → ℝ} {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsMeasurablePartition UStar)
    (hae : ∀ k, ∀ᵐ r ∂μ, r ∈ UStar k → ∀ j, q j * p j r ≤ q k * p k r)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    ∑ k, ∫ r in U' k, q k * p k r ∂μ ≤ ∑ k, ∫ r in UStar k, q k * p k r ∂μ := by
  have hsplit : ∀ {A B : ι → Set Γ}, IsMeasurablePartition A → IsMeasurablePartition B →
      ∀ f : ι → Γ → ℝ, (∀ k, Integrable (f k) μ) →
      ∑ k, ∫ r in A k, f k r ∂μ = ∑ k, ∑ j, ∫ r in A k ∩ B j, f k r ∂μ := by
    intro A B hA hB f hf
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcov : A k = ⋃ j ∈ (Finset.univ : Finset ι), (A k ∩ B j) := by
      ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ (mem_iUnion₂.mp hr).choose_spec.2.1⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hB.iUnion_eq_univ ▸ mem_univ r)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hr, hj⟩
    conv_lhs => rw [hcov]
    exact integral_biUnion_finset Finset.univ (fun j _ ↦ (hA.measurableSet k).inter
      (hB.measurableSet j)) (fun _ _ _ _ hne ↦ (hB.pairwise_disjoint hne).mono
      inter_subset_right inter_subset_right) (fun _ _ ↦ (hf k).integrableOn)
  have hf : ∀ k, Integrable (fun r ↦ q k * p k r) μ := fun k ↦ (hp k).integrable.const_mul (q k)
  rw [hsplit hU' hUStar _ hf]
  calc ∑ k, ∑ j, ∫ r in U' k ∩ UStar j, q k * p k r ∂μ
      ≤ ∑ k, ∑ j, ∫ r in U' k ∩ UStar j, q j * p j r ∂μ := Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on_ae (hf k).integrableOn
          (hf j).integrableOn ((hU'.measurableSet k).inter (hUStar.measurableSet j))
          (by filter_upwards [hae j] with r hr hjr; exact hr hjr.2 k)
    _ = ∑ j, ∑ k, ∫ r in UStar j ∩ U' k, q j * p j r ∂μ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [inter_comm]
    _ = ∑ j, ∫ r in UStar j, q j * p j r ∂μ := (hsplit hUStar hU' _ hf).symm

/-- Almost-everywhere optimality of a Bayes partition for `classificationError` (Section 2). -/
theorem isBayesPartition_minimizes_classificationError_of_ae {ι Γ : Type*} [Fintype ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (_hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsMeasurablePartition UStar)
    (hae : ∀ k, ∀ᵐ r ∂μ, r ∈ UStar k → ∀ j, q j * p j r ≤ q k * p k r)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    classificationError μ q p UStar ≤ classificationError μ q p U' := by
  rw [classificationError_def, classificationError_def]
  exact sub_le_sub_left (weighted_diag_sum_le_of_ae_max hp hUStar hae hU') 1

/-- Optimality for `classificationError` when `UStar` agrees `μ`-a.e. with `bayesStrictDomain`. -/
theorem isBayesPartition_minimizes_classificationError_of_ae_eq {ι Γ : Type*} [Fintype ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsMeasurablePartition UStar)
    (hae : ∀ k, UStar k =ᵐ[μ] bayesStrictDomain q p k)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    classificationError μ q p UStar ≤ classificationError μ q p U' := by
  refine isBayesPartition_minimizes_classificationError_of_ae hq hp hUStar (fun k ↦ ?_) hU'
  filter_upwards [hae k] with r hr hmem j
  exact (eq_or_ne j k).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ ((mem_bayesStrictDomain_iff q p k r).mp (hr.mp hmem) j h).le

/-- Every Bayes partition minimizes `classificationError` over measurable partitions (Section 2). -/
theorem isBayesPartition_minimizes_classificationError {ι Γ : Type*} [Fintype ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsBayesPartition q p UStar)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    classificationError μ q p UStar ≤ classificationError μ q p U' :=
  isBayesPartition_minimizes_classificationError_of_ae hq hp hUStar.isMeasurablePartition
    (fun k ↦ Filter.Eventually.of_forall fun _ hr j ↦ hUStar.le_of_mem k hr j) hU'

/-- For `t ≥ 0` and `q = ![(1 + t)⁻¹, t * (1 + t)⁻¹]`, any boundary split `(B₁, B₂)` yields a
Bayes partition `binaryPartition p₁ p₂ t B₁ B₂` (Section 4, Remark 9). -/
theorem binaryPartition_isBayesPartition {Γ : Type*} [MeasurableSpace Γ]
    {p₁ p₂ : Γ → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) {t : ℝ} (ht : 0 ≤ t)
    {B₁ B₂ : Set Γ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t) :
    IsBayesPartition ![(1 + t)⁻¹, t * (1 + t)⁻¹] ![p₁, p₂] (binaryPartition p₁ p₂ t B₁ B₂) := by
  rw [isBayesPartition_iff]
  have hinv : 0 ≤ (1 + t)⁻¹ := (inv_pos.mpr (by linarith)).le
  refine ⟨isMeasurablePartition_binaryPartition hp₁ hp₂ t hB₁ hB₂ hdisj hcov, fun k r hr j ↦ ?_⟩
  fin_cases k <;> fin_cases j <;> dsimp at hr ⊢
  · exact le_rfl
  · rw [binaryPartition_zero, mem_binaryDomain₁_iff] at hr
    have hle : t * p₂ r ≤ p₁ r := hr.elim le_of_lt fun hb ↦
      ((mem_binaryBoundarySet_iff p₁ p₂ t r).mp ((hcov ▸ subset_union_left) hb)).symm.le
    rw [mul_assoc, mul_left_comm]; exact mul_le_mul_of_nonneg_left hle hinv
  · rw [binaryPartition_one, mem_binaryDomain₂_iff] at hr
    have hle : p₁ r ≤ t * p₂ r := hr.elim le_of_lt fun hb ↦
      ((mem_binaryBoundarySet_iff p₁ p₂ t r).mp ((hcov ▸ subset_union_right) hb)).le
    rw [mul_assoc, mul_left_comm t]; exact mul_le_mul_of_nonneg_left hle hinv
  · exact le_rfl

/-- `binaryPartition p₁ p₂ t B₁ B₂` minimizes `classificationError` for `t ≥ 0` (Remark 9). -/
theorem binaryPartition_minimizes_classificationError {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    {t : ℝ} (ht : 0 ≤ t) {B₁ B₂ : Set Γ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t)
    {U' : Fin 2 → Set Γ} (hU' : IsMeasurablePartition U') :
    classificationError μ ![(1 + t)⁻¹, t * (1 + t)⁻¹] ![p₁, p₂]
        (binaryPartition p₁ p₂ t B₁ B₂) ≤
      classificationError μ ![(1 + t)⁻¹, t * (1 + t)⁻¹] ![p₁, p₂] U' := by
  have h1t : 0 < 1 + t := by linarith
  have hq : IsPrevalence ![(1 + t)⁻¹, t * (1 + t)⁻¹] := by
    rw [isPrevalence_iff]
    refine ⟨fun k ↦ by fin_cases k <;> simp [h1t.le, mul_nonneg ht (inv_pos.mpr h1t).le], ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h1t.ne']
  exact isBayesPartition_minimizes_classificationError hq (fun k ↦ by fin_cases k <;> assumption)
    (binaryPartition_isBayesPartition hp₁.measurable hp₂.measurable ht hB₁ hB₂ hdisj hcov) hU'

/-- Existence of a Bayes partition via index tie-breaking for finite nonempty `ι`. -/
theorem exists_bayesPartition {ι Γ : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Γ]
    (q : ι → ℝ) {p : ι → Γ → ℝ} (hp : ∀ k, Measurable (p k)) :
    ∃ U : ι → Set Γ, IsBayesPartition q p U := by
  cases nonempty_fintype ι
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : Γ → ℝ := fun r ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ q k * p k r
  let U : ι → Set Γ := fun k ↦
    {r | (∀ j, q j * p j r ≤ q k * p k r) ∧ ∀ j, e j < e k → q j * p j r < q k * p k r}
  refine ⟨U, (isBayesPartition_iff q p U).mpr ⟨(isMeasurablePartition_iff U).mpr ⟨fun k ↦ ?_,
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_, ?_⟩, fun k _ hr j ↦ hr.1 j⟩⟩
  · rw [show U k = (⋂ j : ι, {r | q j * p j r ≤ q k * p k r}) ∩
        ⋂ j ∈ Finset.univ.filter (fun j ↦ e j < e k), {r | q j * p j r < q k * p k r} by
      ext r; simp [U]]
    exact (MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_const.mul (hp j))
      (measurable_const.mul (hp k))).inter (Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt (measurable_const.mul (hp j)) (measurable_const.mul (hp k)))
  · rcases lt_trichotomy (e k₁) (e k₂) with hlt | heq | hgt
    · exact (hr₁.1 k₂).not_gt (hr₂.2 k₁ hlt)
    · exact hne (e.injective heq)
    · exact (hr₂.1 k₁).not_gt (hr₁.2 k₂ hgt)
  · ext r; simp only [mem_iUnion, mem_univ, iff_true]
    let S := Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ q (e.symm i) * p (e.symm i) r = m r
    have hS_ne : S.Nonempty := by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ q k * p k r)
      exact ⟨e k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [m] using hk₀.symm⟩⟩
    let i₀ := S.min' hS_ne
    have hi₀_eq : q (e.symm i₀) * p (e.symm i₀) r = m r :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    refine ⟨e.symm i₀, fun j ↦ hi₀_eq ▸ Finset.le_sup' (fun i ↦ q i * p i r) (Finset.mem_univ j),
      fun j hj ↦ hi₀_eq ▸ lt_of_le_of_ne (Finset.le_sup' (fun i ↦ q i * p i r) (Finset.mem_univ j))
        fun heq ↦ ?_⟩
    exact (e.apply_symm_apply i₀ ▸ hj).not_ge
      (Finset.min'_le S (e j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heq⟩))

private lemma maxGershgorinRadius_le_of_equal_diag_sum_le' {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ} (hq : IsPrevalence q) {PStar P' : Matrix ι ι ℝ}
    (hdiag : ∀ j k, PStar j j = PStar k k) (hsum_le : ∑ k, q k * P' k k ≤ ∑ k, q k * PStar k k) :
    maxGershgorinRadius PStar ≤ maxGershgorinRadius P' := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hStar_sum : ∑ k, q k * PStar k k = 1 - maxGershgorinRadius PStar := by
    simp_rw [show ∀ k, PStar k k = PStar j₀ j₀ from fun k ↦ hdiag k j₀]
    rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
    have hmax : maxGershgorinRadius PStar = 1 - PStar j₀ j₀ := le_antisymm
      ((maxGershgorinRadius_le_iff PStar).mpr fun k ↦ by rw [gershgorinColRadius_apply, hdiag k j₀])
      (by simpa [gershgorinColRadius_apply] using
        gershgorinColRadius_le_maxGershgorinRadius PStar j₀)
    linarith
  have h'_sum : 1 - maxGershgorinRadius P' ≤ ∑ k, q k * P' k k := by
    calc 1 - maxGershgorinRadius P' = ∑ k, q k * (1 - maxGershgorinRadius P') := by
          rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
      _ ≤ ∑ k, q k * P' k k := Finset.sum_le_sum fun k _ ↦ by
          have hk := gershgorinColRadius_le_maxGershgorinRadius P' k
          rw [gershgorinColRadius_apply] at hk
          exact mul_le_mul_of_nonneg_left (by linarith) (hq.nonneg k)
  linarith

/-- **Definition 5 and Lemma 4**: Equal-diagonal strict Bayes domains covering `Γ` up to a
`p`-null set `N` extend to an optimal measurable partition minimizing `maxGershgorinRadius`. -/
theorem multiclass_equal_diag_bayesStrict_minimizes_maxGershgorinRadius {ι Γ : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Γ] {μ : Measure Γ}
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    (hnull : ∀ k, ∫ r in (⋃ j, bayesStrictDomain q p j)ᶜ, p k r ∂μ = 0)
    (hdiag : ∀ j k, ∫ r in bayesStrictDomain q p j, p j r ∂μ =
      ∫ r in bayesStrictDomain q p k, p k r ∂μ)
    (j₀ : ι) :
    let N : Set Γ := (⋃ j, bayesStrictDomain q p j)ᶜ
    let UStar : ι → Set Γ := fun j ↦ {r | r ∈ bayesStrictDomain q p j ∨ (j = j₀ ∧ r ∈ N)}
    IsMeasurablePartition UStar ∧
      (∀ j k, confusionMatrix μ p UStar j j = confusionMatrix μ p UStar k k) ∧
      ∀ U' : ι → Set Γ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix μ p UStar) ≤
          maxGershgorinRadius (confusionMatrix μ p U') := by
  classical
  intro N UStar
  have hmeas_strict : ∀ j : ι, MeasurableSet (bayesStrictDomain q p j) := fun j ↦ by
    rw [show bayesStrictDomain q p j = ⋂ i ∈ Finset.univ.erase j, {r | q i * p i r < q j * p j r}
      by ext r; simp only [mem_bayesStrictDomain_iff, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_iInter]; rfl]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_lt (measurable_const.mul (hp i).measurable)
        (measurable_const.mul (hp j).measurable)
  have hN_meas : MeasurableSet N := (MeasurableSet.iUnion hmeas_strict).compl
  have hUStar_j₀ : UStar j₀ = bayesStrictDomain q p j₀ ∪ N := by ext r; simp [UStar]
  have hUStar_ne : ∀ {j}, j ≠ j₀ → UStar j = bayesStrictDomain q p j :=
    fun hj ↦ by ext r; simp [UStar, hj]
  have hdisj_strict : Pairwise (Disjoint on bayesStrictDomain q p) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ lt_asymm
      ((mem_bayesStrictDomain_iff q p j₁ r).mp hr₁ j₂ hne.symm)
      ((mem_bayesStrictDomain_iff q p j₂ r).mp hr₂ j₁ hne)
  have hdisj_N : ∀ j : ι, Disjoint (bayesStrictDomain q p j) N := fun j ↦
    Set.disjoint_left.mpr fun r hr hN ↦ hN (mem_iUnion.mpr ⟨j, hr⟩)
  have hUStar_part : IsMeasurablePartition UStar := by
    rw [isMeasurablePartition_iff]
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj; exact hUStar_j₀ ▸ (hmeas_strict j).union hN_meas
      · exact hUStar_ne hj ▸ hmeas_strict j
    · change Disjoint (UStar j₁) (UStar j₂)
      by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
      · exact absurd (h1.trans h2.symm) hne
      · subst h1; rw [hUStar_j₀,
        hUStar_ne h2]; exact (hdisj_strict hne).union_left (hdisj_N j₂).symm
      · subst h2; rw [hUStar_ne h1, hUStar_j₀]; exact (hdisj_strict hne).union_right (hdisj_N j₁)
      · rw [hUStar_ne h1, hUStar_ne h2]; exact hdisj_strict hne
    · ext r; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hcov : r ∈ ⋃ j, bayesStrictDomain q p j
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hcov; exact ⟨j, Or.inl hj⟩
      · exact ⟨j₀, Or.inr ⟨rfl, hcov⟩⟩
  have hUStar_diag : ∀ j k,
      confusionMatrix μ p UStar j j = confusionMatrix μ p UStar k k := fun j k ↦ by
    have heq : ∀ i : ι,
        confusionMatrix μ p UStar i i = ∫ r in bayesStrictDomain q p i, p i r ∂μ := fun i ↦ by
      simp only [confusionMatrix_apply]
      by_cases hi : i = j₀
      · subst hi; rw [hUStar_j₀, setIntegral_union (hdisj_N i) hN_meas
          ((hp i).integrableOn _) ((hp i).integrableOn _), hnull i, add_zero]
      · rw [hUStar_ne hi]
    rw [heq j, heq k, hdiag j k]
  have hN_zero_all : ∀ᵐ r ∂μ, r ∈ N → ∀ j, p j r = 0 :=
    (ae_restrict_iff' hN_meas).mp <| ae_all_iff.mpr fun k ↦ (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (hp k).nonneg) ((hp k).integrableOn _)).mp (hnull k)
  have hae_le : ∀ k, ∀ᵐ r ∂μ, r ∈ UStar k → ∀ j, q j * p j r ≤ q k * p k r := fun k ↦ by
    filter_upwards [hN_zero_all] with r hrN hr j
    rcases hr with hrstrict | ⟨rfl, hr_in_N⟩
    · exact (eq_or_ne j k).elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ ((mem_bayesStrictDomain_iff q p k r).mp hrstrict j h).le
    · rw [hrN hr_in_N j, hrN hr_in_N k, mul_zero, mul_zero]
  refine ⟨hUStar_part, hUStar_diag, fun U' hU' ↦
    maxGershgorinRadius_le_of_equal_diag_sum_le' hq hUStar_diag ?_⟩
  simp only [confusionMatrix_apply]; simp_rw [← integral_const_mul]
  exact weighted_diag_sum_le_of_ae_max hp hUStar_part hae_le hU'

/-! ### 2. Limit Theorems and Unconditional Binary Water-Leveling Existence (Lemma 2) -/

private lemma binaryMass₂_eq_binaryMass₁_inv {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    (p₁ p₂ : Γ → ℝ) {t : ℝ} (ht : 0 < t) : binaryMass₂ μ p₁ p₂ t = binaryMass₁ μ p₂ p₁ t⁻¹ := by
  have hset : binaryStrictSet₂ p₁ p₂ t = binaryStrictSet₁ p₂ p₁ t⁻¹ := by
    ext r; simp only [mem_binaryStrictSet₂_iff, mem_binaryStrictSet₁_iff]
    exact (inv_mul_lt_iff₀ ht).symm
  rw [binaryMass₂_def, binaryMass₁_def, hset]

private lemma tendsto_binaryMass_of_tendsto_indicator {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {f : Γ → ℝ} (hf : IsCondPDF μ f) (l : Filter ℝ) [l.IsCountablyGenerated]
    (M : ℝ → ℝ) (S : ℝ → Set Γ) (hS : ∀ t, MeasurableSet (S t))
    (hM : ∀ t, M t = ∫ r in S t, f r ∂μ) (T : Set Γ) (hT : MeasurableSet T) {c : ℝ}
    (hc : ∫ r in T, f r ∂μ = c)
    (hlim : ∀ r, Tendsto (fun t ↦ (S t).indicator f r) l (𝓝 (T.indicator f r))) :
    Tendsto M l (𝓝 c) := by
  have htend := tendsto_integral_filter_of_dominated_convergence f
    (Filter.Eventually.of_forall fun t ↦ (hf.measurable.indicator (hS t)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun r ↦ by
      by_cases hr : r ∈ S t <;> simp [hr, hf.nonneg r, abs_of_nonneg (hf.nonneg r)])
    hf.integrable (Filter.Eventually.of_forall hlim)
  have hlhs : (fun t ↦ ∫ r, (S t).indicator f r ∂μ) = M := by
    ext t; rw [integral_indicator (hS t), ← hM t]
  rwa [hlhs, integral_indicator hT, hc] at htend

private lemma tendsto_indicator_of_eventually_mem {Γ : Type*} {l : Filter ℝ} {S : ℝ → Set Γ}
    {T : Set Γ} {f : Γ → ℝ} (r : Γ)
    (hmem : r ∈ T → ∀ᶠ t in l, r ∈ S t) (hnmem : r ∉ T → ∀ᶠ t in l, r ∉ S t) :
    Tendsto (fun t ↦ (S t).indicator f r) l (𝓝 (T.indicator f r)) := by
  by_cases hr : r ∈ T
  · exact (Set.indicator_of_mem hr f).symm ▸ tendsto_const_nhds.congr'
      ((hmem hr).mono fun _ h ↦ (Set.indicator_of_mem h f).symm)
  · exact (Set.indicator_of_notMem hr f).symm ▸ tendsto_const_nhds.congr'
      ((hnmem hr).mono fun _ h ↦ (Set.indicator_of_notMem h f).symm)

private lemma tendsto_binaryMassDiff_of {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} {l : Filter ℝ} {a b : ℝ} (h1 : Tendsto (binaryMass₁ μ p₁ p₂) l (𝓝 a))
    (h2 : Tendsto (binaryMass₂ μ p₁ p₂) l (𝓝 b)) : Tendsto (binaryMassDiff μ p₁ p₂) l (𝓝 (a - b)) :=
  funext (binaryMassDiff_def μ p₁ p₂) ▸ h1.sub h2

private lemma tendsto_binaryMass_nhdsWithin_Ioi_of {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {f g : Γ → ℝ} (hf : IsCondPDF μ f) (hg : IsCondPDF μ g) (tStar : ℝ) :
    Tendsto (binaryMass₁ μ f g) (𝓝[>] tStar) (𝓝 (binaryMass₁ μ f g tStar)) := by
  refine tendsto_binaryMass_of_tendsto_indicator hf (𝓝[>] tStar) (binaryMass₁ μ f g)
    (binaryStrictSet₁ f g) (measurableSet_binaryStrictSet₁' hf.measurable hg.measurable)
    (binaryMass₁_def μ f g) (binaryStrictSet₁ f g tStar)
    (measurableSet_binaryStrictSet₁' hf.measurable hg.measurable tStar)
    (binaryMass₁_def μ f g tStar).symm fun r ↦ tendsto_indicator_of_eventually_mem r (fun hr ↦ ?_)
      (fun hr ↦ ?_)
  · rw [mem_binaryStrictSet₁_iff] at hr
    by_cases hg_pos : 0 < g r
    · filter_upwards [Ioo_mem_nhdsGT ((lt_div_iff₀ hg_pos).mpr hr)] with t ht
      exact (mem_binaryStrictSet₁_iff f g t r).mpr ((lt_div_iff₀ hg_pos).mp ht.2)
    · filter_upwards with t; exact (mem_binaryStrictSet₁_iff f g t r).mpr
        (by simpa [le_antisymm (not_lt.mp hg_pos) (hg.nonneg r)] using hr)
  · rw [mem_binaryStrictSet₁_iff, not_lt] at hr
    filter_upwards [self_mem_nhdsWithin] with t ht hmem
    exact (hr.trans (mul_le_mul_of_nonneg_right ht.le (hg.nonneg r))).not_gt
      ((mem_binaryStrictSet₁_iff f g t r).mp hmem)

private lemma tendsto_binaryMass_nhdsWithin_Iio_union {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {f g : Γ → ℝ} (hf : IsCondPDF μ f) (hg : IsCondPDF μ g) (tStar : ℝ) :
    Tendsto (binaryMass₁ μ f g) (𝓝[<] tStar)
      (𝓝 (binaryMass₁ μ f g tStar + binaryBoundaryMass₁ μ f (binaryBoundarySet f g tStar))) := by
  let S := binaryStrictSet₁ f g tStar ∪ binaryBoundarySet f g tStar
  have hS := (measurableSet_binaryStrictSet₁' hf.measurable hg.measurable tStar).union
    (measurableSet_binaryBoundarySet' hf.measurable hg.measurable tStar)
  have hlim_eq : ∫ r in S, f r ∂μ =
      binaryMass₁ μ f g tStar + binaryBoundaryMass₁ μ f (binaryBoundarySet f g tStar) := by
    rw [setIntegral_union (disjoint_binaryStrictSet_boundary' f g tStar).1
      (measurableSet_binaryBoundarySet' hf.measurable hg.measurable tStar)
      (hf.integrableOn _) (hf.integrableOn _), binaryMass₁_def, binaryBoundaryMass₁_def]
  refine tendsto_binaryMass_of_tendsto_indicator hf (𝓝[<] tStar) (binaryMass₁ μ f g)
    (binaryStrictSet₁ f g) (measurableSet_binaryStrictSet₁' hf.measurable hg.measurable)
    (binaryMass₁_def μ f g) S hS hlim_eq fun r ↦ ?_
  by_cases hf_pos : 0 < f r
  · refine tendsto_indicator_of_eventually_mem r (fun hr ↦ ?_) (fun hr ↦ ?_)
    · have hle : tStar * g r ≤ f r := hr.elim
        (fun h ↦ ((mem_binaryStrictSet₁_iff f g tStar r).mp h).le)
        fun h ↦ ((mem_binaryBoundarySet_iff f g tStar r).mp h).symm.le
      by_cases hg_pos : 0 < g r
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (mem_binaryStrictSet₁_iff f g t r).mpr
          (lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hg_pos) hle)
      · filter_upwards with t; exact (mem_binaryStrictSet₁_iff f g t r).mpr
          (by simp [le_antisymm (not_lt.mp hg_pos) (hg.nonneg r), hf_pos])
    · have hlt_strict : f r < tStar * g r := by
        by_contra hle; push Not at hle
        exact hr ((lt_or_eq_of_le hle).elim
          (fun h ↦ Or.inl ((mem_binaryStrictSet₁_iff f g tStar r).mpr h))
          fun h ↦ Or.inr ((mem_binaryBoundarySet_iff f g tStar r).mpr h.symm))
      have hg_pos : 0 < g r := lt_of_le_of_ne (hg.nonneg r) fun h0 ↦
        by rw [← h0, mul_zero] at hlt_strict; exact lt_asymm hf_pos hlt_strict
      filter_upwards [Ioo_mem_nhdsLT ((div_lt_iff₀ hg_pos).mpr hlt_strict)] with t ht hmem
      exact ((div_lt_iff₀ hg_pos).mp ht.1).not_gt ((mem_binaryStrictSet₁_iff f g t r).mp hmem)
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t ↦ by
      have hf0 : f r = 0 := le_antisymm (not_lt.mp hf_pos) (hf.nonneg r)
      by_cases hS_mem : r ∈ S <;> by_cases hr_mem : r ∈ binaryStrictSet₁ f g t <;>
        simp [hS_mem, hr_mem, hf0])

/-- Right-hand limit `lim_{t → 0⁺} μ₁(t) = 1`. -/
theorem tendsto_binaryMass₁_nhdsWithin_zero {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMass₁ μ p₁ p₂) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_binaryMass_of_tendsto_indicator hp₁ (𝓝[>] 0) (binaryMass₁ μ p₁ p₂)
    (binaryStrictSet₁ p₁ p₂) (measurableSet_binaryStrictSet₁' hp₁.measurable hp₂.measurable)
    (binaryMass₁_def μ p₁ p₂) Set.univ MeasurableSet.univ
    (by rw [setIntegral_univ, hp₁.integral_eq_one]) fun r ↦ ?_
  by_cases hp1_pos : 0 < p₁ r
  · refine tendsto_indicator_of_eventually_mem r (fun _ ↦ ?_) (fun h ↦ absurd (mem_univ r) h)
    by_cases hp2_pos : 0 < p₂ r
    · filter_upwards [Ioo_mem_nhdsGT (div_pos hp1_pos hp2_pos)] with t ht
      exact (mem_binaryStrictSet₁_iff p₁ p₂ t r).mpr ((lt_div_iff₀ hp2_pos).mp ht.2)
    · filter_upwards with t; exact (mem_binaryStrictSet₁_iff p₁ p₂ t r).mpr
        (by simp [le_antisymm (not_lt.mp hp2_pos) (hp₂.nonneg r), hp1_pos])
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t ↦ by
      have h0 : p₁ r = 0 := le_antisymm (not_lt.mp hp1_pos) (hp₁.nonneg r)
      by_cases hr : r ∈ binaryStrictSet₁ p₁ p₂ t <;> simp [hr, h0])

/-- Large-`t` limit `lim_{t → ∞} μ₁(t) = ∫_{p₂ = 0} p₁ dμ`. -/
theorem tendsto_binaryMass₁_atTop {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMass₁ μ p₁ p₂) atTop (𝓝 (∫ r in {r | p₂ r = 0}, p₁ r ∂μ)) := by
  let S0 : Set Γ := {r | p₂ r = 0}
  refine tendsto_binaryMass_of_tendsto_indicator hp₁ atTop (binaryMass₁ μ p₁ p₂)
    (binaryStrictSet₁ p₁ p₂) (measurableSet_binaryStrictSet₁' hp₁.measurable hp₂.measurable)
    (binaryMass₁_def μ p₁ p₂) S0 (measurableSet_eq_fun hp₂.measurable measurable_const) rfl
    fun r ↦ ?_
  by_cases hp1_pos : 0 < p₁ r
  · refine tendsto_indicator_of_eventually_mem r (fun hr ↦ Filter.Eventually.of_forall fun t ↦
      (mem_binaryStrictSet₁_iff p₁ p₂ t r).mpr (by simp [show p₂ r = 0 from hr, hp1_pos]))
      fun hr ↦ ?_
    have hp2_pos : 0 < p₂ r := lt_of_le_of_ne (hp₂.nonneg r) (Ne.symm hr)
    filter_upwards [eventually_ge_atTop (p₁ r / p₂ r)] with t ht hmem
    exact ((div_le_iff₀ hp2_pos).mp ht).not_gt ((mem_binaryStrictSet₁_iff p₁ p₂ t r).mp hmem)
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t ↦ by
      have h0 : p₁ r = 0 := le_antisymm (not_lt.mp hp1_pos) (hp₁.nonneg r)
      by_cases hS : r ∈ S0 <;> by_cases hr : r ∈ binaryStrictSet₁ p₁ p₂ t <;> simp [hS, hr, h0])

/-- Right-hand limit `lim_{t → 0⁺} μ₂(t) = ∫_{p₁ = 0} p₂ dμ`. -/
theorem tendsto_binaryMass₂_nhdsWithin_zero {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMass₂ μ p₁ p₂) (𝓝[>] 0) (𝓝 (∫ r in {r | p₁ r = 0}, p₂ r ∂μ)) :=
  ((tendsto_binaryMass₁_atTop hp₂ hp₁).comp tendsto_inv_nhdsGT_zero).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (binaryMass₂_eq_binaryMass₁_inv p₁ p₂ ht).symm

/-- Right-hand limit `lim_{t → 0⁺} Δ(t) = 1 - ∫_{p₁ = 0} p₂ dμ`. -/
theorem tendsto_binaryMassDiff_nhdsWithin_zero {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMassDiff μ p₁ p₂) (𝓝[>] 0) (𝓝 (1 - ∫ r in {r | p₁ r = 0}, p₂ r ∂μ)) :=
  tendsto_binaryMassDiff_of (tendsto_binaryMass₁_nhdsWithin_zero hp₁ hp₂)
    (tendsto_binaryMass₂_nhdsWithin_zero hp₁ hp₂)

/-- Large-`t` limit `lim_{t → ∞} μ₂(t) = 1`. -/
theorem tendsto_binaryMass₂_atTop {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMass₂ μ p₁ p₂) atTop (𝓝 1) :=
  ((tendsto_binaryMass₁_nhdsWithin_zero hp₂ hp₁).comp tendsto_inv_atTop_nhdsGT_zero).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (binaryMass₂_eq_binaryMass₁_inv p₁ p₂ ht).symm

/-- Large-`t` limit `lim_{t → ∞} Δ(t) = ∫_{p₂ = 0} p₁ dμ - 1`. -/
theorem tendsto_binaryMassDiff_atTop {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    Tendsto (binaryMassDiff μ p₁ p₂) atTop (𝓝 ((∫ r in {r | p₂ r = 0}, p₁ r ∂μ) - 1)) :=
  tendsto_binaryMassDiff_of (tendsto_binaryMass₁_atTop hp₁ hp₂) (tendsto_binaryMass₂_atTop hp₁ hp₂)

/-- Right-continuity of `μ₁` at `tStar`: `lim_{t → tStar⁺} μ₁(t) = μ₁(tStar)`. -/
theorem tendsto_binaryMass₁_nhdsWithin_Ioi {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) (tStar : ℝ) :
    Tendsto (binaryMass₁ μ p₁ p₂) (𝓝[>] tStar) (𝓝 (binaryMass₁ μ p₁ p₂ tStar)) :=
  tendsto_binaryMass_nhdsWithin_Ioi_of hp₁ hp₂ tStar

private lemma binaryStrictSet₂_eq_empty_of_nonpos {Γ : Type*} {p₁ p₂ : Γ → ℝ}
    (hp₁ : ∀ r, 0 ≤ p₁ r) (hp₂ : ∀ r, 0 ≤ p₂ r) {t : ℝ} (ht : t ≤ 0) :
    binaryStrictSet₂ p₁ p₂ t = ∅ :=
  eq_empty_of_forall_notMem fun r hr ↦ (hp₁ r).not_gt <|
    ((mem_binaryStrictSet₂_iff p₁ p₂ t r).mp hr).trans_le
      (mul_nonpos_of_nonpos_of_nonneg ht (hp₂ r))

/-- Right-hand limit of `μ₂` at `tStar`: `lim_{t → tStar⁺} μ₂(t) = μ₂(tStar) + μ_{b,2}(tStar)`. -/
theorem tendsto_binaryMass₂_nhdsWithin_Ioi {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) (tStar : ℝ) :
    Tendsto (binaryMass₂ μ p₁ p₂) (𝓝[>] tStar)
      (𝓝 (binaryMass₂ μ p₁ p₂ tStar +
        binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar))) := by
  by_cases h0 : tStar = 0
  · subst h0
    have hset : binaryStrictSet₂ p₁ p₂ 0 ∪ binaryBoundarySet p₁ p₂ 0 = {r | p₁ r = 0} := by
      ext r; simp only [mem_union, mem_binaryStrictSet₂_iff, mem_binaryBoundarySet_iff, zero_mul,
        mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd hlt (hp₁.nonneg r).not_gt) id, Or.inr⟩
    rw [show binaryMass₂ μ p₁ p₂ 0 + binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ 0) =
        ∫ r in {r | p₁ r = 0}, p₂ r ∂μ by
      rw [← hset, binaryMass₂_def, binaryBoundaryMass₂_def, setIntegral_union
        (disjoint_binaryStrictSet_boundary' p₁ p₂ 0).2 (measurableSet_binaryBoundarySet'
          hp₁.measurable hp₂.measurable 0) (hp₂.integrableOn _) (hp₂.integrableOn _)]]
    exact tendsto_binaryMass₂_nhdsWithin_zero hp₁ hp₂
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hbm : binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar) = 0 := by
        rw [binaryBoundaryMass₂_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        by_contra hp2_ne
        exact (hp₁.nonneg r).not_gt (((mem_binaryBoundarySet_iff p₁ p₂ tStar r).mp hr) ▸
          mul_neg_of_neg_of_pos hlt (lt_of_le_of_ne (hp₂.nonneg r) (Ne.symm hp2_ne)))
      rw [hbm, add_zero]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      rw [binaryMass₂_def, binaryMass₂_def,
        binaryStrictSet₂_eq_empty_of_nonpos hp₁.nonneg hp₂.nonneg ht.2.le,
        binaryStrictSet₂_eq_empty_of_nonpos hp₁.nonneg hp₂.nonneg hlt.le]
    · have hb_eq : binaryBoundarySet p₁ p₂ tStar = binaryBoundarySet p₂ p₁ tStar⁻¹ := by
        ext r; simp only [mem_binaryBoundarySet_iff]
        exact ⟨fun h ↦ by rw [h, ← mul_assoc, inv_mul_cancel₀ hgt.ne', one_mul],
          fun h ↦ by rw [h, ← mul_assoc, mul_inv_cancel₀ hgt.ne', one_mul]⟩
      rw [show binaryMass₂ μ p₁ p₂ tStar +
          binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar) =
          binaryMass₁ μ p₂ p₁ tStar⁻¹ +
          binaryBoundaryMass₁ μ p₂ (binaryBoundarySet p₂ p₁ tStar⁻¹) by
        rw [binaryMass₂_eq_binaryMass₁_inv p₁ p₂ hgt, hb_eq, binaryBoundaryMass₂_def,
          binaryBoundaryMass₁_def]]
      have htend_inv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] tStar) (𝓝[<] tStar⁻¹) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_inv₀ hgt.ne').continuousWithinAt, by
          filter_upwards [self_mem_nhdsWithin] with t ht; exact inv_strictAnti₀ hgt ht⟩
      refine ((tendsto_binaryMass_nhdsWithin_Iio_union hp₂ hp₁ tStar⁻¹).comp htend_inv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (binaryMass₂_eq_binaryMass₁_inv p₁ p₂ (hgt.trans ht)).symm

/-- Left-hand limit of `μ₁` at `tStar`: `lim_{t → tStar⁻} μ₁(t) = μ₁(tStar) + μ_{b,1}(tStar)`. -/
theorem tendsto_binaryMass₁_nhdsWithin_Iio {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) (tStar : ℝ) :
    Tendsto (binaryMass₁ μ p₁ p₂) (𝓝[<] tStar)
      (𝓝 (binaryMass₁ μ p₁ p₂ tStar +
        binaryBoundaryMass₁ μ p₁ (binaryBoundarySet p₁ p₂ tStar))) :=
  tendsto_binaryMass_nhdsWithin_Iio_union hp₁ hp₂ tStar

/-- Left-continuity of `μ₂` at `tStar`: `lim_{t → tStar⁻} μ₂(t) = μ₂(tStar)`. -/
theorem tendsto_binaryMass₂_nhdsWithin_Iio {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) (tStar : ℝ) :
    Tendsto (binaryMass₂ μ p₁ p₂) (𝓝[<] tStar) (𝓝 (binaryMass₂ μ p₁ p₂ tStar)) := by
  by_cases hle : tStar ≤ 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [binaryMass₂_def, binaryMass₂_def,
      binaryStrictSet₂_eq_empty_of_nonpos hp₁.nonneg hp₂.nonneg (ht.le.trans hle),
      binaryStrictSet₂_eq_empty_of_nonpos hp₁.nonneg hp₂.nonneg hle]
  · have hgt : 0 < tStar := lt_of_not_ge hle
    have htend_inv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[<] tStar) (𝓝[>] tStar⁻¹) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_inv₀ hgt.ne').continuousWithinAt, by
        filter_upwards [Ioo_mem_nhdsLT hgt] with t ht; exact inv_strictAnti₀ ht.1 ht.2⟩
    rw [binaryMass₂_eq_binaryMass₁_inv p₁ p₂ hgt]
    refine ((tendsto_binaryMass_nhdsWithin_Ioi_of hp₂ hp₁ tStar⁻¹).comp htend_inv).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hgt] with t ht
    exact (binaryMass₂_eq_binaryMass₁_inv p₁ p₂ ht.1).symm

private lemma binaryMass₁_eq_one_and_binaryMass₂_eq_one_of_null₁ {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    (hnull : 1 ≤ ∫ r in {r | p₁ r = 0}, p₂ r ∂μ) :
    binaryMass₁ μ p₁ p₂ 1 = 1 ∧ binaryMass₂ μ p₁ p₂ 1 = 1 := by
  let S0 : Set Γ := {r | p₁ r = 0}
  have hS0 : MeasurableSet S0 := measurableSet_eq_fun hp₁.measurable measurable_const
  have hS0_eq : ∫ r in S0, p₂ r ∂μ = 1 := le_antisymm (hp₂.setIntegral_le_one S0) hnull
  have hp2_ae : ∀ᵐ r ∂μ.restrict S0ᶜ, p₂ r = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp₂.nonneg) (hp₂.integrableOn _)).mp
      (by linarith [integral_add_compl hS0 hp₂.integrable, hp₂.integral_eq_one])
  refine ⟨le_antisymm (binaryMass₁_def μ p₁ p₂ 1 ▸ hp₁.setIntegral_le_one _) ?_,
    le_antisymm (binaryMass₂_def μ p₁ p₂ 1 ▸ hp₂.setIntegral_le_one _) ?_⟩
  · have hge : ∫ r in S0ᶜ, p₁ r ∂μ = 1 := by
      have h0 : ∫ r in S0, p₁ r ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ hr ↦ hr
      linarith [integral_add_compl hS0 hp₁.integrable, hp₁.integral_eq_one]
    have hle : ∫ r in S0ᶜ, p₁ r ∂μ ≤ ∫ r in binaryStrictSet₁ p₁ p₂ 1, p₁ r ∂μ := by
      refine setIntegral_mono_set (hp₁.integrableOn _) (ae_of_all _ hp₁.nonneg) ?_
      rw [ae_subset]
      refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp ((ae_restrict_iff' hS0.compl).mp hp2_ae))
      intro hmem; exact hr.2 ((mem_binaryStrictSet₁_iff p₁ p₂ 1 r).mpr
        (by simp [hmem hr.1, lt_of_le_of_ne (hp₁.nonneg r) (Ne.symm hr.1)]))
    rw [binaryMass₁_def]; linarith
  · let S0pos : Set Γ := S0 ∩ {r | 0 < p₂ r}
    have hS0pos : MeasurableSet S0pos :=
      hS0.inter (measurableSet_lt measurable_const hp₂.measurable)
    have hS0pos_eq : ∫ r in S0pos, p₂ r ∂μ = 1 := by
      have hdiff0 : ∫ r in S0 \ S0pos, p₂ r ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero
        fun r hr ↦ le_antisymm (not_lt.mp fun hpos ↦ hr.2 ⟨hr.1, hpos⟩) (hp₂.nonneg r)
      have hsplit := setIntegral_union disjoint_sdiff_self_right (hS0.diff hS0pos)
        (hp₂.integrableOn _) (hp₂.integrableOn _)
      rw [Set.union_sdiff_cancel inter_subset_left, hS0_eq, hdiff0,
        add_zero] at hsplit; exact hsplit.symm
    have hle : ∫ r in S0pos, p₂ r ∂μ ≤ ∫ r in binaryStrictSet₂ p₁ p₂ 1, p₂ r ∂μ :=
      setIntegral_mono_set (hp₂.integrableOn _) (ae_of_all _ hp₂.nonneg)
        (Filter.Eventually.of_forall fun r hr ↦ (mem_binaryStrictSet₂_iff p₁ p₂ 1 r).mpr
          (by rw [one_mul, show p₁ r = 0 from hr.1]; exact hr.2))
    rw [binaryMass₂_def]; linarith

/-- **Lemma 2 Threshold Existence**: For any conditional PDFs `p₁, p₂`, there exists `tStar > 0`
where `Δ(tStar)` straddles `0` across `binaryBoundarySet p₁ p₂ tStar`. -/
theorem exists_binary_waterLevel_threshold {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    ∃ tStar : ℝ, 0 < tStar ∧
      binaryMass₁ μ p₁ p₂ tStar ≤
        binaryMass₂ μ p₁ p₂ tStar +
          binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar) ∧
      binaryMass₂ μ p₁ p₂ tStar ≤
        binaryMass₁ μ p₁ p₂ tStar +
          binaryBoundaryMass₁ μ p₁ (binaryBoundarySet p₁ p₂ tStar) := by
  have hof1 : binaryMass₁ μ p₁ p₂ 1 = 1 → binaryMass₂ μ p₁ p₂ 1 = 1 →
      binaryMass₁ μ p₁ p₂ 1 ≤ binaryMass₂ μ p₁ p₂ 1 +
        binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ 1) ∧
      binaryMass₂ μ p₁ p₂ 1 ≤ binaryMass₁ μ p₁ p₂ 1 +
        binaryBoundaryMass₁ μ p₁ (binaryBoundarySet p₁ p₂ 1) := fun h1 h2 ↦
    ⟨by rw [h1, h2, binaryBoundaryMass₂_def]
        linarith [hp₂.setIntegral_nonneg (binaryBoundarySet p₁ p₂ 1)],
     by rw [h1, h2, binaryBoundaryMass₁_def]
        linarith [hp₁.setIntegral_nonneg (binaryBoundarySet p₁ p₂ 1)]⟩
  by_cases hc0 : 1 ≤ ∫ r in {r | p₁ r = 0}, p₂ r ∂μ
  · obtain ⟨hm1, hm2⟩ := binaryMass₁_eq_one_and_binaryMass₂_eq_one_of_null₁ hp₁ hp₂ hc0
    exact ⟨1, one_pos, hof1 hm1 hm2⟩
  · by_cases hcinf : 1 ≤ ∫ r in {r | p₂ r = 0}, p₁ r ∂μ
    · obtain ⟨hswap1, hswap2⟩ := binaryMass₁_eq_one_and_binaryMass₂_eq_one_of_null₁ hp₂ hp₁ hcinf
      have hm1_inv : binaryMass₂ μ p₂ p₁ 1 = binaryMass₁ μ p₁ p₂ 1 := by
        simpa only [inv_one] using binaryMass₂_eq_binaryMass₁_inv p₂ p₁ one_pos
      have hm1 : binaryMass₁ μ p₁ p₂ 1 = 1 := hm1_inv.symm.trans hswap2
      have hm2 : binaryMass₂ μ p₁ p₂ 1 = 1 :=
        (binaryMass₂_eq_binaryMass₁_inv p₁ p₂ one_pos).trans (by rw [inv_one]; exact hswap1)
      exact ⟨1, one_pos, hof1 hm1 hm2⟩
    · push Not at hc0 hcinf
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).mp <|
        (tendsto_binaryMassDiff_nhdsWithin_zero hp₁ hp₂).eventually (Ioi_mem_nhds (sub_pos.mpr hc0))
      let a : ℝ := δ / 2; have ha_pos : 0 < a := half_pos hδ_pos
      have ha_diff : 0 < binaryMassDiff μ p₁ p₂ a := hδ_prop ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ha_pos]
        exact half_lt_self hδ_pos, ha_pos⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp <|
        (tendsto_binaryMassDiff_atTop hp₁ hp₂).eventually (Iio_mem_nhds (sub_neg.mpr hcinf))
      let S : Set ℝ := {t : ℝ | 0 < t ∧ 0 ≤ binaryMassDiff μ p₁ p₂ t}
      have hS_ne : S.Nonempty := ⟨a, ha_pos, ha_diff.le⟩
      have hS_bdd : BddAbove S := ⟨max M 1, fun t ht ↦ by
        by_contra hgt; push Not at hgt; exact (hM t ((le_max_left M 1).trans hgt.le)).not_ge ht.2⟩
      let tStar : ℝ := sSup S
      have htStar_pos : 0 < tStar := lt_of_lt_of_le ha_pos (le_csSup hS_bdd ⟨ha_pos, ha_diff.le⟩)
      refine ⟨tStar, htStar_pos, ?_, ?_⟩
      · refine le_of_tendsto_of_tendsto (tendsto_binaryMass₁_nhdsWithin_Ioi hp₁ hp₂ tStar)
          (tendsto_binaryMass₂_nhdsWithin_Ioi hp₁ hp₂ tStar) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_neg : binaryMassDiff μ p₁ p₂ t < 0 := by
          by_contra hge; push Not at hge
          exact ht.not_ge (le_csSup hS_bdd ⟨htStar_pos.trans ht, hge⟩)
        rw [binaryMassDiff_def] at ht_neg; linarith
      · refine le_of_tendsto_of_tendsto (tendsto_binaryMass₂_nhdsWithin_Iio hp₁ hp₂ tStar)
          (tendsto_binaryMass₁_nhdsWithin_Iio hp₁ hp₂ tStar) ?_
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ⟨ht0, ht_lt⟩
        obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hS_ne ht_lt
        have hge0 := hsS.2.trans (binaryMassDiff_antitone hp₁ hp₂ ht0.le hts.le)
        rw [binaryMassDiff_def] at hge0; linarith

/-- **Unconditional Lemma 2**: Balanced water-leveling partitions exist on any `σ`-finite
atomless `(Γ, μ)` for all `p₁, p₂`. -/
theorem exists_binary_waterLevel_optimal {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    [SigmaFinite μ] [IsAtomless μ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) :
    ∃ (tStar : ℝ) (B₁ B₂ : Set Γ),
      0 < tStar ∧ MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧
      B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar ∧
      binaryMass₁ μ p₁ p₂ tStar + binaryBoundaryMass₁ μ p₁ B₁ =
        binaryMass₂ μ p₁ p₂ tStar + binaryBoundaryMass₂ μ p₂ B₂ ∧
      let UStar := binaryPartition p₁ p₂ tStar B₁ B₂
      let p : Fin 2 → Γ → ℝ := ![p₁, p₂]
      (confusionMatrix μ p UStar).IsSymm ∧
        ∀ U' : Fin 2 → Set Γ, IsMeasurablePartition U' →
          maxGershgorinRadius (confusionMatrix μ p UStar) ≤
            maxGershgorinRadius (confusionMatrix μ p U') := by
  obtain ⟨tStar, htStar, hle₁, hle₂⟩ := exists_binary_waterLevel_threshold hp₁ hp₂
  obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hcov, hbal⟩ :=
    exists_balanced_boundary_partition hp₁ hp₂ tStar hle₁ hle₂
  exact ⟨tStar, B₁, B₂, htStar, hB₁, hB₂, hdisj, hcov, hbal,
    waterLeveling_minimizes_maxGershgorinRadius hp₁ hp₂ htStar hB₁ hB₂ hdisj hcov hbal⟩

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is atomless for every `n ≠ 0`. -/
theorem isAtomless_volume_euclideanSpace (n : ℕ) [NeZero n] :
    IsAtomless (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  isAtomless_iff_nullSingletonClass.mpr inferInstance

private lemma isCondPDF_indicator_Icc_unit {a b : ℝ} (hab : b - a = 1) :
    IsCondPDF volume ((Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) := by
  rw [isCondPDF_iff]
  refine ⟨measurable_const.indicator measurableSet_Icc,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc, hab, max_eq_left zero_le_one]

private lemma setIntegral_indicator_Icc_unit (s : Set ℝ) (a b : ℝ) :
    ∫ x in s, (Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) x =
      volume.real (s ∩ Set.Icc a b) := by
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]

/-- Unconditional joint-hypothesis non-vacuity witness on `ℝ` (`volume`). -/
theorem exists_binary_waterLevel_optimal_witness :
    ∃ (p₁ p₂ : ℝ → ℝ), IsCondPDF volume p₁ ∧ IsCondPDF volume p₂ ∧
      ∃ (tStar : ℝ) (B₁ B₂ : Set ℝ),
        0 < tStar ∧ MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧
        B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar ∧
        binaryMass₁ volume p₁ p₂ tStar + binaryBoundaryMass₁ volume p₁ B₁ =
          binaryMass₂ volume p₁ p₂ tStar + binaryBoundaryMass₂ volume p₂ B₂ ∧
        let UStar := binaryPartition p₁ p₂ tStar B₁ B₂
        let p : Fin 2 → ℝ → ℝ := ![p₁, p₂]
        (confusionMatrix volume p UStar).IsSymm ∧
          maxGershgorinRadius (confusionMatrix volume p UStar) < 1 / 2 ∧
          ∀ U' : Fin 2 → Set ℝ, IsMeasurablePartition U' →
            maxGershgorinRadius (confusionMatrix volume p UStar) ≤
              maxGershgorinRadius (confusionMatrix volume p U') := by
  let p₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  let p₂ : ℝ → ℝ := (Set.Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ 1)
  have hp₁ : IsCondPDF volume p₁ := isCondPDF_indicator_Icc_unit (by norm_num)
  have hp₂ : IsCondPDF volume p₂ := isCondPDF_indicator_Icc_unit (by norm_num)
  let B₁ : Set ℝ := binaryBoundarySet p₁ p₂ 1 ∩ Set.Iic (3 / 4 : ℝ)
  let B₂ : Set ℝ := binaryBoundarySet p₁ p₂ 1 \ Set.Iic (3 / 4 : ℝ)
  have hDb := measurableSet_binaryBoundarySet' hp₁.measurable hp₂.measurable 1
  have hB₁ : MeasurableSet B₁ := hDb.inter measurableSet_Iic
  have hB₂ : MeasurableSet B₂ := hDb.diff measurableSet_Iic
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  have hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ 1 := by
    ext x; simp only [B₁, B₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hmem₁ : ∀ {x}, x ∈ Set.Icc (0 : ℝ) 1 ↔ p₁ x = 1 := fun {x} ↦
    ⟨fun h ↦ Set.indicator_of_mem h _, fun h ↦ by
      by_contra hnm; dsimp [p₁] at h; rw [Set.indicator_of_notMem hnm] at h; norm_num at h⟩
  have hmem₂ : ∀ {x}, x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ↔ p₂ x = 1 := fun {x} ↦
    ⟨fun h ↦ Set.indicator_of_mem h _, fun h ↦ by
      by_contra hnm; dsimp [p₂] at h; rw [Set.indicator_of_notMem hnm] at h; norm_num at h⟩
  have hnot₁ : ∀ {x}, x ∉ Set.Icc (0 : ℝ) 1 → p₁ x = 0 := fun h ↦ Set.indicator_of_notMem h _
  have hnot₂ : ∀ {x}, x ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) → p₂ x = 0 :=
    fun h ↦ Set.indicator_of_notMem h _
  have hm₁ : binaryMass₁ volume p₁ p₂ 1 = 1 / 2 := by
    have hs₁ : binaryStrictSet₁ p₁ p₂ 1 = Set.Ico 0 (1 / 2) := by
      ext x; rw [mem_binaryStrictSet₁_iff, one_mul, Set.mem_Ico]
      refine ⟨fun hlt ↦ ?_, fun ⟨hx0, hx12⟩ ↦ ?_⟩
      · have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := by
          by_contra hnm; exact (hp₂.nonneg x).not_gt (hnot₁ hnm ▸ hlt)
        refine ⟨hx1.1, lt_of_not_ge fun hx12 ↦ ?_⟩
        rw [hmem₁.mp hx1, hmem₂.mp ⟨hx12, by linarith [hx1.2]⟩] at hlt; exact lt_irrefl 1 hlt
      · rw [hmem₁.mp ⟨hx0, by linarith⟩, hnot₂ fun h ↦ by linarith [h.1]]; exact zero_lt_one
    have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    rw [binaryMass₁_def, hs₁, setIntegral_indicator_Icc_unit _ 0 1, inter_eq_left.mpr hsub,
      Real.volume_real_Ico, max_eq_left (by norm_num)]; norm_num
  have hm₂ : binaryMass₂ volume p₁ p₂ 1 = 1 / 2 := by
    have hs₂ : binaryStrictSet₂ p₁ p₂ 1 = Set.Ioc 1 (3 / 2) := by
      ext x; rw [mem_binaryStrictSet₂_iff, one_mul, Set.mem_Ioc]
      refine ⟨fun hlt ↦ ?_, fun ⟨hx1, hx32⟩ ↦ ?_⟩
      · have hx2 : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
          by_contra hnm; exact (hp₁.nonneg x).not_gt (hnot₂ hnm ▸ hlt)
        refine ⟨lt_of_not_ge fun hx1' ↦ ?_, hx2.2⟩
        rw [hmem₁.mp ⟨by linarith [hx2.1], hx1'⟩, hmem₂.mp hx2] at hlt; exact lt_irrefl 1 hlt
      · rw [hnot₁ fun h ↦ by linarith [h.2], hmem₂.mp ⟨by linarith, hx32⟩]; exact zero_lt_one
    have hsub : Set.Ioc (1 : ℝ) (3 / 2) ⊆ Set.Icc (1 / 2) (3 / 2) :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [binaryMass₂_def, hs₂, setIntegral_indicator_Icc_unit _ (1 / 2) (3 / 2),
      inter_eq_left.mpr hsub, Real.volume_real_Ioc, max_eq_left (by norm_num)]; norm_num
  have hbm₁ : binaryBoundaryMass₁ volume p₁ B₁ = 1 / 4 := by
    have hb₁ : B₁ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2) (3 / 4) := by
      ext x; simp only [B₁, Set.mem_inter_iff, mem_binaryBoundarySet_iff, one_mul, Set.mem_Iic]
      refine ⟨fun ⟨⟨heq, hx34⟩, hx1⟩ ↦ ⟨(hmem₂.mpr (heq.symm.trans (hmem₁.mp hx1))).1, hx34⟩,
        fun ⟨hx12, hx34⟩ ↦ ⟨⟨(hmem₁.mp ⟨by linarith, by linarith⟩).trans
          (hmem₂.mp ⟨hx12, by linarith⟩).symm, hx34⟩, ⟨by linarith, by linarith⟩⟩⟩
    rw [binaryBoundaryMass₁_def, setIntegral_indicator_Icc_unit _ 0 1, hb₁, Real.volume_real_Icc,
      max_eq_left (by norm_num)]; norm_num
  have hbm₂ : binaryBoundaryMass₂ volume p₂ B₂ = 1 / 4 := by
    have hb₂ : B₂ ∩ Set.Icc (1 / 2 : ℝ) (3 / 2) = Set.Ioc (3 / 4) 1 := by
      ext x; simp only [B₂, Set.mem_inter_iff, Set.mem_sdiff, mem_binaryBoundarySet_iff, one_mul,
        Set.mem_Iic, Set.mem_Ioc]
      refine ⟨fun ⟨⟨heq, hx34⟩, hx2⟩ ↦ ⟨lt_of_not_ge hx34,
          (hmem₁.mpr (heq.trans (hmem₂.mp hx2))).2⟩,
        fun ⟨hx34, hx1⟩ ↦ ⟨⟨(hmem₁.mp ⟨by linarith, hx1⟩).trans
          (hmem₂.mp ⟨by linarith, by linarith⟩).symm, not_le_of_gt hx34⟩,
          ⟨by linarith, by linarith⟩⟩⟩
    rw [binaryBoundaryMass₂_def, setIntegral_indicator_Icc_unit _ (1 / 2) (3 / 2), hb₂,
      Real.volume_real_Ioc, max_eq_left (by norm_num)]; norm_num
  have hbal : binaryMass₁ volume p₁ p₂ 1 + binaryBoundaryMass₁ volume p₁ B₁ =
      binaryMass₂ volume p₁ p₂ 1 + binaryBoundaryMass₂ volume p₂ B₂ := by linarith
  obtain ⟨hsymm, hopt⟩ :=
    waterLeveling_minimizes_maxGershgorinRadius hp₁ hp₂ one_pos hB₁ hB₂ hdisj hcov hbal
  refine ⟨p₁, p₂, hp₁, hp₂, 1, B₁, B₂, one_pos, hB₁, hB₂, hdisj, hcov, hbal, hsymm, ?_, hopt⟩
  rw [maxGershgorinRadius_lt_iff]
  intro j; fin_cases j <;> rw [gershgorinColRadius_apply]
  · change 1 - confusionMatrix volume ![p₁, p₂] (binaryPartition p₁ p₂ 1 B₁ B₂) 0 0 < 1 / 2
    simp only [confusionMatrix_apply, binaryPartition_zero, Matrix.cons_val_zero, binaryDomain₁_def]
    rw [setIntegral_union ((disjoint_binaryStrictSet_boundary' p₁ p₂ 1).1.mono_right
      inter_subset_left) hB₁ (hp₁.integrableOn _) (hp₁.integrableOn _), ← binaryMass₁_def,
      ← binaryBoundaryMass₁_def, hm₁, hbm₁]; norm_num
  · change 1 - confusionMatrix volume ![p₁, p₂] (binaryPartition p₁ p₂ 1 B₁ B₂) 1 1 < 1 / 2
    simp only [confusionMatrix_apply, binaryPartition_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, binaryDomain₂_def]
    rw [setIntegral_union ((disjoint_binaryStrictSet_boundary' p₁ p₂ 1).2.mono_right sdiff_subset)
      hB₂ (hp₂.integrableOn _) (hp₂.integrableOn _), ← binaryMass₂_def, ← binaryBoundaryMass₂_def,
      hm₂, hbm₂]; norm_num

end Papers.arxiv_2508_01065
