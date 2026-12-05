module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Topology.CompactOpen

import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Compactly Supported Regular Borel Signed Measures $M_c(Z)$

This module constructs the locally convex dual carrier $M_c(Z)$ of regular Borel signed measures
with compact support on a topological space $Z$, together with the Riesz--Markov--Kakutani
representation on compact Hausdorff spaces, total variation norm `tvNorm`, support predicate
`SupportedIn`, canonical pairing `measurePairing` with $C(Z, \mathbb{R})$, and weak$^*$ topology
`weakStarTopology` used in Section 5 of Gabriyelyan and Reznichenko
(*Functions on products $X \times Y$ with applications to Ascoli spaces, $k_{\mathbb{R}}$-spaces
and $s_{\mathbb{R}}$-spaces*, `arXiv:2507.09670`).

## Main declarations

- `Papers.arxiv_2507_09670.IsRegularSignedMeasure` and
  `Papers.arxiv_2507_09670.exists_regular_radonSignedMeasure_eq`: Riesz--Markov--Kakutani
  representation of continuous linear functionals on $C(K, \mathbb{R})$ for compact Hausdorff $K$.
- `Papers.arxiv_2507_09670.CompactlySupportedRadonMeasure`: regular Borel signed measures on $Z$
  with compact support ($M_c(Z)$), equipped with its real vector space structure, `tvNorm`,
  `SupportedIn`, `measurePairing`, and `weakStarTopology`.
-/

public section

namespace Papers.arxiv_2507_09670

universe u

open TopologicalSpace Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Pointwise ZeroAtInfty

noncomputable section

/-! ### 1. Regular signed Borel measures and compact Hausdorff Riesz–Markov–Kakutani -/

section RegularSignedMeasures

/-- Subtype measurable space on `K : Set Z` induced by `borel Z`. -/
abbrev borelSub (Z : Type*) [TopologicalSpace Z] (K : Set Z) : MeasurableSpace K :=
  @Subtype.instMeasurableSpace Z (fun x ↦ x ∈ K) (borel Z)

/-- A signed measure on a topological space is inner regular if both Jordan parts are inner
regular for compact sets on finite-measure sets. -/
@[expose] def IsRegularSignedMeasure {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : SignedMeasure α) : Prop :=
  μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop ∧
    μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop

private lemma isRegularSignedMeasure_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α] :
    IsRegularSignedMeasure (0 : SignedMeasure α) := by
  simp only [IsRegularSignedMeasure, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]
  exact ⟨inferInstance, inferInstance⟩

private lemma isRegularSignedMeasure_neg {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : SignedMeasure α} (hμ : IsRegularSignedMeasure μ) :
    IsRegularSignedMeasure (-μ) := by
  simp only [IsRegularSignedMeasure, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]
  exact ⟨hμ.2, hμ.1⟩

private lemma innerRegularCompactLTTop_smul {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} (hμ : μ.InnerRegularCompactLTTop) {a : ℝ≥0∞}
    (ha : a ≠ ⊤) :
    (a • μ).InnerRegularCompactLTTop := by
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  rw [smul_apply, smul_eq_mul] at hr
  have ha0 : a ≠ 0 := by rintro rfl; simp at hr
  have hμA_ne : μ A ≠ ⊤ := fun htop ↦
    hA.2 (by rw [smul_apply, smul_eq_mul, htop, ENNReal.mul_top ha0])
  obtain ⟨K, hKA, hKc, hKm⟩ := hμ.innerRegular ⟨hA.1, hμA_ne⟩ (r / a)
    ((ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha)).mpr (by simpa [mul_comm] using hr))
  refine ⟨K, hKA, hKc, ?_⟩
  rw [smul_apply, smul_eq_mul, mul_comm]
  exact (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha)).mp hKm

private lemma innerRegularCompactLTTop_add {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁.InnerRegularCompactLTTop) (h₂ : μ₂.InnerRegularCompactLTTop) :
    (μ₁ + μ₂).InnerRegularCompactLTTop := by
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  rw [add_apply] at hr
  have h1_lt : μ₁ A < ⊤ := measure_lt_top μ₁ A
  have h2_lt : μ₂ A < ⊤ := measure_lt_top μ₂ A
  obtain ⟨r₁, hr₁, r₂, hr₂, hsum⟩ :
      ∃ r₁ ≤ μ₁ A, ∃ r₂ ≤ μ₂ A,
        r < r₁ + r₂ ∧ (μ₁ A ≠ 0 → r₁ < μ₁ A) ∧ (μ₂ A ≠ 0 → r₂ < μ₂ A) := by
    by_cases hμ₁0 : μ₁ A = 0
    · rw [hμ₁0, zero_add] at hr; obtain ⟨r₂, hr₂r, hr₂⟩ := exists_between hr
      exact ⟨0, by simp [hμ₁0], r₂, hr₂.le, by simpa using hr₂r,
        fun h ↦ False.elim (h hμ₁0), fun _ ↦ hr₂⟩
    · by_cases hμ₂0 : μ₂ A = 0
      · rw [hμ₂0, add_zero] at hr; obtain ⟨r₁, hr₁r, hr₁⟩ := exists_between hr
        exact ⟨r₁, hr₁.le, 0, by simp [hμ₂0], by simpa using hr₁r,
          fun _ ↦ hr₁, fun h ↦ False.elim (h hμ₂0)⟩
      · obtain ⟨t, htr, ht⟩ := exists_between hr
        let δ : ℝ≥0∞ := min ((μ₁ A + μ₂ A - t) / 3) (min (μ₁ A / 2) (μ₂ A / 2))
        have hδpos : 0 < δ := lt_min (ENNReal.div_pos (tsub_pos_of_lt ht).ne' (by norm_num))
          (lt_min (ENNReal.div_pos hμ₁0 (by norm_num)) (ENNReal.div_pos hμ₂0 (by norm_num)))
        have hδ1 : δ < μ₁ A :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (ENNReal.half_lt_self hμ₁0 h1_lt.ne)
        have hδ2 : δ < μ₂ A :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
            (ENNReal.half_lt_self hμ₂0 h2_lt.ne)
        refine ⟨μ₁ A - δ, tsub_le_self, μ₂ A - δ, tsub_le_self, ?_,
          fun _ ↦ ENNReal.sub_lt_self h1_lt.ne hμ₁0 hδpos.ne',
          fun _ ↦ ENNReal.sub_lt_self h2_lt.ne hμ₂0 hδpos.ne'⟩
        have hfin : μ₁ A + μ₂ A - t ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1_lt.ne, h2_lt.ne⟩) tsub_le_self
        have h2δ : 2 * δ < μ₁ A + μ₂ A - t := by
          calc 2 * δ ≤ 2 * ((μ₁ A + μ₂ A - t) / 3) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = ((μ₁ A + μ₂ A - t) * 2) / 3 := by rw [mul_comm, ENNReal.mul_div_right_comm]
            _ < μ₁ A + μ₂ A - t := ENNReal.div_lt_of_lt_mul
                (ENNReal.mul_lt_mul_right (tsub_pos_of_lt ht).ne' hfin
                  (by norm_num : (2 : ℝ≥0∞) < 3))
        have heq : (μ₁ A - δ) + (μ₂ A - δ) + 2 * δ = μ₁ A + μ₂ A := by
          calc (μ₁ A - δ) + (μ₂ A - δ) + 2 * δ
              = (μ₁ A - δ) + ((μ₂ A - δ) + δ + δ) := by rw [two_mul]; ac_rfl
            _ = (μ₁ A - δ) + (μ₂ A + δ) := by rw [tsub_add_cancel_of_le hδ2.le]
            _ = ((μ₁ A - δ) + δ) + μ₂ A := by ac_rfl
            _ = μ₁ A + μ₂ A := by rw [tsub_add_cancel_of_le hδ1.le]
        have hlt_sum : r + 2 * δ < (μ₁ A - δ) + (μ₂ A - δ) + 2 * δ := by
          rw [heq]
          exact (ENNReal.add_lt_add_right (ne_top_of_lt h2δ) htr).trans
            ((ENNReal.add_lt_add_left (ne_top_of_lt ht) h2δ).trans_eq
              (add_tsub_cancel_of_le ht.le))
        exact (ENNReal.add_lt_add_iff_right
          (ENNReal.mul_ne_top (by norm_num) (ne_top_of_lt (hδ1.trans h1_lt)))).mp hlt_sum
  have hex₁ : ∃ K₁ ⊆ A, IsCompact K₁ ∧ r₁ ≤ μ₁ K₁ := by
    by_cases hμ₁0 : μ₁ A = 0
    · exact ⟨∅, empty_subset _, isCompact_empty, by simpa [hμ₁0] using hr₁⟩
    · obtain ⟨K₁, hK₁A, hK₁c, hK₁m⟩ := h₁.innerRegular ⟨hA.1, h1_lt.ne⟩ r₁ (hsum.2.1 hμ₁0)
      exact ⟨K₁, hK₁A, hK₁c, hK₁m.le⟩
  have hex₂ : ∃ K₂ ⊆ A, IsCompact K₂ ∧ r₂ ≤ μ₂ K₂ := by
    by_cases hμ₂0 : μ₂ A = 0
    · exact ⟨∅, empty_subset _, isCompact_empty, by simpa [hμ₂0] using hr₂⟩
    · obtain ⟨K₂, hK₂A, hK₂c, hK₂m⟩ := h₂.innerRegular ⟨hA.1, h2_lt.ne⟩ r₂ (hsum.2.2 hμ₂0)
      exact ⟨K₂, hK₂A, hK₂c, hK₂m.le⟩
  obtain ⟨K₁, hK₁A, hK₁c, hK₁m⟩ := hex₁
  obtain ⟨K₂, hK₂A, hK₂c, hK₂m⟩ := hex₂
  refine ⟨K₁ ∪ K₂, union_subset hK₁A hK₂A, hK₁c.union hK₂c, ?_⟩
  rw [add_apply]
  exact hsum.1.trans_le (add_le_add (hK₁m.trans (measure_mono subset_union_left))
    (hK₂m.trans (measure_mono subset_union_right)))

private lemma innerRegularCompactLTTop_of_le_finite {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {ν ρ : Measure α} [IsFiniteMeasure ρ]
    (hρ : ρ.InnerRegularCompactLTTop) (hle : ν ≤ ρ) :
    ν.InnerRegularCompactLTTop := by
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  have hρA_lt : ρ A < ⊤ := measure_lt_top ρ A
  have hνA_lt : ν A < ⊤ := lt_of_le_of_lt (hle A) hρA_lt
  have hdiff_pos : 0 < ν A - r := tsub_pos_of_lt hr
  have hdiff_ne : ν A - r ≠ ⊤ := ne_top_of_le_ne_top hνA_lt.ne tsub_le_self
  have hρA0 : ρ A ≠ 0 := fun h0 ↦ by
    have : ν A = 0 := nonpos_iff_eq_zero.mp (h0 ▸ hle A)
    rw [this] at hr; exact not_lt_zero hr
  let δ : ℝ≥0∞ := min ((ν A - r) / 2) (ρ A / 2)
  have hδpos : 0 < δ :=
    lt_min (ENNReal.div_pos hdiff_pos.ne' (by norm_num)) (ENNReal.div_pos hρA0 (by norm_num))
  have hδ_lt_ρ : δ < ρ A := (min_le_right _ _).trans_lt (ENNReal.half_lt_self hρA0 hρA_lt.ne)
  obtain ⟨K, hKA, hKc, hKm⟩ := hρ.innerRegular ⟨hA.1, hρA_lt.ne⟩ (ρ A - δ)
    (ENNReal.sub_lt_self hρA_lt.ne hρA0 hδpos.ne')
  refine ⟨K, hKA, hKc, ?_⟩
  have hsplit_ρ : ρ K + ρ (A \ K) = ρ A := by
    calc ρ K + ρ (A \ K) = ρ (A \ K) + ρ (A ∩ K) := by rw [add_comm, inter_eq_right.mpr hKA]
      _ = ρ A := measure_sdiff_add_inter A hKc.isClosed.measurableSet
  have hAK_lt : ρ (A \ K) < δ := by
    have h1 : ρ A - δ + ρ (A \ K) < ρ A - δ + δ := by
      rw [tsub_add_cancel_of_le hδ_lt_ρ.le]
      nth_rw 2 [← hsplit_ρ]
      exact (ENNReal.add_lt_add_iff_right (ne_top_of_lt (measure_lt_top ρ (A \ K)))).mpr hKm
    exact (ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top hρA_lt.ne tsub_le_self)).mp h1
  have hsplit_ν : ν K + ν (A \ K) = ν A := by
    calc ν K + ν (A \ K) = ν (A \ K) + ν (A ∩ K) := by rw [add_comm, inter_eq_right.mpr hKA]
      _ = ν A := measure_sdiff_add_inter A hKc.isClosed.measurableSet
  have hνAK_lt : ν (A \ K) < ν A - r :=
    (hle (A \ K)).trans_lt (hAK_lt.trans ((min_le_left _ _).trans_lt
      (ENNReal.half_lt_self hdiff_pos.ne' hdiff_ne)))
  have hlt1 : r + ν (A \ K) < ν K + ν (A \ K) := by
    rw [hsplit_ν]
    exact ((ENNReal.add_lt_add_iff_left (ne_top_of_lt hr)).mpr hνAK_lt).trans_eq
      (add_tsub_cancel_of_le hr.le)
  exact (ENNReal.add_lt_add_iff_right
    (ne_top_of_lt (lt_of_le_of_lt (hle (A \ K)) (measure_lt_top ρ (A \ K))))).mp hlt1

private lemma isRegularSignedMeasure_of_bounds {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : SignedMeasure α}
    {ρ₁ ρ₂ : Measure α} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h₁ : ρ₁.InnerRegularCompactLTTop) (h₂ : ρ₂.InnerRegularCompactLTTop)
    (hpos : ∀ A, MeasurableSet A → μ A ≤ ρ₁.real A)
    (hneg : ∀ A, MeasurableSet A → -μ A ≤ ρ₂.real A) :
    IsRegularSignedMeasure μ := by
  obtain ⟨I, hI, hIpos, hIneg, hpos_eq, hneg_eq⟩ := μ.toJordanDecomposition_spec
  have hle_meas (ν ρ : Measure α) (h : ∀ s, MeasurableSet s → ν s ≤ ρ s) : ν ≤ ρ := fun A ↦
    (measure_mono (subset_toMeasurable ρ A)).trans
      ((h _ (measurableSet_toMeasurable ρ A)).trans_eq (measure_toMeasurable A))
  refine ⟨innerRegularCompactLTTop_of_le_finite h₁ (hpos_eq ▸ hle_meas _ _ fun s hs ↦ ?_),
    innerRegularCompactLTTop_of_le_finite h₂ (hneg_eq ▸ hle_meas _ _ fun s hs ↦ ?_)⟩
  · rw [SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hs]
    have h1 := (hpos (I ∩ s) (hI.inter hs)).trans (measureReal_mono inter_subset_right)
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_eq_coe_nnreal]
    exact ENNReal.ofReal_le_of_le_toReal h1
  · rw [SignedMeasure.toMeasureOfLEZero_apply _ _ _ hs]
    have h1 := (hneg (Iᶜ ∩ s) (hI.compl.inter hs)).trans (measureReal_mono inter_subset_right)
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_eq_coe_nnreal]
    exact ENNReal.ofReal_le_of_le_toReal h1

private lemma isRegularSignedMeasure_add {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ ν : SignedMeasure α}
    (hμ : IsRegularSignedMeasure μ) (hν : IsRegularSignedMeasure ν) :
    IsRegularSignedMeasure (μ + ν) := by
  refine isRegularSignedMeasure_of_bounds
    (innerRegularCompactLTTop_add hμ.1 hν.1) (innerRegularCompactLTTop_add hμ.2 hν.2) ?_ ?_
  · intro A hA
    rw [add_apply, measureReal_add_apply,
      μ.apply_eq_posPart_real_sub_negPart_real hA, ν.apply_eq_posPart_real_sub_negPart_real hA]
    linarith [show (0 : ℝ) ≤ μ.toJordanDecomposition.negPart.real A from measureReal_nonneg,
      show (0 : ℝ) ≤ ν.toJordanDecomposition.negPart.real A from measureReal_nonneg]
  · intro A hA
    rw [add_apply, measureReal_add_apply,
      μ.apply_eq_posPart_real_sub_negPart_real hA, ν.apply_eq_posPart_real_sub_negPart_real hA]
    linarith [show (0 : ℝ) ≤ μ.toJordanDecomposition.posPart.real A from measureReal_nonneg,
      show (0 : ℝ) ≤ ν.toJordanDecomposition.posPart.real A from measureReal_nonneg]

private lemma isRegularSignedMeasure_smul {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (c : ℝ) {μ : SignedMeasure α}
    (hμ : IsRegularSignedMeasure μ) :
    IsRegularSignedMeasure (c • μ) := by
  let ρ := ENNReal.ofReal |c| • (μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart)
  have hfin_ρ : IsFiniteMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul, add_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
  have hρ_reg : ρ.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_smul (innerRegularCompactLTTop_add hμ.1 hμ.2) ENNReal.ofReal_ne_top
  have habs_bd (A : Set α) (hA : MeasurableSet A) : |(c • μ) A| ≤ ρ.real A := by
    rw [smul_apply, smul_eq_mul, abs_mul, measureReal_def, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), ← measureReal_def,
      measureReal_add_apply, μ.apply_eq_posPart_real_sub_negPart_real hA]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ μ.toJordanDecomposition.posPart.real A from
      measureReal_nonneg, show (0 : ℝ) ≤ μ.toJordanDecomposition.negPart.real A from
      measureReal_nonneg]
  exact isRegularSignedMeasure_of_bounds hρ_reg hρ_reg
    (fun A hA ↦ (le_abs_self _).trans (habs_bd A hA))
    (fun A hA ↦ (neg_le_abs _).trans (habs_bd A hA))

private lemma toJordanDecomposition_map_of_comap {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (hm_eq : ‹MeasurableSpace α› = ‹MeasurableSpace β›.comap f) (μ : SignedMeasure α) :
    (SignedMeasure.toJordanDecomposition (μ.map f)).posPart =
        μ.toJordanDecomposition.posPart.map f ∧
      (SignedMeasure.toJordanDecomposition (μ.map f)).negPart =
        μ.toJordanDecomposition.negPart.map f := by
  obtain ⟨I, hI, hIpos, hIneg⟩ := μ.toJordanDecomposition.mutuallySingular
  obtain ⟨S, hS, rfl⟩ : MeasurableSet[‹MeasurableSpace β›.comap f] I := hm_eq ▸ hI
  let j : JordanDecomposition β :=
    { posPart := μ.toJordanDecomposition.posPart.map f
      negPart := μ.toJordanDecomposition.negPart.map f
      mutuallySingular := ⟨S, hS, by rw [Measure.map_apply hf hS]; exact hIpos,
        by rw [Measure.map_apply hf hS.compl]; exact hIneg⟩ }
  have hj_eq : (μ.map f : SignedMeasure β) = j.toSignedMeasure := by
    ext A hA
    rw [VectorMeasure.map_apply _ hf hA, ← μ.toSignedMeasure_toJordanDecomposition]
    simp only [j, JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable (hf hA),
      Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def, Measure.map_apply hf hA]
  have hjd := SignedMeasure.toJordanDecomposition_eq hj_eq
  exact ⟨congrArg JordanDecomposition.posPart hjd, congrArg JordanDecomposition.negPart hjd⟩

private lemma isRegularSignedMeasure_map_subtypeVal {Z : Type*} [TopologicalSpace Z]
    {K : Set Z} {ν : @SignedMeasure K (borelSub Z K)}
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K) ν) :
    let _ : MeasurableSpace Z := borel Z
    @IsRegularSignedMeasure Z _ (borel Z) (VectorMeasure.map ν Subtype.val) := by
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
  obtain ⟨hp, hn⟩ := toJordanDecomposition_map_of_comap measurable_subtype_coe rfl ν
  have hpK : ν.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν.1
  have hnK : ν.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν.2
  exact ⟨hp ▸ hpK.map_of_continuous continuous_subtype_val,
    hn ▸ hnK.map_of_continuous continuous_subtype_val⟩

/-- Positive-part upper envelope `p(f) = sup {φ g | 0 ≤ g ≤ f}` for `φ ∈ C(K, ℝ)*`. -/
private def dualPosEnvelope {K : Type*} [TopologicalSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}

private theorem dualPosEnvelope_bddAbove {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r} := by
  refine ⟨‖φ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f x))
  calc φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private theorem dualPosEnvelope_nonempty {K : Type*} [TopologicalSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero φ⟩

private theorem dualPosEnvelope_add {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    dualPosEnvelope φ (f₁ + f₂) = dualPosEnvelope φ f₁ + dualPosEnvelope φ f₂ := by
  have hf12 : 0 ≤ f₁ + f₂ := fun x ↦ add_nonneg (hf₁ x) (hf₂ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualPosEnvelope_nonempty φ hf12) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g₁ : C(K, ℝ) := g ⊓ f₁
    let g₂ : C(K, ℝ) := g - g₁
    have hg₁0 : 0 ≤ g₁ := le_inf hg0 hf₁
    have hg₂0 : 0 ≤ g₂ := fun x ↦ sub_nonneg.mpr (min_le_left (g x) (f₁ x))
    have hg₂f : g₂ ≤ f₂ := fun x ↦ by
      have hgx : g x ≤ f₁ x + f₂ x := hgf x
      change g x - min (g x) (f₁ x) ≤ f₂ x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    rw [← add_sub_cancel g₁ g, map_add]
    exact add_le_add
      (le_csSup (dualPosEnvelope_bddAbove φ f₁) ⟨g₁, hg₁0, inf_le_right, rfl⟩)
      (le_csSup (dualPosEnvelope_bddAbove φ f₂) ⟨g₂, hg₂0, hg₂f, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₁) ?_
    rintro _ ⟨g₁, hg₁0, hg₁f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₂) ?_
    rintro _ ⟨g₂, hg₂0, hg₂f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← map_add]
    exact le_csSup (dualPosEnvelope_bddAbove φ (f₁ + f₂))
      ⟨g₁ + g₂, fun x ↦ add_nonneg (hg₁0 x) (hg₂0 x),
        fun x ↦ add_le_add (hg₁f x) (hg₂f x), rfl⟩

private theorem dualPosEnvelope_smul {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    dualPosEnvelope φ (c • f) = c * dualPosEnvelope φ f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul, dualPosEnvelope]
    refine le_antisymm (csSup_le (dualPosEnvelope_nonempty φ le_rfl) ?_)
      (le_csSup (dualPosEnvelope_bddAbove φ 0) ⟨0, le_rfl, le_rfl, map_zero φ⟩)
    rintro _ ⟨g, hg0, hgf, rfl⟩; simp [le_antisymm hgf hg0]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (dualPosEnvelope_nonempty φ fun x ↦ mul_nonneg hc (hf x)) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h1 : 0 ≤ c⁻¹ • g := fun x ↦ mul_nonneg (inv_nonneg.mpr hc) (hg0 x)
      have h2 : c⁻¹ • g ≤ f := fun x ↦ by
        change c⁻¹ * g x ≤ f x; rw [inv_mul_le_iff₀ hc_pos]; exact hgf x
      have hle := le_csSup (dualPosEnvelope_bddAbove φ f) ⟨c⁻¹ • g, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc_pos] at hle; exact hle
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (dualPosEnvelope_nonempty φ hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [le_div_iff₀' hc_pos, ← smul_eq_mul, ← map_smul]
      exact le_csSup (dualPosEnvelope_bddAbove φ (c • f))
        ⟨c • g, fun x ↦ mul_nonneg hc (hg0 x), fun x ↦ mul_le_mul_of_nonneg_left (hgf x) hc, rfl⟩

/-- Jordan positive linear part `φ⁺ : C(K, ℝ) →ₗ[ℝ] ℝ` of `φ ∈ C(K, ℝ)*` on compact `K`. -/
private def dualPosLinear {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0)
  map_add' f g := by
    have hpos (h : C(K, ℝ)) : h = (h ⊔ 0) - ((-h) ⊔ 0) := by
      ext x; change h x = max (h x) 0 - max (-h x) 0
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    have hbal : ((f + g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
        ((-(f + g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
      ext x
      have h1 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos f)
      have h2 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos g)
      have h3 := congrArg (fun u : C(K, ℝ) ↦ u x) (hpos (f + g))
      change ((f + g) ⊔ 0) x + ((-f) ⊔ 0) x + ((-g) ⊔ 0) x =
        ((-(f + g)) ⊔ 0) x + (f ⊔ 0) x + (g ⊔ 0) x
      change f x = (f ⊔ 0) x - ((-f) ⊔ 0) x at h1
      change g x = (g ⊔ 0) x - ((-g) ⊔ 0) x at h2
      change f x + g x = ((f + g) ⊔ 0) x - ((-(f + g)) ⊔ 0) x at h3
      linarith
    have hnn (u v : C(K, ℝ)) : 0 ≤ (u ⊔ 0) + (v ⊔ 0) :=
      fun x ↦ add_nonneg ((le_sup_right : (0 : C(K, ℝ)) ≤ u ⊔ 0) x)
        ((le_sup_right : (0 : C(K, ℝ)) ≤ v ⊔ 0) x)
    have heq := congrArg (dualPosEnvelope φ) hbal
    rw [dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right,
      dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right] at heq
    linarith
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · have h1 : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
        ext x; change max (c * f x) 0 = c * max (f x) 0
        rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
      have h2 : (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) := by
        ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
        rw [mul_max_of_nonneg (-f x) 0 hc, mul_zero, mul_neg]
      rw [h1, h2, dualPosEnvelope_smul φ hc le_sup_right, dualPosEnvelope_smul φ hc le_sup_right]
      ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have h1 : (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) := by
        ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
        rw [mul_max_of_nonneg (-f x) 0 hnc, mul_zero, neg_mul, mul_neg, neg_neg]
      have h2 : (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) := by
        ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
        rw [mul_max_of_nonneg (f x) 0 hnc, mul_zero, neg_mul]
      rw [h1, h2, dualPosEnvelope_smul φ hnc le_sup_right, dualPosEnvelope_smul φ hnc le_sup_right]
      ring

private theorem dualPosLinear_apply_of_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    dualPosLinear φ f = dualPosEnvelope φ f := by
  change dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0) = dualPosEnvelope φ f
  have h1 : f ⊔ 0 = f := sup_eq_left.mpr hf
  have h2 : (-f) ⊔ 0 = 0 := sup_eq_right.mpr fun x ↦ neg_nonpos.mpr (hf x)
  have h0 : dualPosEnvelope φ 0 = 0 := by
    simpa using dualPosEnvelope_smul φ le_rfl (le_rfl : (0 : C(K, ℝ)) ≤ 0)
  rw [h1, h2, h0, sub_zero]

/-- **Riesz–Markov–Kakutani representation on compact Hausdorff spaces**: every continuous linear
functional `φ : StrongDual ℝ C(K, ℝ)` on a compact Hausdorff space `K` is represented by a
regular `RadonSignedMeasure K` with equal norm. -/
theorem exists_regular_radonSignedMeasure_eq {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : RadonSignedMeasure K,
      IsRegularSignedMeasure ν.toSignedMeasure ∧
        (∀ f : C(K, ℝ),
          ∫ x, f x ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
            ∫ x, f x ∂ν.toSignedMeasure.toJordanDecomposition.negPart = φ f) ∧
        ‖ν‖ = ‖φ‖ := by
  let L₁ : C(K, ℝ) →ₗ[ℝ] ℝ := dualPosLinear φ
  let L₂ : C(K, ℝ) →ₗ[ℝ] ℝ := dualPosLinear φ - φ.toLinearMap
  have hL₁ : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L₁ f := fun f hf ↦ by
    dsimp [L₁]; rw [dualPosLinear_apply_of_nonneg φ hf]
    exact le_csSup (dualPosEnvelope_bddAbove φ f) ⟨0, le_rfl, hf, map_zero φ⟩
  have hL₂ : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L₂ f := fun f hf ↦ by
    change 0 ≤ dualPosLinear φ f - φ f
    rw [dualPosLinear_apply_of_nonneg φ hf, sub_nonneg]
    exact le_csSup (dualPosEnvelope_bddAbove φ f) ⟨f, hf, le_rfl, rfl⟩
  obtain ⟨ρ₁, hreg₁, hρ₁⟩ := LinearMap.exists_regular_integral_eq L₁ hL₁
  obtain ⟨ρ₂, hreg₂, hρ₂⟩ := LinearMap.exists_regular_integral_eq L₂ hL₂
  have hreg₁' : ρ₁.Regular := hreg₁
  have hreg₂' : ρ₂.Regular := hreg₂
  have hfin₁ : IsFiniteMeasure ρ₁ := ⟨isCompact_univ.measure_lt_top⟩
  have hfin₂ : IsFiniteMeasure ρ₂ := ⟨isCompact_univ.measure_lt_top⟩
  let ν : RadonSignedMeasure K :=
    RadonSignedMeasure.ofMeasure ρ₁ - RadonSignedMeasure.ofMeasure ρ₂
  have hν_reg : IsRegularSignedMeasure ν.toSignedMeasure := by
    refine isRegularSignedMeasure_of_bounds
      (inferInstance : ρ₁.InnerRegularCompactLTTop)
      (inferInstance : ρ₂.InnerRegularCompactLTTop) ?_ ?_
    · intro A hA
      change ρ₁.toSignedMeasure A - ρ₂.toSignedMeasure A ≤ ρ₁.real A
      rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
      linarith [show (0 : ℝ) ≤ ρ₂.real A from measureReal_nonneg]
    · intro A hA
      change -(ρ₁.toSignedMeasure A - ρ₂.toSignedMeasure A) ≤ ρ₂.real A
      rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
      linarith [show (0 : ℝ) ≤ ρ₁.real A from measureReal_nonneg]
  have hp : ν.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν_reg.1
  have hn : ν.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν_reg.2
  let emb : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) :=
    { toFun := fun f ↦ ⟨f, (HasCompactSupport.of_compactSpace f).is_zero_at_infty⟩
      invFun := fun f ↦ f.toContinuousMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; rfl }
  have hclm : ν.toSignedMeasure.toC0DualCLM.comp (emb : C(K, ℝ) →L[ℝ] C₀(K, ℝ)) = φ := by
    ext f
    have h1 : (RadonSignedMeasure.ofMeasure ρ₁).toSignedMeasure.toC0DualCLM (emb f) =
        ∫ x, f x ∂ρ₁ := by
      have hjd : ρ₁.toSignedMeasure.toJordanDecomposition =
          ⟨ρ₁, 0, Measure.MutuallySingular.zero_right⟩ :=
        SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
      rw [RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
        SignedMeasure.toC0DualCLM_apply, hjd]
      dsimp [emb]; simp; rfl
    have h2 : (RadonSignedMeasure.ofMeasure ρ₂).toSignedMeasure.toC0DualCLM (emb f) =
        ∫ x, f x ∂ρ₂ := by
      have hjd : ρ₂.toSignedMeasure.toJordanDecomposition =
          ⟨ρ₂, 0, Measure.MutuallySingular.zero_right⟩ :=
        SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
      rw [RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
        SignedMeasure.toC0DualCLM_apply, hjd]
      dsimp [emb]; simp; rfl
    change (RadonSignedMeasure.ofMeasure ρ₁ -
      RadonSignedMeasure.ofMeasure ρ₂).toSignedMeasure.toC0DualCLM (emb f) = φ f
    rw [RadonSignedMeasure.toSignedMeasure_sub, map_sub, sub_apply, h1, h2,
      hρ₁ f, hρ₂ f]
    change dualPosLinear φ f - (dualPosLinear φ f - φ f) = φ f; ring
  have hpair : ∀ f : C(K, ℝ),
      ∫ x, f x ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂ν.toSignedMeasure.toJordanDecomposition.negPart = φ f := fun f ↦ by
    have h := congrArg (fun L : StrongDual ℝ C(K, ℝ) ↦ L f) hclm
    change ν.toSignedMeasure.toC0DualCLM (emb f) = φ f at h
    rw [SignedMeasure.toC0DualCLM_apply] at h
    exact h
  have hnorm : ‖ν‖ = ‖φ‖ := by
    rw [RadonSignedMeasure.norm_def, ← ν.toSignedMeasure.norm_toC0DualCLM,
      ← ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ emb, hclm]
  exact ⟨ν, hν_reg, hpair, hnorm⟩

end RegularSignedMeasures

/-! ### 2. Compactly supported regular Borel signed measures `M_c(Z)` -/

section CompactlySupportedMeasures

/-- The space $M_c(Z)$ of regular Borel signed measures on $Z$ with compact support, equipped with
the Borel $\sigma$-algebra `borel Z`. -/
@[ext]
structure CompactlySupportedRadonMeasure (Z : Type*) [TopologicalSpace Z] where
  /-- The underlying Borel signed measure on $Z$. -/
  toSignedMeasure : @SignedMeasure Z (borel Z)
  /-- Existence of a compact set $K \subseteq Z$ and a regular signed Radon measure $\nu$ on $K$
  whose pushforward along $K \hookrightarrow Z$ is `toSignedMeasure`. -/
  exists_compact_radon :
    let _ : MeasurableSpace Z := borel Z
    ∃ (K : Set Z) (_ : IsCompact K) (ν : RadonSignedMeasure K),
      IsRegularSignedMeasure ν.toSignedMeasure ∧
        toSignedMeasure = ν.toSignedMeasure.map Subtype.val

variable {Z : Type*} [TopologicalSpace Z]

theorem CompactlySupportedRadonMeasure.isRegular (μ : CompactlySupportedRadonMeasure Z) :
    @IsRegularSignedMeasure Z _ (borel Z) μ.toSignedMeasure := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨_, _, ν, hν, hmap⟩ := μ.exists_compact_radon
  exact hmap ▸ isRegularSignedMeasure_map_subtypeVal hν

/-- Every measure in $M_c(Z)$ is concentrated on some compact subset $K \subseteq Z$. -/
theorem CompactlySupportedRadonMeasure.exists_compact_concentrated
    (μ : CompactlySupportedRadonMeasure Z) :
    ∃ K : Set Z, IsCompact K ∧
      ∀ S : Set Z, MeasurableSet[borel Z] S → Disjoint S K → μ.toSignedMeasure S = 0 := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨K, hK, ν, _, hmap⟩ := μ.exists_compact_radon
  refine ⟨K, hK, fun S hS hdisj ↦ ?_⟩
  rw [hmap, VectorMeasure.map_apply _ measurable_subtype_coe hS]
  have hemp : (Subtype.val : K → Z) ⁻¹' S = ∅ := by
    ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hxS ↦ Set.disjoint_left.mp hdisj hxS x.2
  rw [hemp, ν.toSignedMeasure.empty]

/-- Push a regular `RadonSignedMeasure K` on a compact subset $K \subseteq Z$ forward
to $M_c(Z)$. -/
def CompactlySupportedRadonMeasure.ofCompactRadon {K : Set Z} (hK : IsCompact K)
    (ν : @RadonSignedMeasure K (borelSub Z K))
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
      (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)) :
    CompactlySupportedRadonMeasure Z where
  toSignedMeasure := by
    let _ : MeasurableSpace Z := borel Z
    exact ν.toSignedMeasure.map Subtype.val
  exists_compact_radon := ⟨K, hK, ν, hν, rfl⟩

@[simp] theorem CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure {K : Set Z}
    (hK : IsCompact K) (ν : @RadonSignedMeasure K (borelSub Z K))
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
      (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)) :
    (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν).toSignedMeasure =
      by
        let _ : MeasurableSpace Z := borel Z
        exact ν.toSignedMeasure.map Subtype.val := by
  unfold CompactlySupportedRadonMeasure.ofCompactRadon; rfl

/-- Combine two compact witnesses `(K₁, ν₁)` and `(K₂, ν₂)` onto `K₁ ∪ K₂`. -/
private def unionRadonWitness {K₁ K₂ : Set Z}
    (ν₁ : @RadonSignedMeasure K₁ (borelSub Z K₁))
    (hν₁ : @IsRegularSignedMeasure K₁ _ (borelSub Z K₁)
      (@RadonSignedMeasure.toSignedMeasure K₁ (borelSub Z K₁) ν₁))
    (ν₂ : @RadonSignedMeasure K₂ (borelSub Z K₂))
    (hν₂ : @IsRegularSignedMeasure K₂ _ (borelSub Z K₂)
      (@RadonSignedMeasure.toSignedMeasure K₂ (borelSub Z K₂) ν₂)) :
    let _ : MeasurableSpace Z := borel Z
    { p : RadonSignedMeasure (K₁ ∪ K₂ : Set Z) × RadonSignedMeasure (K₁ ∪ K₂ : Set Z) //
      IsRegularSignedMeasure p.1.toSignedMeasure ∧
      IsRegularSignedMeasure p.2.toSignedMeasure ∧
      p.1.toSignedMeasure.map Subtype.val = ν₁.toSignedMeasure.map Subtype.val ∧
      p.2.toSignedMeasure.map Subtype.val = ν₂.toSignedMeasure.map Subtype.val } :=
  let _ : MeasurableSpace Z := borel Z
  let K := K₁ ∪ K₂
  let ι₁ : K₁ → K := Set.inclusion subset_union_left
  let ι₂ : K₂ → K := Set.inclusion subset_union_right
  have hι₁ : Measurable ι₁ := Measurable.subtype_mk measurable_subtype_coe
  have hι₂ : Measurable ι₂ := Measurable.subtype_mk measurable_subtype_coe
  let ν₁' : RadonSignedMeasure K := RadonSignedMeasure.ofSignedMeasure (ν₁.toSignedMeasure.map ι₁)
  let ν₂' : RadonSignedMeasure K := RadonSignedMeasure.ofSignedMeasure (ν₂.toSignedMeasure.map ι₂)
  have hBorelK₁ : @BorelSpace K₁ _ (borelSub Z K₁) := ⟨borel_comap.symm⟩
  have hBorelK₂ : @BorelSpace K₂ _ (borelSub Z K₂) := ⟨borel_comap.symm⟩
  have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
  ⟨(ν₁', ν₂'),
    ⟨by
      have hcomap₁ : Subtype.instMeasurableSpace =
          MeasurableSpace.comap ι₁ Subtype.instMeasurableSpace :=
        (MeasurableSpace.comap_comp (f := Subtype.val) (g := ι₁)).symm
      obtain ⟨hp, hn⟩ := toJordanDecomposition_map_of_comap hι₁ hcomap₁ ν₁.toSignedMeasure
      have hp1 : ν₁.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν₁.1
      have hn1 : ν₁.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν₁.2
      refine ⟨?_, ?_⟩
      · rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hp]
        exact hp1.map_of_continuous (continuous_inclusion subset_union_left)
      · rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hn]
        exact hn1.map_of_continuous (continuous_inclusion subset_union_left),
     by
      have hcomap₂ : Subtype.instMeasurableSpace =
          MeasurableSpace.comap ι₂ Subtype.instMeasurableSpace :=
        (MeasurableSpace.comap_comp (f := Subtype.val) (g := ι₂)).symm
      obtain ⟨hp, hn⟩ := toJordanDecomposition_map_of_comap hι₂ hcomap₂ ν₂.toSignedMeasure
      have hp2 : ν₂.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := hν₂.1
      have hn2 : ν₂.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := hν₂.2
      refine ⟨?_, ?_⟩
      · rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hp]
        exact hp2.map_of_continuous (continuous_inclusion subset_union_right)
      · rw [RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hn]
        exact hn2.map_of_continuous (continuous_inclusion subset_union_right),
     by
      change (ν₁.toSignedMeasure.map ι₁).map Subtype.val = ν₁.toSignedMeasure.map Subtype.val
      ext S hS
      rw [VectorMeasure.map_apply _ measurable_subtype_coe hS,
        VectorMeasure.map_apply _ hι₁ (measurable_subtype_coe hS),
        VectorMeasure.map_apply _ measurable_subtype_coe hS]; rfl,
     by
      change (ν₂.toSignedMeasure.map ι₂).map Subtype.val = ν₂.toSignedMeasure.map Subtype.val
      ext S hS
      rw [VectorMeasure.map_apply _ measurable_subtype_coe hS,
        VectorMeasure.map_apply _ hι₂ (measurable_subtype_coe hS),
        VectorMeasure.map_apply _ measurable_subtype_coe hS]; rfl⟩⟩

/-- The Dirac point mass $\delta_x \in M_c(Z)$ at $x \in Z$. -/
def diracCompact (x : Z) : CompactlySupportedRadonMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  have hBorel : BorelSpace ({x} : Set Z) := ⟨borel_comap.symm⟩
  have hjd :
      (Measure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z))).toSignedMeasure.toJordanDecomposition =
        ⟨Measure.dirac ⟨x, mem_singleton x⟩, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  CompactlySupportedRadonMeasure.ofCompactRadon isCompact_singleton
    (RadonSignedMeasure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z)))
    ⟨by rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
          RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]; infer_instance,
     by rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
          RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]; infer_instance⟩

/-- Zero element of $M_c(Z)$. -/
def CompactlySupportedRadonMeasure.zero : CompactlySupportedRadonMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  CompactlySupportedRadonMeasure.ofCompactRadon isCompact_empty 0 isRegularSignedMeasure_zero

/-- Negation in $M_c(Z)$. -/
def CompactlySupportedRadonMeasure.neg (μ : CompactlySupportedRadonMeasure Z) :
    CompactlySupportedRadonMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  let K := Classical.choose μ.exists_compact_radon
  have hK : IsCompact K := (Classical.choose_spec μ.exists_compact_radon).1
  let ν := Classical.choose (Classical.choose_spec μ.exists_compact_radon).2
  have hν := (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).1
  have hmap := (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).2
  { toSignedMeasure := -μ.toSignedMeasure
    exists_compact_radon := ⟨K, hK, -ν, isRegularSignedMeasure_neg hν, by
      calc -μ.toSignedMeasure = -(ν.toSignedMeasure.map Subtype.val) := congrArg _ hmap
        _ = (-ν).toSignedMeasure.map Subtype.val := by
            rw [RadonSignedMeasure.toSignedMeasure_neg]
            ext S hS
            rw [neg_apply, VectorMeasure.map_apply _ measurable_subtype_coe hS,
              VectorMeasure.map_apply _ measurable_subtype_coe hS, neg_apply]⟩ }

/-- Addition in $M_c(Z)$ for Hausdorff $Z$. -/
def CompactlySupportedRadonMeasure.add [T2Space Z] (μ₁ μ₂ : CompactlySupportedRadonMeasure Z) :
    CompactlySupportedRadonMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  let K₁ := Classical.choose μ₁.exists_compact_radon
  have hK₁ : IsCompact K₁ := (Classical.choose_spec μ₁.exists_compact_radon).1
  let ν₁ := Classical.choose (Classical.choose_spec μ₁.exists_compact_radon).2
  have hν₁ := (Classical.choose_spec (Classical.choose_spec μ₁.exists_compact_radon).2).1
  have hmap₁ := (Classical.choose_spec (Classical.choose_spec μ₁.exists_compact_radon).2).2
  let K₂ := Classical.choose μ₂.exists_compact_radon
  have hK₂ : IsCompact K₂ := (Classical.choose_spec μ₂.exists_compact_radon).1
  let ν₂ := Classical.choose (Classical.choose_spec μ₂.exists_compact_radon).2
  have hν₂ := (Classical.choose_spec (Classical.choose_spec μ₂.exists_compact_radon).2).1
  have hmap₂ := (Classical.choose_spec (Classical.choose_spec μ₂.exists_compact_radon).2).2
  let w := unionRadonWitness ν₁ hν₁ ν₂ hν₂
  { toSignedMeasure := μ₁.toSignedMeasure + μ₂.toSignedMeasure
    exists_compact_radon := ⟨K₁ ∪ K₂, hK₁.union hK₂, w.1.1 + w.1.2,
      isRegularSignedMeasure_add w.2.1 w.2.2.1, by
      calc μ₁.toSignedMeasure + μ₂.toSignedMeasure
          = ν₁.toSignedMeasure.map Subtype.val + ν₂.toSignedMeasure.map Subtype.val :=
            congrArg₂ (· + ·) hmap₁ hmap₂
        _ = (w.1.1 + w.1.2).toSignedMeasure.map Subtype.val := by
            rw [RadonSignedMeasure.toSignedMeasure_add, VectorMeasure.map_add,
              w.2.2.2.1, w.2.2.2.2]⟩ }

/-- Real scalar multiplication in $M_c(Z)$ for Hausdorff $Z$. -/
def CompactlySupportedRadonMeasure.smul [T2Space Z] (c : ℝ)
    (μ : CompactlySupportedRadonMeasure Z) :
    CompactlySupportedRadonMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  let K := Classical.choose μ.exists_compact_radon
  have hK : IsCompact K := (Classical.choose_spec μ.exists_compact_radon).1
  let ν := Classical.choose (Classical.choose_spec μ.exists_compact_radon).2
  have hν := (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).1
  have hmap := (Classical.choose_spec (Classical.choose_spec μ.exists_compact_radon).2).2
  { toSignedMeasure := c • μ.toSignedMeasure
    exists_compact_radon := ⟨K, hK, c • ν, isRegularSignedMeasure_smul c hν, by
      calc c • μ.toSignedMeasure = c • (ν.toSignedMeasure.map Subtype.val) := congrArg _ hmap
        _ = (c • ν).toSignedMeasure.map Subtype.val := by
            rw [RadonSignedMeasure.toSignedMeasure_smul, VectorMeasure.map_smul]⟩ }

@[simp] theorem CompactlySupportedRadonMeasure.zero_toSignedMeasure :
    (CompactlySupportedRadonMeasure.zero :
      CompactlySupportedRadonMeasure Z).toSignedMeasure = 0 := by
  unfold CompactlySupportedRadonMeasure.zero CompactlySupportedRadonMeasure.ofCompactRadon
  let _ : MeasurableSpace Z := borel Z
  exact VectorMeasure.map_zero _

@[simp] theorem CompactlySupportedRadonMeasure.neg_toSignedMeasure
    (μ : CompactlySupportedRadonMeasure Z) :
    (CompactlySupportedRadonMeasure.neg μ).toSignedMeasure = -μ.toSignedMeasure := by
  unfold CompactlySupportedRadonMeasure.neg; rfl

@[simp] theorem CompactlySupportedRadonMeasure.add_toSignedMeasure [T2Space Z]
    (μ₁ μ₂ : CompactlySupportedRadonMeasure Z) :
    (CompactlySupportedRadonMeasure.add μ₁ μ₂).toSignedMeasure =
      μ₁.toSignedMeasure + μ₂.toSignedMeasure := by
  unfold CompactlySupportedRadonMeasure.add; rfl

@[simp] theorem CompactlySupportedRadonMeasure.smul_toSignedMeasure [T2Space Z] (c : ℝ)
    (μ : CompactlySupportedRadonMeasure Z) :
    (CompactlySupportedRadonMeasure.smul c μ).toSignedMeasure = c • μ.toSignedMeasure := by
  unfold CompactlySupportedRadonMeasure.smul; rfl

instance instAddCommGroupCompactlySupportedRadonMeasure [T2Space Z] :
    AddCommGroup (CompactlySupportedRadonMeasure Z) where
  zero := CompactlySupportedRadonMeasure.zero
  neg := CompactlySupportedRadonMeasure.neg
  add := CompactlySupportedRadonMeasure.add
  sub μ₁ μ₂ := CompactlySupportedRadonMeasure.add μ₁ (CompactlySupportedRadonMeasure.neg μ₂)
  nsmul n μ := CompactlySupportedRadonMeasure.smul (n : ℝ) μ
  zsmul z μ := CompactlySupportedRadonMeasure.smul (z : ℝ) μ
  add_assoc μ₁ μ₂ μ₃ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.add
        (CompactlySupportedRadonMeasure.add μ₁ μ₂) μ₃).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add μ₁
        (CompactlySupportedRadonMeasure.add μ₂ μ₃)).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.add_toSignedMeasure, add_assoc])
  zero_add μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.add
        CompactlySupportedRadonMeasure.zero μ).toSignedMeasure =
      μ.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.add_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, zero_add])
  add_zero μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.add
        μ CompactlySupportedRadonMeasure.zero).toSignedMeasure =
      μ.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.add_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, add_zero])
  nsmul_zero μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul ((0 : ℕ) : ℝ) μ).toSignedMeasure =
      CompactlySupportedRadonMeasure.zero.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, Nat.cast_zero, zero_smul])
  nsmul_succ n μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul ((n + 1 : ℕ) : ℝ) μ).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add
        (CompactlySupportedRadonMeasure.smul (n : ℝ) μ) μ).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.add_toSignedMeasure, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul])
  zsmul_zero' μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul ((0 : ℤ) : ℝ) μ).toSignedMeasure =
      CompactlySupportedRadonMeasure.zero.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, Int.cast_zero, zero_smul])
  zsmul_succ' n μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul ((Int.ofNat n.succ : ℤ) : ℝ) μ).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add
        (CompactlySupportedRadonMeasure.smul ((Int.ofNat n : ℤ) : ℝ) μ) μ).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.add_toSignedMeasure, Int.ofNat_eq_natCast]
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul ((Int.negSucc n : ℤ) : ℝ) μ).toSignedMeasure =
      (CompactlySupportedRadonMeasure.neg
        (CompactlySupportedRadonMeasure.smul ((n.succ : ℕ) : ℝ) μ)).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.neg_toSignedMeasure]
    push_cast; rw [neg_smul])
  neg_add_cancel μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.add
        (CompactlySupportedRadonMeasure.neg μ) μ).toSignedMeasure =
      CompactlySupportedRadonMeasure.zero.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.add_toSignedMeasure,
      CompactlySupportedRadonMeasure.neg_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, neg_add_cancel])
  add_comm μ₁ μ₂ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.add μ₁ μ₂).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add μ₂ μ₁).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.add_toSignedMeasure, add_comm])
  sub_eq_add_neg _ _ := rfl

instance instModuleRealCompactlySupportedRadonMeasure [T2Space Z] :
    Module ℝ (CompactlySupportedRadonMeasure Z) where
  smul := CompactlySupportedRadonMeasure.smul
  one_smul μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul (1 : ℝ) μ).toSignedMeasure = μ.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure, one_smul])
  mul_smul a b μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul (a * b) μ).toSignedMeasure =
      (CompactlySupportedRadonMeasure.smul a
        (CompactlySupportedRadonMeasure.smul b μ)).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure, mul_smul])
  smul_zero c := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul c
        CompactlySupportedRadonMeasure.zero).toSignedMeasure =
      CompactlySupportedRadonMeasure.zero.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, smul_zero])
  smul_add c μ₁ μ₂ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul c
        (CompactlySupportedRadonMeasure.add μ₁ μ₂)).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add (CompactlySupportedRadonMeasure.smul c μ₁)
        (CompactlySupportedRadonMeasure.smul c μ₂)).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.add_toSignedMeasure, smul_add])
  add_smul a b μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul (a + b) μ).toSignedMeasure =
      (CompactlySupportedRadonMeasure.add (CompactlySupportedRadonMeasure.smul a μ)
        (CompactlySupportedRadonMeasure.smul b μ)).toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.add_toSignedMeasure, add_smul])
  zero_smul μ := CompactlySupportedRadonMeasure.ext (by
    change (CompactlySupportedRadonMeasure.smul (0 : ℝ) μ).toSignedMeasure =
      CompactlySupportedRadonMeasure.zero.toSignedMeasure
    simp only [CompactlySupportedRadonMeasure.smul_toSignedMeasure,
      CompactlySupportedRadonMeasure.zero_toSignedMeasure, zero_smul])

@[simp] theorem toSignedMeasure_zero [T2Space Z] :
    (0 : CompactlySupportedRadonMeasure Z).toSignedMeasure = 0 :=
  CompactlySupportedRadonMeasure.zero_toSignedMeasure

@[simp] theorem toSignedMeasure_add [T2Space Z] (μ₁ μ₂ : CompactlySupportedRadonMeasure Z) :
    (μ₁ + μ₂).toSignedMeasure = μ₁.toSignedMeasure + μ₂.toSignedMeasure :=
  CompactlySupportedRadonMeasure.add_toSignedMeasure μ₁ μ₂

@[simp] theorem toSignedMeasure_neg [T2Space Z] (μ : CompactlySupportedRadonMeasure Z) :
    (-μ).toSignedMeasure = -μ.toSignedMeasure :=
  CompactlySupportedRadonMeasure.neg_toSignedMeasure μ

@[simp] theorem toSignedMeasure_sub [T2Space Z] (μ₁ μ₂ : CompactlySupportedRadonMeasure Z) :
    (μ₁ - μ₂).toSignedMeasure = μ₁.toSignedMeasure - μ₂.toSignedMeasure := by
  rw [sub_eq_add_neg, toSignedMeasure_add, toSignedMeasure_neg, sub_eq_add_neg]

@[simp] theorem toSignedMeasure_smul [T2Space Z] (c : ℝ) (μ : CompactlySupportedRadonMeasure Z) :
    (c • μ).toSignedMeasure = c • μ.toSignedMeasure :=
  CompactlySupportedRadonMeasure.smul_toSignedMeasure c μ

/-- Total variation norm $\|\mu\| = |\mu|(Z)$ on $M_c(Z)$. -/
def tvNorm (μ : CompactlySupportedRadonMeasure Z) : ℝ :=
  @SignedMeasure.radonNorm Z (borel Z) μ.toSignedMeasure

theorem tvNorm_nonneg (μ : CompactlySupportedRadonMeasure Z) : 0 ≤ tvNorm μ :=
  @SignedMeasure.radonNorm_nonneg Z (borel Z) μ.toSignedMeasure

@[simp] theorem tvNorm_zero [T2Space Z] : tvNorm (0 : CompactlySupportedRadonMeasure Z) = 0 := by
  simp [tvNorm]

@[simp] theorem tvNorm_neg [T2Space Z] (μ : CompactlySupportedRadonMeasure Z) :
    tvNorm (-μ) = tvNorm μ := by simp [tvNorm]

@[simp] theorem tvNorm_smul [T2Space Z] (c : ℝ) (μ : CompactlySupportedRadonMeasure Z) :
    tvNorm (c • μ) = |c| * tvNorm μ := by simp [tvNorm]

theorem tvNorm_add_le [T2Space Z] (μ₁ μ₂ : CompactlySupportedRadonMeasure Z) :
    tvNorm (μ₁ + μ₂) ≤ tvNorm μ₁ + tvNorm μ₂ := by
  simp only [tvNorm, toSignedMeasure_add]
  exact @SignedMeasure.radonNorm_add_le Z (borel Z) μ₁.toSignedMeasure μ₂.toSignedMeasure

@[simp] theorem tvNorm_eq_zero_iff [T2Space Z] {μ : CompactlySupportedRadonMeasure Z} :
    tvNorm μ = 0 ↔ μ = 0 := by
  simp only [tvNorm, @SignedMeasure.radonNorm_eq_zero_iff Z (borel Z)]
  exact ⟨fun h ↦ CompactlySupportedRadonMeasure.ext (h.trans toSignedMeasure_zero.symm),
    fun h ↦ by rw [h, toSignedMeasure_zero]⟩

/-- Support containment predicate $\mathrm{supp}(\mu) \subseteq K$ for $\mu \in M_c(Z)$. -/
def SupportedIn (μ : CompactlySupportedRadonMeasure Z) (K : Set Z) : Prop :=
  ∀ S : Set Z, MeasurableSet[borel Z] S → Disjoint S K → μ.toSignedMeasure S = 0

theorem supportedIn_iff (μ : CompactlySupportedRadonMeasure Z) (K : Set Z) :
    SupportedIn μ K ↔
      ∀ S : Set Z, MeasurableSet[borel Z] S → Disjoint S K → μ.toSignedMeasure S = 0 :=
  Iff.rfl

theorem CompactlySupportedRadonMeasure.exists_supportedIn
    (μ : CompactlySupportedRadonMeasure Z) :
    ∃ K : Set Z, IsCompact K ∧ SupportedIn μ K :=
  μ.exists_compact_concentrated

theorem supportedIn_zero [T2Space Z] (K : Set Z) :
    SupportedIn (0 : CompactlySupportedRadonMeasure Z) K :=
  fun _ _ _ ↦ by simp

theorem SupportedIn.neg [T2Space Z] {μ : CompactlySupportedRadonMeasure Z} {K : Set Z}
    (h : SupportedIn μ K) : SupportedIn (-μ) K := fun S hS hdisj ↦ by simp [h S hS hdisj]

theorem SupportedIn.add [T2Space Z] {μ₁ μ₂ : CompactlySupportedRadonMeasure Z} {K : Set Z}
    (h₁ : SupportedIn μ₁ K) (h₂ : SupportedIn μ₂ K) : SupportedIn (μ₁ + μ₂) K :=
  fun S hS hdisj ↦ by simp [h₁ S hS hdisj, h₂ S hS hdisj]

theorem SupportedIn.smul [T2Space Z] (c : ℝ) {μ : CompactlySupportedRadonMeasure Z} {K : Set Z}
    (h : SupportedIn μ K) : SupportedIn (c • μ) K := fun S hS hdisj ↦ by simp [h S hS hdisj]

theorem SupportedIn.mono {μ : CompactlySupportedRadonMeasure Z} {K₁ K₂ : Set Z}
    (h : SupportedIn μ K₁) (hsub : K₁ ⊆ K₂) : SupportedIn μ K₂ :=
  fun S hS hdisj ↦ h S hS (hdisj.mono_right hsub)

theorem supportedIn_ofCompactRadon {K : Set Z} (hK : IsCompact K)
    (ν : @RadonSignedMeasure K (borelSub Z K))
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
      (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)) :
    SupportedIn (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν) K := by
  let _ : MeasurableSpace Z := borel Z
  intro S hS hdisj
  rw [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure,
    VectorMeasure.map_apply _ measurable_subtype_coe hS]
  have hemp : (Subtype.val : K → Z) ⁻¹' S = ∅ := by
    ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hxS ↦ Set.disjoint_left.mp hdisj hxS x.2
  rw [hemp, ν.toSignedMeasure.empty]

/-- Canonical bilinear pairing $\langle \mu, f \rangle = \int_Z f \, d\mu^+ - \int_Z f \, d\mu^-$
between $M_c(Z)$ and $C(Z, \mathbb{R})$. -/
@[expose] def measurePairing (μ : CompactlySupportedRadonMeasure Z) (f : C(Z, ℝ)) : ℝ :=
  let _ : MeasurableSpace Z := borel Z
  ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
    ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart

theorem measurePairing_def (μ : CompactlySupportedRadonMeasure Z) (f : C(Z, ℝ)) :
    measurePairing μ f =
      let _ : MeasurableSpace Z := borel Z
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
  rfl

/-- The weak$^*$ topology $\sigma(M_c(Z), C(Z, \mathbb{R}))$ on $M_c(Z)$. -/
@[expose, instance_reducible] def weakStarTopology :
    TopologicalSpace (CompactlySupportedRadonMeasure Z) :=
  TopologicalSpace.induced (fun μ : CompactlySupportedRadonMeasure Z ↦ fun f : C(Z, ℝ) ↦
    measurePairing μ f) Pi.topologicalSpace

theorem measurePairing_ofCompactRadon {K : Set Z} (hK : IsCompact K)
    (ν : @RadonSignedMeasure K (borelSub Z K))
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
      (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)) (f : C(Z, ℝ)) :
    measurePairing (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν) f =
      let _ : MeasurableSpace Z := borel Z
      ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨hp, hn⟩ := toJordanDecomposition_map_of_comap measurable_subtype_coe rfl ν.toSignedMeasure
  have h1 : ∫ z, f z ∂(SignedMeasure.toJordanDecomposition
      ((CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν).toSignedMeasure)).posPart =
      ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart := by
    rw [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure, hp,
      integral_map measurable_subtype_coe.aemeasurable
        f.continuous.borel_measurable.aestronglyMeasurable]
  have h2 : ∫ z, f z ∂(SignedMeasure.toJordanDecomposition
      ((CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν).toSignedMeasure)).negPart =
      ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart := by
    rw [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure, hn,
      integral_map measurable_subtype_coe.aemeasurable
        f.continuous.borel_measurable.aestronglyMeasurable]
  exact congrArg₂ (· - ·) h1 h2

theorem tvNorm_ofCompactRadon {K : Set Z} (hK : IsCompact K)
    (ν : @RadonSignedMeasure K (borelSub Z K))
    (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
      (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)) :
    tvNorm (CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν) = ‖ν‖ := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨hp, hn⟩ := toJordanDecomposition_map_of_comap measurable_subtype_coe rfl ν.toSignedMeasure
  simp only [tvNorm, CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure,
    SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, RadonSignedMeasure.norm_def]
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), hp, hn,
    measureReal_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    measureReal_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simp [measureReal_def]

private lemma integrable_restrict_compact {K : Set Z} (hK : IsCompact K)
    (ν : @RadonSignedMeasure K (borelSub Z K)) (f : C(Z, ℝ)) :
    let _ : MeasurableSpace Z := borel Z
    VectorMeasure.Integrable ν.toSignedMeasure (f.restrict K) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hBorelK : @BorelSpace K _ (borelSub Z K) := ⟨borel_comap.symm⟩
  have hmeas : @Measurable K ℝ (borelSub Z K) _ (f.restrict K) :=
    (f.restrict K).continuous.measurable
  exact Integrable.of_bound hmeas.aestronglyMeasurable
    ‖f.restrict K‖ (ae_of_all _ fun k ↦ by simpa using (f.restrict K).norm_coe_le_norm k)

theorem measurePairing_add_right (μ : CompactlySupportedRadonMeasure Z) (f g : C(Z, ℝ)) :
    measurePairing μ (f + g) = measurePairing μ f + measurePairing μ g := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨K, hK, ν, hν, hmap⟩ := μ.exists_compact_radon
  have hμ_eq : μ = CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν :=
    CompactlySupportedRadonMeasure.ext hmap
  rw [hμ_eq, measurePairing_ofCompactRadon, measurePairing_ofCompactRadon,
    measurePairing_ofCompactRadon]
  have hf := integrable_restrict_compact hK ν f
  have hg := integrable_restrict_compact hK ν g
  have hfg : ∀ k : K, (f + g) k.1 = (⇑(f.restrict K) + ⇑(g.restrict K)) k := fun _ ↦ rfl
  have hLHS : ∫ k : K, (f + g) k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, (f + g) k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K) + ⇑(g.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ;
        ν.toSignedMeasure] := by
    simp_rw [hfg]
    exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ (hf.add hg)).symm
  have hRHS₁ : ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hf).symm
  have hRHS₂ : ∫ k : K, g k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, g k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(g.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hg).symm
  rw [hLHS, hRHS₁, hRHS₂, VectorMeasure.integral_add hf hg]

theorem measurePairing_smul_right (μ : CompactlySupportedRadonMeasure Z) (c : ℝ) (f : C(Z, ℝ)) :
    measurePairing μ (c • f) = c * measurePairing μ f := by
  let _ : MeasurableSpace Z := borel Z
  obtain ⟨K, hK, ν, hν, hmap⟩ := μ.exists_compact_radon
  have hμ_eq : μ = CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν :=
    CompactlySupportedRadonMeasure.ext hmap
  rw [hμ_eq, measurePairing_ofCompactRadon, measurePairing_ofCompactRadon]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  ring

theorem measurePairing_add_left [T2Space Z] (μ₁ μ₂ : CompactlySupportedRadonMeasure Z)
    (f : C(Z, ℝ)) :
    measurePairing (μ₁ + μ₂) f = measurePairing μ₁ f + measurePairing μ₂ f := by
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  obtain ⟨K₁, hK₁, ν₁, hν₁, hmap₁⟩ := μ₁.exists_compact_radon
  obtain ⟨K₂, hK₂, ν₂, hν₂, hmap₂⟩ := μ₂.exists_compact_radon
  let K := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  let w := unionRadonWitness ν₁ hν₁ ν₂ hν₂
  have h1 : μ₁ = CompactlySupportedRadonMeasure.ofCompactRadon hK w.1.1 w.2.1 :=
    CompactlySupportedRadonMeasure.ext (hmap₁.trans w.2.2.2.1.symm)
  have h2 : μ₂ = CompactlySupportedRadonMeasure.ofCompactRadon hK w.1.2 w.2.2.1 :=
    CompactlySupportedRadonMeasure.ext (hmap₂.trans w.2.2.2.2.symm)
  have h12 : μ₁ + μ₂ = CompactlySupportedRadonMeasure.ofCompactRadon hK (w.1.1 + w.1.2)
      (isRegularSignedMeasure_add w.2.1 w.2.2.1) := by
    apply CompactlySupportedRadonMeasure.ext
    rw [toSignedMeasure_add, h1, h2]
    simp only [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure,
      RadonSignedMeasure.toSignedMeasure_add, VectorMeasure.map_add]
  rw [h12, h1, h2, measurePairing_ofCompactRadon, measurePairing_ofCompactRadon,
    measurePairing_ofCompactRadon]
  have hint₁ := integrable_restrict_compact hK w.1.1 f
  have hint₂ := integrable_restrict_compact hK w.1.2 f
  have hint₁₂ := integrable_restrict_compact hK (w.1.1 + w.1.2) f
  have hLHS : ∫ k : K, f k.1 ∂(w.1.1 + w.1.2).toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂(w.1.1 + w.1.2).toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ;
        w.1.1.toSignedMeasure + w.1.2.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint₁₂).symm.trans
      (by rw [RadonSignedMeasure.toSignedMeasure_add])
  have hRHS₁ : ∫ k : K, f k.1 ∂w.1.1.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂w.1.1.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; w.1.1.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint₁).symm
  have hRHS₂ : ∫ k : K, f k.1 ∂w.1.2.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂w.1.2.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; w.1.2.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint₂).symm
  rw [hLHS, hRHS₁, hRHS₂, VectorMeasure.integral_add_vectorMeasure hint₁ hint₂]

theorem measurePairing_smul_left [T2Space Z] (c : ℝ) (μ : CompactlySupportedRadonMeasure Z)
    (f : C(Z, ℝ)) :
    measurePairing (c • μ) f = c * measurePairing μ f := by
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  obtain ⟨K, hK, ν, hν, hmap⟩ := μ.exists_compact_radon
  have h1 : μ = CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν :=
    CompactlySupportedRadonMeasure.ext hmap
  have h2 : c • μ = CompactlySupportedRadonMeasure.ofCompactRadon hK (c • ν)
      (isRegularSignedMeasure_smul c hν) := by
    apply CompactlySupportedRadonMeasure.ext
    rw [toSignedMeasure_smul, h1]
    simp only [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure,
      RadonSignedMeasure.toSignedMeasure_smul, VectorMeasure.map_smul]
  rw [h2, h1, measurePairing_ofCompactRadon, measurePairing_ofCompactRadon]
  have hint := integrable_restrict_compact hK ν f
  have hint_c := integrable_restrict_compact hK (c • ν) f
  have hLHS : ∫ k : K, f k.1 ∂(c • ν).toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂(c • ν).toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; c • ν.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint_c).symm.trans
      (by rw [RadonSignedMeasure.toSignedMeasure_smul])
  have hRHS : ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ k : K, f k.1 ∂ν.toSignedMeasure.toJordanDecomposition.negPart =
      ∫ᵛ k : K, (⇑(f.restrict K)) k ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] :=
    (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint).symm
  rw [hLHS, hRHS, VectorMeasure.integral_smul_vectorMeasure_mul]

private lemma isRegularSignedMeasure_dirac_singleton (x : Z) :
    let _ : MeasurableSpace Z := borel Z
    @IsRegularSignedMeasure ({x} : Set Z) _ (borelSub Z {x})
      (@RadonSignedMeasure.toSignedMeasure ({x} : Set Z) (borelSub Z {x})
        (RadonSignedMeasure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z)))) := by
  let _ : MeasurableSpace Z := borel Z
  have hBorel : BorelSpace ({x} : Set Z) := ⟨borel_comap.symm⟩
  have hjd :
      (Measure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z))).toSignedMeasure.toJordanDecomposition =
        ⟨Measure.dirac ⟨x, mem_singleton x⟩, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  exact ⟨by rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
            RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]; infer_instance,
         by rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
            RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]; infer_instance⟩

private lemma diracCompact_eq_ofCompactRadon (x : Z) :
    diracCompact x = CompactlySupportedRadonMeasure.ofCompactRadon isCompact_singleton
      (@RadonSignedMeasure.dirac ({x} : Set Z) (borelSub Z {x}) ⟨x, mem_singleton x⟩)
      (isRegularSignedMeasure_dirac_singleton x) := by
  unfold diracCompact; rfl

@[simp] theorem measurePairing_diracCompact (x : Z) (f : C(Z, ℝ)) :
    measurePairing (diracCompact x) f = f x := by
  let _ : MeasurableSpace Z := borel Z
  have hjd :
      (Measure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z))).toSignedMeasure.toJordanDecomposition =
        ⟨Measure.dirac ⟨x, mem_singleton x⟩, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [diracCompact_eq_ofCompactRadon x, measurePairing_ofCompactRadon isCompact_singleton
    (RadonSignedMeasure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z)))
    (isRegularSignedMeasure_dirac_singleton x) f,
    RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd]
  simp

@[simp] theorem tvNorm_diracCompact (x : Z) : tvNorm (diracCompact x) = 1 := by
  let _ : MeasurableSpace Z := borel Z
  rw [diracCompact_eq_ofCompactRadon x, tvNorm_ofCompactRadon isCompact_singleton
    (RadonSignedMeasure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z)))
    (isRegularSignedMeasure_dirac_singleton x),
    RadonSignedMeasure.norm_dirac]

theorem supportedIn_diracCompact_singleton (x : Z) :
    SupportedIn (diracCompact x) {x} := by
  let _ : MeasurableSpace Z := borel Z
  exact supportedIn_ofCompactRadon isCompact_singleton
    (RadonSignedMeasure.dirac (⟨x, mem_singleton x⟩ : ({x} : Set Z)))
    (isRegularSignedMeasure_dirac_singleton x)

private lemma innerRegularCompactLTTop_comap_subtypeVal [T2Space Z] {K : Set Z}
    (hK : IsCompact K) {ρ : @Measure Z (borel Z)} [@IsFiniteMeasure Z (borel Z) ρ]
    (hρ : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ρ) :
    @Measure.InnerRegularCompactLTTop K (borelSub Z K) _
      (@Measure.comap K Z (borelSub Z K) (borel Z) Subtype.val ρ) := by
  let _ : MeasurableSpace Z := borel Z
  have hBorelZ : BorelSpace Z := ⟨rfl⟩
  have he_closed : IsClosedEmbedding (Subtype.val : K → Z) :=
    hK.isClosed.isClosedEmbedding_subtypeVal
  have he_meas : MeasurableEmbedding (Subtype.val : K → Z) := he_closed.measurableEmbedding
  have h_apply (A : Set K) (hA : MeasurableSet A) :
      ρ.comap Subtype.val A = ρ (Subtype.val '' A) :=
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ he_meas.measurableSet_image.mpr hs) ρ hA
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  rw [h_apply A hA.1] at hr
  obtain ⟨C, hCA, hCc, hCm⟩ := hρ.innerRegular
    ⟨he_meas.measurableSet_image.mpr hA.1, measure_ne_top ρ _⟩ r hr
  refine ⟨Subtype.val ⁻¹' C, fun x hx ↦ ?_, he_closed.isCompact_preimage hCc, ?_⟩
  · obtain ⟨y, hyA, hyx⟩ := hCA hx
    exact Subtype.val_injective hyx ▸ hyA
  · rw [h_apply _ (hCc.isClosed.measurableSet.preimage he_meas.measurable),
      image_preimage_eq_of_subset (hCA.trans (image_subset_range _ _))]
    exact hCm

/-- On a Hausdorff space $Z$, a measure $\mu \in M_c(Z)$ is supported in a compact set
$K \subseteq Z$ if and only if $\mu$ is the pushforward of a regular `RadonSignedMeasure K`
along $K \hookrightarrow Z$. -/
theorem supportedIn_iff_exists_ofCompactRadon [T2Space Z]
    {μ : CompactlySupportedRadonMeasure Z} {K : Set Z} (hK : IsCompact K) :
    SupportedIn μ K ↔
      ∃ (ν : @RadonSignedMeasure K (borelSub Z K))
        (hν : @IsRegularSignedMeasure K _ (borelSub Z K)
          (@RadonSignedMeasure.toSignedMeasure K (borelSub Z K) ν)),
        μ = CompactlySupportedRadonMeasure.ofCompactRadon hK ν hν := by
  refine ⟨fun hsupp ↦ ?_, ?_⟩
  · let _ : MeasurableSpace Z := borel Z
    have hBorelZ : BorelSpace Z := ⟨rfl⟩
    have he_closed : IsClosedEmbedding (Subtype.val : K → Z) :=
      hK.isClosed.isClosedEmbedding_subtypeVal
    have he_meas : MeasurableEmbedding (Subtype.val : K → Z) := he_closed.measurableEmbedding
    let posZ := μ.toSignedMeasure.toJordanDecomposition.posPart
    let negZ := μ.toSignedMeasure.toJordanDecomposition.negPart
    obtain ⟨I, hI, hIpos, hIneg⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
    have hKc : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
    have hposKc : posZ Kᶜ = 0 := by
      have h2 : μ.toSignedMeasure (Kᶜ ∩ Iᶜ) = 0 :=
        hsupp (Kᶜ ∩ Iᶜ) (hKc.inter hI.compl) (disjoint_compl_left.mono inter_subset_left le_rfl)
      have h3 : negZ.real (Kᶜ ∩ Iᶜ) = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hIneg, ENNReal.toReal_zero]
      have h4 : posZ.real (Kᶜ ∩ Iᶜ) = 0 := by
        have heq := μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hKc.inter hI.compl)
        rw [h2, h3, sub_zero] at heq; exact heq.symm
      rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at h4
      rw [← inter_union_compl Kᶜ I,
        measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
          (hKc.inter hI.compl), measure_mono_null inter_subset_right hIpos, h4, zero_add]
    have hnegKc : negZ Kᶜ = 0 := by
      have h2 : μ.toSignedMeasure (Kᶜ ∩ I) = 0 :=
        hsupp (Kᶜ ∩ I) (hKc.inter hI) (disjoint_compl_left.mono inter_subset_left le_rfl)
      have h3 : posZ.real (Kᶜ ∩ I) = 0 := by
        rw [measureReal_def, measure_mono_null inter_subset_right hIpos, ENNReal.toReal_zero]
      have h4 : negZ.real (Kᶜ ∩ I) = 0 := by
        have heq := μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hKc.inter hI)
        rw [h2, h3] at heq; linarith
      rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at h4
      rw [← inter_union_compl Kᶜ I,
        measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
          (hKc.inter hI.compl), h4, measure_mono_null inter_subset_right hIneg, zero_add]
    let posK : Measure K := posZ.comap Subtype.val
    let negK : Measure K := negZ.comap Subtype.val
    have hposK_apply (A : Set K) (hA : MeasurableSet A) : posK A = posZ (Subtype.val '' A) :=
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ he_meas.measurableSet_image.mpr hs) posZ hA
    have hnegK_apply (A : Set K) (hA : MeasurableSet A) : negK A = negZ (Subtype.val '' A) :=
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ he_meas.measurableSet_image.mpr hs) negZ hA
    have hfin_posK : IsFiniteMeasure posK :=
      ⟨by rw [hposK_apply univ MeasurableSet.univ]; exact measure_lt_top posZ _⟩
    have hfin_negK : IsFiniteMeasure negK :=
      ⟨by rw [hnegK_apply univ MeasurableSet.univ]; exact measure_lt_top negZ _⟩
    have hreg_posK : posK.InnerRegularCompactLTTop :=
      innerRegularCompactLTTop_comap_subtypeVal hK μ.isRegular.1
    have hreg_negK : negK.InnerRegularCompactLTTop :=
      innerRegularCompactLTTop_comap_subtypeVal hK μ.isRegular.2
    let ν : RadonSignedMeasure K :=
      RadonSignedMeasure.ofMeasure posK - RadonSignedMeasure.ofMeasure negK
    have hν_reg : IsRegularSignedMeasure ν.toSignedMeasure := by
      refine isRegularSignedMeasure_of_bounds (ρ₁ := posK) (ρ₂ := negK) hreg_posK hreg_negK ?_ ?_
      · intro A hA
        change posK.toSignedMeasure A - negK.toSignedMeasure A ≤ posK.real A
        rw [Measure.toSignedMeasure_apply_measurable hA,
          Measure.toSignedMeasure_apply_measurable hA]
        linarith [show (0 : ℝ) ≤ negK.real A from measureReal_nonneg]
      · intro A hA
        change -(posK.toSignedMeasure A - negK.toSignedMeasure A) ≤ negK.real A
        rw [Measure.toSignedMeasure_apply_measurable hA,
          Measure.toSignedMeasure_apply_measurable hA]
        linarith [show (0 : ℝ) ≤ posK.real A from measureReal_nonneg]
    refine ⟨ν, hν_reg, CompactlySupportedRadonMeasure.ext ?_⟩
    ext S hS
    rw [CompactlySupportedRadonMeasure.ofCompactRadon_toSignedMeasure,
      VectorMeasure.map_apply _ he_meas.measurable hS,
      ← SignedMeasure.toSignedMeasure_toJordanDecomposition μ.toSignedMeasure]
    simp only [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hS]
    change posZ.real S - negZ.real S =
      (posK.toSignedMeasure - negK.toSignedMeasure) (Subtype.val ⁻¹' S)
    rw [sub_apply,
      Measure.toSignedMeasure_apply_measurable (he_meas.measurable hS),
      Measure.toSignedMeasure_apply_measurable (he_meas.measurable hS),
      measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      hposK_apply _ (he_meas.measurable hS), hnegK_apply _ (he_meas.measurable hS)]
    have hS_split (ρ : Measure Z) (hρKc : ρ Kᶜ = 0) :
        ρ S = ρ ((Subtype.val : K → Z) '' ((Subtype.val : K → Z) ⁻¹' S)) := by
      have hsub : (Subtype.val : K → Z) '' ((Subtype.val : K → Z) ⁻¹' S) = S ∩ K := by
        ext z
        simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
          mem_inter_iff]
        tauto
      rw [hsub]; conv_lhs => rw [← inter_union_sdiff S K]
      rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hS.diff hK.isClosed.measurableSet), measure_mono_null (sdiff_subset_compl S K) hρKc,
        add_zero]
    rw [← hS_split posZ hposKc, ← hS_split negZ hnegKc]
  · rintro ⟨ν, hν, rfl⟩; exact supportedIn_ofCompactRadon hK ν hν

/-- Pairing bound $|\langle \mu, f \rangle| \le \|\mu\| \cdot \|f|_K\|$ whenever
$\mathrm{supp}(\mu) \subseteq K$ and $K$ is compact. -/
theorem abs_measurePairing_le [T2Space Z] {μ : CompactlySupportedRadonMeasure Z}
    {K : Set Z} (hK : IsCompact K) (hsupp : SupportedIn μ K) (f : C(Z, ℝ)) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    |measurePairing μ f| ≤ tvNorm μ * ‖f.restrict K‖ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨ν, hν, rfl⟩ := (supportedIn_iff_exists_ofCompactRadon hK).mp hsupp
  rw [measurePairing_ofCompactRadon, tvNorm_ofCompactRadon]
  let _ : MeasurableSpace Z := borel Z
  have hBorelK : BorelSpace K := ⟨borel_comap.symm⟩
  have h := ν.toSignedMeasure.norm_toC0Dual_integral_sub_le
    ⟨f.restrict K, (HasCompactSupport.of_compactSpace (f.restrict K)).is_zero_at_infty⟩
  rw [Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h
  exact h

end CompactlySupportedMeasures

end

end Papers.arxiv_2507_09670
