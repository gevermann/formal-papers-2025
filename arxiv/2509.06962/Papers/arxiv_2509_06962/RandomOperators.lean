module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Defs
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Contraction
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2509_06962.FixedPointTheorems

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Applications to Random Operators in $L^p$ Spaces (`arXiv:2509.06962`)

This module formalizes Section 4.1 (`Random Operators in L^p Spaces`, Proposition 4.1) of Elvin
Rada, *"Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric
Spaces"* (`arXiv:2509.06962`), on genuine `MeasureTheory.Lp` spaces:

1. **Almost-everywhere cone subset (`aeConeSet`)**: the closed convex cone
   `aeConeSet p μ P = {X : Lp E p μ | ∀ᵐ ω ∂μ, X ω ∈ P}` associated with a closed cone `P ⊆ E`.
2. **Proposition 4.1 (`\label{prop:random}`, repaired probabilistic bounds in `Lp`)**:
   - `randomOperator_ae_lukasiewicz_bound`: for any self-map `T : Lp E p μ → Lp E p μ` on a
     probability space satisfying the pointwise almost-everywhere Kannan maximum inequality
     `‖(T X) ω - (T Y) ω‖ ≤ (2 * α) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖` with `0 < α`,
     `lpDistFun p μ (T X) (T Y) t` is bounded below by
     `tNormLukasiewicz (lpDistFun p μ X (T X) (t / (2 * α))) (lpDistFun p μ Y (T Y) (t / (2 * α)))`.
   - `randomOperator_ae_lukasiewicz_bound_of_lt_half`: sharp `t / α` variant matching Proposition
     4.1's exact argument for `‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖`.
3. **Proposition 4.1 (`\label{prop:random}`, repaired norm-Kannan cone contraction in `Lp`)**:
   - `randomOperator_isKannanContraction_of_ae`: lifts the pointwise a.s. maximum Kannan
     inequality with `0 < α < 1 / 2` and `1 ≤ p` to `IsKannanContraction α T` in `Lp E p μ`.
   - `randomOperator_cone_fixedPoint_of_lp_kannan`: on `aeConeSet p μ P` (`1 ≤ p`, complete Banach
     space `E`), a `‖·‖`-Kannan contraction (`IsKannanContraction α T`) preserving `aeConeSet p μ P`
     is a probabilistic Kannan contraction on `(Lp E p μ, metricDistFun)` and admits a unique
     fixed point in `aeConeSet p μ P`.
   - `randomOperator_ae_cone_fixedPoint`: combines `randomOperator_isKannanContraction_of_ae` and
     `randomOperator_cone_fixedPoint_of_lp_kannan` to deduce both `IsProbKannanContraction` on
     `(Lp E p μ, metricDistFun)` and a unique fixed point in `aeConeSet p μ P` directly from the
     pointwise a.s. Kannan inequality and cone invariance.
4. **Non-vacuity witnesses (`randomOperator_positive_witness`,
   `randomOperator_ae_positive_witness`)**: concrete non-degenerate positive witnesses on the
   uniform probability measure over `Fin 2`.

## Main declarations

- `Papers.arxiv_2509_06962.aeConeSet`, `Papers.arxiv_2509_06962.mem_aeConeSet_iff`,
  `Papers.arxiv_2509_06962.isClosed_aeConeSet`, `Papers.arxiv_2509_06962.zero_mem_aeConeSet`.
- `Papers.arxiv_2509_06962.randomOperator_ae_lukasiewicz_bound`,
  `Papers.arxiv_2509_06962.randomOperator_ae_lukasiewicz_bound_of_lt_half`,
  `Papers.arxiv_2509_06962.randomOperator_isKannanContraction_of_ae`,
  `Papers.arxiv_2509_06962.randomOperator_cone_fixedPoint_of_lp_kannan`,
  `Papers.arxiv_2509_06962.randomOperator_ae_cone_fixedPoint`,
  `Papers.arxiv_2509_06962.randomOperator_positive_witness`,
  `Papers.arxiv_2509_06962.randomOperator_ae_positive_witness`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 4.1, Proposition 4.1 (`\label{prop:random}`, lines 317–340):
    `Papers.arxiv_2509_06962.aeConeSet`, `Papers.arxiv_2509_06962.isClosed_aeConeSet`,
    `Papers.arxiv_2509_06962.randomOperator_ae_lukasiewicz_bound`,
    `Papers.arxiv_2509_06962.randomOperator_ae_lukasiewicz_bound_of_lt_half`,
    `Papers.arxiv_2509_06962.randomOperator_isKannanContraction_of_ae`,
    `Papers.arxiv_2509_06962.randomOperator_cone_fixedPoint_of_lp_kannan`,
    `Papers.arxiv_2509_06962.randomOperator_ae_cone_fixedPoint`,
    `Papers.arxiv_2509_06962.randomOperator_positive_witness`,
    `Papers.arxiv_2509_06962.randomOperator_ae_positive_witness`.

## Formalization notes

See `Papers/arxiv_2509_06962/README.md` (`## Formalization Notes`) for Proposition 4.1
(minimum vs Łukasiewicz union bound, `2 * α` vs `α` constant mismatch, and explicit
cone-invariance assumption).
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric MeasureTheory PaperLib.ProbabilisticMetric Set
open scoped ENNReal NNReal Topology

section RandomOperators

/-- Closed convex cone `{X : Lp E p μ | ∀ᵐ ω ∂μ, X ω ∈ P}` in `Lp E p μ` associated with a
closed cone `P ⊆ E`. -/
@[expose] def aeConeSet {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (p : ℝ≥0∞)
    (μ : Measure Ω) (P : Set E) : Set (Lp E p μ) :=
  {X | ∀ᵐ ω ∂μ, X ω ∈ P}

lemma mem_aeConeSet_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {p : ℝ≥0∞}
    {μ : Measure Ω} {P : Set E} {X : Lp E p μ} :
    X ∈ aeConeSet p μ P ↔ ∀ᵐ ω ∂μ, X ω ∈ P := Iff.rfl

/-- If `P ⊆ E` is closed and `1 ≤ p`, then `aeConeSet p μ P` is closed in `Lp E p μ`. -/
theorem isClosed_aeConeSet {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω) {P : Set E} (hP : IsClosed P) :
    IsClosed (aeConeSet p μ P) := by
  refine isSeqClosed_iff_isClosed.mp fun u L hu hlim ↦ ?_
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, u (ns k) ω ∈ P := ae_all_iff.mpr fun k ↦ hu (ns k)
  filter_upwards [hns_ae, hmem_all] with ω hω_lim hω_mem
  exact hP.mem_of_tendsto hω_lim (Filter.Eventually.of_forall hω_mem)

/-- If `P ⊆ E` is a cone, then `aeConeSet p μ P` is nonempty (containing `0`). -/
theorem zero_mem_aeConeSet {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} {μ : Measure Ω} {P : Set E} (hP : IsCone P) :
    (0 : Lp E p μ) ∈ aeConeSet p μ P := by
  filter_upwards [Lp.coeFn_zero E p μ] with ω hω
  rw [hω, Pi.zero_apply]
  exact hP.zero_mem

/-- **Proposition 4.1 (`\label{prop:random}`, repaired probabilistic bound in `Lp`)**:
If `T : Lp E p μ → Lp E p μ` satisfies the pointwise almost-everywhere inequality
`‖(T X) ω - (T Y) ω‖ ≤ (2 * α) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖` with `0 < α` on a
probability space `(Ω, μ)`, then `lpDistFun p μ (T X) (T Y) t` is bounded below by the
Łukasiewicz `t`-norm `tNormLukasiewicz (lpDistFun p μ X (T X) (t / (2 * α)))
(lpDistFun p μ Y (T Y) (t / (2 * α)))` (whereas replacing `tNormLukasiewicz` by `min` fails in
general; see `Papers.arxiv_2509_06962.ApplicationCounterexamples`). -/
theorem randomOperator_ae_lukasiewicz_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (p : ℝ≥0∞) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) {T : Lp E p μ → Lp E p μ}
    (hT : ∀ X Y : Lp E p μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ (2 * α) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖)
    (X Y : Lp E p μ) (t : ℝ) :
    tNormLukasiewicz (lpDistFun p μ X (T X) (t / (2 * α)))
      (lpDistFun p μ Y (T Y) (t / (2 * α))) ≤ lpDistFun p μ (T X) (T Y) t := by
  have h2α : 0 < 2 * α := by linarith
  let A : Set Ω := {ω | ‖X ω - (T X) ω‖ < t / (2 * α)}
  let B : Set Ω := {ω | ‖Y ω - (T Y) ω‖ < t / (2 * α)}
  let C : Set Ω := {ω | ‖(T X) ω - (T Y) ω‖ < t}
  have hmA : NullMeasurableSet A μ :=
    nullMeasurableSet_lt
      (((Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable (T X))).norm.aemeasurable)
      aemeasurable_const
  have hmB : NullMeasurableSet B μ :=
    nullMeasurableSet_lt
      (((Lp.aestronglyMeasurable Y).sub (Lp.aestronglyMeasurable (T Y))).norm.aemeasurable)
      aemeasurable_const
  have hmC : NullMeasurableSet C μ :=
    nullMeasurableSet_lt
      (((Lp.aestronglyMeasurable (T X)).sub (Lp.aestronglyMeasurable (T Y))).norm.aemeasurable)
      aemeasurable_const
  have hcompl : ∀ {S : Set Ω}, NullMeasurableSet S μ → μ.real S + μ.real Sᶜ = 1 := by
    intro S hS
    obtain ⟨U, hU_meas, hSU⟩ := hS
    have hadd : μ U + μ Uᶜ = 1 := by
      simpa only [measure_univ] using measure_add_measure_compl hU_meas (μ := μ)
    rw [measureReal_congr hSU, measureReal_congr hSU.compl, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd, ENNReal.toReal_one]
  have hC_sub_union : μ Cᶜ ≤ μ (Aᶜ ∪ Bᶜ) := by
    refine measure_mono_ae ?_
    filter_upwards [hT X Y] with ω hω hC_not
    change ¬ ‖(T X) ω - (T Y) ω‖ < t at hC_not
    rw [not_lt] at hC_not
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or] at hnot
    have hX : ‖X ω - (T X) ω‖ < t / (2 * α) := by simpa [A] using hnot.1
    have hY : ‖Y ω - (T Y) ω‖ < t / (2 * α) := by simpa [B] using hnot.2
    have hmax : max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖ < t / (2 * α) := max_lt hX hY
    have hmul : (2 * α) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖ < t := by
      rwa [lt_div_iff₀ h2α, mul_comm] at hmax
    exact absurd (hω.trans_lt hmul) (not_lt.mpr hC_not)
  have hmeas_compl : μ.real Cᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    have h1 : μ.real Cᶜ ≤ μ.real (Aᶜ ∪ Bᶜ) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hC_sub_union
    exact h1.trans (measureReal_union_le _ _)
  have hcA := hcompl hmA
  have hcB := hcompl hmB
  have hcC := hcompl hmC
  have hC_nonneg : 0 ≤ μ.real C := measureReal_nonneg
  simp only [tNormLukasiewicz_apply, lpDistFun_apply, probDistFun_apply]
  change max (μ.real A + μ.real B - 1) 0 ≤ μ.real C
  exact max_le (by linarith) hC_nonneg

/-- **Proposition 4.1 (`\label{prop:random}`, exact `t / α` probabilistic bound in `Lp`)**:
If `T : Lp E p μ → Lp E p μ` satisfies the pointwise almost-everywhere Kannan maximum inequality
`‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖` with `0 < α` on a probability
space `(Ω, μ)`, then `lpDistFun p μ (T X) (T Y) t` is bounded below by
`tNormLukasiewicz (lpDistFun p μ X (T X) (t / α)) (lpDistFun p μ Y (T Y) (t / α))`. -/
theorem randomOperator_ae_lukasiewicz_bound_of_lt_half {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (p : ℝ≥0∞) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) {T : Lp E p μ → Lp E p μ}
    (hT : ∀ X Y : Lp E p μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖)
    (X Y : Lp E p μ) (t : ℝ) :
    tNormLukasiewicz (lpDistFun p μ X (T X) (t / α))
      (lpDistFun p μ Y (T Y) (t / α)) ≤ lpDistFun p μ (T X) (T Y) t := by
  have h2 : 2 * (α / 2) = α := mul_div_cancel₀ α two_ne_zero
  have hT' : ∀ X Y : Lp E p μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ (2 * (α / 2)) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖ := by
    simpa only [h2] using hT
  simpa only [h2] using randomOperator_ae_lukasiewicz_bound p μ (half_pos hα0) hT' X Y t

/-- **Proposition 4.1 (`\label{prop:random}`, `Lp` Kannan contraction from a.s. bound)**:
For `1 ≤ p` and `0 < α < 1 / 2`, any operator `T : Lp E p μ → Lp E p μ` satisfying the pointwise
almost-everywhere Kannan maximum inequality
`‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖` is a norm-Kannan contraction
`IsKannanContraction α T` on `Lp E p μ`. -/
theorem randomOperator_isKannanContraction_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) {T : Lp E p μ → Lp E p μ}
    (hT : ∀ X Y : Lp E p μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖) :
    IsKannanContraction α T := by
  refine ⟨hα0.le, hαhalf, fun X Y ↦ ?_⟩
  let g₁ : Ω → ℝ := fun ω ↦ ‖X ω - (T X) ω‖
  let g₂ : Ω → ℝ := fun ω ↦ ‖Y ω - (T Y) ω‖
  have hm_TX_TY : AEStronglyMeasurable (fun ω ↦ (T X) ω - (T Y) ω) μ :=
    (Lp.aestronglyMeasurable (T X)).sub (Lp.aestronglyMeasurable (T Y))
  have hm_X_TX : AEStronglyMeasurable (fun ω ↦ X ω - (T X) ω) μ :=
    (Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable (T X))
  have hm_Y_TY : AEStronglyMeasurable (fun ω ↦ Y ω - (T Y) ω) μ :=
    (Lp.aestronglyMeasurable Y).sub (Lp.aestronglyMeasurable (T Y))
  have hae : ∀ᵐ ω ∂μ, ‖(T X) ω - (T Y) ω‖ ≤ ‖(α • (g₁ + g₂)) ω‖ := by
    filter_upwards [hT X Y] with ω hω
    have hmax : max (g₁ ω) (g₂ ω) ≤ g₁ ω + g₂ ω :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hnonneg : 0 ≤ α * (g₁ ω + g₂ ω) := by positivity
    calc ‖(T X) ω - (T Y) ω‖
        ≤ α * max (g₁ ω) (g₂ ω) := hω
      _ ≤ α * (g₁ ω + g₂ ω) := mul_le_mul_of_nonneg_left hmax hα0.le
      _ = ‖(α • (g₁ + g₂)) ω‖ := by
        rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.norm_of_nonneg hnonneg]
  have heLp : eLpNorm (⇑(T X - T Y)) p μ ≤
      ‖α‖ₑ * (eLpNorm (⇑(X - T X)) p μ + eLpNorm (⇑(Y - T Y)) p μ) := by
    calc eLpNorm (⇑(T X - T Y)) p μ
        = eLpNorm (fun ω ↦ (T X) ω - (T Y) ω) p μ :=
          eLpNorm_congr_ae (Lp.coeFn_sub (T X) (T Y))
      _ ≤ eLpNorm (α • (g₁ + g₂)) p μ := eLpNorm_mono_ae hm_TX_TY hae
      _ = ‖α‖ₑ * eLpNorm (g₁ + g₂) p μ := eLpNorm_const_smul α (g₁ + g₂) p μ
      _ ≤ ‖α‖ₑ * (eLpNorm g₁ p μ + eLpNorm g₂ p μ) := by
          gcongr
          exact eLpNorm_add_le Fact.out
      _ = ‖α‖ₑ * (eLpNorm (⇑(X - T X)) p μ + eLpNorm (⇑(Y - T Y)) p μ) := by
          rw [eLpNorm_norm _ hm_X_TX, eLpNorm_norm _ hm_Y_TY]
          exact congrArg (‖α‖ₑ * ·)
            (congrArg₂ (· + ·) (eLpNorm_congr_ae (Lp.coeFn_sub X (T X))).symm
              (eLpNorm_congr_ae (Lp.coeFn_sub Y (T Y))).symm)
  have hfin1 : eLpNorm (⇑(X - T X)) p μ ≠ ⊤ := (Lp.memLp (X - T X)).eLpNorm_lt_top.ne
  have hfin2 : eLpNorm (⇑(Y - T Y)) p μ ≠ ⊤ := (Lp.memLp (Y - T Y)).eLpNorm_lt_top.ne
  have hfin_rhs : ‖α‖ₑ * (eLpNorm (⇑(X - T X)) p μ + eLpNorm (⇑(Y - T Y)) p μ) ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
  calc dist (T X) (T Y)
      = (eLpNorm (⇑(T X - T Y)) p μ).toReal := by rw [dist_eq_norm, Lp.norm_def]
    _ ≤ (‖α‖ₑ * (eLpNorm (⇑(X - T X)) p μ + eLpNorm (⇑(Y - T Y)) p μ)).toReal :=
        ENNReal.toReal_mono hfin_rhs heLp
    _ = α * (dist X (T X) + dist Y (T Y)) := by
        rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hα0.le,
          ENNReal.toReal_add hfin1 hfin2, ← Lp.norm_def, ← Lp.norm_def,
          ← dist_eq_norm, ← dist_eq_norm]

/-- **Proposition 4.1 (`\label{prop:random}`, repaired norm-Kannan cone contraction in `Lp`)**:
For `1 ≤ p`, complete Banach space `E`, closed cone `P ⊆ E`, and a `‖·‖`-Kannan contraction
`T : Lp E p μ → Lp E p μ` (`IsKannanContraction α T`) preserving `aeConeSet p μ P`:
1. `T` is a probabilistic Kannan contraction with parameter `α` on `(Lp E p μ, metricDistFun)`.
2. `T` admits a unique fixed point inside the closed cone `aeConeSet p μ P`. -/
theorem randomOperator_cone_fixedPoint_of_lp_kannan {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : Measure Ω) {P : Set E} (hP : IsCone P) {α : ℝ} (hα0 : 0 < α)
    {T : Lp E p μ → Lp E p μ} (hK : IsKannanContraction α T)
    (hmaps : Set.MapsTo T (aeConeSet p μ P) (aeConeSet p μ P)) :
    IsProbKannanContraction (metricDistFun : Lp E p μ → Lp E p μ → ℝ → ℝ) α T ∧
      (∃! X : Lp E p μ, X ∈ aeConeSet p μ P ∧ Function.IsFixedPt T X) := by
  have hprob : IsProbKannanContraction (metricDistFun : Lp E p μ → Lp E p μ → ℝ → ℝ) α T := by
    refine isProbKannanContraction_iff.mpr ⟨hα0, hK.2.1, fun X Y t ht ↦ ?_⟩
    simp only [metricDistFun_apply, unitStepDist_apply]
    by_cases hX : dist X (T X) < t / (2 * α) <;>
      by_cases hY : dist Y (T Y) < t / (2 * α)
    · have hmax : max (dist X (T X)) (dist Y (T Y)) < t / (2 * α) := max_lt hX hY
      have hsum : dist X (T X) + dist Y (T Y) < t / α := by
        have hlt2 : 2 * max (dist X (T X)) (dist Y (T Y)) < 2 * (t / (2 * α)) := by linarith
        have h2t : 2 * (t / (2 * α)) = t / α := by field_simp
        nlinarith [le_max_left (dist X (T X)) (dist Y (T Y)),
          le_max_right (dist X (T X)) (dist Y (T Y))]
      have hdist : dist (T X) (T Y) < t := by
        have h1 : α * (dist X (T X) + dist Y (T Y)) < α * (t / α) :=
          mul_lt_mul_of_pos_left hsum hα0
        have ha : α * (t / α) = t := mul_div_cancel₀ t hα0.ne'
        exact (hK.2.2 X Y).trans_lt (h1.trans_eq ha)
      simp only [hX, hY, hdist, ↓reduceIte, min_self, le_refl]
    · simp only [hX, hY, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hX, hY, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hX, hY, ↓reduceIte]; split_ifs <;> norm_num
  have hcompl : CompleteSpace (aeConeSet p μ P) :=
    (isClosed_aeConeSet p μ hP.isClosed).completeSpace_coe
  have hne : Nonempty (aeConeSet p μ P) := ⟨⟨0, zero_mem_aeConeSet hP⟩⟩
  let Tcone : aeConeSet p μ P → aeConeSet p μ P := hmaps.restrict T _ _
  have hKcone : IsKannanContraction α Tcone := ⟨hK.1, hK.2.1, fun X Y ↦ hK.2.2 X.1 Y.1⟩
  obtain ⟨Xstar, hXfix, hXuniq⟩ := hKcone.existsUnique_fixedPt
  refine ⟨hprob, ⟨Xstar.1, ⟨Xstar.2, Subtype.ext_iff.mp hXfix⟩, fun Y ⟨hYmem, hYfix⟩ ↦ ?_⟩⟩
  exact congrArg Subtype.val (hXuniq ⟨Y, hYmem⟩ (Subtype.ext hYfix))

/-- **Proposition 4.1 (`\label{prop:random}`, combined a.s. cone fixed-point theorem)**:
For `1 ≤ p`, complete Banach space `E`, closed cone `P ⊆ E`, `0 < α < 1 / 2`, and an operator
`T : Lp E p μ → Lp E p μ` preserving `aeConeSet p μ P` and satisfying the pointwise a.s. Kannan
maximum inequality `‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖`, `T` is a
probabilistic Kannan contraction on `(Lp E p μ, metricDistFun)` and admits a unique fixed point in
`aeConeSet p μ P`. -/
theorem randomOperator_ae_cone_fixedPoint {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : Measure Ω) {P : Set E} (hP : IsCone P) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {T : Lp E p μ → Lp E p μ}
    (hT : ∀ X Y : Lp E p μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ α * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖)
    (hmaps : Set.MapsTo T (aeConeSet p μ P) (aeConeSet p μ P)) :
    IsProbKannanContraction (metricDistFun : Lp E p μ → Lp E p μ → ℝ → ℝ) α T ∧
      (∃! X : Lp E p μ, X ∈ aeConeSet p μ P ∧ Function.IsFixedPt T X) :=
  randomOperator_cone_fixedPoint_of_lp_kannan μ hP hα0
    (randomOperator_isKannanContraction_of_ae p μ hα0 hαhalf hT) hmaps

/-- Non-degenerate positive witness for Proposition 4.1 on the two-point uniform probability
space `Fin 2`, `E = ℝ`, `P = [0, ∞)`: the piecewise discontinuous operator `T X = 1` if `‖X‖ ≤ 5`
else `0` satisfies `IsKannanContraction (1 / 4)` and `randomOperator_cone_fixedPoint_of_lp_kannan`
on `aeConeSet 2 ((1 / 2) • Measure.count) (Set.Ici 0)` with unique fixed point `1`. -/
theorem randomOperator_positive_witness :
    let μ : Measure (Fin 2) := ((1 / 2 : ℝ≥0∞) • Measure.count)
    let T : Lp ℝ 2 μ → Lp ℝ 2 μ :=
      fun X ↦ if ‖X‖ ≤ 5 then MemLp.toLp (fun _ ↦ (1 : ℝ))
        (by
          have : IsFiniteMeasure μ := by
            refine ⟨?_⟩
            simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ]
            exact ENNReal.mul_lt_top (by simp) (by simp)
          exact memLp_const 1) else 0
    IsKannanContraction (1 / 4) T ∧
      Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) ∧
      (∃! X : Lp ℝ 2 μ, X ∈ aeConeSet 2 μ (Set.Ici 0) ∧ Function.IsFixedPt T X) := by
  intro μ T
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num [ENNReal.inv_mul_cancel]
  let c₁ : Lp ℝ 2 μ := MemLp.toLp (fun _ ↦ (1 : ℝ)) (memLp_const 1)
  have hc₁_norm : ‖c₁‖ = 1 := by
    have hnorm := Lp.norm_toLp (p := 2) (fun _ : Fin 2 ↦ (1 : ℝ)) (memLp_const (μ := μ) 1)
    rw [eLpNorm_const (c := (1 : ℝ)) (by norm_num) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_one, ENNReal.toReal_one] at hnorm
    simpa [c₁] using hnorm
  have hK : IsKannanContraction (1 / 4) T := by
    refine ⟨by norm_num, by norm_num, fun X Y ↦ ?_⟩
    dsimp only [T]
    split_ifs with hX hY hY
    · rw [dist_self]; positivity
    · change dist c₁ 0 ≤ 1 / 4 * (dist X c₁ + dist Y 0)
      rw [dist_zero_right, hc₁_norm, dist_zero_right]
      have hYgt : 5 < ‖Y‖ := not_le.mp hY
      linarith [dist_nonneg (x := X) (y := c₁)]
    · change dist 0 c₁ ≤ 1 / 4 * (dist X 0 + dist Y c₁)
      rw [dist_zero_left, hc₁_norm, dist_zero_right]
      have hXgt : 5 < ‖X‖ := not_le.mp hX
      linarith [dist_nonneg (x := Y) (y := c₁)]
    · rw [dist_self]; positivity
  have hmaps : Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) := by
    intro X _
    dsimp only [T]
    split_ifs
    · change c₁ ∈ aeConeSet 2 μ (Set.Ici 0)
      filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (1 : ℝ))] with ω hω
      rw [hω, Set.mem_Ici]
      exact zero_le_one
    · exact zero_mem_aeConeSet isCone_Ici
  exact ⟨hK, hmaps,
    (randomOperator_cone_fixedPoint_of_lp_kannan μ isCone_Ici (by norm_num) hK hmaps).2⟩

/-- Pointwise almost-everywhere positive witness for `randomOperator_ae_cone_fixedPoint` on
`Fin 2`, `μ = (1 / 2) • Measure.count`, `E = ℝ`, `P = [0, ∞)`: the coordinatewise discontinuous
threshold operator `(T X) ω = if ‖X ω‖ ≤ 5 then 1 else 0` satisfies the pointwise a.s. Kannan
inequality with `α = 1 / 4`, preserves `aeConeSet 2 μ (Set.Ici 0)`, and admits a unique fixed
point in `aeConeSet 2 μ (Set.Ici 0)`. -/
theorem randomOperator_ae_positive_witness :
    let μ : Measure (Fin 2) := ((1 / 2 : ℝ≥0∞) • Measure.count)
    let T : Lp ℝ 2 μ → Lp ℝ 2 μ :=
      fun X ↦ MemLp.toLp (fun ω ↦ if ‖X ω‖ ≤ 5 then (1 : ℝ) else 0)
        (by
          have : IsFiniteMeasure μ := by
            refine ⟨?_⟩
            simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ]
            exact ENNReal.mul_lt_top (by simp) (by simp)
          exact MemLp.of_bound AEStronglyMeasurable.of_discrete 1
            (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num))
    (∀ X Y : Lp ℝ 2 μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ (1 / 4 : ℝ) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖) ∧
      Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) ∧
      (∃! X : Lp ℝ 2 μ, X ∈ aeConeSet 2 μ (Set.Ici 0) ∧ Function.IsFixedPt T X) := by
  intro μ T
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hmem : ∀ X : Lp ℝ 2 μ, MemLp (fun ω ↦ if ‖X ω‖ ≤ 5 then (1 : ℝ) else 0) 2 μ :=
    fun X ↦ MemLp.of_bound AEStronglyMeasurable.of_discrete 1
      (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  have hT : ∀ X Y : Lp ℝ 2 μ, ∀ᵐ ω ∂μ,
      ‖(T X) ω - (T Y) ω‖ ≤ (1 / 4 : ℝ) * max ‖X ω - (T X) ω‖ ‖Y ω - (T Y) ω‖ := by
    intro X Y
    filter_upwards [MemLp.coeFn_toLp (hmem X), MemLp.coeFn_toLp (hmem Y)] with ω hXω hYω
    rw [hXω, hYω]
    split_ifs with hX hY hY
    · simp only [sub_self, norm_zero]; positivity
    · have hYgt : 5 < ‖Y ω‖ := not_le.mp hY
      have h1 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
      have h2 : ‖Y ω - 0‖ = ‖Y ω‖ := by simp
      rw [h1, h2]
      linarith [le_max_right ‖X ω - 1‖ ‖Y ω‖]
    · have hXgt : 5 < ‖X ω‖ := not_le.mp hX
      have h1 : ‖(0 : ℝ) - 1‖ = 1 := by norm_num
      have h2 : ‖X ω - 0‖ = ‖X ω‖ := by simp
      rw [h1, h2]
      linarith [le_max_left ‖X ω‖ ‖Y ω - 1‖]
    · simp only [sub_self, norm_zero]; positivity
  have hmaps : Set.MapsTo T (aeConeSet 2 μ (Set.Ici 0)) (aeConeSet 2 μ (Set.Ici 0)) := by
    intro X _
    filter_upwards [MemLp.coeFn_toLp (hmem X)] with ω hXω
    rw [hXω, Set.mem_Ici]
    split_ifs <;> norm_num
  exact ⟨hT, hmaps,
    (randomOperator_ae_cone_fixedPoint μ isCone_Ici (by norm_num) (by norm_num) hT hmaps).2⟩

end RandomOperators

end Papers.arxiv_2509_06962
