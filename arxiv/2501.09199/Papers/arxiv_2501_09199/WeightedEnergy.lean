module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.CapacityBridge

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Weighted Logarithmic Energy, Weak-* Lower Semicontinuity, and Baire Test Measures

Weighted logarithmic energy `I_φ(μ) = I(μ) + 2 ∫ φ dμ` on `Δ = [-1, 1]` for admissible external
fields `φ`, monotone infimal-convolution representation, weak-* lower semicontinuity along
sequences supported on `Δ`, and Baire-category existence of a finite-energy admissible measure.

## Main declarations

* `Papers.arxiv_2501_09199.fieldIntegral`, `Papers.arxiv_2501_09199.weightedEnergy`:
  external-field integral and weighted logarithmic energy on `deltaSet`.
* `Papers.arxiv_2501_09199.weightedEnergy_lt_top_iff`,
  `Papers.arxiv_2501_09199.weightedEnergy_eq_coe_of_lt_top`: finiteness characterization and
  finite-real energy decomposition.
* `Papers.arxiv_2501_09199.weightedEnergy_le_of_tendsto_of_eventually_le`: weak-* lower
  semicontinuity of `weightedEnergy` along converging sequences supported on `deltaSet`.
* `Papers.arxiv_2501_09199.exists_isMassSupported_weightedEnergy_lt_top`: existence of a
  finite-energy measure of prescribed mass with finite weighted energy via Baire's theorem.

## Source correspondence

Supports Section 2 (`main.tex:219-237`) of `main.tex` under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: External-field integrals, weighted energy, and monotone representation -/

/-- Real external-field integral `∫_Δ φ dμ = ∫⁺ φ⁺ dμ - ∫⁺ φ⁻ dμ` for measures supported on
`deltaSet`. -/
noncomputable def fieldIntegral (φ : ℝ → EReal) (μ : Measure ℝ) : ℝ :=
  (∫⁻ x in deltaSet, (φ x).toENNReal ∂μ).toReal -
    (∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ).toReal

/-- Definitional unfolding of `fieldIntegral`. -/
theorem fieldIntegral_def (φ : ℝ → EReal) (μ : Measure ℝ) :
    fieldIntegral φ μ =
      (∫⁻ x in deltaSet, (φ x).toENNReal ∂μ).toReal -
        (∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ).toReal := by rfl

/-- Weighted logarithmic energy `I_φ(μ) = ∬ -log |x - y| d(μ × μ) + 2 ∫_Δ φ dμ` in `EReal` for
finite measures supported on `deltaSet = [-1, 1]`. -/
noncomputable def weightedEnergy (φ : ℝ → EReal) (μ : Measure ℝ) : EReal :=
  ((shiftedLogEnergy μ μ : ℝ≥0∞) : EReal) -
    ((μ.real Set.univ ^ 2 * Real.log 2 : ℝ) : EReal) +
    2 * (((∫⁻ x in deltaSet, (φ x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ : ℝ≥0∞) : EReal))

/-- Definitional unfolding of `weightedEnergy`. -/
theorem weightedEnergy_def (φ : ℝ → EReal) (μ : Measure ℝ) :
    weightedEnergy φ μ =
      ((shiftedLogEnergy μ μ : ℝ≥0∞) : EReal) -
        ((μ.real Set.univ ^ 2 * Real.log 2 : ℝ) : EReal) +
        2 * (((∫⁻ x in deltaSet, (φ x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ : ℝ≥0∞) : EReal)) := by rfl

/-- Any admissible external field `φ` on `deltaSet` admits a nonnegative real lower bound `-M`
and takes a finite value at `0 ∈ deltaSet`. -/
theorem exists_neg_le_of_isAdmissibleField {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x) ∧
      ∃ x₀ ∈ deltaSet, φ x₀ < ⊤ := by
  obtain ⟨hφ_lsc, hφ_bot, hφ_fin⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨c₀, hc₀⟩ := IsCompact.exists_real_le_of_lowerSemicontinuousOn_ereal
    isCompact_deltaSet hφ_lsc hφ_bot
  refine ⟨max (-c₀) 0, le_max_right _ _, fun x hx ↦ ?_,
    0, (mem_deltaSet_iff 0).2 ⟨by norm_num, by norm_num⟩,
      hφ_fin 0 ⟨by norm_num, by norm_num⟩⟩
  have hle : -max (-c₀) 0 ≤ c₀ := by linarith [le_max_left (-c₀) 0]
  exact (EReal.coe_le_coe_iff.2 hle).trans (hc₀ x hx)

private lemma toENNReal_coe_real (r : ℝ) : ((r : ℝ) : EReal).toENNReal = ENNReal.ofReal r := by simp

private noncomputable def shiftENN (φ : ℝ → EReal) (M : ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if x ∈ deltaSet then ⨆ n : ℕ, ENNReal.ofReal (phiInfConv φ n x + M) else 0

private lemma measurable_shiftENN (φ : ℝ → EReal) (hφ : IsAdmissibleField φ) (M : ℝ)
    (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x) : Measurable (shiftENN φ M) := by
  classical
  obtain ⟨hφ_lsc, _, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨_, _, _, hne⟩ := exists_neg_le_of_isAdmissibleField hφ
  have hcont := (lsc_infConv_monotone_approx hφ_lsc hc₀ hne).1
  have hmeas_d : MeasurableSet {x : ℝ | x ∈ deltaSet} := by
    simpa only [Set.ofPred_mem_eq] using isClosed_deltaSet.measurableSet
  refine Measurable.ite hmeas_d ?_ measurable_const
  exact Measurable.iSup fun n ↦
    ENNReal.continuous_ofReal.measurable.comp ((hcont n).measurable.add measurable_const)

private lemma shiftENN_eq_toENNReal_add (φ : ℝ → EReal) (hφ : IsAdmissibleField φ) (M : ℝ)
    (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x) {x : ℝ} (hx : x ∈ deltaSet) :
    shiftENN φ M x = (φ x + (M : EReal)).toENNReal := by
  classical
  obtain ⟨hφ_lsc, _, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨_, _, _, hne⟩ := exists_neg_le_of_isAdmissibleField hφ
  have happrox := lsc_infConv_monotone_approx hφ_lsc hc₀ hne
  have hle_approx := happrox.2.2.2.2.1
  have hsup := happrox.2.2.2.2.2 x hx
  simp only [shiftENN, hx, ↓reduceIte]
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · have hcoe : ENNReal.ofReal (phiInfConv φ n x + M) =
        (((phiInfConv φ n x : ℝ) : EReal) + (M : EReal)).toENNReal := by
      rw [← EReal.coe_add, toENNReal_coe_real]
    rw [hcoe]
    exact EReal.toENNReal_le_toENNReal (add_le_add (hle_approx n x hx) le_rfl)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    by_cases hφtop : φ x = ⊤
    · exfalso
      set B : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (phiInfConv φ n x + M)
      have hlt_top : ((B.toReal + 1 - M : ℝ) : EReal) < φ x := hφtop ▸ EReal.coe_lt_top _
      rw [← hsup, lt_iSup_iff] at hlt_top
      obtain ⟨n, hn⟩ := hlt_top
      rw [EReal.coe_lt_coe_iff] at hn
      have h1 : ENNReal.ofReal (B.toReal + 1) ≤ B :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans
          (le_iSup (fun k ↦ ENNReal.ofReal (phiInfConv φ k x + M)) n)
      have h2 := ENNReal.toReal_mono htop.ne h1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      linarith
    have hbotφ : φ x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (-M)) (hc₀ x hx)).ne'
    set r : ℝ := (φ x).toReal
    have hcoeφ : φ x = (r : EReal) := (EReal.coe_toReal hφtop hbotφ).symm
    have hnn : 0 ≤ r + M := by
      have h1 := hc₀ x hx
      rw [hcoeφ, EReal.coe_le_coe_iff] at h1
      linarith
    have hval : (φ x + (M : EReal)).toENNReal = ENNReal.ofReal (r + M) := by
      rw [hcoeφ, ← EReal.coe_add, toENNReal_coe_real]
    rcases eq_or_lt_of_le hnn with h0 | _
    · rw [hval, ← h0, ENNReal.ofReal_zero]; exact zero_le
    have hlt_sub : ((r - (ε : ℝ) / 2 : ℝ) : EReal) < φ x := by
      rw [hcoeφ, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < ε from hε]
    rw [← hsup, lt_iSup_iff] at hlt_sub
    obtain ⟨n, hn⟩ := hlt_sub
    rw [EReal.coe_lt_coe_iff] at hn
    have hstep : ENNReal.ofReal (r + M - (ε : ℝ) / 2) ≤
        ⨆ k : ℕ, ENNReal.ofReal (phiInfConv φ k x + M) :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (le_iSup (fun k ↦ ENNReal.ofReal (phiInfConv φ k x + M)) n)
    calc (φ x + (M : EReal)).toENNReal = ENNReal.ofReal (r + M) := hval
      _ ≤ ENNReal.ofReal (max (r + M - (ε : ℝ) / 2) 0 + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal
            (by linarith [le_max_left (r + M - (ε : ℝ) / 2) 0, show (0 : ℝ) < ε from hε])
      _ = ENNReal.ofReal (max (r + M - (ε : ℝ) / 2) 0) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (le_max_right _ _) hε.le
      _ = ENNReal.ofReal (r + M - (ε : ℝ) / 2) + (ε : ℝ≥0∞) := by simp
      _ ≤ (⨆ k : ℕ, ENNReal.ofReal (phiInfConv φ k x + M)) + (ε : ℝ≥0∞) :=
          add_le_add hstep le_rfl

private lemma pointwise_pos_neg_shift {y : EReal} {M : ℝ} (hM : 0 ≤ M)
    (hy : ((-M : ℝ) : EReal) ≤ y) :
    y.toENNReal + ENNReal.ofReal M = (y + (M : EReal)).toENNReal + (-y).toENNReal ∧
      (-y).toENNReal ≤ ENNReal.ofReal M := by
  rcases eq_or_ne y ⊤ with rfl | htop
  · simp
  have hbot : y ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (-M)) hy).ne'
  set r : ℝ := y.toReal
  have hcoe : y = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  have hlo : -M ≤ r := by rwa [hcoe, EReal.coe_le_coe_iff] at hy
  have hy_to : y.toENNReal = ENNReal.ofReal r := by rw [hcoe, toENNReal_coe_real]
  have hny_to : (-y).toENNReal = ENNReal.ofReal (-r) := by
    rw [hcoe, ← EReal.coe_neg, toENNReal_coe_real]
  have hadd_to : (y + (M : EReal)).toENNReal = ENNReal.ofReal (r + M) := by
    rw [hcoe, ← EReal.coe_add, toENNReal_coe_real]
  rw [hy_to, hny_to, hadd_to]
  refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith)⟩
  rcases le_or_gt 0 r with hr | hr
  · rw [show ENNReal.ofReal (-r) = 0 from ENNReal.ofReal_eq_zero.2 (by linarith), add_zero,
      ← ENNReal.ofReal_add hr hM]
  · rw [show ENNReal.ofReal r = 0 from ENNReal.ofReal_eq_zero.2 hr.le, zero_add,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

private lemma lintegral_neg_field_lt_top {φ : ℝ → EReal} {M : ℝ} (hM : 0 ≤ M)
    (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ ≤ ENNReal.ofReal M * μ deltaSet ∧
      ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ < ⊤ := by
  have hle : ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ ≤ ENNReal.ofReal M * μ deltaSet := by
    calc ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ
        ≤ ∫⁻ _x in deltaSet, ENNReal.ofReal M ∂μ :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun x hx ↦ (pointwise_pos_neg_shift hM (hc₀ x hx)).2)
      _ = ENNReal.ofReal M * μ deltaSet := setLIntegral_const _ _
  exact ⟨hle, hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))⟩

private lemma lintegral_pos_add_const_eq {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {M : ℝ}
    (hM : 0 ≤ M) (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0) :
    ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ + ENNReal.ofReal M * μ Set.univ =
      ∫⁻ x in deltaSet, shiftENN φ M x ∂μ + ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ ∧
      ∫⁻ x in deltaSet, shiftENN φ M x ∂μ =
        ⨆ n : ℕ, ENNReal.ofReal (∫ x, phiInfConv φ n x + M ∂μ) := by
  classical
  have hμd : μ deltaSet = μ Set.univ := by
    have h1 : μ deltaSet + μ deltaSetᶜ = μ Set.univ :=
      measure_add_measure_compl isClosed_deltaSet.measurableSet
    rwa [hμ, add_zero] at h1
  obtain ⟨hφ_lsc, _, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨_, _, _, hne⟩ := exists_neg_le_of_isAdmissibleField hφ
  have happrox := lsc_infConv_monotone_approx hφ_lsc hc₀ hne
  let φRep : ℝ → EReal := fun x ↦ if x ∈ deltaSet then ⨆ n : ℕ, (phiInfConv φ n x : EReal) else 0
  have hmeas_d : MeasurableSet {x : ℝ | x ∈ deltaSet} := by
    simpa only [Set.ofPred_mem_eq] using isClosed_deltaSet.measurableSet
  have hφRep_meas : Measurable φRep := by
    refine Measurable.ite hmeas_d ?_ measurable_const
    exact Measurable.iSup fun n ↦ continuous_coe_real_ereal.measurable.comp (happrox.1 n).measurable
  have hφRep_eq : ∀ x ∈ deltaSet, φRep x = φ x := fun x hx ↦ by
    simp only [φRep, hx, ↓reduceIte]; exact happrox.2.2.2.2.2 x hx
  have hP_eq : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ =
      ∫⁻ x in deltaSet, (φRep x).toENNReal ∂μ :=
    setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ by rw [hφRep_eq x hx]
  have hN_eq : ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ =
      ∫⁻ x in deltaSet, (-φRep x).toENNReal ∂μ :=
    setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ by rw [hφRep_eq x hx]
  have hN_meas : Measurable fun x ↦ (-φRep x).toENNReal :=
    EReal.continuous_toENNReal.measurable.comp hφRep_meas.neg
  have hsum_eq :
      ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ + ENNReal.ofReal M * μ Set.univ =
        ∫⁻ x in deltaSet, shiftENN φ M x ∂μ + ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ := by
    rw [hP_eq, hN_eq, ← hμd, ← setLIntegral_const deltaSet (ENNReal.ofReal M),
      ← lintegral_add_right _ measurable_const,
      ← lintegral_add_left (measurable_shiftENN φ hφ M hc₀)]
    refine setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ ?_
    rw [hφRep_eq x hx, shiftENN_eq_toENNReal_add φ hφ M hc₀ hx]
    exact (pointwise_pos_neg_shift hM (hc₀ x hx)).1
  have hshift_eq : ∫⁻ x in deltaSet, shiftENN φ M x ∂μ =
      ⨆ n : ℕ, ENNReal.ofReal (∫ x, phiInfConv φ n x + M ∂μ) := by
    have hcongr_s : ∫⁻ x in deltaSet, shiftENN φ M x ∂μ =
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (phiInfConv φ n x + M) ∂(μ.restrict deltaSet) :=
      setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ by
        simp only [shiftENN, hx, ↓reduceIte]
    have hm_n (n : ℕ) : Measurable fun x : ℝ ↦ ENNReal.ofReal (phiInfConv φ n x + M) :=
      ENNReal.continuous_ofReal.measurable.comp ((happrox.1 n).measurable.add measurable_const)
    have hmono : Monotone fun n x ↦ ENNReal.ofReal (phiInfConv φ n x + M) := fun m n hmn x ↦
      ENNReal.ofReal_le_ofReal (by linarith [happrox.2.2.2.1 m n hmn x])
    rw [hcongr_s, lintegral_iSup hm_n hmono]
    refine iSup_congr fun n ↦ ?_
    have hrest : μ.restrict deltaSet = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)
    rw [hrest]
    obtain ⟨C, hC⟩ := happrox.2.1 n
    have hint : Integrable (fun x ↦ phiInfConv φ n x + M) μ := by
      refine Integrable.of_bound
        ((happrox.1 n).measurable.add measurable_const).aestronglyMeasurable (C + M) ?_
      filter_upwards [mem_ae_iff.2 hμ] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have hxC := abs_le.1 (hC x hx)
      exact ⟨by linarith, by linarith⟩
    have hnn : ∀ x : ℝ, 0 ≤ phiInfConv φ n x + M := fun x ↦ by
      linarith [happrox.2.2.1 n x]
    exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
  exact ⟨hsum_eq, hshift_eq⟩

private lemma fieldTerm_eq_shift {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {M : ℝ} (hM : 0 ≤ M)
    (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0) :
    (((∫⁻ x in deltaSet, (φ x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ : ℝ≥0∞) : EReal)) =
      ((∫⁻ x in deltaSet, shiftENN φ M x ∂μ : ℝ≥0∞) : EReal) -
        ((M * μ.real Set.univ : ℝ) : EReal) := by
  obtain ⟨hsum_eq, _⟩ := lintegral_pos_add_const_eq hφ hM hc₀ μ hμ
  have hN_lt := (lintegral_neg_field_lt_top hM hc₀ μ).2
  have hM_lt : ENNReal.ofReal M * μ Set.univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have hM_eq : ENNReal.ofReal M * μ Set.univ = ENNReal.ofReal (M * μ.real Set.univ) := by
    rw [measureReal_def, ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hM_coe : ((ENNReal.ofReal M * μ Set.univ : ℝ≥0∞) : EReal) =
      ((M * μ.real Set.univ : ℝ) : EReal) := by
    rw [hM_eq, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hM measureReal_nonneg)]
  lift ENNReal.ofReal M * μ Set.univ to ℝ≥0 using hM_lt.ne with c hc
  lift ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ to ℝ≥0 using hN_lt.ne with b hb
  have hc_real : (c : ℝ) = M * μ.real Set.univ := by
    have h1 := congrArg ENNReal.toReal hM_eq
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (mul_nonneg hM measureReal_nonneg)] at h1
  by_cases hS : ∫⁻ x in deltaSet, shiftENN φ M x ∂μ = ⊤
  · have hP : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ = ⊤ := by
      by_contra hPne
      lift ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ to ℝ≥0 using hPne with a ha
      have htop : (a + c : ℝ≥0∞) = ⊤ := by
        rw [hsum_eq, hS, top_add]
      exact (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩).ne htop
    rw [hP, hS, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real,
      EReal.top_sub_coe, EReal.top_sub_coe]
  · have hP_lt : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤ := by
      by_contra hPnot
      have hP : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ = ⊤ := top_le_iff.1 (not_lt.1 hPnot)
      have htop : (⊤ : ℝ≥0∞) = ∫⁻ x in deltaSet, shiftENN φ M x ∂μ + b := by
        rw [← hsum_eq, hP, top_add]
      exact ENNReal.add_ne_top.2 ⟨hS, ENNReal.coe_ne_top⟩ htop.symm
    lift ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ to ℝ≥0 using hP_lt.ne with a ha
    lift ∫⁻ x in deltaSet, shiftENN φ M x ∂μ to ℝ≥0 using hS with s hs
    have hreal : (a : ℝ) + (c : ℝ) = (s : ℝ) + (b : ℝ) := by
      exact_mod_cast (ENNReal.coe_injective hsum_eq : a + c = s + b)
    rw [hc_real] at hreal
    simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    congr 1; linarith

private lemma weightedEnergy_eq_shift {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {M : ℝ}
    (hM : 0 ≤ M) (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0) :
    weightedEnergy φ μ =
      ((shiftedLogEnergy μ μ + 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂μ : ℝ≥0∞) : EReal) -
        ((μ.real Set.univ ^ 2 * Real.log 2 + 2 * M * μ.real Set.univ : ℝ) : EReal) := by
  rw [weightedEnergy_def, fieldTerm_eq_shift hφ hM hc₀ μ hμ]
  set E : ℝ≥0∞ := shiftedLogEnergy μ μ
  set S : ℝ≥0∞ := ∫⁻ x in deltaSet, shiftENN φ M x ∂μ
  have h2top : (2 : EReal) * ⊤ = ⊤ := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl]
    exact EReal.coe_mul_top_of_pos (by norm_num)
  rcases eq_or_ne E ⊤ with hE | hE <;> rcases eq_or_ne S ⊤ with hS | hS
  · rw [hE, hS, top_add, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_sub_coe, h2top, EReal.top_add_top]
  · lift S to ℝ≥0 using hS with s
    rw [hE, top_add, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.top_add_coe]
  · lift E to ℝ≥0 using hE with e
    rw [hS, ENNReal.mul_top (by norm_num), add_top, EReal.coe_ennreal_top, EReal.top_sub_coe,
      EReal.top_sub_coe, h2top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_add_top]
  · lift E to ℝ≥0 using hE with e
    lift S to ℝ≥0 using hS with s
    have hcoe_add : (((e : ℝ≥0∞) + 2 * (s : ℝ≥0∞) : ℝ≥0∞) : EReal) =
        (((e : ℝ) + 2 * (s : ℝ) : ℝ) : EReal) := by
      have h2 : (2 : ℝ≥0∞) * (s : ℝ≥0∞) = ((2 * s : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [h2, ← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real]
      push_cast; rfl
    rw [hcoe_add, EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
      ← EReal.coe_sub, ← EReal.coe_sub, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1; ring

/-- Universal lower bound on `weightedEnergy φ μ` for `IsMassSupported τ μ deltaSet`. -/
theorem neg_le_weightedEnergy_of_isMassSupported {τ M : ℝ} (hM : 0 ≤ M)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    (hc₀ : ∀ x ∈ deltaSet, ((-M : ℝ) : EReal) ≤ φ x) {μ : Measure ℝ}
    (hμ : IsMassSupported τ μ deltaSet) :
    -((τ ^ 2 * Real.log 2 + 2 * M * τ : ℝ) : EReal) ≤ weightedEnergy φ μ := by
  obtain ⟨_, hfin, _, hcompl⟩ := (isMassSupported_iff τ μ deltaSet).1 hμ
  rw [weightedEnergy_eq_shift hφ hM hc₀ μ hcompl, hμ.measureReal_univ, sub_eq_add_neg,
    ← EReal.coe_neg]
  simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) le_rfl

/-- Equivalence between `weightedEnergy φ μ < ⊤` and finite logarithmic energy plus finite positive
field integral. -/
theorem weightedEnergy_lt_top_iff {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0) :
    weightedEnergy φ μ < ⊤ ↔
      HasFiniteLogEnergyOnIcc μ ∧ ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤ := by
  obtain ⟨M, hM, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  obtain ⟨hsum_eq, _⟩ := lintegral_pos_add_const_eq hφ hM hc₀ μ hμ
  have hN_lt := (lintegral_neg_field_lt_top hM hc₀ μ).2
  have hM_lt : ENNReal.ofReal M * μ Set.univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  rw [weightedEnergy_eq_shift hφ hM hc₀ μ hμ, sub_eq_add_neg, ← EReal.coe_neg]
  have h2S : 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂μ < ⊤ ↔
      ∫⁻ x in deltaSet, shiftENN φ M x ∂μ < ⊤ := by
    constructor
    · intro h
      refine lt_of_le_of_lt ?_ h
      calc ∫⁻ x in deltaSet, shiftENN φ M x ∂μ
          = 1 * ∫⁻ x in deltaSet, shiftENN φ M x ∂μ := (one_mul _).symm
        _ ≤ 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂μ := by gcongr; norm_num
    · exact fun h ↦ ENNReal.mul_lt_top (by norm_num) h
  have hlt_top :
      ((shiftedLogEnergy μ μ + 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂μ : ℝ≥0∞) : EReal) +
          ((-(μ.real Set.univ ^ 2 * Real.log 2 + 2 * M * μ.real Set.univ) : ℝ) : EReal) < ⊤ ↔
        shiftedLogEnergy μ μ < ⊤ ∧ ∫⁻ x in deltaSet, shiftENN φ M x ∂μ < ⊤ := by
    rw [lt_top_iff_ne_top,
      EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
      ne_eq, EReal.coe_ennreal_eq_top_iff, ENNReal.add_eq_top, not_or,
      ← ne_eq, ← lt_top_iff_ne_top, ← ne_eq, ← lt_top_iff_ne_top, h2S]
  rw [hlt_top, hasFiniteLogEnergyOnIcc_iff, ← shiftedLogEnergy_def]
  constructor
  · rintro ⟨hE, hS⟩
    refine ⟨⟨inferInstance, hμ, hE⟩, ?_⟩
    by_contra hPnot
    have hP : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ = ⊤ := top_le_iff.1 (not_lt.1 hPnot)
    rw [hP, top_add] at hsum_eq
    exact (ENNReal.add_lt_top.2 ⟨hS, hN_lt⟩).ne hsum_eq.symm
  · rintro ⟨⟨_, _, hE⟩, hP⟩
    refine ⟨hE, ?_⟩
    by_contra hSnot
    have hS : ∫⁻ x in deltaSet, shiftENN φ M x ∂μ = ⊤ := top_le_iff.1 (not_lt.1 hSnot)
    rw [hS, top_add] at hsum_eq
    exact (ENNReal.add_lt_top.2 ⟨hP, hM_lt⟩).ne hsum_eq

/-- Evaluation of `weightedEnergy φ μ` as a finite real `logEnergy μ + 2 * fieldIntegral φ μ`. -/
theorem weightedEnergy_eq_coe_of_lt_top {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0)
    (hlt : weightedEnergy φ μ < ⊤) :
    weightedEnergy φ μ = ((logEnergy μ + 2 * fieldIntegral φ μ : ℝ) : EReal) := by
  obtain ⟨hfin, hP_lt⟩ := (weightedEnergy_lt_top_iff hφ hμ).1 hlt
  obtain ⟨_, _, hfin_e⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hfin
  rw [← shiftedLogEnergy_def] at hfin_e
  obtain ⟨M, hM, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  have hN_lt := (lintegral_neg_field_lt_top hM hc₀ μ).2
  have hton := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ hμ hfin_e
  have hlogE : logEnergy μ = (shiftedLogEnergy μ μ).toReal - μ.real Set.univ ^ 2 * Real.log 2 := by
    rw [logEnergy_def, hton.1, hton.2, sq]
  lift shiftedLogEnergy μ μ to ℝ≥0 using hfin_e.ne with e he
  lift ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ to ℝ≥0 using hP_lt.ne with p hp
  lift ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ to ℝ≥0 using hN_lt.ne with n hn
  rw [weightedEnergy_def, hlogE, fieldIntegral_def, ← he, ← hp, ← hn,
    EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
    EReal.coe_nnreal_eq_coe_real, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ← EReal.coe_sub, ← EReal.coe_sub, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    ← EReal.coe_mul, ← EReal.coe_add]

/-- Scaling identity for `fieldIntegral`. -/
theorem fieldIntegral_smul {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {a : ℝ} (ha : 0 ≤ a)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hP : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤) :
    fieldIntegral φ (ENNReal.ofReal a • μ) = a * fieldIntegral φ μ := by
  obtain ⟨M, hM, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  have hN := (lintegral_neg_field_lt_top hM hc₀ μ).2
  lift ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ to ℝ≥0 using hP.ne with p hp
  lift ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ to ℝ≥0 using hN.ne with n hn
  rw [fieldIntegral_def, fieldIntegral_def, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← hp, ← hn, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.coe_toReal, ENNReal.coe_toReal]
  ring

/-- Additivity of `fieldIntegral`. -/
theorem fieldIntegral_add {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hPμ : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤)
    (hPν : ∫⁻ x in deltaSet, (φ x).toENNReal ∂ν < ⊤) :
    fieldIntegral φ (μ + ν) = fieldIntegral φ μ + fieldIntegral φ ν := by
  obtain ⟨M, hM, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  have hNμ := (lintegral_neg_field_lt_top hM hc₀ μ).2
  have hNν := (lintegral_neg_field_lt_top hM hc₀ ν).2
  rw [fieldIntegral_def, fieldIntegral_def, fieldIntegral_def, Measure.restrict_add,
    lintegral_add_measure, lintegral_add_measure, ENNReal.toReal_add hPμ.ne hPν.ne,
    ENNReal.toReal_add hNμ.ne hNν.ne]
  ring

/-- Identification of `fieldIntegral φ μ` with the Bochner integral `∫ x, (φ x).toReal ∂μ` when
the positive part integral is finite. -/
theorem fieldIntegral_eq_integral_rep_of_lt_top {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0)
    (hP : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤) :
    (∀ᵐ x : ℝ ∂μ, φ x < ⊤ ∧ ⊥ < φ x) ∧
      Integrable (fun x : ℝ ↦ (φ x).toReal) μ ∧
      fieldIntegral φ μ = ∫ x : ℝ, (φ x).toReal ∂μ := by
  classical
  obtain ⟨hφ_lsc, hφ_bot, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨M, hM, hc₀, hne⟩ := exists_neg_le_of_isAdmissibleField hφ
  have happrox := lsc_infConv_monotone_approx hφ_lsc hc₀ hne
  let φRep : ℝ → EReal := fun x ↦ if x ∈ deltaSet then ⨆ n : ℕ, (phiInfConv φ n x : EReal) else 0
  have hmeas_d : MeasurableSet {x : ℝ | x ∈ deltaSet} := by
    simpa only [Set.ofPred_mem_eq] using isClosed_deltaSet.measurableSet
  have hφRep_meas : Measurable φRep := Measurable.ite hmeas_d
    (Measurable.iSup fun n ↦ continuous_coe_real_ereal.measurable.comp (happrox.1 n).measurable)
    measurable_const
  have hφRep_eq : ∀ x ∈ deltaSet, φRep x = φ x := fun x hx ↦ by
    simp only [φRep, hx, ↓reduceIte]; exact happrox.2.2.2.2.2 x hx
  have hN := (lintegral_neg_field_lt_top hM hc₀ μ).2
  have hrest : μ.restrict deltaSet = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)
  let fPos : ℝ → ℝ := fun x ↦ (φRep x).toENNReal.toReal
  let fNeg : ℝ → ℝ := fun x ↦ (-φRep x).toENNReal.toReal
  have hfPos_meas : Measurable fPos :=
    ENNReal.measurable_toReal.comp (EReal.continuous_toENNReal.measurable.comp hφRep_meas)
  have hfNeg_meas : Measurable fNeg :=
    ENNReal.measurable_toReal.comp (EReal.continuous_toENNReal.measurable.comp hφRep_meas.neg)
  have hP_rep : ∫⁻ x, (φRep x).toENNReal ∂μ = ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ := by
    conv_lhs => rw [← hrest]
    exact setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ by rw [hφRep_eq x hx]
  have hN_rep : ∫⁻ x, (-φRep x).toENNReal ∂μ = ∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ := by
    conv_lhs => rw [← hrest]
    exact setLIntegral_congr_fun isClosed_deltaSet.measurableSet fun x hx ↦ by rw [hφRep_eq x hx]
  have hae_fin : ∀ᵐ x : ℝ ∂μ, (φRep x).toENNReal ≠ ⊤ :=
    (ae_lt_top (EReal.continuous_toENNReal.measurable.comp hφRep_meas)
      (by simpa [Function.comp_def, hP_rep] using hP.ne)).mono fun _ h ↦ h.ne
  have hae_N_fin : ∀ᵐ x : ℝ ∂μ, (-φRep x).toENNReal ≠ ⊤ :=
    (ae_lt_top (EReal.continuous_toENNReal.measurable.comp hφRep_meas.neg)
      (by simpa [Function.comp_def, hN_rep] using hN.ne)).mono fun _ h ↦ h.ne
  have hfPos_int : Integrable fPos μ := by
    refine ⟨hfPos_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae : (fun x ↦ ‖fPos x‖ₑ) =ᵐ[μ] fun x ↦ (φRep x).toENNReal :=
      hae_fin.mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae hae, hP_rep]
    exact hP
  have hfNeg_int : Integrable fNeg μ := by
    refine ⟨hfNeg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae : (fun x ↦ ‖fNeg x‖ₑ) =ᵐ[μ] fun x ↦ (-φRep x).toENNReal :=
      hae_N_fin.mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae hae, hN_rep]
    exact hN
  have hintPos_eq : ∫ x, fPos x ∂μ = (∫⁻ x in deltaSet, (φ x).toENNReal ∂μ).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal hfPos_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hae : (fun x ↦ ENNReal.ofReal (fPos x)) =ᵐ[μ] fun x ↦ (φRep x).toENNReal :=
      hae_fin.mono fun x hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, hP_rep] at hof
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at this
  have hintNeg_eq : ∫ x, fNeg x ∂μ = (∫⁻ x in deltaSet, (-φ x).toENNReal ∂μ).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal hfNeg_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hae : (fun x ↦ ENNReal.ofReal (fNeg x)) =ᵐ[μ] fun x ↦ (-φRep x).toENNReal :=
      hae_N_fin.mono fun x hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, hN_rep] at hof
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at this
  have hae_φ : ∀ᵐ x : ℝ ∂μ, φ x < ⊤ ∧ ⊥ < φ x := by
    filter_upwards [mem_ae_iff.2 hμ, hae_fin] with x hx hntop
    refine ⟨?_, hφ_bot x hx⟩
    by_contra hnot
    have htop : φ x = ⊤ := top_le_iff.1 (not_lt.1 hnot)
    apply hntop
    rw [hφRep_eq x hx, htop, EReal.toENNReal_top]
  have hae_diff : (fun x : ℝ ↦ (φ x).toReal) =ᵐ[μ] fun x ↦ fPos x - fNeg x := by
    filter_upwards [mem_ae_iff.2 hμ, hae_φ] with x hx ⟨hlt, hbot⟩
    set r : ℝ := (φ x).toReal
    have hcoe : φ x = (r : EReal) := (EReal.coe_toReal hlt.ne hbot.ne').symm
    dsimp only [fPos, fNeg]
    rw [hφRep_eq x hx, hcoe, toENNReal_coe_real, ← EReal.coe_neg, toENNReal_coe_real]
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_eq_zero.2 (by linarith), ENNReal.toReal_zero,
        sub_zero]
    · rw [ENNReal.ofReal_eq_zero.2 hr.le, ENNReal.toReal_zero, zero_sub,
        ENNReal.toReal_ofReal (by linarith), neg_neg]
  have hint_diff : Integrable (fun x : ℝ ↦ (φ x).toReal) μ :=
    (hfPos_int.sub hfNeg_int).congr hae_diff.symm
  refine ⟨hae_φ, hint_diff, ?_⟩
  rw [fieldIntegral_def, ← hintPos_eq, ← hintNeg_eq, ← integral_sub hfPos_int hfNeg_int]
  exact integral_congr_ae hae_diff.symm

/-! ### Part 2: Weak-* lower semicontinuity and Baire finite-energy test measure -/

private noncomputable def extDeltaBCF (f : ℝ → ℝ) (hf : Continuous f) : ℝ →ᵇ ℝ :=
  have : CompactSpace ↥(Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let proj : ℝ → Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1 : ℝ) 1 (by norm_num)
  let g : C(↥(Set.Icc (-1 : ℝ) 1), ℝ) := ⟨fun y ↦ f y.1, hf.comp continuous_subtype_val⟩
  (ContinuousMap.equivBoundedOfCompact _ _ g).compContinuous ⟨proj, continuous_projIcc⟩

private lemma extDeltaBCF_apply_of_mem {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : x ∈ deltaSet) : extDeltaBCF f hf x = f x := by
  dsimp only [extDeltaBCF]
  change f (Set.projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) = f x
  rw [Set.projIcc_of_mem (by norm_num) ((mem_deltaSet_iff x).1 hx)]

private lemma tendsto_integral_of_tendsto_deltaSet
    {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0) (hμ : μ deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)) := by
  let g := extDeltaBCF f hf
  have hg_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 htend) g
  change Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) l (𝓝 (∫ x, g x ∂μ)) at hg_lim
  have hμ_eq : ∫ x, g x ∂μ = ∫ x, f x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hμ] with x hx
    exact extDeltaBCF_apply_of_mem hf hx
  have hμs_ev : (fun i ↦ ∫ x, g x ∂(μs i)) =ᶠ[l] fun i ↦ ∫ x, f x ∂(μs i) := by
    filter_upwards [hμs] with i hi
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hi] with x hx
    exact extDeltaBCF_apply_of_mem hf hx
  rw [hμ_eq] at hg_lim
  exact hg_lim.congr' hμs_ev

/-- Weak-* lower semicontinuity of `weightedEnergy φ` for admissible `φ`. -/
theorem weightedEnergy_le_of_tendsto_of_eventually_le
    {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ℝ → EReal} (hφ : IsAdmissibleField φ)
    {μs : ι → Measure ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0) (hμ : μ deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩))
    {C : EReal} (hbd : ∀ᶠ i in l, weightedEnergy φ (μs i) ≤ C) :
    weightedEnergy φ μ ≤ C := by
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  obtain ⟨hφ_lsc, _, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨M, hM, hc₀, hne⟩ := exists_neg_le_of_isAdmissibleField hφ
  have happrox := lsc_infConv_monotone_approx hφ_lsc hc₀ hne
  have hmass_tend : Tendsto (fun i ↦ (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
    have hm : Tendsto
        (fun i ↦ (FiniteMeasure.mass (⟨μs i, inferInstance⟩ : FiniteMeasure ℝ) : ℝ)) l
        (𝓝 (FiniteMeasure.mass (⟨μ, inferInstance⟩ : FiniteMeasure ℝ) : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp (Filter.Tendsto.mass htend)
    exact hm
  have hsub_tend : Tendsto (fun i ↦ (μs i).real Set.univ ^ 2 * Real.log 2 +
      2 * M * (μs i).real Set.univ) l
      (𝓝 (μ.real Set.univ ^ 2 * Real.log 2 + 2 * M * μ.real Set.univ)) :=
    ((hmass_tend.pow 2).mul tendsto_const_nhds).add (tendsto_const_nhds.mul hmass_tend)
  rcases eq_or_ne C ⊥ with rfl | hCbot
  · exfalso
    obtain ⟨i, hi_supp, hi_bd⟩ := (hμs.and hbd).exists
    rw [weightedEnergy_eq_shift hφ hM hc₀ (μs i) hi_supp] at hi_bd
    have hlow : -(((μs i).real Set.univ ^ 2 * Real.log 2 + 2 * M * (μs i).real Set.univ : ℝ) :
        EReal) ≤ ((shiftedLogEnergy (μs i) (μs i) +
          2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) : ℝ≥0∞) : EReal) -
          (((μs i).real Set.univ ^ 2 * Real.log 2 + 2 * M * (μs i).real Set.univ : ℝ) : EReal) := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) le_rfl
    exact not_le_of_gt (EReal.bot_lt_coe _) (hlow.trans hi_bd)
  let c : ℝ := C.toReal
  have hcC : C = (c : EReal) := (EReal.coe_toReal hCtop hCbot).symm
  rw [hcC, weightedEnergy_eq_shift hφ hM hc₀ μ hμ]
  set E := shiftedLogEnergy μ μ
  set S := ∫⁻ x in deltaSet, shiftENN φ M x ∂μ
  set A := μ.real Set.univ ^ 2 * Real.log 2 + 2 * M * μ.real Set.univ
  have hES_le : E + 2 * S ≤ ENNReal.ofReal (c + A) := by
    have hS_eq : S = ⨆ n : ℕ, ENNReal.ofReal (∫ x, phiInfConv φ n x + M ∂μ) :=
      (lintegral_pos_add_const_eq hφ hM hc₀ μ hμ).2
    let Y_lim : ℕ → ℝ≥0∞ := fun n ↦ 2 * ENNReal.ofReal (∫ x, phiInfConv φ n x + M ∂μ)
    let Y_i : ℕ → ι → ℝ≥0∞ := fun n i ↦ 2 * ENNReal.ofReal (∫ x, phiInfConv φ n x + M ∂(μs i))
    let Z : ℝ≥0∞ := ENNReal.ofReal (c + A)
    let Z_i : ι → ℝ≥0∞ := fun i ↦
      ENNReal.ofReal (c + ((μs i).real Set.univ ^ 2 * Real.log 2 + 2 * M * (μs i).real Set.univ))
    have hZ_tend : Tendsto Z_i l (𝓝 Z) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add hsub_tend)
    have hY_tend (n : ℕ) : Tendsto (Y_i n) l (𝓝 (Y_lim n)) :=
      ((ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_integral_of_tendsto_deltaSet hμs hμ htend ((happrox.1 n).add continuous_const)))
    have hbd_enn : ∀ᶠ i in l,
        shiftedLogEnergy (μs i) (μs i) + 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) ≤ Z_i i := by
      filter_upwards [hμs, hbd] with i hi_supp hi_bd
      rw [hcC, weightedEnergy_eq_shift hφ hM hc₀ (μs i) hi_supp] at hi_bd
      have hi_le :
          ((shiftedLogEnergy (μs i) (μs i) +
            2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) : ℝ≥0∞) : EReal) ≤
            ((c + ((μs i).real Set.univ ^ 2 * Real.log 2 +
              2 * M * (μs i).real Set.univ) : ℝ) : EReal) := by
        rw [EReal.coe_add]
        exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))).1 hi_bd
      by_contra hgt; push Not at hgt
      have hlt_e := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hgt
      have hcoe_le :
          ((c + ((μs i).real Set.univ ^ 2 * Real.log 2 +
            2 * M * (μs i).real Set.univ) : ℝ) : EReal) ≤ (Z_i i : EReal) := by
        dsimp only [Z_i]
        rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
        exact le_max_left _ _
      exact hlt_e.not_ge (hi_le.trans hcoe_le)
    by_contra hgt; push Not at hgt
    have h_exists_n : ∃ n : ℕ, Z < E + Y_lim n := by
      rcases lt_or_ge Z E with hZE | hEZ
      · exact ⟨0, hZE.trans_le le_self_add⟩
      · have hE_top : E ≠ ⊤ := (hEZ.trans_lt ENNReal.ofReal_lt_top).ne
        rw [add_comm E (2 * S)] at hgt
        have hsub_lt : Z - E < ⨆ n : ℕ, Y_lim n := by
          rw [← ENNReal.mul_iSup, ← hS_eq]
          exact ENNReal.sub_lt_of_lt_add hEZ hgt
        obtain ⟨n, hn⟩ := lt_iSup_iff.1 hsub_lt
        exact ⟨n, add_tsub_cancel_of_le hEZ ▸ ENNReal.add_lt_add_left hE_top hn⟩
    obtain ⟨n, hn_gt⟩ := h_exists_n
    have hZ_lt : Z < ⊤ := ENNReal.ofReal_lt_top
    have hY_lt : Y_lim n < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
    lift Z to ℝ≥0 using hZ_lt.ne with z hz
    lift Y_lim n to ℝ≥0 using hY_lt.ne with y hy
    have hZ_tend' : Tendsto Z_i l (𝓝 (z : ℝ≥0∞)) := hz ▸ hZ_tend
    have hY_tend' : Tendsto (Y_i n) l (𝓝 (y : ℝ≥0∞)) := hy ▸ hY_tend n
    rcases lt_or_ge z y with hzy | hyz
    · have hev_Z : ∀ᶠ i in l, Z_i i < ((z + (y - z) / 3 : ℝ≥0) : ℝ≥0∞) :=
        hZ_tend' (Iio_mem_nhds (ENNReal.coe_lt_coe.2 (by
          change (z : ℝ) < (z : ℝ) + (y - z : ℝ≥0) / 3
          have hpos : (0 : ℝ) < ((y - z : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (tsub_pos_of_lt hzy)
          linarith)))
      have hev_Y : ∀ᶠ i in l, ((z + (y - z) / 3 : ℝ≥0) : ℝ≥0∞) < Y_i n i :=
        hY_tend' (Ioi_mem_nhds (ENNReal.coe_lt_coe.2 (by
          change (z : ℝ) + ((y - z : ℝ≥0) : ℝ) / 3 < (y : ℝ)
          rw [NNReal.coe_sub hzy.le]
          linarith [show (z : ℝ) < y from hzy])))
      obtain ⟨i, hi_supp, hi_bd, hi_Z, hi_Y⟩ :=
        (hμs.and (hbd_enn.and (hev_Z.and hev_Y))).exists
      have hterm2 : Y_i n i ≤ 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) := by
        dsimp only [Y_i]
        rw [(lintegral_pos_add_const_eq hφ hM hc₀ (μs i) hi_supp).2]
        exact mul_le_mul_right (le_iSup (fun k ↦ ENNReal.ofReal (∫ x, phiInfConv φ k x + M ∂(μs i)))
          n) 2
      have hlt_tot : Z_i i < shiftedLogEnergy (μs i) (μs i) +
          2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) :=
        hi_Z.trans (hi_Y.trans_le (hterm2.trans le_add_self))
      exact hlt_tot.not_ge hi_bd
    · have hsub_lt : ((z - y : ℝ≥0) : ℝ≥0∞) < E := by
        rw [ENNReal.coe_sub]
        exact ENNReal.sub_lt_of_lt_add (ENNReal.coe_le_coe.2 hyz) hn_gt
      obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hsub_lt
      have hb_top : b < ⊤ := hb_lt.trans_le le_top
      lift b to ℝ≥0 using hb_top.ne with b₀ hb₀
      have hb₀_gt : z - y < b₀ := ENNReal.coe_lt_coe.1 hb_gt
      set δ : ℝ≥0 := b₀ - (z - y)
      have hδ_pos : 0 < δ := tsub_pos_of_lt hb₀_gt
      have hlim_inf := shiftedLogEnergy_le_liminf_of_tendsto hμs hμ htend
      have hev_X : ∀ᶠ i in l, (b₀ : ℝ≥0∞) < shiftedLogEnergy (μs i) (μs i) :=
        Filter.eventually_lt_of_lt_liminf (hb_lt.trans_le hlim_inf) (by isBoundedDefault)
      have hev_Z : ∀ᶠ i in l, Z_i i < ((z + δ / 3 : ℝ≥0) : ℝ≥0∞) :=
        hZ_tend' (Iio_mem_nhds (ENNReal.coe_lt_coe.2 (by
          change (z : ℝ) < (z : ℝ) + (δ : ℝ) / 3; linarith [show (0 : ℝ) < δ from hδ_pos])))
      have hev_Y : ∀ᶠ i in l, ((y - δ / 3 : ℝ≥0) : ℝ≥0∞) ≤ Y_i n i := by
        rcases le_or_gt y (δ / 3) with hy0 | hy0
        · rw [tsub_eq_zero_of_le hy0, ENNReal.coe_zero]; exact Eventually.of_forall fun _ ↦ zero_le
        · have hlt : ∀ᶠ i in l, ((y - δ / 3 : ℝ≥0) : ℝ≥0∞) < Y_i n i :=
            hY_tend' (Ioi_mem_nhds (ENNReal.coe_lt_coe.2 (by
              change ((y - δ / 3 : ℝ≥0) : ℝ) < (y : ℝ)
              rw [NNReal.coe_sub hy0.le, NNReal.coe_div]
              push_cast
              linarith [show (0 : ℝ) < δ from hδ_pos])))
          filter_upwards [hlt] with i hi
          exact hi.le
      obtain ⟨i, hi_supp, hi_bd, hi_X, hi_Z, hi_Y⟩ :=
        (hμs.and (hbd_enn.and (hev_X.and (hev_Z.and hev_Y)))).exists
      have hterm2 : Y_i n i ≤ 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) := by
        dsimp only [Y_i]
        rw [(lintegral_pos_add_const_eq hφ hM hc₀ (μs i) hi_supp).2]
        exact mul_le_mul_right (le_iSup (fun k ↦ ENNReal.ofReal (∫ x, phiInfConv φ k x + M ∂(μs i)))
          n) 2
      have hsum_nn : z + δ / 3 < b₀ + (y - δ / 3) := by
        change (z : ℝ) + (δ : ℝ) / 3 < (b₀ : ℝ) + ((y - δ / 3 : ℝ≥0) : ℝ)
        have h1 : (b₀ : ℝ) = (z : ℝ) - (y : ℝ) + (δ : ℝ) := by
          have : (z - y : ℝ≥0) + δ = b₀ := add_tsub_cancel_of_le hb₀_gt.le
          have h2 := congrArg NNReal.toReal this
          rw [NNReal.coe_add, NNReal.coe_sub hyz] at h2
          linarith
        have h2 : (y : ℝ) - (δ : ℝ) / 3 ≤ ((y - δ / 3 : ℝ≥0) : ℝ) := by
          rcases le_or_gt y (δ / 3) with hle | hlt
          · rw [tsub_eq_zero_of_le hle, NNReal.coe_zero]
            have : (y : ℝ) ≤ (δ : ℝ) / 3 := hle
            linarith
          · rw [NNReal.coe_sub hlt.le, NNReal.coe_div]; push_cast; rfl
        linarith [show (0 : ℝ) < δ from hδ_pos]
      have hlt_tot : Z_i i < shiftedLogEnergy (μs i) (μs i) +
          2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) := by
        calc Z_i i < ((z + δ / 3 : ℝ≥0) : ℝ≥0∞) := hi_Z
          _ < ((b₀ + (y - δ / 3) : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hsum_nn
          _ = (b₀ : ℝ≥0∞) + ((y - δ / 3 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_add _ _
          _ < shiftedLogEnergy (μs i) (μs i) + 2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) :=
              ENNReal.add_lt_add_of_lt_of_le ENNReal.coe_ne_top hi_X (hi_Y.trans hterm2)
      exact hlt_tot.not_ge hi_bd
  have hpos_cA : 0 ≤ c + A := by
    by_contra hneg; push Not at hneg
    have hev_lb : ∀ᶠ i in l, -((μs i).real Set.univ ^ 2 * Real.log 2 +
        2 * M * (μs i).real Set.univ) ≤ c := by
      filter_upwards [hμs, hbd] with i hi_supp hi_bd
      rw [hcC, weightedEnergy_eq_shift hφ hM hc₀ (μs i) hi_supp] at hi_bd
      have hlow : -(((μs i).real Set.univ ^ 2 * Real.log 2 + 2 * M * (μs i).real Set.univ : ℝ) :
          EReal) ≤ ((shiftedLogEnergy (μs i) (μs i) +
            2 * ∫⁻ x in deltaSet, shiftENN φ M x ∂(μs i) : ℝ≥0∞) : EReal) -
            (((μs i).real Set.univ ^ 2 * Real.log 2 +
              2 * M * (μs i).real Set.univ : ℝ) : EReal) := by
        rw [sub_eq_add_neg, ← EReal.coe_neg]
        simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) le_rfl
      have hcoe_le := hlow.trans hi_bd
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hcoe_le
      exact hcoe_le
    have hnegA : -A ≤ c := le_of_tendsto hsub_tend.neg hev_lb
    linarith
  have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.2 hES_le
  rw [EReal.coe_ennreal_ofReal, max_eq_left hpos_cA, EReal.coe_add] at h1
  exact EReal.sub_le_of_le_add h1

/-- Existence of a finite-energy admissible measure of mass `τ ≥ 0` with finite weighted energy,
proved via Baire's category theorem on `[-1/2, 1/2]`. -/
theorem exists_isMassSupported_weightedEnergy_lt_top {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    ∃ σ : Measure ℝ, IsMassSupported τ σ deltaSet ∧ HasFiniteLogEnergyOnIcc σ ∧
      weightedEnergy φ σ < ⊤ := by
  obtain ⟨hφ_lsc, hφ_bot, hφ_fin⟩ := (isAdmissibleField_iff φ).1 hφ
  let K : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hK_sub_Ioo : K ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_sub_delta : K ⊆ deltaSet := fun x hx ↦
    (mem_deltaSet_iff x).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let _ : CompleteSpace ↥K := isClosed_Icc.completeSpace_coe
  let _ : BaireSpace ↥K := BaireSpace.of_completelyPseudoMetrizable
  have hK_ne : Nonempty ↥K := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let F : ℕ → Set ↥K := fun n ↦ {x : ↥K | φ x.1 ≤ (n : EReal)}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
    obtain ⟨v, hv, heq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.1 (hφ_lsc.mono hK_sub_delta))
      (n : EReal)
    have hpre : F n = (Subtype.val : ↥K → ℝ) ⁻¹' v := by
      ext ⟨x, hx⟩
      have h1 : (⟨x, hx⟩ : ↥K) ∈ F n ↔ x ∈ K ∩ φ ⁻¹' Iic (n : EReal) :=
        ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      rw [h1, heq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    rw [hpre]
    exact hv.preimage continuous_subtype_val
  have hF_cov : ⋃ n : ℕ, F n = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_ofPred_eq]
    have hlt : φ x < ⊤ := hφ_fin x (hK_sub_Ioo hx)
    have hbot : φ x ≠ ⊥ := (hφ_bot x (hK_sub_delta hx)).ne'
    obtain ⟨n, hn⟩ := exists_nat_ge (φ x).toReal
    exact ⟨n, by rwa [← EReal.coe_toReal hlt.ne hbot, ← EReal.coe_natCast, EReal.coe_le_coe_iff]⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hball_F : ∀ y ∈ K, |y - x₀.1| < r → φ y ≤ (n : EReal) := fun y hy hdist ↦
    interior_subset (hball (by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hdist :
      (⟨y, hy⟩ : ↥K) ∈ Metric.ball x₀ r))
  let a : ℝ := if x₀.1 ≤ 0 then x₀.1 else max (-1 / 2) (x₀.1 - min (1 / 4) (r / 2))
  let b : ℝ := if x₀.1 ≤ 0 then min (1 / 2) (x₀.1 + min (1 / 4) (r / 2)) else x₀.1
  have hab : a < b := by
    have hmin_pos : (0 : ℝ) < min (1 / 4) (r / 2) := lt_min (by norm_num) (half_pos hr)
    dsimp only [a, b]
    split_ifs with h
    · exact lt_min (by linarith) (by linarith)
    · exact max_lt (by linarith) (by linarith)
  have hab_sub : Set.Icc a b ⊆ K := fun y hy ↦ by
    dsimp only [a, b] at hy
    split_ifs at hy with h
    · exact ⟨x₀.2.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
    · exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans x₀.2.2⟩
  have hφ_le_n : ∀ y ∈ Set.Icc a b, φ y ≤ (n : EReal) := fun y hy ↦ by
    refine hball_F y (hab_sub hy) ?_
    dsimp only [a, b] at hy
    rw [abs_lt]
    split_ifs at hy with h
    · refine ⟨by linarith [hy.1], ?_⟩
      have h1 : y ≤ x₀.1 + min (1 / 4) (r / 2) := hy.2.trans (min_le_right _ _)
      linarith [min_le_right (1 / 4 : ℝ) (r / 2), half_lt_self hr]
    · refine ⟨?_, by linarith [hy.2]⟩
      have h1 : x₀.1 - min (1 / 4) (r / 2) ≤ y := (le_max_right _ _).trans hy.1
      linarith [min_le_right (1 / 4 : ℝ) (r / 2), half_lt_self hr]
  let σ : Measure ℝ := ENNReal.ofReal τ • uniformMeasure a b
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have : IsFiniteMeasure σ := ⟨by simp [σ, ENNReal.ofReal_lt_top]⟩
  have hσ_compl_ab : σ (Set.Icc a b)ᶜ = 0 := by
    simp only [σ, smul_apply, smul_eq_mul, uniformMeasure_eq_smul]
    rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl]
    have hdisj : (Set.Icc a b)ᶜ ∩ Set.Ioc a b = ∅ :=
      Set.inter_comm _ _ ▸ Set.sdiff_eq_empty.2 Set.Ioc_subset_Icc_self
    rw [hdisj, measure_empty, mul_zero, mul_zero]
  have hσ_compl_delta : σ deltaSetᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (hab_sub.trans hK_sub_delta)) hσ_compl_ab
  have hσ_supp : IsMassSupported τ σ deltaSet :=
    (isMassSupported_iff τ σ deltaSet).2 ⟨hτ, inferInstance, by simp [σ], hσ_compl_delta⟩
  let c : ℝ≥0 := Real.toNNReal (τ * (2 / (b - a)))
  have hσ_dom : σ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    have hba : 0 < b - a := sub_pos.2 hab
    have hc_coe : (c : ℝ≥0∞) = ENNReal.ofReal (τ * (2 / (b - a))) := rfl
    have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hσ_eq : σ = ENNReal.ofReal (τ * (b - a)⁻¹) • volume.restrict (Set.Ioc a b) := by
      simp only [σ, uniformMeasure_eq_smul, ← mul_smul]
      rw [← ENNReal.ofReal_inv_of_pos hba, ← ENNReal.ofReal_mul hτ]
    rw [hc_coe, hσ_eq, uniformMeasure_neg_one_one_eq_smul_Icc, ← mul_smul, h2inv,
      ← ENNReal.ofReal_mul (by positivity)]
    have hcoef : τ * (b - a)⁻¹ = τ * (2 / (b - a)) * 2⁻¹ := by ring
    rw [hcoef, Measure.le_iff]
    intro s _
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact Set.Ioc_subset_Icc_self.trans (hab_sub.trans (hK_sub_Ioo.trans Set.Ioo_subset_Icc_self))
  have hσ_fin : HasFiniteLogEnergyOnIcc σ :=
    hasFiniteLogEnergyOnIcc_of_le_smul_uniformMeasure hσ_dom
  have hP_lt : ∫⁻ x in deltaSet, (φ x).toENNReal ∂σ < ⊤ := by
    have hle : ∫⁻ x in deltaSet, (φ x).toENNReal ∂σ ≤ (n : ℝ≥0∞) * σ deltaSet := by
      calc ∫⁻ x in deltaSet, (φ x).toENNReal ∂σ
          ≤ ∫⁻ _x in deltaSet, (n : ℝ≥0∞) ∂σ := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards [mem_ae_iff.2 hσ_compl_ab] with x hx _
            exact (EReal.toENNReal_le_toENNReal (hφ_le_n x hx)).trans_eq
              (by rw [← EReal.coe_natCast, toENNReal_coe_real, ENNReal.ofReal_natCast])
        _ = (n : ℝ≥0∞) * σ deltaSet := setLIntegral_const _ _
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top (measure_lt_top σ _))
  exact ⟨σ, hσ_supp, hσ_fin, (weightedEnergy_lt_top_iff hφ hσ_compl_delta).2 ⟨hσ_fin, hP_lt⟩⟩

end Papers.arxiv_2501_09199
