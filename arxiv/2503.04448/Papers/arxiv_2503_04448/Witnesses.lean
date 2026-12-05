module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete Non-Degenerate `PollingCircle` Witnesses

Concrete non-degenerate `PollingCircle` parameter instances realizing uniform, quadratic, power-law,
shifted-uniform (discontinuous), and Beta$(3, 3)$ arrival location densities, together with batch
and service laws (`arXiv:2503.04448`, Sections 4.3 and 8).

## Main declarations

* `Papers.«arxiv-2503.04448».uniformSingleCircle`: uniform $\pi \equiv 1$, $K = 1$, $B = 1$,
  $\rho = 1/2$.
* `Papers.«arxiv-2503.04448».quadraticBatchCircle`: quadratic $\pi(x) = 3x^2$, non-Dirac batch
  size $K \in \{1, 2\}$, non-Dirac service $B \in \{1, 2\}$, $\rho = 3/8$.
* `Papers.«arxiv-2503.04448».powerDensityCircle`: power-law $\pi(x) = n x^{n-1}$ ($n \ge 1$)
  from Section 4.3 Example 2.
* `Papers.«arxiv-2503.04448».shiftedUniformCircle`: discontinuous step density on $[0.99, 1]$.
* `Papers.«arxiv-2503.04448».betaDensityCircle`: smooth Beta$(3, 3)$ density from Section 8.

## Source correspondence

* Section 4.3 (`main.tex`, lines 690–710): power-density example.
* Section 8 (`main.tex`, lines 1215–1235): shifted-uniform and Beta$(3, 3)$ storage densities.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Witnesses

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Uniform arrival location, single-customer batch (`K = 1`), deterministic service (`B = 1`),
with $\alpha = 1$, $\lambda = 1/2$, $\rho = 1/2$. -/
def uniformSingleCircle : PollingCircle where
  α := 1
  lam := 1 / 2
  batchLaw := Measure.dirac 1
  serviceLaw := Measure.dirac (1 : ℝ≥0)
  pi := fun _ ↦ 1
  hα := zero_lt_one
  hlam := by norm_num
  hbatch_prob := inferInstance
  hbatch_pos := by simp
  hbatch_sq := integrable_dirac eNorm_lt_top
  hservice_prob := inferInstance
  hservice_pos := by simp
  hservice_sq := integrable_dirac eNorm_lt_top
  hpi_meas := measurable_const
  hpi_nonneg := fun _ _ ↦ zero_le_one
  hpi_bdd := ⟨1, fun _ _ ↦ le_rfl⟩
  hpi_int := by simp
  hρ := by simp; norm_num

@[simp] theorem uniformSingleCircle_α : uniformSingleCircle.α = 1 := by rfl
@[simp] theorem uniformSingleCircle_lam : uniformSingleCircle.lam = 1 / 2 := by rfl
@[simp] theorem uniformSingleCircle_rho : uniformSingleCircle.rho = 1 / 2 := by
  rw [PollingCircle.rho_def, PollingCircle.meanBatch_def, PollingCircle.meanService_def]
  change (1 / 2 : ℝ) * (∫ k : ℕ, (k : ℝ) ∂Measure.dirac 1) *
    (∫ b : ℝ≥0, (b : ℝ) ∂Measure.dirac (1 : ℝ≥0)) = 1 / 2
  simp

/-- Non-uniform quadratic density $\pi(x) = 3x^2$, non-Dirac batch size $K \in \{1, 2\}$
($\mathbb{E}[K] = 3/2, \mathbb{E}[K(K-1)] = 1 > 0$), and non-Dirac service $B \in \{1, 2\}$. -/
def quadraticBatchCircle : PollingCircle :=
  let kLaw : Measure ℕ := ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) + ((1 / 2 : ℝ≥0∞) • Measure.dirac 2)
  let bLaw : Measure ℝ≥0 :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0))
  have hk_prob : IsProbabilityMeasure kLaw := ⟨by
    simp only [kLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]⟩
  have hb_prob : IsProbabilityMeasure bLaw := ⟨by
    simp only [bLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]⟩
  { α := 1
    lam := 1 / 6
    batchLaw := kLaw
    serviceLaw := bLaw
    pi := fun x ↦ 3 * x ^ 2
    hα := zero_lt_one
    hlam := by norm_num
    hbatch_prob := hk_prob
    hbatch_pos := by simp [kLaw]
    hbatch_sq :=
      MeasureTheory.Integrable.add_measure
        (MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num))
        (MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num))
    hservice_prob := hb_prob
    hservice_pos := by
      have hi1 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      have hi2 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      rw [show bLaw = ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) +
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) from rfl, integral_add_measure hi1 hi2,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num
    hservice_sq :=
      MeasureTheory.Integrable.add_measure
        (MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num))
        (MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num))
    hpi_meas := measurable_const.mul (measurable_id.pow_const 2)
    hpi_nonneg := fun x _ ↦ by positivity
    hpi_bdd := ⟨3, fun x hx ↦ by nlinarith [sq_nonneg x, hx.1, hx.2]⟩
    hpi_int := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
    hρ := by
      have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      have hb1 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      have hb2 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) :=
        MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
      have hK : ∫ k : ℕ, (k : ℝ) ∂kLaw = 3 / 2 := by
        rw [show kLaw = ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) +
            ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) from rfl, integral_add_measure hk1 hk2,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        norm_num
      have hB : ∫ b : ℝ≥0, (b : ℝ) ∂bLaw = 3 / 2 := by
        rw [show bLaw = ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) +
            ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) from rfl, integral_add_measure hb1 hb2,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        norm_num
      rw [hK, hB]; norm_num }

@[simp]
theorem quadraticBatchCircle_rho : quadraticBatchCircle.rho = 3 / 8 := by
  have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hb1 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hb2 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  rw [PollingCircle.rho_def, PollingCircle.meanBatch_def, PollingCircle.meanService_def]
  dsimp only [quadraticBatchCircle]
  rw [integral_add_measure hk1 hk2, integral_add_measure hb1 hb2]
  simp; norm_num

@[simp]
theorem quadraticBatchCircle_secondFactBatch : quadraticBatchCircle.secondFactBatch = 1 := by
  have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  rw [PollingCircle.secondFactBatch_def]
  dsimp only [quadraticBatchCircle]
  rw [integral_add_measure hk1 hk2]; simp; norm_num

/-- Power-density model from Section 4.3 Example 2: $\pi(x) = n x^{n-1}$ ($n \ge 1$) with
single-customer batches $K \equiv 1$ and arbitrary service-time law $B$. -/
def powerDensityCircle (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam)
    (serviceLaw : Measure ℝ≥0) [IsProbabilityMeasure serviceLaw]
    (hservice_pos : 0 < ∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw)
    (hservice_sq : Integrable (fun b : ℝ≥0 ↦ (b : ℝ) ^ 2) serviceLaw)
    (hρ : lam * (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw) < 1) (n : ℕ) (hn : 1 ≤ n) : PollingCircle where
  α := α
  lam := lam
  batchLaw := Measure.dirac 1
  serviceLaw := serviceLaw
  pi := fun x ↦ (n : ℝ) * x ^ (n - 1)
  hα := hα
  hlam := hlam
  hbatch_prob := inferInstance
  hbatch_pos := by simp
  hbatch_sq := integrable_dirac eNorm_lt_top
  hservice_prob := inferInstance
  hservice_pos := hservice_pos
  hservice_sq := hservice_sq
  hpi_meas := measurable_const.mul (measurable_id.pow_const (n - 1))
  hpi_nonneg := fun x hx ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1 _)
  hpi_bdd := ⟨n, fun x hx ↦ by
    have hpow : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  hpi_int := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
    simp [hn1]; field_simp [hn_ne]
  hρ := by simpa using hρ

/-- Shifted uniform density on $[99/100, 1]$ from Section 8 (discontinuous, vanishes on
$[0, 0.99)$). -/
def shiftedUniformCircle : PollingCircle where
  α := 1
  lam := 1 / 30
  batchLaw := Measure.dirac 15
  serviceLaw := Measure.dirac (1 : ℝ≥0)
  pi := fun x ↦ if (99 / 100 : ℝ) ≤ x then 100 else 0
  hα := zero_lt_one
  hlam := by norm_num
  hbatch_prob := inferInstance
  hbatch_pos := by simp
  hbatch_sq := integrable_dirac eNorm_lt_top
  hservice_prob := inferInstance
  hservice_pos := by simp
  hservice_sq := integrable_dirac eNorm_lt_top
  hpi_meas := (measurable_const (a := (100 : ℝ))).ite
    (measurableSet_le measurable_const measurable_id) measurable_const
  hpi_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  hpi_bdd := ⟨100, fun _ _ ↦ by split_ifs <;> norm_num⟩
  hpi_int := by
    let f : ℝ → ℝ := fun x ↦ if (99 / 100 : ℝ) ≤ x then 100 else 0
    have hm : Measurable f := (measurable_const (a := (100 : ℝ))).ite
      (measurableSet_le measurable_const measurable_id) measurable_const
    have hint : IntervalIntegrable f volume 0 1 :=
      intervalIntegrable_of_integrable_Icc zero_le_one
        ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 100)
          (ae_of_all _ fun x ↦ by dsimp only [f]; split_ifs <;> norm_num)⟩
    have h1 : ∫ x in (0 : ℝ)..(99 / 100), f x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      have hc : ∫ x in Set.Ioo (0 : ℝ) (99 / 100), f x =
          ∫ _ in Set.Ioo (0 : ℝ) (99 / 100), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          dsimp only [f]
          split_ifs with h
          · exact absurd h (not_le.mpr hx.2)
          · rfl
      rw [hc, integral_zero]
    have h2 : ∫ x in (99 / 100 : ℝ)..1, f x = 1 := by
      have hc : ∫ x in (99 / 100 : ℝ)..1, f x = ∫ _ in (99 / 100 : ℝ)..1, (100 : ℝ) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          dsimp only [f]
          split_ifs with h
          · rfl
          · exact absurd hx.1.le h
      rw [hc, intervalIntegral.integral_const]; norm_num
    have h1_int : IntervalIntegrable f volume 0 (99 / 100) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_right (by norm_num))
    have h2_int : IntervalIntegrable f volume (99 / 100) 1 :=
      hint.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, h1, h2, zero_add]
  hρ := by simp; norm_num

/-- Smooth interior-peaked Beta$(3, 3)$ density $\pi(x) = 30 x^2 (1 - x)^2$ from Section 8. -/
def betaDensityCircle : PollingCircle where
  α := 1
  lam := 1 / 30
  batchLaw := Measure.dirac 15
  serviceLaw := Measure.dirac (1 : ℝ≥0)
  pi := fun x ↦ 30 * x ^ 2 * (1 - x) ^ 2
  hα := zero_lt_one
  hlam := by norm_num
  hbatch_prob := inferInstance
  hbatch_pos := by simp
  hbatch_sq := integrable_dirac eNorm_lt_top
  hservice_prob := inferInstance
  hservice_pos := by simp
  hservice_sq := integrable_dirac eNorm_lt_top
  hpi_meas := (measurable_const.mul (measurable_id.pow_const 2)).mul
    ((measurable_const.sub measurable_id).pow_const 2)
  hpi_nonneg := fun x _ ↦ by positivity
  hpi_bdd := ⟨30, fun x hx ↦ by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h1x : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    nlinarith⟩
  hpi_int := by
    have heq : (fun x : ℝ ↦ 30 * x ^ 2 * (1 - x) ^ 2) =
        fun x : ℝ ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 := by ext x; ring
    have h2 : IntervalIntegrable (fun x : ℝ ↦ 30 * x ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have h3 : IntervalIntegrable (fun x : ℝ ↦ 60 * x ^ 3) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have h4 : IntervalIntegrable (fun x : ℝ ↦ 30 * x ^ 4) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [heq, intervalIntegral.integral_add (h2.sub h3) h4,
      intervalIntegral.integral_sub h2 h3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  hρ := by simp; norm_num

end Witnesses

end Papers.arxiv_2503_04448
