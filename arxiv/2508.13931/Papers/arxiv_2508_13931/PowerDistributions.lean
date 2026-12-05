module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.BernsteinKantorovich
public import Papers.arxiv_2508_13931.ConfidenceIntervalsDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Power Distribution Family, Smoothness Moduli, and Non-Vacuity (`arXiv:2508.13931v1`, Section 7)

Section 7 and the Appendix proof of Lemma 7.1 of José A.
Adell, J. T. Alcalá, and C. Sangüesa, *"Random positive linear operators and their applications to
nonparametric statistics"*, `arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2508_13931`:

* **Power distribution family**: continuous CDF $F_\beta(x) = x^\beta$
  (`powerCdfUnitInterval`), density $\rho_\beta(x) = \beta x^{\beta - 1}$
  (`powerDensityUnitInterval`), and canonical Borel probability measure `powerMeasure` on
  $\mathbb{R}$ concentrated on $[0, 1]$, together with exact CDF evaluation, $C^k([0, 1])$
  regularity for $k \le \beta$, and non-$C^2([0, 1])$ sharpness at $\beta = 3 / 2$ ($F_{3/2}$) and
  $\beta = 5 / 2$ ($\rho_{5/2}$).
* **Lemma 7.1 (`\label{lebemo}`, equations `\label{befimo}` and `\label{besemo}`)**: exact first
  and second moduli of continuity $\omega(F_\beta; h) = h^\beta$ ($0 < \beta \le 1$),
  $\omega(F_\beta; h) \le \beta h$ ($1 \le \beta$),
  $\omega_2(F_\beta; h) = |2^\beta - 2| h^\beta$ ($0 < \beta \le 2$), and
  $\omega_2(F_\beta; h) \le \beta (\beta - 1) h^2$ ($2 \le \beta$) for $0 \le h \le 1 / 2$.
* **Explicit Bernstein & Bernstein–Kantorovich degree bounds**: explicit error bounds for
  $B_m(F_\beta; x)$ and $B_{m, 1}(\rho_\beta; x)$
  (incorporating the homogeneity factor $\beta$ in `\label{thkab}`) and upper bounds on
  `derivIntervalMinDegree 1`.
* **Intended-domain joint non-vacuity witnesses**: concrete product probability spaces
  $(\mathrm{Fin}\, n \to \mathbb{R}, \bigotimes_{r = 1}^n Q_\beta)$ simultaneously instantiating
  all hypotheses of Theorem 6.2 and Corollary 6.3 at $\alpha = 1 / 20$ and $x = 1 / 2$ across
  $\beta \in \{3 / 2, 2, 5 / 2, 3\}$ (including order $k = 2$ at $\beta = 2$).

## Main declarations

* `Papers.arxiv_2508_13931.powerCdfUnitInterval`,
  `Papers.arxiv_2508_13931.powerDensityUnitInterval`,
  `Papers.arxiv_2508_13931.powerMeasure`
* `Papers.arxiv_2508_13931.modulusOfContinuity_powerCdfUnitInterval_eq`,
  `Papers.arxiv_2508_13931.modulusOfContinuity_powerCdfUnitInterval_le`,
  `Papers.arxiv_2508_13931.secondModulusOfContinuity_powerCdfUnitInterval_eq`,
  `Papers.arxiv_2508_13931.secondModulusOfContinuity_powerCdfUnitInterval_le`
* `Papers.arxiv_2508_13931.abs_bernsteinPosLinearMap_powerCdfUnitInterval_le`,
  `Papers.arxiv_2508_13931.abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two`,
  `Papers.arxiv_2508_13931.gt_modulus_sum_powerDensityUnitInterval_without_beta`
* `Papers.arxiv_2508_13931.nonvacuity_powerMeasure_three_halves`,
  `Papers.arxiv_2508_13931.nonvacuity_powerMeasure_two_orders_one_and_two`,
  `Papers.arxiv_2508_13931.nonvacuity_powerMeasure_five_halves`,
  `Papers.arxiv_2508_13931.nonvacuity_powerMeasure_three`

## Source correspondence

* `randlindArxiv.tex`:
  `\label{sesimu}`, `\label{thkab}`.

## Formalization Notes

* In Section 7 (`randlindArxiv.tex`, line 626), the second step of the displayed
  chain omits the homogeneity factor $\beta > 1$ on $\omega_2(\rho_\beta; \cdot) = \beta\,
  \omega_2(F_{\beta - 1}; \cdot)$; `gt_modulus_sum_powerDensityUnitInterval_without_beta` shows
  that the printed right-hand side is strictly smaller than $2 \omega(\rho_\beta; 1 / m) +
  \frac{3}{2} \omega_2(\rho_\beta; \sigma(x) / \sqrt{m})$ for all $1 < \beta < 2$, $m \ge 2$, and
  $x \in (0, 1)$, and `abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two`
  proves the bound with the $\beta$ factor restored.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### Power Distribution Family -/

/-- Continuous power distribution function $F_\beta(x) = x^\beta$ on `unitInterval` for $\beta > 0$
(`\label{dffbet}`, equation (27)). -/
noncomputable def powerCdfUnitInterval (β : ℝ) (hβ : 0 < β) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ (x : ℝ) ^ β,
    continuous_subtype_val.rpow_const fun _ ↦ Or.inr hβ.le⟩

/-- Explicit unfolding of `powerCdfUnitInterval`. -/
lemma powerCdfUnitInterval_def (β : ℝ) (hβ : 0 < β) :
    powerCdfUnitInterval β hβ =
      ⟨fun x : unitInterval ↦ (x : ℝ) ^ β,
        continuous_subtype_val.rpow_const fun _ ↦ Or.inr hβ.le⟩ := by rfl

@[simp, grind =]
theorem powerCdfUnitInterval_apply (β : ℝ) (hβ : 0 < β) (x : unitInterval) :
    powerCdfUnitInterval β hβ x = (x : ℝ) ^ β := by rfl

/-- Continuous power probability density function $\rho_\beta(x) = \beta x^{\beta - 1}$ on
`unitInterval` for $\beta \ge 1$ (Section 7, line 619). -/
noncomputable def powerDensityUnitInterval (β : ℝ) (hβ : 1 ≤ β) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ β * (x : ℝ) ^ (β - 1),
    continuous_const.mul
      (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ))⟩

/-- Explicit unfolding of `powerDensityUnitInterval`. -/
lemma powerDensityUnitInterval_def (β : ℝ) (hβ : 1 ≤ β) :
    powerDensityUnitInterval β hβ =
      ⟨fun x : unitInterval ↦ β * (x : ℝ) ^ (β - 1),
        continuous_const.mul
          (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ))⟩ := by rfl

@[simp, grind =]
theorem powerDensityUnitInterval_apply (β : ℝ) (hβ : 1 ≤ β) (x : unitInterval) :
    powerDensityUnitInterval β hβ x = β * (x : ℝ) ^ (β - 1) := by rfl

/-- At $\beta = 1$ (the uniform distribution on $[0, 1]$), $\rho_1 = 1$. -/
@[simp, grind =]
theorem powerDensityUnitInterval_one :
    powerDensityUnitInterval 1 le_rfl = 1 := by
  ext x; simp

/-- Homogeneity relation $\rho_\beta = \beta F_{\beta - 1}$ on `unitInterval` for $\beta > 1$. -/
theorem powerDensityUnitInterval_eq_smul_powerCdfUnitInterval {β : ℝ} (hβ : 1 < β) :
    powerDensityUnitInterval β hβ.le = β • powerCdfUnitInterval (β - 1) (sub_pos.mpr hβ) := by
  ext x; simp

/-- Canonical Borel probability measure $Q_\beta$ on $\mathbb{R}$ with distribution function
$F_\beta(t) = t^\beta$ on $[0, 1]$ for $\beta > 0$, defined as the pushforward of Lebesgue measure
on $(0, 1)$ under $u \mapsto u^{1 / \beta}$. -/
noncomputable def powerMeasure (β : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ u ^ (1 / β))

/-- Explicit unfolding of `powerMeasure`. -/
lemma powerMeasure_def (β : ℝ) :
    powerMeasure β =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ u ^ (1 / β)) := by rfl

private lemma measurable_rpow_inv (β : ℝ) : Measurable (fun u : ℝ ↦ u ^ (1 / β)) :=
  measurable_id.pow_const (1 / β)

/-- For every $\beta \in \mathbb{R}$, `powerMeasure β` is a Borel probability measure on
$\mathbb{R}$. -/
instance isProbabilityMeasure_powerMeasure (β : ℝ) :
    IsProbabilityMeasure (powerMeasure β) := by
  constructor
  rw [powerMeasure_def, Measure.map_apply (measurable_rpow_inv β) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- For $\beta > 0$, `powerMeasure β` is concentrated on $[0, 1]$. -/
theorem powerMeasure_unitInterval {β : ℝ} (hβ : 0 < β) :
    powerMeasure β unitInterval = 1 := by
  rw [powerMeasure_def, Measure.map_apply (measurable_rpow_inv β) measurableSet_Icc,
    Measure.restrict_apply ((measurable_rpow_inv β) measurableSet_Icc)]
  have hinter : (fun u : ℝ ↦ u ^ (1 / β)) ⁻¹' unitInterval ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 := by
    refine Set.inter_eq_self_of_subset_right fun u hu ↦ ?_
    exact ⟨Real.rpow_nonneg hu.1.le _, Real.rpow_le_one hu.1.le hu.2.le (by positivity)⟩
  rw [hinter, Real.volume_Ioo]
  norm_num

/-- Vanishing `cdf (powerMeasure β) t = 0` for $t \le 0$. -/
theorem cdf_powerMeasure_of_nonpos (β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    cdf (powerMeasure β) t = 0 := by
  rw [cdf_eq_real, Measure.real, powerMeasure_def,
    Measure.map_apply (measurable_rpow_inv β) measurableSet_Iic,
    Measure.restrict_apply ((measurable_rpow_inv β) measurableSet_Iic)]
  have hemp : (fun u : ℝ ↦ u ^ (1 / β)) ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu_le, hu_mem⟩ ↦ ?_
    exact not_lt_of_ge (hu_le.trans ht) (Real.rpow_pos_of_pos hu_mem.1 (1 / β))
  rw [hemp, measure_empty, ENNReal.toReal_zero]

/-- Saturation `cdf (powerMeasure β) t = 1` for $\beta > 0$ and $t \ge 1$. -/
theorem cdf_powerMeasure_of_one_le {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 1 ≤ t) :
    cdf (powerMeasure β) t = 1 := by
  rw [cdf_eq_real, Measure.real, powerMeasure_def,
    Measure.map_apply (measurable_rpow_inv β) measurableSet_Iic,
    Measure.restrict_apply ((measurable_rpow_inv β) measurableSet_Iic)]
  have hinter : (fun u : ℝ ↦ u ^ (1 / β)) ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 := by
    refine Set.inter_eq_self_of_subset_right fun u hu ↦ ?_
    exact (Real.rpow_le_one hu.1.le hu.2.le (by positivity)).trans ht
  rw [hinter, Real.volume_Ioo]
  norm_num

/-- Exact evaluation `cdf (powerMeasure β) t = t ^ β` on $[0, 1]$. -/
theorem cdf_powerMeasure_of_mem_Icc {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cdf (powerMeasure β) t = t ^ β := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [cdf_powerMeasure_of_nonpos β le_rfl, Real.zero_rpow hβ.ne']
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [cdf_powerMeasure_of_one_le hβ le_rfl, Real.one_rpow]
  rw [cdf_eq_real, Measure.real, powerMeasure_def,
    Measure.map_apply (measurable_rpow_inv β) measurableSet_Iic,
    Measure.restrict_apply ((measurable_rpow_inv β) measurableSet_Iic)]
  have htβ_lt : t ^ β < 1 := Real.rpow_lt_one ht0.le ht1 hβ
  have hinter : (fun u : ℝ ↦ u ^ (1 / β)) ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioc 0 (t ^ β) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨hle, hu0, _⟩
      refine ⟨hu0, ?_⟩
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) hle hβ.le
      rwa [← Real.rpow_mul hu0.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    · rintro ⟨hu0, hle⟩
      refine ⟨?_, hu0, hle.trans_lt htβ_lt⟩
      have hpow := Real.rpow_le_rpow hu0.le hle (by positivity : 0 ≤ 1 / β)
      rwa [← Real.rpow_mul ht0.le, mul_one_div_cancel hβ.ne', Real.rpow_one] at hpow
  rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (Real.rpow_nonneg ht0.le β)]

/-- Global continuity of `cdf (powerMeasure β)` on $\mathbb{R}$ for $\beta > 0$. -/
theorem continuous_cdf_powerMeasure {β : ℝ} (hβ : 0 < β) :
    Continuous (cdf (powerMeasure β)) := by
  have h1 : ContinuousOn (cdf (powerMeasure β)) (Set.Iic 0) :=
    continuousOn_const.congr fun t ht ↦ cdf_powerMeasure_of_nonpos β ht
  have h2 : ContinuousOn (cdf (powerMeasure β)) (Set.Icc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).continuousOn.congr fun t ht ↦
      cdf_powerMeasure_of_mem_Icc hβ ht
  have h3 : ContinuousOn (cdf (powerMeasure β)) (Set.Ici 1) :=
    continuousOn_const.congr fun t ht ↦ cdf_powerMeasure_of_one_le hβ ht
  have h12 : ContinuousOn (cdf (powerMeasure β)) (Set.Iic 1) := by
    have hunion : Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Icc 0 1 := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ (le_total t 0).imp id fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.trans zero_le_one) And.right⟩
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ici 1 := (Set.Iic_union_Ici).symm
  rw [huniv]
  exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici

/-- Identification `cdfUnitInterval (powerMeasure β) = powerCdfUnitInterval β hβ`. -/
@[simp, grind =]
theorem cdfUnitInterval_powerMeasure (β : ℝ) (hβ : 0 < β) :
    cdfUnitInterval (powerMeasure β) (continuous_cdf_powerMeasure hβ).continuousOn =
      powerCdfUnitInterval β hβ := by
  ext x
  rw [cdfUnitInterval_apply, powerCdfUnitInterval_apply]
  exact cdf_powerMeasure_of_mem_Icc hβ x.2

/-- Smoothness $F_\beta \in C^k([0, 1])$ whenever $k \le \beta$ (`randlindArxiv.tex`, line 599). -/
theorem contDiffOn_cdf_powerMeasure {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : (k : ℝ) ≤ β) :
    ContDiffOn ℝ (k : ℕ) (cdf (powerMeasure β)) unitInterval := by
  have hpow : ContDiffOn ℝ (k : ℕ) (fun t : ℝ ↦ t ^ β) unitInterval :=
    fun _ _ ↦ (Real.contDiffAt_rpow_const_of_le hk).contDiffWithinAt
  exact hpow.congr fun _ ht ↦ cdf_powerMeasure_of_mem_Icc hβ ht

/-- First-order smoothness $F_\beta \in C^1([0, 1])$ for $\beta \ge 1$. -/
theorem contDiffOn_one_cdf_powerMeasure {β : ℝ} (hβ : 1 ≤ β) :
    ContDiffOn ℝ (1 : ℕ) (cdf (powerMeasure β)) unitInterval :=
  contDiffOn_cdf_powerMeasure (zero_lt_one.trans_le hβ) (by exact_mod_cast hβ)

/-- Second-order smoothness $F_\beta \in C^2([0, 1])$ for $\beta \ge 2$ (`randlindArxiv.tex`,
line 599). -/
theorem contDiffOn_two_cdf_powerMeasure {β : ℝ} (hβ : 2 ≤ β) :
    ContDiffOn ℝ (2 : ℕ) (cdf (powerMeasure β)) unitInterval :=
  contDiffOn_cdf_powerMeasure (by linarith) (by exact_mod_cast hβ)

/-- Exact density identity $F_\beta^{(1)} = \rho_\beta$ on `unitInterval` for $\beta \ge 1$. -/
@[simp, grind =]
theorem iteratedDerivUnitInterval_one_cdf_powerMeasure {β : ℝ} (hβ : 1 ≤ β)
    (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf (powerMeasure β)) unitInterval) :
    iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 =
      powerDensityUnitInterval β hβ := by
  ext x
  rw [iteratedDerivUnitInterval_apply, powerDensityUnitInterval_apply, iteratedDerivWithin_one,
    derivWithin_congr (fun t ht ↦ cdf_powerMeasure_of_mem_Icc (zero_lt_one.trans_le hβ) ht)
      (cdf_powerMeasure_of_mem_Icc (zero_lt_one.trans_le hβ) x.2)]
  exact (Real.hasDerivAt_rpow_const (Or.inr hβ)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one x x.2)

/-- Exact second derivative $F_2^{(2)} = 2$ on `unitInterval` at $\beta = 2$. -/
theorem iteratedDerivUnitInterval_two_cdf_powerMeasure_two
    (hF2 : ContDiffOn ℝ (2 : ℕ) (cdf (powerMeasure 2)) unitInterval) :
    iteratedDerivUnitInterval 2 (cdf (powerMeasure 2)) hF2 =
      ContinuousMap.const unitInterval 2 := by
  ext x
  rw [iteratedDerivUnitInterval_apply, ContinuousMap.const_apply]
  change iteratedDerivWithin (1 + 1) (cdf (powerMeasure 2)) unitInterval x = 2
  rw [iteratedDerivWithin_succ]
  have h1 : ∀ t ∈ unitInterval,
      iteratedDerivWithin 1 (cdf (powerMeasure 2)) unitInterval t = 2 * t := by
    intro t ht
    have heval := congr_fun (congr_arg DFunLike.coe
      (iteratedDerivUnitInterval_one_cdf_powerMeasure (β := 2) (by norm_num)
        (contDiffOn_one_cdf_powerMeasure (by norm_num)))) ⟨t, ht⟩
    rw [iteratedDerivUnitInterval_apply, powerDensityUnitInterval_apply] at heval
    norm_num at heval
    rw [iteratedDerivWithin_one]; exact heval
  rw [derivWithin_congr h1 (h1 x x.2)]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' (x : ℝ)).const_mul (2 : ℝ)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x x.2)

private lemma not_contDiffOn_two_mul_three_halves {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : ∀ t ∈ unitInterval, f t = c * t ^ (3 / 2 : ℝ)) :
    ¬ ContDiffOn ℝ (2 : ℕ) f unitInterval := by
  intro hcd2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd2.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one)
  have h1_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDerivWithin 1 f unitInterval t = c * (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    intro t ht
    have ht_mem : t ∈ unitInterval := Set.Ioo_subset_Icc_self ht
    rw [iteratedDerivWithin_one, derivWithin_congr hf (hf t ht_mem)]
    have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ (3 / 2 : ℝ))
        (c * ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul c
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht_mem)]
    norm_num; ring
  have h2_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDerivWithin 2 f unitInterval t = c * (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ) := by
    intro t ht
    have ht_mem : t ∈ unitInterval := Set.Ioo_subset_Icc_self ht
    change iteratedDerivWithin (1 + 1) f unitInterval t = _
    rw [iteratedDerivWithin_succ]
    have hev : iteratedDerivWithin 1 f unitInterval =ᶠ[𝓝 t]
        fun s : ℝ ↦ c * (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) h1_Ioo
    have hd : HasDerivAt (fun s : ℝ ↦ c * (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ))
        (c * (3 / 2 : ℝ) * ((1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul (c * (3 / 2 : ℝ))
    rw [(hd.congr_of_eventuallyEq hev).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht_mem)]
    norm_num; ring
  let K : ℝ := max 2 ((4 / (3 * c)) * (max 0 M + 1))
  have hK_ge2 : (2 : ℝ) ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  let t0 : ℝ := 1 / K ^ 2
  have ht0_Ioo : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  have hval : iteratedDerivWithin 2 f unitInterval t0 = c * (3 / 4 : ℝ) * K := by
    rw [h2_Ioo t0 ht0_Ioo]
    have hpow : t0 ^ (-1 / 2 : ℝ) = K := by
      dsimp [t0]
      rw [one_div, ← Real.rpow_natCast K 2, ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul hK_pos.le, show -((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    rw [hpow]
  have hbound := hM t0 (Set.Ioo_subset_Icc_self ht0_Ioo)
  rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity)] at hbound
  have hK_gt : (4 / (3 * c)) * (max 0 M + 1) ≤ K := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hK_gt (by positivity : 0 ≤ c * (3 / 4 : ℝ))
  have hcancel : c * (3 / 4 : ℝ) * ((4 / (3 * c)) * (max 0 M + 1)) = max 0 M + 1 := by
    field_simp
  rw [hcancel] at hmul
  linarith [le_max_right (0 : ℝ) M]

/-- Non-$C^2$ sharpness at $\beta = 3 / 2$: $F_{3 / 2} \notin C^2([0, 1])$ (`randlindArxiv.tex`,
line 599). -/
theorem not_contDiffOn_two_cdf_powerMeasure_three_halves :
    ¬ ContDiffOn ℝ (2 : ℕ) (cdf (powerMeasure (3 / 2))) unitInterval :=
  not_contDiffOn_two_mul_three_halves zero_lt_one fun t ht ↦ by
    rw [one_mul]; exact cdf_powerMeasure_of_mem_Icc (by norm_num) ht

/-- Non-$C^2$ sharpness at $\beta = 5 / 2$: $\rho_{5 / 2}(t) = \frac{5}{2} t^{3 / 2}$ does not
belong to $C^2([0, 1])$ (`randlindArxiv.tex`, line 628). -/
theorem not_contDiffOn_two_powerDensity_five_halves :
    ¬ ContDiffOn ℝ (2 : ℕ) (fun t : ℝ ↦ (5 / 2 : ℝ) * t ^ (3 / 2 : ℝ)) unitInterval :=
  not_contDiffOn_two_mul_three_halves (by norm_num) fun _ _ ↦ rfl

/-! ### Lemma 7.1: First and Second Moduli of Smoothness -/

/-- **Lemma 7.1, equation `\label{befimo}` (concave regime $0 < \beta \le 1$)**: for
$0 \le h \le 1 / 2$, $\omega(F_\beta; h) = h^\beta$. -/
theorem modulusOfContinuity_powerCdfUnitInterval_eq {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) :
    Metric.modulusOfContinuity (powerCdfUnitInterval β hβ) h = h ^ β := by
  have hbdd : Bornology.IsBounded (⇑(powerCdfUnitInterval β hβ) '' Set.univ) := by
    rw [Set.image_univ]
    exact (isCompact_range (powerCdfUnitInterval β hβ).continuous).isBounded
  refine le_antisymm ?_ ?_
  · rw [Metric.modulusOfContinuity_apply,
      Metric.modulusOfContinuityOn_le_iff hbdd (Real.rpow_nonneg hh0 β), max_eq_right hh0]
    intro x hx y hy hxy
    rw [Subtype.dist_eq, Real.dist_eq] at hxy
    rw [Real.norm_eq_abs, powerCdfUnitInterval_apply, powerCdfUnitInterval_apply]
    wlog hyx : (y : ℝ) ≤ (x : ℝ) generalizing x y
    · rw [abs_sub_comm] at hxy ⊢
      exact this y hy x hx hxy (le_of_not_ge hyx)
    have hdiff_nn : 0 ≤ (x : ℝ) - y := sub_nonneg.mpr hyx
    rw [abs_of_nonneg hdiff_nn] at hxy
    have hge : (y : ℝ) ^ β ≤ (x : ℝ) ^ β := Real.rpow_le_rpow y.2.1 hyx hβ.le
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hsub := Real.rpow_add_le_add_rpow y.2.1 hdiff_nn hβ.le hβ1
    rw [add_sub_cancel] at hsub
    have hmono : ((x : ℝ) - y) ^ β ≤ h ^ β := Real.rpow_le_rpow hdiff_nn hxy hβ.le
    linarith
  · have hh_mem : h ∈ unitInterval := ⟨hh0, by linarith⟩
    have hlow := abs_sub_le_modulusOfContinuity_unitInterval (powerCdfUnitInterval β hβ)
      (x := ⟨h, hh_mem⟩) (y := 0) (δ := h) (by simp [abs_of_nonneg hh0])
    simpa [powerCdfUnitInterval_apply, Real.zero_rpow hβ.ne',
      abs_of_nonneg (Real.rpow_nonneg hh0 β)] using hlow

/-- **Lemma 7.1, equation `\label{befimo}` (Lipschitz regime $\beta \ge 1$)**: for $h \ge 0$,
$\omega(F_\beta; h) \le \beta h$. -/
theorem modulusOfContinuity_powerCdfUnitInterval_le {β : ℝ} (hβ1 : 1 ≤ β)
    {h : ℝ} (hh0 : 0 ≤ h) :
    Metric.modulusOfContinuity (powerCdfUnitInterval β (zero_lt_one.trans_le hβ1)) h ≤ β * h := by
  set Fβ := powerCdfUnitInterval β (zero_lt_one.trans_le hβ1)
  have hbdd : Bornology.IsBounded (⇑Fβ '' Set.univ) := by
    rw [Set.image_univ]
    exact (isCompact_range Fβ.continuous).isBounded
  rw [Metric.modulusOfContinuity_apply,
    Metric.modulusOfContinuityOn_le_iff hbdd (by positivity), max_eq_right hh0]
  intro x _ y _ hxy
  rw [Subtype.dist_eq, Real.dist_eq] at hxy
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ t ^ β) (f' := fun t : ℝ ↦ β * t ^ (β - 1)) (s := unitInterval) (C := β)
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hβ1)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr hβ1)))
    (convex_Icc 0 1) y.2 x.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left hxy (by positivity))

private lemma convexOn_rpow_Ioi_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ioi 0) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ p) (interior (Set.Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    exact fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hcont hdiff ?_
  rw [isOpen_Ioi.interior_eq, Real.deriv_rpow_const']
  intro a ha b _ hab
  exact mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) hp

private lemma abs_secondDiff_rpow_le {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    {u : ℝ} (hu : 0 < u) {x : ℝ} (hx0 : 0 ≤ x) :
    |(x + 2 * u) ^ β - 2 * (x + u) ^ β + x ^ β| ≤ |(2 : ℝ) ^ β - 2| * u ^ β := by
  set y : ℝ := x + u
  have hyu : u ≤ y := by dsimp [y]; linarith
  have heq : (x + 2 * u) ^ β - 2 * (x + u) ^ β + x ^ β =
      (y + u) ^ β - 2 * y ^ β + (y - u) ^ β := by
    dsimp [y]; ring_nf
  rw [heq]
  rcases le_or_gt β 1 with hβ1 | hβ1
  · -- Subcase `0 < β ≤ 1`: `g(t) = 2 t^β - (t + u)^β - (t - u)^β ≥ 0` is antitone on `[u, ∞)`.
    let g : ℝ → ℝ := fun t ↦ 2 * t ^ β - (t + u) ^ β - (t - u) ^ β
    have hg_nn : 0 ≤ g y := by
      have hconc := (Real.concaveOn_rpow hβ.le hβ1).2 (by dsimp [y]; linarith : 0 ≤ y - u)
        (by positivity : 0 ≤ y + u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconc
      rw [show (1 / 2 : ℝ) * (y - u) + (1 / 2 : ℝ) * (y + u) = y by ring] at hconc
      dsimp [g]; linarith
    have hg_cont : ContinuousOn g (Set.Ici u) := by
      have hc1 : Continuous (fun t : ℝ ↦ 2 * t ^ β) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le)
      have hc2 : Continuous (fun t : ℝ ↦ (t + u) ^ β) :=
        (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hβ.le
      have hc3 : Continuous (fun t : ℝ ↦ (t - u) ^ β) :=
        (continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hβ.le
      exact ((hc1.sub hc2).sub hc3).continuousOn
    have hg_deriv : ∀ t ∈ Set.Ioi u,
        HasDerivAt g (β * (2 * t ^ (β - 1) - (t + u) ^ (β - 1) - (t - u) ^ (β - 1))) t := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_pos : 0 < t := hu.trans ht
      have htu_pos : 0 < t - u := sub_pos.mpr ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ β) (2 * (β * t ^ (β - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul 2
      have hd2 := ((hasDerivAt_id' t).add_const u).rpow_const (p := β)
        (Or.inl (by linarith : t + u ≠ 0))
      have hd3 := ((hasDerivAt_id' t).sub_const u).rpow_const (p := β) (Or.inl htu_pos.ne')
      convert (hd1.sub hd2).sub hd3 using 1; ring
    have hg_anti : AntitoneOn g (Set.Ici u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici u) hg_cont ?_ ?_
      · rw [interior_Ici]
        exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hg_deriv t ht).deriv]
        rw [Set.mem_Ioi] at ht
        have hconv := (convexOn_rpow_Ioi_of_nonpos (by linarith : β - 1 ≤ 0)).2
          (sub_pos.mpr ht) (by linarith : (0 : ℝ) < t + u)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        rw [show (1 / 2 : ℝ) * (t - u) + (1 / 2 : ℝ) * (t + u) = t by ring] at hconv
        exact mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
    have hle_u : g y ≤ g u := hg_anti (Set.mem_Ici.mpr le_rfl) hyu hyu
    have h2_le : (2 : ℝ) ^ β ≤ 2 := by
      calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hβ1
        _ = 2 := Real.rpow_one 2
    have hgu : g u = |(2 : ℝ) ^ β - 2| * u ^ β := by
      dsimp [g]
      rw [sub_self, Real.zero_rpow hβ.ne', sub_zero, show u + u = 2 * u by ring,
        Real.mul_rpow zero_le_two hu.le, abs_of_nonpos (by linarith)]
      ring
    have habs : |(y + u) ^ β - 2 * y ^ β + (y - u) ^ β| = g y := by
      rw [show (y + u) ^ β - 2 * y ^ β + (y - u) ^ β = -g y by dsimp [g]; ring,
        abs_neg, abs_of_nonneg hg_nn]
    linarith
  · -- Subcase `1 < β ≤ 2`: `ψ(t) = (t + u)^β - 2 t^β + (t - u)^β ≥ 0` is antitone on `[u, ∞)`.
    let ψ : ℝ → ℝ := fun t ↦ (t + u) ^ β - 2 * t ^ β + (t - u) ^ β
    have hψ_nn : 0 ≤ ψ y := by
      have hconv := (convexOn_rpow hβ1.le).2 (by dsimp [y]; linarith : 0 ≤ y - u)
        (by positivity : 0 ≤ y + u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      rw [show (1 / 2 : ℝ) * (y - u) + (1 / 2 : ℝ) * (y + u) = y by ring] at hconv
      dsimp [ψ]; linarith
    have hψ_cont : ContinuousOn ψ (Set.Ici u) := by
      have hc1 : Continuous (fun t : ℝ ↦ (t + u) ^ β) :=
        (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hβ.le
      have hc2 : Continuous (fun t : ℝ ↦ 2 * t ^ β) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le)
      have hc3 : Continuous (fun t : ℝ ↦ (t - u) ^ β) :=
        (continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hβ.le
      exact ((hc1.sub hc2).add hc3).continuousOn
    have hψ_deriv : ∀ t ∈ Set.Ioi u,
        HasDerivAt ψ (β * ((t + u) ^ (β - 1) - 2 * t ^ (β - 1) + (t - u) ^ (β - 1))) t := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_pos : 0 < t := hu.trans ht
      have htu_pos : 0 < t - u := sub_pos.mpr ht
      have hd1 := ((hasDerivAt_id' t).add_const u).rpow_const (p := β)
        (Or.inl (by linarith : t + u ≠ 0))
      have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ β) (2 * (β * t ^ (β - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul 2
      have hd3 := ((hasDerivAt_id' t).sub_const u).rpow_const (p := β) (Or.inl htu_pos.ne')
      convert (hd1.sub hd2).add hd3 using 1; ring
    have hψ_anti : AntitoneOn ψ (Set.Ici u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici u) hψ_cont ?_ ?_
      · rw [interior_Ici]
        exact fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hψ_deriv t ht).deriv]
        rw [Set.mem_Ioi] at ht
        have hconc := (Real.concaveOn_rpow (by linarith : 0 ≤ β - 1) (by linarith : β - 1 ≤ 1)).2
          (sub_nonneg.mpr ht.le) (by linarith : (0 : ℝ) ≤ t + u)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconc
        rw [show (1 / 2 : ℝ) * (t - u) + (1 / 2 : ℝ) * (t + u) = t by ring] at hconc
        exact mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
    have hle_u : ψ y ≤ ψ u := hψ_anti (Set.mem_Ici.mpr le_rfl) hyu hyu
    have h2_ge : 2 ≤ (2 : ℝ) ^ β := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le one_le_two hβ1.le
    have hψu : ψ u = |(2 : ℝ) ^ β - 2| * u ^ β := by
      dsimp [ψ]
      rw [sub_self, Real.zero_rpow hβ.ne', add_zero, show u + u = 2 * u by ring,
        Real.mul_rpow zero_le_two hu.le, abs_of_nonneg (by linarith)]
      ring
    rw [show (y + u) ^ β - 2 * y ^ β + (y - u) ^ β = ψ y by rfl, abs_of_nonneg hψ_nn]
    linarith

/-- **Lemma 7.1, equation `\label{besemo}` (exact second modulus for $0 < \beta \le 2$)**: for
$0 \le h \le 1 / 2$, $\omega_2(F_\beta; h) = |2^\beta - 2| h^\beta$. -/
theorem secondModulusOfContinuity_powerCdfUnitInterval_eq {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) :
    (powerCdfUnitInterval β hβ).secondModulusOfContinuity h = |(2 : ℝ) ^ β - 2| * h ^ β := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.secondModulusOfContinuity_def]
    refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩ ?_
    rintro r (rfl | ⟨u, x, hx1, hx2, hu0, huh, rfl⟩)
    · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hh0 β)
    · simp only [powerCdfUnitInterval_apply]
      exact (abs_secondDiff_rpow_le hβ hβ2 hu0 x.2.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le huh hβ.le) (abs_nonneg _))
  · have hx0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have hx1 : (0 : ℝ) + h ∈ unitInterval := ⟨by linarith, by linarith⟩
    have hx2 : (0 : ℝ) + 2 * h ∈ unitInterval := ⟨by linarith, by linarith⟩
    have hlow := ContinuousMap.abs_secondDiff_le_secondModulusOfContinuity
      (powerCdfUnitInterval β hβ) hh0 le_rfl hx0 hx1 hx2
    simp only [powerCdfUnitInterval_apply, zero_add, Real.zero_rpow hβ.ne', add_zero] at hlow
    rw [Real.mul_rpow zero_le_two hh0,
      show (2 : ℝ) ^ β * h ^ β - 2 * h ^ β = ((2 : ℝ) ^ β - 2) * h ^ β by ring,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hh0 β)] at hlow
    exact hlow

/-- **Lemma 7.1, equation `\label{besemo}` (smooth regime $\beta \ge 2$)**: for every
$h \in \mathbb{R}$, $\omega_2(F_\beta; h) \le \beta (\beta - 1) h^2$. -/
theorem secondModulusOfContinuity_powerCdfUnitInterval_le {β : ℝ} (hβ2 : 2 ≤ β) (h : ℝ) :
    (powerCdfUnitInterval β (by linarith)).secondModulusOfContinuity h ≤
      β * (β - 1) * h ^ 2 := by
  have hβ1 : 1 ≤ β - 1 := by linarith
  have hβ_pos : 0 < β := by linarith
  rw [ContinuousMap.secondModulusOfContinuity_def]
  refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩ ?_
  rintro r (rfl | ⟨u, x, hx1, hx2, hu0, huh, rfl⟩)
  · positivity
  · simp only [powerCdfUnitInterval_apply]
    let g : ℝ → ℝ := fun s ↦ (s + u) ^ β - s ^ β
    have hg_diff : ((x : ℝ) + 2 * u) ^ β - 2 * ((x : ℝ) + u) ^ β + (x : ℝ) ^ β =
        g ((x : ℝ) + u) - g x := by dsimp [g]; ring_nf
    rw [hg_diff]
    have hs_deriv : ∀ s ∈ Set.Icc (x : ℝ) ((x : ℝ) + u),
        HasDerivWithinAt g (β * ((s + u) ^ (β - 1) - s ^ (β - 1)))
          (Set.Icc (x : ℝ) ((x : ℝ) + u)) s := by
      intro s _
      have hd1 := ((hasDerivAt_id' s).add_const u).rpow_const (p := β) (Or.inr (by linarith))
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * s ^ (β - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inr (by linarith))
      convert (hd1.sub hd2).hasDerivWithinAt using 1; ring
    have hs_bound : ∀ s ∈ Set.Icc (x : ℝ) ((x : ℝ) + u),
        ‖β * ((s + u) ^ (β - 1) - s ^ (β - 1))‖ ≤ β * (β - 1) * u := by
      intro s hs
      have hs_mem : s ∈ unitInterval := ⟨x.2.1.trans hs.1, hs.2.trans hx1.2⟩
      have hsu_mem : s + u ∈ unitInterval :=
        ⟨by linarith [x.2.1, hs.1], by linarith [hs.2, hx2.2]⟩
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ ↦ t ^ (β - 1)) (f' := fun t : ℝ ↦ (β - 1) * t ^ (β - 1 - 1))
        (s := unitInterval) (C := β - 1)
        (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hβ1)).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
          exact mul_le_of_le_one_right (by linarith)
            (Real.rpow_le_one ht.1 ht.2 (by linarith)))
        (convex_Icc 0 1) hs_mem hsu_mem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s + u - s = u by ring,
        abs_of_pos hu0] at hlip
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβ_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlip hβ_pos.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hs_deriv hs_bound
      (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show (x : ℝ) + u - x = u by ring,
      abs_of_pos hu0] at hmvt
    calc |g ((x : ℝ) + u) - g x|
      _ ≤ β * (β - 1) * u * u := hmvt
      _ = β * (β - 1) * u ^ 2 := by ring
      _ ≤ β * (β - 1) * h ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le huh 2) (by positivity)

/-! ### Explicit Bernstein & Bernstein–Kantorovich Error and Degree Bounds -/

private lemma modulusOfContinuity_smul_unitInterval (c : ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) :
    Metric.modulusOfContinuity (c • f) δ = |c| * Metric.modulusOfContinuity f δ := by
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuity_apply]
  exact Metric.modulusOfContinuityOn_smul c δ

private lemma secondModulusOfContinuity_smul_unitInterval (c : ℝ) (f : C(unitInterval, ℝ))
    (δ : ℝ) :
    (c • f).secondModulusOfContinuity δ = |c| * f.secondModulusOfContinuity δ := by
  rw [← ContinuousMap.ditzianTotikModulus_const_one,
    ContinuousMap.ditzianTotikModulus_smul, ContinuousMap.ditzianTotikModulus_const_one]

private lemma modulusOfContinuity_powerDensityUnitInterval_eq {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) :
    Metric.modulusOfContinuity (powerDensityUnitInterval β hβ1.le) h = β * h ^ (β - 1) := by
  rw [powerDensityUnitInterval_eq_smul_powerCdfUnitInterval hβ1,
    modulusOfContinuity_smul_unitInterval, abs_of_pos (zero_lt_one.trans hβ1),
    modulusOfContinuity_powerCdfUnitInterval_eq (sub_pos.mpr hβ1) (by linarith) hh0 hh]

private lemma modulusOfContinuity_powerDensityUnitInterval_le {β : ℝ} (hβ2 : 2 ≤ β)
    {h : ℝ} (hh0 : 0 ≤ h) :
    Metric.modulusOfContinuity (powerDensityUnitInterval β (by linarith)) h ≤
      β * (β - 1) * h := by
  have hβ1 : 1 < β := by linarith
  rw [powerDensityUnitInterval_eq_smul_powerCdfUnitInterval hβ1,
    modulusOfContinuity_smul_unitInterval, abs_of_pos (by linarith : 0 < β), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (modulusOfContinuity_powerCdfUnitInterval_le (by linarith) hh0) (by linarith)

private lemma secondModulusOfContinuity_powerDensityUnitInterval_eq {β : ℝ}
    (hβ1 : 1 < β) (hβ3 : β ≤ 3) {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) :
    (powerDensityUnitInterval β hβ1.le).secondModulusOfContinuity h =
      β * |(2 : ℝ) ^ (β - 1) - 2| * h ^ (β - 1) := by
  rw [powerDensityUnitInterval_eq_smul_powerCdfUnitInterval hβ1,
    secondModulusOfContinuity_smul_unitInterval, abs_of_pos (zero_lt_one.trans hβ1),
    secondModulusOfContinuity_powerCdfUnitInterval_eq (sub_pos.mpr hβ1) (by linarith) hh0 hh,
    mul_assoc]

private lemma secondModulusOfContinuity_powerDensityUnitInterval_le {β : ℝ} (hβ3 : 3 ≤ β)
    (h : ℝ) :
    (powerDensityUnitInterval β (by linarith)).secondModulusOfContinuity h ≤
      β * (β - 1) * (β - 2) * h ^ 2 := by
  have hβ1 : 1 < β := by linarith
  rw [powerDensityUnitInterval_eq_smul_powerCdfUnitInterval hβ1,
    secondModulusOfContinuity_smul_unitInterval, abs_of_pos (by linarith : 0 < β)]
  have hmod := secondModulusOfContinuity_powerCdfUnitInterval_le (by linarith : 2 ≤ β - 1) h
  calc β * (powerCdfUnitInterval (β - 1) (sub_pos.mpr hβ1)).secondModulusOfContinuity h
    _ ≤ β * ((β - 1) * (β - 1 - 1) * h ^ 2) := mul_le_mul_of_nonneg_left hmod (by linarith)
    _ = β * (β - 1) * (β - 2) * h ^ 2 := by ring

private lemma jacobiWeight_div_sqrt_le_half {m : ℕ} (hm : 1 ≤ m) (x : unitInterval) :
    unitInterval.jacobiWeight x / Real.sqrt m ≤ 1 / 2 := by
  have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  exact (div_le_self (unitInterval.jacobiWeight_nonneg x) hm1).trans
    (unitInterval.jacobiWeight_le_half x)

/-- Explicit Bernstein approximation bound for $F_\beta$ ($0 < \beta \le 2$, `randlindArxiv.tex`,
line 594): $|B_m(F_\beta; x) - x^\beta| \le \frac{3}{2} |2^\beta - 2| \sigma(x)^\beta /
m^{\beta / 2}$. -/
theorem abs_bernsteinPosLinearMap_powerCdfUnitInterval_le {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    {m : ℕ} (hm : 1 ≤ m) (x : unitInterval) :
    |bernsteinPosLinearMap m (powerCdfUnitInterval β hβ) x - (x : ℝ) ^ β| ≤
      (3 / 2 : ℝ) * |(2 : ℝ) ^ β - 2| * unitInterval.jacobiWeight x ^ β /
        (m : ℝ) ^ (β / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep_nn : 0 ≤ unitInterval.jacobiWeight x / Real.sqrt m :=
    div_nonneg (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m)
  have hbern := abs_bernsteinPosLinearMap_sub_le hm (powerCdfUnitInterval β hβ) x
  rw [powerCdfUnitInterval_apply, secondModulusOfContinuity_powerCdfUnitInterval_eq hβ hβ2
    hstep_nn (jacobiWeight_div_sqrt_le_half hm x),
    Real.div_rpow (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le, show (1 / 2 : ℝ) * β = β / 2 by ring] at hbern
  exact hbern.trans_eq (by ring)

/-- Explicit Bernstein approximation bound for $F_\beta$ in the smooth regime $\beta \ge 2$:
$|B_m(F_\beta; x) - x^\beta| \le \frac{3}{2} \beta (\beta - 1) \sigma(x)^2 /
m$. -/
theorem abs_bernsteinPosLinearMap_powerCdfUnitInterval_le_of_two_le {β : ℝ} (hβ2 : 2 ≤ β)
    {m : ℕ} (hm : 1 ≤ m) (x : unitInterval) :
    |bernsteinPosLinearMap m (powerCdfUnitInterval β (by linarith)) x - (x : ℝ) ^ β| ≤
      (3 / 2 : ℝ) * β * (β - 1) * unitInterval.jacobiWeight x ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbern := abs_bernsteinPosLinearMap_sub_le hm (powerCdfUnitInterval β (by linarith)) x
  have hmod := secondModulusOfContinuity_powerCdfUnitInterval_le hβ2
    (unitInterval.jacobiWeight x / Real.sqrt m)
  rw [div_pow, Real.sq_sqrt hm_pos.le] at hmod
  rw [powerCdfUnitInterval_apply] at hbern
  exact hbern.trans ((mul_le_mul_of_nonneg_left hmod (by norm_num)).trans_eq (by ring))

/-- Sufficient degree condition of `randlindArxiv.tex` line 596: for
$0 < \beta \le 2$, if $\frac{3}{2} |2^\beta - 2| (1 - x)^{\beta / 2} / m^{\beta / 2} \le
\sqrt{1 - x^\beta}\, l_\alpha / \sqrt{n}$, then condition `\label{ink0c2}` of Corollary 5.3 holds:
$|B_m(F_\beta; x) - x^\beta| \le \sqrt{x^\beta (1 - x^\beta)}\, l_\alpha / \sqrt{n}$. -/
theorem abs_bernsteinPosLinearMap_powerCdfUnitInterval_le_of_degree_cond {β : ℝ}
    (hβ : 0 < β) (hβ2 : β ≤ 2) {m n : ℕ} (hm : 1 ≤ m) (x : unitInterval) {α : ℝ}
    (h_cond :
      (3 / 2 : ℝ) * |(2 : ℝ) ^ β - 2| * (1 - (x : ℝ)) ^ (β / 2) / (m : ℝ) ^ (β / 2) ≤
        Real.sqrt (1 - (x : ℝ) ^ β) * intervalQuantile α / Real.sqrt n) :
    |bernsteinPosLinearMap m (powerCdfUnitInterval β hβ) x - (x : ℝ) ^ β| ≤
      Real.sqrt ((x : ℝ) ^ β * (1 - (x : ℝ) ^ β)) * intervalQuantile α / Real.sqrt n := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
  have hjac : unitInterval.jacobiWeight x ^ β = (x : ℝ) ^ (β / 2) * (1 - (x : ℝ)) ^ (β / 2) := by
    rw [unitInterval.jacobiWeight_def, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg hx0 hx1), show (1 / 2 : ℝ) * β = β / 2 by ring,
      Real.mul_rpow hx0 hx1]
  have hsqrt : Real.sqrt ((x : ℝ) ^ β * (1 - (x : ℝ) ^ β)) =
      (x : ℝ) ^ (β / 2) * Real.sqrt (1 - (x : ℝ) ^ β) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hx0 β), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0, show β * (1 / 2 : ℝ) = β / 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left h_cond (Real.rpow_nonneg hx0 (β / 2))
  refine (abs_bernsteinPosLinearMap_powerCdfUnitInterval_le hβ hβ2 hm x).trans ?_
  rw [hjac, hsqrt]
  linarith [show (x : ℝ) ^ (β / 2) *
      ((3 / 2 : ℝ) * |(2 : ℝ) ^ β - 2| * (1 - (x : ℝ)) ^ (β / 2) / (m : ℝ) ^ (β / 2)) =
    (3 / 2 : ℝ) * |(2 : ℝ) ^ β - 2| * ((x : ℝ) ^ (β / 2) * (1 - (x : ℝ)) ^ (β / 2)) /
      (m : ℝ) ^ (β / 2) by ring,
    show (x : ℝ) ^ (β / 2) * (Real.sqrt (1 - (x : ℝ) ^ β) * intervalQuantile α / Real.sqrt n) =
      (x : ℝ) ^ (β / 2) * Real.sqrt (1 - (x : ℝ) ^ β) * intervalQuantile α / Real.sqrt n by ring]

/-- **Repaired equation `\label{thkab}`** (`randlindArxiv.tex`, line 626, $1 < \beta \le 2$):
for $m > 1$,
$|B_{m, 1}(\rho_\beta; x) - \rho_\beta(x)| \le \frac{2 \beta}{m^{\beta - 1}} +
\frac{3}{2} \beta (2 - 2^{\beta - 1}) \frac{\sigma(x)^{\beta - 1}}{m^{(\beta - 1) / 2}}$
(restoring the homogeneity factor $\beta$ on $\omega_2(\rho_\beta; \cdot) = \beta\,
\omega_2(F_{\beta - 1}; \cdot)$). -/
theorem abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two {β : ℝ}
    (hβ1 : 1 < β) (hβ2 : β ≤ 2) {m : ℕ} (hm : 1 < m) (x : unitInterval) :
    |unitInterval.bernsteinKantorovichMap m 1 hm (powerDensityUnitInterval β hβ1.le) x -
        powerDensityUnitInterval β hβ1.le x| ≤
      2 * β / (m : ℝ) ^ (β - 1) +
        (3 / 2 : ℝ) * β * (2 - (2 : ℝ) ^ (β - 1)) * unitInterval.jacobiWeight x ^ (β - 1) /
          (m : ℝ) ^ ((β - 1) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hm : (2 : ℝ) ≤ m)
  have hstep_nn : 0 ≤ unitInterval.jacobiWeight x / Real.sqrt m :=
    div_nonneg (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m)
  have hkbo := abs_bernsteinKantorovichMap_sub_le hm (powerDensityUnitInterval β hβ1.le) x
  rw [Nat.cast_one, mul_one,
    modulusOfContinuity_powerDensityUnitInterval_eq hβ1 hβ2 (by positivity) h1m_le,
    secondModulusOfContinuity_powerDensityUnitInterval_eq hβ1 (by linarith)
      hstep_nn (jacobiWeight_div_sqrt_le_half hm.le x),
    one_div, Real.inv_rpow hm_pos.le,
    Real.div_rpow (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
    show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring] at hkbo
  have h2_le : (2 : ℝ) ^ (β - 1) ≤ 2 := by
    calc (2 : ℝ) ^ (β - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [abs_of_nonpos (by linarith : (2 : ℝ) ^ (β - 1) - 2 ≤ 0)] at hkbo
  exact hkbo.trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Counterexample to the omitted homogeneity factor $\beta$ in the second step of display
`\label{thkab}` (`randlindArxiv.tex`, line 626): for every $1 < \beta < 2$, $m \ge 2$, and
$x \in (0, 1)$, $2 \omega(\rho_\beta; 1 / m) + \frac{3}{2} \omega_2(\rho_\beta; \sigma(x) /
\sqrt{m})$ strictly exceeds $\frac{2 \beta}{m^{\beta - 1}} + \frac{3}{2} (2 - 2^{\beta - 1})
\frac{\sigma(x)^{\beta - 1}}{m^{(\beta - 1) / 2}}$. -/
theorem gt_modulus_sum_powerDensityUnitInterval_without_beta {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    {m : ℕ} (hm : 1 < m) {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    2 * β / (m : ℝ) ^ (β - 1) +
      (3 / 2 : ℝ) * (2 - (2 : ℝ) ^ (β - 1)) * unitInterval.jacobiWeight x ^ (β - 1) /
        (m : ℝ) ^ ((β - 1) / 2) <
    2 * Metric.modulusOfContinuity (powerDensityUnitInterval β hβ1.le) (1 / (m : ℝ)) +
      (3 / 2 : ℝ) * (powerDensityUnitInterval β hβ1.le).secondModulusOfContinuity
        (unitInterval.jacobiWeight x / Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hm : (2 : ℝ) ≤ m)
  have hjac_pos : 0 < unitInterval.jacobiWeight x := by
    rw [unitInterval.jacobiWeight_def]
    exact Real.sqrt_pos.mpr (mul_pos hx0 (sub_pos.mpr hx1))
  have hstep_nn : 0 ≤ unitInterval.jacobiWeight x / Real.sqrt m :=
    div_nonneg hjac_pos.le (Real.sqrt_nonneg m)
  rw [modulusOfContinuity_powerDensityUnitInterval_eq hβ1 hβ2.le (by positivity) h1m_le,
    secondModulusOfContinuity_powerDensityUnitInterval_eq hβ1 (by linarith)
      hstep_nn (jacobiWeight_div_sqrt_le_half hm.le x),
    one_div, Real.inv_rpow hm_pos.le,
    Real.div_rpow hjac_pos.le (Real.sqrt_nonneg m),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
    show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring]
  have h2_lt : (2 : ℝ) ^ (β - 1) < 2 := by
    calc (2 : ℝ) ^ (β - 1) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hsub_pos : 0 < 2 - (2 : ℝ) ^ (β - 1) := sub_pos.mpr h2_lt
  rw [abs_of_neg (by linarith : (2 : ℝ) ^ (β - 1) - 2 < 0)]
  set T : ℝ := (3 / 2 : ℝ) * (2 - (2 : ℝ) ^ (β - 1)) * unitInterval.jacobiWeight x ^ (β - 1) /
    (m : ℝ) ^ ((β - 1) / 2)
  have hT_pos : 0 < T := by
    dsimp [T]
    exact div_pos (mul_pos (mul_pos (by norm_num) hsub_pos) (Real.rpow_pos_of_pos hjac_pos _))
      (Real.rpow_pos_of_pos hm_pos _)
  have hrew1 : 2 * (β * ((m : ℝ) ^ (β - 1))⁻¹) = 2 * β / (m : ℝ) ^ (β - 1) := by
    rw [div_eq_mul_inv]; ring
  have hrew2 : (3 / 2 : ℝ) * (β * -((2 : ℝ) ^ (β - 1) - 2) *
      (unitInterval.jacobiWeight x ^ (β - 1) / (m : ℝ) ^ ((β - 1) / 2))) = β * T := by
    dsimp [T]; ring
  rw [hrew1, hrew2]
  nlinarith

/-- Explicit Bernstein–Kantorovich density error bound in the intermediate regime
$2 \le \beta \le 3$: for $m > 1$,
$|B_{m, 1}(\rho_\beta; x) - \rho_\beta(x)| \le \frac{2 \beta (\beta - 1)}{m} +
\frac{3}{2} \beta (2^{\beta - 1} - 2) \frac{\sigma(x)^{\beta - 1}}{m^{(\beta - 1) / 2}}$. -/
theorem abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_three {β : ℝ}
    (hβ2 : 2 ≤ β) (hβ3 : β ≤ 3) {m : ℕ} (hm : 1 < m) (x : unitInterval) :
    |unitInterval.bernsteinKantorovichMap m 1 hm
          (powerDensityUnitInterval β (by linarith)) x -
        powerDensityUnitInterval β (by linarith) x| ≤
      2 * β * (β - 1) / (m : ℝ) +
        (3 / 2 : ℝ) * β * ((2 : ℝ) ^ (β - 1) - 2) * unitInterval.jacobiWeight x ^ (β - 1) /
          (m : ℝ) ^ ((β - 1) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hstep_nn : 0 ≤ unitInterval.jacobiWeight x / Real.sqrt m :=
    div_nonneg (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m)
  have hkbo := abs_bernsteinKantorovichMap_sub_le hm
    (powerDensityUnitInterval β (by linarith)) x
  rw [Nat.cast_one, mul_one,
    secondModulusOfContinuity_powerDensityUnitInterval_eq (by linarith) hβ3
      hstep_nn (jacobiWeight_div_sqrt_le_half hm.le x),
    Real.div_rpow (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
    show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring] at hkbo
  have hmod1 := modulusOfContinuity_powerDensityUnitInterval_le hβ2
    (by positivity : 0 ≤ 1 / (m : ℝ))
  have h2_ge : 2 ≤ (2 : ℝ) ^ (β - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (β - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ (β - 1) - 2)] at hkbo
  linarith [show 2 * (β * (β - 1) * (1 / (m : ℝ))) = 2 * β * (β - 1) / (m : ℝ) by ring,
    show (3 / 2 : ℝ) * (β * ((2 : ℝ) ^ (β - 1) - 2) *
        (unitInterval.jacobiWeight x ^ (β - 1) / (m : ℝ) ^ ((β - 1) / 2))) =
      (3 / 2 : ℝ) * β * ((2 : ℝ) ^ (β - 1) - 2) * unitInterval.jacobiWeight x ^ (β - 1) /
        (m : ℝ) ^ ((β - 1) / 2) by ring]

/-- Explicit Bernstein–Kantorovich density error bound in the smooth regime $\beta \ge 3$: for
$m > 1$,
$|B_{m, 1}(\rho_\beta; x) - \rho_\beta(x)| \le
\bigl(2 \beta (\beta - 1) + \frac{3}{2} \beta (\beta - 1) (\beta - 2) \sigma(x)^2\bigr) / m$. -/
theorem abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_three_le {β : ℝ}
    (hβ3 : 3 ≤ β) {m : ℕ} (hm : 1 < m) (x : unitInterval) :
    |unitInterval.bernsteinKantorovichMap m 1 hm
          (powerDensityUnitInterval β (by linarith)) x -
        powerDensityUnitInterval β (by linarith) x| ≤
      (2 * β * (β - 1) +
        (3 / 2 : ℝ) * β * (β - 1) * (β - 2) * unitInterval.jacobiWeight x ^ 2) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkbo := abs_bernsteinKantorovichMap_sub_le hm
    (powerDensityUnitInterval β (by linarith)) x
  rw [Nat.cast_one, mul_one] at hkbo
  have hmod1 := modulusOfContinuity_powerDensityUnitInterval_le (by linarith : 2 ≤ β)
    (by positivity : 0 ≤ 1 / (m : ℝ))
  have hmod2 := secondModulusOfContinuity_powerDensityUnitInterval_le hβ3
    (unitInterval.jacobiWeight x / Real.sqrt m)
  rw [div_pow, Real.sq_sqrt hm_pos.le] at hmod2
  linarith [show 2 * (β * (β - 1) * (1 / (m : ℝ))) +
      (3 / 2 : ℝ) * (β * (β - 1) * (β - 2) * (unitInterval.jacobiWeight x ^ 2 / (m : ℝ))) =
    (2 * β * (β - 1) +
      (3 / 2 : ℝ) * β * (β - 1) * (β - 2) * unitInterval.jacobiWeight x ^ 2) / (m : ℝ) by ring]

/-- Explicit upper bound on `derivIntervalMinDegree 1` for $\rho_\beta$ ($1 < \beta \le 2$). -/
theorem derivIntervalMinDegree_one_powerDensityUnitInterval_le_of_le_two {β : ℝ}
    (hβ1 : 1 < β) (hβ2 : β ≤ 2) {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n)
    (x : unitInterval) (hρ : 0 < powerDensityUnitInterval β hβ1.le x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_suff :
      2 * β / (m : ℝ) ^ (β - 1) +
        (3 / 2 : ℝ) * β * (2 - (2 : ℝ) ^ (β - 1)) * unitInterval.jacobiWeight x ^ (β - 1) /
          (m : ℝ) ^ ((β - 1) / 2) ≤
      min (powerDensityUnitInterval β hβ1.le x / intervalQuantile α ^ 2)
        (intervalQuantile α *
          Real.sqrt ((m : ℝ) * powerDensityUnitInterval β hβ1.le x / n))) :
    derivIntervalMinDegree 1 le_rfl (powerDensityUnitInterval β hβ1.le)
      (powerDensityUnitInterval β hβ1.le) x hρ α hα0 hα n hn ≤ m := by
  have hmin := (abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two
    hβ1 hβ2 hm x).trans h_suff
  have hsqrt_eq : Real.sqrt ((m : ℝ) * powerDensityUnitInterval β hβ1.le x / n) =
      Real.sqrt (powerDensityUnitInterval β hβ1.le x / n) * derivIntervalScale 1 m := by
    rw [derivIntervalScale_one, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg m), mul_comm]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine derivIntervalMinDegree_le le_rfl hm _ _ x hρ hα0 hα hn ?_ ?_
  · rw [derivVarianceOperator_one]; exact (le_min_iff.mp hmin).1
  · rw [Nat.descFactorial_one, pow_one, div_self hm_ne, one_mul, mul_assoc, ← hsqrt_eq]
    exact (le_min_iff.mp hmin).2

/-! ### Intended-Domain Joint Non-Vacuity Witnesses (Figures 2–3) -/

private lemma intervalQuantile_one_twentieth_sq_le_thirteen :
    intervalQuantile (1 / 20) ^ 2 ≤ 13 := by
  have h40_lt : (40 : ℝ) < Real.exp 4 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (27 / 10 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (40 : ℝ) < (27 / 10 : ℝ) ^ 4 by norm_num]
  have hlog40 : Real.log 40 ≤ 4 := by
    have h := Real.log_le_log (by norm_num) h40_lt.le
    rwa [Real.log_exp] at h
  have harg : 2 * Real.exp (1 / 3) / (1 / 20 : ℝ) = 40 * Real.exp (1 / 3) := by ring
  have hge1 : 1 ≤ 40 * Real.exp (1 / 3) := by
    nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [intervalQuantile_def, harg, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hge1)),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith

private lemma pow_four_rpow_div_four {a : ℝ} (ha : 0 ≤ a) (k : ℝ) :
    (a ^ 4) ^ (k / 4) = a ^ k := by
  rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]
  congr 1; ring

private lemma seven_tenths_le_half_rpow_half : (7 / 10 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

private lemma jacobiWeight_half :
    unitInterval.jacobiWeight ⟨1 / 2, by norm_num⟩ = 1 / 2 := by
  rw [unitInterval.jacobiWeight_def,
    show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma iid_powerMeasure_sample {n : ℕ} (β : ℝ) :
    iIndepFun (fun (r : Fin n) (ω : Fin n → ℝ) ↦ ω r)
      (Measure.pi fun _ : Fin n ↦ powerMeasure β) ∧
    (∀ r : Fin n, Measurable (fun ω : Fin n → ℝ ↦ ω r)) ∧
    (∀ r : Fin n,
      (Measure.pi fun _ : Fin n ↦ powerMeasure β).map (fun ω : Fin n → ℝ ↦ ω r) =
        powerMeasure β) :=
  ⟨ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable,
    fun r ↦ measurable_pi_apply r,
    fun r ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ powerMeasure β) r).map_eq⟩

private lemma density_confidence_witness_of_degree_bound {β : ℝ} (hβ1 : 1 ≤ β)
    {m₀ n : ℕ} (hm₀ : 1 < m₀) [Nonempty (Fin n)]
    (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf (powerMeasure β)) unitInterval)
    (x : unitInterval)
    (hρ : 0 < iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x)
    (hα0 : (0 : ℝ) < 1 / 20) (hα : (1 / 20 : ℝ) < 2 * Real.exp (1 / 3))
    (h_approx :
      |unitInterval.bernsteinKantorovichMap m₀ 1 hm₀ (powerDensityUnitInterval β hβ1) x -
          powerDensityUnitInterval β hβ1 x| ≤
        min (powerDensityUnitInterval β hβ1 x / 13)
          (Real.sqrt ((m₀ : ℝ) * powerDensityUnitInterval β hβ1 x / n)))
    (h_sample₀ : (m₀ : ℝ) / n ≤ powerDensityUnitInterval β hβ1 x / 13) :
    let P := Measure.pi fun _ : Fin n ↦ powerMeasure β
    let m := derivIntervalMinDegree 1 le_rfl
      (iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1)
      (iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1)
      x hρ (1 / 20) hα0 hα (Fintype.card (Fin n)) Fintype.card_pos
    m ≤ m₀ ∧
      P.real {ω : Fin n → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt ((m : ℝ) *
            iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x /
              (Fintype.card (Fin n) : ℝ)) ≤
        |empiricalBernsteinDeriv m 1 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x|} ≤ 1 / 20 := by
  intro P m
  have hρ_eq := iteratedDerivUnitInterval_one_cdf_powerMeasure hβ1 hF1
  have hρx_pos : 0 < powerDensityUnitInterval β hβ1 x := hρ_eq ▸ hρ
  have hl_ge1 : 1 ≤ intervalQuantile (1 / 20) :=
    one_le_intervalQuantile hα0 (by norm_num)
  have hl_sq_le : intervalQuantile (1 / 20) ^ 2 ≤ 13 :=
    intervalQuantile_one_twentieth_sq_le_thirteen
  have hl_sq_pos : 0 < intervalQuantile (1 / 20) ^ 2 :=
    pow_pos (intervalQuantile_pos hα0 hα) 2
  have hdiv_ge : powerDensityUnitInterval β hβ1 x / 13 ≤
      powerDensityUnitInterval β hβ1 x / intervalQuantile (1 / 20) ^ 2 :=
    div_le_div_of_nonneg_left hρx_pos.le hl_sq_pos hl_sq_le
  have hsqrt_ge : Real.sqrt ((m₀ : ℝ) * powerDensityUnitInterval β hβ1 x / n) ≤
      intervalQuantile (1 / 20) * Real.sqrt ((m₀ : ℝ) * powerDensityUnitInterval β hβ1 x / n) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hl_ge1
  have hm_le : m ≤ m₀ := by
    have hsqrt_eq : Real.sqrt ((m₀ : ℝ) *
        iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x /
          (Fintype.card (Fin n) : ℝ)) =
        Real.sqrt (iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x /
          (Fintype.card (Fin n) : ℝ)) * derivIntervalScale 1 m₀ := by
      rw [derivIntervalScale_one, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg m₀), mul_comm]
    have hm₀_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine derivIntervalMinDegree_le le_rfl hm₀ _ _ x hρ hα0 hα Fintype.card_pos ?_ ?_
    · rw [derivVarianceOperator_one, hρ_eq]
      exact (le_min_iff.mp h_approx).1.trans hdiv_ge
    · rw [Nat.descFactorial_one, pow_one, div_self hm₀_ne, one_mul, mul_assoc, ← hsqrt_eq,
        Fintype.card_fin, hρ_eq]
      exact (le_min_iff.mp h_approx).2.trans hsqrt_ge
  refine ⟨hm_le, ?_⟩
  obtain ⟨h_indep, h_meas, h_law⟩ := iid_powerMeasure_sample (n := n) β
  have h_sample : (m : ℝ) / (Fintype.card (Fin n) : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf (powerMeasure β)) hF1 x /
        intervalQuantile (1 / 20) ^ 2 := by
    rw [Fintype.card_fin, hρ_eq]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) (Nat.cast_nonneg n)).trans
      (h_sample₀.trans hdiv_ge)
  exact measureReal_empiricalBernsteinDeriv_one_confidence_interval hF1 h_indep h_meas
    h_law x hρ hα0 hα h_sample

/-- **Joint non-vacuity witness at $\beta = 3 / 2$** (Figure 2(a), non-$C^2$ distribution
$F_{3 / 2} \in C^1([0, 1]) \setminus C^2([0, 1])$): on the product probability space of
$n = 2 \cdot 10^9$ i.i.d. draws from $Q_{3 / 2}$ at $x = 1 / 2$ and $\alpha = 1 / 20$, all
hypotheses of Corollary 6.3 hold simultaneously with `derivIntervalMinDegree 1 ≤ 100^4`. -/
theorem nonvacuity_powerMeasure_three_halves :
    let Q := powerMeasure (3 / 2)
    let hF1 := contDiffOn_one_cdf_powerMeasure (β := 3 / 2) (by norm_num)
    let x : unitInterval := ⟨1 / 2, by norm_num⟩
    let hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x := by
      rw [iteratedDerivUnitInterval_one_cdf_powerMeasure (by norm_num) hF1,
        powerDensityUnitInterval_apply]
      norm_num
      linarith [seven_tenths_le_half_rpow_half]
    let hα : (1 / 20 : ℝ) < 2 * Real.exp (1 / 3) := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    let P := Measure.pi fun _ : Fin 2000000000 ↦ Q
    let m := derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
      (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ (1 / 20) (by norm_num)
      hα (Fintype.card (Fin 2000000000)) Fintype.card_pos
    IsProbabilityMeasure Q ∧ Q unitInterval = 1 ∧
      ¬ ContDiffOn ℝ (2 : ℕ) (cdf Q) unitInterval ∧
      cdf Q x ∈ Set.Ioo (0 : ℝ) 1 ∧ m ≤ 100 ^ 4 ∧
      P.real {ω : Fin 2000000000 → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
            (Fintype.card (Fin 2000000000) : ℝ)) ≤
        |empiricalBernsteinDeriv m 1 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ 1 / 20 := by
  intro Q hF1 x hρ hα P m
  have hcdf_mem : cdf Q x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [cdf_powerMeasure_of_mem_Icc (by norm_num) x.2]
    exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩
  have hρ_ge : (1 : ℝ) ≤ powerDensityUnitInterval (3 / 2) (by norm_num) x := by
    rw [powerDensityUnitInterval_apply, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    dsimp [x]
    linarith [seven_tenths_le_half_rpow_half]
  let m₀ : ℕ := 100 ^ 4
  have hm₀ : 1 < m₀ := by norm_num [m₀]
  have hm₀_rpow14 : (m₀ : ℝ) ^ (1 / 4 : ℝ) = 100 := by
    rw [show (m₀ : ℝ) = (100 : ℝ) ^ 4 by norm_num [m₀],
      pow_four_rpow_div_four (by norm_num) 1, Real.rpow_one]
  have hm₀_rpow12 : (m₀ : ℝ) ^ (1 / 2 : ℝ) = 10000 := by
    rw [show (m₀ : ℝ) = (100 : ℝ) ^ 4 by norm_num [m₀],
      show (1 / 2 : ℝ) = 2 / 4 by norm_num, pow_four_rpow_div_four (by norm_num) 2]
    norm_num
  have h_err :
      |unitInterval.bernsteinKantorovichMap m₀ 1 hm₀
          (powerDensityUnitInterval (3 / 2) (by norm_num)) x -
        powerDensityUnitInterval (3 / 2) (by norm_num) x| ≤
      min (powerDensityUnitInterval (3 / 2) (by norm_num) x / 13)
        (Real.sqrt ((m₀ : ℝ) * powerDensityUnitInterval (3 / 2) (by norm_num) x /
          (2000000000 : ℕ))) := by
    have hb := abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two
      (β := 3 / 2) (by norm_num) (by norm_num) hm₀ x
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, jacobiWeight_half,
      hm₀_rpow12, hm₀_rpow14] at hb
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg zero_le_two _
    have h12_le : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hb_num : |unitInterval.bernsteinKantorovichMap m₀ 1 hm₀
        (powerDensityUnitInterval (3 / 2) (by norm_num)) x -
        powerDensityUnitInterval (3 / 2) (by norm_num) x| ≤ 1 / 20 := by
      have hprod : (2 - (2 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        have h2_sub_nn : 0 ≤ 2 - (2 : ℝ) ^ (1 / 2 : ℝ) := by
          have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          linarith [Real.rpow_one (2 : ℝ)]
        nlinarith
      nlinarith
    refine hb_num.trans (le_min (by linarith) ?_)
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hdiv : (1 / 20 : ℝ) ≤
        (m₀ : ℝ) * powerDensityUnitInterval (3 / 2) (by norm_num) x / (2000000000 : ℕ) := by
      dsimp [m₀]; linarith
    linarith [show (1 / 20 : ℝ) ^ 2 ≤ 1 / 20 by norm_num]
  obtain ⟨hm_le, hcov⟩ := density_confidence_witness_of_degree_bound (β := 3 / 2) (by norm_num)
    (m₀ := m₀) (n := 2000000000) hm₀ hF1 x hρ (by norm_num) hα h_err
    (by dsimp [m₀]; linarith)
  exact ⟨inferInstance, powerMeasure_unitInterval (by norm_num),
    not_contDiffOn_two_cdf_powerMeasure_three_halves, hcdf_mem, hm_le, hcov⟩

/-- **Joint non-vacuity witness at $\beta = 2$ for both $k = 1$ and $k = 2$** (Figure 2(b),
quadratic CDF $F_2(t) = t^2 \in C^2([0, 1])$): on the product probability space of $n = 2000$
i.i.d. draws from $Q_2$ at $x = 1 / 2$ and $\alpha = 1 / 20$, all hypotheses of Corollary 6.3
($k = 1$) AND Theorem 6.2 at order $k = 2$ hold simultaneously. -/
theorem nonvacuity_powerMeasure_two_orders_one_and_two :
    let Q := powerMeasure 2
    let hF1 := contDiffOn_one_cdf_powerMeasure (β := 2) (by norm_num)
    let hF2 := contDiffOn_two_cdf_powerMeasure (β := 2) le_rfl
    let x : unitInterval := ⟨1 / 2, by norm_num⟩
    let hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x := by
      rw [iteratedDerivUnitInterval_one_cdf_powerMeasure (by norm_num) hF1,
        powerDensityUnitInterval_apply]; norm_num
    let hρ2 : 0 < iteratedDerivUnitInterval 1 (cdf Q)
        (hF2.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))) x := hρ
    let hα : (1 / 20 : ℝ) < 2 * Real.exp (1 / 3) := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    let P := Measure.pi fun _ : Fin 2000 ↦ Q
    let m1 := derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
      (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ (1 / 20) (by norm_num)
      hα (Fintype.card (Fin 2000)) Fintype.card_pos
    let m2 := derivIntervalMinDegree 2 (by norm_num)
      (iteratedDerivUnitInterval 1 (cdf Q)
        (hF2.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))))
      (iteratedDerivUnitInterval 2 (cdf Q) hF2) x hρ2 (1 / 20) (by norm_num)
      hα (Fintype.card (Fin 2000)) Fintype.card_pos
    IsProbabilityMeasure Q ∧ Q unitInterval = 1 ∧ cdf Q x = 1 / 4 ∧
      m1 ≤ 100 ∧ m2 ≤ 200 ∧
      P.real {ω : Fin 2000 → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt ((m1 : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
            (Fintype.card (Fin 2000) : ℝ)) ≤
        |empiricalBernsteinDeriv m1 1 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ 1 / 20 ∧
      P.real {ω : Fin 2000 → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q)
            (hF2.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))) x /
              (Fintype.card (Fin 2000) : ℝ)) * derivIntervalScale 2 m2 ≤
        |empiricalBernsteinDeriv m2 2 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 2 (cdf Q) hF2 x|} ≤ 1 / 20 := by
  intro Q hF1 hF2 x hρ hρ2 hα P m1 m2
  have hcdf_val : cdf Q x = 1 / 4 := by
    rw [cdf_powerMeasure_of_mem_Icc zero_lt_two x.2]; dsimp [x]; norm_num
  have hρ_val : powerDensityUnitInterval 2 (by norm_num) x = 1 := by
    rw [powerDensityUnitInterval_apply]; dsimp [x]; norm_num
  have h_err1 :
      |unitInterval.bernsteinKantorovichMap 100 1 (by norm_num)
          (powerDensityUnitInterval 2 (by norm_num)) x -
        powerDensityUnitInterval 2 (by norm_num) x| ≤
      min (powerDensityUnitInterval 2 (by norm_num) x / 13)
        (Real.sqrt ((100 : ℕ) * powerDensityUnitInterval 2 (by norm_num) x / (2000 : ℕ))) := by
    have hb := abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_two
      (β := 2) one_lt_two le_rfl (m := 100) (by norm_num) x
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, sub_self,
      mul_zero, zero_mul, zero_div, add_zero] at hb
    refine hb.trans (le_min (by rw [hρ_val]; norm_num) ?_)
    rw [hρ_val, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨hm1_le, hcov1⟩ := density_confidence_witness_of_degree_bound (β := 2) (by norm_num)
    (m₀ := 100) (n := 2000) (by norm_num) hF1 x hρ (by norm_num) hα h_err1
    (by rw [hρ_val]; norm_num)
  have hF2_eq := iteratedDerivUnitInterval_two_cdf_powerMeasure_two hF2
  have hρ_eq : iteratedDerivUnitInterval 1 (cdf Q)
      (hF2.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))) =
      powerDensityUnitInterval 2 (by norm_num) :=
    iteratedDerivUnitInterval_one_cdf_powerMeasure (by norm_num) _
  have hm2_le : m2 ≤ 200 := by
    refine derivIntervalMinDegree_le (by norm_num : 1 ≤ 2) (by norm_num : 2 < 200)
      _ _ x hρ2 (by norm_num) hα Fintype.card_pos ?_ ?_
    · rw [hρ_eq]
      have hv := abs_derivVarianceOperator_sub_le (m := 200) (k := 2) (by norm_num) (by norm_num)
        (powerDensityUnitInterval 2 (by norm_num)) x
      rw [modulusOfContinuity_powerDensityUnitInterval_eq one_lt_two le_rfl
          (by norm_num) (by norm_num),
        secondModulusOfContinuity_powerDensityUnitInterval_eq one_lt_two (by norm_num)
          (div_nonneg (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg _))
          (jacobiWeight_div_sqrt_le_half (by norm_num) x)] at hv
      have hv_num : |derivVarianceOperator 200 2 (by norm_num) (by norm_num)
          (powerDensityUnitInterval 2 (by norm_num)) x -
          powerDensityUnitInterval 2 (by norm_num) x| ≤ 8 / 200 := by
        norm_num at hv ⊢; exact hv
      have hrhs : (8 / 200 : ℝ) ≤ 1 / intervalQuantile (1 / 20) ^ 2 := by
        have hpos : 0 < intervalQuantile (1 / 20) ^ 2 :=
          pow_pos (intervalQuantile_pos (by norm_num) hα) 2
        exact (by norm_num : (8 / 200 : ℝ) ≤ 1 / 13).trans
          (one_div_le_one_div_of_le hpos intervalQuantile_one_twentieth_sq_le_thirteen)
      exact hv_num.trans (by rwa [hρ_val])
    · rw [hF2_eq, hρ_eq, hρ_val, Fintype.card_fin, unitInterval.bernsteinKantorovichMap_const,
        ContinuousMap.const_apply]
      have hbias : |((Nat.descFactorial 200 2 : ℝ) / ((200 : ℕ) : ℝ) ^ 2) * 2 - 2| = 1 / 100 := by
        norm_num [Nat.descFactorial_succ]
      rw [hbias]
      have hl1 : 1 ≤ intervalQuantile (1 / 20) :=
        one_le_intervalQuantile (by norm_num) (by norm_num)
      have hscale : (3980 : ℝ) ≤ derivIntervalScale 2 200 := by
        rw [derivIntervalScale_def]
        have heq : ((Nat.descFactorial 200 2 : ℝ) / Real.sqrt (200 : ℕ)) *
            Real.sqrt (((2 * (2 - 1)).choose (2 - 1) : ℕ) : ℝ) = 3980 := by
          have hs200 : Real.sqrt (200 : ℝ) = 10 * Real.sqrt 2 := by
            rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
          have hs2_ne : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          norm_num [Nat.descFactorial_succ]
          rw [hs200]; field_simp; ring
        linarith
      have hsq : (1 / 50 : ℝ) ≤ Real.sqrt ((1 : ℝ) / (2000 : ℕ)) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hq_sq : (1 / 50 : ℝ) ≤
          intervalQuantile (1 / 20) * Real.sqrt ((1 : ℝ) / (2000 : ℕ)) := by nlinarith
      nlinarith
  obtain ⟨h_indep, h_meas, h_law⟩ := iid_powerMeasure_sample (n := 2000) 2
  have h_sample2 :
      (m2 : ℝ) / (Fintype.card (Fin 2000) : ℝ) ≤
        iteratedDerivUnitInterval 1 (cdf Q)
          (hF2.of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ))) x /
            (intervalQuantile (1 / 20) ^ 2 * (centralBinomMax 2 : ℝ) ^ 2) *
              ((2 * (2 - 1)).choose (2 - 1) : ℝ) := by
    rw [Fintype.card_fin, hρ_eq, hρ_val, centralBinomMax_two]
    have hm2_div : (m2 : ℝ) / (2000 : ℕ) ≤ 1 / 10 := by
      have : (m2 : ℝ) ≤ 200 := by exact_mod_cast hm2_le
      push_cast; linarith
    have hpos : 0 < intervalQuantile (1 / 20) ^ 2 :=
      pow_pos (intervalQuantile_pos (by norm_num) hα) 2
    have h13 : (1 / 13 : ℝ) ≤ 1 / intervalQuantile (1 / 20) ^ 2 :=
      one_div_le_one_div_of_le hpos intervalQuantile_one_twentieth_sq_le_thirteen
    have hch : (((2 * (2 - 1)).choose (2 - 1) : ℕ) : ℝ) = 2 := by norm_num
    rw [hch, Nat.cast_one, one_pow, mul_one]
    linarith
  have hcov2 := measureReal_empiricalBernsteinDeriv_confidence_interval (k := 2) (by norm_num)
    hF2 h_indep h_meas h_law x hρ2 (by norm_num) hα h_sample2
  exact ⟨inferInstance, powerMeasure_unitInterval zero_lt_two, hcdf_val, hm1_le, hm2_le, hcov1,
    hcov2⟩

/-- **Joint non-vacuity witness at $\beta = 5 / 2$** (Figure 3(a), non-$C^2$ density
$\rho_{5 / 2} \notin C^2([0, 1])$): on the product probability space of $n = 20 \cdot 16^4$
i.i.d. draws from $Q_{5 / 2}$ at $x = 1 / 2$ and $\alpha = 1 / 20$, all hypotheses of
Corollary 6.3 hold simultaneously with `derivIntervalMinDegree 1 ≤ 16^4`. -/
theorem nonvacuity_powerMeasure_five_halves :
    let Q := powerMeasure (5 / 2)
    let hF1 := contDiffOn_one_cdf_powerMeasure (β := 5 / 2) (by norm_num)
    let x : unitInterval := ⟨1 / 2, by norm_num⟩
    let hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x := by
      rw [iteratedDerivUnitInterval_one_cdf_powerMeasure (by norm_num) hF1,
        powerDensityUnitInterval_apply]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    let hα : (1 / 20 : ℝ) < 2 * Real.exp (1 / 3) := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    let P := Measure.pi fun _ : Fin 1310720 ↦ Q
    let m := derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
      (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ (1 / 20) (by norm_num)
      hα (Fintype.card (Fin 1310720)) Fintype.card_pos
    IsProbabilityMeasure Q ∧ Q unitInterval = 1 ∧
      ContDiffOn ℝ (2 : ℕ) (cdf Q) unitInterval ∧
      ¬ ContDiffOn ℝ (2 : ℕ) (fun t : ℝ ↦ (5 / 2 : ℝ) * t ^ (3 / 2 : ℝ)) unitInterval ∧
      m ≤ 16 ^ 4 ∧
      P.real {ω : Fin 1310720 → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
            (Fintype.card (Fin 1310720) : ℝ)) ≤
        |empiricalBernsteinDeriv m 1 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ 1 / 20 := by
  intro Q hF1 x hρ hα P m
  have hρ_ge : (7 / 8 : ℝ) ≤ powerDensityUnitInterval (5 / 2) (by norm_num) x := by
    rw [powerDensityUnitInterval_apply]
    dsimp [x]
    have hsplit : (1 / 2 : ℝ) ^ ((5 / 2 : ℝ) - 1) =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) - 1 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one]
    rw [hsplit]
    linarith [seven_tenths_le_half_rpow_half]
  let m₀ : ℕ := 16 ^ 4
  have hm₀ : 1 < m₀ := by norm_num [m₀]
  have hm₀_rpow34 : (m₀ : ℝ) ^ (3 / 4 : ℝ) = 4096 := by
    rw [show (m₀ : ℝ) = (16 : ℝ) ^ 4 by norm_num [m₀], pow_four_rpow_div_four (by norm_num) 3]
    norm_num
  have h_err :
      |unitInterval.bernsteinKantorovichMap m₀ 1 hm₀
          (powerDensityUnitInterval (5 / 2) (by norm_num)) x -
        powerDensityUnitInterval (5 / 2) (by norm_num) x| ≤
      min (powerDensityUnitInterval (5 / 2) (by norm_num) x / 13)
        (Real.sqrt ((m₀ : ℝ) * powerDensityUnitInterval (5 / 2) (by norm_num) x /
          (1310720 : ℕ))) := by
    have hb := abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_le_three
      (β := 5 / 2) (by norm_num) (by norm_num) hm₀ x
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num, jacobiWeight_half, hm₀_rpow34] at hb
    have hprod_le : ((2 : ℝ) ^ (3 / 2 : ℝ) - 2) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
      have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 := by
        rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
      have h2 : 0 ≤ 2 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      linarith
    have hb_num : |unitInterval.bernsteinKantorovichMap m₀ 1 hm₀
        (powerDensityUnitInterval (5 / 2) (by norm_num)) x -
        powerDensityUnitInterval (5 / 2) (by norm_num) x| ≤ 1 / 50 := by
      dsimp [m₀] at hb; nlinarith
    refine hb_num.trans (le_min (by linarith) ?_)
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hdiv : (7 / 160 : ℝ) ≤
        (m₀ : ℝ) * powerDensityUnitInterval (5 / 2) (by norm_num) x / (1310720 : ℕ) := by
      dsimp [m₀]; linarith
    linarith [show (1 / 50 : ℝ) ^ 2 ≤ 7 / 160 by norm_num]
  obtain ⟨hm_le, hcov⟩ := density_confidence_witness_of_degree_bound (β := 5 / 2) (by norm_num)
    (m₀ := m₀) (n := 1310720) hm₀ hF1 x hρ (by norm_num) hα h_err
    (by dsimp [m₀]; linarith)
  exact ⟨inferInstance, powerMeasure_unitInterval (by norm_num),
    contDiffOn_two_cdf_powerMeasure (by norm_num),
    not_contDiffOn_two_powerDensity_five_halves, hm_le, hcov⟩

/-- **Joint non-vacuity witness at $\beta = 3$** (Figure 3(b), smooth density
$\rho_3(t) = 3 t^2 \in C^2([0, 1])$): on the product probability space of $n = 8000$ i.i.d. draws
from $Q_3$ at $x = 1 / 2$ and $\alpha = 1 / 20$, all hypotheses of Corollary 6.3 hold
simultaneously with `derivIntervalMinDegree 1 ≤ 400`. -/
theorem nonvacuity_powerMeasure_three :
    let Q := powerMeasure 3
    let hF1 := contDiffOn_one_cdf_powerMeasure (β := 3) (by norm_num)
    let x : unitInterval := ⟨1 / 2, by norm_num⟩
    let hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x := by
      rw [iteratedDerivUnitInterval_one_cdf_powerMeasure (by norm_num) hF1,
        powerDensityUnitInterval_apply]; norm_num
    let hα : (1 / 20 : ℝ) < 2 * Real.exp (1 / 3) := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    let P := Measure.pi fun _ : Fin 8000 ↦ Q
    let m := derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
      (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ (1 / 20) (by norm_num)
      hα (Fintype.card (Fin 8000)) Fintype.card_pos
    IsProbabilityMeasure Q ∧ Q unitInterval = 1 ∧
      ContDiffOn ℝ (3 : ℕ) (cdf Q) unitInterval ∧ m ≤ 400 ∧
      P.real {ω : Fin 8000 → ℝ |
        (2 * intervalQuantile (1 / 20) + 1 / intervalQuantile (1 / 20)) *
          Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
            (Fintype.card (Fin 8000) : ℝ)) ≤
        |empiricalBernsteinDeriv m 1 (fun r ↦ ω r) x -
          iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ 1 / 20 := by
  intro Q hF1 x hρ hα P m
  have hρ_val : powerDensityUnitInterval 3 (by norm_num) x = 3 / 4 := by
    rw [powerDensityUnitInterval_apply]; dsimp [x]; norm_num
  have h_err :
      |unitInterval.bernsteinKantorovichMap 400 1 (by norm_num)
          (powerDensityUnitInterval 3 (by norm_num)) x -
        powerDensityUnitInterval 3 (by norm_num) x| ≤
      min (powerDensityUnitInterval 3 (by norm_num) x / 13)
        (Real.sqrt ((400 : ℕ) * powerDensityUnitInterval 3 (by norm_num) x / (8000 : ℕ))) := by
    have hb := abs_bernsteinKantorovichMap_one_powerDensityUnitInterval_le_of_three_le
      (β := 3) le_rfl (m := 400) (by norm_num) x
    rw [jacobiWeight_half] at hb
    have hb_num : |unitInterval.bernsteinKantorovichMap 400 1 (by norm_num)
        (powerDensityUnitInterval 3 (by norm_num)) x -
        powerDensityUnitInterval 3 (by norm_num) x| ≤ 57 / 1600 := by
      norm_num at hb ⊢; exact hb
    refine hb_num.trans (le_min (by rw [hρ_val]; norm_num) ?_)
    rw [hρ_val, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨hm_le, hcov⟩ := density_confidence_witness_of_degree_bound (β := 3) (by norm_num)
    (m₀ := 400) (n := 8000) (by norm_num) hF1 x hρ (by norm_num) hα h_err
    (by rw [hρ_val]; norm_num)
  exact ⟨inferInstance, powerMeasure_unitInterval (by norm_num),
    contDiffOn_cdf_powerMeasure (by norm_num) (by norm_num), hm_le, hcov⟩

end Papers.arxiv_2508_13931
