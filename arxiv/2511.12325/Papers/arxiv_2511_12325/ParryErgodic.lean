module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Cherkaoui, Indrakshi Dey,
   "Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks",
   arXiv:2511.12325, https://arxiv.org/abs/2511.12325. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2511_12325.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parry Invariant Measure and Ergodicity of `T_β` (`arXiv:2511.12325`, Theorem 2.3)

This module formalizes Theorem 2.3 (`main.tex:119-129`) of Cherkaoui and Dey (`arXiv:2511.12325`),
proving unconditionally under standard Lean axioms that for every `β > 1` (and in particular every
`β ∈ ℬ`):

1. The Parry density `h_β` defines a probability measure `μ_β = parryMeasure β` on `[0, 1)` that is
   boundedly equivalent to Lebesgue measure on `[0, 1)` and has an antitone density on `[0, 1)`.
2. The Perron–Frobenius operator satisfies `P_β h_β = h_β` on `[0, 1)`, and `T_β` preserves `μ_β`.
3. `T_β` is ergodic with respect to `μ_β` (via the Rényi–Parry cylinder expansion / Knopp lemma
   argument), both on `ℝ` (`parryMeasure β`) and on `SeedSpace = [0, 1)` (`parryMeasureOnX β`).
4. As a consequence of ergodicity and Poincaré recurrence, for every measurable set `C` with
   `μ_β(C) > 0`, `μ_β`-almost every seed `x₀` visits `C` infinitely often, so the conditional
   sampling times `τ_C(k)` (`main.tex:154-155`) are strictly increasing and hit `C` for every
   `k ≥ 1`.

## Main results

- `Papers.arxiv_2511_12325.parryMeasure_isProbabilityMeasure`: `μ_β` is a probability measure.
- `Papers.arxiv_2511_12325.perronFrobenius_parryDensity`: `P_β h_β = h_β` on `[0, 1)`.
- `Papers.arxiv_2511_12325.measurePreserving_betaTransform_parryMeasure`: `T_β` preserves `μ_β`.
- `Papers.arxiv_2511_12325.ergodic_betaTransform_parryMeasure`: `T_β` is ergodic w.r.t. `μ_β`.
- `Papers.arxiv_2511_12325.theorem_2_3_ergodic`: Theorem 2.3 (`main.tex:119-121`) on `ℝ`.
- `Papers.arxiv_2511_12325.theorem_2_3_ergodic_onX`: Theorem 2.3 on `SeedSpace = [0, 1)`.
- `Papers.arxiv_2511_12325.ae_frequently_mem_of_parryMeasure_pos`: a.e. infinite recurrence to
  positive-measure sets `C`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_12325

/-! ### Part 1: Convergence, bounds, monotonicity, and probability mass of the Parry density -/

theorem inv_lt_one_of_one_lt {β : ℝ} (hβ : 1 < β) : β⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ hβ

theorem summable_inv_pow {β : ℝ} (hβ : 1 < β) : Summable (fun n : ℕ ↦ (β⁻¹) ^ n) :=
  summable_geometric_of_lt_one (inv_nonneg.mpr (lt_trans zero_lt_one hβ).le)
    (inv_lt_one_of_one_lt hβ)

theorem summable_parryNormConst {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (β⁻¹) ^ n * (betaTransform β)^[n] 1) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_inv_pow hβ)
  · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (betaTransform_iterate_one_nonneg β n)
  · exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (betaTransform_iterate_one_le_one β n)

theorem one_le_parryNormConst {β : ℝ} (hβ : 1 < β) : 1 ≤ parryNormConst β := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [parryNormConst_eq_tsum]
  calc
    (1 : ℝ) = (β⁻¹) ^ 0 * (betaTransform β)^[0] 1 := by simp
    _ ≤ ∑' n : ℕ, (β⁻¹) ^ n * (betaTransform β)^[n] 1 :=
      (summable_parryNormConst hβ).le_tsum 0 fun n _ ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n) (betaTransform_iterate_one_nonneg β n)

theorem parryNormConst_pos {β : ℝ} (hβ : 1 < β) : 0 < parryNormConst β :=
  lt_of_lt_of_le zero_lt_one (one_le_parryNormConst hβ)

theorem parryNormConst_le {β : ℝ} (hβ : 1 < β) : parryNormConst β ≤ (1 - β⁻¹)⁻¹ := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [parryNormConst_eq_tsum, ← tsum_geometric_of_lt_one (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt hβ)]
  exact (summable_parryNormConst hβ).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (betaTransform_iterate_one_le_one β n))
    (summable_inv_pow hβ)

theorem summable_parryUnnormDensity {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Summable (fun n : ℕ ↦
      (β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_inv_pow hβ)
  · refine mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n) ?_
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · refine mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n) ?_
    by_cases hx : x ∈ Ico (0 : ℝ) ((betaTransform β)^[n] 1)
    · simp [hx]
    · simp [hx]

theorem parryUnnormDensity_nonneg {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    0 ≤ parryUnnormDensity β x := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [parryUnnormDensity_eq_tsum]
  exact tsum_nonneg fun n ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

theorem one_le_parryUnnormDensity {β x : ℝ} (hβ : 1 < β) (hx : x ∈ seedSpace) :
    1 ≤ parryUnnormDensity β x := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [parryUnnormDensity_eq_tsum]
  have hx' : x ∈ Ico (0 : ℝ) 1 := mem_seedSpace.mp hx
  calc
    (1 : ℝ) = (β⁻¹) ^ 0 *
        (Ico (0 : ℝ) ((betaTransform β)^[0] 1)).indicator (fun _ ↦ (1 : ℝ)) x := by simp [hx']
    _ ≤ ∑' n : ℕ, (β⁻¹) ^ n *
        (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x :=
      (summable_parryUnnormDensity hβ x).le_tsum 0 fun n _ ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

theorem parryUnnormDensity_le {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    parryUnnormDensity β x ≤ (1 - β⁻¹)⁻¹ := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [parryUnnormDensity_eq_tsum, ← tsum_geometric_of_lt_one (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt hβ)]
  refine (summable_parryUnnormDensity hβ x).tsum_le_tsum (fun n ↦ ?_) (summable_inv_pow hβ)
  refine mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n) ?_
  by_cases hx : x ∈ Ico (0 : ℝ) ((betaTransform β)^[n] 1)
  · simp [hx]
  · simp [hx]

theorem parryUnnormDensity_antitoneOn {β : ℝ} (hβ : 1 < β) :
    AntitoneOn (parryUnnormDensity β) seedSpace := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  intro x hx y hy hxy
  rw [parryUnnormDensity_eq_tsum, parryUnnormDensity_eq_tsum]
  refine (summable_parryUnnormDensity hβ y).tsum_le_tsum (fun n ↦ ?_)
    (summable_parryUnnormDensity hβ x)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
  by_cases hy_mem : y ∈ Ico (0 : ℝ) ((betaTransform β)^[n] 1)
  · have hx_mem : x ∈ Ico (0 : ℝ) ((betaTransform β)^[n] 1) :=
      ⟨(mem_seedSpace.mp hx).1, lt_of_le_of_lt hxy hy_mem.2⟩
    simp [hx_mem, hy_mem]
  · rw [Set.indicator_of_notMem hy_mem]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem parryDensity_nonneg {β : ℝ} (hβ : 1 < β) (x : ℝ) : 0 ≤ parryDensity β x := by
  rw [parryDensity_eq_inv_mul]
  exact mul_nonneg (inv_nonneg.mpr (parryNormConst_pos hβ).le) (parryUnnormDensity_nonneg hβ x)

theorem parryDensity_ge_inv_normConst {β x : ℝ} (hβ : 1 < β) (hx : x ∈ seedSpace) :
    (parryNormConst β)⁻¹ ≤ parryDensity β x := by
  rw [parryDensity_eq_inv_mul]
  exact le_mul_of_one_le_right (inv_nonneg.mpr (parryNormConst_pos hβ).le)
    (one_le_parryUnnormDensity hβ hx)

theorem parryDensity_le {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    parryDensity β x ≤ (parryNormConst β)⁻¹ * (1 - β⁻¹)⁻¹ := by
  rw [parryDensity_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (parryUnnormDensity_le hβ x)
    (inv_nonneg.mpr (parryNormConst_pos hβ).le)

theorem parryDensity_antitoneOn {β : ℝ} (hβ : 1 < β) :
    AntitoneOn (parryDensity β) seedSpace := by
  intro x hx y hy hxy
  rw [parryDensity_eq_inv_mul, parryDensity_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (parryUnnormDensity_antitoneOn hβ hx hy hxy)
    (inv_nonneg.mpr (parryNormConst_pos hβ).le)

@[fun_prop]
theorem measurable_parryUnnormDensity (β : ℝ) : Measurable (parryUnnormDensity β) := by
  have heq : parryUnnormDensity β = fun x ↦
      ∑' n : ℕ, (β⁻¹) ^ n *
        (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; exact parryUnnormDensity_eq_tsum β x
  rw [heq]
  exact Measurable.tsum fun n ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ico)

@[fun_prop]
theorem measurable_parryDensity (β : ℝ) : Measurable (parryDensity β) := by
  have heq : parryDensity β = fun x ↦ (parryNormConst β)⁻¹ * parryUnnormDensity β x := by
    ext x; exact parryDensity_eq_inv_mul β x
  rw [heq]
  exact measurable_const.mul (measurable_parryUnnormDensity β)

theorem lintegral_parryUnnormDensity {β : ℝ} (hβ : 1 < β) :
    ∫⁻ x in seedSpace, ENNReal.ofReal (parryUnnormDensity β x) =
      ENNReal.ofReal (parryNormConst β) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hterm_nonneg : ∀ (x : ℝ) (n : ℕ),
      0 ≤ (β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x n ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hofReal : (fun x ↦ ENNReal.ofReal (parryUnnormDensity β x)) =
      fun x ↦ ∑' n : ℕ, ENNReal.ofReal
        ((β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    rw [parryUnnormDensity_eq_tsum,
      ENNReal.ofReal_tsum_of_nonneg (hterm_nonneg x) (summable_parryUnnormDensity hβ x)]
  have hmeas_n : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal
      ((β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x))
      (volume.restrict seedSpace) := fun n ↦
    ((measurable_const.mul
      (measurable_const.indicator measurableSet_Ico)).ennreal_ofReal).aemeasurable
  rw [hofReal, lintegral_tsum hmeas_n]
  rw [parryNormConst_eq_tsum, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (betaTransform_iterate_one_nonneg β n))
    (summable_parryNormConst hβ)]
  congr 1
  ext n
  have hsub : Ico (0 : ℝ) ((betaTransform β)^[n] 1) ⊆ seedSpace := by
    intro x hx
    exact mem_seedSpace.mpr ⟨hx.1, lt_of_lt_of_le hx.2 (betaTransform_iterate_one_le_one β n)⟩
  have hfn : (fun x ↦ ENNReal.ofReal
      ((β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x)) =
      (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator
        (fun _ ↦ ENNReal.ofReal ((β⁻¹) ^ n)) := by
    ext x
    by_cases hx : x ∈ Ico (0 : ℝ) ((betaTransform β)^[n] 1)
    · simp [hx]
    · simp [hx]
  rw [hfn, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr hsub, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hβpos.le) n)]

theorem parryMeasure_isProbabilityMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryMeasure β) := by
  refine ⟨?_⟩
  rw [parryMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hfn : (fun x ↦ ENNReal.ofReal (parryDensity β x)) =
      fun x ↦ ENNReal.ofReal (parryNormConst β)⁻¹ * ENNReal.ofReal (parryUnnormDensity β x) := by
    ext x
    rw [parryDensity_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (parryNormConst_pos hβ).le)]
  rw [hfn, lintegral_const_mul _ (measurable_parryUnnormDensity β).ennreal_ofReal,
    lintegral_parryUnnormDensity hβ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (parryNormConst_pos hβ).le),
    inv_mul_cancel₀ (parryNormConst_pos hβ).ne', ENNReal.ofReal_one]

theorem parryMeasure_compl_seedSpace (β : ℝ) : parryMeasure β seedSpaceᶜ = 0 := by
  rw [parryMeasure_eq_withDensity, withDensity_apply _ measurableSet_seedSpace.compl,
    Measure.restrict_restrict measurableSet_seedSpace.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

theorem parryMeasure_bounds {β : ℝ} (hβ : 1 < β) {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal (parryNormConst β)⁻¹ * volume (s ∩ seedSpace) ≤ parryMeasure β s ∧
      parryMeasure β s ≤
        ENNReal.ofReal ((parryNormConst β)⁻¹ * (1 - β⁻¹)⁻¹) * volume (s ∩ seedSpace) := by
  rw [parryMeasure_eq_withDensity, withDensity_apply _ hs, Measure.restrict_restrict hs]
  constructor
  · calc
      ENNReal.ofReal (parryNormConst β)⁻¹ * volume (s ∩ seedSpace)
          = ∫⁻ _ in s ∩ seedSpace, ENNReal.ofReal (parryNormConst β)⁻¹ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in s ∩ seedSpace, ENNReal.ofReal (parryDensity β x) := by
            refine setLIntegral_mono' (hs.inter measurableSet_seedSpace) fun x hx ↦ ?_
            exact ENNReal.ofReal_le_ofReal (parryDensity_ge_inv_normConst hβ hx.2)
  · calc
      ∫⁻ x in s ∩ seedSpace, ENNReal.ofReal (parryDensity β x)
          ≤ ∫⁻ _ in s ∩ seedSpace, ENNReal.ofReal ((parryNormConst β)⁻¹ * (1 - β⁻¹)⁻¹) := by
            refine setLIntegral_mono' (hs.inter measurableSet_seedSpace) fun x _ ↦ ?_
            exact ENNReal.ofReal_le_ofReal (parryDensity_le hβ x)
      _ = ENNReal.ofReal ((parryNormConst β)⁻¹ * (1 - β⁻¹)⁻¹) * volume (s ∩ seedSpace) := by
            rw [lintegral_const, Measure.restrict_apply_univ]

theorem parryMeasure_eq_zero_iff_volume_inter_eq_zero {β : ℝ} (hβ : 1 < β) {s : Set ℝ}
    (hs : MeasurableSet s) : parryMeasure β s = 0 ↔ volume (s ∩ seedSpace) = 0 := by
  rcases parryMeasure_bounds hβ hs with ⟨hlo, hhi⟩
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (parryNormConst β)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (parryNormConst_pos hβ))
  constructor
  · intro h0
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hlo
    exact hlo.resolve_left hc_pos.ne'
  · intro h0
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hhi
    exact hhi

theorem parryMeasure_pos_of_volume_inter_pos {β : ℝ} (hβ : 1 < β) {s : Set ℝ}
    (hs : MeasurableSet s) (hvol : 0 < volume (s ∩ seedSpace)) : 0 < parryMeasure β s := by
  rw [pos_iff_ne_zero, ne_eq, parryMeasure_eq_zero_iff_volume_inter_eq_zero hβ hs]
  exact hvol.ne'

/-! ### Part 2: Perron–Frobenius fixed point and measure preservation -/

/-- Action of the Perron–Frobenius operator on an indicator `1_{[0, t)}` for `0 ≤ t ≤ 1`. -/
theorem perronFrobenius_indicator_Ico {β t y : ℝ} (hβ : 1 < β)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ∈ seedSpace) :
    perronFrobenius β ((Ico (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ))) y =
      β⁻¹ * ((⌊β * t⌋₊ : ℝ) +
        (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hy_mem := mem_seedSpace.mp hy
  rw [perronFrobenius_eq_inv_mul_sum]
  congr 1
  set k : ℕ := ⌊β * t⌋₊
  have hk_le : k ≤ ⌊β⌋₊ := Nat.floor_mono (by nlinarith)
  have hterm : ∀ a ∈ Finset.range (⌊β⌋₊ + 1),
      (Ico (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
        seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) =
      if a < k then (1 : ℝ)
      else if a = k then (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y
      else 0 := by
    intro a _
    have hnonneg : 0 ≤ (y + (a : ℝ)) / β :=
      div_nonneg (add_nonneg hy_mem.1 (Nat.cast_nonneg a)) hβpos.le
    by_cases hlt : a < k
    · have h1 : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hk_le_βt : (k : ℝ) ≤ β * t := Nat.floor_le (mul_nonneg hβpos.le ht0)
      have hya_lt_βt : y + (a : ℝ) < β * t := by linarith [hy_mem.2]
      have hdiv_lt_t : (y + (a : ℝ)) / β < t := (div_lt_iff₀ hβpos).mpr (by linarith)
      have hdiv_lt_one : (y + (a : ℝ)) / β < 1 := lt_of_lt_of_le hdiv_lt_t ht1
      have hmem1 : (y + (a : ℝ)) / β ∈ Ico (0 : ℝ) t := ⟨hnonneg, hdiv_lt_t⟩
      have hmem2 : (y + (a : ℝ)) / β ∈ seedSpace := mem_seedSpace.mpr ⟨hnonneg, hdiv_lt_one⟩
      simp [hlt, hmem1, hmem2]
    · by_cases heq : a = k
      · subst heq
        have hlt_iff : (y + (k : ℝ)) / β < t ↔ y < betaTransform β t := by
          rw [div_lt_iff₀ hβpos, betaTransform_eq_sub_natFloor hβpos.le ht0]
          change y + (⌊β * t⌋₊ : ℝ) < t * β ↔ y < β * t - (⌊β * t⌋₊ : ℝ)
          constructor <;> intro h <;> linarith
        by_cases hy_lt : y < betaTransform β t
        · have hdiv_lt_t : (y + (k : ℝ)) / β < t := hlt_iff.mpr hy_lt
          have hmem1 : (y + (k : ℝ)) / β ∈ Ico (0 : ℝ) t := ⟨hnonneg, hdiv_lt_t⟩
          have hmem2 : (y + (k : ℝ)) / β ∈ seedSpace :=
            mem_seedSpace.mpr ⟨hnonneg, lt_of_lt_of_le hdiv_lt_t ht1⟩
          have hmemy : y ∈ Ico (0 : ℝ) (betaTransform β t) := ⟨hy_mem.1, hy_lt⟩
          simp [hmem1, hmem2, hmemy]
        · have hdiv_not : (y + (k : ℝ)) / β ∉ Ico (0 : ℝ) t := fun h ↦ hy_lt (hlt_iff.mp h.2)
          have hmemy_not : y ∉ Ico (0 : ℝ) (betaTransform β t) := fun h ↦ hy_lt h.2
          simp [hdiv_not, hmemy_not]
      · have hgt : k < a := by omega
        have h1 : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hβt_lt : β * t < (k : ℝ) + 1 := Nat.lt_floor_add_one (β * t)
        have hnot : (y + (a : ℝ)) / β ∉ Ico (0 : ℝ) t := by
          intro h
          have hya : y + (a : ℝ) < β * t := by
            have := (div_lt_iff₀ hβpos).mp h.2
            linarith
          linarith [hy_mem.1]
        simp [hlt, heq, hnot]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : Finset.range (⌊β⌋₊ + 1) =
      Finset.range k ∪ ({k} ∪ (Finset.Ioo k (⌊β⌋₊ + 1))) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  rw [hsplit]
  have hd1 : Disjoint (Finset.range k) ({k} ∪ Finset.Ioo k (⌊β⌋₊ + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  have hd2 : Disjoint ({k} : Finset ℕ) (Finset.Ioo k (⌊β⌋₊ + 1)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Ioo]
    omega
  rw [Finset.sum_union hd1, Finset.sum_union hd2]
  have hs1 : ∑ a ∈ Finset.range k,
      (if a < k then (1 : ℝ)
        else if a = k then (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y
        else 0) = (k : ℝ) := by
    have : ∀ a ∈ Finset.range k,
        (if a < k then (1 : ℝ)
          else if a = k then (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y
          else 0) = 1 := fun a ha ↦ by simp [Finset.mem_range.mp ha]
    rw [Finset.sum_congr rfl this]
    simp
  have hs2 : ∑ a ∈ ({k} : Finset ℕ),
      (if a < k then (1 : ℝ)
        else if a = k then (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y
        else 0) = (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y := by
    simp
  have hs3 : ∑ a ∈ Finset.Ioo k (⌊β⌋₊ + 1),
      (if a < k then (1 : ℝ)
        else if a = k then (Ico (0 : ℝ) (betaTransform β t)).indicator (fun _ ↦ (1 : ℝ)) y
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hgt : k < a := (Finset.mem_Ioo.mp ha).1
    have h1 : ¬ a < k := by omega
    have h2 : a ≠ k := by omega
    simp [h1, h2]
  rw [hs1, hs2, hs3, add_zero]

/-- Telescoping digit series for the orbit of `1`: `∑_{n ≥ 0} β^{-(n+1)} ⌊β T_β^n(1)⌋ = 1`. -/
theorem tsum_inv_pow_mul_floor_iterate_one {β : ℝ} (hβ : 1 < β) :
    ∑' n : ℕ, (β⁻¹) ^ (n + 1) * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) = 1 := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  set g : ℕ → ℝ := fun n ↦ (β⁻¹) ^ n * (betaTransform β)^[n] 1
  have hdiff : ∀ n : ℕ,
      (β⁻¹) ^ (n + 1) * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) = g n - g (n + 1) := by
    intro n
    dsimp only [g]
    have hstep : (betaTransform β)^[n + 1] 1 =
        β * (betaTransform β)^[n] 1 - (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) := by
      rw [Function.iterate_succ_apply',
        betaTransform_eq_sub_natFloor hβpos.le (betaTransform_iterate_one_nonneg β n)]
    rw [hstep, pow_succ]
    field_simp [hβpos.ne']
    ring
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
      (betaTransform_iterate_one_nonneg β n))
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
        (betaTransform_iterate_one_le_one β n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le) (inv_lt_one_of_one_lt hβ))
  have hhasSum : HasSum (fun n : ℕ ↦ g n - g (n + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (g n - g (n + 1)) = 1 - g N := by
        intro N
        rw [Finset.sum_range_sub' g N]
        have hg0 : g 0 = 1 := by simp [g]
        rw [hg0]
      simp_rw [hsum]
      simpa using tendsto_const_nhds.sub hg_tendsto
    · intro n
      rw [← hdiff n]
      positivity
  have heq : (fun n : ℕ ↦ (β⁻¹) ^ (n + 1) * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ)) =
      fun n ↦ g n - g (n + 1) := funext hdiff
  rw [heq]
  exact hhasSum.tsum_eq

/-- The unnormalized Parry density is a fixed point of `P_β` on `[0, 1)`. -/
theorem perronFrobenius_parryUnnormDensity {β y : ℝ} (hβ : 1 < β) (hy : y ∈ seedSpace) :
    perronFrobenius β (parryUnnormDensity β) y = parryUnnormDensity β y := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rw [perronFrobenius_eq_inv_mul_sum]
  have hterm_sum : ∀ a ∈ Finset.range (⌊β⌋₊ + 1),
      parryUnnormDensity β ((y + (a : ℝ)) / β) *
        seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) =
      ∑' n : ℕ, (β⁻¹) ^ n *
        ((Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) := by
    intro a _
    rw [parryUnnormDensity_eq_tsum, ← tsum_mul_right]
    congr 1; ext n; ring
  rw [Finset.sum_congr rfl hterm_sum]
  have hsumm : ∀ a ∈ Finset.range (⌊β⌋₊ + 1), Summable (fun n : ℕ ↦
      (β⁻¹) ^ n *
        ((Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))) := by
    intro a _
    have hmul := (summable_parryUnnormDensity hβ ((y + (a : ℝ)) / β)).mul_right
      (seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))
    refine hmul.congr fun n ↦ by ring
  rw [← Summable.tsum_finsetSum hsumm, ← tsum_mul_left]
  have hswap : ∀ n : ℕ,
      β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        (β⁻¹) ^ n *
          ((Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator
            (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
            seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) =
      (β⁻¹) ^ (n + 1) * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) +
        (β⁻¹) ^ (n + 1) *
          (Ico (0 : ℝ) ((betaTransform β)^[n + 1] 1)).indicator (fun _ ↦ (1 : ℝ)) y := by
    intro n
    rw [← Finset.mul_sum]
    have hpf := perronFrobenius_indicator_Ico hβ (betaTransform_iterate_one_nonneg β n)
      (betaTransform_iterate_one_le_one β n) hy
    rw [perronFrobenius_eq_inv_mul_sum] at hpf
    have h1 : β⁻¹ * ((β⁻¹) ^ n * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) =
        (β⁻¹) ^ n * (β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) := by ring
    rw [h1, hpf, Function.iterate_succ_apply', pow_succ]
    ring
  simp_rw [hswap]
  have hsA : Summable (fun n : ℕ ↦ (β⁻¹) ^ (n + 1) * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_inv_pow hβ).mul_left (β⁻¹ * β))
    have hfl : (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) ≤ β := by
      calc
        (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) ≤ β * (betaTransform β)^[n] 1 :=
          Nat.floor_le (mul_nonneg hβpos.le (betaTransform_iterate_one_nonneg β n))
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left (betaTransform_iterate_one_le_one β n) hβpos.le
        _ = β := mul_one β
    rw [pow_succ]
    have hle : (β⁻¹) ^ n * β⁻¹ * (⌊β * (betaTransform β)^[n] 1⌋₊ : ℝ) ≤
        (β⁻¹) ^ n * β⁻¹ * β :=
      mul_le_mul_of_nonneg_left hfl (by positivity)
    linarith
  have hsB : Summable (fun n : ℕ ↦
      (β⁻¹) ^ (n + 1) *
        (Ico (0 : ℝ) ((betaTransform β)^[n + 1] 1)).indicator (fun _ ↦ (1 : ℝ)) y) := by
    have hshift := (summable_parryUnnormDensity hβ y).comp_injective Nat.succ_injective
    exact hshift
  rw [hsA.tsum_add hsB, tsum_inv_pow_mul_floor_iterate_one hβ]
  rw [parryUnnormDensity_eq_tsum, (summable_parryUnnormDensity hβ y).tsum_eq_zero_add]
  have hy_Ico : y ∈ Ico (0 : ℝ) 1 := mem_seedSpace.mp hy
  simp [hy_Ico]

/-- The normalized Parry density is a fixed point of `P_β` on `[0, 1)` (`main.tex:124-127`). -/
theorem perronFrobenius_parryDensity {β y : ℝ} (hβ : 1 < β) (hy : y ∈ seedSpace) :
    perronFrobenius β (parryDensity β) y = parryDensity β y := by
  rw [perronFrobenius_eq_inv_mul_sum, parryDensity_eq_inv_mul]
  have hpull : ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
      parryDensity β ((y + (a : ℝ)) / β) *
        seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) =
      (parryNormConst β)⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        parryUnnormDensity β ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [parryDensity_eq_inv_mul]
    ring
  rw [hpull]
  have h1 := perronFrobenius_parryUnnormDensity hβ hy
  rw [perronFrobenius_eq_inv_mul_sum] at h1
  calc
    β⁻¹ * ((parryNormConst β)⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        parryUnnormDensity β ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))
        = (parryNormConst β)⁻¹ * (β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
            parryUnnormDensity β ((y + (a : ℝ)) / β) *
              seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) := by ring
    _ = (parryNormConst β)⁻¹ * parryUnnormDensity β y := by rw [h1]

/-- Change-of-variables adjoint identity for `T_β` and the Perron–Frobenius operator `P_β`. -/
private lemma lintegral_comp_betaTransform_mul {β : ℝ} (hβ : 1 < β)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {h : ℝ → ℝ} (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) :
    ∫⁻ x in seedSpace, g (betaTransform β x) * ENNReal.ofReal (h x) =
      ∫⁻ y in seedSpace, g y * ENNReal.ofReal (perronFrobenius β h y) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  -- Rewrite LHS as sum over digit pieces `J a = {x ∈ [0, 1) | ⌊β * x⌋₊ = a}`.
  let J (a : ℕ) : Set ℝ := seedSpace ∩ {x : ℝ | β * x - (a : ℝ) ∈ seedSpace}
  have hJm : ∀ a : ℕ, MeasurableSet (J a) := fun a ↦
    measurableSet_seedSpace.inter
      (measurableSet_seedSpace.preimage ((measurable_const.mul measurable_id).sub measurable_const))
  have hpiece : ∀ a : ℕ,
      ∫⁻ x in J a, g (betaTransform β x) * ENNReal.ofReal (h x) =
        ENNReal.ofReal β⁻¹ *
          ∫⁻ y in seedSpace,
            g y * ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
              seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) := by
    intro a
    -- On `J a`, `betaTransform β x = β * x - a`.
    have heq_on : ∀ x ∈ J a,
        g (betaTransform β x) * ENNReal.ofReal (h x) =
          g (β * x - (a : ℝ)) * ENNReal.ofReal (h x) := by
      intro x hx
      have hsub := mem_seedSpace.mp hx.2
      have hbt : betaTransform β x = β * x - (a : ℝ) := by
        have h := betaTransform_eq_of_mem_Ico (β := β) (x := x) (m := (a : ℤ))
          (by push_cast; linarith) (by push_cast; linarith)
        simpa using h
      rw [hbt]
    rw [setLIntegral_congr_fun (hJm a) heq_on]
    -- Express both integrals over all of `ℝ` using indicators.
    let Φ : ℝ → ℝ≥0∞ := fun y ↦
      seedSpace.indicator (fun y ↦ g y * ENNReal.ofReal
        (h ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))) y
    have hΦm : Measurable Φ := by
      refine Measurable.indicator ?_ measurableSet_seedSpace
      have hlin : Measurable (fun y : ℝ ↦ (y + (a : ℝ)) / β) :=
        (measurable_id.add measurable_const).div_const β
      exact hg.mul ((hh.comp hlin).mul
        ((measurable_const.indicator measurableSet_seedSpace).comp hlin)).ennreal_ofReal
    have hcomp : ∀ x : ℝ,
        (J a).indicator (fun x ↦ g (β * x - (a : ℝ)) * ENNReal.ofReal (h x)) x =
          Φ (β * x - (a : ℝ)) := by
      intro x
      have hinv : (β * x - (a : ℝ) + (a : ℝ)) / β = x := by
        field_simp [hβpos.ne']
        ring
      by_cases hxJ : x ∈ J a
      · rw [Set.indicator_of_mem hxJ]
        dsimp only [Φ]
        have hx2 : β * x - (a : ℝ) ∈ seedSpace := hxJ.2
        have hx1 : x ∈ seedSpace := hxJ.1
        rw [Set.indicator_of_mem hx2, hinv, Set.indicator_of_mem hx1, mul_one]
      · rw [Set.indicator_of_notMem hxJ]
        dsimp only [Φ]
        by_cases hx2 : β * x - (a : ℝ) ∈ seedSpace
        · have hx1 : x ∉ seedSpace := fun h1 ↦ hxJ ⟨h1, hx2⟩
          rw [Set.indicator_of_mem hx2, hinv, Set.indicator_of_notMem hx1, mul_zero,
            ENNReal.ofReal_zero, mul_zero]
        · rw [Set.indicator_of_notMem hx2]
    rw [← lintegral_indicator (hJm a), show (fun x ↦ (J a).indicator
        (fun x ↦ g (β * x - (a : ℝ)) * ENNReal.ofReal (h x)) x) =
        fun x ↦ Φ (β * x - (a : ℝ)) from funext hcomp]
    have hmap : ∫⁻ x, Φ (β * x - (a : ℝ)) =
        ∫⁻ y, Φ (y - (a : ℝ)) ∂(Measure.map (β * ·) volume) := by
      symm
      exact lintegral_map (f := fun y ↦ Φ (y - (a : ℝ)))
        (hΦm.comp (measurable_id.sub measurable_const))
        (measurable_const.mul measurable_id)
    rw [hmap, Real.map_volume_mul_left hβpos.ne', abs_of_pos (inv_pos.mpr hβpos),
      lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [show (fun y ↦ Φ (y - (a : ℝ))) = (fun y ↦ Φ (y + -(a : ℝ))) from by
        ext y; rw [sub_eq_add_neg],
      lintegral_add_right_eq_self Φ (-(a : ℝ))]
    exact lintegral_indicator measurableSet_seedSpace _
  -- Partition `seedSpace` by `J a` for `a ∈ Finset.range (⌊β⌋₊ + 1)`.
  have hpart : seedSpace = ⋃ a ∈ Finset.range (⌊β⌋₊ + 1), J a := by
    ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨⌊β * x⌋₊, ?_, hx, ?_⟩
      · have hle : ⌊β * x⌋₊ ≤ ⌊β⌋₊ :=
          Nat.floor_mono (by nlinarith [(mem_seedSpace.mp hx).2])
        omega
      · change β * x - (⌊β * x⌋₊ : ℝ) ∈ seedSpace
        rw [mem_seedSpace]
        have h0 : 0 ≤ β * x := mul_nonneg hβpos.le (mem_seedSpace.mp hx).1
        exact ⟨sub_nonneg.mpr (Nat.floor_le h0),
          sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (β * x))⟩
    · rintro ⟨a, _, hx, _⟩
      exact hx
  have hdisj : PairwiseDisjoint (↑(Finset.range (⌊β⌋₊ + 1)) : Set ℕ) J := by
    intro a _ b _ hab
    change Disjoint (J a) (J b)
    rw [Set.disjoint_left]
    intro x hxa hxb
    have ha := mem_seedSpace.mp hxa.2
    have hb := mem_seedSpace.mp hxb.2
    have hfa : ⌊β * x⌋₊ = a :=
      (Nat.floor_eq_iff (mul_nonneg hβpos.le (mem_seedSpace.mp hxa.1).1)).mpr
        ⟨by linarith, by linarith⟩
    have hfb : ⌊β * x⌋₊ = b :=
      (Nat.floor_eq_iff (mul_nonneg hβpos.le (mem_seedSpace.mp hxb.1).1)).mpr
        ⟨by linarith, by linarith⟩
    exact hab (hfa.symm.trans hfb)
  conv_lhs => rw [hpart]
  rw [lintegral_biUnion_finset hdisj (fun a _ ↦ hJm a)]
  simp_rw [hpiece]
  rw [← Finset.mul_sum]
  have hmeas_term : ∀ a : ℕ, Measurable (fun y : ℝ ↦
      g y * ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
        seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))) := by
    intro a
    have hlin : Measurable (fun y : ℝ ↦ (y + (a : ℝ)) / β) :=
      (measurable_id.add measurable_const).div_const β
    exact hg.mul ((hh.comp hlin).mul
      ((measurable_const.indicator measurableSet_seedSpace).comp hlin)).ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun a _ ↦ hmeas_term a),
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun a _ ↦ hmeas_term a)]
  refine setLIntegral_congr_fun measurableSet_seedSpace fun y _ ↦ ?_
  rw [perronFrobenius_eq_inv_mul_sum, ENNReal.ofReal_mul (inv_nonneg.mpr hβpos.le),
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
      mul_nonneg (hh0 _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
  calc
    ENNReal.ofReal β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        g y * ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
          seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))
        = ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
            ENNReal.ofReal β⁻¹ * (g y * ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
              seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))) := Finset.mul_sum _ _ _
    _ = ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
          (g y * ENNReal.ofReal β⁻¹) * ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
            seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) :=
          Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (g y * ENNReal.ofReal β⁻¹) * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
          ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
            seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β)) :=
          (Finset.mul_sum _ _ _).symm
    _ = g y * (ENNReal.ofReal β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
          ENNReal.ofReal (h ((y + (a : ℝ)) / β) *
            seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((y + (a : ℝ)) / β))) := mul_assoc _ _ _

/-- `T_β` preserves the Parry measure `μ_β` for every `β > 1` (`main.tex:123-128`). -/
theorem measurePreserving_betaTransform_parryMeasure {β : ℝ} (hβ : 1 < β) :
    MeasurePreserving (betaTransform β) (parryMeasure β) (parryMeasure β) := by
  refine ⟨measurable_betaTransform β, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_betaTransform β) hs,
    parryMeasure_eq_withDensity,
    withDensity_apply _ (hs.preimage (measurable_betaTransform β)),
    withDensity_apply _ hs]
  have hpre : ∫⁻ x in betaTransform β ⁻¹' s,
      ENNReal.ofReal (parryDensity β x) ∂(volume.restrict seedSpace) =
      ∫⁻ x in seedSpace, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (betaTransform β x) *
        ENNReal.ofReal (parryDensity β x) := by
    rw [← lintegral_indicator (hs.preimage (measurable_betaTransform β))]
    refine setLIntegral_congr_fun measurableSet_seedSpace fun x _ ↦ ?_
    by_cases hx : betaTransform β x ∈ s
    · have hx' : x ∈ betaTransform β ⁻¹' s := hx
      simp [hx, hx']
    · have hx' : x ∉ betaTransform β ⁻¹' s := hx
      simp [hx, hx']
  have hpost : ∫⁻ y in s, ENNReal.ofReal (parryDensity β y) ∂(volume.restrict seedSpace) =
      ∫⁻ y in seedSpace, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
        ENNReal.ofReal (parryDensity β y) := by
    rw [← lintegral_indicator hs]
    refine setLIntegral_congr_fun measurableSet_seedSpace fun y _ ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hpre, hpost,
    lintegral_comp_betaTransform_mul hβ (measurable_const.indicator hs)
      (measurable_parryDensity β) (parryDensity_nonneg hβ)]
  refine setLIntegral_congr_fun measurableSet_seedSpace fun y hy ↦ ?_
  rw [perronFrobenius_parryDensity hβ hy]

/-! ### Part 3: Cylinder structure and ergodicity (Theorem 2.3) -/

/-- The `n`-th cylinder set `I(w₀, ..., w_{n-1}) ⊆ [0, 1)` of points whose first `n` `β`-digits
match `w : Fin n → ℕ`. -/
noncomputable def betaCylinder (β : ℝ) {n : ℕ} (w : Fin n → ℕ) : Set ℝ :=
  {x ∈ seedSpace | ∀ i : Fin n, betaDigit β x i.val = w i}

@[measurability]
theorem measurableSet_betaCylinder (β : ℝ) {n : ℕ} (w : Fin n → ℕ) :
    MeasurableSet (betaCylinder β w) := by
  have heq : betaCylinder β w =
      seedSpace ∩ ⋂ i : Fin n, {x : ℝ | betaDigit β x i.val = w i} := by
    ext x; simp [betaCylinder]
  rw [heq]
  exact measurableSet_seedSpace.inter
    (MeasurableSet.iInter fun i ↦ (measurable_betaDigit β i.val) (measurableSet_singleton _))

/-- Every nonempty `n`-cylinder is a half-open interval `[u, u + β^{-n} y)` with `0 < y ≤ 1` on
which `T_β^[n]` acts affinely as `x ↦ β ^ n * (x - u)`. -/
private lemma betaCylinder_structure {β : ℝ} (hβ : 1 < β) {n : ℕ} (w : Fin n → ℕ) :
    betaCylinder β w = ∅ ∨
      ∃ u y : ℝ, 0 ≤ u ∧ 0 < y ∧ y ≤ 1 ∧ u + (β⁻¹) ^ n * y ≤ 1 ∧
        betaCylinder β w = Ico u (u + (β⁻¹) ^ n * y) ∧
        ∀ x ∈ betaCylinder β w, (betaTransform β)^[n] x = β ^ n * (x - u) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  induction n with
  | zero =>
    right
    refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, by simp, ?_, ?_⟩
    · ext x; simp [betaCylinder, mem_seedSpace]
    · intro x _; simp
  | succ n ih =>
    let w' : Fin n → ℕ := fun i ↦ w i.castSucc
    let d : ℕ := w (Fin.last n)
    have hsplit : betaCylinder β w =
        {x ∈ betaCylinder β w' | betaDigit β x n = d} := by
      ext x
      simp only [betaCylinder, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hall⟩
        exact ⟨⟨hx, fun i ↦ hall i.castSucc⟩, hall (Fin.last n)⟩
      · rintro ⟨⟨hx, hpre⟩, hlast⟩
        refine ⟨hx, fun i ↦ ?_⟩
        refine Fin.lastCases hlast (fun j ↦ hpre j) i
    rcases ih w' with hempty | ⟨u, y, hu0, hy0, hy1, huy1, hcyl', haff'⟩
    · left
      rw [hsplit, hempty]
      ext x; simp
    · by_cases hcut : y ≤ (d : ℝ) / β
      · left
        rw [hsplit]
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx hdig
        have hx_seed : x ∈ seedSpace := hx.1
        have hdig_ge : (d : ℝ) / β ≤ (betaTransform β)^[n] x :=
          ((betaDigit_eq_iff hβpos hx_seed n d).mp hdig).1
        have hx_Ico : x ∈ Ico u (u + (β⁻¹) ^ n * y) := hcyl' ▸ hx
        have hpow_pos : 0 < β ^ n := pow_pos hβpos n
        have hval : (betaTransform β)^[n] x = β ^ n * (x - u) := haff' x hx
        have hlt_y : (betaTransform β)^[n] x < y := by
          rw [hval]
          have : x - u < (β⁻¹) ^ n * y := by linarith [hx_Ico.2]
          have h1 := mul_lt_mul_of_pos_left this hpow_pos
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβpos.ne', one_pow, one_mul] at h1
        linarith
      · right
        push Not at hcut
        set u' : ℝ := u + (β⁻¹) ^ (n + 1) * (d : ℝ)
        set y' : ℝ := min (β * y - (d : ℝ)) 1
        have hpow_n_pos : 0 < β ^ n := pow_pos hβpos n
        have hpow_s_pos : 0 < β ^ (n + 1) := pow_pos hβpos (n + 1)
        have hu'0 : 0 ≤ u' := by dsimp only [u']; positivity
        have hy'0 : 0 < y' := by
          dsimp only [y']
          rw [lt_min_iff]
          refine ⟨?_, zero_lt_one⟩
          have := (div_lt_iff₀ hβpos).mp hcut
          linarith
        have hy'1 : y' ≤ 1 := min_le_right _ _
        have hstep_le : u' + (β⁻¹) ^ (n + 1) * y' ≤ u + (β⁻¹) ^ n * y := by
          have hy'_le : y' ≤ β * y - (d : ℝ) := min_le_left _ _
          have h1 : (β⁻¹) ^ (n + 1) * ((d : ℝ) + y') ≤ (β⁻¹) ^ (n + 1) * (β * y) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (inv_nonneg.mpr hβpos.le) _)
          have h2 : (β⁻¹) ^ (n + 1) * (β * y) = (β⁻¹) ^ n * y := by
            rw [pow_succ]; field_simp [hβpos.ne']
          dsimp only [u']
          linarith
        have hcyl_eq : betaCylinder β w = Ico u' (u' + (β⁻¹) ^ (n + 1) * y') := by
          rw [hsplit]
          ext x
          constructor
          · rintro ⟨hx, hdig⟩
            have hx_seed : x ∈ seedSpace := hx.1
            have hx_Ico : x ∈ Ico u (u + (β⁻¹) ^ n * y) := hcyl' ▸ hx
            have hval : (betaTransform β)^[n] x = β ^ n * (x - u) := haff' x hx
            have hbounds := (betaDigit_eq_iff hβpos hx_seed n d).mp hdig
            rw [hval] at hbounds
            refine ⟨?_, ?_⟩
            · dsimp only [u']
              have h1 := mul_le_mul_of_nonneg_left hbounds.1
                (pow_nonneg (inv_nonneg.mpr hβpos.le) n)
              have h2 : (β⁻¹) ^ n * (β ^ n * (x - u)) = x - u := by
                rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβpos.ne', one_pow, one_mul]
              have h3 : (β⁻¹) ^ n * ((d : ℝ) / β) = (β⁻¹) ^ (n + 1) * (d : ℝ) := by
                rw [pow_succ]; ring
              linarith
            · have hlt1 : x < u + (β⁻¹) ^ n * y := hx_Ico.2
              have hlt2 : x < u' + (β⁻¹) ^ (n + 1) * 1 := by
                have h1 := mul_lt_mul_of_pos_left hbounds.2 (pow_pos (inv_pos.mpr hβpos) n)
                have h2 : (β⁻¹) ^ n * (β ^ n * (x - u)) = x - u := by
                  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβpos.ne', one_pow, one_mul]
                have h3 : (β⁻¹) ^ n * (((d : ℝ) + 1) / β) =
                    (β⁻¹) ^ (n + 1) * (d : ℝ) + (β⁻¹) ^ (n + 1) * 1 := by
                  rw [pow_succ]; ring
                dsimp only [u']
                linarith
              have hmin : u' + (β⁻¹) ^ (n + 1) * y' =
                  min (u + (β⁻¹) ^ n * y) (u' + (β⁻¹) ^ (n + 1) * 1) := by
                dsimp only [u', y']
                rw [mul_min_of_nonneg _ _ (pow_nonneg (inv_nonneg.mpr hβpos.le) _),
                  add_min]
                congr 1
                rw [pow_succ]; field_simp [hβpos.ne']; ring
              rw [hmin]
              exact lt_min hlt1 hlt2
          · intro hx
            have hx_Ico' : x ∈ Ico u (u + (β⁻¹) ^ n * y) := by
              refine ⟨?_, lt_of_lt_of_le hx.2 hstep_le⟩
              have : u ≤ u' := by
                dsimp only [u']
                linarith [show 0 ≤ (β⁻¹) ^ (n + 1) * (d : ℝ) by positivity]
              linarith [hx.1]
            have hx' : x ∈ betaCylinder β w' := hcyl'.symm ▸ hx_Ico'
            have hx_seed : x ∈ seedSpace := hx'.1
            have hval : (betaTransform β)^[n] x = β ^ n * (x - u) := haff' x hx'
            refine ⟨hx', (betaDigit_eq_iff hβpos hx_seed n d).mpr ⟨?_, ?_⟩⟩
            · rw [hval]
              have h1 : (β⁻¹) ^ (n + 1) * (d : ℝ) ≤ x - u := by
                dsimp only [u'] at hx; linarith [hx.1]
              have h2 := mul_le_mul_of_nonneg_left h1 hpow_n_pos.le
              have h3 : β ^ n * ((β⁻¹) ^ (n + 1) * (d : ℝ)) = (d : ℝ) / β := by
                rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβpos.ne',
                  one_pow, one_mul, inv_mul_eq_div]
              linarith
            · rw [hval]
              have h1 : x - u < (β⁻¹) ^ (n + 1) * ((d : ℝ) + 1) := by
                have hy'1' : (β⁻¹) ^ (n + 1) * y' ≤ (β⁻¹) ^ (n + 1) * 1 :=
                  mul_le_mul_of_nonneg_left hy'1 (pow_nonneg (inv_nonneg.mpr hβpos.le) _)
                dsimp only [u'] at hx
                linarith [hx.2]
              have h2 := mul_lt_mul_of_pos_left h1 hpow_n_pos
              have h3 : β ^ n * ((β⁻¹) ^ (n + 1) * ((d : ℝ) + 1)) = ((d : ℝ) + 1) / β := by
                rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβpos.ne',
                  one_pow, one_mul, inv_mul_eq_div]
              linarith
        refine ⟨u', y', hu'0, hy'0, hy'1, le_trans hstep_le huy1, hcyl_eq, ?_⟩
        intro x hx
        have hx' : x ∈ betaCylinder β w' := (hsplit ▸ hx).1
        have hdig : betaDigit β x n = d := (hsplit ▸ hx).2
        rw [betaTransform_iterate_succ_eq hβpos.le hx'.1 n, haff' x hx', hdig]
        dsimp only [u']
        have hmul : β ^ (n + 1) * ((β⁻¹) ^ (n + 1) * (d : ℝ)) = (d : ℝ) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβpos.ne', one_pow, one_mul]
        rw [pow_succ] at hmul ⊢
        linarith

/-- Helper: if `0 < y` and `1 < β`, then `(betaTransform β)^[r] z = β ^ r * z` for `z ∈ [0, y)`
as long as `β ^ s * y < 1 / β` for every `s < r`. -/
private lemma betaTransform_iterate_mul_small {β y : ℝ} (hβ : 1 < β)
    (r : ℕ) (hsmall : ∀ s < r, β ^ s * y < 1 / β) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < y) :
    (betaTransform β)^[r] z = β ^ r * z := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun s hs ↦ hsmall s (Nat.lt_succ_of_lt hs))
    have hlt : β ^ r * y < 1 / β := hsmall r (Nat.lt_succ_self r)
    have hmul_lt : β * (β ^ r * z) < 1 := by
      have h1 : β ^ r * z < β ^ r * y := mul_lt_mul_of_pos_left hz1 (pow_pos hβpos r)
      have h2 : β * (β ^ r * y) < 1 := by
        have := (lt_div_iff₀ hβpos).mp hlt
        linarith
      nlinarith
    rw [Function.iterate_succ_apply', hprev,
      betaTransform_eq_mul_of_lt_one (by positivity) hmul_lt]
    ring

/-- Core Rényi–Knopp cylinder inequality: for any `T_β`-invariant measurable set `A` and any
cylinder `I = betaCylinder β w`, `λ(A ∩ I) ≥ β⁻¹ λ(A ∩ [0, 1)) λ(I)`. -/
private lemma volume_inter_betaCylinder_ge_of_invariant {β : ℝ} (hβ : 1 < β)
    {A : Set ℝ} (hAinv : betaTransform β ⁻¹' A = A) {n : ℕ} (w : Fin n → ℕ) :
    ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume (betaCylinder β w) ≤
      volume (A ∩ betaCylinder β w) := by
  classical
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rcases betaCylinder_structure hβ w with hempty | ⟨u, y, hu0, hy0, hy1, huy1, hcyl, haff⟩
  · simp [hempty]
  -- Find minimal `j ≥ 0` such that `1 / β ≤ β ^ j * y`.
  have hex_j : ∃ r : ℕ, 1 / β ≤ β ^ r * y := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
    rcases (tendsto_atTop.mp hpow ((1 / β) / y)).exists with ⟨r, hr⟩
    exact ⟨r, (div_le_iff₀ hy0).mp hr⟩
  set j : ℕ := Nat.find hex_j
  have hj_ge : 1 / β ≤ β ^ j * y := Nat.find_spec hex_j
  have hj_small : ∀ s < j, β ^ s * y < 1 / β := fun s hs ↦
    not_le.mp (Nat.find_min hex_j hs)
  have hj_le_one : β ^ j * y ≤ 1 := by
    cases hj : j with
    | zero => simpa using hy1
    | succ j' =>
      have hprev : β ^ j' * y < 1 / β := hj_small j' (by omega)
      have h1 := (lt_div_iff₀ hβpos).mp hprev
      rw [pow_succ]
      linarith
  -- Construct full subcylinder `I* = [u, u + (β⁻¹)^(n + j + 1)) ⊆ betaCylinder β w`.
  set N : ℕ := n + j + 1
  set Istar : Set ℝ := Ico u (u + (β⁻¹) ^ N)
  have hlen_le : (β⁻¹) ^ N ≤ (β⁻¹) ^ n * y := by
    have h1 : (β⁻¹) ^ N * β ^ n = (β⁻¹) ^ j * (1 / β) := by
      have hN : N = n + j + 1 := rfl
      rw [hN, pow_succ, pow_add]
      calc
        (β⁻¹) ^ n * (β⁻¹) ^ j * β⁻¹ * β ^ n
            = ((β⁻¹) ^ n * β ^ n) * ((β⁻¹) ^ j * β⁻¹) := by ring
        _ = 1 * ((β⁻¹) ^ j * (1 / β)) := by
            rw [← mul_pow, inv_mul_cancel₀ hβpos.ne', one_pow, one_div]
        _ = (β⁻¹) ^ j * (1 / β) := one_mul _
    have h2 : (β⁻¹) ^ j * (1 / β) ≤ y := by
      have hpow_j : 0 < β ^ j := pow_pos hβpos j
      rw [inv_pow, inv_mul_eq_div, div_le_iff₀ hpow_j]
      linarith
    have h3 : (β⁻¹) ^ N * β ^ n ≤ (β⁻¹) ^ n * y * β ^ n := by
      have hcancel : (β⁻¹) ^ n * y * β ^ n = y := by
        rw [mul_comm ((β⁻¹) ^ n) y, mul_assoc, ← mul_pow, inv_mul_cancel₀ hβpos.ne', one_pow,
          mul_one]
      linarith
    have hpow_n : 0 < β ^ n := pow_pos hβpos n
    nlinarith
  have hIstar_sub : Istar ⊆ betaCylinder β w := by
    rw [hcyl]
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩
  -- Show `(betaTransform β)^[N]` maps `Istar` affinely as `x ↦ β ^ N * (x - u)` onto `seedSpace`.
  have haff_star : ∀ x ∈ Istar, (betaTransform β)^[N] x = β ^ N * (x - u) := by
    intro x hx
    have hx_cyl : x ∈ betaCylinder β w := hIstar_sub hx
    have hz : (betaTransform β)^[n] x = β ^ n * (x - u) := haff x hx_cyl
    have hx_Ico : x ∈ Ico u (u + (β⁻¹) ^ n * y) := hcyl ▸ hx_cyl
    have hz0 : 0 ≤ β ^ n * (x - u) := mul_nonneg (pow_nonneg hβpos.le _) (sub_nonneg.mpr hx.1)
    have hz1 : β ^ n * (x - u) < y := by
      have hpow_n : 0 < β ^ n := pow_pos hβpos n
      have := mul_lt_mul_of_pos_left (show x - u < (β⁻¹) ^ n * y by linarith [hx_Ico.2]) hpow_n
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβpos.ne', one_pow, one_mul] at this
    have hj_eq : (betaTransform β)^[n + j] x = β ^ (n + j) * (x - u) := by
      rw [add_comm n j, Function.iterate_add_apply, hz,
        betaTransform_iterate_mul_small hβ j hj_small hz0 hz1,
        ← mul_assoc, ← pow_add, add_comm j n]
    have hpow_N : 0 < β ^ N := pow_pos hβpos N
    have hlt1 : β * (β ^ (n + j) * (x - u)) < 1 := by
      have hmul : β * (β ^ (n + j) * (x - u)) = β ^ N * (x - u) := by
        change β * (β ^ (n + j) * (x - u)) = β ^ (n + j + 1) * (x - u)
        rw [pow_succ]; ring
      rw [hmul]
      have hxdiff : x - u < (β⁻¹) ^ N := by linarith [hx.2]
      have := mul_lt_mul_of_pos_left hxdiff hpow_N
      rwa [← mul_pow, mul_inv_cancel₀ hβpos.ne', one_pow] at this
    have hnonneg : 0 ≤ β * (β ^ (n + j) * (x - u)) :=
      mul_nonneg hβpos.le (mul_nonneg (pow_nonneg hβpos.le _) (sub_nonneg.mpr hx.1))
    change (betaTransform β)^[n + j + 1] x = β ^ (n + j + 1) * (x - u)
    rw [Function.iterate_succ_apply', hj_eq, betaTransform_eq_mul_of_lt_one hnonneg hlt1, pow_succ]
    ring
  -- Express `A ∩ Istar` as the affine preimage of `A ∩ seedSpace`.
  have hAinvN : (betaTransform β)^[N] ⁻¹' A = A := by
    induction N with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ, Set.preimage_comp, ihk, hAinv]
  have hpre_eq : A ∩ Istar = (fun x : ℝ ↦ β ^ N * (x - u)) ⁻¹' (A ∩ seedSpace) := by
    ext x
    constructor
    · rintro ⟨hxA, hxI⟩
      have hval := haff_star x hxI
      have hmemA : β ^ N * (x - u) ∈ A := by
        rw [← hval]
        exact (hAinvN.symm ▸ hxA : x ∈ (betaTransform β)^[N] ⁻¹' A)
      have hmemS : β ^ N * (x - u) ∈ seedSpace := by
        rw [mem_seedSpace]
        refine ⟨mul_nonneg (pow_nonneg hβpos.le _) (sub_nonneg.mpr hxI.1), ?_⟩
        have hpow_N : 0 < β ^ N := pow_pos hβpos N
        have := mul_lt_mul_of_pos_left (show x - u < (β⁻¹) ^ N by linarith [hxI.2]) hpow_N
        rwa [← mul_pow, mul_inv_cancel₀ hβpos.ne', one_pow] at this
      exact ⟨hmemA, hmemS⟩
    · rintro ⟨hxA, hxS⟩
      have hxS' := mem_seedSpace.mp hxS
      have hpow_N : 0 < β ^ N := pow_pos hβpos N
      have hxI : x ∈ Istar := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ x - u := nonneg_of_mul_nonneg_right hxS'.1 hpow_N
          linarith
        · have h1 := mul_lt_mul_of_pos_left hxS'.2 (inv_pos.mpr hpow_N)
          rw [← mul_assoc, inv_mul_cancel₀ hpow_N.ne', one_mul, mul_one, ← inv_pow] at h1
          linarith
      refine ⟨?_, hxI⟩
      have hval := haff_star x hxI
      rw [← hAinvN]
      change (betaTransform β)^[N] x ∈ A
      rwa [hval]
  -- Compute `volume (A ∩ Istar) = ENNReal.ofReal ((β⁻¹) ^ N) * volume (A ∩ seedSpace)`.
  have hvol_star : volume (A ∩ Istar) =
      ENNReal.ofReal ((β⁻¹) ^ N) * volume (A ∩ seedSpace) := by
    rw [hpre_eq]
    have hcomp : (fun x : ℝ ↦ β ^ N * (x - u)) ⁻¹' (A ∩ seedSpace) =
        (· + -u) ⁻¹' ((β ^ N * ·) ⁻¹' (A ∩ seedSpace)) := by
      ext x; simp [sub_eq_add_neg]
    rw [hcomp, measure_preimage_add_right, Real.volume_preimage_mul_left (pow_pos hβpos N).ne',
      abs_of_pos (inv_pos.mpr (pow_pos hβpos N)), inv_pow]
  -- Compare `ENNReal.ofReal β⁻¹ * volume (betaCylinder β w) ≤ ENNReal.ofReal ((β⁻¹) ^ N)`.
  have hvol_cyl : volume (betaCylinder β w) = ENNReal.ofReal ((β⁻¹) ^ n * y) := by
    rw [hcyl, Real.volume_Ico]
    ring_nf
  have hratio : β⁻¹ * ((β⁻¹) ^ n * y) ≤ (β⁻¹) ^ N := by
    have h1 : β⁻¹ * ((β⁻¹) ^ n * y) = (β⁻¹) ^ N * (β ^ j * y) := by
      change β⁻¹ * ((β⁻¹) ^ n * y) = (β⁻¹) ^ (n + j + 1) * (β ^ j * y)
      rw [pow_succ, pow_add]
      calc
        β⁻¹ * ((β⁻¹) ^ n * y)
            = β⁻¹ * ((β⁻¹) ^ n * y) * 1 := (mul_one _).symm
        _ = β⁻¹ * ((β⁻¹) ^ n * y) * ((β⁻¹) ^ j * β ^ j) := by
            rw [← mul_pow, inv_mul_cancel₀ hβpos.ne', one_pow]
        _ = (β⁻¹) ^ n * (β⁻¹) ^ j * β⁻¹ * (β ^ j * y) := by ring
    rw [h1]
    exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) _) hj_le_one
  calc
    ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume (betaCylinder β w)
        = (ENNReal.ofReal β⁻¹ * ENNReal.ofReal ((β⁻¹) ^ n * y)) * volume (A ∩ seedSpace) := by
          rw [hvol_cyl]; ring
    _ = ENNReal.ofReal (β⁻¹ * ((β⁻¹) ^ n * y)) * volume (A ∩ seedSpace) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hβpos.le)]
    _ ≤ ENNReal.ofReal ((β⁻¹) ^ N) * volume (A ∩ seedSpace) := by
          gcongr
    _ = volume (A ∩ Istar) := hvol_star.symm
    _ ≤ volume (A ∩ betaCylinder β w) := volume.mono (Set.inter_subset_inter_right A hIstar_sub)

/-- Every open set `U ⊆ ℝ`, intersected with `[0, 1)`, is covered by a countable pairwise disjoint
family of maximal `β`-cylinders contained in `U`, yielding the Knopp inequality on `U ∩ [0, 1)`. -/
private lemma volume_inter_isOpen_ge_of_invariant {β : ℝ} (hβ : 1 < β)
    {A : Set ℝ} (hAinv : betaTransform β ⁻¹' A = A) {U : Set ℝ} (hU : IsOpen U) :
    ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume (U ∩ seedSpace) ≤
      volume (A ∩ (U ∩ seedSpace)) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  -- Index type of all finite digit words `Σ n, Fin n → ℕ`.
  let W := Σ n : ℕ, Fin n → ℕ
  have : Countable W := inferInstance
  -- Minimal cylinders contained in `U`.
  let IsMinCyl (p : W) : Prop :=
    betaCylinder β p.2 ⊆ U ∧
      ∀ (m : ℕ) (hm : m < p.1),
        ¬ betaCylinder β (fun i : Fin m ↦ p.2 (Fin.castLT i (lt_trans i.isLt hm))) ⊆ U
  let S : Set W := {p : W | IsMinCyl p}
  -- Pairwise disjointness of distinct minimal cylinders.
  have hdisj : S.PairwiseDisjoint (fun p : W ↦ betaCylinder β p.2) := by
    intro p hp q hq hpq
    change Disjoint (betaCylinder β p.2) (betaCylinder β q.2)
    rw [Set.disjoint_left]
    intro x hxp hxq
    have hagree : ∀ (i : ℕ) (hi1 : i < p.1) (hi2 : i < q.1),
        p.2 ⟨i, hi1⟩ = q.2 ⟨i, hi2⟩ := fun i hi1 hi2 ↦
      (hxp.2 ⟨i, hi1⟩).symm.trans (hxq.2 ⟨i, hi2⟩)
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have hpre : (fun i : Fin p.1 ↦ q.2 (Fin.castLT i (lt_trans i.isLt hlt))) = p.2 := by
        ext i; exact (hagree i.val i.isLt (lt_trans i.isLt hlt)).symm
      exact hq.2 p.1 hlt (hpre ▸ hp.1)
    · apply hpq
      rcases p with ⟨n₁, w₁⟩
      rcases q with ⟨n₂, w₂⟩
      dsimp only at heq
      subst heq
      congr 1
      ext i
      exact hagree i.val i.isLt i.isLt
    · have hpre : (fun i : Fin q.1 ↦ p.2 (Fin.castLT i (lt_trans i.isLt hgt))) = q.2 := by
        ext i; exact hagree i.val (lt_trans i.isLt hgt) i.isLt
      exact hp.2 q.1 hgt (hpre ▸ hq.1)
  -- Exact union equals `U ∩ seedSpace`.
  have hunion : (⋃ p ∈ S, betaCylinder β p.2) = U ∩ seedSpace := by
    classical
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hxp⟩
      exact ⟨hp.1 hxp, hxp.1⟩
    · rintro ⟨hxU, hxS⟩
      rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
      have hex_n : ∃ n : ℕ, betaCylinder β (fun i : Fin n ↦ betaDigit β x i.val) ⊆ U := by
        have htend : Tendsto (fun n : ℕ ↦ (β⁻¹) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le)
            (inv_lt_one_of_one_lt hβ)
        rcases (tendsto_order.mp htend).2 ε hε |>.exists with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        let w : Fin n → ℕ := fun i ↦ betaDigit β x i.val
        have hx_in : x ∈ betaCylinder β w := ⟨hxS, fun _ ↦ rfl⟩
        rcases betaCylinder_structure hβ w with hempty | ⟨u, y, _, _, hy1, _, hcyl, _⟩
        · change betaCylinder β w ⊆ U
          rw [hempty]
          exact Set.empty_subset _
        · intro z hz
          have hx_Ico : x ∈ Ico u (u + (β⁻¹) ^ n * y) := hcyl ▸ hx_in
          have hz_Ico : z ∈ Ico u (u + (β⁻¹) ^ n * y) := hcyl ▸ hz
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hlen : (β⁻¹) ^ n * y ≤ (β⁻¹) ^ n :=
            mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) n) hy1
          constructor <;> linarith [hx_Ico.1, hx_Ico.2, hz_Ico.1, hz_Ico.2]
      set n₀ : ℕ := Nat.find hex_n
      let w₀ : Fin n₀ → ℕ := fun i ↦ betaDigit β x i.val
      refine ⟨⟨n₀, w₀⟩, ⟨Nat.find_spec hex_n, fun m hm ↦ ?_⟩, ⟨hxS, fun _ ↦ rfl⟩⟩
      exact Nat.find_min hex_n hm
  -- Apply countable additivity of `volume` on `S`.
  have hmeas_cyl : ∀ p ∈ S, MeasurableSet (betaCylinder β p.2) := fun p _ ↦
    measurableSet_betaCylinder β p.2
  rw [← hunion, Set.inter_iUnion₂, measure_biUnion (to_countable S) hdisj hmeas_cyl]
  have hle_sum : ∑' p : S, volume (A ∩ betaCylinder β p.1.2) ≤
      volume (⋃ p ∈ S, A ∩ betaCylinder β p.2) := by
    rw [show (⋃ p ∈ S, A ∩ betaCylinder β p.2) = ⋃ p : S, A ∩ betaCylinder β p.1.2 by
      ext x; simp]
    -- Disjoint sets separated by measurable `betaCylinder β p.1.2` have additive `volume`.
    have hle_fin : ∀ F : Finset S,
        ∑ p ∈ F, volume (A ∩ betaCylinder β p.1.2) ≤
          volume (⋃ p : S, A ∩ betaCylinder β p.1.2) := by
      intro F
      calc
        ∑ p ∈ F, volume (A ∩ betaCylinder β p.1.2)
            = volume (⋃ p ∈ F, A ∩ betaCylinder β p.1.2) := by
              have hdisjF : (↑F : Set S).PairwiseDisjoint (fun p : S ↦ betaCylinder β p.1.2) := by
                intro p _ q _ hpq
                exact hdisj p.property q.property (fun h ↦ hpq (Subtype.ext h))
              rw [← Set.inter_iUnion₂]
              -- Prove by Finset induction using Carathéodory additivity of `betaCylinder`.
              induction F using Finset.induction_on with
              | empty => simp
              | @insert a F' ha ihF =>
                have hdisj_a :
                    Disjoint (betaCylinder β a.1.2) (⋃ p ∈ F', betaCylinder β p.1.2) := by
                  rw [Set.disjoint_iUnion₂_right]
                  intro p hp
                  exact hdisj a.property p.property (fun h ↦ ha (Subtype.ext h ▸ hp))
                have hdisj'F : (↑F' : Set S).PairwiseDisjoint (fun p : S ↦ betaCylinder β p.1.2) :=
                  fun p hp q hq hpq ↦ hdisjF (Finset.mem_insert_of_mem hp)
                    (Finset.mem_insert_of_mem hq) hpq
                rw [Finset.sum_insert ha, ihF hdisj'F, Finset.set_biUnion_insert,
                  Set.inter_union_distrib_left]
                have hcara := measure_inter_add_sdiff (μ := volume)
                  (A ∩ betaCylinder β a.1.2 ∪ A ∩ ⋃ p ∈ F', betaCylinder β p.1.2)
                  (measurableSet_betaCylinder β a.1.2)
                have h1 : (A ∩ betaCylinder β a.1.2 ∪ A ∩ ⋃ p ∈ F', betaCylinder β p.1.2) ∩
                    betaCylinder β a.1.2 = A ∩ betaCylinder β a.1.2 := by
                  ext x
                  simp only [mem_inter_iff, mem_union]
                  constructor
                  · rintro ⟨⟨hxA, hxC⟩ | ⟨hxA, hxU'⟩, hxa⟩
                    · exact ⟨hxA, hxa⟩
                    · exact False.elim (Set.disjoint_left.mp hdisj_a hxa hxU')
                  · rintro ⟨hxA, hxa⟩
                    exact ⟨Or.inl ⟨hxA, hxa⟩, hxa⟩
                have h2 : (A ∩ betaCylinder β a.1.2 ∪ A ∩ ⋃ p ∈ F', betaCylinder β p.1.2) \
                    betaCylinder β a.1.2 = A ∩ ⋃ p ∈ F', betaCylinder β p.1.2 := by
                  ext x
                  simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
                  constructor
                  · rintro ⟨⟨_, hxC⟩ | ⟨hxA, hxU'⟩, hna⟩
                    · exact False.elim (hna hxC)
                    · exact ⟨hxA, hxU'⟩
                  · rintro ⟨hxA, hxU'⟩
                    exact ⟨Or.inr ⟨hxA, hxU'⟩, fun hxa ↦ Set.disjoint_left.mp hdisj_a hxa hxU'⟩
                rw [h1, h2] at hcara
                exact hcara
        _ ≤ volume (⋃ p : S, A ∩ betaCylinder β p.1.2) := by
              refine volume.mono ?_
              intro x hx
              simp only [mem_iUnion, exists_prop] at hx ⊢
              rcases hx with ⟨p, _, hxp⟩
              exact ⟨p, hxp⟩
    rw [tsum_eq_iSup_sum]
    exact iSup_le hle_fin
  rw [← ENNReal.tsum_mul_left]
  exact le_trans (tsum_le_tsum (fun p : S ↦
    volume_inter_betaCylinder_ge_of_invariant hβ hAinv p.1.2)) hle_sum

/-- For every `β > 1`, `T_β` is ergodic with respect to the Parry measure `μ_β`. -/
theorem ergodic_betaTransform_parryMeasure {β : ℝ} (hβ : 1 < β) :
    Ergodic (betaTransform β) (parryMeasure β) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hmp := measurePreserving_betaTransform_parryMeasure hβ
  refine Ergodic.of_preimage_eq hmp fun A hAm hAinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  -- Show `volume (A ∩ seedSpace) = 0` or `volume (Aᶜ ∩ seedSpace) = 0`.
  set E : Set ℝ := Aᶜ ∩ seedSpace
  have hEm : MeasurableSet E := hAm.compl.inter measurableSet_seedSpace
  have hE_fin : volume E ≠ ∞ := by
    have hle : volume E ≤ volume seedSpace := volume.mono Set.inter_subset_right
    have hseed_eq : seedSpace = Ico (0 : ℝ) 1 := by ext x; exact mem_seedSpace
    have hvol1 : volume seedSpace = 1 := by rw [hseed_eq]; simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hvol1 ▸ hle)
  have hprod_zero : ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume E = 0 := by
    by_contra hne
    rcases hEm.exists_isOpen_sdiff_lt hE_fin hne with ⟨U, hEU, hUo, _, hUdiff⟩
    have hsub1 : A ∩ (U ∩ seedSpace) ⊆ U \ E := by
      intro x ⟨hxA, hxU, hxS⟩
      exact ⟨hxU, fun hxE ↦ hxE.1 hxA⟩
    have hsub2 : E ⊆ U ∩ seedSpace := fun x hx ↦ ⟨hEU hx, hx.2⟩
    have hineq : ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume E ≤ volume (U \ E) :=
      calc
        ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume E
            ≤ ENNReal.ofReal β⁻¹ * volume (A ∩ seedSpace) * volume (U ∩ seedSpace) := by
              gcongr
        _ ≤ volume (A ∩ (U ∩ seedSpace)) :=
              volume_inter_isOpen_ge_of_invariant hβ hAinv hUo
        _ ≤ volume (U \ E) := volume.mono hsub1
    exact not_lt_of_ge hineq hUdiff
  have hβinv_ne : ENNReal.ofReal β⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hβpos)).ne'
  rw [mul_assoc, mul_eq_zero] at hprod_zero
  rcases mul_eq_zero.mp (hprod_zero.resolve_left hβinv_ne) with hA0 | hE0
  · left
    exact ae_eq_empty.mpr ((parryMeasure_eq_zero_iff_volume_inter_eq_zero hβ hAm).mpr hA0)
  · right
    exact ae_eq_univ.mpr ((parryMeasure_eq_zero_iff_volume_inter_eq_zero hβ hAm.compl).mpr hE0)

/-- **Theorem 2.3** (`main.tex:119-121`): For every `β ∈ ℬ`, `T_β` is ergodic with respect to
the Parry measure `μ_β`. -/
theorem theorem_2_3_ergodic {β : ℝ} (hβ : β ∈ betaParamSpace) :
    Ergodic (betaTransform β) (parryMeasure β) :=
  ergodic_betaTransform_parryMeasure (betaParamSpace_one_lt hβ)

/-! ### Part 4: Transfer to `SeedSpace = [0, 1)` and Poincaré recurrence for dyadic sets -/

theorem map_parryMeasureOnX_val (β : ℝ) :
    (parryMeasureOnX β).map Subtype.val = parryMeasure β := by
  rw [parryMeasureOnX_eq_comap,
    map_comap_subtype_coe measurableSet_seedSpace]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (parryMeasure_compl_seedSpace β))

theorem measurePreserving_subtypeVal_parryMeasure (β : ℝ) :
    MeasurePreserving (Subtype.val : SeedSpace → ℝ) (parryMeasureOnX β) (parryMeasure β) :=
  ⟨measurable_subtype_coe, map_parryMeasureOnX_val β⟩

theorem parryMeasureOnX_isProbabilityMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryMeasureOnX β) := by
  have := parryMeasure_isProbabilityMeasure hβ
  refine ⟨?_⟩
  have h := map_parryMeasureOnX_val β
  have huniv : ((parryMeasureOnX β).map Subtype.val) Set.univ = 1 := by
    rw [h]; exact measure_univ
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at huniv

theorem ergodic_betaTransformOnX_parryMeasureOnX {β : ℝ} (hβ : 1 < β) :
    Ergodic (betaTransformOnX β) (parryMeasureOnX β) := by
  have herg := ergodic_betaTransform_parryMeasure hβ
  have hmp_onX :
      MeasurePreserving (betaTransformOnX β) (parryMeasureOnX β) (parryMeasureOnX β) := by
    refine ⟨measurable_betaTransformOnX β, ?_⟩
    have hEmb : MeasurableEmbedding (Subtype.val : SeedSpace → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_seedSpace
    rw [← hEmb.map_injective.eq_iff, Measure.map_map measurable_subtype_coe
      (measurable_betaTransformOnX β)]
    have hcomp : Subtype.val ∘ betaTransformOnX β = betaTransform β ∘ Subtype.val := by
      ext x; exact betaTransformOnX_val β x
    rw [hcomp, ← Measure.map_map (measurable_betaTransform β) measurable_subtype_coe,
      map_parryMeasureOnX_val, herg.map_eq]
  refine Ergodic.of_preimage_eq hmp_onX fun s hs hsinv ↦ ?_
  have hEmb : MeasurableEmbedding (Subtype.val : SeedSpace → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_seedSpace
  set t : Set ℝ := Subtype.val '' s
  have htm : MeasurableSet t := hEmb.measurableSet_image.mpr hs
  have ht_ae : betaTransform β ⁻¹' t =ᵐ[parryMeasure β] t := by
    have hmem_ae : ∀ᵐ x ∂(parryMeasure β), x ∈ seedSpace :=
      ae_iff.mpr (parryMeasure_compl_seedSpace β)
    filter_upwards [hmem_ae] with x hx
    constructor
    · intro hpre
      rcases hpre with ⟨y, hys, hy_eq⟩
      have hsub : betaTransformOnX β ⟨x, hx⟩ = y :=
        Subtype.ext ((betaTransformOnX_val β ⟨x, hx⟩).trans hy_eq.symm)
      have hx_in : (⟨x, hx⟩ : SeedSpace) ∈ s := by
        rw [← hsinv]
        change betaTransformOnX β ⟨x, hx⟩ ∈ s
        rwa [hsub]
      exact ⟨⟨x, hx⟩, hx_in, rfl⟩
    · rintro ⟨y, hys, rfl⟩
      have hy' : betaTransformOnX β y ∈ s := by
        have hy_pre : y ∈ betaTransformOnX β ⁻¹' s := hsinv.symm ▸ hys
        exact hy_pre
      exact ⟨betaTransformOnX β y, hy', betaTransformOnX_val β y⟩
  rw [eventuallyEmptyOrUniv_iff']
  rcases herg.ae_empty_or_univ htm.nullMeasurableSet ht_ae with h0 | h1
  · left
    rw [ae_eq_empty] at h0 ⊢
    have hpre_eq : (Subtype.val : SeedSpace → ℝ) ⁻¹' t = s :=
      Set.preimage_image_eq s Subtype.val_injective
    rw [← hpre_eq, ← Measure.map_apply measurable_subtype_coe htm, map_parryMeasureOnX_val]
    exact h0
  · right
    rw [ae_eq_univ] at h1 ⊢
    have hpre_eq : (Subtype.val : SeedSpace → ℝ) ⁻¹' tᶜ = sᶜ := by
      rw [Set.preimage_compl, Set.preimage_image_eq s Subtype.val_injective]
    rw [← hpre_eq, ← Measure.map_apply measurable_subtype_coe htm.compl, map_parryMeasureOnX_val]
    exact h1

/-- **Theorem 2.3 on `SeedSpace = [0, 1)`** (`main.tex:119-121`): For every `β ∈ ℬ`, the
restricted system `([0, 1), T_β)` is ergodic with respect to the Parry measure `μ_β`. -/
theorem theorem_2_3_ergodic_onX {β : ℝ} (hβ : β ∈ betaParamSpace) :
    Ergodic (betaTransformOnX β) (parryMeasureOnX β) :=
  ergodic_betaTransformOnX_parryMeasureOnX (betaParamSpace_one_lt hβ)

/-- Ergodicity + Poincaré recurrence: for every `β > 1` and every measurable set `C` with
`μ_β(C) > 0`, `μ_β`-almost every seed `x₀` visits `C` infinitely often (`main.tex:154-163`). -/
theorem ae_frequently_mem_of_parryMeasure_pos {β : ℝ} (hβ : 1 < β) {C : Set ℝ}
    (hCm : MeasurableSet C) (hC : 0 < parryMeasure β C) :
    ∀ᵐ x₀ ∂(parryMeasure β), ∀ N : ℕ, ∃ m > N, (betaTransform β)^[m] x₀ ∈ C := by
  have := parryMeasure_isProbabilityMeasure hβ
  have herg := ergodic_betaTransform_parryMeasure hβ
  have hcons : Conservative (betaTransform β) (parryMeasure β) :=
    herg.toMeasurePreserving.conservative
  let S : Set ℝ := {x : ℝ | ∃ᶠ m in atTop, (betaTransform β)^[m] x ∈ C}
  have hSm : MeasurableSet S := by
    have heq : S = ⋂ N : ℕ, ⋃ m : ℕ, ⋃ (_ : N ≤ m), (betaTransform β)^[m] ⁻¹' C := by
      ext x
      simp [S, Filter.frequently_atTop]
    rw [heq]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact hCm.preimage ((measurable_betaTransform β).iterate m)
  have hSinv : betaTransform β ⁻¹' S = S := by
    ext x
    simp only [mem_preimage, S, mem_ofPred_eq, Filter.frequently_atTop]
    constructor
    · intro h N
      rcases h N with ⟨m, hmN, hmem⟩
      refine ⟨m + 1, by omega, ?_⟩
      rwa [Function.iterate_succ_apply]
    · intro h N
      rcases h (N + 1) with ⟨m, hmN, hmem⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      refine ⟨k, by omega, ?_⟩
      rwa [Function.iterate_succ_apply] at hmem
  have hC_sub_ae : C ≤ᵐ[parryMeasure β] S := by
    have hrec := hcons.ae_mem_imp_frequently_image_mem hCm.nullMeasurableSet
    exact hrec
  have hS_ne_zero : parryMeasure β S ≠ 0 := by
    intro h0
    have hC0 : parryMeasure β C = 0 :=
      le_antisymm ((measure_mono_ae hC_sub_ae).trans h0.le) bot_le
    exact hC.ne' hC0
  have hS_ae : ∀ᵐ x₀ ∂(parryMeasure β), x₀ ∈ S := by
    have hSinv_ae : betaTransform β ⁻¹' S =ᵐ[parryMeasure β] S := by
      rw [hSinv]
    rcases herg.ae_empty_or_univ hSm.nullMeasurableSet hSinv_ae with h0 | h1
    · exact False.elim (hS_ne_zero (ae_eq_empty.mp h0))
    · exact ae_eq_univ.mp h1 |> fun h ↦ ae_iff.mpr h
  filter_upwards [hS_ae] with x₀ hx₀ N
  rcases Filter.frequently_atTop.mp hx₀ (N + 1) with ⟨m, hm, hmem⟩
  exact ⟨m, by omega, hmem⟩

end Papers.arxiv_2511_12325
