module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Oscar Morales-Ponce, "Linear
   Search with Probabilistic Detection and Variable Speeds", arXiv:2505.09429,
   https://arxiv.org/abs/2505.09429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09429.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Trajectory Time-Cost Law and Exploration Frontiers

Measure-theoretic foundation for the matching lower bound of Theorem 3 (`main.tex:228-303`) of
arXiv:2505.09429 (*Linear Search with Probabilistic Detection and Variable Speeds*, Jared Coleman
and Oscar Morales-Ponce).

For any deterministic continuous-time trajectory `T : VariableSpeedTrajectory v` (`0 < v ≤ 1`),
we establish the physical displacement-plus-exploration time-cost law
`|pos t₂ - pos t₁| + ((1 - v) / v) * volume (explored t₂ \ explored t₁) ≤ t₂ - t₁`
via Lebesgue differentiation, Lipschitz Hausdorff-measure preservation, and the area/Jacobian
inequality, together with the positive and negative exploration frontiers `uPos`, `uNeg` and their
infimum growth-time properties.

## Main definitions

- `posExt`: globally `1`-Lipschitz extension of `T.pos` to all `t : ℝ`.
- `uPos`, `uNeg`: positive and negative exploration frontiers at time `t`.
- `negTrajectory`: reflection of a `VariableSpeedTrajectory v` across the origin.

## Main results

- `VariableSpeedTrajectory.time_cost_law`: physical displacement-plus-exploration time-cost bound.
- `zero_to_zero_cost`: phase-cost inequality on any zero-to-zero interval `[a, b]`.
- `frontiers_le_volume_explored`: `(uPos T t - 1) + (uNeg T t - 1) ≤ (volume (T.explored t)).toReal`
  for all `t ≥ 0`.
- `pos_sInf_uPos_gt_ge` and `pos_sInf_uNeg_gt_le`: at the infimum time when an exploration frontier
  begins to increase, the trajectory position must reach that frontier.
-/

namespace Papers.arxiv_2505_09429

open MeasureTheory

public section

/-! ### Step 1: Physical Time-Cost Law for Continuous-Time Trajectories -/

private noncomputable def velPos {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) : ℝ :=
  if 0 ≤ t then T.vel t else 0

/-- Globally `1`-Lipschitz extension of `T.pos` to all `t : ℝ` obtained by setting velocity to `0`
on `(-∞, 0)`. -/
public noncomputable def posExt {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, velPos T τ

private lemma measurable_velPos {v : ℝ} (T : VariableSpeedTrajectory v) :
    Measurable (velPos T) :=
  Measurable.ite measurableSet_Ici T.measurable_vel measurable_const

private lemma abs_velPos_le_one {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) :
    |velPos T t| ≤ 1 := by
  unfold velPos
  split_ifs with h
  · exact T.abs_vel_le_one t h
  · simp

private lemma velPos_intervalIntegrable {v : ℝ} (T : VariableSpeedTrajectory v) (a b : ℝ) :
    IntervalIntegrable (velPos T) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  refine MeasureTheory.Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
    (MeasureTheory.integrableOn_const (by simp [Set.uIcc, Real.volume_Icc])) ?_ ?_
  · exact (measurable_velPos T).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs]
    exact abs_velPos_le_one T t

private lemma velPos_locallyIntegrable {v : ℝ} (T : VariableSpeedTrajectory v) :
    LocallyIntegrable (velPos T) volume := by
  intro x
  refine ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  refine MeasureTheory.Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
    (MeasureTheory.integrableOn_const (by simp [Real.volume_Icc])) ?_ ?_
  · exact (measurable_velPos T).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs]
    exact abs_velPos_le_one T t

/-- `posExt T t` coincides with `T.pos t` for all `0 ≤ t`. -/
public theorem posExt_eq_pos {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} (ht : 0 ≤ t) :
    posExt T t = T.pos t := by
  unfold posExt
  rw [VariableSpeedTrajectory.pos_eq_integral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with τ hτ
  rw [Set.uIoc_of_le ht] at hτ
  simp [velPos, le_of_lt hτ.1]

private lemma lipschitzWith_posExt {v : ℝ} (T : VariableSpeedTrajectory v) :
    LipschitzWith 1 (posExt T) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  have hle : ∀ x y : ℝ, x ≤ y → |posExt T y - posExt T x| ≤ y - x := by
    intro x y hxy
    have hsub : posExt T y - posExt T x = ∫ τ in x..y, velPos T τ := by
      unfold posExt
      have := intervalIntegral.integral_add_adjacent_intervals
        (velPos_intervalIntegrable T 0 x) (velPos_intervalIntegrable T x y)
      linarith
    rw [hsub]
    calc |∫ τ in x..y, velPos T τ|
        ≤ ∫ τ in x..y, |velPos T τ| := intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ _ in x..y, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hxy ?_ intervalIntegrable_const ?_
          · exact (velPos_intervalIntegrable T x y).abs
          · intro τ _; exact abs_velPos_le_one T τ
      _ = y - x := by simp
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (posExt T a) (posExt T b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle b a hba

/-- Global continuity of the extended position map `posExt T`. -/
public theorem continuous_posExt {v : ℝ} (T : VariableSpeedTrajectory v) :
    Continuous (posExt T) :=
  (lipschitzWith_posExt T).continuous

/-- Unit-speed Lipschitz bound `|T.pos t₂ - T.pos t₁| ≤ t₂ - t₁` for `0 ≤ t₁ ≤ t₂`. -/
public theorem abs_pos_sub_le_sub {v : ℝ} (T : VariableSpeedTrajectory v)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    |T.pos t₂ - T.pos t₁| ≤ t₂ - t₁ := by
  rw [← posExt_eq_pos T h0, ← posExt_eq_pos T (le_trans h0 h12)]
  have h := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_posExt T) t₂ t₁
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rwa [abs_of_nonneg (sub_nonneg.mpr h12)] at h

private lemma volume_image_eq_zero_of_lipschitzWith_one {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) {N : Set ℝ} (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  rw [← MeasureTheory.hausdorffMeasure_real] at hN ⊢
  have hle := hf.hausdorffMeasure_image_le (d := (1 : ℝ)) (by norm_num) N
  rw [hN, mul_zero] at hle
  exact le_antisymm hle zero_le

private lemma volume_explored_diff_le {v : ℝ} (T : VariableSpeedTrajectory v)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) :
    volume (T.explored t₂ \ T.explored t₁) ≤
      ENNReal.ofReal v * volume (T.slowTimes ∩ Set.Icc t₁ t₂) := by
  set A : Set ℝ := T.slowTimes ∩ Set.Icc t₁ t₂
  have hA_meas : MeasurableSet A := T.measurableSet_slowTimes.inter measurableSet_Icc
  have hsub : T.explored t₂ \ T.explored t₁ ⊆ posExt T '' A := by
    intro y ⟨hy2, hnot⟩
    rw [VariableSpeedTrajectory.mem_explored_iff] at hy2
    obtain ⟨s, hs, hs0, hs2, rfl⟩ := hy2
    have hs1 : t₁ < s := by
      by_contra hle
      exact hnot ((VariableSpeedTrajectory.mem_explored_iff T t₁ _).mpr
        ⟨s, hs, hs0, not_lt.mp hle, rfl⟩)
    exact ⟨s, ⟨hs, le_of_lt hs1, hs2⟩, posExt_eq_pos T hs0⟩
  have hae : ∀ᵐ t ∂volume, HasDerivAt (posExt T) (velPos T t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (velPos_locallyIntegrable T)] with t ht
    exact ht 0
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hae
  have hsplit : posExt T '' A ⊆ posExt T '' (A \ N) ∪ posExt T '' N := by
    rintro y ⟨s, hsA, rfl⟩
    by_cases hsN : s ∈ N
    · exact Or.inr ⟨s, hsN, rfl⟩
    · exact Or.inl ⟨s, ⟨hsA, hsN⟩, rfl⟩
  have hnull : volume (posExt T '' N) = 0 :=
    volume_image_eq_zero_of_lipschitzWith_one (lipschitzWith_posExt T) hN_zero
  have hmain : volume (posExt T '' (A \ N)) ≤ ENNReal.ofReal v * volume (A \ N) := by
    let f' : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (velPos T t)
    have hf' : ∀ t ∈ A \ N, HasFDerivWithinAt (posExt T) (f' t) (A \ N) t := by
      intro t ht
      have hderiv : HasDerivAt (posExt T) (velPos T t) t := by
        by_contra hnot
        exact ht.2 (hN_sub hnot)
      exact hderiv.hasFDerivAt.hasFDerivWithinAt
    have hjac := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume)
      (hA_meas.diff hN_meas) hf'
    refine le_trans hjac ?_
    calc ∫⁻ t in A \ N, ENNReal.ofReal |LinearMap.det (f' t : ℝ →ₗ[ℝ] ℝ)| ∂volume
        ≤ ∫⁻ _ in A \ N, ENNReal.ofReal v ∂volume := by
          refine MeasureTheory.setLIntegral_mono_ae (by fun_prop) ?_
          filter_upwards with t ht
          have hdet : LinearMap.det (f' t : ℝ →ₗ[ℝ] ℝ) = velPos T t := by
            have hlin : (f' t : ℝ →ₗ[ℝ] ℝ) = velPos T t • LinearMap.id := by
              ext; simp [f']
            rw [hlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self ℝ, pow_one, mul_one]
          rw [hdet]
          have ht0 : 0 ≤ t := le_trans h0 ht.1.2.1
          have hle : |velPos T t| ≤ v := by
            simp only [velPos, ht0, ↓reduceIte]
            exact T.abs_vel_le_slow t ht.1.1 ht0
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal v * volume (A \ N) := by
          rw [MeasureTheory.setLIntegral_const]
  calc volume (T.explored t₂ \ T.explored t₁)
      ≤ volume (posExt T '' A) := measure_mono hsub
    _ ≤ volume (posExt T '' (A \ N) ∪ posExt T '' N) := measure_mono hsplit
    _ ≤ volume (posExt T '' (A \ N)) + volume (posExt T '' N) := measure_union_le _ _
    _ = volume (posExt T '' (A \ N)) := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal v * volume (A \ N) := hmain
    _ ≤ ENNReal.ofReal v * volume A :=
        mul_le_mul_of_nonneg_left (measure_mono Set.sdiff_subset) zero_le

private lemma abs_pos_sub_le_slow_credit {v : ℝ}
    (T : VariableSpeedTrajectory v) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    |T.pos t₂ - T.pos t₁| ≤
      (t₂ - t₁) - (1 - v) * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := by
  have hsub : T.pos t₂ - T.pos t₁ = ∫ τ in Set.Ioc t₁ t₂, velPos T τ := by
    rw [← posExt_eq_pos T h0, ← posExt_eq_pos T (le_trans h0 h12)]
    have hdiff : posExt T t₂ - posExt T t₁ = ∫ τ in t₁..t₂, velPos T τ := by
      unfold posExt
      have := intervalIntegral.integral_add_adjacent_intervals
        (velPos_intervalIntegrable T 0 t₁) (velPos_intervalIntegrable T t₁ t₂)
      linarith
    rw [hdiff, intervalIntegral.integral_of_le h12]
  have hint_abs : IntegrableOn (fun τ ↦ |velPos T τ|) (Set.Ioc t₁ t₂) volume :=
    ((velPos_intervalIntegrable T t₁ t₂).abs.1)
  have hvol_Ioc_ne : volume (Set.Ioc t₁ t₂) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc t₁ t₂) volume :=
    integrableOn_const hvol_Ioc_ne
  have hint_ind : IntegrableOn
      (fun τ ↦ (1 - v) * T.slowTimes.indicator (fun _ : ℝ ↦ (1 : ℝ)) τ) (Set.Ioc t₁ t₂) volume :=
    ((integrableOn_const hvol_Ioc_ne).indicator T.measurableSet_slowTimes).const_mul (1 - v)
  have hle_pt : ∀ τ ∈ Set.Ioc t₁ t₂,
      |velPos T τ| ≤ 1 - (1 - v) * T.slowTimes.indicator (fun _ : ℝ ↦ (1 : ℝ)) τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := le_trans h0 (le_of_lt hτ.1)
    by_cases hs : τ ∈ T.slowTimes
    · rw [Set.indicator_of_mem hs]
      have : |velPos T τ| ≤ v := by
        simp only [velPos, hτ0, ↓reduceIte]
        exact T.abs_vel_le_slow τ hs hτ0
      linarith
    · rw [Set.indicator_of_notMem hs]
      have := abs_velPos_le_one T τ
      linarith
  have hvol_eq : volume (T.slowTimes ∩ Set.Ioc t₁ t₂) = volume (T.slowTimes ∩ Set.Icc t₁ t₂) := by
    refine le_antisymm (measure_mono (Set.inter_subset_inter_right _ Set.Ioc_subset_Icc_self)) ?_
    have hsub' : T.slowTimes ∩ Set.Icc t₁ t₂ ⊆ (T.slowTimes ∩ Set.Ioc t₁ t₂) ∪ {t₁} := by
      rintro τ ⟨hs, h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hs, hlt, h2⟩
    calc volume (T.slowTimes ∩ Set.Icc t₁ t₂)
        ≤ volume ((T.slowTimes ∩ Set.Ioc t₁ t₂) ∪ {t₁}) := measure_mono hsub'
      _ ≤ volume (T.slowTimes ∩ Set.Ioc t₁ t₂) + volume ({t₁} : Set ℝ) := measure_union_le _ _
      _ = volume (T.slowTimes ∩ Set.Ioc t₁ t₂) := by simp
  have hint_eval : ∫ τ in Set.Ioc t₁ t₂,
      (1 - (1 - v) * T.slowTimes.indicator (fun _ : ℝ ↦ (1 : ℝ)) τ) =
      (t₂ - t₁) - (1 - v) * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := by
    rw [MeasureTheory.integral_sub hint_const hint_ind,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_indicator T.measurableSet_slowTimes,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      Set.inter_comm (Set.Ioc t₁ t₂) T.slowTimes, hvol_eq,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)]
  calc |T.pos t₂ - T.pos t₁|
      = |∫ τ in Set.Ioc t₁ t₂, velPos T τ| := by rw [hsub]
    _ ≤ ∫ τ in Set.Ioc t₁ t₂, |velPos T τ| := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (f := velPos T)
            (μ := volume.restrict (Set.Ioc t₁ t₂))
    _ ≤ ∫ τ in Set.Ioc t₁ t₂,
          (1 - (1 - v) * T.slowTimes.indicator (fun _ : ℝ ↦ (1 : ℝ)) τ) := by
        refine MeasureTheory.setIntegral_mono_on hint_abs (hint_const.sub hint_ind)
          measurableSet_Ioc hle_pt
    _ = (t₂ - t₁) - (1 - v) * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := hint_eval

/-- **Physical time-cost law**: for any `VariableSpeedTrajectory v` (`0 < v ≤ 1`) and any
`0 ≤ t₁ ≤ t₂`, elapsed time `t₂ - t₁` is at least the net displacement `|pos t₂ - pos t₁|` plus
`((1 - v) / v)` times the Lebesgue measure of newly explored points
`explored t₂ \ explored t₁`. -/
public theorem VariableSpeedTrajectory.time_cost_law {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (T : VariableSpeedTrajectory v) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    |T.pos t₂ - T.pos t₁| +
      ((1 - v) / v) * (volume (T.explored t₂ \ T.explored t₁)).toReal ≤ t₂ - t₁ := by
  have hA_fin : volume (T.slowTimes ∩ Set.Icc t₁ t₂) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    simp [Real.volume_Icc]
  have hvol_le := volume_explored_diff_le T (t₂ := t₂) h0
  have htoReal : (volume (T.explored t₂ \ T.explored t₁)).toReal ≤
      v * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := by
    have hmul_ne : ENNReal.ofReal v * volume (T.slowTimes ∩ Set.Icc t₁ t₂) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin
    have h1 := ENNReal.toReal_mono hmul_ne hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hv0)] at h1
  have hcoef : 0 ≤ (1 - v) / v := div_nonneg (by linarith) (le_of_lt hv0)
  have hterm : ((1 - v) / v) * (volume (T.explored t₂ \ T.explored t₁)).toReal ≤
      (1 - v) * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := by
    calc ((1 - v) / v) * (volume (T.explored t₂ \ T.explored t₁)).toReal
        ≤ ((1 - v) / v) * (v * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal) :=
          mul_le_mul_of_nonneg_left htoReal hcoef
      _ = (1 - v) * (volume (T.slowTimes ∩ Set.Icc t₁ t₂)).toReal := by
          have hvne : v ≠ 0 := ne_of_gt hv0
          field_simp [hvne]
  have hdisp := abs_pos_sub_le_slow_credit T h0 h12
  linarith

/-- The explored set at any finite time `t` has finite Lebesgue measure. -/
public theorem volume_explored_ne_top {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) :
    volume (T.explored t) ≠ ⊤ := by
  have hsub : T.explored t ⊆ Set.Icc (-t) t := by
    intro y hy
    rw [VariableSpeedTrajectory.mem_explored_iff] at hy
    obtain ⟨s, _, hs0, hst, rfl⟩ := hy
    have habs : |T.pos s| ≤ t := by
      have h1 := abs_pos_sub_le_sub T le_rfl hs0
      rw [T.pos_zero, sub_zero, sub_zero] at h1
      linarith
    exact abs_le.mp habs
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  simp [Real.volume_Icc]

/-- The explored set at time `0` is contained in `{0}` and has Lebesgue measure `0`. -/
public theorem volume_explored_zero {v : ℝ} (T : VariableSpeedTrajectory v) :
    volume (T.explored 0) = 0 := by
  have hsub : T.explored 0 ⊆ {0} := by
    intro y hy
    rw [VariableSpeedTrajectory.mem_explored_iff] at hy
    obtain ⟨s, _, hs0, hs1, rfl⟩ := hy
    have hs : s = 0 := le_antisymm hs1 hs0
    simp [hs]
  exact le_antisymm (le_trans (measure_mono hsub) (by simp)) zero_le

private lemma toReal_volume_diff_triangle {v : ℝ} (T : VariableSpeedTrajectory v)
    {a b c : ℝ} :
    (volume (T.explored c \ T.explored a)).toReal ≤
      (volume (T.explored b \ T.explored a)).toReal +
        (volume (T.explored c \ T.explored b)).toReal := by
  have hsub : T.explored c \ T.explored a ⊆
      (T.explored b \ T.explored a) ∪ (T.explored c \ T.explored b) := by
    intro y ⟨hyc, hya⟩
    by_cases hyb : y ∈ T.explored b
    · exact Or.inl ⟨hyb, hya⟩
    · exact Or.inr ⟨hyc, hyb⟩
  have hfin1 : volume (T.explored b \ T.explored a) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_explored_ne_top T b) (measure_mono Set.sdiff_subset)
  have hfin2 : volume (T.explored c \ T.explored b) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_explored_ne_top T c) (measure_mono Set.sdiff_subset)
  have h1 : volume (T.explored c \ T.explored a) ≤
      volume (T.explored b \ T.explored a) + volume (T.explored c \ T.explored b) :=
    le_trans (measure_mono hsub) (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
  rwa [ENNReal.toReal_add hfin1 hfin2] at h2

/-- Phase-cost inequality on a zero-to-zero interval `[a, b]`: if `pos a = 0` and `pos b = 0`,
and `mPos, mNeg ∈ [a, b]` with `0 ≤ pos mPos` and `pos mNeg ≤ 0`, then
`2 * (pos mPos - pos mNeg) + ((1 - v) / v) * vol(explored b \ explored a) ≤ b - a`. -/
public theorem zero_to_zero_cost {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (T : VariableSpeedTrajectory v) {a b mPos mNeg : ℝ}
    (ha0 : 0 ≤ a) (hmP : mPos ∈ Set.Icc a b) (hmN : mNeg ∈ Set.Icc a b)
    (hpa : T.pos a = 0) (hpb : T.pos b = 0)
    (hP : 0 ≤ T.pos mPos) (hN : T.pos mNeg ≤ 0) :
    2 * (T.pos mPos + (-T.pos mNeg)) +
      ((1 - v) / v) * (volume (T.explored b \ T.explored a)).toReal ≤ b - a := by
  have hcoef : 0 ≤ (1 - v) / v := div_nonneg (by linarith) (le_of_lt hv0)
  rcases le_total mPos mNeg with hle | hle
  · have hc1 := T.time_cost_law hv0 hv1 ha0 hmP.1
    have hc2 := T.time_cost_law hv0 hv1 (le_trans ha0 hmP.1) hle
    have hc3 := T.time_cost_law hv0 hv1 (le_trans ha0 hmN.1) hmN.2
    have htri1 := toReal_volume_diff_triangle T (a := a) (b := mPos) (c := mNeg)
    have htri2 := toReal_volume_diff_triangle T (a := a) (b := mNeg) (c := b)
    rw [hpa, sub_zero, abs_of_nonneg hP] at hc1
    rw [abs_of_nonpos (by linarith : T.pos mNeg - T.pos mPos ≤ 0)] at hc2
    rw [hpb, zero_sub, abs_neg, abs_of_nonpos hN] at hc3
    have hvol : (volume (T.explored b \ T.explored a)).toReal ≤
        (volume (T.explored mPos \ T.explored a)).toReal +
        (volume (T.explored mNeg \ T.explored mPos)).toReal +
        (volume (T.explored b \ T.explored mNeg)).toReal := by linarith
    have hvol_mul := mul_le_mul_of_nonneg_left hvol hcoef
    linarith
  · have hc1 := T.time_cost_law hv0 hv1 ha0 hmN.1
    have hc2 := T.time_cost_law hv0 hv1 (le_trans ha0 hmN.1) hle
    have hc3 := T.time_cost_law hv0 hv1 (le_trans ha0 hmP.1) hmP.2
    have htri1 := toReal_volume_diff_triangle T (a := a) (b := mNeg) (c := mPos)
    have htri2 := toReal_volume_diff_triangle T (a := a) (b := mPos) (c := b)
    rw [hpa, sub_zero, abs_of_nonpos hN] at hc1
    rw [abs_of_nonneg (by linarith : 0 ≤ T.pos mPos - T.pos mNeg)] at hc2
    rw [hpb, zero_sub, abs_neg, abs_of_nonneg hP] at hc3
    have hvol : (volume (T.explored b \ T.explored a)).toReal ≤
        (volume (T.explored mNeg \ T.explored a)).toReal +
        (volume (T.explored mPos \ T.explored mNeg)).toReal +
        (volume (T.explored b \ T.explored mPos)).toReal := by linarith
    have hvol_mul := mul_le_mul_of_nonneg_left hvol hcoef
    linarith

/-! ### Step 2: Exploration Frontiers `uPos`, `uNeg` and Symmetry -/

/-- Right exploration frontier at time `t`: infimum of unexplored targets `y ≥ 1`. -/
public noncomputable def uPos {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) : ℝ :=
  sInf { y : ℝ | 1 ≤ y ∧ y ∉ T.explored t }

/-- Left exploration frontier at time `t`: infimum of `y ≥ 1` with `-y` unexplored. -/
public noncomputable def uNeg {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) : ℝ :=
  sInf { y : ℝ | 1 ≤ y ∧ -y ∉ T.explored t }

/-- Reflection of a trajectory across the origin (`vel ↦ -vel`). -/
public def negTrajectory {v : ℝ} (T : VariableSpeedTrajectory v) : VariableSpeedTrajectory v where
  vel t := -T.vel t
  slowTimes := T.slowTimes
  measurable_vel := T.measurable_vel.neg
  measurableSet_slowTimes := T.measurableSet_slowTimes
  abs_vel_le_one t ht := by rw [abs_neg]; exact T.abs_vel_le_one t ht
  abs_vel_le_slow t hs ht := by rw [abs_neg]; exact T.abs_vel_le_slow t hs ht

/-- Position of `negTrajectory T` is the negation of `T.pos`. -/
public theorem negTrajectory_pos {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) :
    (negTrajectory T).pos t = -T.pos t := by
  rw [VariableSpeedTrajectory.pos_eq_integral, VariableSpeedTrajectory.pos_eq_integral]
  exact intervalIntegral.integral_neg

private lemma negTrajectory_explored {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) (y : ℝ) :
    y ∈ (negTrajectory T).explored t ↔ -y ∈ T.explored t := by
  simp only [VariableSpeedTrajectory.mem_explored_iff, negTrajectory_pos]
  constructor
  · rintro ⟨s, hs, hs0, hst, hpos⟩
    exact ⟨s, hs, hs0, hst, by linarith⟩
  · rintro ⟨s, hs, hs0, hst, hpos⟩
    exact ⟨s, hs, hs0, hst, by linarith⟩

private lemma negTrajectory_hasCompetitiveRatio {v C : ℝ} {T : VariableSpeedTrajectory v}
    (h : T.HasCompetitiveRatio C) : (negTrajectory T).HasCompetitiveRatio C := by
  rw [VariableSpeedTrajectory.hasCompetitiveRatio_iff] at h ⊢
  intro y hy
  have hy' : 1 ≤ |-y| := by rwa [abs_neg]
  obtain ⟨t, ht0, hmem, hle⟩ := h (-y) hy'
  refine ⟨t, ht0, (negTrajectory_explored T t y).mpr hmem, ?_⟩
  rwa [abs_neg] at hle

private lemma uPos_negTrajectory {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) :
    uPos (negTrajectory T) t = uNeg T t := by
  unfold uPos uNeg
  congr 1; ext y
  simp [negTrajectory_explored]

private lemma uPos_set_nonempty {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} (ht : 0 ≤ t) :
    { y : ℝ | 1 ≤ y ∧ y ∉ T.explored t }.Nonempty := by
  refine ⟨max 1 (t + 1), le_max_left _ _, ?_⟩
  intro hy
  rw [VariableSpeedTrajectory.mem_explored_iff] at hy
  obtain ⟨s, _, hs0, hst, hpos⟩ := hy
  have h1 := abs_pos_sub_le_sub T le_rfl hs0
  rw [T.pos_zero, sub_zero, sub_zero, hpos] at h1
  have hmax : t + 1 ≤ max 1 (t + 1) := le_max_right _ _
  have hpos' : 0 ≤ max 1 (t + 1) := by linarith [le_max_left (1 : ℝ) (t + 1)]
  rw [abs_of_nonneg hpos'] at h1
  linarith

private lemma uPos_set_bddBelow {v : ℝ} (T : VariableSpeedTrajectory v) (t : ℝ) :
    BddBelow { y : ℝ | 1 ≤ y ∧ y ∉ T.explored t } :=
  ⟨1, fun _ hy ↦ hy.1⟩

/-- The positive exploration frontier is always at least `1`. -/
public theorem one_le_uPos {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ uPos T t :=
  le_csInf (uPos_set_nonempty T ht) fun _ hy ↦ hy.1

/-- The negative exploration frontier is always at least `1`. -/
public theorem one_le_uNeg {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ uNeg T t := by
  rw [← uPos_negTrajectory]
  exact one_le_uPos (negTrajectory T) ht

/-- Monotonicity of `uPos T` in time. -/
public theorem uPos_mono {v : ℝ} (T : VariableSpeedTrajectory v)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    uPos T t₁ ≤ uPos T t₂ := by
  refine csInf_le_csInf (uPos_set_bddBelow T t₁) (uPos_set_nonempty T (le_trans h0 h12)) ?_
  intro y ⟨hy1, hynot⟩
  exact ⟨hy1, fun hy1' ↦ hynot (T.explored_mono h12 hy1')⟩

/-- Monotonicity of `uNeg T` in time. -/
public theorem uNeg_mono {v : ℝ} (T : VariableSpeedTrajectory v)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    uNeg T t₁ ≤ uNeg T t₂ := by
  rw [← uPos_negTrajectory, ← uPos_negTrajectory]
  exact uPos_mono (negTrajectory T) h0 h12

/-- Every point in `[1, uPos T t)` has been explored by time `t`. -/
public theorem Ico_subset_explored_pos {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} :
    Set.Ico 1 (uPos T t) ⊆ T.explored t := by
  intro y ⟨hy1, hylt⟩
  by_contra hnot
  exact not_le_of_gt hylt (csInf_le (uPos_set_bddBelow T t) ⟨hy1, hnot⟩)

/-- Every point in `(-uNeg T t, -1]` has been explored by time `t`. -/
public theorem Ioc_subset_explored_neg {v : ℝ} (T : VariableSpeedTrajectory v) {t : ℝ} :
    Set.Ioc (-uNeg T t) (-1) ⊆ T.explored t := by
  intro y ⟨hylt, hy1⟩
  have h1 : 1 ≤ -y := by linarith
  have h2 : -y < uNeg T t := by linarith
  have hmem := Ico_subset_explored_pos (negTrajectory T) (t := t) ⟨h1, by rwa [uPos_negTrajectory]⟩
  have := (negTrajectory_explored T t (-y)).mp hmem
  rwa [neg_neg] at this

/-- Lower bound on the Lebesgue measure of `T.explored t` in terms of `uPos T t` and `uNeg T t`. -/
public theorem frontiers_le_volume_explored {v : ℝ} (T : VariableSpeedTrajectory v)
    {t : ℝ} (ht : 0 ≤ t) :
    (uPos T t - 1) + (uNeg T t - 1) ≤ (volume (T.explored t)).toReal := by
  have hdisj : Disjoint (Set.Ico 1 (uPos T t)) (Set.Ioc (-uNeg T t) (-1)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.1, hy2.2]
  have hsub : Set.Ico 1 (uPos T t) ∪ Set.Ioc (-uNeg T t) (-1) ⊆ T.explored t :=
    Set.union_subset (Ico_subset_explored_pos T) (Ioc_subset_explored_neg T)
  have hvol_union : volume (Set.Ico 1 (uPos T t) ∪ Set.Ioc (-uNeg T t) (-1)) =
      ENNReal.ofReal (uPos T t - 1) + ENNReal.ofReal (uNeg T t - 1) := by
    rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc]
    congr 2
    ring
  have hle : ENNReal.ofReal (uPos T t - 1) + ENNReal.ofReal (uNeg T t - 1) ≤
      volume (T.explored t) := by
    rw [← hvol_union]
    exact measure_mono hsub
  have htoReal := ENNReal.toReal_mono (volume_explored_ne_top T t) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith [one_le_uPos T ht]),
    ENNReal.toReal_ofReal (by linarith [one_le_uNeg T ht])] at htoReal
  exact htoReal

/-- Arbitrarily close above `uPos T t` lies an unexplored positive target. -/
public theorem exists_unexplored_near_uPos {v : ℝ} (T : VariableSpeedTrajectory v)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ y : ℝ, uPos T t ≤ y ∧ y < uPos T t + ε ∧ y ∉ T.explored t := by
  obtain ⟨y, ⟨hy1, hynot⟩, hylt⟩ :=
    exists_lt_of_csInf_lt (uPos_set_nonempty T ht) (lt_add_of_pos_right (uPos T t) hε)
  exact ⟨y, csInf_le (uPos_set_bddBelow T t) ⟨hy1, hynot⟩, hylt, hynot⟩

/-- Arbitrarily close above `uNeg T t` lies `y` with `-y` unexplored. -/
public theorem exists_unexplored_near_uNeg {v : ℝ} (T : VariableSpeedTrajectory v)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ y : ℝ, uNeg T t ≤ y ∧ y < uNeg T t + ε ∧ -y ∉ T.explored t := by
  obtain ⟨y, h1, h2, h3⟩ := exists_unexplored_near_uPos (negTrajectory T) ht hε
  rw [uPos_negTrajectory] at h1 h2
  exact ⟨y, h1, h2, fun hmem ↦ h3 ((negTrajectory_explored T t y).mpr hmem)⟩

/-- Any trajectory with finite competitive ratio `C` drives `uPos T t` to infinity. -/
public theorem uPos_unbounded_of_cr {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) (M : ℝ) :
    ∃ t ≥ 0, M ≤ uPos T t := by
  rw [VariableSpeedTrajectory.hasCompetitiveRatio_iff] at hcr
  have hC0 : 0 ≤ C := by
    obtain ⟨t, ht0, _, hle⟩ := hcr 1 (by norm_num)
    simp only [abs_one, mul_one] at hle
    linarith
  let M' : ℝ := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left _ _
  refine ⟨C * M', mul_nonneg hC0 (by linarith), ?_⟩
  refine le_trans (le_max_right 1 M) ?_
  refine le_csInf (uPos_set_nonempty T (mul_nonneg hC0 (by linarith))) ?_
  intro y ⟨hy1, hynot⟩
  by_contra hlt
  have hlt' : y < M' := lt_of_not_ge hlt
  have hyabs : 1 ≤ |y| := by rwa [abs_of_nonneg (by linarith)]
  obtain ⟨t, ht0, hmem, htle⟩ := hcr y hyabs
  rw [abs_of_nonneg (by linarith)] at htle
  have ht_le : t ≤ C * M' := le_trans htle (mul_le_mul_of_nonneg_left (le_of_lt hlt') hC0)
  exact hynot (T.explored_mono ht_le hmem)

/-- Any trajectory with finite competitive ratio `C` drives `uNeg T t` to infinity. -/
public theorem uNeg_unbounded_of_cr {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) (M : ℝ) :
    ∃ t ≥ 0, M ≤ uNeg T t := by
  obtain ⟨t, ht0, hle⟩ := uPos_unbounded_of_cr (negTrajectory_hasCompetitiveRatio hcr) M
  rw [uPos_negTrajectory] at hle
  exact ⟨t, ht0, hle⟩

/-- If `T.pos < 1` throughout `[a, b]`, then `uPos T` stays constant on `[a, b]`. -/
public theorem uPos_eq_of_pos_lt_one {v : ℝ} (T : VariableSpeedTrajectory v)
    {a b : ℝ} (hab : a ≤ b) (hpos : ∀ t ∈ Set.Icc a b, T.pos t < 1) :
    uPos T b = uPos T a := by
  unfold uPos
  congr 1; ext y
  refine and_congr_right fun hy1 ↦ not_congr ?_
  constructor
  · intro hy
    rw [VariableSpeedTrajectory.mem_explored_iff] at hy
    obtain ⟨s, hs, hs0, hsb, rfl⟩ := hy
    have hsa : s ≤ a := by
      by_contra hlt
      have hmem : s ∈ Set.Icc a b := ⟨le_of_lt (lt_of_not_ge hlt), hsb⟩
      linarith [hpos s hmem]
    exact (VariableSpeedTrajectory.mem_explored_iff T a _).mpr ⟨s, hs, hs0, hsa, rfl⟩
  · exact fun h ↦ T.explored_mono hab h

/-- If `-1 < T.pos` throughout `[a, b]`, then `uNeg T` stays constant on `[a, b]`. -/
public theorem uNeg_eq_of_neg_one_lt_pos {v : ℝ} (T : VariableSpeedTrajectory v)
    {a b : ℝ} (hab : a ≤ b) (hpos : ∀ t ∈ Set.Icc a b, -1 < T.pos t) :
    uNeg T b = uNeg T a := by
  rw [← uPos_negTrajectory, ← uPos_negTrajectory]
  refine uPos_eq_of_pos_lt_one (negTrajectory T) hab fun t ht ↦ ?_
  rw [negTrajectory_pos]
  linarith [hpos t ht]

/-- At the infimum time `t* = inf { t ≥ τ | uPos τ < uPos t }` when `uPos` first strictly increases
after `τ`, the robot must be at position `pos t* ≥ uPos τ ≥ 1`. -/
public theorem pos_sInf_uPos_gt_ge {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) {τ : ℝ} (hτ : 0 ≤ τ) :
    let tStar := sInf { t : ℝ | τ ≤ t ∧ uPos T τ < uPos T t }
    τ ≤ tStar ∧ uPos T τ ≤ T.pos tStar ∧
      ∀ t, τ ≤ t → t < tStar → uPos T t = uPos T τ := by
  set S : Set ℝ := { t : ℝ | τ ≤ t ∧ uPos T τ < uPos T t }
  have hSne : S.Nonempty := by
    obtain ⟨t, ht0, hge⟩ := uPos_unbounded_of_cr hcr (uPos T τ + 1)
    refine ⟨max τ t, le_max_left _ _, ?_⟩
    have := uPos_mono T ht0 (le_max_right τ t)
    linarith
  have hSbdd : BddBelow S := ⟨τ, fun _ ht ↦ ht.1⟩
  set tStar := sInf S
  have hτ_le : τ ≤ tStar := le_csInf hSne fun _ ht ↦ ht.1
  have hconst : ∀ t, τ ≤ t → t < tStar → uPos T t = uPos T τ := by
    intro t h1 h2
    refine le_antisymm ?_ (uPos_mono T hτ h1)
    by_contra hgt
    exact not_le_of_gt h2 (csInf_le hSbdd ⟨h1, lt_of_not_ge hgt⟩)
  have hpos_ge : uPos T τ ≤ T.pos tStar := by
    by_contra hlt
    have hlt' : posExt T tStar < uPos T τ := by
      rw [posExt_eq_pos T (le_trans hτ hτ_le)]
      exact lt_of_not_ge hlt
    -- By continuity of `posExt`, choose `δ > 0` with `posExt t < uPos τ` near `tStar`.
    obtain ⟨δ, hδpos, hball⟩ :=
      Metric.continuousAt_iff.mp (continuous_posExt T).continuousAt
        ((uPos T τ - posExt T tStar) / 2) (by linarith)
    -- Pick `t' ∈ S` with `tStar ≤ t' < tStar + δ`.
    obtain ⟨t', ⟨ht'τ, ht'gt⟩, ht'lt⟩ :=
      exists_lt_of_csInf_lt hSne (lt_add_of_pos_right tStar hδpos)
    let a : ℝ := max τ (tStar - δ / 2)
    have ha_le : a ≤ tStar := max_le hτ_le (by linarith)
    have ha_ge : τ ≤ a := le_max_left _ _
    have hu_a : uPos T a = uPos T τ := by
      by_cases hta : a < tStar
      · exact hconst a ha_ge hta
      · have hta_eq : a = tStar := le_antisymm ha_le (not_lt.mp hta)
        -- If `a = tStar`, then `τ = tStar` (since `tStar - δ/2 < tStar`).
        have hτ_eq : τ = tStar := by
          have : tStar - δ / 2 < tStar := by linarith
          rcases max_choice τ (tStar - δ / 2) with hm | hm
          · rw [← hta_eq]; dsimp only [a]; exact hm.symm
          · linarith
        rw [hta_eq, hτ_eq]
    -- There exists `y ∈ [uPos T τ, uPos T t')` with `y ∉ T.explored a` and `y ∈ T.explored t'`.
    have hε : 0 < uPos T t' - uPos T a := by rw [hu_a]; linarith
    obtain ⟨y, hy_ge, hy_lt, hy_not_a⟩ := exists_unexplored_near_uPos T (le_trans hτ ha_ge) hε
    have hy1 : 1 ≤ y := le_trans (one_le_uPos T (le_trans hτ ha_ge)) hy_ge
    have hy_in_t' : y ∈ T.explored t' :=
      Ico_subset_explored_pos T ⟨hy1, by linarith⟩
    rw [VariableSpeedTrajectory.mem_explored_iff] at hy_in_t'
    obtain ⟨s, hs_slow, hs0, hst', hspos⟩ := hy_in_t'
    have hsa : a < s := by
      by_contra hle
      exact hy_not_a ((VariableSpeedTrajectory.mem_explored_iff T a _).mpr
        ⟨s, hs_slow, hs0, not_lt.mp hle, hspos⟩)
    have hdist : dist s tStar < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha2 : tStar - δ / 2 ≤ a := le_max_right _ _
      constructor <;> linarith
    have hpb := hball hdist
    rw [Real.dist_eq, posExt_eq_pos T hs0, hspos] at hpb
    have hle_y : posExt T tStar + (uPos T τ - posExt T tStar) / 2 > y := by
      linarith [(abs_lt.mp hpb).2]
    rw [hu_a] at hy_ge
    linarith
  exact ⟨hτ_le, hpos_ge, hconst⟩

/-- Symmetric counterpart of `pos_sInf_uPos_gt_ge` for the negative exploration frontier `uNeg`. -/
public theorem pos_sInf_uNeg_gt_le {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) {τ : ℝ} (hτ : 0 ≤ τ) :
    let tStar := sInf { t : ℝ | τ ≤ t ∧ uNeg T τ < uNeg T t }
    τ ≤ tStar ∧ T.pos tStar ≤ -uNeg T τ ∧
      ∀ t, τ ≤ t → t < tStar → uNeg T t = uNeg T τ := by
  have h := pos_sInf_uPos_gt_ge (negTrajectory_hasCompetitiveRatio hcr) hτ
  simp only [uPos_negTrajectory, negTrajectory_pos] at h
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

end

end Papers.arxiv_2505_09429
