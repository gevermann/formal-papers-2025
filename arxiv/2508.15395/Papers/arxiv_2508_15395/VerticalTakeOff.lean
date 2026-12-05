module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_15395.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertical Take-off Minimum-Time Optimality, Achievability, and Feasibility

Formalization of the vertical take-off minimum-time lower bound, bang-cruise trajectory
achievability, and quadratic acceleration feasibility necessity from Section 3.2 of Liu, Pan,
Tan, Zhong, and Chen (`arXiv:2508.15395v1`),
proved under standard Lean axioms.

## Main declarations

- `verticalTakeOffEndTime`, `verticalTakeOffEndTime_def`, `verticalTakeOffEndTime_eq_simplified`:
  minimum vertical take-off completion time `t_v` and its algebraic simplification.
- `IsVerticalTakeOffTrajectory`, `isVerticalTakeOffTrajectory_def`: admissibility predicate for
  piecewise-differentiable vertical ascent trajectories `(z, vz, F)` on `[t₀, t_v]`.
- `t0_lt_verticalTakeOffEndTime`: strict positivity of the vertical take-off duration.
- `verticalTakeOffEndTime_le_of_admissible`: minimum-time lower bound across all admissible
  vertical take-off trajectories.
- `exists_optimal_verticalTakeOffTrajectory`: constructive bang-cruise achievability at
  `verticalTakeOffEndTime` under `E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g)`.
- `quad_condition_of_isVerticalTakeOffTrajectory`: converse necessity of the quadratic
  acceleration distance bound for any admissible vertical take-off trajectory.
-/

public section

namespace Papers.arxiv_2508_15395

private lemma ite_pos' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_neg' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := by split_ifs; rfl

private lemma integral_eq_sub_of_hasDerivAt_sdiff_finset {f f' : ℝ → ℝ} {S : Finset ℝ}
    {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' MeasureTheory.volume a b) :
    ∫ t in a..b, f' t = f b - f a := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun t ht ↦ hderiv t ⟨ht, by simp⟩) hint
  | @insert c S _ ih =>
      by_cases hc_in : c ∈ Set.Ioo a b
      · have hac := hc_in.1.le; have hcb := hc_in.2.le
        have hsL : Set.uIcc a c ⊆ Set.uIcc a b :=
          (Set.uIcc_of_le hac).symm ▸ (Set.uIcc_of_le hab).symm ▸ Set.Icc_subset_Icc le_rfl hcb
        have hsR : Set.uIcc c b ⊆ Set.uIcc a b :=
          (Set.uIcc_of_le hcb).symm ▸ (Set.uIcc_of_le hab).symm ▸ Set.Icc_subset_Icc hac le_rfl
        have h1 := ih hac (hcont.mono (Set.Icc_subset_Icc le_rfl hcb)) (fun t ht ↦ hderiv t
          ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 hcb⟩, fun hm ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | hm'
            · exact lt_irrefl _ ht.1.2
            · exact ht.2 hm'⟩) (hint.mono_set hsL)
        have h2 := ih hcb (hcont.mono (Set.Icc_subset_Icc hac le_rfl)) (fun t ht ↦ hderiv t
          ⟨⟨lt_of_le_of_lt hac ht.1.1, ht.1.2⟩, fun hm ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | hm'
            · exact lt_irrefl _ ht.1.1
            · exact ht.2 hm'⟩) (hint.mono_set hsR)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsL)
          (hint.mono_set hsR), h1, h2]; ring
      · exact ih hab hcont (fun t ht ↦ hderiv t ⟨ht.1, fun hm ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | hm'
          · exact hc_in ht.1
          · exact ht.2 hm'⟩) hint

private lemma continuousOn_concat {f₁ f₂ : ℝ → ℝ} {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hc₁ : ContinuousOn f₁ (Set.Icc t₀ t₁)) (hc₂ : ContinuousOn f₂ (Set.Icc t₁ t₂))
    (hmatch : f₁ t₁ = f₂ t₁) :
    ContinuousOn (fun t ↦ if t ≤ t₁ then f₁ t else f₂ t) (Set.Icc t₀ t₂) := by
  rw [(Set.Icc_union_Icc_eq_Icc h01 h12).symm]
  exact ContinuousOn.union_of_isClosed (hc₁.congr fun t ht ↦ ite_pos' ht.2)
    (hc₂.congr fun t ht ↦ (eq_or_lt_of_le ht.1).elim
      (fun h ↦ h ▸ (ite_pos' le_rfl).trans hmatch) (fun h ↦ ite_neg' (not_le.mpr h)))
    isClosed_Icc isClosed_Icc

/-- Minimum end time `t_v` of the vertical take-off phase starting at `t₀`, computed as the
duration of full-thrust acceleration to `v_TOSS` plus constant-speed ascent correction to altitude
`L_d`. -/
@[expose] noncomputable def verticalTakeOffEndTime
    (G : CorridorGeometry) (E : EvtolVehicle) (t₀ : ℝ) : ℝ :=
  t₀ + E.m * E.v_TOSS / (E.F_max - E.m * E.g) + G.L_d / E.v_TOSS -
    E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g))

/-- Definitional expansion of `verticalTakeOffEndTime`. -/
theorem verticalTakeOffEndTime_def (G : CorridorGeometry) (E : EvtolVehicle) (t₀ : ℝ) :
    verticalTakeOffEndTime G E t₀ =
      t₀ + E.m * E.v_TOSS / (E.F_max - E.m * E.g) + G.L_d / E.v_TOSS -
        E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) := rfl

/-- Simplified algebraic form of `verticalTakeOffEndTime`. -/
theorem verticalTakeOffEndTime_eq_simplified (G : CorridorGeometry) (E : EvtolVehicle) (t₀ : ℝ) :
    verticalTakeOffEndTime G E t₀ =
      t₀ + G.L_d / E.v_TOSS + E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) := by
  rw [verticalTakeOffEndTime_def]
  by_cases h : E.F_max - E.m * E.g = 0 <;> [simp [h]; (field_simp [h]; ring)]

/-- Admissibility predicate for a vertical take-off trajectory `(z, vz, F)` on `[t₀, t_v]`
ascending from `(0, 0)` to transition altitude `G.L_d` at safety speed `E.v_TOSS` under bounded
speed `0 ≤ vz ≤ E.v_TOSS` and thrust `0 ≤ F ≤ E.F_max`. -/
@[expose] def IsVerticalTakeOffTrajectory (G : CorridorGeometry) (E : EvtolVehicle)
    (t₀ t_v : ℝ) (z vz F : ℝ → ℝ) : Prop :=
  t₀ ≤ t_v ∧ ContinuousOn z (Set.Icc t₀ t_v) ∧ ContinuousOn vz (Set.Icc t₀ t_v) ∧
  (∃ S : Finset ℝ, ∀ t ∈ Set.Ioo t₀ t_v \ (S : Set ℝ),
    HasDerivAt z (vz t) t ∧ HasDerivAt vz (F t / E.m - E.g) t) ∧
  IntervalIntegrable vz MeasureTheory.volume t₀ t_v ∧
  IntervalIntegrable (fun t ↦ F t / E.m - E.g) MeasureTheory.volume t₀ t_v ∧
  (∀ t ∈ Set.Icc t₀ t_v, 0 ≤ vz t ∧ vz t ≤ E.v_TOSS ∧ 0 ≤ F t ∧ F t ≤ E.F_max) ∧
  z t₀ = 0 ∧ vz t₀ = 0 ∧ z t_v = G.L_d ∧ vz t_v = E.v_TOSS

/-- Definitional expansion of `IsVerticalTakeOffTrajectory`. -/
theorem isVerticalTakeOffTrajectory_def (G : CorridorGeometry) (E : EvtolVehicle)
    (t₀ t_v : ℝ) (z vz F : ℝ → ℝ) :
    IsVerticalTakeOffTrajectory G E t₀ t_v z vz F ↔
      t₀ ≤ t_v ∧ ContinuousOn z (Set.Icc t₀ t_v) ∧ ContinuousOn vz (Set.Icc t₀ t_v) ∧
      (∃ S : Finset ℝ, ∀ t ∈ Set.Ioo t₀ t_v \ (S : Set ℝ),
        HasDerivAt z (vz t) t ∧ HasDerivAt vz (F t / E.m - E.g) t) ∧
      IntervalIntegrable vz MeasureTheory.volume t₀ t_v ∧
      IntervalIntegrable (fun t ↦ F t / E.m - E.g) MeasureTheory.volume t₀ t_v ∧
      (∀ t ∈ Set.Icc t₀ t_v, 0 ≤ vz t ∧ vz t ≤ E.v_TOSS ∧ 0 ≤ F t ∧ F t ≤ E.F_max) ∧
      z t₀ = 0 ∧ vz t₀ = 0 ∧ z t_v = G.L_d ∧ vz t_v = E.v_TOSS := Iff.rfl

/-- Under well-formed geometry and vehicle parameters, `verticalTakeOffEndTime G E t₀` is strictly
greater than the take-off start time `t₀`. -/
theorem t0_lt_verticalTakeOffEndTime {G : CorridorGeometry} {E : EvtolVehicle} (t₀ : ℝ)
    (hG : IsWellFormedGeometry G) (hE : IsWellFormedEvtolVehicle E) :
    t₀ < verticalTakeOffEndTime G E t₀ := by
  rcases (isWellFormedEvtolVehicle_iff E).mp hE with ⟨⟨hm, _, _, _⟩, hv, _, _, hmg⟩
  have hLd : 0 < G.L_d := ((isWellFormedGeometry_def G).mp hG).1
  rw [verticalTakeOffEndTime_eq_simplified]
  linarith [div_pos hLd hv, div_pos (mul_pos hm hv) (by linarith : 0 < 2 * (E.F_max - E.m * E.g))]

/-- **Vertical take-off minimum-time lower bound**: under well-formed vehicle limits, every
admissible vertical take-off trajectory finishes at time `t_v ≥ verticalTakeOffEndTime G E t₀`. -/
theorem verticalTakeOffEndTime_le_of_admissible {G : CorridorGeometry} {E : EvtolVehicle}
    {t₀ t_v : ℝ} {z vz F : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E)
    (hadm : IsVerticalTakeOffTrajectory G E t₀ t_v z vz F) :
    verticalTakeOffEndTime G E t₀ ≤ t_v := by
  rcases hadm with ⟨ht0v, hcz, hcvz, ⟨S, hderiv⟩, hint_vz, hint_a, hbd, hz0, hvz0, hzd, hvzd⟩
  rcases (isWellFormedEvtolVehicle_iff E).mp hE with ⟨⟨hm_pos, _, _, _⟩, hvTOSS_pos, _, _, hmg_lt⟩
  have hnet_pos : 0 < E.F_max - E.m * E.g := sub_pos.mpr hmg_lt
  set amax := (E.F_max - E.m * E.g) / E.m; set τ := E.m * E.v_TOSS / (E.F_max - E.m * E.g)
  have hamax_pos : 0 < amax := div_pos hnet_pos hm_pos
  have hvz_le_lin : ∀ t ∈ Set.Icc t₀ t_v, vz t ≤ amax * (t - t₀) := fun t ht ↦ by
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t_v :=
      (Set.uIcc_of_le ht.1).symm ▸ (Set.uIcc_of_le ht0v).symm ▸ Set.Icc_subset_Icc le_rfl ht.2
    have hftc := integral_eq_sub_of_hasDerivAt_sdiff_finset ht.1
      (hcvz.mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ (hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩, hs.2⟩).2)
      (hint_a.mono_set hsub)
    have hle := intervalIntegral.integral_mono_on ht.1 (hint_a.mono_set hsub)
      (intervalIntegrable_const (c := amax)) fun s hs ↦ by
        have hdiv := div_le_div_of_nonneg_right (hbd s ⟨hs.1, hs.2.trans ht.2⟩).2.2.2 hm_pos.le
        have hsub_eq : amax = E.F_max / E.m - E.g := by dsimp [amax]; field_simp [hm_pos.ne']
        linarith only [hdiv, hsub_eq]
    rw [hftc, hvz0, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have hamax_τ : amax * τ = E.v_TOSS := by dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']
  have hτ_le : t₀ + τ ≤ t_v := by
    have hv_end := hvz_le_lin t_v (Set.right_mem_Icc.mpr ht0v)
    rw [hvzd, ← hamax_τ] at hv_end
    linarith [le_of_mul_le_mul_left hv_end hamax_pos]
  have hz_int : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → b ≤ t_v → ∫ s in a..b, vz s = z b - z a :=
    fun a b hta hab hbt ↦ integral_eq_sub_of_hasDerivAt_sdiff_finset hab
      (hcz.mono (Set.Icc_subset_Icc hta hbt))
      (fun s hs ↦ (hderiv s ⟨⟨lt_of_le_of_lt hta hs.1.1, lt_of_lt_of_le hs.1.2 hbt⟩, hs.2⟩).1)
      (hint_vz.mono_set ((Set.uIcc_of_le hab).symm ▸ (Set.uIcc_of_le ht0v).symm ▸
        Set.Icc_subset_Icc hta hbt))
  have hlin_int : ∀ b : ℝ, ∫ s in t₀..b, amax * (s - t₀) = (1 / 2 : ℝ) * amax * (b - t₀) ^ 2 :=
    fun b ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
        have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := by
          simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s t₀)
        convert (hs.fun_pow 2).const_mul ((1 / 2 : ℝ) * amax) using 1; ring)
        (Continuous.intervalIntegrable (by fun_prop) t₀ b)]; ring
  have hhalf_sq : (1 / 2 : ℝ) * amax * τ ^ 2 =
      E.m * E.v_TOSS ^ 2 / (2 * (E.F_max - E.m * E.g)) := by
    dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']
  have ht0_τ : t₀ ≤ t₀ + τ := by
    linarith [div_nonneg (mul_nonneg hm_pos.le hvTOSS_pos.le) hnet_pos.le]
  have hint1 := hint_vz.mono_set ((Set.uIcc_of_le ht0_τ).symm ▸ (Set.uIcc_of_le ht0v).symm ▸
    Set.Icc_subset_Icc le_rfl hτ_le)
  have hint2 := hint_vz.mono_set ((Set.uIcc_of_le hτ_le).symm ▸ (Set.uIcc_of_le ht0v).symm ▸
    Set.Icc_subset_Icc ht0_τ le_rfl)
  have hsplit : G.L_d = (∫ s in t₀..(t₀ + τ), vz s) + ∫ s in (t₀ + τ)..t_v, vz s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      hz_int t₀ t_v le_rfl ht0v le_rfl, hz0, sub_zero, hzd]
  have hpart1 : ∫ s in t₀..(t₀ + τ), vz s ≤ (1 / 2 : ℝ) * amax * τ ^ 2 := by
    have hlin := hlin_int (t₀ + τ)
    rw [show t₀ + τ - t₀ = τ by ring] at hlin; rw [← hlin]
    exact intervalIntegral.integral_mono_on ht0_τ hint1
      (Continuous.intervalIntegrable (by fun_prop) t₀ (t₀ + τ))
      fun s hs ↦ hvz_le_lin s ⟨hs.1, le_trans hs.2 hτ_le⟩
  have hpart2 : ∫ s in (t₀ + τ)..t_v, vz s ≤ E.v_TOSS * (t_v - (t₀ + τ)) := by
    rw [← show ∫ _s in (t₀ + τ)..t_v, E.v_TOSS = E.v_TOSS * (t_v - (t₀ + τ)) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    exact intervalIntegral.integral_mono_on hτ_le hint2 intervalIntegrable_const
      fun s hs ↦ (hbd s ⟨le_trans ht0_τ hs.1, hs.2⟩).2.1
  have hdiv : G.L_d / E.v_TOSS ≤
      E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) + (t_v - (t₀ + τ)) := by
    rw [div_le_iff₀ hvTOSS_pos]
    have hmul : (E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) + (t_v - (t₀ + τ))) *
        E.v_TOSS = E.m * E.v_TOSS ^ 2 / (2 * (E.F_max - E.m * E.g)) +
        E.v_TOSS * (t_v - (t₀ + τ)) := by ring
    linarith [hsplit, hpart1, hpart2, hhalf_sq, hmul]
  rw [verticalTakeOffEndTime_eq_simplified]
  have hτ_split : E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) - τ =
      -(E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g))) := by
    dsimp [τ]; field_simp [hnet_pos.ne']; ring
  linarith

/-- **Vertical take-off achievability**: under well-formed vehicle limits with
`E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g)`, the bang-cruise thrust schedule
applying `E.F_max` until speed `E.v_TOSS` is reached and hover thrust `E.m * E.g` thereafter
realizes an admissible vertical take-off trajectory finishing at `verticalTakeOffEndTime G E t₀`. -/
theorem exists_optimal_verticalTakeOffTrajectory {G : CorridorGeometry} {E : EvtolVehicle}
    (t₀ : ℝ) (hE : IsWellFormedEvtolVehicle E)
    (hquad : E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g)) :
    ∃ z vz F : ℝ → ℝ,
      IsVerticalTakeOffTrajectory G E t₀ (verticalTakeOffEndTime G E t₀) z vz F := by
  rcases (isWellFormedEvtolVehicle_iff E).mp hE with
    ⟨⟨hm_pos, hFmax_pos, _, hg_pos⟩, hvTOSS_pos, _, _, hmg_lt⟩
  have hnet_pos : 0 < E.F_max - E.m * E.g := sub_pos.mpr hmg_lt
  set τ := E.m * E.v_TOSS / (E.F_max - E.m * E.g)
  set amax := (E.F_max - E.m * E.g) / E.m; set t_v := verticalTakeOffEndTime G E t₀
  have hamax_pos : 0 < amax := div_pos hnet_pos hm_pos
  have hamax_τ : amax * τ = E.v_TOSS := by dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']
  have hhalf_sq : (1 / 2 : ℝ) * amax * τ ^ 2 =
      E.m * E.v_TOSS ^ 2 / (2 * (E.F_max - E.m * E.g)) := by
    dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']
  have htv_eq : t_v = t₀ + G.L_d / E.v_TOSS + E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) :=
    verticalTakeOffEndTime_eq_simplified G E t₀
  have hτ_le_tv : t₀ + τ ≤ t_v := by
    have hle : E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) ≤ G.L_d / E.v_TOSS := by
      rw [div_le_div_iff₀ (by positivity) hvTOSS_pos]; nlinarith
    have hτ_half : τ = E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) +
        E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) := by
      dsimp [τ]; field_simp [hnet_pos.ne']; ring
    linarith [htv_eq, hτ_half, hle]
  have ht0_τ : t₀ ≤ t₀ + τ := by
    linarith [div_pos (mul_pos hm_pos hvTOSS_pos) hnet_pos]
  let F : ℝ → ℝ := fun t ↦ if t ≤ t₀ + τ then E.F_max else E.m * E.g
  let vz : ℝ → ℝ := fun t ↦ if t ≤ t₀ + τ then amax * (t - t₀) else E.v_TOSS
  let z : ℝ → ℝ := fun t ↦ if t ≤ t₀ + τ then (1 / 2 : ℝ) * amax * (t - t₀) ^ 2
    else (1 / 2 : ℝ) * amax * τ ^ 2 + E.v_TOSS * (t - (t₀ + τ))
  have hcvz : ContinuousOn vz (Set.Icc t₀ t_v) :=
    continuousOn_concat ht0_τ hτ_le_tv (Continuous.continuousOn (by fun_prop))
      continuousOn_const (by simp [hamax_τ])
  refine ⟨z, vz, F, ht0_τ.trans hτ_le_tv, continuousOn_concat ht0_τ hτ_le_tv
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (by simp [sub_self]), hcvz, ⟨{t₀ + τ}, ?_⟩,
    hcvz.intervalIntegrable_of_Icc (ht0_τ.trans hτ_le_tv), ?_, ?_,
    by dsimp only [z]; rw [ite_pos' ht0_τ]; simp, by dsimp only [vz]; rw [ite_pos' ht0_τ]; simp,
    ?_, ?_⟩
  · intro t ht
    rcases lt_or_gt_of_ne (fun heq ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr heq))) with
      hlt | hgt
    · have hev := Iio_mem_nhds hlt
      have hs : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t t₀)
      have hdz : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * amax * (u - t₀) ^ 2) (amax * (t - t₀)) t := by
        convert (hs.fun_pow 2).const_mul ((1 / 2 : ℝ) * amax) using 1; ring
      have ha : amax = F t / E.m - E.g := by
        dsimp [F, amax]; rw [ite_pos' hlt.le]; field_simp [hm_pos.ne']
      have hdz' : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * amax * (u - t₀) ^ 2) (vz t) t := by
        simpa [vz, ite_pos' hlt.le] using hdz
      have hav : HasDerivAt (fun u ↦ amax * (u - t₀)) amax t := by simpa using hs.const_mul amax
      exact ⟨hdz'.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le),
        ha ▸ hav.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le)⟩
    · have hev := Ioi_mem_nhds hgt; have hnl : ¬ t ≤ t₀ + τ := not_le.mpr hgt
      have hs : HasDerivAt (fun u : ℝ ↦ u - (t₀ + τ)) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (t₀ + τ))
      have hdz : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * amax * τ ^ 2 + E.v_TOSS * (u - (t₀ + τ)))
          (vz t) t := by
        simpa [vz, ite_neg' hnl] using
          (hasDerivAt_const t ((1 / 2 : ℝ) * amax * τ ^ 2)).fun_add (hs.const_mul E.v_TOSS)
      have ha : (0 : ℝ) = F t / E.m - E.g := by
        dsimp [F]; rw [ite_neg' hnl]; field_simp [hm_pos.ne']; ring
      exact ⟨hdz.congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs)),
        ha ▸ (hasDerivAt_const t E.v_TOSS).congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs))⟩
  · have hi1 : IntervalIntegrable (fun t ↦ F t / E.m - E.g) MeasureTheory.volume t₀ (t₀ + τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_τ).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_τ).mp
          (intervalIntegrable_const (c := amax))).congr_fun (fun t ht ↦ by
            dsimp [F, amax]; rw [ite_pos' ht.2]; field_simp [hm_pos.ne']) measurableSet_Ioc)
    have hi2 : IntervalIntegrable (fun t ↦ F t / E.m - E.g) MeasureTheory.volume (t₀ + τ) t_v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_le_tv).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_le_tv).mp
          (intervalIntegrable_const (c := (0 : ℝ)))).congr_fun (fun t ht ↦ by
            dsimp [F]; rw [ite_neg' (not_le.mpr ht.1)]
            field_simp [hm_pos.ne']; ring) measurableSet_Ioc)
    exact hi1.trans hi2
  · intro t ht; by_cases hle : t ≤ t₀ + τ
    · dsimp only [vz, F]; rw [ite_pos' hle, ite_pos' hle]
      exact ⟨mul_nonneg hamax_pos.le (sub_nonneg.mpr ht.1),
        by calc amax * (t - t₀) ≤ amax * τ := mul_le_mul_of_nonneg_left (by linarith) hamax_pos.le
          _ = E.v_TOSS := hamax_τ, hFmax_pos.le, le_rfl⟩
    · dsimp only [vz, F]; rw [ite_neg' hle, ite_neg' hle]
      exact ⟨hvTOSS_pos.le, le_rfl, mul_nonneg hm_pos.le hg_pos.le, hmg_lt.le⟩
  · dsimp only [z]
    have hmain : (1 / 2 : ℝ) * amax * τ ^ 2 + E.v_TOSS * (t_v - (t₀ + τ)) = G.L_d := by
      rw [hhalf_sq, htv_eq, show t₀ + G.L_d / E.v_TOSS +
        E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) - (t₀ + τ) =
        G.L_d / E.v_TOSS - E.m * E.v_TOSS / (2 * (E.F_max - E.m * E.g)) by
          dsimp [τ]; field_simp [hnet_pos.ne']; ring]
      field_simp [hvTOSS_pos.ne', hnet_pos.ne']; ring
    split_ifs with hle
    · rw [le_antisymm hle hτ_le_tv] at hmain ⊢; simpa using hmain
    · exact hmain
  · dsimp only [vz]; split_ifs with hle
    · rw [le_antisymm hle hτ_le_tv]; simp [hamax_τ]
    · rfl

/-- **Vertical take-off feasibility necessity**: any admissible vertical take-off trajectory
reaching transition altitude `G.L_d` at speed `E.v_TOSS` satisfies the quadratic acceleration
distance inequality `E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g)`. -/
theorem quad_condition_of_isVerticalTakeOffTrajectory {G : CorridorGeometry} {E : EvtolVehicle}
    {t₀ t_v : ℝ} {z vz F : ℝ → ℝ} (hE : IsWellFormedEvtolVehicle E)
    (hadm : IsVerticalTakeOffTrajectory G E t₀ t_v z vz F) :
    E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g) := by
  rcases hadm with ⟨ht0v, hcz, hcvz, ⟨S, hderiv⟩, hint_vz, hint_a, hbd, hz0, hvz0, hzd, hvzd⟩
  rcases (isWellFormedEvtolVehicle_iff E).mp hE with ⟨⟨hm_pos, _, _, _⟩, hvTOSS_pos, _, _, hmg_lt⟩
  have hnet_pos : 0 < E.F_max - E.m * E.g := sub_pos.mpr hmg_lt
  set amax := (E.F_max - E.m * E.g) / E.m; set τ := E.m * E.v_TOSS / (E.F_max - E.m * E.g)
  have hamax_pos : 0 < amax := div_pos hnet_pos hm_pos
  have hamax_τ : amax * τ = E.v_TOSS := by dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']
  have ha_le : ∀ s ∈ Set.Icc t₀ t_v, F s / E.m - E.g ≤ amax := fun s hs ↦ by
    have hdiv := div_le_div_of_nonneg_right (hbd s hs).2.2.2 hm_pos.le
    have hsub_eq : amax = E.F_max / E.m - E.g := by dsimp [amax]; field_simp [hm_pos.ne']
    linarith only [hdiv, hsub_eq]
  have ht0_sub_τ : t₀ ≤ t_v - τ := by
    have hftc := integral_eq_sub_of_hasDerivAt_sdiff_finset ht0v hcvz
      (fun s hs ↦ (hderiv s hs).2) hint_a
    have hle := intervalIntegral.integral_mono_on ht0v hint_a
      (intervalIntegrable_const (c := amax)) fun s hs ↦ ha_le s hs
    rw [hftc, hvz0, hvzd, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      ← hamax_τ] at hle
    linarith [le_of_mul_le_mul_left hle hamax_pos]
  have hsub_τ_le : t_v - τ ≤ t_v := by
    linarith [div_nonneg (mul_nonneg hm_pos.le hvTOSS_pos.le) hnet_pos.le]
  have hvz_ge : ∀ s ∈ Set.Icc (t_v - τ) t_v, E.v_TOSS - amax * (t_v - s) ≤ vz s := fun s hs ↦ by
    have hts : t₀ ≤ s := le_trans ht0_sub_τ hs.1
    have hsub : Set.uIcc s t_v ⊆ Set.uIcc t₀ t_v :=
      (Set.uIcc_of_le hs.2).symm ▸ (Set.uIcc_of_le ht0v).symm ▸ Set.Icc_subset_Icc hts le_rfl
    have hftc := integral_eq_sub_of_hasDerivAt_sdiff_finset hs.2
      (hcvz.mono (Set.Icc_subset_Icc hts le_rfl))
      (fun u hu ↦ (hderiv u ⟨⟨lt_of_le_of_lt hts hu.1.1, hu.1.2⟩, hu.2⟩).2)
      (hint_a.mono_set hsub)
    have hle := intervalIntegral.integral_mono_on hs.2 (hint_a.mono_set hsub)
      (intervalIntegrable_const (c := amax)) fun u hu ↦ ha_le u ⟨le_trans hts hu.1, hu.2⟩
    rw [hftc, hvzd, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    linarith
  have hint1 := hint_vz.mono_set ((Set.uIcc_of_le ht0_sub_τ).symm ▸ (Set.uIcc_of_le ht0v).symm ▸
    Set.Icc_subset_Icc le_rfl hsub_τ_le)
  have hint2 := hint_vz.mono_set ((Set.uIcc_of_le hsub_τ_le).symm ▸ (Set.uIcc_of_le ht0v).symm ▸
    Set.Icc_subset_Icc ht0_sub_τ le_rfl)
  have hsplit : G.L_d = (∫ s in t₀..(t_v - τ), vz s) + ∫ s in (t_v - τ)..t_v, vz s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      integral_eq_sub_of_hasDerivAt_sdiff_finset ht0v hcz (fun s hs ↦ (hderiv s hs).1) hint_vz,
      hz0, sub_zero, hzd]
  have hnonneg : 0 ≤ ∫ s in t₀..(t_v - τ), vz s :=
    intervalIntegral.integral_nonneg ht0_sub_τ fun s hs ↦ (hbd s ⟨hs.1, le_trans hs.2 hsub_τ_le⟩).1
  have hlow_int : ∫ s in (t_v - τ)..t_v, (E.v_TOSS - amax * (t_v - s)) =
      E.v_TOSS * τ - (1 / 2 : ℝ) * amax * τ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      have hs : HasDerivAt (fun u : ℝ ↦ t_v - u) (-1) s := by
        simpa using (hasDerivAt_const s t_v).fun_sub (hasDerivAt_id s)
      convert (hasDerivAt_id s |>.const_mul E.v_TOSS).fun_add
        ((hs.fun_pow 2).const_mul ((1 / 2 : ℝ) * amax)) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) (t_v - τ) t_v)]; simp only [id_eq]; ring
  have hpart2 : E.v_TOSS * τ - (1 / 2 : ℝ) * amax * τ ^ 2 ≤ ∫ s in (t_v - τ)..t_v, vz s := by
    rw [← hlow_int]
    exact intervalIntegral.integral_mono_on hsub_τ_le
      (Continuous.intervalIntegrable (by fun_prop) (t_v - τ) t_v) hint2 hvz_ge
  have hquad_div : E.m * E.v_TOSS ^ 2 / (2 * (E.F_max - E.m * E.g)) ≤ G.L_d := by
    have hval : E.v_TOSS * τ - (1 / 2 : ℝ) * amax * τ ^ 2 =
        E.m * E.v_TOSS ^ 2 / (2 * (E.F_max - E.m * E.g)) := by
      dsimp [amax, τ]; field_simp [hm_pos.ne', hnet_pos.ne']; ring
    linarith
  rw [div_le_iff₀ (by positivity)] at hquad_div
  linarith

end Papers.arxiv_2508_15395
