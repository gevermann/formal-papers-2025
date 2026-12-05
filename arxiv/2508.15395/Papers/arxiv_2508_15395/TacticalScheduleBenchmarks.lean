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

public import Papers.arxiv_2508_15395.TacticalScheduling
public import Papers.arxiv_2508_15395.MultiLayerCorridor

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tactical Scheduling Simulation Benchmarks and Joint Satisfiability Witness

Formalization of the simulation benchmark constants (`case2Vertiports`, `case1InitialPositions`)
and the joint satisfiability witness (`table2JointWitness`) for vertical take-off optimality,
zero-delay and one-delay Algorithm 1 tactical scheduling, virtual merged agent separation, and
multi-corridor benchmark geometry from Section 5 of Liu, Pan, Tan, Zhong, and
Chen (`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- `case2Vertiports`, `case2Vertiports_def`: four-vertiport inertial coordinate benchmark.
- `case1InitialPositions`, `case1InitialPositions_def`: single-corridor initial observation-zone
  longitudinal positions.
- `table2JointWitness`: joint satisfiability witness on `(table2Geometry, table2EvtolVehicle)`.
-/

public section

namespace Papers.arxiv_2508_15395

section Table2Constants

private lemma table2G_L_d : table2Geometry.L_d = 30.5 := by rw [table2Geometry_def]
private lemma table2G_L_c : table2Geometry.L_c = 305 := by rw [table2Geometry_def]
private lemma table2G_L_m : table2Geometry.L_m = 1050 := by rw [table2Geometry_def]
private lemma table2G_L_o : table2Geometry.L_o = 600 := by rw [table2Geometry_def]
private lemma table2G_L_s : table2Geometry.L_s = 50 := by rw [table2Geometry_def]
private lemma table2G_s_f : table2Geometry.s_f = 50 := by rw [table2Geometry_def]
private lemma table2G_Θ : table2Geometry.Θ_dep = 2.58 * Real.pi / 180 := by rw [table2Geometry_def]
private lemma table2G_φ : table2Geometry.φ = 0 := by rw [table2Geometry_def]

private lemma table2E_m : table2EvtolVehicle.m = 240 := by rw [table2EvtolVehicle_def]
private lemma table2E_F : table2EvtolVehicle.F_max = 4800 := by rw [table2EvtolVehicle_def]
private lemma table2E_V : table2EvtolVehicle.V_max = 40 := by rw [table2EvtolVehicle_def]
private lemma table2E_g : table2EvtolVehicle.g = 9.81 := by rw [table2EvtolVehicle_def]
private lemma table2E_v : table2EvtolVehicle.v_TOSS = 8 := by rw [table2EvtolVehicle_def]
private lemma table2E_roc : table2EvtolVehicle.roc_max = 9 := by rw [table2EvtolVehicle_def]

end Table2Constants

section NumericalBenchmarks

/-- Vertiport inertial coordinates `O₁, O₂, O₃, O₄` (m) from the four-vertiport multi-corridor
benchmark scenario. -/
@[expose] def case2Vertiports : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![700, 50, 0]
  | 2 => ![700, -50, 0]
  | 3 => ![800, 10, 20]

/-- Definitional characterization of `case2Vertiports`. -/
theorem case2Vertiports_def :
    case2Vertiports = fun
      | 0 => ![0, 0, 0]
      | 1 => ![700, 50, 0]
      | 2 => ![700, -50, 0]
      | 3 => ![800, 10, 20] := by
  ext i j; fin_cases i <;> rfl

/-- Initial longitudinal positions (m) of the five corridor aircraft in the observation zone at
`t₀ = 0` in the single-corridor benchmark scenario. -/
@[expose] def case1InitialPositions : List ℝ := [-50, -200, -320, -500, -600]

/-- Definitional characterization of `case1InitialPositions`. -/
theorem case1InitialPositions_def :
    case1InitialPositions = [-50, -200, -320, -500, -600] := rfl

private lemma horizontalCubic_prob1_admissible {h_k h_next : CorridorAircraft}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))} {t_v T vc : ℝ}
    (hT_lo : 50 ≤ T) (hT_hi : T ≤ 62) (hvc_lo : 17 ≤ vc)
    (hTvc_lo : 1000 ≤ T * vc) (hTvc_hi : T * vc ≤ 1200)
    (hk_vx : h_k.vx = vc) (hk_z : ∀ t, h_k.z t = 274.5) (hk_end : h_k.x (t_v + T) = 1050)
    (hnext_sep : ∀ t ∈ Set.Icc t_v (t_v + T),
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 vc t_v T t - h_next.x t) ^ 2 +
        (cubicHermite 8 274.5 0 t_v T t - h_next.z t) ^ 2)
    (hobs_sep : ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_v (t_v + T),
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 vc t_v T t - c t 0) ^ 2 +
        (cubicHermite 8 274.5 0 t_v T t - c t 1) ^ 2) :
    IsProb1Admissible table2Geometry table2EvtolVehicle h_k h_next obsPos t_v (t_v + T) 1000
      (cubicHermite 0 1000 vc t_v T) (cubicHermite 8 274.5 0 t_v T)
      (cubicHermite' 0 1000 vc t_v T) (cubicHermite' 8 274.5 0 t_v T)
      (cubicHermite'' 0 1000 vc t_v T) (fun t ↦ cubicHermite'' 8 274.5 0 t_v T t + 9.81) := by
  have hT_pos : 0 < T := by linarith only [hT_lo]
  have hz0 : table2Geometry.corridorTopZ = 274.5 := by
    rw [CorridorGeometry.corridorTopZ_def, table2G_φ, Real.cos_zero, table2G_L_c, table2G_L_d]
    norm_num
  rw [isProb1Admissible_def]
  refine ⟨by linarith only [hT_pos], ⟨∅, ?_⟩,
    (continuous_cubicHermite _ _ _ _ _).continuousOn,
    (continuous_cubicHermite _ _ _ _ _).continuousOn,
    (continuous_cubicHermite' _ _ _ _ _).continuousOn,
    (continuous_cubicHermite' _ _ _ _ _).continuousOn, fun t ht ↦ ?_,
    ⟨cubicHermite_left _ _ _ _ _, cubicHermite_left _ _ _ _ _, cubicHermite'_left _ _ _ _ _,
      by rw [cubicHermite'_left, table2E_v], cubicHermite_right hT_pos.ne',
      by rw [cubicHermite_right hT_pos.ne', hz0],
      by rw [cubicHermite'_right hT_pos.ne', hk_vx], cubicHermite'_right hT_pos.ne'⟩⟩
  · rw [isDoubleIntegratorMotion_iff]
    exact fun t _ ↦ ⟨hasDerivAt_cubicHermite hT_pos.ne' t, hasDerivAt_cubicHermite hT_pos.ne' t,
      hasDerivAt_cubicHermite' hT_pos.ne' t,
      (hasDerivAt_cubicHermite' hT_pos.ne' t).congr_deriv
        (by rw [table2G_φ, Real.cos_zero, table2E_g]; ring)⟩
  set s := (t - t_v) / T
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT_pos.le
  have hs1 : s ≤ 1 := (div_le_one hT_pos).mpr (by linarith only [ht.2])
  have hxb := cubicHermite_x_range (b := 1000) (v₁ := vc) hT_pos (by norm_num)
    (by linarith only [hvc_lo]) (by linarith only [hTvc_hi]) ht
  have hzb := cubicHermite_z_range (v₀ := 8) (b := 274.5) hT_pos (by norm_num) (by norm_num)
    (by linarith only [hT_hi]) ht
  have hvxb := cubicHermite'_x_bound (b := 1000) (v₁ := vc) hT_pos (by linarith only [hvc_lo])
    (by linarith only [hTvc_hi]) ht
  have hvx_ub : cubicHermite' 0 1000 vc t_v T t ≤ 38 := by
    have hT_sq : (6 * (1000 / T) - 2 * vc) ^ 2 / (4 * (6 * (1000 / T) - 3 * vc)) =
        (3000 - T * vc) ^ 2 / (3 * T * (2000 - T * vc)) := by
      rw [show 6 * (1000 / T) - 2 * vc = 2 * (3000 - T * vc) / T by field_simp [hT_pos.ne']; ring,
        show 6 * (1000 / T) - 3 * vc = 3 * (2000 - T * vc) / T by field_simp [hT_pos.ne']; ring]
      field_simp [hT_pos.ne', show 2000 - T * vc ≠ 0 by linarith only [hTvc_hi]]; ring
    have hnum : (3000 - T * vc) ^ 2 ≤ 2000 ^ 2 := by nlinarith only [hTvc_lo, hTvc_hi]
    have hden : 112500 ≤ 3 * T * (2000 - T * vc) := by nlinarith only [hT_lo, hTvc_hi]
    have hrat : (3000 - T * vc) ^ 2 / (3 * T * (2000 - T * vc)) ≤ 38 := by
      rw [div_le_iff₀ (by linarith only [hden])]; linarith only [hnum, hden]
    linarith only [hvxb.2, hT_sq, hrat]
  have hvz_bd : 0 ≤ cubicHermite' 8 274.5 0 t_v T t ∧ cubicHermite' 8 274.5 0 t_v T t ≤ 8.5 := by
    have hfac : cubicHermite' 8 274.5 0 t_v T t =
        (1 - s) * (8 * (1 - s) + (6 * (274.5 / T) - 16) * s) := by
      rw [cubicHermite'_apply]; dsimp [s]; ring
    have hc0 : 0 ≤ 6 * (274.5 / T) - 16 := by
      have h1 : 274.5 / 62 ≤ 274.5 / T := div_le_div_of_nonneg_left (by norm_num) hT_pos hT_hi
      linarith only [h1]
    have hc1 : 6 * (274.5 / T) - 16 ≤ 17 := by
      have h1 : 274.5 / T ≤ 274.5 / 50 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT_lo
      linarith only [h1]
    have hup : (1 - s) * (8 * (1 - s) + (6 * (274.5 / T) - 16) * s) ≤
        (1 - s) * (8 * (1 - s) + 17 * s) := by gcongr
    have hsq : 8.5 - (1 - s) * (8 * (1 - s) + 17 * s) = (3 * s - 1 / 6) ^ 2 + 17 / 36 := by ring
    exact ⟨hfac ▸ mul_nonneg (sub_nonneg.mpr hs1) (add_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hs1)) (mul_nonneg hc0 hs0)),
      by linarith only [hfac, hup, hsq, sq_nonneg (3 * s - 1 / 6)]⟩
  have hTsq_lo : (2500 : ℝ) ≤ T ^ 2 := by nlinarith only [hT_lo]
  have hTsq_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
  have hux_bd := cubicHermite''_bounds (v₀ := 0) (b := 1000) (v₁ := vc) (t₀ := t_v) (lo := -1.5)
    (hi := 1.8) hT_pos
    (by rw [show (0 * (-4) + (1000 / T) * 6 + vc * (-2)) / T = (6000 - 2 * (T * vc)) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, le_div_iff₀ hTsq_pos]; linarith only [hTsq_lo, hTvc_hi])
    (by rw [show (0 * (-4) + (1000 / T) * 6 + vc * (-2)) / T = (6000 - 2 * (T * vc)) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, div_le_iff₀ hTsq_pos]; linarith only [hTsq_lo, hTvc_lo])
    (by rw [show (0 * 2 + (1000 / T) * (-6) + vc * 4) / T = (4 * (T * vc) - 6000) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, le_div_iff₀ hTsq_pos]; linarith only [hTsq_lo, hTvc_lo])
    (by rw [show (0 * 2 + (1000 / T) * (-6) + vc * 4) / T = (4 * (T * vc) - 6000) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, div_le_iff₀ hTsq_pos]; linarith only [hTsq_lo, hTvc_hi]) ht
  have huz_bd := cubicHermite''_bounds (v₀ := 8) (b := 274.5) (v₁ := 0) (t₀ := t_v) (lo := -0.4)
    (hi := 0.1) hT_pos
    (by rw [show (8 * (-4) + (274.5 / T) * 6 + 0 * (-2)) / T = (1647 - 32 * T) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, le_div_iff₀ hTsq_pos]; linarith only [hTsq_lo, hT_hi])
    (by rw [show (8 * (-4) + (274.5 / T) * 6 + 0 * (-2)) / T = (1647 - 32 * T) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, div_le_iff₀ hTsq_pos]; linarith only [hTsq_lo, hT_lo])
    (by rw [show (8 * 2 + (274.5 / T) * (-6) + 0 * 4) / T = (16 * T - 1647) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, le_div_iff₀ hTsq_pos]; linarith only [hTsq_lo, hT_lo])
    (by rw [show (8 * 2 + (274.5 / T) * (-6) + 0 * 4) / T = (16 * T - 1647) / T ^ 2 by
          field_simp [hT_pos.ne']; ring, div_le_iff₀ hTsq_pos]; linarith only [hTsq_lo, hT_hi]) ht
  have hk_sep : table2Geometry.s_f ^ 2 ≤
      (cubicHermite 0 1000 vc t_v T t - h_k.x t) ^ 2 +
        (cubicHermite 8 274.5 0 t_v T t - h_k.z t) ^ 2 := by
    rw [hk_z t, table2G_s_f]
    have hkx : h_k.x t = 1050 - (1 - s) * T * vc := by
      have h1 : h_k.x (t_v + T) - h_k.x t = h_k.vx * (t_v + T - t) := h_k.x_sub_x _ t
      have h2 : t_v + T - t = (1 - s) * T := by dsimp [s]; field_simp [hT_pos.ne']; ring
      rw [hk_end, hk_vx, h2] at h1; linarith only [h1]
    by_cases hs25 : s ≤ 1 / 4
    · have h1 : s * (1 - s) ^ 2 ≤ 4 / 27 := by
        have : 4 / 27 - s * (1 - s) ^ 2 = (3 * s - 1) ^ 2 * (4 - 3 * s) / 27 := by ring
        nlinarith only [this, sq_nonneg (3 * s - 1), hs1]
      have h2 : s ^ 2 * (3 - 2 * s) ≤ 5 / 32 := by
        have : 5 / 32 - s ^ 2 * (3 - 2 * s) = (1 / 4 - s) * (5 / 8 + 5 / 2 * s - 2 * s ^ 2) :=
          by ring
        nlinarith only [this, show 0 ≤ 1 / 4 - s by linarith only [hs25],
          show 0 ≤ 5 / 8 + 5 / 2 * s - 2 * s ^ 2 by nlinarith only [hs0, hs25]]
      have h3 : cubicHermite 8 274.5 0 t_v T t =
          T * 8 * (s * (1 - s) ^ 2) + 274.5 * (s ^ 2 * (3 - 2 * s)) := by
        rw [cubicHermite_apply]; dsimp [s]; ring
      have hT1 : T * (s * (1 - s) ^ 2) ≤ 62 * (4 / 27) :=
        mul_le_mul hT_hi h1 (mul_nonneg hs0 (sq_nonneg _)) (by norm_num)
      have hz_ub : cubicHermite 8 274.5 0 t_v T t ≤ 224.5 := by linarith only [h3, hT1, h2]
      nlinarith only [hz_ub]
    · have hid : h_k.x t - cubicHermite 0 1000 vc t_v T t - 50 =
          (1 - s) ^ 2 * ((2000 - T * vc) * s - (T * vc - 1000)) := by
        rw [hkx, cubicHermite_apply]; dsimp [s]; ring
      have hlin : 0 ≤ (2000 - T * vc) * s - (T * vc - 1000) := by
        nlinarith only [show 1 / 4 ≤ s by linarith only [hs25], hTvc_lo, hTvc_hi]
      have h50 : 50 ≤ h_k.x t - cubicHermite 0 1000 vc t_v T t := by
        linarith only [hid, mul_nonneg (sq_nonneg (1 - s)) hlin]
      nlinarith only [h50, sq_nonneg (cubicHermite 8 274.5 0 t_v T t - 274.5)]
  have hols : cubicHermite 0 1000 vc t_v T t * Real.tan table2Geometry.Θ_dep ≤
      cubicHermite 8 274.5 0 t_v T t * Real.cos table2Geometry.φ := by
    rw [table2G_Θ, table2G_φ, Real.cos_zero, mul_one]
    have htan0 : 0 ≤ Real.tan (2.58 * Real.pi / 180) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity [Real.pi_pos])
        (by linarith only [Real.pi_pos])
    have hdiff : cubicHermite 8 274.5 0 t_v T t - 0.08 * cubicHermite 0 1000 vc t_v T t =
        s * (T * 8 * (1 - s) ^ 2 + s * (274.5 * (3 - 2 * s) -
          0.08 * ((1 - s) * (3000 - T * vc) + s * 1000))) := by
      rw [cubicHermite_apply, cubicHermite_apply]; dsimp [s]; ring
    have hbr : 0 ≤ 274.5 * (3 - 2 * s) - 0.08 * ((1 - s) * (3000 - T * vc) + s * 1000) := by
      nlinarith only [hs0, hs1, hTvc_lo]
    have h08 : 0.08 * cubicHermite 0 1000 vc t_v T t ≤ cubicHermite 8 274.5 0 t_v T t := by
      linarith only [hdiff, mul_nonneg hs0 (add_nonneg
        (mul_nonneg (mul_nonneg hT_pos.le (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg (1 - s)))
        (mul_nonneg hs0 hbr))]
    nlinarith only [h08, hxb.1, htan0, tan_deg_258_lt]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by rw [table2E_V]; norm_num,
      by rw [table2E_V]; nlinarith only [hvxb.1, hvx_ub, hvz_bd.1, hvz_bd.2]⟩,
    by rw [table2G_φ, Real.sin_zero, table2E_m, table2E_F]
       nlinarith only [hux_bd.1, hux_bd.2, huz_bd.1, huz_bd.2],
    by rw [table2G_φ, Real.cos_zero, mul_one, table2E_roc]; linarith only [hvz_bd.2],
    hk_sep, hnext_sep t ht, fun c hc ↦ hobs_sep c hc t ht, hxb.1,
    by rw [table2G_L_m]; linarith only [hxb.2], hzb.1, by rw [hz0]; exact hzb.2, hols⟩

private lemma benchmark_reach625 {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))}
    {t_v t_q : ℝ} (htv_lo : 4.20 < t_v) (htv_hi : t_v < 9.22)
    (hexit : (62.5 : ℝ) ≤
      exitTime table2Geometry ⟨-200, table2Geometry.corridorTopZ, 20, 0, 0⟩ t_q)
    (hobs : ∀ c ∈ obsPos, ∀ t ∈ Set.Icc t_v (t_v + (62.5 - t_v)),
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 20 t_v (62.5 - t_v) t - c t 0) ^ 2 +
        (cubicHermite 8 274.5 0 t_v (62.5 - t_v) t - c t 1) ^ 2) :
    ReachesFarthestMergeInTime table2Geometry table2EvtolVehicle
      ⟨-200, table2Geometry.corridorTopZ, 20, 0, 0⟩
      ⟨-500, table2Geometry.corridorTopZ, 20, 0, 0⟩ obsPos t_v t_q := by
  have hz0 : table2Geometry.corridorTopZ = 274.5 := by
    rw [CorridorGeometry.corridorTopZ_def, table2G_φ, Real.cos_zero, table2G_L_c, table2G_L_d]
    norm_num
  have htarget : table2Geometry.L_m - table2Geometry.L_s = 1000 := by
    rw [table2G_L_m, table2G_L_s]; norm_num
  let h₁ : CorridorAircraft := ⟨-200, table2Geometry.corridorTopZ, 20, 0, 0⟩
  let h₂ : CorridorAircraft := ⟨-500, table2Geometry.corridorTopZ, 20, 0, 0⟩
  have hsep : ∀ t ∈ Set.Icc t_v (t_v + (62.5 - t_v)), (50 : ℝ) ^ 2 ≤
      (cubicHermite 0 1000 20 t_v (62.5 - t_v) t - h₂.x t) ^ 2 +
      (cubicHermite 8 274.5 0 t_v (62.5 - t_v) t - h₂.z t) ^ 2 := by
    intro t ht; set T := 62.5 - t_v
    have hT_pos : 0 < T := by dsimp [T]; linarith only [htv_hi]
    have hT_lo : 52 ≤ T := by dsimp [T]; linarith only [htv_hi]
    have hT_hi : T ≤ 59 := by dsimp [T]; linarith only [htv_lo]
    set s := (t - t_v) / T; have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT_pos.le
    have hs1 : s ≤ 1 := (div_le_one hT_pos).mpr (by linarith only [ht.2])
    rw [show h₂.z t = 274.5 by simp [h₂, CorridorAircraft.z_def, hz0]]
    by_cases hs50 : s ≤ 1 / 2
    · have h1 : s * (1 - s) ^ 2 ≤ 4 / 27 := by
        have : 4 / 27 - s * (1 - s) ^ 2 = (3 * s - 1) ^ 2 * (4 - 3 * s) / 27 := by ring
        nlinarith only [this, sq_nonneg (3 * s - 1), hs1]
      have h2 : s ^ 2 * (3 - 2 * s) ≤ 1 / 2 := by
        have : 1 / 2 - s ^ 2 * (3 - 2 * s) = (1 / 2 - s) * (1 + 2 * s - 2 * s ^ 2) := by ring
        nlinarith only [this, show 0 ≤ 1 + 2 * s - 2 * s ^ 2 by nlinarith only [hs0, hs50],
          show 0 ≤ 1 / 2 - s by linarith only [hs50]]
      have hT_le : T * 8 * (s * (1 - s) ^ 2) ≤ 59 * 8 * (4 / 27) :=
        mul_le_mul (by linarith only [hT_hi]) h1 (mul_nonneg hs0 (sq_nonneg _)) (by norm_num)
      have hz_eq : cubicHermite 8 274.5 0 t_v T t =
          T * 8 * (s * (1 - s) ^ 2) + 274.5 * (s ^ 2 * (3 - 2 * s)) := by
        rw [cubicHermite_apply]; dsimp [s]; ring
      nlinarith only [show cubicHermite 8 274.5 0 t_v T t ≤
        224.5 by linarith only [hz_eq, hT_le, h2]]
    · set d := s - 1 / 2; have hd0 : 0 ≤ d := by dsimp [d]; linarith only [hs50]
      have hd1 : d ≤ 1 / 2 := by dsimp [d]; linarith only [hs1]
      have hx2 : h₂.x t = 750 - 20 * T * (1 - s) := by
        have hs_mul : t - t_v = s * T := by dsimp [s]; rw [div_mul_cancel₀ _ hT_pos.ne']
        have ht_eq : t = 62.5 - (1 - s) * T := by dsimp [T] at hs_mul ⊢; linarith only [hs_mul]
        simp only [h₂, CorridorAircraft.x_def, ht_eq]; ring
      have hid : cubicHermite 0 1000 20 t_v T t - h₂.x t - 50 =
          (-300 + 7.5 * T) + (1500 - 25 * T) * d +
            d ^ 2 * (10 * T - (2000 - 20 * T) * d) := by
        rw [hx2, cubicHermite_apply]; dsimp [s, d]; ring
      have h50 : 50 ≤ cubicHermite 0 1000 20 t_v T t - h₂.x t :=
        by linarith only [hid, show 0 ≤ -300 + 7.5 * T by linarith only [hT_lo],
          mul_nonneg (show 0 ≤ 1500 - 25 * T by linarith only [hT_hi]) hd0,
          mul_nonneg (sq_nonneg d) (by nlinarith only [hT_lo, hd0, hd1] :
            0 ≤ 10 * T - (2000 - 20 * T) * d)]
      nlinarith only [h50, sq_nonneg (cubicHermite 8 274.5 0 t_v T t - 274.5)]
  have hadm := horizontalCubic_prob1_admissible (h_k := h₁) (h_next := h₂) (obsPos := obsPos)
    (t_v := t_v) (T := 62.5 - t_v) (vc := 20)
    (by linarith only [htv_hi]) (by linarith only [htv_lo]) (by norm_num)
    (by linarith only [htv_hi]) (by linarith only [htv_lo]) rfl
    (fun t ↦ by simp [h₁, CorridorAircraft.z_def, hz0])
    (by simp [h₁, CorridorAircraft.x_def]; ring) hsep hobs
  refine ⟨t_v + (62.5 - t_v), by linarith only [htv_hi],
    by rw [show t_v + (62.5 - t_v) = 62.5 by ring]; exact hexit,
    cubicHermite 0 1000 20 t_v (62.5 - t_v), cubicHermite 8 274.5 0 t_v (62.5 - t_v),
    cubicHermite' 0 1000 20 t_v (62.5 - t_v), cubicHermite' 8 274.5 0 t_v (62.5 - t_v),
    cubicHermite'' 0 1000 20 t_v (62.5 - t_v),
    fun t ↦ cubicHermite'' 8 274.5 0 t_v (62.5 - t_v) t + 9.81, ?_⟩
  rw [htarget]; exact hadm

private lemma case2Vertiports_inj : Function.Injective case2Vertiports := fun i j hij ↦ by
  have h0 := congrFun hij 0; have h1 := congrFun hij 1
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      dsimp [case2Vertiports] at h0 h1; linarith

/-- **Joint satisfiability benchmark**: on `(table2Geometry, table2EvtolVehicle)` with initial
observation-zone positions from `case1InitialPositions`, this theorem simultaneously witnesses:
1. optimal vertical take-off time `verticalTakeOffEndTime > 0` and trajectory achievability,
2. zero-delay (`n = 0`, `(0, 0)`) `IsAlgorithm1Output` selecting pair `(h₁, h₂)` (`index 1`)
   satisfying both `IsSafePair` and `MeetsValidityPrinciple` via `isFirstSafeValidIndex_sound`,
3. one-delay (`n = 1`, `(0, 0) → (5, 5)`) `IsAlgorithm1Output` via `delay_search` and
   `delay_reenter` under a clearing obstacle trajectory together with `IsSafePair`,
   `MeetsValidityPrinciple`, and `virtualMergedAgent_preserves_separation`, and
4. pairwise-distinct `case2Vertiports` coordinates and `case1InitialPositions` membership in
   `[-L_o, 0]`. -/
theorem table2JointWitness :
    let G := table2Geometry
    let E := table2EvtolVehicle
    let t_v0 := verticalTakeOffEndTime G E 0
    let h₀ : CorridorAircraft := ⟨-50, G.corridorTopZ, 17, 0, 0⟩
    let h₁ : CorridorAircraft := ⟨-200, G.corridorTopZ, 20, 0, 0⟩
    let h₂ : CorridorAircraft := ⟨-500, G.corridorTopZ, 20, 0, 0⟩
    let K : List CorridorAircraft := [h₀, h₁, h₂]
    let c_clear : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![-20 * (t - t_v0), 0]
    (0 < t_v0 ∧
      ∃ z vz F : ℝ → ℝ, IsVerticalTakeOffTrajectory G E 0 t_v0 z vz F ∧
        ∀ t_v' z' vz' F', IsVerticalTakeOffTrajectory G E 0 t_v' z' vz' F' → t_v0 ≤ t_v') ∧
    (∃ res₀ : TacticalScheduleResult,
      IsAlgorithm1Output G E [] 17 5 K 0 0 res₀ ∧
      res₀.pairIndex = 1 ∧ res₀.actualTakeOffTime = 0 ∧ res₀.actualRequestTime = 0 ∧
      res₀.targetLead = h₁ ∧ res₀.targetTrail = h₂ ∧
      (∀ t_f, IsSafePair G res₀.targetLead res₀.targetTrail t_f) ∧
      MeetsValidityPrinciple G E res₀.targetLead res₀.targetTrail [] t_v0 0) ∧
    (∃ res₁ : TacticalScheduleResult,
      IsAlgorithm1Output G E [c_clear] 17 5 K 0 0 res₁ ∧
      res₁.actualTakeOffTime = 5 ∧ res₁.actualRequestTime = 5 ∧
      res₁.targetLead = h₁ ∧ res₁.targetTrail = h₂ ∧
      (∀ t_f, IsSafePair G res₁.targetLead res₁.targetTrail t_f) ∧
      MeetsValidityPrinciple G E res₁.targetLead res₁.targetTrail [c_clear]
        (verticalTakeOffEndTime G E 5) 5 ∧
      (∀ t ≥ 0, G.L_s ≤ res₁.targetLead.x t - (virtualMergedAgent G res₁.targetLead).x t ∧
        G.L_s ≤ (virtualMergedAgent G res₁.targetLead).x t - res₁.targetTrail.x t)) ∧
    (Function.Injective case2Vertiports ∧
      ∀ x ∈ case1InitialPositions, -G.L_o ≤ x ∧ x ≤ 0) := by
  intro G E t_v0 h₀ h₁ h₂ K c_clear
  have hG := table2Geometry_wellFormed; have hE := table2EvtolVehicle_wellFormed
  have hz0 : G.corridorTopZ = 274.5 := by
    rw [CorridorGeometry.corridorTopZ_def]
    dsimp [G]; rw [table2G_φ, Real.cos_zero, table2G_L_c, table2G_L_d]; norm_num
  have hquad : E.m * E.v_TOSS ^ 2 ≤ 2 * G.L_d * (E.F_max - E.m * E.g) := by
    dsimp [G, E]; rw [table2E_m, table2E_v, table2G_L_d, table2E_F, table2E_g]; norm_num
  have htv0_bd : (4.20 : ℝ) < t_v0 ∧ t_v0 < 4.21 := by
    dsimp [t_v0]; rw [verticalTakeOffEndTime_eq_simplified]
    dsimp [G, E]; rw [table2G_L_d, table2E_v, table2E_m, table2E_F, table2E_g]; norm_num
  have htv5_eq : verticalTakeOffEndTime G E 5 = t_v0 + 5 := by
    simp only [t_v0, verticalTakeOffEndTime_eq_simplified]; ring
  obtain ⟨z0, vz0, F0, hadm0⟩ := exists_optimal_verticalTakeOffTrajectory (G := G) 0 hE hquad
  have hvto : 0 < t_v0 ∧ ∃ z vz F : ℝ → ℝ, IsVerticalTakeOffTrajectory G E 0 t_v0 z vz F ∧
      ∀ t_v' z' vz' F', IsVerticalTakeOffTrajectory G E 0 t_v' z' vz' F' → t_v0 ≤ t_v' :=
    ⟨t0_lt_verticalTakeOffEndTime 0 hG hE, z0, vz0, F0, hadm0,
      fun _ _ _ _ h ↦ verticalTakeOffEndTime_le_of_admissible hE h⟩
  have hx01 : h₀ ≠ h₁ := fun h ↦ by
    have := congrArg CorridorAircraft.x0 h; norm_num [h₀, h₁] at this
  have hx02 : h₀ ≠ h₂ := fun h ↦ by
    have := congrArg CorridorAircraft.x0 h; norm_num [h₀, h₂] at this
  have hx12 : h₁ ≠ h₂ := fun h ↦ by
    have := congrArg CorridorAircraft.x0 h; norm_num [h₁, h₂] at this
  have hk_obs0 : obsZoneList G K 0 = K := by
    have f0 : inObservationZone G 0 h₀ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, h₀]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have f1 : inObservationZone G 0 h₁ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, h₁]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have f2 : inObservationZone G 0 h₂ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, h₂]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have hfilt : K.filter (fun h ↦ @decide (inObservationZone G 0 h)
        (Classical.propDecidable _)) = K := by simp [K, f0, f1, f2]
    have hperm : (obsZoneList G K 0).Perm K := by
      rw [obsZoneList_def, hfilt]; exact List.mergeSort_perm _ _
    have hpw := obsZoneList_pairwise G K 0
    rcases h_eq : obsZoneList G K 0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | d⟩⟩⟩
    · have := hperm.length_eq; simp [h_eq, K] at this
    · have := hperm.length_eq; simp [h_eq, K] at this
    · have := hperm.length_eq; simp [h_eq, K] at this
    · rw [h_eq] at hperm hpw
      have hnd3 := hperm.nodup_iff.mpr (by simp [K, hx01, hx02, hx12])
      have ha : a ∈ K := hperm.mem_iff.mp (by simp)
      have hb : b ∈ K := hperm.mem_iff.mp (by simp)
      have hc : c ∈ K := hperm.mem_iff.mp (by simp)
      have hpab : b.x 0 ≤ a.x 0 := (List.pairwise_cons.mp hpw).1 b (by simp)
      have hpbc : c.x 0 ≤ b.x 0 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
      simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
      rcases hnd3 with ⟨⟨hab_ne, hac_ne⟩, hbc_ne, _⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd rfl hab_ne
        | exact absurd rfl hac_ne
        | exact absurd rfl hbc_ne
        | (exfalso; simp only [CorridorAircraft.x_def, h₀, h₁, h₂] at hpab hpbc; linarith)
    · have := hperm.length_eq; simp [h_eq, K] at this
  have hk_obs5 : obsZoneList G K 5 = [h₁, h₂] := by
    have f0 : ¬ inObservationZone G 5 h₀ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, h₀]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have f1 : inObservationZone G 5 h₁ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, h₁]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have f2 : inObservationZone G 5 h₂ := by
      simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def, h₂]
      dsimp [G]; rw [table2G_L_o]; norm_num
    have hfilt : K.filter (fun h ↦ @decide (inObservationZone G 5 h)
        (Classical.propDecidable _)) = [h₁, h₂] := by simp [K, f0, f1, f2]
    have hperm : (obsZoneList G K 5).Perm [h₁, h₂] := by
      rw [obsZoneList_def, hfilt]; exact List.mergeSort_perm _ _
    have hpw := obsZoneList_pairwise G K 5
    rcases h_eq : obsZoneList G K 5 with _ | ⟨a, _ | ⟨b, _ | c⟩⟩
    · have := hperm.length_eq; simp [h_eq] at this
    · have := hperm.length_eq; simp [h_eq] at this
    · rw [h_eq] at hperm hpw
      have hnd2 := hperm.nodup_iff.mpr (by simp [hx12])
      have ha : a ∈ [h₁, h₂] := hperm.mem_iff.mp (by simp)
      have hb : b ∈ [h₁, h₂] := hperm.mem_iff.mp (by simp)
      have hpab : b.x 5 ≤ a.x 5 := (List.pairwise_cons.mp hpw).1 b (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first
        | rfl
        | (exfalso; exact hnd2.1 rfl)
        | (exfalso; simp only [CorridorAircraft.x_def, h₁, h₂] at hpab; norm_num at hpab)
    · have := hperm.length_eq; simp [h_eq] at this
  have h1_exit : exitTime G h₁ 0 = 62.5 := by
    simp only [exitTime_def, CorridorAircraft.x_def, h₁]
    dsimp [G]; rw [table2G_L_m]; norm_num
  have h1_exit5 : exitTime G h₁ 5 = 62.5 := by
    simp only [exitTime_def, CorridorAircraft.x_def, h₁]
    dsimp [G]; rw [table2G_L_m]; norm_num
  have h12_pass : PassesTerminalSafety G h₁ h₂ := by
    simp only [passesTerminalSafety_def, pairLength_def, exitTime_def, CorridorAircraft.x_def,
      h₁, h₂]; dsimp [G]; rw [table2G_L_m, table2G_L_s]; norm_num
  have he0 : extendedObsList G 17 0 K = K ++ [virtualTrailAgent G h₂ 0] := by
    dsimp only [K]; rw [extendedObsList_cons]
    dsimp only [List.getLast_cons, List.getLast_singleton]
    split_ifs <;> first | rfl |
      (exfalso; dsimp [G] at *; rw [table2G_L_o, table2G_L_s] at *
       norm_num [CorridorAircraft.x_def, h₀, h₂] at *)
  have he5 : extendedObsList G 17 5 [h₁, h₂] =
      virtualLeadAgent G 17 5 :: ([h₁, h₂] ++ [virtualTrailAgent G h₂ 5]) := by
    rw [extendedObsList_cons]
    dsimp only [List.getLast_cons, List.getLast_singleton]
    split_ifs <;> first | rfl |
      (exfalso; dsimp [G] at *; rw [table2G_L_o, table2G_L_s] at *
       norm_num [CorridorAircraft.x_def, h₁, h₂] at *)
  have hreach0 : ReachesFarthestMergeInTime G E h₁ h₂ [] t_v0 0 :=
    benchmark_reach625 htv0_bd.1 (by linarith only [htv0_bd.2]) h1_exit.ge
      (fun _ hc ↦ False.elim (by simp at hc))
  have hk_len0 : 1 + 1 < (extendedObsList G 17 0 K).length := by rw [he0]; simp [K]
  have h0_k0 : (extendedObsList G 17 0 K)[0]'(by omega) = h₀ := by simp [he0, K]
  have h1_k0 : (extendedObsList G 17 0 K)[1]'(Nat.lt_of_succ_lt hk_len0) = h₁ := by simp [he0, K]
  have h2_k0 : (extendedObsList G 17 0 K)[1 + 1]'hk_len0 = h₂ := by simp [he0, K]
  have hfirst0 : IsFirstSafeValidIndex G E [] 17 t_v0 0 K 1 := by
    refine ⟨hk_len0, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [h1_k0, h2_k0]; exact h12_pass
    · rw [h1_k0, h2_k0]; exact hreach0
    · rintro ⟨hpj, _⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [h0_k0, h1_k0] at hpj
      simp only [passesTerminalSafety_def, pairLength_def, exitTime_def,
        CorridorAircraft.x_def, h₀, h₁] at hpj
      dsimp [G] at hpj; rw [table2G_L_m, table2G_L_s] at hpj; norm_num at hpj
  have hfirst0_obs : IsFirstSafeValidIndex G E [] 17 t_v0 0 (obsZoneList G K 0) 1 := by
    rw [hk_obs0]; exact hfirst0
  have h_ext0 : extendedObsList G 17 0 (obsZoneList G K 0) =
      [h₀, h₁, h₂, virtualTrailAgent G h₂ 0] := by rw [hk_obs0, he0]; rfl
  have h_ext5 : extendedObsList G 17 5 (obsZoneList G K 5) =
      [virtualLeadAgent G 17 5, h₁, h₂, virtualTrailAgent G h₂ 5] := by rw [hk_obs5, he5]; rfl
  have hk0 : 1 + 1 < (extendedObsList G 17 0 (obsZoneList G K 0)).length := by rw [h_ext0]; simp
  have h1_e0 : (extendedObsList G 17 0 (obsZoneList G K 0))[1]'(Nat.lt_of_succ_lt hk0) = h₁ := by
    simp [h_ext0]
  have h2_e0 : (extendedObsList G 17 0 (obsZoneList G K 0))[1 + 1]'hk0 = h₂ := by
    simp [h_ext0]
  have hout0 : IsAlgorithm1Output G E [] 17 5 K 0 0 ⟨h₁, h₂, 1, 0, 0⟩ := by
    have hsel := IsAlgorithm1Step.select (G := G) (E := E) (obsPos := [])
      (v_c_min := 17) (Δt := 5) (K := K) 0 0 1 hk0 hfirst0_obs
    have hres : (⟨(extendedObsList G 17 0 (obsZoneList G K 0))[1]'(Nat.lt_of_succ_lt hk0),
        (extendedObsList G 17 0 (obsZoneList G K 0))[1 + 1]'hk0,
        1, 0, 0⟩ : TacticalScheduleResult) = ⟨h₁, h₂, 1, 0, 0⟩ := by
      rw [h1_e0, h2_e0]
    rw [isAlgorithm1Output_def, ← hres]; exact hsel
  have hsound0 := isFirstSafeValidIndex_sound hfirst0_obs
    (by dsimp [G]; rw [table2G_L_m]; norm_num)
    (by change ((extendedObsList G 17 0 (obsZoneList G K 0))[1]'_).vx ≤
          ((extendedObsList G 17 0 (obsZoneList G K 0))[2]'_).vx
        simp only [h_ext0, List.getElem_cons_succ, List.getElem_cons_zero]; norm_num [h₁, h₂])
  have hnone0 : ∀ k, ¬ IsFirstSafeValidIndex G E [c_clear] 17 t_v0 0 (obsZoneList G K 0) k := by
    rintro k ⟨_, _, ⟨t_f, htvf, _, x, z, vx, vz, ux, uz, hadm⟩, _⟩
    have h0 := (hadm.2.2.2.2.2.2.1 t_v0 ⟨le_rfl, htvf⟩).2.2.2.2.2.1 c_clear (by simp)
    have hc0 : c_clear t_v0 0 = 0 := by change -20 * (t_v0 - t_v0) = 0; ring
    have hc1 : c_clear t_v0 1 = 0 := rfl
    rw [hadm.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.1, hc0, hc1] at h0
    dsimp [G] at h0; rw [table2G_s_f] at h0; norm_num at h0
  have hk_len5 : 1 + 1 < (extendedObsList G 17 5 (obsZoneList G K 5)).length := by rw [h_ext5]; simp
  have h0_e5 : (extendedObsList G 17 5 (obsZoneList G K 5))[0]'(by omega) =
      virtualLeadAgent G 17 5 := by simp [h_ext5]
  have h1_e5 : (extendedObsList G 17 5 (obsZoneList G K 5))[1]'(Nat.lt_of_succ_lt hk_len5) =
      h₁ := by simp [h_ext5]
  have h2_e5 : (extendedObsList G 17 5 (obsZoneList G K 5))[1 + 1]'hk_len5 = h₂ := by
    simp [h_ext5]
  have hfirst5 : IsFirstSafeValidIndex G E [c_clear] 17 (verticalTakeOffEndTime G E 5) 5
      (obsZoneList G K 5) 1 := by
    refine ⟨hk_len5, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [h1_e5, h2_e5]; exact h12_pass
    · rw [h1_e5, h2_e5, htv5_eq]
      exact benchmark_reach625 (by linarith only [htv0_bd.1]) (by linarith only [htv0_bd.2])
        h1_exit5.ge (fun c hc t ht ↦ by
          simp only [List.mem_singleton] at hc; subst hc
          have hx0 := (cubicHermite_x_range (b := 1000) (v₁ := 20) (t₀ := t_v0 + 5)
            (T := 62.5 - (t_v0 + 5)) (by linarith only [htv0_bd.2]) (by norm_num) (by norm_num)
            (by linarith only [htv0_bd.1]) ht).1
          have hcx : c_clear t 0 ≤ -100 := by
            change -20 * (t - t_v0) ≤ -100; linarith only [ht.1]
          nlinarith only [hx0, hcx, sq_nonneg (cubicHermite 8 274.5 0 (t_v0 + 5)
            (62.5 - (t_v0 + 5)) t - c_clear t 1)])
    · rintro ⟨hpj, _⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [h0_e5, h1_e5] at hpj
      simp only [passesTerminalSafety_def, pairLength_def, exitTime_def, virtualLeadAgent_def,
        CorridorAircraft.x_def, h₁] at hpj
      dsimp [G] at hpj; rw [table2G_L_m, table2G_L_s] at hpj; norm_num at hpj
  have hk5 : 1 + 1 < (extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5))).length := by
    simpa only [zero_add] using hk_len5
  have h1_e5' : (extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5)))[1]'
      (Nat.lt_of_succ_lt hk5) = h₁ := by simpa only [zero_add] using h1_e5
  have h2_e5' : (extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5)))[1 + 1]'hk5 = h₂ := by
    simpa only [zero_add] using h2_e5
  have hcond : ∃ a_old a_new,
      (extendedObsList G 17 0 (obsZoneList G K 0)).getLast? = some a_old ∧
      (extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5))).getLast? = some a_new ∧
      a_new.x (0 + 5) < a_old.x (0 + 5) := by
    refine ⟨virtualTrailAgent G h₂ 0, virtualTrailAgent G h₂ 5, ?_, ?_, ?_⟩
    · rw [h_ext0]; rfl
    · rw [show (0 + 5 : ℝ) = 5 by norm_num, h_ext5]; rfl
    · simp only [virtualTrailAgent_def, CorridorAircraft.x_def, h₂]; norm_num
  have hout1 : IsAlgorithm1Output G E [c_clear] 17 5 K 0 0 ⟨h₁, h₂, 1, 5, 5⟩ := by
    have hsel := IsAlgorithm1Step.select (G := G) (E := E) (obsPos := [c_clear])
      (v_c_min := 17) (Δt := 5) (K := K) (0 + 5) (0 + 5) 1 hk5
      (by simpa only [zero_add] using hfirst5)
    have hres : (⟨(extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5)))[1]'
          (Nat.lt_of_succ_lt hk5),
        (extendedObsList G 17 (0 + 5) (obsZoneList G K (0 + 5)))[1 + 1]'hk5,
        1, 0 + 5, 0 + 5⟩ : TacticalScheduleResult) = ⟨h₁, h₂, 1, 5, 5⟩ := by
      rw [h1_e5', h2_e5']; norm_num
    rw [isAlgorithm1Output_def, ← hres]
    exact IsAlgorithm1Step.delay_search 0 0 _ hnone0
      (IsAlgorithm1Step.delay_reenter 0 0 _ hcond hsel)
  have hsound1 := isFirstSafeValidIndex_sound hfirst5
    (by dsimp [G]; rw [table2G_L_m]; norm_num)
    (by change ((extendedObsList G 17 5 (obsZoneList G K 5))[1]'_).vx ≤
          ((extendedObsList G 17 5 (obsZoneList G K 5))[2]'_).vx
        simp only [h_ext5, List.getElem_cons_succ, List.getElem_cons_zero]; norm_num [h₁, h₂])
  have hvirt : ∀ t ≥ 0, G.L_s ≤ h₁.x t - (virtualMergedAgent G h₁).x t ∧
      G.L_s ≤ (virtualMergedAgent G h₁).x t - h₂.x t := fun t ht ↦
    virtualMergedAgent_preserves_separation (by
      rw [pairLength_def, CorridorAircraft.x_def, CorridorAircraft.x_def]
      dsimp [h₁, h₂, G]; rw [table2G_L_s]; linarith)
  have hinj : Function.Injective case2Vertiports := case2Vertiports_inj
  have hc1 : ∀ x ∈ case1InitialPositions, -G.L_o ≤ x ∧ x ≤ 0 := fun x hx ↦ by
    simp only [case1InitialPositions, List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp [G]; rw [table2G_L_o]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsound0_1 : ∀ t_f, IsSafePair G h₁ h₂ t_f := by
    have hs := hsound0.1
    change ∀ t_f, IsSafePair G ((extendedObsList G 17 0 (obsZoneList G K 0))[1]'_)
      ((extendedObsList G 17 0 (obsZoneList G K 0))[1 + 1]'_) t_f at hs
    rw [h1_e0, h2_e0] at hs; exact hs
  have hsound0_2 : MeetsValidityPrinciple G E h₁ h₂ [] t_v0 0 := by
    have hs := hsound0.2
    change MeetsValidityPrinciple G E ((extendedObsList G 17 0 (obsZoneList G K 0))[1]'_)
      ((extendedObsList G 17 0 (obsZoneList G K 0))[1 + 1]'_) [] t_v0 0 at hs
    rw [h1_e0, h2_e0] at hs; exact hs
  have hsound1_1 : ∀ t_f, IsSafePair G h₁ h₂ t_f := by
    have hs := hsound1.1
    change ∀ t_f, IsSafePair G ((extendedObsList G 17 5 (obsZoneList G K 5))[1]'_)
      ((extendedObsList G 17 5 (obsZoneList G K 5))[1 + 1]'_) t_f at hs
    rw [h1_e5, h2_e5] at hs; exact hs
  have hsound1_2 : MeetsValidityPrinciple G E h₁ h₂ [c_clear]
      (verticalTakeOffEndTime G E 5) 5 := by
    have hs := hsound1.2
    change MeetsValidityPrinciple G E ((extendedObsList G 17 5 (obsZoneList G K 5))[1]'_)
      ((extendedObsList G 17 5 (obsZoneList G K 5))[1 + 1]'_) [c_clear]
      (verticalTakeOffEndTime G E 5) 5 at hs
    rw [h1_e5, h2_e5] at hs; exact hs
  exact ⟨hvto, ⟨⟨h₁, h₂, 1, 0, 0⟩, hout0, rfl, rfl, rfl, rfl, rfl, hsound0_1, hsound0_2⟩,
    ⟨⟨h₁, h₂, 1, 5, 5⟩, hout1, rfl, rfl, rfl, rfl, hsound1_1, hsound1_2, hvirt⟩, hinj, hc1⟩

end NumericalBenchmarks

end Papers.arxiv_2508_15395
