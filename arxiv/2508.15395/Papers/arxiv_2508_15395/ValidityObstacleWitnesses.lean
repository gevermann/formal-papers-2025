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

public import Papers.arxiv_2508_15395.MergingPairValidity
public import Papers.arxiv_2508_15395.MultiLayerCorridor

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Post-Merge Obstacle Witnesses for Merging-Pair Validity (`arXiv:2508.15395v1`)

Sharp obstacle-trajectory counterexample and positive non-empty-obstacle witness for the
merging-pair validity equivalence (`proposition_3_1`) from Liu, Pan, Tan, Zhong, and Chen
(`arXiv:2508.15395v1`), proved under standard Lean axioms.

1. **Post-merge obstacle counterexample**: `erratum_pro01_obsPos_counterexample` exhibits a
   physically admissible concurrent obstacle trajectory `c_j` in the TM section that leaves an
   interior valid merging point open (`MeetsValidityPrinciple`) while blocking the farthest
   allowable merging point `p^a` throughout `[t_v, exitTime]` (`¬ ReachesFarthestMergeInTime`).
2. **Non-empty obstacle positive witness**: `witness_pro01_ahead_cruise_valid` exhibits a
   forward-cruising obstacle `c_M1` (ahead of `h_k`) that intersects the static TM-section
   corridor strip `[0, L_m - L_s]` during `[t_v, exitTime]` yet stays strictly clear along every
   feasible post-merge cruise segment `[t_f, t_f + (L_m - x'_f) / h_k.vx]`, establishing both
   `MeetsValidityPrinciple` and `ReachesFarthestMergeInTime` via `proposition_3_1` on
   `obsPos = [c_M1]`.

## Main declarations

- `erratum_pro01_obsPos_counterexample`
- `witness_pro01_ahead_cruise_valid`

## Source correspondence

From `section/`:
- `Tactical_conflict_management.tex`:
  `erratum_pro01_obsPos_counterexample`, `witness_pro01_ahead_cruise_valid`.
- `Numerical_Experiments.tex`: Table 2 benchmark parameters.
-/

public section

namespace Papers.arxiv_2508_15395

section PostMergeObstacleWitnesses

private lemma ite_pos' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs; rfl

private lemma table2G_L_d : table2Geometry.L_d = 30.5 := rfl
private lemma table2G_L_c : table2Geometry.L_c = 305 := rfl
private lemma table2G_L_m : table2Geometry.L_m = 1050 := rfl
private lemma table2G_L_o : table2Geometry.L_o = 600 := rfl
private lemma table2G_L_s : table2Geometry.L_s = 50 := rfl
private lemma table2G_s_f : table2Geometry.s_f = 50 := rfl
private lemma table2G_Θ : table2Geometry.Θ_dep = 2.58 * Real.pi / 180 := rfl
private lemma table2G_φ : table2Geometry.φ = 0 := rfl

private lemma table2E_m : table2EvtolVehicle.m = 240 := rfl
private lemma table2E_F : table2EvtolVehicle.F_max = 4800 := rfl
private lemma table2E_V : table2EvtolVehicle.V_max = 40 := rfl
private lemma table2E_g : table2EvtolVehicle.g = 9.81 := rfl
private lemma table2E_v : table2EvtolVehicle.v_TOSS = 8 := rfl
private lemma table2E_roc : table2EvtolVehicle.roc_max = 9 := rfl

private lemma table2G_topZ : table2Geometry.corridorTopZ = 274.5 := by
  rw [CorridorGeometry.corridorTopZ_def, table2G_φ, Real.cos_zero, table2G_L_c, table2G_L_d]
  norm_num

private lemma cubicHermite_z_le_224_5 {t : ℝ} (ht : t ∈ Set.Icc (10 : ℝ) 60)
    (hs5 : (t - 10) / 50 ≤ 1 / 2) :
    cubicHermite 8 274.5 0 10 50 t ≤ 224.5 := by
  set s := (t - 10) / 50
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
  have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 50)).mpr (by linarith only [ht.2])
  have h1 : s * (1 - s) ^ 2 ≤ 4 / 27 := by
    have : 4 / 27 - s * (1 - s) ^ 2 = (3 * s - 1) ^ 2 * (4 - 3 * s) / 27 := by ring
    nlinarith only [this, sq_nonneg (3 * s - 1), hs1]
  have h2 : s ^ 2 * (3 - 2 * s) ≤ 1 / 2 := by
    have : 1 / 2 - s ^ 2 * (3 - 2 * s) = (1 / 2 - s) * (1 + 2 * s - 2 * s ^ 2) := by ring
    nlinarith only [this, show 0 ≤ 1 / 2 - s by linarith only [hs5],
      show 0 ≤ 1 + 2 * s - 2 * s ^ 2 by nlinarith only [hs0, hs5]]
  have hz_eq : cubicHermite 8 274.5 0 10 50 t =
      400 * (s * (1 - s) ^ 2) + 274.5 * (s ^ 2 * (3 - 2 * s)) := by
    rw [cubicHermite_apply]; dsimp only [s]; ring
  linarith only [hz_eq, h1, h2]

private lemma fixed50_prob1_admissible {h_k h_next : CorridorAircraft}
    {obsPos : List (ℝ → EuclideanSpace ℝ (Fin 2))} {b vc : ℝ}
    (hb0 : 0 ≤ b) (hb_ub : b ≤ 1000) (hvc0 : 0 ≤ vc) (hcap : 50 * vc ≤ 3 * b)
    (hk_vx : h_k.vx = vc)
    (hvx_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      0 ≤ cubicHermite' 0 b vc 10 50 t ∧ cubicHermite' 0 b vc 10 50 t ≤ 38)
    (hux_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      -1.5 ≤ cubicHermite'' 0 b vc 10 50 t ∧ cubicHermite'' 0 b vc 10 50 t ≤ 1.8)
    (hk_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 b vc 10 50 t - h_k.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_k.z t) ^ 2)
    (hnext_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 b vc 10 50 t - h_next.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_next.z t) ^ 2)
    (hobs_sep : ∀ c ∈ obsPos, ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 b vc 10 50 t - c t 0) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - c t 1) ^ 2) :
    IsProb1Admissible table2Geometry table2EvtolVehicle h_k h_next obsPos 10 60 b
      (cubicHermite 0 b vc 10 50) (cubicHermite 8 274.5 0 10 50)
      (cubicHermite' 0 b vc 10 50) (cubicHermite' 8 274.5 0 10 50)
      (cubicHermite'' 0 b vc 10 50) (fun t ↦ cubicHermite'' 8 274.5 0 10 50 t + 9.81) := by
  have hz0 := table2G_topZ
  have h60 : (10 : ℝ) + 50 = 60 := by norm_num
  refine ⟨by norm_num, ⟨∅, (isDoubleIntegratorMotion_iff _ _ _ _ _ _ _ _ _).mpr fun t _ ↦
    ⟨hasDerivAt_cubicHermite (by norm_num) t,
      hasDerivAt_cubicHermite (by norm_num) t, hasDerivAt_cubicHermite' (by norm_num) t,
      (hasDerivAt_cubicHermite' (by norm_num) t).congr_deriv
        (by rw [table2G_φ, Real.cos_zero, table2E_g]; ring)⟩⟩,
    (continuous_cubicHermite 0 b vc 10 50).continuousOn,
    (continuous_cubicHermite 8 274.5 0 10 50).continuousOn,
    (continuous_cubicHermite' 0 b vc 10 50).continuousOn,
    (continuous_cubicHermite' 8 274.5 0 10 50).continuousOn, fun t ht ↦ ?_,
    ⟨cubicHermite_left 0 b vc 10 50, cubicHermite_left 8 274.5 0 10 50,
      cubicHermite'_left 0 b vc 10 50, by rw [cubicHermite'_left, table2E_v],
      by rw [← h60, cubicHermite_right (by norm_num)],
      by rw [← h60, cubicHermite_right (by norm_num), hz0],
      by rw [← h60, cubicHermite'_right (by norm_num), hk_vx],
      by rw [← h60, cubicHermite'_right (by norm_num)]⟩⟩
  have ht' : t ∈ Set.Icc (10 : ℝ) (10 + 50) := by rwa [h60]
  have hx_bd := cubicHermite_x_range (by norm_num) hb0 hvc0 hcap ht'
  have hz_bd := cubicHermite_z_range (v₀ := 8) (b := 274.5) (t₀ := 10) (T := 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
  have hvz_raw := cubicHermite'_z_bound (v₀ := 8) (b := 274.5) (t₀ := 10) (T := 50)
    (by norm_num) (by norm_num) (by norm_num) ht'
  have hvz_bd : 0 ≤ cubicHermite' 8 274.5 0 10 50 t ∧ cubicHermite' 8 274.5 0 10 50 t ≤ 8.5 :=
    ⟨hvz_raw.1, hvz_raw.2.trans (by norm_num)⟩
  have huz_bd := cubicHermite''_bounds (v₀ := 8) (b := 274.5) (v₁ := 0) (t₀ := 10) (T := 50)
    (lo := -0.4) (hi := 0.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht'
  have hvx := hvx_bd t ht; have hux := hux_bd t ht
  set s := (t - 10) / 50
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
  have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 50)).mpr (by linarith only [ht.2])
  have hols : cubicHermite 0 b vc 10 50 t * Real.tan table2Geometry.Θ_dep ≤
      cubicHermite 8 274.5 0 10 50 t * Real.cos table2Geometry.φ := by
    rw [table2G_φ, Real.cos_zero, mul_one, table2G_Θ]
    have htan0 : 0 ≤ Real.tan (2.58 * Real.pi / 180) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity [Real.pi_pos])
        (by linarith only [Real.pi_pos])
    have hx_s2 : cubicHermite 0 b vc 10 50 t ≤ 3000 * s ^ 2 := by
      have h1 : cubicHermite 0 b vc 10 50 t = s ^ 2 * ((1 - s) * (3 * b - 50 * vc) + s * b) := by
        rw [cubicHermite_apply]; dsimp only [s]; ring
      have hbr : (1 - s) * (3 * b - 50 * vc) + s * b ≤ 3000 := by
        nlinarith only [hs0, hs1, hb_ub, hvc0, hcap]
      nlinarith only [h1, hbr, sq_nonneg s]
    have hz_s : 400 * s * (1 - s) ^ 2 + 274.5 * s ^ 2 * (3 - 2 * s) =
        cubicHermite 8 274.5 0 10 50 t := by
      rw [cubicHermite_apply]; dsimp only [s]; ring
    have h08 : 0.08 * cubicHermite 0 b vc 10 50 t ≤ cubicHermite 8 274.5 0 10 50 t := by
      have hsub : s * (400 * (1 - s) ^ 2 + s * (274.5 * (3 - 2 * s) - 240)) ≥ 0 :=
        mul_nonneg hs0 (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg hs0 (by linarith only [hs1])))
      linarith only [hx_s2, hz_s, hsub]
    nlinarith only [h08, hx_bd.1, htan0, tan_deg_258_lt]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by rw [table2E_V]; norm_num,
      by rw [table2E_V]; nlinarith only [hvx.1, hvx.2, hvz_bd.1, hvz_bd.2]⟩,
    by rw [table2G_φ, Real.sin_zero, table2E_m, table2E_F]
       nlinarith only [hux.1, hux.2, huz_bd.1, huz_bd.2],
    by rw [table2G_φ, Real.cos_zero, mul_one, table2E_roc]; linarith only [hvz_bd.2],
    hk_sep t ht, hnext_sep t ht, fun c hc ↦ hobs_sep c hc t ht,
    hx_bd.1, by rw [table2G_L_m]; linarith only [hx_bd.2, hb_ub],
    hz_bd.1, by rw [hz0]; exact hz_bd.2, hols⟩

private noncomputable def errObsZ (t : ℝ) : ℝ :=
  if t ≤ 105 then 249.5 else 237 + 12.5 * Real.cos (Real.pi * (t - 105) / 10)

private noncomputable def errObsVz (t : ℝ) : ℝ :=
  if t ≤ 105 then 0 else -12.5 * (Real.pi / 10) * Real.sin (Real.pi * (t - 105) / 10)

private noncomputable def errObsUz (t : ℝ) : ℝ :=
  if t ≤ 105 then 9.81 else 9.81 - 12.5 * (Real.pi / 10) ^ 2 * Real.cos (Real.pi * (t - 105) / 10)

private noncomputable def errObsTraj (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1000, errObsZ t]

private lemma errObs_continuous :
    ContinuousOn errObsZ (Set.Icc 10 120) ∧ ContinuousOn errObsVz (Set.Icc 10 120) := by
  refine ⟨?_, ?_⟩
  · exact continuousOn_piecewise_Icc (by norm_num) (by norm_num) continuousOn_const
      (Continuous.continuousOn (by fun_prop)) (by simp; norm_num)
  · exact continuousOn_piecewise_Icc (by norm_num) (by norm_num) continuousOn_const
      (Continuous.continuousOn (by fun_prop)) (by simp)

private lemma errObs_motion :
    IsDoubleIntegratorMotion (Set.Ioo 10 120 \ ({105} : Finset ℝ))
      (fun _ ↦ 1000) errObsZ (fun _ ↦ 0) errObsVz (fun _ ↦ 0) errObsUz
      table2EvtolVehicle.g table2Geometry.φ := by
  rw [isDoubleIntegratorMotion_iff]
  intro t ht
  rw [table2E_g, table2G_φ, Real.cos_zero, mul_one]
  have hne : t ≠ 105 := fun heq ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr heq))
  refine ⟨hasDerivAt_const t (1000 : ℝ), ?_, hasDerivAt_const t (0 : ℝ), ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev := Iio_mem_nhds hlt
      have h0 : errObsVz t = 0 := by dsimp [errObsVz]; exact ite_pos' hlt.le
      rw [h0]
      exact (hasDerivAt_const t (249.5 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le)
    · have hev := Ioi_mem_nhds hgt; have hnl : ¬ t ≤ 105 := not_le.mpr hgt
      have hu : HasDerivAt (fun u ↦ Real.pi * (u - 105) / 10) (Real.pi / 10) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 105) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (105 : ℝ))
        simpa using ((hsub.const_mul Real.pi).div_const 10).congr_deriv (by ring)
      have hdz : HasDerivAt (fun u ↦ 237 + 12.5 * Real.cos (Real.pi * (u - 105) / 10))
          (errObsVz t) t := by
        convert (hasDerivAt_const t (237 : ℝ)).fun_add (hu.cos.const_mul (12.5 : ℝ)) using 1
        dsimp [errObsVz]; rw [ite_neg' hnl]; ring
      exact hdz.congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs))
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev := Iio_mem_nhds hlt
      have h0 : errObsUz t - 9.81 = 0 := by dsimp [errObsUz]; rw [ite_pos' hlt.le]; ring
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_pos' hs.le)
    · have hev := Ioi_mem_nhds hgt; have hnl : ¬ t ≤ 105 := not_le.mpr hgt
      have hu : HasDerivAt (fun u ↦ Real.pi * (u - 105) / 10) (Real.pi / 10) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 105) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (105 : ℝ))
        simpa using ((hsub.const_mul Real.pi).div_const 10).congr_deriv (by ring)
      have hdv : HasDerivAt (fun u ↦ -12.5 * (Real.pi / 10) *
          Real.sin (Real.pi * (u - 105) / 10)) (errObsUz t - 9.81) t := by
        convert hu.sin.const_mul (-12.5 * (Real.pi / 10)) using 1
        dsimp [errObsUz]; rw [ite_neg' hnl]; ring
      exact hdv.congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun _ hs ↦ ite_neg' (not_le.mpr hs))

private lemma errObs_bounds (h_k h_next : CorridorAircraft)
    (hkx : ∀ t, h_k.x t = -150 + 10 * t) (hnx : ∀ t, h_next.x t = -500 + 10 * t)
    (hkz : ∀ t, h_k.z t = 274.5) (hnz : ∀ t, h_next.z t = 274.5) :
    ∀ t ∈ Set.Icc (10 : ℝ) 120,
      Real.sqrt ((0 : ℝ) ^ 2 + errObsVz t ^ 2) ≤ table2EvtolVehicle.V_max ∧
      (table2EvtolVehicle.m * 0) ^ 2 + (table2EvtolVehicle.m * errObsUz t) ^ 2 ≤
        table2EvtolVehicle.F_max ^ 2 -
          (table2EvtolVehicle.m * table2EvtolVehicle.g * Real.sin table2Geometry.φ) ^ 2 ∧
      errObsVz t * Real.cos table2Geometry.φ < table2EvtolVehicle.roc_max ∧
      table2Geometry.s_f ^ 2 ≤ (errObsTraj t 0 - h_k.x t) ^ 2 + (errObsTraj t 1 - h_k.z t) ^ 2 ∧
      table2Geometry.s_f ^ 2 ≤
        (errObsTraj t 0 - h_next.x t) ^ 2 + (errObsTraj t 1 - h_next.z t) ^ 2 ∧
      0 ≤ errObsTraj t 0 ∧ errObsTraj t 0 ≤ table2Geometry.L_m ∧
      0 ≤ errObsTraj t 1 ∧ errObsTraj t 1 ≤ table2Geometry.corridorTopZ ∧
      errObsTraj t 0 * Real.tan table2Geometry.Θ_dep ≤
        errObsTraj t 1 * Real.cos table2Geometry.φ := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi1 : Real.pi < 3.15 := Real.pi_lt_d2
  have hz0 := table2G_topZ
  intro t ht
  have hv_abs : |errObsVz t| ≤ 4 := by
    dsimp [errObsVz]; split_ifs
    · norm_num
    · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
        abs_of_nonneg (by positivity)]
      calc 12.5 * (Real.pi / 10) * |Real.sin (Real.pi * (t - 105) / 10)|
          ≤ 12.5 * (3.15 / 10) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ ≤ 4 := by norm_num
  have hv_bd := abs_le.mp hv_abs
  have hu_abs : |errObsUz t| ≤ 11.1 := by
    dsimp [errObsUz]; split_ifs
    · norm_num
    · have h1 : |12.5 * (Real.pi / 10) ^ 2 * Real.cos (Real.pi * (t - 105) / 10)| ≤
          12.5 * (3.15 / 10) ^ 2 * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
        gcongr; exact Real.abs_cos_le_one _
      have h2 : |9.81 - 12.5 * (Real.pi / 10) ^ 2 * Real.cos (Real.pi * (t - 105) / 10)| ≤
          9.81 + |12.5 * (Real.pi / 10) ^ 2 * Real.cos (Real.pi * (t - 105) / 10)| :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by norm_num)])
      linarith only [h1, h2]
  have hu_bd := abs_le.mp hu_abs
  have hz_range : 224.5 ≤ errObsZ t ∧ errObsZ t ≤ 249.5 := by
    dsimp [errObsZ]; split_ifs
    · norm_num
    · have hc := Real.cos_le_one (Real.pi * (t - 105) / 10)
      have hc' := Real.neg_one_le_cos (Real.pi * (t - 105) / 10)
      constructor <;> linarith only [hc, hc']
  have hc0 : errObsTraj t 0 = 1000 := rfl
  have hc1 : errObsTraj t 1 = errObsZ t := rfl
  have hsep_k : table2Geometry.s_f ^ 2 ≤
      (errObsTraj t 0 - h_k.x t) ^ 2 + (errObsTraj t 1 - h_k.z t) ^ 2 := by
    rw [hc0, hc1, hkz t, table2G_s_f]
    by_cases ht110 : t ≤ 110
    · have hx : 50 ≤ 1000 - h_k.x t := by rw [hkx t]; linarith only [ht110]
      nlinarith only [hx, sq_nonneg (errObsZ t - 274.5)]
    · have hgt : 110 < t := lt_of_not_ge ht110
      have hnl : ¬ t ≤ 105 := by linarith only [hgt]
      set u := t - 115
      have hu_lo : -5 ≤ u := by dsimp [u]; linarith only [hgt]
      have hu_hi : u ≤ 5 := by dsimp [u]; linarith only [ht.2]
      have hcos_eq : Real.cos (Real.pi * (t - 105) / 10) = -Real.cos (Real.pi * u / 10) := by
        rw [show Real.pi * (t - 105) / 10 = Real.pi * u / 10 + Real.pi by dsimp [u]; ring,
          Real.cos_add_pi]
      have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u / 10)
      have hpi_sq : Real.pi ^ 2 ≤ 9.9225 := by nlinarith only [hpi0, hpi1]
      have hquad_u : 12.5 * ((Real.pi * u / 10) ^ 2 / 2) ≤ 0.63 * u ^ 2 := by
        rw [show 12.5 * ((Real.pi * u / 10) ^ 2 / 2) = (12.5 / 200) * Real.pi ^ 2 * u ^ 2 by ring]
        nlinarith only [hpi_sq, sq_nonneg u]
      have hz_diff : errObsZ t = 237 - 12.5 * Real.cos (Real.pi * u / 10) := by
        dsimp [errObsZ]; rw [ite_neg' hnl, hcos_eq]; ring
      have hdz_lb : 50 - 0.63 * u ^ 2 ≤ 274.5 - errObsZ t := by
        linarith only [hz_diff, hcos_lb, hquad_u]
      have hdz_nn : 0 ≤ 50 - 0.63 * u ^ 2 := by nlinarith only [hu_lo, hu_hi]
      have hdz_sq : (50 - 0.63 * u ^ 2) ^ 2 ≤ (errObsZ t - 274.5) ^ 2 := by
        have h : (50 - 0.63 * u ^ 2) ^ 2 ≤ (274.5 - errObsZ t) ^ 2 := by
          nlinarith only [hdz_lb, hdz_nn]
        linarith only [h, show (errObsZ t - 274.5) ^ 2 = (274.5 - errObsZ t) ^ 2 by ring]
      have hkx_sq : (1000 - h_k.x t) ^ 2 = 100 * u ^ 2 := by
        rw [hkx t]; dsimp [u]; ring
      have hsum : (50 - 0.63 * u ^ 2) ^ 2 + 100 * u ^ 2 =
          2500 + u ^ 2 * (37 + 0.3969 * u ^ 2) := by ring
      nlinarith only [hdz_sq, hkx_sq, hsum, sq_nonneg u]
  have hsep_next : table2Geometry.s_f ^ 2 ≤
      (errObsTraj t 0 - h_next.x t) ^ 2 + (errObsTraj t 1 - h_next.z t) ^ 2 := by
    rw [hc0, hc1, hnx t, hnz t, table2G_s_f]
    have hx : 300 ≤ 1000 - (-500 + 10 * t) := by linarith only [ht.2]
    nlinarith only [hx, sq_nonneg (errObsZ t - 274.5)]
  have hols : errObsTraj t 0 * Real.tan table2Geometry.Θ_dep ≤
      errObsTraj t 1 * Real.cos table2Geometry.φ := by
    rw [hc0, hc1, table2G_Θ, table2G_φ, Real.cos_zero, mul_one]
    linarith only [tan_deg_258_lt, hz_range.1]
  exact ⟨Real.sqrt_le_iff.mpr ⟨by rw [table2E_V]; norm_num,
      by rw [table2E_V]; nlinarith only [hv_bd.1, hv_bd.2]⟩,
    by rw [table2G_φ, Real.sin_zero, table2E_m, table2E_F]; nlinarith only [hu_bd.1, hu_bd.2],
    by rw [table2G_φ, Real.cos_zero, mul_one, table2E_roc]; linarith only [hv_bd.2],
    hsep_k, hsep_next, by rw [hc0]; norm_num, by rw [hc0, table2G_L_m]; norm_num,
    by rw [hc1]; linarith only [hz_range.1], by rw [hc1, hz0]; linarith only [hz_range.2], hols⟩

/-- **Erratum counterexample (obstacle avoidance along post-merge corridor cruise)**:
on `(table2Geometry, table2EvtolVehicle)` with `t_v = 10`, `t_q = 0`, and cruising observation-zone
pair `h_k` at `-150` and `h_next` at `-500` (speed `10`, always safe with `pairLength = 350`),
there exists a physically admissible concurrent obstacle trajectory `c_j` inside the TM section
(satisfying piecewise double-integrator dynamics, speed, thrust, RoC, range, OLS, and `s_f`
separation from `h_k` and `h_next` throughout `[10, 120]`) such that `[c_j]` permits a valid
interior merge (`MeetsValidityPrinciple` at `x'_f = 450, t_f = 60`) yet blocks every admissible
reach of the farthest allowable merging point `p^a` (`¬ ReachesFarthestMergeInTime`). -/
theorem erratum_pro01_obsPos_counterexample :
    let G := table2Geometry
    let E := table2EvtolVehicle
    let h_k : CorridorAircraft := ⟨-150, G.corridorTopZ, 10, 0, 0⟩
    let h_next : CorridorAircraft := ⟨-500, G.corridorTopZ, 10, 0, 0⟩
    ∃ (c_j : ℝ → EuclideanSpace ℝ (Fin 2)) (vz uz : ℝ → ℝ),
      IsCorridorCruising G h_k ∧ IsCorridorCruising G h_next ∧
      inObservationZone G 0 h_k ∧ inObservationZone G 0 h_next ∧
      PassesTerminalSafety G h_k h_next ∧
      (∀ t_f, IsSafePair G h_k h_next t_f) ∧
      (∃ F : Finset ℝ, IsDoubleIntegratorMotion
        (Set.Ioo 10 (exitTime G h_k 0) \ (F : Set ℝ))
        (fun t ↦ c_j t 0) (fun t ↦ c_j t 1) (fun _ ↦ 0) vz (fun _ ↦ 0) uz E.g G.φ) ∧
      ContinuousOn (fun t ↦ c_j t 0) (Set.Icc 10 (exitTime G h_k 0)) ∧
      ContinuousOn (fun t ↦ c_j t 1) (Set.Icc 10 (exitTime G h_k 0)) ∧
      ContinuousOn vz (Set.Icc 10 (exitTime G h_k 0)) ∧
      (∀ t ∈ Set.Icc 10 (exitTime G h_k 0),
        Real.sqrt ((0 : ℝ) ^ 2 + vz t ^ 2) ≤ E.V_max ∧
        (E.m * 0) ^ 2 + (E.m * uz t) ^ 2 ≤ E.F_max ^ 2 - (E.m * E.g * Real.sin G.φ) ^ 2 ∧
        vz t * Real.cos G.φ < E.roc_max ∧
        G.s_f ^ 2 ≤ (c_j t 0 - h_k.x t) ^ 2 + (c_j t 1 - h_k.z t) ^ 2 ∧
        G.s_f ^ 2 ≤ (c_j t 0 - h_next.x t) ^ 2 + (c_j t 1 - h_next.z t) ^ 2 ∧
        0 ≤ c_j t 0 ∧ c_j t 0 ≤ G.L_m ∧
        0 ≤ c_j t 1 ∧ c_j t 1 ≤ G.corridorTopZ ∧
        c_j t 0 * Real.tan G.Θ_dep ≤ c_j t 1 * Real.cos G.φ) ∧
      MeetsValidityPrinciple G E h_k h_next [c_j] 10 0 ∧
      ¬ ReachesFarthestMergeInTime G E h_k h_next [c_j] 10 0 := by
  have hz0 := table2G_topZ
  have h60 : (10 : ℝ) + 50 = 60 := by norm_num
  intro G E h_k h_next
  have hk : IsCorridorCruising G h_k := (isCorridorCruising_iff G h_k).mpr ⟨rfl, rfl, by norm_num⟩
  have hnext : IsCorridorCruising G h_next :=
    (isCorridorCruising_iff G h_next).mpr ⟨rfl, rfl, by norm_num⟩
  have hobs_k : inObservationZone G 0 h_k := by
    simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def,
      G, table2G_L_o, h_k]; norm_num
  have hobs_next : inObservationZone G 0 h_next := by
    simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def,
      G, table2G_L_o, h_next]; norm_num
  have hpass : PassesTerminalSafety G h_k h_next := by
    simp only [passesTerminalSafety_def, pairLength_def, exitTime_def, CorridorAircraft.x_def,
      G, table2G_L_m, table2G_L_s, h_k, h_next]; norm_num
  have hsafe : ∀ t_f, IsSafePair G h_k h_next t_f :=
    fun _ ↦ isSafePair_of_passesTerminalSafety (by norm_num) hpass
  have hexit : exitTime G h_k 0 = 120 := by
    simp only [exitTime_def, CorridorAircraft.x_def, G, table2G_L_m, h_k]; norm_num
  have hkx : ∀ t, h_k.x t = -150 + 10 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_k]; ring
  have hnx : ∀ t, h_next.x t = -500 + 10 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_next]; ring
  have hkz : ∀ t, h_k.z t = 274.5 := fun t ↦ (hk.z_eq t).trans hz0
  have hnz : ∀ t, h_next.z t = 274.5 := fun t ↦ (hnext.z_eq t).trans hz0
  have hreach60 : reachTime h_k 450 0 = 60 := by
    simp only [reachTime_def, CorridorAircraft.x_def, h_k]; norm_num
  have hvx_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      0 ≤ cubicHermite' 0 400 10 10 50 t ∧ cubicHermite' 0 400 10 10 50 t ≤ 38 := fun t ht ↦ by
    have h := cubicHermite'_x_bound (b := 400) (v₁ := 10) (t₀ := 10) (T := 50)
      (by norm_num) (by norm_num) (by norm_num) (by rwa [h60])
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  have hux_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      -1.5 ≤ cubicHermite'' 0 400 10 10 50 t ∧ cubicHermite'' 0 400 10 10 50 t ≤ 1.8 :=
    fun t ht ↦ cubicHermite''_bounds (v₀ := 0) (b := 400) (v₁ := 10) (t₀ := 10) (T := 50)
      (lo := -1.5) (hi := 1.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rwa [h60])
  have hk_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 400 10 10 50 t - h_k.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_k.z t) ^ 2 := fun t ht ↦ by
    set s := (t - 10) / 50
    rw [hkx t, hkz t]
    by_cases hs5 : s ≤ 1 / 2
    · have hz_ub := cubicHermite_z_le_224_5 ht hs5
      nlinarith only [hz_ub, sq_nonneg (cubicHermite 0 400 10 10 50 t - (-150 + 10 * t))]
    · have ht_eq : -150 + 10 * t = -50 + 500 * s := by dsimp [s]; ring
      have hid : (-150 + 10 * t) - cubicHermite 0 400 10 10 50 t - 50 =
          100 * (1 - s) ^ 2 * (3 * s - 1) := by
        rw [ht_eq, cubicHermite_apply]; dsimp only [s]; ring
      have h50 : 50 ≤ (-150 + 10 * t) - cubicHermite 0 400 10 10 50 t := by
        nlinarith only [hid, show 1 / 2 < s from lt_of_not_ge hs5, sq_nonneg (1 - s)]
      nlinarith only [h50, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - 274.5)]
  have hnext_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 400 10 10 50 t - h_next.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_next.z t) ^ 2 := fun t ht ↦ by
    set s := (t - 10) / 50
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 50)).mpr (by linarith only [ht.2])
    have ht_eq : -500 + 10 * t = -400 + 500 * s := by dsimp [s]; ring
    have hid : cubicHermite 0 400 10 10 50 t - (-500 + 10 * t) =
        300 - 100 * (1 - s) ^ 2 * (3 * s - 1) := by
      rw [ht_eq, cubicHermite_apply]; dsimp only [s]; ring
    have hub : (1 - s) ^ 2 * (3 * s - 1) ≤ 2 := by
      have hs1_sq : (1 - s) ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [hs0, hs1, hs1_sq, sq_nonneg (1 - s)]
    rw [hnx t, hnz t]
    nlinarith only [hid, hub, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - 274.5)]
  have hobs_sep : ∀ c ∈ [errObsTraj], ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 400 10 10 50 t - c t 0) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - c t 1) ^ 2 := fun c hc t ht ↦ by
    simp only [List.mem_singleton] at hc; subst hc
    have hx400 := (cubicHermite_x_range (b := 400) (v₁ := 10) (t₀ := 10) (T := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rwa [h60])).2
    have hc0 : errObsTraj t 0 = 1000 := rfl
    rw [hc0]; nlinarith only [hx400, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - errObsTraj t 1)]
  have hadm := fixed50_prob1_admissible (b := 400) (vc := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl hvx_bd hux_bd hk_sep hnext_sep hobs_sep
  have hmeet : MeetsValidityPrinciple G E h_k h_next [errObsTraj] 10 0 := by
    refine ⟨450, by norm_num, by dsimp [G]; rw [table2G_L_m]; norm_num, 60, by norm_num,
      hreach60.ge, cubicHermite 0 400 10 10 50, cubicHermite 8 274.5 0 10 50,
      cubicHermite' 0 400 10 10 50, cubicHermite' 8 274.5 0 10 50,
      cubicHermite'' 0 400 10 10 50, fun t ↦ cubicHermite'' 8 274.5 0 10 50 t + 9.81, ?_⟩
    rw [show (450 : ℝ) - G.L_s = 400 by dsimp [G]; rw [table2G_L_s]; norm_num]
    exact hadm
  have hfail : ¬ ReachesFarthestMergeInTime G E h_k h_next [errObsTraj] 10 0 := by
    rintro ⟨t_f, htv, htf_exit, x, z, vx, vz, ux, uz, _, _, _, _, _, _, hpt, _, _, _, _,
      hxtf, hztf, _, _⟩
    rw [hexit] at htf_exit
    have hp := hpt t_f ⟨htv, le_rfl⟩
    have hk_at := hp.2.2.2.1
    have hobs_at := hp.2.2.2.2.2.1 errObsTraj (by simp)
    rw [hxtf, hztf, hkz t_f] at hk_at
    rw [hxtf, hztf] at hobs_at
    have hc0 : errObsTraj t_f 0 = 1000 := rfl
    have hc1 : errObsTraj t_f 1 = errObsZ t_f := rfl
    have h1000 : G.L_m - G.L_s = 1000 := by
      dsimp [G]; rw [table2G_L_m, table2G_L_s]; norm_num
    rw [h1000, show G.corridorTopZ = 274.5 from hz0, show G.s_f = 50 from rfl] at hk_at hobs_at
    rw [hc0, hc1] at hobs_at
    by_cases ht105 : t_f ≤ 105
    · have hz : errObsZ t_f = 249.5 := ite_pos' ht105
      rw [hz] at hobs_at; norm_num at hobs_at
    · by_cases ht110 : t_f ≤ 110
      · have hgt : 105 < t_f := lt_of_not_ge ht105
        have hangle_lo : -(Real.pi / 2) ≤ Real.pi * (t_f - 105) / 10 := by
          have : 0 ≤ Real.pi * (t_f - 105) / 10 :=
            div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hgt.le)) (by norm_num)
          linarith only [this, Real.pi_pos]
        have hangle_hi : Real.pi * (t_f - 105) / 10 ≤ Real.pi / 2 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith only [Real.pi_pos, ht110]
        have hcos0 : 0 ≤ Real.cos (Real.pi * (t_f - 105) / 10) :=
          Real.cos_nonneg_of_mem_Icc ⟨hangle_lo, hangle_hi⟩
        have hz_ge : 237 ≤ errObsZ t_f := by
          dsimp [errObsZ]; rw [ite_neg' ht105]; linarith only [hcos0]
        have hz_le : errObsZ t_f ≤ 249.5 := by
          dsimp [errObsZ]; rw [ite_neg' ht105]
          linarith only [Real.cos_le_one (Real.pi * (t_f - 105) / 10)]
        nlinarith only [hobs_at, hz_ge, hz_le]
      · rcases lt_or_eq_of_le htf_exit with hlt120 | rfl
        · have h110 : 110 < t_f := lt_of_not_ge ht110
          have hkx_lo : 950 < h_k.x t_f := by rw [hkx t_f]; linarith only [h110]
          have hkx_hi : h_k.x t_f < 1050 := by rw [hkx t_f]; linarith only [hlt120]
          nlinarith only [hk_at, hkx_lo, hkx_hi]
        · have hz120 : errObsZ 120 = 237 := by
            dsimp [errObsZ]; rw [ite_neg' (by norm_num)]
            rw [show Real.pi * (120 - 105) / 10 = Real.pi / 2 + Real.pi by ring,
              Real.cos_add_pi, Real.cos_pi_div_two]; ring
          rw [hz120] at hobs_at; norm_num at hobs_at
  exact ⟨errObsTraj, errObsVz, errObsUz, hk, hnext, hobs_k, hobs_next, hpass, hsafe,
    ⟨{105}, hexit ▸ errObs_motion⟩, ContinuousOn.congr continuousOn_const (fun _ _ ↦ rfl),
    hexit ▸ errObs_continuous.1, hexit ▸ errObs_continuous.2,
    hexit ▸ errObs_bounds h_k h_next hkx hnx hkz hnz, hmeet, hfail⟩

/-- **Non-empty obstacle positive witness for merging-pair validity**: on `(table2Geometry,
table2EvtolVehicle)` with `t_v = 10`, `t_q = 0`, cruising observation-zone pair `h_k` at `-330` and
`h_next` at `-580` (both at speed `23`), and a forward-cruising obstacle `c_M1` at `-130 + 23 * t`
(`200 m` ahead of `h_k`), naive full-rectangle strip clearance over `[10, 60] × [0, 1000]` fails
(at `t = 40, x' = 790`), yet every admissible merging trajectory satisfies post-merge cruise
clearance along `[t_f, t_f + (L_m - x'_f) / 23]`. Thus `proposition_3_1` applies with
`obsPos = [c_M1]` and both `MeetsValidityPrinciple` and `ReachesFarthestMergeInTime` hold. -/
theorem witness_pro01_ahead_cruise_valid :
    let G := table2Geometry
    let E := table2EvtolVehicle
    let h_k : CorridorAircraft := ⟨-330, G.corridorTopZ, 23, 0, 0⟩
    let h_next : CorridorAircraft := ⟨-580, G.corridorTopZ, 23, 0, 0⟩
    let c_M1 : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![-130 + 23 * t, G.corridorTopZ]
    IsCorridorCruising G h_k ∧ IsCorridorCruising G h_next ∧
      inObservationZone G 0 h_k ∧ inObservationZone G 0 h_next ∧
      (∀ t_f, IsSafePair G h_k h_next t_f) ∧
      (∃ t ∈ Set.Icc (10 : ℝ) (exitTime G h_k 0), ∃ x' ∈ Set.Icc (0 : ℝ) (G.L_m - G.L_s),
        (x' - c_M1 t 0) ^ 2 + (G.corridorTopZ - c_M1 t 1) ^ 2 < G.s_f ^ 2) ∧
      (MeetsValidityPrinciple G E h_k h_next [c_M1] 10 0 ↔
        ReachesFarthestMergeInTime G E h_k h_next [c_M1] 10 0) ∧
      ReachesFarthestMergeInTime G E h_k h_next [c_M1] 10 0 ∧
      MeetsValidityPrinciple G E h_k h_next [c_M1] 10 0 := by
  have hG := table2Geometry_wellFormed
  have hE := table2EvtolVehicle_wellFormed
  have hz0 := table2G_topZ
  have h60 : (10 : ℝ) + 50 = 60 := by norm_num
  intro G E h_k h_next c_M1
  have hk : IsCorridorCruising G h_k := (isCorridorCruising_iff G h_k).mpr ⟨rfl, rfl, by norm_num⟩
  have hnext : IsCorridorCruising G h_next :=
    (isCorridorCruising_iff G h_next).mpr ⟨rfl, rfl, by norm_num⟩
  have hobs_k : inObservationZone G 0 h_k := by
    simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def,
      G, table2G_L_o, h_k]; norm_num
  have hobs_next : inObservationZone G 0 h_next := by
    simp only [inObservationZone_def, CorridorAircraft.x_def, CorridorAircraft.z_def,
      G, table2G_L_o, h_next]; norm_num
  have hpass : PassesTerminalSafety G h_k h_next := by
    simp only [passesTerminalSafety_def, pairLength_def, exitTime_def, CorridorAircraft.x_def,
      G, table2G_L_m, table2G_L_s, h_k, h_next]; norm_num
  have hsafe : ∀ t_f, IsSafePair G h_k h_next t_f :=
    fun _ ↦ isSafePair_of_passesTerminalSafety (by norm_num) hpass
  have hexit : exitTime G h_k 0 = 60 := by
    simp only [exitTime_def, CorridorAircraft.x_def, G, table2G_L_m, h_k]; norm_num
  have hstrip : ∃ t ∈ Set.Icc (10 : ℝ) (exitTime G h_k 0),
      ∃ x' ∈ Set.Icc (0 : ℝ) (G.L_m - G.L_s),
        (x' - c_M1 t 0) ^ 2 + (G.corridorTopZ - c_M1 t 1) ^ 2 < G.s_f ^ 2 := by
    refine ⟨40, ⟨by norm_num, by rw [hexit]; norm_num⟩, 790,
      ⟨by norm_num, by dsimp [G]; rw [table2G_L_m, table2G_L_s]; norm_num⟩, ?_⟩
    have hc0 : c_M1 40 0 = 790 := by change -130 + 23 * 40 = 790; norm_num
    have hc1 : c_M1 40 1 = G.corridorTopZ := rfl
    rw [hc0, hc1]; dsimp [G]; rw [table2G_s_f]; norm_num
  have hequiv : MeetsValidityPrinciple G E h_k h_next [c_M1] 10 0 ↔
      ReachesFarthestMergeInTime G E h_k h_next [c_M1] 10 0 := by
    refine proposition_3_1 hG hE hk hnext (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ hsafe _) ?_
    intro x'_f t_f x z vx vz ux uz _ _ htv _ hadm c hc t _
    simp only [List.mem_singleton] at hc; subst hc
    have hc0 : ∀ s, c_M1 s 0 = -130 + 23 * s := fun _ ↦ rfl
    have hc1 : ∀ s, c_M1 s 1 = G.corridorTopZ := fun _ ↦ rfl
    have hpt := hadm.2.2.2.2.2.2.1 t_f (Set.right_mem_Icc.mpr htv)
    have htf := hpt.2.2.2.2.2.1 c_M1 (by simp)
    rw [hadm.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.1] at htf
    rw [hc0 t_f, hc1 t_f, sub_self, zero_pow two_ne_zero, add_zero] at htf
    rw [hc0 t, hc1 t, sub_self, zero_pow two_ne_zero, add_zero]
    have hdx : (x'_f - G.L_s) + h_k.vx * (t - t_f) - (-130 + 23 * t) =
        (x'_f - G.L_s) - (-130 + 23 * t_f) := by
      rw [show h_k.vx = 23 from rfl]; ring
    rwa [hdx]
  have hkx : ∀ t, h_k.x t = -330 + 23 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_k]; ring
  have hnx : ∀ t, h_next.x t = -580 + 23 * t := fun t ↦ by
    simp only [CorridorAircraft.x_def, h_next]; ring
  have hkz : ∀ t, h_k.z t = 274.5 := fun t ↦ (hk.z_eq t).trans hz0
  have hnz : ∀ t, h_next.z t = 274.5 := fun t ↦ (hnext.z_eq t).trans hz0
  have hvx_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      0 ≤ cubicHermite' 0 1000 23 10 50 t ∧ cubicHermite' 0 1000 23 10 50 t ≤ 38 := fun t ht ↦ by
    have h := cubicHermite'_x_bound (b := 1000) (v₁ := 23) (t₀ := 10) (T := 50)
      (by norm_num) (by norm_num) (by norm_num) (by rwa [h60])
    exact ⟨h.1, h.2.trans (by norm_num)⟩
  have hux_bd : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      -1.5 ≤ cubicHermite'' 0 1000 23 10 50 t ∧ cubicHermite'' 0 1000 23 10 50 t ≤ 1.8 :=
    fun t ht ↦ cubicHermite''_bounds (v₀ := 0) (b := 1000) (v₁ := 23) (t₀ := 10) (T := 50)
      (lo := -1.5) (hi := 1.8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rwa [h60])
  have hk_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 23 10 50 t - h_k.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_k.z t) ^ 2 := fun t ht ↦ by
    set s := (t - 10) / 50
    rw [hkx t, hkz t]
    by_cases hs5 : s ≤ 1 / 2
    · have hz_ub := cubicHermite_z_le_224_5 ht hs5
      nlinarith only [hz_ub, sq_nonneg (cubicHermite 0 1000 23 10 50 t - (-330 + 23 * t))]
    · have ht_eq : -330 + 23 * t = -100 + 1150 * s := by dsimp [s]; ring
      have hid : (-330 + 23 * t) - cubicHermite 0 1000 23 10 50 t - 50 =
          50 * (1 - s) ^ 2 * (17 * s - 3) := by
        rw [ht_eq, cubicHermite_apply]; dsimp only [s]; ring
      have h50 : 50 ≤ (-330 + 23 * t) - cubicHermite 0 1000 23 10 50 t := by
        nlinarith only [hid, show 1 / 2 < s from lt_of_not_ge hs5, sq_nonneg (1 - s)]
      nlinarith only [h50, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - 274.5)]
  have hnext_sep : ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 23 10 50 t - h_next.x t) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - h_next.z t) ^ 2 := fun t ht ↦ by
    set s := (t - 10) / 50
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 50)).mpr (by linarith only [ht.2])
    have ht_eq : -580 + 23 * t = -350 + 1150 * s := by dsimp [s]; ring
    have hid : cubicHermite 0 1000 23 10 50 t - (-580 + 23 * t) =
        200 - 50 * (1 - s) ^ 2 * (17 * s - 3) := by
      rw [ht_eq, cubicHermite_apply]; dsimp only [s]; ring
    have h1 : s * (1 - s) ^ 2 ≤ 4 / 27 := by
      have : 4 / 27 - s * (1 - s) ^ 2 = (3 * s - 1) ^ 2 * (4 - 3 * s) / 27 := by ring
      nlinarith only [this, sq_nonneg (3 * s - 1), hs1]
    have hub : (1 - s) ^ 2 * (17 * s - 3) ≤ 17 * (4 / 27) := by
      have h17 : (1 - s) ^ 2 * (17 * s - 3) ≤ 17 * (s * (1 - s) ^ 2) := by
        nlinarith only [sq_nonneg (1 - s)]
      linarith only [h17, h1]
    rw [hnx t, hnz t]
    nlinarith only [hid, hub, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - 274.5)]
  have hobs_sep : ∀ c ∈ [c_M1], ∀ t ∈ Set.Icc (10 : ℝ) 60,
      (50 : ℝ) ^ 2 ≤ (cubicHermite 0 1000 23 10 50 t - c t 0) ^ 2 +
        (cubicHermite 8 274.5 0 10 50 t - c t 1) ^ 2 := fun c hc t ht ↦ by
    simp only [List.mem_singleton] at hc; subst hc
    set s := (t - 10) / 50
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
    have hs1 : s ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 50)).mpr (by linarith only [ht.2])
    have hc0 : c_M1 t 0 = 100 + 1150 * s := by
      change -130 + 23 * t = 100 + 1150 * s; dsimp [s]; ring
    have hid : c_M1 t 0 - cubicHermite 0 1000 23 10 50 t =
        250 + 50 * (1 - s) ^ 2 * (17 * s - 3) := by
      rw [hc0, cubicHermite_apply]; dsimp only [s]; ring
    have hlb : -3 ≤ (1 - s) ^ 2 * (17 * s - 3) := by
      have hs1_sq : (1 - s) ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [hs0, hs1_sq, sq_nonneg (1 - s)]
    have h50 : 50 ≤ c_M1 t 0 - cubicHermite 0 1000 23 10 50 t := by linarith only [hid, hlb]
    nlinarith only [h50, sq_nonneg (cubicHermite 8 274.5 0 10 50 t - c_M1 t 1)]
  have hadm := fixed50_prob1_admissible (b := 1000) (vc := 23) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl hvx_bd hux_bd hk_sep hnext_sep hobs_sep
  have hreach : ReachesFarthestMergeInTime G E h_k h_next [c_M1] 10 0 := by
    refine ⟨60, by norm_num, hexit.ge, cubicHermite 0 1000 23 10 50, cubicHermite 8 274.5 0 10 50,
      cubicHermite' 0 1000 23 10 50, cubicHermite' 8 274.5 0 10 50,
      cubicHermite'' 0 1000 23 10 50, fun t ↦ cubicHermite'' 8 274.5 0 10 50 t + 9.81, ?_⟩
    rw [show G.L_m - G.L_s = 1000 by dsimp [G]; rw [table2G_L_m, table2G_L_s]; norm_num]
    exact hadm
  exact ⟨hk, hnext, hobs_k, hobs_next, hsafe, hstrip, hequiv, hreach, hequiv.mpr hreach⟩

end PostMergeObstacleWitnesses

end Papers.arxiv_2508_15395
