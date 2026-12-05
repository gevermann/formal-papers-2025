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

public import Papers.arxiv_2508_15395.OperationalControl
public import Papers.arxiv_2508_15395.MultiLayerCorridor

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Net-Thrust Bound and Tilted-Plane Cost-Ordering Counterexamples (`arXiv:2508.15395v1`)

Formalization of the tilted-plane net-thrust constraint counterexamples
(`erratum_sub_c5_upper_bound_ne_disk`, `erratum_sub_c5_lower_bound_infeasible`) and the
free-terminal-time physical vs. double-integrator cost-order reversal counterexample
(`erratum_prob2_prob4_cost_order_reversal`) from Liu, Pan, Tan, Zhong, and Chen
(`arXiv:2508.15395v1`), proved under standard Lean axioms.

## Main declarations

- **Net-thrust bound counterexamples**: `erratum_sub_c5_upper_bound_ne_disk` (upper bound
  `√(F_max^2 - (m g sin φ)^2) < F_max` strictly tighter than the planar control disk) and
  `erratum_sub_c5_lower_bound_infeasible` (lower range `0 ≤ F < |m g sin φ|` infeasible for
  lateral equilibrium and producing a negative radicand).
- **Tilted-plane objective counterexample**: `erratum_prob2_prob4_cost_order_reversal` (two
  smooth admissible trajectories on `tiltedCorridorGeometry` with `t_f1 = 44.8 < 45 = t_f2` whose
  cost ordering reverses between `prob4Cost` and `prob2Cost`).
-/

public section

namespace Papers.arxiv_2508_15395

/-! ### 1. Net-thrust upper and lower bound counterexamples on tilted planes -/

section ThrustBoundCounterexamples

/-- **Counterexample (net-thrust upper bound)**: on the well-formed tilted parameters
`(tiltedCorridorGeometry, table2EvtolVehicle)` with `φ = π / 6`, choosing `F = F_max = 4800` and
`θ = 0` gives a double-integrator control `u = toDoubleIntegratorU m g φ F_max 0` that satisfies
the disk constraint `(m u_x')^2 + (m u_z')^2 ≤ F_max^2 - (m g sin φ)^2` while `F` strictly
exceeds `√(F_max^2 - (m g sin φ)^2)`. -/
theorem erratum_sub_c5_upper_bound_ne_disk :
    let E := table2EvtolVehicle
    let φ := tiltedCorridorGeometry.φ
    let F := E.F_max
    let u := toDoubleIntegratorU E.m E.g φ F 0
    (E.m * u.1) ^ 2 + (E.m * u.2) ^ 2 ≤ E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2 ∧
      Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2) < F := by
  dsimp only
  rw [table2EvtolVehicle_def, tiltedCorridorGeometry_def]
  dsimp only
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hF_lo : (240 : ℝ) * |(9.81 : ℝ) * Real.sin (Real.pi / 6)| ≤ 4800 := by
    rw [hsin]; norm_num
  have hdisk := (toDoubleIntegratorU_mem_disk (m := 240) (g := 9.81) (φ := Real.pi / 6)
    (F := 4800) (θ := 0) (F_max := 4800) (by norm_num) hF_lo le_rfl).1
  refine ⟨hdisk, ?_⟩
  rw [hsin]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- **Counterexample (net-thrust lower bound)**: on `(tiltedCorridorGeometry, table2EvtolVehicle)`
with `φ = π / 6`, choosing `F = 500` satisfies `0 ≤ F ≤ √(F_max^2 - (m g sin φ)^2)` yet violates
the necessary lateral-balance bound `m * |g * sin φ| ≤ F`, so the radicand
`1 - (m * g * sin φ / F)^2` is negative and no `α, β, γ` can satisfy the lateral equilibrium
equation `(F / m) * rotatedThrustDir φ α β γ 1 = -g * sin φ`. -/
theorem erratum_sub_c5_lower_bound_infeasible :
    let E := table2EvtolVehicle
    let φ := tiltedCorridorGeometry.φ
    let F : ℝ := 500
    0 ≤ F ∧ F ≤ Real.sqrt (E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2) ∧
      1 - (E.m * E.g * Real.sin φ / F) ^ 2 < 0 ∧
      ∀ α β γ : ℝ, (F / E.m) * rotatedThrustDir φ α β γ 1 ≠ -E.g * Real.sin φ := by
  dsimp only
  rw [table2EvtolVehicle_def, tiltedCorridorGeometry_def]
  dsimp only
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  refine ⟨by norm_num, by rw [hsin]; exact Real.le_sqrt_of_sq_le (by norm_num),
    by rw [hsin]; norm_num, ?_⟩
  intro α β γ heq
  rw [hsin] at heq
  have hsq := rotatedThrustDir_sq_sum (Real.pi / 6) α β γ
  rw [Fin.sum_univ_three] at hsq
  have ha1_le : (rotatedThrustDir (Real.pi / 6) α β γ 1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (rotatedThrustDir (Real.pi / 6) α β γ 0),
      sq_nonneg (rotatedThrustDir (Real.pi / 6) α β γ 2)]
  have ha1_val : rotatedThrustDir (Real.pi / 6) α β γ 1 = -(240 * 9.81 * (1 / 2)) / 500 := by
    linarith
  rw [ha1_val] at ha1_le
  norm_num at ha1_le

end ThrustBoundCounterexamples

/-! ### 2. Tilted-plane cost-order reversal counterexample -/

section CostOrderCounterexample

private lemma tilted_φ : tiltedCorridorGeometry.φ = Real.pi / 6 := by
  rw [tiltedCorridorGeometry_def]
private lemma tilted_L_d : tiltedCorridorGeometry.L_d = 30.5 := by rw [tiltedCorridorGeometry_def]
private lemma tilted_L_c : tiltedCorridorGeometry.L_c = 305 := by rw [tiltedCorridorGeometry_def]
private lemma tilted_L_m : tiltedCorridorGeometry.L_m = 1050 := by rw [tiltedCorridorGeometry_def]
private lemma tilted_L_s : tiltedCorridorGeometry.L_s = 50 := by rw [tiltedCorridorGeometry_def]
private lemma tilted_s_f : tiltedCorridorGeometry.s_f = 50 := by rw [tiltedCorridorGeometry_def]
private lemma tilted_Θ : tiltedCorridorGeometry.Θ_dep = 2.58 * Real.pi / 180 := by
  rw [tiltedCorridorGeometry_def]

private lemma table2E_m : table2EvtolVehicle.m = 240 := by rw [table2EvtolVehicle_def]
private lemma table2E_F : table2EvtolVehicle.F_max = 4800 := by rw [table2EvtolVehicle_def]
private lemma table2E_V : table2EvtolVehicle.V_max = 40 := by rw [table2EvtolVehicle_def]
private lemma table2E_g : table2EvtolVehicle.g = 9.81 := by rw [table2EvtolVehicle_def]
private lemma table2E_v : table2EvtolVehicle.v_TOSS = 8 := by rw [table2EvtolVehicle_def]
private lemma table2E_roc : table2EvtolVehicle.roc_max = 9 := by rw [table2EvtolVehicle_def]

private lemma tiltedTopZ_bounds :
    (316.94 : ℝ) < tiltedCorridorGeometry.corridorTopZ ∧
      tiltedCorridorGeometry.corridorTopZ < 316.97 ∧
      tiltedCorridorGeometry.corridorTopZ * (Real.sqrt 3 / 2) = 274.5 ∧
      tiltedCorridorGeometry.corridorTopZ ^ 2 = 100467 := by
  have hcos : Real.cos tiltedCorridorGeometry.φ = Real.sqrt 3 / 2 := by
    rw [tilted_φ, Real.cos_pi_div_six]
  have hmul : tiltedCorridorGeometry.corridorTopZ * (Real.sqrt 3 / 2) = 274.5 := by
    rw [← hcos, tiltedCorridorGeometry.corridorTopZ_mul_cos (by rw [hcos]; positivity)]
    rw [tilted_L_c, tilted_L_d]; norm_num
  have hzsq : tiltedCorridorGeometry.corridorTopZ ^ 2 = 100467 := by
    have : (tiltedCorridorGeometry.corridorTopZ * (Real.sqrt 3 / 2)) ^ 2 = 274.5 ^ 2 := by rw [hmul]
    nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hz0 : 0 ≤ tiltedCorridorGeometry.corridorTopZ := by
    have := sqrt3_bounds.1; nlinarith only [hmul, this]
  exact ⟨by nlinarith only [hzsq, hz0], by nlinarith only [hzsq, hz0], hmul, hzsq⟩

private noncomputable def errPert (T A t : ℝ) : ℝ :=
  -(A / 2) * (1 - Real.cos (24 * Real.pi * t / T))
private noncomputable def errPert' (T A t : ℝ) : ℝ :=
  -(A / 2) * (24 * Real.pi / T) * Real.sin (24 * Real.pi * t / T)
private noncomputable def errPert'' (T A t : ℝ) : ℝ :=
  -(A / 2) * (24 * Real.pi / T) ^ 2 * Real.cos (24 * Real.pi * t / T)

private lemma errPert_derivs {T A : ℝ} (t : ℝ) :
    HasDerivAt (errPert T A) (errPert' T A t) t ∧
      HasDerivAt (errPert' T A) (errPert'' T A t) t := by
  have hl : HasDerivAt (fun u ↦ 24 * Real.pi * u / T) (24 * Real.pi / T) t :=
    (((hasDerivAt_id t).const_mul (24 * Real.pi)).div_const T).congr_deriv (by ring)
  exact ⟨(((hasDerivAt_const t 1).sub hl.cos).const_mul (-(A / 2))).congr_deriv
      (by dsimp [errPert']; ring),
    (hl.sin.const_mul (-(A / 2) * (24 * Real.pi / T))).congr_deriv (by dsimp [errPert'']; ring)⟩

private lemma errPert_bounds {T A : ℝ} (hT : 44.8 ≤ T) (hA0 : 0 ≤ A) (hA1 : A ≤ 0.74) (t : ℝ) :
    (-1440 * A * (t / T) ^ 2 ≤ errPert T A t ∧ errPert T A t ≤ 0) ∧
      (-A ≤ errPert T A t) ∧ |errPert' T A t| ≤ 0.7 ∧ |errPert'' T A t| ≤ 1.1 := by
  have hT_pos : 0 < T := by linarith only [hT]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpt : 24 * Real.pi / T ≤ 1.69 := by rw [div_le_iff₀ hT_pos]; nlinarith only [hT, hpi]
  have hsin_bd : Real.sin (12 * Real.pi * t / T) ^ 2 ≤ 1440 * (t / T) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := 12 * Real.pi * t / T)
    have h2 : Real.sin (12 * Real.pi * t / T) ^ 2 ≤ (12 * Real.pi * t / T) ^ 2 := by
      rw [← sq_abs (Real.sin (12 * Real.pi * t / T)), ← sq_abs (12 * Real.pi * t / T)]; gcongr
    calc Real.sin (12 * Real.pi * t / T) ^ 2 ≤ (12 * Real.pi) ^ 2 * (t / T) ^ 2 := by
          simpa [mul_pow, div_pow, mul_div_assoc] using h2
      _ ≤ 1440 * (t / T) ^ 2 := mul_le_mul_of_nonneg_right
          (by nlinarith only [Real.pi_pos, hpi]) (sq_nonneg _)
  have hcos_eq : errPert T A t = -A * Real.sin (12 * Real.pi * t / T) ^ 2 := by
    dsimp [errPert]
    have h1 : 1 - Real.cos (24 * Real.pi * t / T) = 2 * Real.sin (12 * Real.pi * t / T) ^ 2 := by
      rw [show 24 * Real.pi * t / T = 2 * (12 * Real.pi * t / T) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (12 * Real.pi * t / T)]
    rw [h1]; ring
  refine ⟨⟨hcos_eq ▸ by nlinarith only [hA0, hsin_bd],
    hcos_eq ▸ by nlinarith only [hA0, sq_nonneg (Real.sin (12 * Real.pi * t / T))]⟩,
    hcos_eq ▸ by nlinarith only [hA0, Real.sin_sq_le_one (12 * Real.pi * t / T)], ?_, ?_⟩
  · dsimp [errPert']
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith only [hA0]),
      abs_of_nonneg (by positivity [Real.pi_pos, hT_pos])]
    calc A / 2 * (24 * Real.pi / T) * |Real.sin (24 * Real.pi * t / T)|
        ≤ 0.74 / 2 * 1.69 * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ 0.7 := by norm_num
  · dsimp [errPert'']
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith only [hA0]),
      abs_of_nonneg (sq_nonneg _)]
    calc A / 2 * (24 * Real.pi / T) ^ 2 * |Real.cos (24 * Real.pi * t / T)|
        ≤ 0.74 / 2 * 1.69 ^ 2 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 1.1 := by norm_num

private noncomputable def errHd : CorridorAircraft :=
  ⟨0, tiltedCorridorGeometry.corridorTopZ, 18, 0, 0⟩
private noncomputable def errHnext : CorridorAircraft :=
  ⟨-600, tiltedCorridorGeometry.corridorTopZ, 5, 0, 0⟩

private lemma errPert_zero_right {T A : ℝ} (hT : T ≠ 0) :
    errPert T A T = 0 ∧ errPert' T A T = 0 := by
  have h24 : 24 * Real.pi * T / T = ((12 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hT]; ring
  have h24' : 24 * Real.pi * T / T = ((24 : ℕ) : ℝ) * Real.pi := by push_cast; field_simp [hT]
  dsimp [errPert, errPert']
  rw [h24, Real.cos_nat_mul_two_pi, ← h24, h24', Real.sin_nat_mul_pi]; simp

private lemma tiltedCubic_prob4_admissible (T A : ℝ) (hT_lo : 44.8 ≤ T) (hT_hi : T ≤ 45)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 0.74) :
    IsProb4Admissible tiltedCorridorGeometry table2EvtolVehicle errHd errHnext [] 0 T 0
      (fun t ↦ cubicHermite 0 (18 * T - 50) 18 0 T t + errPert T A t)
      (cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T)
      (fun t ↦ cubicHermite' 0 (18 * T - 50) 18 0 T t + errPert' T A t)
      (cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T)
      (fun t ↦ cubicHermite'' 0 (18 * T - 50) 18 0 T t + errPert'' T A t)
      (fun t ↦ cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t +
        9.81 * (Real.sqrt 3 / 2)) := by
  set b := 18 * T - 50; obtain ⟨hzlo, hzhi, hzmul, _⟩ := tiltedTopZ_bounds
  obtain ⟨hs3lo, hs3hi⟩ := sqrt3_bounds; have hT_pos : 0 < T := by linarith only [hT_lo]
  have hcos_eq : Real.cos tiltedCorridorGeometry.φ = Real.sqrt 3 / 2 := by
    rw [tilted_φ, Real.cos_pi_div_six]
  have hsin_eq : Real.sin tiltedCorridorGeometry.φ = 1 / 2 := by
    rw [tilted_φ, Real.sin_pi_div_six]
  have hp_0 : errPert T A 0 = 0 ∧ errPert' T A 0 = 0 := by simp [errPert, errPert']
  obtain ⟨hp_T1, hp_T2⟩ := errPert_zero_right (A := A) hT_pos.ne'
  rw [isProb4Admissible_def]
  refine ⟨hT_pos.le, ⟨∅, (isDoubleIntegratorMotion_iff _ _ _ _ _ _ _ _ _).mpr fun t _ ↦ ?_⟩,
    (continuous_cubicHermite 0 b 18 0 T).continuousOn.add
      (Continuous.continuousOn (by unfold errPert; fun_prop)),
    (continuous_cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T).continuousOn,
    (continuous_cubicHermite' 0 b 18 0 T).continuousOn.add
      (Continuous.continuousOn (by unfold errPert'; fun_prop)),
    (continuous_cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T).continuousOn,
    Continuous.intervalIntegrable
      (((continuous_cubicHermite'' 0 b 18 0 T).add
        (by unfold errPert''; fun_prop)).pow 2 |>.add
        ((continuous_cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T).add
          continuous_const |>.pow 2)) 0 T,
    fun t ht ↦ ?_, ?_⟩
  · have hp := errPert_derivs (T := T) (A := A) t
    exact ⟨(hasDerivAt_cubicHermite hT_pos.ne' t).add hp.1,
      hasDerivAt_cubicHermite hT_pos.ne' t,
      (hasDerivAt_cubicHermite' hT_pos.ne' t).add hp.2,
      (hasDerivAt_cubicHermite' hT_pos.ne' t).congr_deriv
        (by rw [hcos_eq, table2E_g]; ring)⟩
  · have htT : t ∈ Set.Icc (0 : ℝ) (0 + T) := by simpa using ht
    set s := t / T; have hs0 : 0 ≤ s := div_nonneg ht.1 hT_pos.le
    have hs1 : s ≤ 1 := (div_le_one hT_pos).mpr ht.2
    have hxb := cubicHermite_x_range (b := b) (v₁ := 18) (t₀ := 0) (T := T) hT_pos
      (by dsimp [b]; linarith only [hT_lo]) (by norm_num) (by dsimp [b]; linarith only [hT_lo]) htT
    have hvxb := cubicHermite'_x_bound (b := b) (v₁ := 18) (t₀ := 0) (T := T) hT_pos (by norm_num)
      (by dsimp [b]; linarith only [hT_lo]) htT
    have hbt : 16.88 ≤ b / T ∧ b / T ≤ 16.9 := by
      rw [le_div_iff₀ hT_pos, div_le_iff₀ hT_pos]; dsimp [b]
      exact ⟨by nlinarith only [hT_lo, hT_hi], by nlinarith only [hT_lo, hT_hi]⟩
    have hvx_ub : cubicHermite' 0 b 18 0 T t ≤ 23.0 := by
      set D := 6 * (b / T) - 3 * (18 : ℝ); set Av := 6 * (b / T) - 2 * (18 : ℝ)
      have hD : 47.2 ≤ D := by dsimp [D]; linarith only [hbt.1]
      have hAv : 0 ≤ Av ∧ Av ≤ 65.4 := ⟨by dsimp [Av]; linarith only [hbt.1],
        by dsimp [Av]; linarith only [hbt.2]⟩
      have hfrac : Av ^ 2 / (4 * D) ≤ 23.0 := by
        rw [div_le_iff₀ (by linarith only [hD])]; nlinarith only [hD, hAv.1, hAv.2]
      linarith only [hvxb.2, hfrac]
    have hux_bd := cubicHermite''_bounds (v₀ := 0) (b := b) (v₁ := 18) (t₀ := 0)
      (lo := -1.5) (hi := 1.5) hT_pos
      (by rw [le_div_iff₀ hT_pos]; linarith only [hT_lo, hbt.1])
      (by rw [div_le_iff₀ hT_pos]; linarith only [hT_lo, hbt.2])
      (by rw [le_div_iff₀ hT_pos]; linarith only [hT_lo, hbt.2])
      (by rw [div_le_iff₀ hT_pos]; linarith only [hT_lo, hbt.1]) htT
    have hzb := cubicHermite_z_range (v₀ := 8) (b := tiltedCorridorGeometry.corridorTopZ)
      (t₀ := 0) (T := T) hT_pos (by linarith only [hzlo]) (by norm_num)
      (by linarith only [hzlo, hT_hi]) htT
    have hzw : cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
        Real.cos tiltedCorridorGeometry.φ = cubicHermite (4 * Real.sqrt 3) 274.5 0 0 T t := by
      rw [hcos_eq, cubicHermite_apply, cubicHermite_apply]
      linear_combination (3 * ((t - 0) / T) ^ 2 - 2 * ((t - 0) / T) ^ 3) * hzmul
    have hvzw : cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
        Real.cos tiltedCorridorGeometry.φ = cubicHermite' (4 * Real.sqrt 3) 274.5 0 0 T t := by
      rw [hcos_eq, cubicHermite'_apply, cubicHermite'_apply]
      have hzdiv : tiltedCorridorGeometry.corridorTopZ / T * (Real.sqrt 3 / 2) = 274.5 / T := by
        field_simp [hT_pos.ne']; linarith only [hzmul]
      linear_combination (6 * ((t - 0) / T) - 6 * ((t - 0) / T) ^ 2) * hzdiv
    have hvzw_b := cubicHermite'_z_bound (v₀ := 4 * Real.sqrt 3) (b := 274.5) (t₀ := 0) (T := T)
      hT_pos (by positivity) (by
        rw [mul_div_assoc', lt_div_iff₀ hT_pos]
        have h4 : 4 * (4 * Real.sqrt 3) * T ≤ 4 * (4 * 1.7321) * 45 :=
          mul_le_mul (by linarith only [hs3hi]) hT_hi hT_pos.le (by positivity)
        linarith only [h4]) htT
    have hvzw_le : cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
        Real.cos tiltedCorridorGeometry.φ ≤ 8.4 := by
      rw [hvzw]
      have h274 : 6.1 ≤ 274.5 / T ∧ 274.5 / T ≤ 6.13 := by
        rw [le_div_iff₀ hT_pos, div_le_iff₀ hT_pos]
        exact ⟨by nlinarith only [hT_lo, hT_hi], by nlinarith only [hT_lo, hT_hi]⟩
      set Dz := 6 * (274.5 / T) - 3 * (4 * Real.sqrt 3)
      set Az := 6 * (274.5 / T) - 4 * (4 * Real.sqrt 3)
      have hAz : 0 ≤ Az ∧ Az ≤ 9.1 := ⟨by dsimp [Az]; nlinarith only [h274.1, hs3hi],
        by dsimp [Az]; nlinarith only [h274.2, hs3lo]⟩
      have hDz : 15.8 ≤ Dz := by dsimp [Dz]; nlinarith only [h274.1, hs3hi]
      have hfrac : Az ^ 2 / (4 * Dz) ≤ 1.35 := by
        rw [div_le_iff₀ (by linarith only [hDz])]; nlinarith only [hAz.1, hAz.2, hDz]
      linarith only [hvzw_b.2, hfrac, hs3hi]
    have hvz_bd : 0 ≤ cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ∧
        cubicHermite' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ≤ 9.8 := by
      rw [← hvzw] at hvzw_b
      exact ⟨nonneg_of_mul_nonneg_left hvzw_b.1 (by rw [hcos_eq]; positivity),
        by rw [hcos_eq] at hvzw_le; nlinarith only [hvzw_le, hs3lo]⟩
    have huz0 : -0.65 ≤ cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ∧
        cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ≤ 0.3 := by
      have hzt : 7.04 ≤ tiltedCorridorGeometry.corridorTopZ / T ∧
          tiltedCorridorGeometry.corridorTopZ / T ≤ 7.08 := by
        rw [le_div_iff₀ hT_pos, div_le_iff₀ hT_pos]
        exact ⟨by nlinarith only [hzlo, hT_hi], by nlinarith only [hzhi, hT_lo]⟩
      exact cubicHermite''_bounds hT_pos
        (by rw [le_div_iff₀ hT_pos]; linarith only [hT_lo, hzt.1])
        (by rw [div_le_iff₀ hT_pos]; linarith only [hT_lo, hzt.2])
        (by rw [le_div_iff₀ hT_pos]; linarith only [hT_lo, hzt.2])
        (by rw [div_le_iff₀ hT_pos]; linarith only [hT_lo, hzt.1]) htT
    obtain ⟨⟨hp_lo, hp_hi⟩, hp_ge, hp'_bd, hp''_bd⟩ := errPert_bounds hT_lo hA0 hA1 t
    have hp'_abs := abs_le.mp hp'_bd; have hp''_abs := abs_le.mp hp''_bd
    have hx_nonneg : 0 ≤ cubicHermite 0 b 18 0 T t + errPert T A t := by
      have heq : cubicHermite 0 b 18 0 T t = s ^ 2 * ((1 - s) * (3 * b - T * 18) + s * b) := by
        rw [cubicHermite_apply]; dsimp [s]; ring
      by_cases hs4 : s ≤ 1 / 4
      · have hx_lb : 1280 * s ^ 2 ≤ cubicHermite 0 b 18 0 T t := by
          rw [heq]; nlinarith only [show 1280 ≤ (1 - s) * (3 * b - T * 18) + s * b by
            dsimp [b]; nlinarith only [hT_lo, hs0, hs4], sq_nonneg s]
        nlinarith only [hx_lb, hp_lo, hA1, sq_nonneg s]
      · have hx_lb : 47 ≤ cubicHermite 0 b 18 0 T t := by
          rw [heq]; nlinarith only [show 756 ≤ (1 - s) * (3 * b - T * 18) + s * b by
            dsimp [b]; nlinarith only [hT_lo, hs0, hs1],
            show 1 / 16 ≤ s ^ 2 by nlinarith only [lt_of_not_ge hs4]]
        linarith only [hx_lb, hp_ge, hA1]
    have hhd_sep : tiltedCorridorGeometry.s_f ^ 2 ≤
        (cubicHermite 0 b 18 0 T t + errPert T A t - errHd.x t) ^ 2 +
        (cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t - errHd.z t) ^ 2 := by
      rw [show errHd.x t = 18 * t by simp [errHd, CorridorAircraft.x_def],
        show errHd.z t = tiltedCorridorGeometry.corridorTopZ by
          simp [errHd, CorridorAircraft.z_def],
        tilted_s_f]
      by_cases ht4 : t ≤ 4
      · have hs4 : s ≤ 4 / 44.8 := by
          dsimp [s]; rw [div_le_iff₀ hT_pos]; nlinarith only [ht4, hT_lo]
        have hT3 : T * (4 * Real.sqrt 3) ≤ 312 := by
          have h45 : T * (4 * Real.sqrt 3) ≤ 45 * (4 * 1.7321) :=
            mul_le_mul hT_hi (by linarith only [hs3hi]) (by positivity) (by norm_num)
          linarith only [h45]
        have hzw_ub : cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
            (Real.sqrt 3 / 2) ≤ 40 := by
          rw [← hcos_eq, hzw, show cubicHermite (4 * Real.sqrt 3) 274.5 0 0 T t =
            s * (T * (4 * Real.sqrt 3) * (1 - s) ^ 2 + 274.5 * s * (3 - 2 * s))
              by rw [cubicHermite_apply]; dsimp [s]; ring]
          have h2 : T * (4 * Real.sqrt 3) * (1 - s) ^ 2 ≤ 312 :=
            by nlinarith only [hT3, show (1 - s) ^ 2 ≤ 1 by nlinarith only [hs0, hs4]]
          nlinarith only [hs0, hs4, h2,
            show 274.5 * s * (3 - 2 * s) ≤ 80 by nlinarith only [hs0, hs4]]
        have hz_sub : 200 ≤ tiltedCorridorGeometry.corridorTopZ -
            cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t := by
          nlinarith only [hzlo, hzw_ub, hs3lo]
        nlinarith only [hz_sub, sq_nonneg (cubicHermite 0 b 18 0 T t + errPert T A t - 18 * t)]
      · have hbase_eq : 18 * t - cubicHermite 0 b 18 0 T t =
            50 + (T - t) ^ 2 * ((18 * T - 100) * s - 50) / T ^ 2 := by
          rw [cubicHermite_apply]; dsimp [b, s]; field_simp [hT_pos.ne']; ring
        have hlin_ge : 0 ≤ (18 * T - 100) * s - 50 := by
          have hs_ge4 : 4 / T ≤ s := div_le_div_of_nonneg_right (lt_of_not_ge ht4).le hT_pos.le
          have h4T : 4 / 45 ≤ 4 / T := by
            rw [div_le_div_iff₀ (by norm_num) hT_pos]; linarith only [hT_hi]
          nlinarith only [show 700 ≤ 18 * T - 100 by linarith only [hT_lo], hs_ge4, h4T]
        have hdiff : 50 ≤ 18 * t - (cubicHermite 0 b 18 0 T t + errPert T A t) := by
          linarith only [hbase_eq, div_nonneg (mul_nonneg (sq_nonneg (T - t)) hlin_ge)
            (sq_nonneg T), hp_hi]
        nlinarith only [hdiff, sq_nonneg
          (cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t -
            tiltedCorridorGeometry.corridorTopZ)]
    have hols : (cubicHermite 0 b 18 0 T t + errPert T A t) *
          Real.tan tiltedCorridorGeometry.Θ_dep ≤
        cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
          Real.cos tiltedCorridorGeometry.φ := by
      have htan0 : 0 ≤ Real.tan tiltedCorridorGeometry.Θ_dep :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two
          (by rw [tilted_Θ]; positivity [Real.pi_pos])
          (by rw [tilted_Θ]; linarith only [Real.pi_pos])
      have htan1 : Real.tan tiltedCorridorGeometry.Θ_dep < 0.08 := tilted_Θ ▸ tan_deg_258_lt
      have hdiff_s : cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
          Real.cos tiltedCorridorGeometry.φ - 0.08 * cubicHermite 0 b 18 0 T t =
          s * (T * (4 * Real.sqrt 3) * (1 - s) ^ 2 +
            s * (274.5 * (3 - 2 * s) - 0.08 * ((1 - s) * (3 * b - T * 18) + s * b))) := by
        rw [hzw, cubicHermite_apply, cubicHermite_apply]; dsimp [s]; ring
      have hbrack : 0 ≤ 274.5 * (3 - 2 * s) - 0.08 * ((1 - s) * (3 * b - T * 18) + s * b) := by
        have h1 : (1 - s) * (3 * b - T * 18) + s * b ≤ 1470 := by
          dsimp [b]; nlinarith only [hT_lo, hT_hi, hs0, hs1]
        nlinarith only [h1, hs1]
      have hnn : 0 ≤ s * (T * (4 * Real.sqrt 3) * (1 - s) ^ 2 +
          s * (274.5 * (3 - 2 * s) - 0.08 * ((1 - s) * (3 * b - T * 18) + s * b))) :=
        mul_nonneg hs0 (add_nonneg (mul_nonneg (mul_nonneg hT_pos.le (by positivity))
          (sq_nonneg _)) (mul_nonneg hs0 hbrack))
      have h08 : 0.08 * (cubicHermite 0 b 18 0 T t + errPert T A t) ≤
          cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t *
            Real.cos tiltedCorridorGeometry.φ := by linarith only [hdiff_s, hnn, hp_hi]
      nlinarith only [h08, hx_nonneg, htan0, htan1]
    refine ⟨Real.sqrt_le_iff.mpr ⟨by rw [table2E_V]; norm_num,
        by rw [table2E_V]; nlinarith only [hvxb.1, hvx_ub, hvz_bd.1, hvz_bd.2,
          hp'_abs.1, hp'_abs.2]⟩,
      by rw [hsin_eq, table2E_m, table2E_F, table2E_g]
         nlinarith only [hux_bd.1, hux_bd.2, huz0.1, huz0.2,
           hp''_abs.1, hp''_abs.2, hs3lo, hs3hi],
      by rw [table2E_roc]; linarith only [hvzw_le], hhd_sep, ?_,
      fun _ hc ↦ False.elim (by simp at hc), hx_nonneg,
      by rw [tilted_L_m]; linarith only [hxb.2, hp_hi, hT_hi], hzb.1, hzb.2, hols⟩
    rw [show errHnext.x t = -600 + 5 * t by simp [errHnext, CorridorAircraft.x_def],
      tilted_s_f]
    nlinarith only [hx_nonneg, ht.1, ht.2, hT_hi,
      sq_nonneg (cubicHermite 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t - errHnext.z t)]
  · have htarget : errHd.x 0 + errHd.vx * (T - 0) - tiltedCorridorGeometry.L_s = b := by
      simp only [errHd, CorridorAircraft.x_def]; rw [tilted_L_s]; dsimp [b]; ring
    rw [hp_0.1, hp_0.2, hp_T1, hp_T2, htarget]
    have hcr := cubicHermite_right (v₀ := 0) (b := b) (v₁ := 18) (t₀ := 0) hT_pos.ne'
    have hcz := cubicHermite_right (v₀ := 8) (b := tiltedCorridorGeometry.corridorTopZ)
      (v₁ := 0) (t₀ := 0) hT_pos.ne'
    have hvr := cubicHermite'_right (v₀ := 0) (b := b) (v₁ := 18) (t₀ := 0) hT_pos.ne'
    have hvz := cubicHermite'_right (v₀ := 8) (b := tiltedCorridorGeometry.corridorTopZ)
      (v₁ := 0) (t₀ := 0) hT_pos.ne'
    rw [zero_add] at hcr hcz hvr hvz
    simp only [cubicHermite_left, cubicHermite'_left, hcr, hcz, hvr, hvz, table2E_v, errHd,
      add_zero, and_self]

private lemma tiltedCubic_prob4_cost (T A : ℝ) (hT : 0 < T) :
    prob4Cost 20 0 T (fun t ↦ cubicHermite'' 0 (18 * T - 50) 18 0 T t + errPert'' T A t)
      (fun t ↦ cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t +
        9.81 * (Real.sqrt 3 / 2)) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, cubicHermite'' 0 (18 * T - 50) 18 0 T t ^ 2) +
      (1 / 2 : ℝ) * ((T / 2) * (A / 2) ^ 2 * (24 * Real.pi / T) ^ 4) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T,
        cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ^ 2) -
      8 * (9.81 * (Real.sqrt 3 / 2)) + ((1 / 2 : ℝ) * (9.81 * (Real.sqrt 3 / 2)) ^ 2 + 20) * T := by
  set b := 18 * T - 50; rw [prob4Cost_def]
  have hp_0 : errPert T A 0 = 0 ∧ errPert' T A 0 = 0 := by simp [errPert, errPert']
  obtain ⟨hp_T1, hp_T2⟩ := errPert_zero_right (A := A) hT.ne'
  have hcu := continuous_cubicHermite'' 0 b 18 0 T
  have hcp : Continuous (errPert'' T A) := by unfold errPert''; fun_prop
  have hcz := continuous_cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T
  have hcross : ∫ t in (0 : ℝ)..T, 2 * cubicHermite'' 0 b 18 0 T t * errPert'' T A t = 0 := by
    set c₀ := ((b / T) * 6 + 18 * (-2 : ℝ)) / T; set c₁ := ((b / T) * (-12) + 18 * 6) / T ^ 2
    let Fibp : ℝ → ℝ := fun t ↦ 2 * ((c₀ + c₁ * t) * errPert' T A t - c₁ * errPert T A t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt Fibp (2 * cubicHermite'' 0 b 18 0 T t * errPert'' T A t) t := fun t _ ↦ by
      have hl : HasDerivAt (fun u ↦ c₀ + c₁ * u) c₁ t := by
        simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
      have hp := errPert_derivs (T := T) (A := A) t
      refine (((hl.mul hp.2).sub (hp.1.const_mul c₁)).const_mul 2).congr_deriv ?_
      have hlin : cubicHermite'' 0 b 18 0 T t = c₀ + c₁ * t := by
        rw [cubicHermite''_apply]; dsimp [c₀, c₁]; field_simp [hT.ne']; ring
      rw [hlin]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    dsimp [Fibp]; rw [hp_0.1, hp_0.2, hp_T1, hp_T2]; ring
  have hp2 : ∫ t in (0 : ℝ)..T, errPert'' T A t ^ 2 =
      (T / 2) * (A / 2) ^ 2 * (24 * Real.pi / T) ^ 4 := by
    have hexp : (fun t ↦ errPert'' T A t ^ 2) = fun t ↦
        ((A / 2) ^ 2 * (24 * Real.pi / T) ^ 4) * Real.cos (24 * Real.pi / T * t) ^ 2 := by
      ext t; dsimp [errPert'']; rw [show 24 * Real.pi / T * t = 24 * Real.pi * t / T by ring]; ring
    have hsin : Real.sin (2 * (24 * Real.pi / T) * T) = 0 := by
      rw [show 2 * (24 * Real.pi / T) * T = ((48 : ℕ) : ℝ) * Real.pi by
        push_cast; field_simp [hT.ne']; norm_num, Real.sin_nat_mul_pi]
    rw [hexp, intervalIntegral.integral_const_mul,
      integral_cos_sq_period (by positivity [Real.pi_pos]) hsin]; ring
  have huz_int : ∫ t in (0 : ℝ)..T, cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t =
      -8 := by
    have hvr := cubicHermite'_right (v₀ := 8) (b := tiltedCorridorGeometry.corridorTopZ)
      (v₁ := 0) (t₀ := 0) hT.ne'
    rw [zero_add] at hvr
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_cubicHermite' hT.ne' t) (hcz.intervalIntegrable 0 T),
      hvr, cubicHermite'_left]; ring
  have hint_expand : ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) *
      ((cubicHermite'' 0 b 18 0 T t + errPert'' T A t) ^ 2 +
        (cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t +
          9.81 * (Real.sqrt 3 / 2)) ^ 2 +
        2 * 20) = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        (cubicHermite'' 0 b 18 0 T t ^ 2 + 2 * cubicHermite'' 0 b 18 0 T t * errPert'' T A t +
          errPert'' T A t ^ 2 +
          cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ^ 2 +
          2 * (9.81 * (Real.sqrt 3 / 2)) *
            cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t +
          ((9.81 * (Real.sqrt 3 / 2)) ^ 2 + 40)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hi1 : IntervalIntegrable (fun t ↦ cubicHermite'' 0 b 18 0 T t ^ 2)
      MeasureTheory.volume 0 T := (hcu.pow 2).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t ↦ 2 * cubicHermite'' 0 b 18 0 T t * errPert'' T A t)
      MeasureTheory.volume 0 T :=
    (((continuous_const (y := (2 : ℝ))).mul hcu).mul hcp).intervalIntegrable 0 T
  have hi3 : IntervalIntegrable (fun t ↦ errPert'' T A t ^ 2) MeasureTheory.volume 0 T :=
    (hcp.pow 2).intervalIntegrable 0 T
  have hi4 : IntervalIntegrable
      (fun t ↦ cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t ^ 2)
      MeasureTheory.volume 0 T := (hcz.pow 2).intervalIntegrable 0 T
  have hi5 : IntervalIntegrable (fun t ↦ 2 * (9.81 * (Real.sqrt 3 / 2)) *
      cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 T t) MeasureTheory.volume 0 T :=
    ((continuous_const (y := 2 * (9.81 * (Real.sqrt 3 / 2)))).mul hcz).intervalIntegrable 0 T
  have hic : IntervalIntegrable (fun _ : ℝ ↦ (9.81 * (Real.sqrt 3 / 2)) ^ 2 + 40)
      MeasureTheory.volume 0 T := intervalIntegrable_const
  rw [hint_expand,
    intervalIntegral.integral_add (hi1.add hi2 |>.add hi3 |>.add hi4 |>.add hi5) hic,
    intervalIntegral.integral_add (hi1.add hi2 |>.add hi3 |>.add hi4) hi5,
    intervalIntegral.integral_add (hi1.add hi2 |>.add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    hcross, hp2, huz_int]
  ring

/-- **Counterexample (`prob2Cost` vs. `prob4Cost` on tilted planes)**: on
`tiltedCorridorGeometry` (`φ = π / 6 ≠ 0`) with `table2EvtolVehicle` and duration weight `λ = 20`,
two explicit smooth admissible trajectories with `t_f1 = 44.8 < 45 = t_f2` reverse their cost
ordering between `prob4Cost` (`prob4Cost_2 < prob4Cost_1`) and `prob2Cost`
(`prob2Cost_1 < prob2Cost_2`) because `prob2Cost` carries the extra duration penalty
`(1 / 2) (g sin φ)^2 (t_f - t_v)`. -/
theorem erratum_prob2_prob4_cost_order_reversal :
    let G := tiltedCorridorGeometry; let E := table2EvtolVehicle; let lam : ℝ := 20
    let t_v : ℝ := 0; let t_q : ℝ := 0
    let h_d : CorridorAircraft := ⟨0, G.corridorTopZ, 18, 0, 0⟩
    let h_next : CorridorAircraft := ⟨-600, G.corridorTopZ, 5, 0, 0⟩
    ∃ (t_f1 t_f2 : ℝ) (x₁ z₁ vx₁ vz₁ ux₁ uz₁ F₁ θ₁ : ℝ → ℝ)
      (x₂ z₂ vx₂ vz₂ ux₂ uz₂ F₂ θ₂ : ℝ → ℝ), t_f1 < t_f2 ∧
      (∀ t, F₁ t = upliftThrust E.m E.g G.φ (ux₁ t) (uz₁ t)) ∧
      (∀ t, F₂ t = upliftThrust E.m E.g G.φ (ux₂ t) (uz₂ t)) ∧
      IsProb4Admissible G E h_d h_next [] t_v t_f1 t_q x₁ z₁ vx₁ vz₁ ux₁ uz₁ ∧
      IsProb4Admissible G E h_d h_next [] t_v t_f2 t_q x₂ z₂ vx₂ vz₂ ux₂ uz₂ ∧
      IsProb2Admissible G E h_d h_next [] t_v t_f1 t_q x₁ z₁ vx₁ vz₁ F₁ θ₁ ∧
      IsProb2Admissible G E h_d h_next [] t_v t_f2 t_q x₂ z₂ vx₂ vz₂ F₂ θ₂ ∧
      prob4Cost lam t_v t_f2 ux₂ uz₂ < prob4Cost lam t_v t_f1 ux₁ uz₁ ∧
      prob2Cost E lam t_v t_f1 F₁ < prob2Cost E lam t_v t_f2 F₂ := by
  intro G E lam t_v t_q h_d h_next
  have hadm1_4 := tiltedCubic_prob4_admissible 44.8 0.74 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hadm2_4 := tiltedCubic_prob4_admissible 45 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hcost1 := tiltedCubic_prob4_cost 44.8 0.74 (by norm_num)
  have hcost2 := tiltedCubic_prob4_cost 45 0 (by norm_num)
  have hE := table2EvtolVehicle_wellFormed
  have hm_pos : 0 < E.m := ((isWellFormedEvtolVehicle_iff E).mp hE).1.1
  obtain ⟨θ₁, hadm1_2⟩ := isProb4Admissible_exists_uplift hE hadm1_4
  obtain ⟨θ₂, hadm2_2⟩ := isProb4Admissible_exists_uplift hE hadm2_4
  have hint1 := ((isProb4Admissible_iff_isProb1Admissible _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    hadm1_4).2
  have hint2 := ((isProb4Admissible_iff_isProb1Admissible _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    hadm2_4).2
  have hpc1 := prob2Cost_eq_prob4Cost_add (G := G) (E := E) (lam := 20) (t_v := 0) (t_f := 44.8)
    hm_pos (by norm_num) (fun t _ ↦ rfl) hint1
  have hpc2 := prob2Cost_eq_prob4Cost_add (G := G) (E := E) (lam := 20) (t_v := 0) (t_f := 45)
    hm_pos (by norm_num) (fun t _ ↦ rfl) hint2
  obtain ⟨hzlo, hzhi, _, hzsq⟩ := tiltedTopZ_bounds
  have hx1_bd : (11.9 : ℝ) ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..44.8,
      cubicHermite'' 0 (18 * 44.8 - 50) 18 0 44.8 t ^ 2) ∧ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..44.8,
      cubicHermite'' 0 (18 * 44.8 - 50) 18 0 44.8 t ^ 2) ≤ 12.0 := by
    rw [integral_cubicHermite''_sq 0 (18 * 44.8 - 50) 18 44.8 (by norm_num)]
    constructor <;> norm_num
  have hx2_bd : (11.88 : ℝ) ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..45,
      cubicHermite'' 0 (18 * 45 - 50) 18 0 45 t ^ 2) ∧ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..45,
      cubicHermite'' 0 (18 * 45 - 50) 18 0 45 t ^ 2) ≤ 11.92 := by
    rw [integral_cubicHermite''_sq 0 (18 * 45 - 50) 18 45 (by norm_num)]
    constructor <;> norm_num
  have hz1_bd : (1.96 : ℝ) ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..44.8,
      cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 44.8 t ^ 2) ∧ (1 / 2 : ℝ) *
      (∫ t in (0 : ℝ)..44.8, cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 44.8 t ^ 2) ≤
        2.02 := by
    rw [show (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..44.8,
        cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 44.8 t ^ 2) =
        (6 * tiltedCorridorGeometry.corridorTopZ ^ 2 -
          48 * 44.8 * tiltedCorridorGeometry.corridorTopZ + 128 * 44.8 ^ 2) / 44.8 ^ 3
      by rw [integral_cubicHermite''_sq _ _ _ _ (by norm_num)]; ring, hzsq]
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; linarith only [hzhi],
      by rw [div_le_iff₀ (by norm_num)]; linarith only [hzlo]⟩
  have hz2_bd : (1.92 : ℝ) ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..45,
      cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 45 t ^ 2) ∧ (1 / 2 : ℝ) *
      (∫ t in (0 : ℝ)..45, cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 45 t ^ 2) ≤
        1.98 := by
    rw [show (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..45,
        cubicHermite'' 8 tiltedCorridorGeometry.corridorTopZ 0 0 45 t ^ 2) =
        (6 * tiltedCorridorGeometry.corridorTopZ ^ 2 -
          48 * 45 * tiltedCorridorGeometry.corridorTopZ + 128 * 45 ^ 2) / 45 ^ 3
      by rw [integral_cubicHermite''_sq _ _ _ _ (by norm_num)]; ring, hzsq]
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; linarith only [hzhi],
      by rw [div_le_iff₀ (by norm_num)]; linarith only [hzlo]⟩
  have hp4_bd : (12.2 : ℝ) ≤ (1 / 2 : ℝ) * ((44.8 / 2 : ℝ) * (0.74 / 2) ^ 2 *
        (24 * Real.pi / 44.8) ^ 4) ∧
      (1 / 2 : ℝ) * ((44.8 / 2 : ℝ) * (0.74 / 2) ^ 2 * (24 * Real.pi / 44.8) ^ 4) ≤ 12.5 := by
    have hpi2_lo : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_d2]
    have hpi2_hi : Real.pi ^ 2 ≤ 9.9225 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
    have hpi4_lo : (97.21 : ℝ) ≤ Real.pi ^ 4 := by nlinarith only [hpi2_lo]
    have hpi4_hi : Real.pi ^ 4 ≤ 98.46 := by nlinarith only [hpi2_hi]
    rw [show (24 * Real.pi / 44.8) ^ 4 = (24 / 44.8 : ℝ) ^ 4 * Real.pi ^ 4 by ring]
    exact ⟨by linarith only [hpi4_lo], by linarith only [hpi4_hi]⟩
  have hg_sq : (9.81 * (Real.sqrt 3 / 2)) ^ 2 = 3 / 4 * 9.81 ^ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsin_sq : (E.g * Real.sin G.φ) ^ 2 = 9.81 ^ 2 / 4 := by
    have hs : Real.sin G.φ = 1 / 2 := by dsimp [G]; rw [tilted_φ, Real.sin_pi_div_six]
    rw [hs]; dsimp [E]; rw [table2E_g]; ring
  have h0 : (1 / 2 : ℝ) * ((45 / 2 : ℝ) * (0 / 2) ^ 2 * (24 * Real.pi / 45) ^ 4) = 0 := by ring
  refine ⟨44.8, 45, _, _, _, _, _, _, _, θ₁, _, _, _, _, _, _, _, θ₂, by norm_num,
    fun _ ↦ rfl, fun _ ↦ rfl, hadm1_4, hadm2_4, hadm1_2, hadm2_2, ?_, ?_⟩
  · linarith only [hcost1, hcost2, hx1_bd.1, hx2_bd.2, hz1_bd.1, hz2_bd.2, hp4_bd.1, hg_sq, h0]
  · rw [hpc1, hpc2, hsin_sq]
    linarith only [hcost1, hcost2, hx1_bd.2, hx2_bd.1, hz1_bd.2, hz2_bd.1, hp4_bd.2, hg_sq, h0]

end CostOrderCounterexample

end Papers.arxiv_2508_15395
