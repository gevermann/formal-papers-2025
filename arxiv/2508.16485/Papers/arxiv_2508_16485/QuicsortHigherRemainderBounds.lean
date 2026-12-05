module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortOrder3PosBounds

/-!
# Third-Order QUICSORT Momentum Remainder Bounds and Specializations

This module proves the third-order strong `L_2` and weak expectation bounds for `quicsortRemV3`,
completing `thm:QUICSORT_remainder_bounds` (`eq:QUICSORT_remainder_strong_bounds_3`,
`eq:QUICSORT_remainder_weak_bounds_3` in Appendix C of `arXiv:2508.16485v1`) both for general
stationary `(X, V)` inputs and along `SolvesULD` trajectories, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».lpNorm_quicsortRemV3_le`: general `L_2` bound for `R_V^{(3)}`.
* `Papers.«arxiv-2508.16485».quicsort_remainder_strong_bounds_three`,
  `Papers.«arxiv-2508.16485».quicsort_remainder_weak_bounds_three`, and their `SolvesULD.*`
  specializations: order-3 part of `thm:QUICSORT_remainder_bounds`.

## Source correspondence

* `thm:QUICSORT_remainder_bounds` (`eq:QUICSORT_remainder_strong_bounds_3`,
  `eq:QUICSORT_remainder_weak_bounds_3`, and proof display equations lines 1734–1804) in Appendix C
  of `arXiv:2508.16485v1`.

## Formalization notes

* Line 1740 / 1744 (`C_X^{(3)}`): omits the `σ` factor in `γ σ u M₁`; `quicsortRemCX3` includes
  `γ * uldSigma γ u * u * M₁`.
* Lines 1781, 1784, 1793 (`C_V^{(3)}`): drops one `M₁` factor from `‖∇²f(X_n) I_1^{(-)}‖₂`;
  `quicsortRemCV3` uses the repaired `M₁ ^ 2` terms.
* Lines 1789, 1790, 1796 (`C_V^{(3)}`): drops `u ^ 2` from the `M₁ ^ 2 M₂` terms of `‖Ĩ_2‖₂`;
  `quicsortRemCV3` uses the repaired `u ^ 4` and `σ u ^ 3 √u` powers.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Component `L_2` Bounds for `quicsortRemV3` -/

section OrderThreeMomentumComponents

private lemma lpNorm_quicsortRemV3_lin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let σ := uldSigma γ u
    let HK := fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω
    let WK := fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω
    let L := fun ω ↦
      (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ ^ 3 * h ^ 3)) •
          (V ω + σ • HK ω) +
        (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
          (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)) • (σ • WK ω) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
          (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) •
          (u • gradient f (X ω)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
          (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)) •
          (u • hessian f (X ω) (V ω + σ • HK ω)) +
        (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
          (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)) •
          ((σ * u) • hessian f (X ω) (WK ω)) +
        ((1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
          (1 / 6 : ℝ) * h ^ 3) • (u ^ 2 • hessian f (X ω) (gradient f (X ω)))
    MemLp L 2 P ∧ lpNorm L 2 P ≤
      ((1 / 24 : ℝ) * (γ ^ 4 * Real.sqrt u) + (53 / 1440 : ℝ) * (γ ^ 4 * σ) +
        (1 / 24 : ℝ) * (γ ^ 3 * u * Real.sqrt M₁) + (1 / 8 : ℝ) * (γ ^ 2 * u * Real.sqrt u * M₁) +
        (7 / 64 : ℝ) * (γ ^ 2 * σ * u * M₁) + (1 / 4 : ℝ) * (γ * u ^ 2 * M₁ * Real.sqrt M₁)) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  intro h σ HK WK L
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ σ := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hWK0 := (lpNorm_bmW_sub_twelve_bmK_le hW t₀ hlt hh1).1
  have hWK := lpNorm_memLp_smul σ hWK0.1 hWK0.2
  rw [abs_of_nonneg hσ] at hWK
  have hV1_raw := (lpNorm_quicsortV1_le hγ.le hu hW hV2 hV4 hV6 t₀ hlt hh1).1
  have hV1 : MemLp (fun ω ↦ V ω + σ • HK ω) 2 P ∧
      lpNorm (fun ω ↦ V ω + σ • HK ω) 2 P ≤
        (Real.sqrt u + (7 / 12 : ℝ) * σ) * Real.sqrt d := by
    simpa only [quicsortV1_def] using hV1_raw
  have hu_g := lpNorm_memLp_smul u hg2.1 hg2.2
  rw [abs_of_pos hu, Real.sqrt_mul hM1 d] at hu_g
  have hHV1 := lpNorm_hessian_apply_le_o3 ha2 ha3 hX hV1.1 hV1.2
  have hu_HV1 := lpNorm_memLp_smul u hHV1.1 hHV1.2
  rw [abs_of_pos hu] at hu_HV1
  have hHWK0 := lpNorm_hessian_apply_le_o3 ha2 ha3 hX hWK0.1 hWK0.2
  have hsu_HWK0 := lpNorm_memLp_smul (σ * u) hHWK0.1 hHWK0.2
  rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hsu_HWK0
  have hHg := lpNorm_hessian_apply_le_o3 ha2 ha3 hX hg2.1 hg2.2
  have hu2_Hg := lpNorm_memLp_smul (u ^ 2) hHg.1 hHg.2
  rw [abs_of_pos (sq_pos_of_pos hu), Real.sqrt_mul hM1 d] at hu2_Hg
  have t1 := lpNorm_memLp_smul
    (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ ^ 3 * h ^ 3))
    hV1.1 hV1.2
  have t2 := lpNorm_memLp_smul (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h +
    (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)) hWK.1 hWK.2
  have t3 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus +
      phiFn γ h 0 lambdaMinus) -
    (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) hu_g.1 hu_g.2
  have t4 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus *
      phiFn γ h 1 lambdaMinus + phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
    (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)) hu_HV1.1 hu_HV1.2
  have t5 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
    phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
    (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)) hsu_HWK0.1 hsu_HWK0.2
  have t6 := lpNorm_memLp_smul ((1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus *
    phiFn γ h 1 (1 / 3 : ℝ) - (1 / 6 : ℝ) * h ^ 3) hu2_Hg.1 hu2_Hg.2
  have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
  have h1234 := lpNorm_memLp_add one_le_two h123.1 t4.1 h123.2 t4.2
  have h12345 := lpNorm_memLp_add one_le_two h1234.1 t5.1 h1234.2 t5.2
  have hcomb := lpNorm_memLp_add one_le_two h12345.1 t6.1 h12345.2 t6.2
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have c1 := abs_phiFn_zero_sub_cubic_le hγ hh0.le zero_le_one
  rw [one_mul,
    show (γ * h) ^ 2 / 2 = (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 by ring,
    show (γ * h) ^ 3 / 6 = (1 / 6 : ℝ) * γ ^ 3 * h ^ 3 by ring,
    show (1 / 24 : ℝ) * (γ * h) ^ 4 = (1 / 24 : ℝ) * γ ^ 4 * h ^ 4 by ring] at c1
  have c2 := abs_phiFn_one_1_div_sub_cubic_le hγ hh0
  have c3 := abs_phiFn_zero_lambda_sum_sub_quad_le hγ hh0.le
  have c4 := abs_remV3_hess1_le hγ hh0.le
  have c5 := abs_remV3_hess2_le hγ hh0.le
  have c6 := abs_remV3_hessgrad_le hγ hh0.le
  have hsd := sqrt_le_rpow_three_halves_nat d
  have b1 := mul_le_mul c1
    (mul_le_mul_of_nonneg_left hsd (by positivity : 0 ≤ Real.sqrt u + (7 / 12 : ℝ) * σ))
    (by positivity) (by positivity)
  have b2 := mul_le_mul c2 (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsd (by norm_num : (0 : ℝ) ≤ 3 / 2)) hσ)
    (by positivity) (by positivity)
  have b3 := mul_le_mul c3
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsd (Real.sqrt_nonneg M₁)) hu.le)
    (by positivity) (by positivity)
  have b4 := mul_le_mul c4 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsd (by positivity : 0 ≤ Real.sqrt u + (7 / 12 : ℝ) * σ))
    hM1) hu.le) (by positivity) (by positivity)
  have b5 := mul_le_mul c5 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsd (by norm_num : (0 : ℝ) ≤ 3 / 2)) hM1)
    (mul_nonneg hσ hu.le)) (by positivity) (by positivity)
  have b6 := mul_le_mul c6 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsd (Real.sqrt_nonneg M₁)) hM1) (sq_nonneg u))
    (by positivity) (by positivity)
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5)
    b6).trans_eq (by ring)

private lemma lpNorm_quicsortRemV3_td {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let σ := uldSigma γ u
    let HK := fun ω ↦ bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω
    let WK := fun ω ↦ bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω
    let T := fun ω ↦
      (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3)) •
        (u • (thirdDeriv f (X ω) (V ω) (V ω) +
          (2 * σ) • thirdDeriv f (X ω) (V ω) (HK ω))) +
      (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)) •
        ((σ ^ 2 * u) • thirdDeriv f (X ω) (HK ω) (HK ω)) +
      (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
        (-(1 / 8 : ℝ) * h ^ 3)) • ((σ * u) • thirdDeriv f (X ω) (V ω) (WK ω)) +
      (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus)) •
        ((σ ^ 2 * u) • thirdDeriv f (X ω) (HK ω) (WK ω)) +
      (-(1 / 4 : ℝ) * (1 / h) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)) •
        ((σ ^ 2 * u) • thirdDeriv f (X ω) (WK ω) (WK ω))
    MemLp T 2 P ∧ lpNorm T 2 P ≤
      ((1 / 3 : ℝ) * (γ * u ^ 2 * M₂) + (119 / 162 : ℝ) * (γ * σ * u * Real.sqrt u * M₂) +
        (37 / 72 : ℝ) * (σ ^ 2 * u * M₂)) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  intro h σ HK WK T
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ σ := uldSigma_nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have hHK4 := lpNorm_bmH_add_six_bmK_L4 hW t₀ hlt
  have hWK4 := lpNorm_bmW_sub_twelve_bmK_L4 hW t₀ hlt
  have hV4_bd : lpNorm V 4 P ≤ (4 / 3 : ℝ) * Real.sqrt u * Real.sqrt d := by
    refine hV4.2.trans ?_
    rw [Real.sqrt_mul hu.le d]
    exact (mul_le_mul_of_nonneg_right three_quarter_root_le (by positivity)).trans_eq (by ring)
  have hrt_dh : Real.sqrt ((d : ℝ) * h) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg d) hh1)
  have hsdh : 0 ≤ Real.sqrt ((d : ℝ) * h) := Real.sqrt_nonneg _
  have hd_le := cast_le_rpow_three_halves_nat d
  have hsd_sq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hsdh_sq : Real.sqrt ((d : ℝ) * h) * Real.sqrt ((d : ℝ) * h) = (d : ℝ) * h :=
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg d) hh0.le)
  have hVV_raw := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hV4.1 hV4.1 hV4.2 hV4.2 (by positivity)
  have hVV_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (V ω) (V ω)) 2 P ≤
      2 * u * M₂ * (d : ℝ) ^ (1.5 : ℝ) := by
    have hrt3 : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) three_quarter_root_le 2
      linarith
    have hsq_ud : Real.sqrt (u * d) * Real.sqrt (u * d) = u * d :=
      Real.mul_self_sqrt (mul_nonneg hu.le (Nat.cast_nonneg d))
    have heq : M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) =
        ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * (M₂ * (u * d)) := by
      calc _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) *
            (M₂ * (Real.sqrt (u * d) * Real.sqrt (u * d))) := by ring
        _ = _ := by rw [hsq_ud]
    calc lpNorm (fun ω ↦ thirdDeriv f (X ω) (V ω) (V ω)) 2 P
        ≤ M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) := hVV_raw.2
      _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * (M₂ * (u * d)) := heq
      _ ≤ 2 * (M₂ * (u * d)) := mul_le_mul_of_nonneg_right hrt3 (by positivity)
      _ = 2 * u * M₂ * d := by ring
      _ ≤ 2 * u * M₂ * (d : ℝ) ^ (1.5 : ℝ) := mul_le_mul_of_nonneg_left hd_le (by positivity)
  have hVHK := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hV4.1 hHK4.1 hV4_bd hHK4.2 (by positivity)
  have hVHK_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (V ω) (HK ω)) 2 P ≤
      (4 / 3 : ℝ) * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ) := by
    have hs := hVHK.2.trans (mul_le_mul_of_nonneg_left hrt_dh (by positivity))
    have heq : M₂ * ((4 / 3 : ℝ) * Real.sqrt u * Real.sqrt d) * Real.sqrt d =
        (4 / 3 : ℝ) * Real.sqrt u * M₂ * d := by
      calc _ = (4 / 3 : ℝ) * Real.sqrt u * M₂ * (Real.sqrt d * Real.sqrt d) := by ring
        _ = _ := by rw [hsd_sq]
    rw [heq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hd_le (by positivity))
  have hHKHK := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hHK4.1 hHK4.1 hHK4.2 hHK4.2 hsdh
  have hHKHK_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (HK ω) (HK ω)) 2 P ≤
      M₂ * (d : ℝ) ^ (1.5 : ℝ) * h := by
    calc lpNorm (fun ω ↦ thirdDeriv f (X ω) (HK ω) (HK ω)) 2 P
        ≤ M₂ * Real.sqrt ((d : ℝ) * h) * Real.sqrt ((d : ℝ) * h) := hHKHK.2
      _ = M₂ * (Real.sqrt ((d : ℝ) * h) * Real.sqrt ((d : ℝ) * h)) := by ring
      _ = M₂ * d * h := by rw [hsdh_sq]; ring
      _ ≤ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le hM2) hh0.le
  have hVWK := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hV4.1 hWK4.1 hV4_bd hWK4.2 (by positivity)
  have hVWK_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (V ω) (WK ω)) 2 P ≤
      (8 / 3 : ℝ) * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ) := by
    have hs := hVWK.2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_dh (by norm_num)) (by positivity))
    have heq : M₂ * ((4 / 3 : ℝ) * Real.sqrt u * Real.sqrt d) * (2 * Real.sqrt d) =
        (8 / 3 : ℝ) * Real.sqrt u * M₂ * d := by
      calc _ = (8 / 3 : ℝ) * Real.sqrt u * M₂ * (Real.sqrt d * Real.sqrt d) := by ring
        _ = _ := by rw [hsd_sq]
    rw [heq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hd_le (by positivity))
  have hHKWK := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hHK4.1 hWK4.1 hHK4.2 hWK4.2 hsdh
  have hHKWK_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (HK ω) (WK ω)) 2 P ≤
      2 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h := by
    calc lpNorm (fun ω ↦ thirdDeriv f (X ω) (HK ω) (WK ω)) 2 P
        ≤ M₂ * Real.sqrt ((d : ℝ) * h) * (2 * Real.sqrt ((d : ℝ) * h)) := hHKWK.2
      _ = 2 * M₂ * (Real.sqrt ((d : ℝ) * h) * Real.sqrt ((d : ℝ) * h)) := by ring
      _ = 2 * M₂ * d * h := by rw [hsdh_sq]; ring
      _ ≤ 2 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity)) hh0.le
  have hWKWK := lpNorm_thirdDeriv_L4_le ha3 ha4 hX hWK4.1 hWK4.1 hWK4.2 hWK4.2 (by positivity)
  have hWKWK_le : lpNorm (fun ω ↦ thirdDeriv f (X ω) (WK ω) (WK ω)) 2 P ≤
      4 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h := by
    calc lpNorm (fun ω ↦ thirdDeriv f (X ω) (WK ω) (WK ω)) 2 P
        ≤ M₂ * (2 * Real.sqrt ((d : ℝ) * h)) * (2 * Real.sqrt ((d : ℝ) * h)) := hWKWK.2
      _ = 4 * M₂ * (Real.sqrt ((d : ℝ) * h) * Real.sqrt ((d : ℝ) * h)) := by ring
      _ = 4 * M₂ * d * h := by rw [hsdh_sq]; ring
      _ ≤ 4 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity)) hh0.le
  have h2σ := lpNorm_memLp_smul (2 * σ) hVHK.1 hVHK_le
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * σ)] at h2σ
  have hsum_vv := lpNorm_memLp_add one_le_two hVV_raw.1 h2σ.1 hVV_le h2σ.2
  have hu_vv := lpNorm_memLp_smul u hsum_vv.1 hsum_vv.2
  rw [abs_of_pos hu] at hu_vv
  have hs2u_hh := lpNorm_memLp_smul (σ ^ 2 * u) hHKHK.1 hHKHK_le
  rw [abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * u)] at hs2u_hh
  have hsu_vw := lpNorm_memLp_smul (σ * u) hVWK.1 hVWK_le
  rw [abs_of_nonneg (by positivity : 0 ≤ σ * u)] at hsu_vw
  have hs2u_hw := lpNorm_memLp_smul (σ ^ 2 * u) hHKWK.1 hHKWK_le
  rw [abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * u)] at hs2u_hw
  have hs2u_ww := lpNorm_memLp_smul (σ ^ 2 * u) hWKWK.1 hWKWK_le
  rw [abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * u)] at hs2u_ww
  have t1 := lpNorm_memLp_smul (-(1 / 4 : ℝ) * h *
    (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
      phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3))
    hu_vv.1 hu_vv.2
  have t2 := lpNorm_memLp_smul (-(1 / 4 : ℝ) * h *
    (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
      phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)) hs2u_hh.1 hs2u_hh.2
  have t3 := lpNorm_memLp_smul (-(1 / 2 : ℝ) *
    (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
      phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
    (-(1 / 8 : ℝ) * h ^ 3)) hsu_vw.1 hsu_vw.2
  have t4 := lpNorm_memLp_smul (-(1 / 2 : ℝ) *
    (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
      phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus))
    hs2u_hw.1 hs2u_hw.2
  have t5 := lpNorm_memLp_smul (-(1 / 4 : ℝ) * (1 / h) *
    (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
      phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)) hs2u_ww.1 hs2u_ww.2
  have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
  have h1234 := lpNorm_memLp_add one_le_two h123.1 t4.1 h123.2 t4.2
  have hcomb := lpNorm_memLp_add one_le_two h1234.1 t5.1 h1234.2 t5.2
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have c1 := abs_remV3_td_vv_sub_le hγ hh0.le
  have c2 := abs_remV3_td_hk_le hγ hh0.le
  have c3 := abs_remV3_td_vwk_sub_le hγ hh0.le
  have c4 := abs_remV3_td_hkwk_le hγ hh0.le
  have c5 := abs_remV3_td_wkwk_le hγ hh0
  have b1 := mul_le_mul_of_nonneg_right c1 (by
    positivity : 0 ≤ u * (2 * u * M₂ * (d : ℝ) ^ (1.5 : ℝ) +
      2 * σ * ((4 / 3 : ℝ) * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ))))
  have b2 := mul_le_mul_of_nonneg_right c2
    (by positivity : 0 ≤ σ ^ 2 * u * (M₂ * (d : ℝ) ^ (1.5 : ℝ) * h))
  have b3 := mul_le_mul_of_nonneg_right c3
    (by positivity : 0 ≤ σ * u * ((8 / 3 : ℝ) * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ)))
  have b4 := mul_le_mul_of_nonneg_right c4
    (by positivity : 0 ≤ σ ^ 2 * u * (2 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h))
  have b5 := mul_le_mul_of_nonneg_right c5
    (by positivity : 0 ≤ σ ^ 2 * u * (4 * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h))
  exact (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5).trans_eq (by ring)

private lemma lpNorm_quicsortRemV3_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let σ := uldSigma γ u
    let B := fun ω ↦ ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 0 lambdaPlus • quicsortI3 f (X ω) (quicsortLMinus γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
        phiFn γ h 0 lambdaMinus • quicsortI3 f (X ω) (quicsortLPlus γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
        phiFn γ h 0 lambdaMinus • quicsortITilde2 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω))
          (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) +
        phiFn γ h 0 lambdaMinus • quicsortITilde3 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω))
          (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)))
    let C := fun ω ↦
      ((1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) •
        hessian f (X ω) (quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)))
    (MemLp B 2 P ∧ lpNorm B 2 P ≤
      (u ^ 2 * Real.sqrt u * M₃ + σ * u ^ 2 * M₃ + σ ^ 2 * u * Real.sqrt u * M₃ + σ ^ 3 * u * M₃ +
        u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ + σ * u ^ 2 * Real.sqrt M₁ * M₂ +
        u ^ 3 * M₁ * M₂ + σ * u ^ 2 * Real.sqrt u * M₁ * M₂ + σ ^ 2 * u ^ 2 * M₁ * M₂ +
        u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ + σ * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ +
        u ^ 4 * M₁ ^ 2 * M₂ + σ * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ +
        σ ^ 2 * u ^ 3 * M₁ ^ 2 * M₂) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) ∧
    (MemLp C 2 P ∧ lpNorm C 2 P ≤
      (u ^ 2 * Real.sqrt u * M₁ ^ 2 + σ * u ^ 2 * M₁ ^ 2) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
  intro h σ B C
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ σ := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have hM3 : 0 ≤ M₃ := ha4.nonneg
  have b0p := abs_phiFn_zero_le hγ hh0.le lambdaPlus_pos.le
  have b0m := abs_phiFn_zero_le hγ hh0.le lambdaMinus_pos.le
  have b1third := abs_phiFn_one_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hd_le := cast_le_rpow_three_halves_nat d
  have hsd_le := sqrt_le_rpow_three_halves_nat d
  have hlp0 := lambdaPlus_pos.le
  have hlp1 : lambdaPlus ≤ 1 := lambdaPlus_lt_one.le
  have hlm0 := lambdaMinus_pos.le
  have hlm1 : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
  have hru : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hrm1 : Real.sqrt M₁ ^ 2 = M₁ := Real.sq_sqrt hM1
  have hI3M := lpNorm_quicsortI3_le ha4 hlm0 hlm1 hγ hu hW hX hV2 hV4 hV6 t₀ hlt hh1
  have hI3P := lpNorm_quicsortI3_le ha4 hlp0 hlp1 hγ hu hW hX hV2 hV4 hV6 t₀ hlt hh1
  have hIT2 := lpNorm_quicsortITilde2_le ha2 ha3 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hIT3 := lpNorm_quicsortITilde3_le ha2 ha3 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hHI1 := lpNorm_hessian_quicsortI1_le ha2 ha3 hlm0 hlm1 hγ hu hW hX hV2 hV4 hV6 t₀ hlt hh1
  have hI3M' : MemLp (fun ω ↦ quicsortI3 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI3 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 6 : ℝ) * lambdaMinus ^ 3 * h ^ 3 * M₃ *
          ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ) := by
    simpa only [← quicsortLMinus_def] using hI3M
  have hI3P' : MemLp (fun ω ↦ quicsortI3 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI3 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 6 : ℝ) * lambdaPlus ^ 3 * h ^ 3 * M₃ *
          ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ) := by
    simpa only [← quicsortLPlus_def] using hI3P
  have hIT2' : MemLp (fun ω ↦ quicsortITilde2 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortITilde2 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 18 : ℝ) * u ^ 2 * h ^ 4 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 * d := by
    simpa only [← quicsortLPlus_def] using hIT2
  have hIT3' : MemLp (fun ω ↦ quicsortITilde3 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortITilde3 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 3 : ℝ) * lambdaPlus * u * h ^ 3 * M₂ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) * d := by
    simpa only [← quicsortLPlus_def] using hIT3
  have hHI1' : MemLp (fun ω ↦ hessian f (X ω) (quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)))) 2 P ∧
      lpNorm (fun ω ↦ hessian f (X ω) (quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)))) 2 P ≤
        lambdaMinus * h * M₁ ^ 2 * (Real.sqrt u + (4 / 3 : ℝ) * σ) * Real.sqrt d := by
    simpa only [← quicsortLMinus_def] using hHI1
  have s1 := lpNorm_memLp_smul (phiFn γ h 0 lambdaPlus) hI3M'.1 hI3M'.2
  have s2 := lpNorm_memLp_smul (phiFn γ h 0 lambdaMinus) hI3P'.1 hI3P'.2
  have s3 := lpNorm_memLp_smul (phiFn γ h 0 lambdaMinus) hIT2'.1 hIT2'.2
  have s4 := lpNorm_memLp_smul (phiFn γ h 0 lambdaMinus) hIT3'.1 hIT3'.2
  have s12 := lpNorm_memLp_add one_le_two s1.1 s2.1 s1.2 s2.2
  have s123 := lpNorm_memLp_add one_le_two s12.1 s3.1 s12.2 s3.2
  have s1234 := lpNorm_memLp_add one_le_two s123.1 s4.1 s123.2 s4.2
  have hB := lpNorm_memLp_smul ((1 / 2 : ℝ) * u * h) s1234.1 s1234.2
  have hC := lpNorm_memLp_smul
    ((1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ))
    hHI1'.1 hHI1'.2
  refine ⟨⟨hB.1, hB.2.trans ?_⟩, ⟨hC.1, hC.2.trans ?_⟩⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)]
    have bI3M := mul_le_mul_of_nonneg_right b0p (by positivity : 0 ≤
      (1 / 6 : ℝ) * lambdaMinus ^ 3 * h ^ 3 * M₃ *
        ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ))
    have bI3P := mul_le_mul_of_nonneg_right b0m (by positivity : 0 ≤
      (1 / 6 : ℝ) * lambdaPlus ^ 3 * h ^ 3 * M₃ *
        ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ))
    have hI3_sum : 1 * ((1 / 6 : ℝ) * lambdaMinus ^ 3 * h ^ 3 * M₃ *
            ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ)) +
          1 * ((1 / 6 : ℝ) * lambdaPlus ^ 3 * h ^ 3 * M₃ *
            ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ)) =
        (1 / 12 : ℝ) * h ^ 3 * M₃ * ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 *
          (d : ℝ) ^ (1.5 : ℝ) := by
      linear_combination ((1 / 6 : ℝ) * h ^ 3 * M₃ *
        ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ)) *
          lambdaPlus_cube_add_lambdaMinus_cube
    have hP_bd : (4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) ≤
        (4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) := by
      have hlmh : lambdaMinus * h ≤ 1 := by nlinarith only [hlm0, hlm1, hh0, hh1]
      have hsub : lambdaMinus * M₁ * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) ≤
          M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) :=
        calc lambdaMinus * M₁ * h * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)
            = (lambdaMinus * h) * (M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) := by ring
          _ ≤ 1 * (M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) :=
              mul_le_mul_of_nonneg_right hlmh (by positivity)
          _ = M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) := one_mul _
      linarith only [hsub]
    have hP_sq : ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 ≤
        ((4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hP_bd 2
    have hh4_le : h ^ 4 ≤ h ^ 3 := by
      calc h ^ 4 = h * h ^ 3 := by ring
        _ ≤ 1 * h ^ 3 := mul_le_mul_of_nonneg_right hh1 (pow_nonneg hh0.le 3)
        _ = h ^ 3 := one_mul _
    have bIT2 : |phiFn γ h 0 lambdaMinus| * ((1 / 18 : ℝ) * u ^ 2 * h ^ 4 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 * d) ≤
        (1 / 18 : ℝ) * u ^ 2 * h ^ 3 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 *
          (d : ℝ) ^ (1.5 : ℝ) := by
      refine (mul_le_mul b0m (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh4_le (by positivity)) hM2) hP_sq (by positivity)
          (by positivity)) hd_le (Nat.cast_nonneg d) (by positivity))
        (by positivity) zero_le_one).trans_eq (by ring)
    have bIT3 : |phiFn γ h 0 lambdaMinus| * ((1 / 3 : ℝ) * lambdaPlus * u * h ^ 3 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + lambdaMinus * M₁ * h *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) * d) ≤
        (1 / 3 : ℝ) * u * h ^ 3 * M₂ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) *
          ((4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) *
          (d : ℝ) ^ (1.5 : ℝ) := by
      have hm1 : (1 / 3 : ℝ) * lambdaPlus * u * h ^ 3 * M₂ ≤ (1 / 3 : ℝ) * u * h ^ 3 * M₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by norm_num) hlp1) hu.le) (pow_nonneg hh0.le 3)) hM2
      refine (mul_le_mul b0m (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_right hm1 (by positivity)) hP_bd (by positivity) (by positivity))
        hd_le (Nat.cast_nonneg d) (by positivity)) (by positivity) zero_le_one).trans_eq (by ring)
    have hsum_all := add_le_add (add_le_add (add_le_add bI3M bI3P) bIT2) bIT3
    rw [hI3_sum] at hsum_all
    have h_exp : (1 / 2 : ℝ) * u * h * ((1 / 12 : ℝ) * h ^ 3 * M₃ *
            ((8 / 5 : ℝ) * Real.sqrt u + (11 / 5 : ℝ) * σ) ^ 3 * (d : ℝ) ^ (1.5 : ℝ) +
          (1 / 18 : ℝ) * u ^ 2 * h ^ 3 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) ^ 2 *
            (d : ℝ) ^ (1.5 : ℝ) +
          (1 / 3 : ℝ) * u * h ^ 3 * M₂ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ) *
            ((4 / 3 : ℝ) * Real.sqrt M₁ + M₁ * ((4 / 3 : ℝ) * Real.sqrt u + 2 * σ)) *
            (d : ℝ) ^ (1.5 : ℝ)) =
        ((64 / 375 : ℝ) * (u ^ 2 * Real.sqrt u * M₃) + (88 / 125 : ℝ) * (σ * u ^ 2 * M₃) +
          (121 / 125 : ℝ) * (σ ^ 2 * u * Real.sqrt u * M₃) + (1331 / 3000 : ℝ) * (σ ^ 3 * u * M₃) +
          (8 / 27 : ℝ) * (u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂) +
          (4 / 9 : ℝ) * (σ * u ^ 2 * Real.sqrt M₁ * M₂) +
          (28 / 81 : ℝ) * (u ^ 3 * M₁ * M₂) + (8 / 9 : ℝ) * (σ * u ^ 2 * Real.sqrt u * M₁ * M₂) +
          (2 / 3 : ℝ) * (σ ^ 2 * u ^ 2 * M₁ * M₂) +
          (8 / 81 : ℝ) * (u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂) +
          (4 / 27 : ℝ) * (σ * u ^ 3 * M₁ * Real.sqrt M₁ * M₂) +
          (4 / 81 : ℝ) * (u ^ 4 * M₁ ^ 2 * M₂) +
          (4 / 27 : ℝ) * (σ * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂) +
          (1 / 9 : ℝ) * (σ ^ 2 * u ^ 3 * M₁ ^ 2 * M₂)) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
      linear_combination
        ((1 / 24 : ℝ) * u * M₃ * ((8 / 5 : ℝ) ^ 3 * Real.sqrt u +
          3 * (8 / 5 : ℝ) ^ 2 * (11 / 5 : ℝ) * σ) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) * hru +
        ((1 / 36 : ℝ) * u ^ 3 * M₂ * (16 / 9 : ℝ) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) * hrm1 +
        ((1 / 36 : ℝ) * u ^ 3 * M₂ * M₁ ^ 2 * (16 / 9 : ℝ) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) * hru +
        ((1 / 6 : ℝ) * u ^ 2 * M₂ * M₁ * (16 / 9 : ℝ) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) * hru
    refine (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans ?_
    rw [h_exp]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (pow_nonneg hh0.le 4)
    have q1 : 0 ≤ u ^ 2 * Real.sqrt u * M₃ := by positivity
    have q2 : 0 ≤ σ * u ^ 2 * M₃ := by positivity
    have q3 : 0 ≤ σ ^ 2 * u * Real.sqrt u * M₃ := by positivity
    have q4 : 0 ≤ σ ^ 3 * u * M₃ := by positivity
    have q5 : 0 ≤ u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ := by positivity
    have q6 : 0 ≤ σ * u ^ 2 * Real.sqrt M₁ * M₂ := by positivity
    have q7 : 0 ≤ u ^ 3 * M₁ * M₂ := by positivity
    have q8 : 0 ≤ σ * u ^ 2 * Real.sqrt u * M₁ * M₂ := by positivity
    have q9 : 0 ≤ σ ^ 2 * u ^ 2 * M₁ * M₂ := by positivity
    have q10 : 0 ≤ u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ := by positivity
    have q11 : 0 ≤ σ * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ := by positivity
    have q12 : 0 ≤ u ^ 4 * M₁ ^ 2 * M₂ := by positivity
    have q13 : 0 ≤ σ * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ := by positivity
    have q14 : 0 ≤ σ ^ 2 * u ^ 3 * M₁ ^ 2 * M₂ := by positivity
    linarith only [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
  · have hcoeff : |(1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus *
          phiFn γ h 1 (1 / 3 : ℝ)| ≤ (1 / 6 : ℝ) * u ^ 2 * h ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u ^ 2 * h ^ 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left b0m (by positivity)) b1third (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hvec : lambdaMinus * h * M₁ ^ 2 * (Real.sqrt u + (4 / 3 : ℝ) * σ) * Real.sqrt d ≤
        h * M₁ ^ 2 * (Real.sqrt u + (4 / 3 : ℝ) * σ) * (d : ℝ) ^ (1.5 : ℝ) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hh0.le hlm1) (sq_nonneg M₁)) (by positivity))
        hsd_le (Real.sqrt_nonneg d) (by positivity)
    have hmul := mul_le_mul hcoeff hvec (by positivity) (by positivity)
    refine hmul.trans ?_
    have heq : (1 / 6 : ℝ) * u ^ 2 * h ^ 3 * (h * M₁ ^ 2 * (Real.sqrt u + (4 / 3 : ℝ) * σ) *
          (d : ℝ) ^ (1.5 : ℝ)) =
        ((1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) + (2 / 9 : ℝ) * (σ * u ^ 2 * M₁ ^ 2)) *
          (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (pow_nonneg hh0.le 4)
    have p1 : 0 ≤ u ^ 2 * Real.sqrt u * M₁ ^ 2 := by positivity
    have p2 : 0 ≤ σ * u ^ 2 * M₁ ^ 2 := by positivity
    linarith only [p1, p2]

end OrderThreeMomentumComponents

/-! ### General Stationary `L_2` Bound for `R_V^{(3)}` and Specializations -/

section OrderThreeMomentumAndSpecializations

/-- General stationary `L_2` bound for the third-order QUICSORT momentum remainder `R_V^{(3)}`. -/
theorem lpNorm_quicsortRemV3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RV3 := fun ω ↦ quicsortRemV3 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RV3 2 P ∧
      lpNorm RV3 2 P ≤ quicsortRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  intro h RV3
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have hM3 : 0 ≤ M₃ := ha4.nonneg
  have hL := lpNorm_quicsortRemV3_lin ha2 ha3 hγ hu hW hX hV2 hV4 hV6 hg2 t₀ hlt hh1
  have hT := lpNorm_quicsortRemV3_td ha3 ha4 hγ hu hW hX hV4 t₀ hlt hh1
  have hTail := lpNorm_quicsortRemV3_tail ha2 ha3 ha4 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hLT := lpNorm_memLp_add one_le_two hL.1 hT.1 hL.2 hT.2
  have hLTB := lpNorm_memLp_sub one_le_two hLT.1 hTail.1.1 hLT.2 hTail.1.2
  have hcomb := lpNorm_memLp_add one_le_two hLTB.1 hTail.2.1 hLTB.2 hTail.2.2
  have hRV3_eq : RV3 = fun ω ↦
      ((phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ ^ 3 * h ^ 3)) •
            (V ω + uldSigma γ u • (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
            (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)) •
            (uldSigma γ u • (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
            (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) •
            (u • gradient f (X ω)) +
          (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
              phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
            (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)) •
            (u • hessian f (X ω) (V ω + uldSigma γ u •
              (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))) +
          (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
              phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
            (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)) •
            ((uldSigma γ u * u) • hessian f (X ω)
              (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          ((1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
            (1 / 6 : ℝ) * h ^ 3) • (u ^ 2 • hessian f (X ω) (gradient f (X ω)))) +
        ((-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
              phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3)) •
            (u • (thirdDeriv f (X ω) (V ω) (V ω) + (2 * uldSigma γ u) •
              thirdDeriv f (X ω) (V ω) (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))) +
          (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
              phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)) •
            ((uldSigma γ u ^ 2 * u) • thirdDeriv f (X ω)
              (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
              (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus *
              phiFn γ h 2 lambdaMinus +
              phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
            (-(1 / 8 : ℝ) * h ^ 3)) • ((uldSigma γ u * u) • thirdDeriv f (X ω) (V ω)
              (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus *
              phiFn γ h 2 lambdaMinus +
              phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus)) •
            ((uldSigma γ u ^ 2 * u) • thirdDeriv f (X ω)
              (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
              (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
          (-(1 / 4 : ℝ) * (1 / h) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
              phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)) •
            ((uldSigma γ u ^ 2 * u) • thirdDeriv f (X ω)
              (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)
              (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))) -
        ((1 / 2 : ℝ) * u * h) • (phiFn γ h 0 lambdaPlus • quicsortI3 f (X ω) (quicsortLMinus γ u h
            (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
          phiFn γ h 0 lambdaMinus • quicsortI3 f (X ω) (quicsortLPlus γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
          phiFn γ h 0 lambdaMinus • quicsortITilde2 f (X ω) (quicsortLPlus γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))
            (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
              (bmK W (t₀ : ℝ) t₁ ω)) +
          phiFn γ h 0 lambdaMinus • quicsortITilde3 f (X ω) (quicsortLPlus γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))
            (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
              (bmK W (t₀ : ℝ) t₁ ω))) +
        ((1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) •
          hessian f (X ω) (quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
            (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) := by
    funext ω; dsimp only [RV3]; rw [quicsortRemV3_def]; module
  rw [hRV3_eq]
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  rw [quicsortRemCV3_def]
  have hfact :
      ((1 / 24 : ℝ) * (γ ^ 4 * Real.sqrt u) + (53 / 1440 : ℝ) * (γ ^ 4 * uldSigma γ u) +
          (1 / 24 : ℝ) * (γ ^ 3 * u * Real.sqrt M₁) +
          (1 / 8 : ℝ) * (γ ^ 2 * u * Real.sqrt u * M₁) +
          (7 / 64 : ℝ) * (γ ^ 2 * uldSigma γ u * u * M₁) +
          (1 / 4 : ℝ) * (γ * u ^ 2 * M₁ * Real.sqrt M₁)) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 +
        ((1 / 3 : ℝ) * (γ * u ^ 2 * M₂) +
          (119 / 162 : ℝ) * (γ * uldSigma γ u * u * Real.sqrt u * M₂) +
          (37 / 72 : ℝ) * (uldSigma γ u ^ 2 * u * M₂)) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 +
        (u ^ 2 * Real.sqrt u * M₃ + uldSigma γ u * u ^ 2 * M₃ +
          uldSigma γ u ^ 2 * u * Real.sqrt u * M₃ + uldSigma γ u ^ 3 * u * M₃ +
          u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ + uldSigma γ u * u ^ 2 * Real.sqrt M₁ * M₂ +
          u ^ 3 * M₁ * M₂ + uldSigma γ u * u ^ 2 * Real.sqrt u * M₁ * M₂ +
          uldSigma γ u ^ 2 * u ^ 2 * M₁ * M₂ +
          u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ +
          uldSigma γ u * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ + u ^ 4 * M₁ ^ 2 * M₂ +
          uldSigma γ u * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ +
          uldSigma γ u ^ 2 * u ^ 3 * M₁ ^ 2 * M₂) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 +
        (u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2) *
          (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 =
      ((1 / 24 : ℝ) * (γ ^ 4 * Real.sqrt u) + (53 / 1440 : ℝ) * (γ ^ 4 * uldSigma γ u) +
        (1 / 24 : ℝ) * (γ ^ 3 * u * Real.sqrt M₁) +
        (1 / 8 : ℝ) * (γ ^ 2 * u * Real.sqrt u * M₁) +
        (7 / 64 : ℝ) * (γ ^ 2 * uldSigma γ u * u * M₁) +
        (1 / 4 : ℝ) * (γ * u ^ 2 * M₁ * Real.sqrt M₁) +
        (1 / 3 : ℝ) * (γ * u ^ 2 * M₂) +
        (119 / 162 : ℝ) * (γ * uldSigma γ u * u * Real.sqrt u * M₂) +
        (37 / 72 : ℝ) * (uldSigma γ u ^ 2 * u * M₂) +
        (u ^ 2 * Real.sqrt u * M₃ + uldSigma γ u * u ^ 2 * M₃ +
          uldSigma γ u ^ 2 * u * Real.sqrt u * M₃ + uldSigma γ u ^ 3 * u * M₃ +
          u ^ 2 * Real.sqrt u * Real.sqrt M₁ * M₂ + uldSigma γ u * u ^ 2 * Real.sqrt M₁ * M₂ +
          u ^ 3 * M₁ * M₂ + uldSigma γ u * u ^ 2 * Real.sqrt u * M₁ * M₂ +
          uldSigma γ u ^ 2 * u ^ 2 * M₁ * M₂ +
          u ^ 3 * Real.sqrt u * M₁ * Real.sqrt M₁ * M₂ +
          uldSigma γ u * u ^ 3 * M₁ * Real.sqrt M₁ * M₂ + u ^ 4 * M₁ ^ 2 * M₂ +
          uldSigma γ u * u ^ 3 * Real.sqrt u * M₁ ^ 2 * M₂ +
          uldSigma γ u ^ 2 * u ^ 3 * M₁ ^ 2 * M₂ +
          u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2)) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by ring
  rw [hfact]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (pow_nonneg hh0.le 4)
  have p1 : 0 ≤ γ ^ 4 * Real.sqrt u := by positivity
  have p2 : 0 ≤ γ ^ 4 * uldSigma γ u := by positivity
  have p3 : 0 ≤ γ ^ 3 * u * Real.sqrt M₁ := by positivity
  have p4 : 0 ≤ γ ^ 2 * u * Real.sqrt u * M₁ := by positivity
  have p5 : 0 ≤ γ ^ 2 * uldSigma γ u * u * M₁ := by positivity
  have p6 : 0 ≤ γ * u ^ 2 * M₁ * Real.sqrt M₁ := by positivity
  have p7 : 0 ≤ γ * u ^ 2 * M₂ := by positivity
  have p8 : 0 ≤ γ * uldSigma γ u * u * Real.sqrt u * M₂ := by positivity
  have p9 : 0 ≤ uldSigma γ u ^ 2 * u * M₂ := by positivity
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, p9]

/-- Third-order QUICSORT remainder strong `L_2` bounds (`eq:QUICSORT_remainder_strong_bounds_3`). -/
theorem quicsort_remainder_strong_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    (MemLp (fun ω ↦ quicsortRemX3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4) ∧
    (MemLp (fun ω ↦ quicsortRemV3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4) := by
  have hs := stationary_uld_lp_hypotheses_o3 ha1 ha2 hγ.le hu hW hz₀ hind ht₀
  let t₀' : ℝ≥0 := ⟨t₀, ht₀⟩
  exact ⟨lpNorm_quicsortRemX3_le ha2 ha3 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1,
    lpNorm_quicsortRemV3_le ha2 ha3 ha4 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1⟩

/-- Third-order QUICSORT remainder weak bounds (`eq:QUICSORT_remainder_weak_bounds_3`). -/
theorem quicsort_remainder_weak_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    ‖∫ ω, quicsortRemX3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4 ∧
    ‖∫ ω, quicsortRemV3 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ :=
    quicsort_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt hh1
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

/-- `SolvesULD` form of `eq:QUICSORT_remainder_strong_bounds_3`. -/
theorem SolvesULD.quicsort_remainder_strong_bounds_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ quicsortRemX3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4) ∧
    (MemLp (fun ω ↦ quicsortRemV3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4) := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have hmem : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have hx : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 hmem
  have hv : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 hmem
  rw [hx, hv]
  exact Papers.arxiv_2508_16485.quicsort_remainder_strong_bounds_three
    ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt hh1

/-- `SolvesULD` form of `eq:QUICSORT_remainder_weak_bounds_3`. -/
theorem SolvesULD.quicsort_remainder_weak_bounds_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, quicsortRemX3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4 ∧
    ‖∫ ω, quicsortRemV3 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := hsol.quicsort_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind
    ht₀ hlt hh1 ht₁
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

end OrderThreeMomentumAndSpecializations

end Papers.arxiv_2508_16485

end
