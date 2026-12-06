module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07797.Zeno

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Non-Averaged ZOH Averaging and Zeno Exclusion

Compiling counterexamples on genuine canonical carriers for the non-averaged event-triggered
claims in `ROK_CDC2025_v1.tex` (`README.md#formalization-notes`
§§5–6).

## Main declarations

- `erratum_zoh_averaging_counterexample`: refutes `eq:plotnikov` (`L970`–`L973`) under genuine
  zero-order-hold feedback `u(s) = -K Ĝ(0)` and bias-corrected `-K (Ĝ(0) - Δ̂_av)` over `[0, s₁)`.
- `erratum_originalSystem_zeno_counterexample`: exhibits immediate Zeno triggering `sInf = 0` for
  `demodulatedClosedLoopRhs` under `Definition 1` (`e(s) = Ĝ(0) - Ĝ(s)`) starting on
  `Q(0, q₀) = 0`, for every admissible gain tuple (`eq:phi_t`–`eq:hatPhi_t`, `L1030`–`L1047`).
- `erratum_originalSystem_short_dwell_counterexample`: starting from `q̃(0) = 0` in the outer
  regime with fixed `(K, P, α)` independent of `ω₃`, proves `sInf {s > 0 | Ξ(s) < 0} ≤ π / (2 ω₃)`
  for all sufficiently large `ω₃`, beating every fixed `τ_min > 0` (`L1030`–`L1047`).

## Source correspondence

- `ROK_CDC2025_v1.tex`, Appendix (`L970`–`L973`, `L1030`–`L1047`).

## Formalization Notes

- See `README.md#formalization-notes` §§5–6.
-/

public section

open Filter Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

private lemma avgStateMatrix_mulVec_of_two_zero (a₁ a₃ ω₃ thetaStar : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx2 : x 2 = 0) :
    Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar) x = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2]

private lemma avgStateMatrix_mulVec_two (a₁ a₃ ω₃ thetaStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar) x 2 = 0 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma unit_admissible_gain_with_eq_alpha :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    ∃ (α : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ),
      1 ≤ α ∧
      IsAdmissibleGain 1 1 1 0 α K P 1 ∧
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (P * (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * K)))‖ /
        minEigenvalue Matrix.isSymm_one < α := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  obtain ⟨α₀, P, hα₀_ge1, hAcl_hur, hQsym, hQpos, hPsym, hPpos, hlyap, halpha₀⟩ :=
    unit_admissible_gain
  let Acl : Matrix (Fin 3) (Fin 3) ℝ := avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * K
  let mPaper : ℝ :=
    2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * Acl))‖ /
      minEigenvalue Matrix.isSymm_one
  let α : ℝ := max α₀ (mPaper + 1)
  refine ⟨α, P, hα₀_ge1.trans (le_max_left _ _),
    ⟨hAcl_hur, Matrix.isSymm_one, hQpos, hPsym, hPpos, hlyap,
      lt_of_lt_of_le halpha₀ (le_max_left _ _)⟩,
    lt_of_lt_of_le (lt_add_one mPaper) (le_max_right _ _)⟩

private lemma zoh_single_interval_core {α : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (h1_lt_α : 1 < α)
    (hadm_unit : IsAdmissibleGain 1 1 1 0 α (Matrix.of ![![1, 1, 0], ![-1, 1, 2]]) P 1) :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    ∃ sMax : ℝ, 0 < sMax ∧
      ∀ {QStar ω₃ s₁ : ℝ}, α ≤ QStar → 1 ≤ ω₃ → 0 < s₁ → s₁ ≤ sMax →
        let a₁ : ℝ := 1 / ω₃
        let ω₁ : ℝ := 2 * ω₃
        let ω₂ : ℝ := 2 * ω₃
        IsAdmissibleGain a₁ 1 ω₃ 0 α K P 1 ∧
        ∃ (qAv qTilde₀ qTilde₁ : ℝ → EuclideanSpace ℝ (Fin 3)),
          qAv 0 = qTilde₀ 0 ∧ qTilde₁ 0 = qTilde₀ 0 ∧
          0 < triggerFunctional (1 / 2) α a₁ 1 ω₃ (qAv 0) 0 ∧
          (∀ u ∈ Icc 0 (ω₃ * s₁),
            0 < triggerFunctional (1 / 2) α a₁ 1 ω₃ (qAv u) (qAv 0 - qAv u)) ∧
          0 < triggerFunctional (1 / 2) α a₁ 1 ω₃
            (gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ 0 (qTilde₀ 0)) 0 ∧
          (∀ u : ℝ, HasDerivAt qAv
            (avgGradientDynamicsRhs a₁ 1 ω₃ 0 K (qAv u) (qAv 0 - qAv u)) u) ∧
          (∀ s : ℝ, HasDerivAt qTilde₀
            (demodulatedClosedLoopRhs QStar a₁ 1 1 ω₁ ω₂ ω₃ 0 0 0 0 K
              (qTilde₀ s)
              (gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ 0 (qTilde₀ 0) -
                gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ s (qTilde₀ s)) s) s) ∧
          (∀ s : ℝ, HasDerivAt qTilde₁
            (Matrix.toEuclideanLin (avgStateMatrix a₁ 1 ω₃ 0) (qTilde₁ s) +
              Matrix.toEuclideanLin (avgInputMatrix 1 0)
                (-(Matrix.toEuclideanLin K
                    (gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ s (qTilde₁ s) -
                      avgZeroStateDemodDisturbance 1 1)) -
                  Matrix.toEuclideanLin K
                    (gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ 0 (qTilde₁ 0) -
                      gradientEstimate QStar a₁ 1 1 ω₁ ω₂ ω₃ s (qTilde₁ s))) +
              avgDisturbance a₁ 1 ω₃ 0) s) ∧
          (4 * QStar - 1 / 2) * s₁ ≤ ‖qTilde₀ s₁ - qAv (ω₃ * s₁)‖ ∧
          (4 * QStar - 5 / 8) * s₁ ≤ ‖qTilde₁ s₁ - qAv (ω₃ * s₁)‖ := by
  dsimp only
  have hα_pos : 0 < α := zero_lt_one.trans h1_lt_α
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4 * α, 0, 0]
  let AL₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgStateMatrix 1 1 1 0))
  let BL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgInputMatrix 1 0))
  let d₀₀ : EuclideanSpace ℝ (Fin 3) :=
    BL (-(Matrix.toEuclideanLin K q₀)) + avgDisturbance 1 1 1 0
  let sMax : ℝ := min 1 (1 / (2 * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1)))
  have hsMax_pos : 0 < sMax := lt_min zero_lt_one (by positivity)
  have hsMax_le1 : sMax ≤ 1 := min_le_left _ _
  have hsMax_bd : sMax * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1) ≤ 1 / 2 := by
    have hs_le : sMax ≤ 1 / (2 * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1)) := min_le_right _ _
    calc sMax * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1)
        ≤ (1 / (2 * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1))) * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1) :=
          mul_le_mul_of_nonneg_right hs_le (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : ‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1 ≠ 0)]
  refine ⟨sMax, hsMax_pos, ?_⟩
  intro QStar ω₃ s₁ hQ hω₃ hs₁ hs₁_le
  have hω₃_pos : 0 < ω₃ := lt_of_lt_of_le zero_lt_one hω₃
  have hA_eq : avgStateMatrix (1 / ω₃) 1 ω₃ 0 = avgStateMatrix 1 1 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [avgStateMatrix_apply]
    all_goals field_simp [hω₃_pos.ne']
  have hd_eq : avgDisturbance (1 / ω₃) 1 ω₃ 0 = avgDisturbance 1 1 1 0 := by
    ext i
    rw [avgDisturbance_def, avgDisturbance_def]
    fin_cases i
    · change (Real.sqrt 2 / 2) * (1 / ω₃) * ω₃ * Real.cos (2 * 0 - Real.pi / 4) *
          Real.besselJ 2 1 =
        (Real.sqrt 2 / 2) * 1 * 1 * Real.cos (2 * 0 - Real.pi / 4) * Real.besselJ 2 1
      field_simp [hω₃_pos.ne']
    · change -((Real.sqrt 2 / 2) * (1 / ω₃) * ω₃ * Real.cos (2 * 0 - Real.pi / 4) *
          Real.besselJ 2 1) =
        -((Real.sqrt 2 / 2) * 1 * 1 * Real.cos (2 * 0 - Real.pi / 4) * Real.besselJ 2 1)
      field_simp [hω₃_pos.ne']
    · rfl
  have hadm_ω₃ : IsAdmissibleGain (1 / ω₃) 1 ω₃ 0 α K P 1 := by
    simpa only [isAdmissibleGain_def, hA_eq] using hadm_unit
  let AL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0))
  have hAL_eq : AL = AL₀ := by
    dsimp [AL, AL₀]
    rw [hA_eq]
  let d : EuclideanSpace ℝ (Fin 3) := avgDisturbance (1 / ω₃) 1 ω₃ 0
  have hq₀2 : q₀ 2 = 0 := rfl
  have hAL_q₀ : AL q₀ = 0 := avgStateMatrix_mulVec_of_two_zero (1 / ω₃) 1 ω₃ 0 hq₀2
  have hAL_two : ∀ x : EuclideanSpace ℝ (Fin 3), AL x 2 = 0 :=
    avgStateMatrix_mulVec_two (1 / ω₃) 1 ω₃ 0
  have hAL_sq : ∀ x : EuclideanSpace ℝ (Fin 3), AL (AL x) = 0 := fun x ↦
    avgStateMatrix_mulVec_of_two_zero (1 / ω₃) 1 ω₃ 0 (hAL_two x)
  let qAv : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    q₀ + (u / ω₃) • d₀₀ + ((1 / 2 : ℝ) * (u / ω₃) ^ 2) • AL₀ d₀₀
  have hqAv0 : qAv 0 = q₀ := by simp [qAv]
  have hqAv_deriv : ∀ u : ℝ, HasDerivAt qAv
      (avgGradientDynamicsRhs (1 / ω₃) 1 ω₃ 0 K (qAv u) (qAv 0 - qAv u)) u := by
    intro u
    have hdu : HasDerivAt (fun τ : ℝ ↦ τ / ω₃) (1 / ω₃) u :=
      (hasDerivAt_id u).div_const ω₃
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ / ω₃) • d₀₀) ((1 / ω₃) • d₀₀) u :=
      hdu.smul_const d₀₀
    have hpow : HasDerivAt (fun τ : ℝ ↦ (τ / ω₃) ^ 2)
        ((2 * (u / ω₃) ^ 1) * (1 / ω₃)) u := by
      simpa using hdu.fun_pow 2
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (τ / ω₃) ^ 2) • AL₀ d₀₀)
        (((1 / 2 : ℝ) * ((2 * (u / ω₃) ^ 1) * (1 / ω₃))) • AL₀ d₀₀) u :=
      (hpow.const_mul (1 / 2 : ℝ)).smul_const (AL₀ d₀₀)
    refine ((h1.const_add q₀).add h2).congr_deriv ?_
    have hAL_val : AL (qAv u) = (u / ω₃) • AL₀ d₀₀ := by
      dsimp [qAv]
      rw [map_add, map_add, map_smul, map_smul, hAL_q₀, zero_add, hAL_eq,
        show AL₀ (AL₀ d₀₀) = 0 from hAL_eq ▸ hAL_sq d₀₀, smul_zero, add_zero]
    have hsub_lin : ∀ x : EuclideanSpace ℝ (Fin 3),
        Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0 - avgInputMatrix 1 0 * K) x =
          AL x - BL (Matrix.toEuclideanLin K x) := fun x ↦ by
      ext i
      simp [AL, BL, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hctrl : -(BL (Matrix.toEuclideanLin K (qAv u))) -
        BL (Matrix.toEuclideanLin K (q₀ - qAv u)) = BL (-(Matrix.toEuclideanLin K q₀)) := by
      rw [← map_neg, ← map_sub]
      congr 1
      rw [map_sub, sub_eq_add_neg, neg_sub]
      abel
    have hcomb : avgGradientDynamicsRhs (1 / ω₃) 1 ω₃ 0 K (qAv u) (qAv 0 - qAv u) =
        (1 / ω₃) • (AL (qAv u) + d₀₀) := by
      rw [avgGradientDynamicsRhs_apply, hqAv0, hsub_lin (qAv u)]
      have hBK_eq : Matrix.toEuclideanLin (avgInputMatrix 1 0 * K) (q₀ - qAv u) =
          BL (Matrix.toEuclideanLin K (q₀ - qAv u)) := by
        ext i
        simp [BL, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hBK_eq, hd_eq]
      congr 1
      dsimp [d₀₀]
      calc AL (qAv u) - BL (Matrix.toEuclideanLin K (qAv u)) -
            BL (Matrix.toEuclideanLin K (q₀ - qAv u)) + avgDisturbance 1 1 1 0
          = AL (qAv u) + (-(BL (Matrix.toEuclideanLin K (qAv u))) -
              BL (Matrix.toEuclideanLin K (q₀ - qAv u))) + avgDisturbance 1 1 1 0 := by abel
        _ = AL (qAv u) + (BL (-(Matrix.toEuclideanLin K q₀)) + avgDisturbance 1 1 1 0) := by
            rw [hctrl, add_assoc]
    rw [hcomb, hAL_val, smul_add (1 / ω₃) ((u / ω₃) • AL₀ d₀₀) d₀₀, smul_smul]
    have hc : (1 / ω₃) * (u / ω₃) = (1 / 2 : ℝ) * ((2 * (u / ω₃) ^ 1) * (1 / ω₃)) := by
      ring
    rw [hc]
    abel
  let g₀ : EuclideanSpace ℝ (Fin 3) :=
    gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 q₀
  have hg₀_eq : g₀ = WithLp.toLp 2 ![0, 4 * QStar - 1 / 2, 0] := by
    have hlin : linearizedSignalField QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 q₀ =
        QStar - 1 / 8 := by
      rw [linearizedSignalField_apply]
      have hq₀1 : q₀ 1 = 0 := rfl
      simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_mul, sub_zero, hq₀1]
      ring
    have hg₀' : g₀ = (QStar - 1 / 8) •
        demodulationVector (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 := by
      dsimp only [g₀]
      rw [gradientEstimate_apply, hlin]
    rw [hg₀']
    ext i
    fin_cases i <;> simp; ring
  let v₀ : EuclideanSpace ℝ (Fin 3) :=
    BL (-(Matrix.toEuclideanLin K g₀)) + d
  let v₁ : EuclideanSpace ℝ (Fin 3) :=
    BL (-(Matrix.toEuclideanLin K (g₀ - avgZeroStateDemodDisturbance 1 1))) + d
  let qTilde₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    q₀ + s • v₀ + ((1 / 2 : ℝ) * s ^ 2) • AL v₀
  let qTilde₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    q₀ + s • v₁ + ((1 / 2 : ℝ) * s ^ 2) • AL v₁
  have hqTilde₀0 : qTilde₀ 0 = q₀ := by simp [qTilde₀]
  have hqTilde₁0 : qTilde₁ 0 = q₀ := by simp [qTilde₁]
  have hqTilde₀_deriv : ∀ s : ℝ, HasDerivAt qTilde₀
      (demodulatedClosedLoopRhs QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0 0 0 K
        (qTilde₀ s)
        (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 (qTilde₀ 0) -
          gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₀ s)) s) s := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • v₀) ((1 : ℝ) • v₀) s :=
      (hasDerivAt_id s).smul_const v₀
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * τ ^ 2) • AL v₀)
        (((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v₀) s :=
      ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).smul_const (AL v₀)
    refine ((h1.const_add q₀).add h2).congr_deriv (Eq.symm ?_)
    rw [demodulatedClosedLoopRhs_apply, hqTilde₀0]
    simp only [Pi.zero_apply, add_zero]
    have hctrl : -(Matrix.toEuclideanLin K
          (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₀ s))) -
        Matrix.toEuclideanLin K
          (g₀ - gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₀ s)) =
        -(Matrix.toEuclideanLin K g₀) := by
      rw [map_sub]
      abel
    have hAL_val : AL (qTilde₀ s) = s • AL v₀ := by
      dsimp [qTilde₀]
      rw [map_add, map_add, map_smul, map_smul, hAL_q₀, zero_add, hAL_sq, smul_zero, add_zero]
    rw [hctrl]
    change AL (qTilde₀ s) + BL (-(Matrix.toEuclideanLin K g₀)) + d =
      (1 : ℝ) • v₀ + ((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v₀
    rw [hAL_val, one_smul, show (1 / 2 : ℝ) * (2 * s ^ 1) = s by ring]
    dsimp [v₀]
    abel
  have hqTilde₁_deriv : ∀ s : ℝ, HasDerivAt qTilde₁
      (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (qTilde₁ s) +
        Matrix.toEuclideanLin (avgInputMatrix 1 0)
          (-(Matrix.toEuclideanLin K
              (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₁ s) -
                avgZeroStateDemodDisturbance 1 1)) -
            Matrix.toEuclideanLin K
              (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 (qTilde₁ 0) -
                gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₁ s))) +
        avgDisturbance (1 / ω₃) 1 ω₃ 0) s := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • v₁) ((1 : ℝ) • v₁) s :=
      (hasDerivAt_id s).smul_const v₁
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * τ ^ 2) • AL v₁)
        (((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v₁) s :=
      ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).smul_const (AL v₁)
    refine ((h1.const_add q₀).add h2).congr_deriv (Eq.symm ?_)
    rw [hqTilde₁0]
    have hctrl : -(Matrix.toEuclideanLin K
          (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₁ s) -
            avgZeroStateDemodDisturbance 1 1)) -
        Matrix.toEuclideanLin K
          (g₀ - gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ s (qTilde₁ s)) =
        -(Matrix.toEuclideanLin K (g₀ - avgZeroStateDemodDisturbance 1 1)) := by
      rw [map_sub, map_sub, map_sub]
      abel
    have hAL_val : AL (qTilde₁ s) = s • AL v₁ := by
      dsimp [qTilde₁]
      rw [map_add, map_add, map_smul, map_smul, hAL_q₀, zero_add, hAL_sq, smul_zero, add_zero]
    rw [hctrl]
    change AL (qTilde₁ s) +
        BL (-(Matrix.toEuclideanLin K (g₀ - avgZeroStateDemodDisturbance 1 1))) + d =
      (1 : ℝ) • v₁ + ((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v₁
    rw [hAL_val, one_smul, show (1 / 2 : ℝ) * (2 * s ^ 1) = s by ring]
    dsimp [v₁]
    abel
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hJ2_le : Real.besselJ 2 1 ≤ 1 := by
    simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 2 1)).2
  have hbias_eq : (1 / ω₃) * ω₃ * |Real.besselJ 2 1| = Real.besselJ 2 1 := by
    rw [one_div_mul_cancel hω₃_pos.ne', one_mul, abs_of_pos hJ2_pos]
  have hq₀_norm : ‖q₀‖ = 4 * α := by
    have hsq : ‖q₀‖ ^ 2 = (4 * α) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [q₀, Real.norm_eq_abs, abs_of_pos hα_pos]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hqAv_trig : ∀ u ∈ Icc 0 (ω₃ * s₁),
      0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (qAv u) (qAv 0 - qAv u) := by
    intro u hu
    set s : ℝ := u / ω₃
    have hs_nn : 0 ≤ s := div_nonneg hu.1 hω₃_pos.le
    have hs_le_s₁ : s ≤ s₁ := (div_le_iff₀ hω₃_pos).mpr (by linarith [hu.2])
    have hs_le_sMax : s ≤ sMax := hs_le_s₁.trans hs₁_le
    have hs_le1 : s ≤ 1 := hs_le_sMax.trans hsMax_le1
    have hdiff_eq : qAv u - q₀ = s • d₀₀ + ((1 / 2 : ℝ) * s ^ 2) • AL₀ d₀₀ := by
      dsimp [qAv, s]
      abel
    have hsq_le : (1 / 2 : ℝ) * s ^ 2 ≤ s := by nlinarith
    have hdiff_norm : ‖qAv u - q₀‖ ≤ 1 / 2 := by
      rw [hdiff_eq]
      calc ‖s • d₀₀ + ((1 / 2 : ℝ) * s ^ 2) • AL₀ d₀₀‖
          ≤ ‖s • d₀₀‖ + ‖((1 / 2 : ℝ) * s ^ 2) • AL₀ d₀₀‖ := norm_add_le _ _
        _ = s * ‖d₀₀‖ + ((1 / 2 : ℝ) * s ^ 2) * ‖AL₀ d₀₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_nn,
              Real.norm_of_nonneg (by positivity)]
        _ ≤ sMax * ‖d₀₀‖ + sMax * ‖AL₀ d₀₀‖ := by
            gcongr
            exact hsq_le.trans hs_le_sMax
        _ ≤ sMax * (‖d₀₀‖ + ‖AL₀ d₀₀‖ + 1) := by
            have : sMax * ‖d₀₀‖ + sMax * ‖AL₀ d₀₀‖ ≤
                sMax * ‖d₀₀‖ + sMax * ‖AL₀ d₀₀‖ + sMax := by linarith [hsMax_pos]
            linarith
        _ ≤ 1 / 2 := hsMax_bd
    have hqAv_norm : 4 * α - 1 / 2 ≤ ‖qAv u‖ := by
      have htri : ‖q₀‖ - ‖qAv u - q₀‖ ≤ ‖qAv u‖ := by
        have h := norm_sub_le (qAv u) (qAv u - q₀)
        have heq : qAv u - (qAv u - q₀) = q₀ := by abel
        rw [heq] at h
        linarith
      linarith [hq₀_norm, hdiff_norm]
    have herr_norm : ‖qAv 0 - qAv u‖ ≤ 1 / 2 := by
      rw [hqAv0, norm_sub_rev]
      exact hdiff_norm
    rw [triggerFunctional_apply, hbias_eq]
    have h1 : (1 / 2 : ℝ) * (4 * α - 1 / 2) ≤ (1 / 2 : ℝ) * ‖qAv u‖ := by linarith
    have h2 : α * (‖qAv 0 - qAv u‖ + Real.besselJ 2 1) ≤ α * (1 / 2 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add herr_norm hJ2_le) hα_pos.le
    linarith only [h1, h2, h1_lt_α]
  have hqAv0_trig : 0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (qAv 0) 0 := by
    have h := hqAv_trig 0 ⟨le_rfl, mul_nonneg hω₃_pos.le hs₁.le⟩
    simpa only [sub_self] using h
  have hg₀_trig : 0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃
      (gradientEstimate QStar (1 / ω₃) 1 1 (2 * ω₃) (2 * ω₃) ω₃ 0 (qTilde₀ 0)) 0 := by
    rw [hqTilde₀0]
    change 0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ g₀ 0
    have hg₀_norm : ‖g₀‖ = 4 * QStar - 1 / 2 := by
      have hpos : 0 ≤ 4 * QStar - 1 / 2 := by linarith
      have hsq : ‖g₀‖ ^ 2 = (4 * QStar - 1 / 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hg₀_eq]
        simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) hpos).mp hsq
    rw [triggerFunctional_apply, hg₀_norm, norm_zero, zero_add, hbias_eq]
    have h2 : α * Real.besselJ 2 1 ≤ α * 1 := mul_le_mul_of_nonneg_left hJ2_le hα_pos.le
    linarith only [h1_lt_α, hQ, h2]
  have hd₀₀2 : d₀₀ 2 = 4 * α := by
    simp only [d₀₀, BL, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.neg_apply, avgInputMatrix_apply, avgDisturbance_apply_two, K, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, q₀]
    ring
  have hv₀2 : v₀ 2 = -(4 * QStar - 1 / 2) := by
    simp only [v₀, BL, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.neg_apply, avgInputMatrix_apply, K, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, d,
      avgDisturbance_apply_two, hg₀_eq]
    ring
  have hv₁2 : v₁ 2 = -(4 * QStar - 5 / 8) := by
    simp only [v₁, BL, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.sub_apply, PiLp.neg_apply, avgInputMatrix_apply,
      avgZeroStateDemodDisturbance_apply_zero, avgZeroStateDemodDisturbance_apply_one,
      avgZeroStateDemodDisturbance_apply_two, K, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, d,
      avgDisturbance_apply_two, hg₀_eq]
    ring
  have hAL₀_two : ∀ x : EuclideanSpace ℝ (Fin 3), AL₀ x 2 = 0 :=
    avgStateMatrix_mulVec_two 1 1 1 0
  have hqAv_two : qAv (ω₃ * s₁) 2 = 4 * α * s₁ := by
    have h1 : qAv (ω₃ * s₁) 2 =
        q₀ 2 + (ω₃ * s₁ / ω₃) * d₀₀ 2 + ((1 / 2 : ℝ) * (ω₃ * s₁ / ω₃) ^ 2) * (AL₀ d₀₀) 2 := by
      simp only [qAv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h1, hq₀2, hAL₀_two, hd₀₀2, mul_zero, zero_add, add_zero,
      mul_div_cancel_left₀ s₁ hω₃_pos.ne']
    ring
  have hbd₀ : (4 * QStar - 1 / 2) * s₁ ≤ ‖qTilde₀ s₁ - qAv (ω₃ * s₁)‖ := by
    have hcomp2 : (qTilde₀ s₁ - qAv (ω₃ * s₁)) 2 = -(4 * QStar - 1 / 2 + 4 * α) * s₁ := by
      have h1 : (qTilde₀ s₁ - qAv (ω₃ * s₁)) 2 =
          (q₀ 2 + s₁ * v₀ 2 + ((1 / 2 : ℝ) * s₁ ^ 2) * (AL v₀) 2) - qAv (ω₃ * s₁) 2 := by
        simp only [qTilde₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1, hq₀2, hAL_two, hv₀2, hqAv_two]
      ring
    have hnonneg : 0 ≤ (4 * QStar - 1 / 2 + 4 * α) * s₁ :=
      mul_nonneg (by linarith only [h1_lt_α, hQ]) hs₁.le
    calc (4 * QStar - 1 / 2) * s₁
        ≤ (4 * QStar - 1 / 2 + 4 * α) * s₁ :=
          mul_le_mul_of_nonneg_right (by linarith only [hα_pos]) hs₁.le
      _ = |-(4 * QStar - 1 / 2 + 4 * α) * s₁| := by
            rw [neg_mul, abs_neg, abs_of_nonneg hnonneg]
      _ = ‖(qTilde₀ s₁ - qAv (ω₃ * s₁)) 2‖ := by rw [hcomp2, Real.norm_eq_abs]
      _ ≤ ‖qTilde₀ s₁ - qAv (ω₃ * s₁)‖ := PiLp.norm_apply_le _ 2
  have hbd₁ : (4 * QStar - 5 / 8) * s₁ ≤ ‖qTilde₁ s₁ - qAv (ω₃ * s₁)‖ := by
    have hcomp2 : (qTilde₁ s₁ - qAv (ω₃ * s₁)) 2 = -(4 * QStar - 5 / 8 + 4 * α) * s₁ := by
      have h1 : (qTilde₁ s₁ - qAv (ω₃ * s₁)) 2 =
          (q₀ 2 + s₁ * v₁ 2 + ((1 / 2 : ℝ) * s₁ ^ 2) * (AL v₁) 2) - qAv (ω₃ * s₁) 2 := by
        simp only [qTilde₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1, hq₀2, hAL_two, hv₁2, hqAv_two]
      ring
    have hnonneg : 0 ≤ (4 * QStar - 5 / 8 + 4 * α) * s₁ :=
      mul_nonneg (by linarith only [h1_lt_α, hQ]) hs₁.le
    calc (4 * QStar - 5 / 8) * s₁
        ≤ (4 * QStar - 5 / 8 + 4 * α) * s₁ :=
          mul_le_mul_of_nonneg_right (by linarith only [hα_pos]) hs₁.le
      _ = |-(4 * QStar - 5 / 8 + 4 * α) * s₁| := by
            rw [neg_mul, abs_neg, abs_of_nonneg hnonneg]
      _ = ‖(qTilde₁ s₁ - qAv (ω₃ * s₁)) 2‖ := by rw [hcomp2, Real.norm_eq_abs]
      _ ≤ ‖qTilde₁ s₁ - qAv (ω₃ * s₁)‖ := PiLp.norm_apply_le _ 2
  exact ⟨hadm_ω₃, qAv, qTilde₀, qTilde₁, hqAv0.trans hqTilde₀0.symm, hqTilde₁0.trans hqTilde₀0.symm,
    hqAv0_trig, hqAv_trig, hg₀_trig, hqAv_deriv, hqTilde₀_deriv, hqTilde₁_deriv, hbd₀, hbd₁⟩

/-- **Zero-Order-Hold Averaging Counterexample (`eq:plotnikov`, `L970`–`L973`)**:
with fixed `a₂ = a₃ = 1`, `θ* = 0`, `σ = 1 / 2`, fixed `ω₃`-independent gain
`K = ![![1, 1, 0], ![-1, 1, 2]]`, and fixed `(α, P)` satisfying both `IsAdmissibleGain` and
printed `eq:alpha` (`1 < α`), taking `a₁ = 1 / ω₃` keeps all averaged parameters
`(A, B, Δ̄, K, P, Q, α)` independent of `ω₃` and produces a fixed `sMax > 0` such that for every
`Q* ≥ α`, `ω₃ ≥ 1`, and `s₁ ∈ (0, sMax]`, starting at the common outer-regime initial state
`qAv 0 = qTilde₀ 0 = qTilde₁ 0 = [4 α, 0, 0]ᵀ`:
- `0 < Ξ(qAv u, qAv 0 - qAv u)` for all `u ∈ [0, ω₃ s₁]` (no averaged event on `[0, ω₃ s₁]`);
- `0 < Ξ(Ĝ(0, qTilde₀ 0), 0)`; and
- single-interval zero-order-hold feedback over `[0, s₁]` — both the paper's unmodified control
  `u = -K Ĝ(0)` (`qTilde₀`, solving `demodulatedClosedLoopRhs`) and the bias-corrected control
  `u = -K (Ĝ(0) - Δ̂_av)` (`qTilde₁`) — incurs an `Ω(Q* · s₁)` deviation
  `(4 * Q* - 1 / 2) * s₁ ≤ ‖qTilde₀ s₁ - qAv (ω₃ * s₁)‖` and
  `(4 * Q* - 5 / 8) * s₁ ≤ ‖qTilde₁ s₁ - qAv (ω₃ * s₁)‖`, independent of `ω₃ → ∞`. -/
theorem erratum_zoh_averaging_counterexample :
    let a₂ : ℝ := 1
    let a₃ : ℝ := 1
    let thetaStar : ℝ := 0
    let σ : ℝ := 1 / 2
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    ∃ (α : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (sMax : ℝ),
      1 < α ∧ 0 < sMax ∧
      IsAdmissibleGain 1 a₃ 1 thetaStar α K P Q ∧
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (P * (avgStateMatrix 1 a₃ 1 thetaStar - avgInputMatrix a₃ thetaStar * K)))‖ /
        minEigenvalue Matrix.isSymm_one < α ∧
      ∀ {QStar ω₃ s₁ : ℝ}, α ≤ QStar → 1 ≤ ω₃ → 0 < s₁ → s₁ ≤ sMax →
        let a₁ : ℝ := 1 / ω₃
        let ω₁ : ℝ := 2 * ω₃
        let ω₂ : ℝ := 2 * ω₃
        IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q ∧
        ∃ (qAv qTilde₀ qTilde₁ : ℝ → EuclideanSpace ℝ (Fin 3)),
          qAv 0 = qTilde₀ 0 ∧ qTilde₁ 0 = qTilde₀ 0 ∧
          0 < triggerFunctional σ α a₁ a₃ ω₃ (qAv 0) 0 ∧
          (∀ u ∈ Icc 0 (ω₃ * s₁),
            0 < triggerFunctional σ α a₁ a₃ ω₃ (qAv u) (qAv 0 - qAv u)) ∧
          0 < triggerFunctional σ α a₁ a₃ ω₃
            (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ 0 (qTilde₀ 0)) 0 ∧
          (∀ u : ℝ, HasDerivAt qAv
            (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv u) (qAv 0 - qAv u)) u) ∧
          (∀ s : ℝ, HasDerivAt qTilde₀
            (demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar 0 0 0 K
              (qTilde₀ s)
              (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ 0 (qTilde₀ 0) -
                gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde₀ s)) s) s) ∧
          (∀ s : ℝ, HasDerivAt qTilde₁
            (Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar) (qTilde₁ s) +
              Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar)
                (-(Matrix.toEuclideanLin K
                    (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde₁ s) -
                      avgZeroStateDemodDisturbance a₂ a₃)) -
                  Matrix.toEuclideanLin K
                    (gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ 0 (qTilde₁ 0) -
                      gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde₁ s))) +
              avgDisturbance a₁ a₃ ω₃ thetaStar) s) ∧
          (4 * QStar - 1 / 2) * s₁ ≤ ‖qTilde₀ s₁ - qAv (ω₃ * s₁)‖ ∧
          (4 * QStar - 5 / 8) * s₁ ≤ ‖qTilde₁ s₁ - qAv (ω₃ * s₁)‖ := by
  dsimp only
  obtain ⟨α, P, _, hadm_unit, heq_alpha⟩ := unit_admissible_gain_with_eq_alpha
  have h1_lt_α : 1 < α := by
    obtain ⟨_, hQsym, hQpos, hPsym, _, hlyap, halpha⟩ := hadm_unit
    set K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    set BK := avgInputMatrix 1 0 * K
    set Acl := avgStateMatrix 1 1 1 0 - BK
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hAcle₀ : Matrix.toEuclideanLin Acl e₀ = -(Matrix.toEuclideanLin BK e₀) := by
      ext i
      simp [Acl, Matrix.toLpLin_apply, e₀]
    have hlyap_e₀ := lyapunov_quadratic_identity hPsym hlyap e₀
    rw [hAcle₀, map_neg, inner_neg_right] at hlyap_e₀
    have hQ_inner : ⟪e₀, Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) e₀⟫ =
        2 * ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ := by
      have hmul : Matrix.toEuclideanLin P (Matrix.toEuclideanLin BK e₀) =
          Matrix.toEuclideanLin (P * BK) e₀ := by
        ext i
        simp [Matrix.mulVec_mulVec]
      rw [← hmul]
      linarith
    have hQ_rr : minEigenvalue hQsym ≤
        ⟪e₀, Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) e₀⟫ := by
      have h := (rayleigh_ritz_bounds hQsym e₀).1
      simpa [he₀_norm] using h
    let PBKL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))
    have hPBK_le : ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ ≤ ‖PBKL‖ := by
      calc ⟪e₀, PBKL e₀⟫
          ≤ |⟪e₀, PBKL e₀⟫| := le_abs_self _
        _ ≤ ‖e₀‖ * ‖PBKL e₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e₀‖ * (‖PBKL‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left (PBKL.le_opNorm _) (norm_nonneg _)
        _ = ‖PBKL‖ := by rw [he₀_norm]; ring
    have hQmin : 0 < minEigenvalue hQsym := minEigenvalue_pos hQsym hQpos
    have hratio : 1 ≤ 2 * max ‖PBKL‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ / minEigenvalue hQsym := by
      rw [one_le_div hQmin]
      calc minEigenvalue hQsym
          ≤ 2 * ‖PBKL‖ := by linarith
        _ ≤ 2 * max ‖PBKL‖
              ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ := by
            gcongr
            exact le_max_left _ _
    exact lt_of_le_of_lt hratio halpha
  obtain ⟨sMax, hsMax_pos, hcore⟩ := zoh_single_interval_core h1_lt_α hadm_unit
  exact ⟨α, P, sMax, h1_lt_α, hsMax_pos, hadm_unit, heq_alpha, hcore⟩

private lemma admissibleGain_one_lt_alpha {a₁ a₃ ω₃ thetaStar α : ℝ}
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q) :
    1 < α := by
  obtain ⟨_, hQsym, hQpos, hPsym, _, hlyap, halpha⟩ := hadm
  set BK := avgInputMatrix a₃ thetaStar * K
  set Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - BK
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hAcle₀ : Matrix.toEuclideanLin Acl e₀ = -(Matrix.toEuclideanLin BK e₀) := by
    ext i
    simp [Acl, Matrix.toLpLin_apply, e₀]
  have hlyap_e₀ := lyapunov_quadratic_identity hPsym hlyap e₀
  rw [hAcle₀, map_neg, inner_neg_right] at hlyap_e₀
  have hQ_inner : ⟪e₀, Matrix.toEuclideanLin Q e₀⟫ =
      2 * ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ := by
    have hmul : Matrix.toEuclideanLin P (Matrix.toEuclideanLin BK e₀) =
        Matrix.toEuclideanLin (P * BK) e₀ := by
      ext i
      simp [Matrix.mulVec_mulVec]
    rw [← hmul]
    linarith
  have hQ_rr : minEigenvalue hQsym ≤ ⟪e₀, Matrix.toEuclideanLin Q e₀⟫ := by
    have h := (rayleigh_ritz_bounds hQsym e₀).1
    simpa [he₀_norm] using h
  let PBKL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))
  have hPBK_le : ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ ≤ ‖PBKL‖ := by
    calc ⟪e₀, PBKL e₀⟫
        ≤ |⟪e₀, PBKL e₀⟫| := le_abs_self _
      _ ≤ ‖e₀‖ * ‖PBKL e₀‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e₀‖ * (‖PBKL‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left (PBKL.le_opNorm _) (norm_nonneg _)
      _ = ‖PBKL‖ := by rw [he₀_norm]; ring
  have hQmin : 0 < minEigenvalue hQsym := minEigenvalue_pos hQsym hQpos
  have hratio : 1 ≤ 2 * max ‖PBKL‖
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ / minEigenvalue hQsym := by
    rw [one_le_div hQmin]
    calc minEigenvalue hQsym
        ≤ 2 * ‖PBKL‖ := by linarith
      _ ≤ 2 * max ‖PBKL‖
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ := by
          gcongr
          exact le_max_left _ _
  exact lt_of_le_of_lt hratio halpha

private lemma zeno_quad_coord_hasDerivAt (q₀ v w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ (q₀ + s • v + ((1 / 2 : ℝ) * s ^ 2) • w) i) (v i) 0 := by
  have hfn : (fun s : ℝ ↦ (q₀ + s • v + ((1 / 2 : ℝ) * s ^ 2) • w) i) =
      fun s : ℝ ↦ q₀ i + s * v i + (1 / 2 : ℝ) * s ^ 2 * w i := by
    ext s
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfn]
  have ha : HasDerivAt (fun s : ℝ ↦ q₀ i + s * v i) (1 * v i) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q₀ i)
  have hb : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * w i) 0 0 := by
    have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const (w i)
    refine h1.congr_deriv ?_
    ring
  exact (ha.fun_add hb).congr_deriv (by ring)

private lemma zeno_linearizedSignalField_hasDerivAt
    {QStar a₁ a₂ a₃ ω₃ : ℝ} (ha₁ : a₁ ≠ 0) (hω₃ : ω₃ ≠ 0)
    {q₀ v : EuclideanSpace ℝ (Fin 3)} {qTilde : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0_eq : qTilde 0 = q₀) (hq00 : q₀ 0 = ((a₂ / 2) * v 1 + 1) / (a₁ * ω₃)) (hq02 : q₀ 2 = 0)
    (hq_d : ∀ i : Fin 3, HasDerivAt (fun s ↦ qTilde s i) (v i) 0) :
    HasDerivAt
      (fun s ↦ linearizedSignalField QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ s (qTilde s))
      (-1) 0 := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) 0 0 := fun c ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul c
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-Real.sin (c * 0) * (c * 1)) 0 :=
      (Real.hasDerivAt_cos (c * 0)).comp 0 hl
    exact hc.congr_deriv (by simp)
  have hsin : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) c 0 := fun c ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul c
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (Real.cos (c * 0) * (c * 1)) 0 :=
      (Real.hasDerivAt_sin (c * 0)).comp 0 hl
    exact hs.congr_deriv (by simp)
  have hc4 := hcos (2 * (2 * ω₃))
  have hc2 := hcos (2 * ω₃)
  have hs2 := hsin (2 * ω₃)
  have hs1 := hsin ω₃
  have ht0 : HasDerivAt (fun s ↦ (a₁ / 2) * Real.sin (2 * ω₃ * s) * qTilde s 0)
      ((a₁ / 2) * (2 * ω₃ * q₀ 0)) 0 := by
    have hmul := (hs2.const_mul (a₁ / 2)).fun_mul (hq_d 0)
    refine hmul.congr_deriv ?_
    simp [hq0_eq]
    ring
  have ht1 : HasDerivAt (fun s ↦ (a₂ / 2) * Real.cos (2 * ω₃ * s) * qTilde s 1)
      ((a₂ / 2) * v 1) 0 := by
    have hmul := (hc2.const_mul (a₂ / 2)).fun_mul (hq_d 1)
    refine hmul.congr_deriv ?_
    simp [hq0_eq]
  have ht2 : HasDerivAt (fun s ↦ (a₃ / 2) * Real.sin (ω₃ * s) * qTilde s 2) 0 0 := by
    have hmul := (hs1.const_mul (a₃ / 2)).fun_mul (hq_d 2)
    refine hmul.congr_deriv ?_
    simp [hq0_eq, hq02]
  have hbase : HasDerivAt
      (fun s ↦ QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16 +
        (a₁ ^ 2 / 16) * Real.cos (2 * (2 * ω₃) * s) -
        (a₂ ^ 2 / 16) * Real.cos (2 * (2 * ω₃) * s) +
        (a₃ ^ 2 / 16) * Real.cos (2 * ω₃ * s)) 0 0 := by
    have ha := (hc4.const_mul (a₁ ^ 2 / 16)).const_add
      (QStar - a₁ ^ 2 / 16 - a₂ ^ 2 / 16 - a₃ ^ 2 / 16)
    have hb := ha.fun_sub (hc4.const_mul (a₂ ^ 2 / 16))
    have hc := hb.fun_add (hc2.const_mul (a₃ ^ 2 / 16))
    exact hc.congr_deriv (by ring)
  have hfull : HasDerivAt
      (fun s ↦ linearizedSignalField QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ s (qTilde s))
      (0 - (a₁ / 2) * (2 * ω₃ * q₀ 0) + (a₂ / 2) * v 1 - 0) 0 :=
    ((hbase.fun_sub ht0).fun_add ht1).fun_sub ht2
  refine hfull.congr_deriv ?_
  rw [hq00]
  field_simp [ha₁, hω₃]
  ring

/-- **Original-system Zeno counterexample (`eq:phi_t`–`eq:hatPhi_t`, `L1030`–`L1047`)**:
for every admissible gain tuple `(a₁, a₂, a₃, ω₃, Q*, θ*, σ, α, K, P, Q)` with
`0 < a₁, a₂, a₃, ω₃` and `σ < 1`, there exists an exact global closed-loop trajectory `qTilde`
of `demodulatedClosedLoopRhs` (`u = -K Ĝ(s) - K e(s)`) with `e(s) = gHat 0 - gHat s`
(`gHat s = Ĝ(s, q̃(s))`) such that `gHat 0 = 0`, `‖gHat s‖ > 0` and
`Ξ(gHat s, gHat 0 - gHat s) < 0` on `(0, δ)` for some `δ > 0`, and the infimum next-event instant
collapses to `sInf {s > 0 | Ξ(s) < 0} = 0`. Note that `IsAdmissibleGain` forces
`a₁ * ω₃ * J₂(a₃) ≠ 0` (`admissibleGain_besselJ_ne_zero`); when `cos(2 θ* - π / 4) = 0` (e.g.,
`θ* = 3 π / 8` with `J₂(a₃) ≠ 0`) and `Q* = a₂² / 8`, `v = avgDisturbance = 0` and the initial
error reduces to `q₀ = [1 / (a₁ ω₃), 0, 0]ᵀ`, which lies arbitrarily close to `0` for large
`ω₃`. -/
theorem erratum_originalSystem_zeno_counterexample
    {QStar a₁ a₂ a₃ ω₃ thetaStar σ α : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (_ha₃ : 0 < a₃) (hω₃ : 0 < ω₃) (hσ : σ < 1)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q) :
    let ω₁ : ℝ := 2 * ω₃
    let ω₂ : ℝ := 2 * ω₃
    let v : EuclideanSpace ℝ (Fin 3) := avgDisturbance a₁ a₃ ω₃ thetaStar
    let q₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![((a₂ / 2) * v 1 + 1) / (a₁ * ω₃), a₂ / 4 - 2 * QStar / a₂, 0]
    let qTilde : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      q₀ + s • v +
        ((1 / 2 : ℝ) * s ^ 2) • Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar) v
    let gHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde s)
    qTilde 0 = q₀ ∧
      gHat 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt qTilde
        (demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar 0 0 0 K
          (qTilde s) (gHat 0 - gHat s) s) s) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ,
        0 < ‖gHat s‖ ∧ triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0) ∧
      sInf {s : ℝ | 0 < s ∧ triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0} = 0 := by
  dsimp only
  set AL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgStateMatrix a₁ a₃ ω₃ thetaStar))
  set v : EuclideanSpace ℝ (Fin 3) := avgDisturbance a₁ a₃ ω₃ thetaStar
  set q₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![((a₂ / 2) * v 1 + 1) / (a₁ * ω₃), a₂ / 4 - 2 * QStar / a₂, 0]
  let qTilde : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    q₀ + s • v + ((1 / 2 : ℝ) * s ^ 2) • AL v
  let gHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    gradientEstimate QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ s (qTilde s)
  have hq0_eq : qTilde 0 = q₀ := by simp [qTilde]
  have hq00 : q₀ 0 = ((a₂ / 2) * v 1 + 1) / (a₁ * ω₃) := rfl
  have hq01 : q₀ 1 = a₂ / 4 - 2 * QStar / a₂ := rfl
  have hq02 : q₀ 2 = 0 := rfl
  have hlin0 : linearizedSignalField QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ 0 q₀ = 0 := by
    rw [linearizedSignalField_apply]
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_mul, sub_zero]
    rw [hq01]
    field_simp [ha₂.ne']
    ring
  have hgHat0 : gHat 0 = 0 := by
    rw [show gHat 0 = gradientEstimate QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ 0 (qTilde 0) from rfl,
      gradientEstimate_apply, hq0_eq, hlin0, zero_smul]
  have hAL_q₀ : AL q₀ = 0 := avgStateMatrix_mulVec_of_two_zero a₁ a₃ ω₃ thetaStar hq02
  have hAL_sq : AL (AL v) = 0 :=
    avgStateMatrix_mulVec_of_two_zero a₁ a₃ ω₃ thetaStar
      (avgStateMatrix_mulVec_two a₁ a₃ ω₃ thetaStar v)
  have hqTilde_deriv : ∀ s : ℝ, HasDerivAt qTilde
      (demodulatedClosedLoopRhs QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ thetaStar 0 0 0 K
        (qTilde s) (gHat 0 - gHat s) s) s := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • v) ((1 : ℝ) • v) s :=
      (hasDerivAt_id s).smul_const v
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * τ ^ 2) • AL v)
        (((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v) s :=
      ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).smul_const (AL v)
    have hsum : HasDerivAt qTilde ((1 : ℝ) • v + ((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v) s :=
      (h1.const_add q₀).add h2
    refine hsum.congr_deriv ?_
    have hctrl : -(Matrix.toEuclideanLin K (gHat s)) -
        Matrix.toEuclideanLin K (gHat 0 - gHat s) = 0 := by
      rw [hgHat0, zero_sub, map_neg]
      abel
    rw [demodulatedClosedLoopRhs_apply]
    simp only [Pi.zero_apply, add_zero]
    change _ = AL (qTilde s) +
      Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar)
        (-(Matrix.toEuclideanLin K (gHat s)) - Matrix.toEuclideanLin K (gHat 0 - gHat s)) +
      avgDisturbance a₁ a₃ ω₃ thetaStar
    rw [hctrl, map_zero, add_zero]
    have hAL_val : AL (qTilde s) = s • AL v := by
      dsimp [qTilde]
      rw [map_add, map_add, map_smul, map_smul, hAL_q₀, hAL_sq, smul_zero, zero_add, add_zero]
    rw [hAL_val]
    have hs1 : (1 : ℝ) • v = v := one_smul ℝ v
    have hs2 : ((1 / 2 : ℝ) * (2 * s ^ 1)) • AL v = s • AL v := by
      congr 1; ring
    rw [hs1, hs2]
    dsimp [v]
    abel
  let f : ℝ → ℝ := fun s ↦ linearizedSignalField QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ s (qTilde s)
  have hf0 : f 0 = 0 := by
    change linearizedSignalField QStar a₁ a₂ a₃ (2 * ω₃) (2 * ω₃) ω₃ 0 (qTilde 0) = 0
    rw [hq0_eq]
    exact hlin0
  have hf_deriv : HasDerivAt f (-1) 0 :=
    zeno_linearizedSignalField_hasDerivAt ha₁.ne' hω₃.ne' hq0_eq hq00 hq02
      (fun i ↦ zeno_quad_coord_hasDerivAt q₀ v (AL v) i)
  have hf_neg : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s ∈ Ioo 0 δ₁, f s < 0 := by
    have htend := hasDerivAt_iff_tendsto_slope.mp hf_deriv
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp htend) (1 / 2) (by norm_num)
    refine ⟨δ₁, hδ₁_pos, fun s hs ↦ ?_⟩
    have hdist : dist (slope f 0 s) (-1) < 1 / 2 :=
      hδ₁ hs.1.ne' (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
    have hslope_eq : slope f 0 s = f s / s := by
      rw [slope, vsub_eq_sub, sub_zero, hf0, sub_zero, smul_eq_mul, inv_mul_eq_div]
    rw [hslope_eq, Real.dist_eq] at hdist
    have hdiv_neg : f s / s < -(1 / 2) := by linarith [(abs_lt.mp hdist).2]
    have hm := mul_lt_mul_of_pos_right hdiv_neg hs.1
    rw [div_mul_cancel₀ _ hs.1.ne'] at hm
    linarith [hs.1]
  have hcos_pos : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ s ∈ Ioo 0 δ₂, 0 < Real.cos (2 * ω₃ * s) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.cos (2 * ω₃ * s)) 0 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
    have hval : 0 < Real.cos (2 * ω₃ * (0 : ℝ)) := by simp
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (Ioi_mem_nhds hval))
    refine ⟨δ₂, hδ₂_pos, fun s hs ↦ hδ₂ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  obtain ⟨δ₁, hδ₁_pos, hf_δ₁⟩ := hf_neg
  obtain ⟨δ₂, hδ₂_pos, hcos_δ₂⟩ := hcos_pos
  have hα_gt : 1 < α := admissibleGain_one_lt_alpha hadm
  have hσα : σ - α < 0 := by linarith
  have hδ_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
  have hneg_on : ∀ s ∈ Ioo 0 (min δ₁ δ₂),
      0 < ‖gHat s‖ ∧ triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0 := by
    intro s hs
    have hfs : f s < 0 := hf_δ₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hcs : 0 < Real.cos (2 * ω₃ * s) := hcos_δ₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hg1 : gHat s 1 < 0 := by
      simp only [gHat, gradientEstimate_apply, PiLp.smul_apply, smul_eq_mul,
        demodulationVector_apply_one]
      change f s * ((4 / a₂) * Real.cos (2 * ω₃ * s)) < 0
      exact mul_neg_of_neg_of_pos hfs (mul_pos (div_pos (by norm_num) ha₂) hcs)
    have hnorm_pos : 0 < ‖gHat s‖ :=
      lt_of_lt_of_le (abs_pos.mpr hg1.ne)
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (gHat s) 1))
    refine ⟨hnorm_pos, ?_⟩
    rw [triggerFunctional_apply, hgHat0, zero_sub, norm_neg]
    have hbias_nn : 0 ≤ α * (a₁ * ω₃ * |Real.besselJ 2 a₃|) := by
      have ha_pos : 0 < α := zero_lt_one.trans hα_gt
      positivity
    have hmain : (σ - α) * ‖gHat s‖ < 0 := mul_neg_of_neg_of_pos hσα hnorm_pos
    linarith
  refine ⟨hq0_eq, hgHat0, hqTilde_deriv, ⟨min δ₁ δ₂, hδ_pos, hneg_on⟩, ?_⟩
  let S : Set ℝ := {s : ℝ | 0 < s ∧ triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0}
  have hnonempty : S.Nonempty :=
    ⟨min δ₁ δ₂ / 2, by linarith,
      (hneg_on (min δ₁ δ₂ / 2) ⟨by linarith, by linarith⟩).2⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  refine le_antisymm ?_ (le_csInf hnonempty fun _ hx ↦ hx.1.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r := min (min δ₁ δ₂ / 2) ε
  have hr_pos : 0 < r := lt_min (by linarith) hε
  have hr_lt : r < min δ₁ δ₂ := (min_le_left _ _).trans_lt (by linarith)
  have hmem : r ∈ S := ⟨hr_pos, (hneg_on r ⟨hr_pos, hr_lt⟩).2⟩
  exact (csInf_le hbdd hmem).trans (by linarith [min_le_right (min δ₁ δ₂ / 2) ε])

private lemma shortDwell_admissible {α : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain 1 1 1 0 α (Matrix.of ![![1, 1, 0], ![-1, 1, 2]]) P 1)
    {ω₃ : ℝ} (hω₃_pos : 0 < ω₃) :
    IsAdmissibleGain (1 / ω₃) 1 ω₃ 0 α (Matrix.of ![![1, 1, 0], ![-1, 1, 2]]) P 1 := by
  have hA_eq : avgStateMatrix (1 / ω₃) 1 ω₃ 0 = avgStateMatrix 1 1 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [avgStateMatrix_apply]
    all_goals field_simp [hω₃_pos.ne']
  simpa only [isAdmissibleGain_def, hA_eq] using hadm

private def shortDwellQ₀ (ω₃ : ℝ) : ℝ := 1 - 1 / (8 * ω₃ ^ 2)

private def shortDwellG₀ (ω₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  gradientEstimate 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0

private def shortDwellV₀ (ω₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  Matrix.toEuclideanLin (avgInputMatrix 1 0) (-(Matrix.toEuclideanLin K (shortDwellG₀ ω₃))) +
    avgDisturbance (1 / ω₃) 1 ω₃ 0

private def shortDwellQTilde (ω₃ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let v₀ := shortDwellV₀ ω₃
  let AL := Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0)
  s • v₀ + ((1 / 2 : ℝ) * s ^ 2) • AL v₀

private def shortDwellGHat (ω₃ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  gradientEstimate 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ s (shortDwellQTilde ω₃ s)

private lemma shortDwell_g₀_eq {ω₃ : ℝ} (hω₃_pos : 0 < ω₃) :
    shortDwellG₀ ω₃ = WithLp.toLp 2 ![0, 4 * ω₃ * shortDwellQ₀ ω₃, 0] := by
  have hlin₀ : linearizedSignalField 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0 =
      shortDwellQ₀ ω₃ := by
    rw [linearizedSignalField_apply]
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero,
      PiLp.zero_apply, add_zero]
    rw [shortDwellQ₀]
    ring
  have hg₀' : shortDwellG₀ ω₃ =
      shortDwellQ₀ ω₃ • demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 := by
    rw [shortDwellG₀, gradientEstimate_apply, hlin₀]
  have h0 :
      (shortDwellQ₀ ω₃ •
        demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0) 0 = 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_zero, mul_zero,
      Real.sin_zero]
  have h1 :
      (shortDwellQ₀ ω₃ •
        demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0) 1 =
        4 * ω₃ * shortDwellQ₀ ω₃ := by
    simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_one, mul_zero,
      Real.cos_zero, mul_one]
    field_simp [hω₃_pos.ne']
  have h2 :
      (shortDwellQ₀ ω₃ •
        demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0) 2 = 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_two, mul_zero,
      Real.sin_zero]
  rw [hg₀']
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma shortDwell_traj_props {α ω₃ : ℝ} (hα_ge1 : 1 ≤ α)
    (hω₃_8 : 8 ≤ ω₃) (hω₃_2α : 2 * α ≤ ω₃) :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    let qTilde := shortDwellQTilde ω₃
    let gHat := shortDwellGHat ω₃
    let Q₀ := shortDwellQ₀ ω₃
    let v₀ := shortDwellV₀ ω₃
    let AL := Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0)
    (7 / 8 : ℝ) ≤ Q₀ ∧ Q₀ ≤ 1 ∧
    qTilde 0 = 0 ∧
    (∀ s : ℝ, HasDerivAt qTilde
      (demodulatedClosedLoopRhs 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0 0 0 K
        (qTilde s) (gHat 0 - gHat s) s) s) ∧
    0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (gHat 0) 0 ∧
    (1 / ω₃) * ω₃ * |Real.besselJ 2 1| ≤ (1 / (4 * α)) * ‖gHat 0‖ ∧
    v₀ 1 = -(1 / 2 - (1 / 2) * Real.besselJ 0 1) * (4 * ω₃ * Q₀) -
      (1 / 2) * Real.besselJ 2 1 ∧
    v₀ 2 = -(4 * ω₃ * Q₀) ∧
    (AL v₀) 1 = -2 * Real.besselJ 2 1 * ω₃ * Q₀ := by
  dsimp only
  have hα_pos : 0 < α := by linarith only [hα_ge1]
  have hω₃_pos : 0 < ω₃ := by linarith only [hω₃_8]
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hcos_p : Real.cos (2 * (0 : ℝ) + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) + Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hcos_m : Real.cos (2 * (0 : ℝ) - Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, ← sq, hsq2]; norm_num
  have hω₃_sq64 : (64 : ℝ) ≤ ω₃ ^ 2 := by nlinarith only [hω₃_8]
  have hinv_le : 1 / (8 * ω₃ ^ 2) ≤ (1 / 512 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hω₃_sq64]
  have hinv_pos : 0 < 1 / (8 * ω₃ ^ 2) := by positivity
  have hQ₀_ge : (7 / 8 : ℝ) ≤ shortDwellQ₀ ω₃ := by
    rw [shortDwellQ₀]; linarith only [hinv_le]
  have hQ₀_le : shortDwellQ₀ ω₃ ≤ 1 := by
    rw [shortDwellQ₀]; linarith only [hinv_pos]
  have hQ₀_pos : 0 < shortDwellQ₀ ω₃ := by linarith only [hQ₀_ge]
  have hg₀_eq := shortDwell_g₀_eq hω₃_pos
  have hg₀_norm : ‖shortDwellG₀ ω₃‖ = 4 * ω₃ * shortDwellQ₀ ω₃ := by
    have heq : shortDwellG₀ ω₃ = EuclideanSpace.single 1 (4 * ω₃ * shortDwellQ₀ ω₃) := by
      ext i; fin_cases i <;> simp [hg₀_eq]
    rw [heq, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hqTilde0 : shortDwellQTilde ω₃ 0 = 0 := by simp [shortDwellQTilde]
  have hgHat0 : shortDwellGHat ω₃ 0 = shortDwellG₀ ω₃ := by
    rw [shortDwellGHat, hqTilde0, shortDwellG₀]
  have hAL_two : ∀ x : EuclideanSpace ℝ (Fin 3),
      Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) x 2 = 0 :=
    avgStateMatrix_mulVec_two (1 / ω₃) 1 ω₃ 0
  have hAL_sq :
      Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0)
        (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) = 0 :=
    avgStateMatrix_mulVec_of_two_zero (1 / ω₃) 1 ω₃ 0 (hAL_two (shortDwellV₀ ω₃))
  have hqTilde_deriv : ∀ s : ℝ, HasDerivAt (shortDwellQTilde ω₃)
      (demodulatedClosedLoopRhs 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0 0 0
        (Matrix.of ![![1, 1, 0], ![-1, 1, 2]])
        (shortDwellQTilde ω₃ s) (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ s) s) s := by
    intro s
    let AL := Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0)
    let BL := Matrix.toEuclideanLin (avgInputMatrix 1 0)
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • shortDwellV₀ ω₃) ((1 : ℝ) • shortDwellV₀ ω₃) s :=
      (hasDerivAt_id s).smul_const (shortDwellV₀ ω₃)
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * τ ^ 2) • AL (shortDwellV₀ ω₃))
        (((1 / 2 : ℝ) * (2 * s ^ 1)) • AL (shortDwellV₀ ω₃)) s :=
      ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).smul_const (AL (shortDwellV₀ ω₃))
    refine (h1.add h2).congr_deriv (Eq.symm ?_)
    rw [demodulatedClosedLoopRhs_apply]
    simp only [Pi.zero_apply, add_zero]
    have hctrl : -(Matrix.toEuclideanLin K (shortDwellGHat ω₃ s)) -
        Matrix.toEuclideanLin K (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ s) =
        -(Matrix.toEuclideanLin K (shortDwellG₀ ω₃)) := by
      rw [hgHat0, map_sub]
      abel
    have hAL_val : AL (shortDwellQTilde ω₃ s) = s • AL (shortDwellV₀ ω₃) := by
      change AL (s • shortDwellV₀ ω₃ + ((1 / 2 : ℝ) * s ^ 2) • AL (shortDwellV₀ ω₃)) = _
      rw [map_add, map_smul, map_smul, hAL_sq, smul_zero, add_zero]
    change AL (shortDwellQTilde ω₃ s) +
        BL (-(Matrix.toEuclideanLin K (shortDwellGHat ω₃ s)) -
          Matrix.toEuclideanLin K (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ s)) +
        avgDisturbance (1 / ω₃) 1 ω₃ 0 =
      (1 : ℝ) • shortDwellV₀ ω₃ + ((1 / 2 : ℝ) * (2 * s ^ 1)) • AL (shortDwellV₀ ω₃)
    rw [hctrl, hAL_val, one_smul, show (1 / 2 : ℝ) * (2 * s ^ 1) = s by ring, add_assoc]
    have hv₀_def : shortDwellV₀ ω₃ =
        BL (-(Matrix.toEuclideanLin K (shortDwellG₀ ω₃))) +
          avgDisturbance (1 / ω₃) 1 ω₃ 0 := rfl
    rw [← hv₀_def]
    abel
  have hbias_eq : (1 / ω₃) * ω₃ * |Real.besselJ 2 1| = Real.besselJ 2 1 := by
    rw [one_div_mul_cancel hω₃_pos.ne', one_mul, abs_of_pos hJ2_pos]
  have houter0 :
      (1 / ω₃) * ω₃ * |Real.besselJ 2 1| ≤ (1 / (4 * α)) * ‖shortDwellGHat ω₃ 0‖ := by
    rw [hbias_eq, hgHat0, hg₀_norm]
    have hmul : (1 / (4 * α)) * (4 * ω₃ * shortDwellQ₀ ω₃) = (ω₃ / α) * shortDwellQ₀ ω₃ := by
      field_simp [hα_pos.ne']
    have hratio : 2 ≤ ω₃ / α := (le_div_iff₀ hα_pos).mpr hω₃_2α
    have h74 : (7 / 4 : ℝ) ≤ (ω₃ / α) * shortDwellQ₀ ω₃ := by
      nlinarith only [hratio, hQ₀_ge]
    have hJ2_le : Real.besselJ 2 1 ≤ 1 := by
      simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 2 1)).2
    linarith only [hmul, h74, hJ2_le]
  have htrig0 : 0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (shortDwellGHat ω₃ 0) 0 := by
    rw [triggerFunctional_apply, norm_zero, zero_add]
    have hmul : α * ((1 / ω₃) * ω₃ * |Real.besselJ 2 1|) ≤
        α * ((1 / (4 * α)) * ‖shortDwellGHat ω₃ 0‖) :=
      mul_le_mul_of_nonneg_left houter0 hα_pos.le
    have hαeq : α * ((1 / (4 * α)) * ‖shortDwellGHat ω₃ 0‖) =
        (1 / 4 : ℝ) * ‖shortDwellGHat ω₃ 0‖ := by
      field_simp [hα_pos.ne']
    have hnorm_pos : 0 < ‖shortDwellGHat ω₃ 0‖ := by
      rw [hgHat0, hg₀_norm]; positivity
    linarith only [hmul, hαeq, hnorm_pos]
  have hv₀1_eq : shortDwellV₀ ω₃ 1 =
      -(1 / 2 - (1 / 2) * Real.besselJ 0 1) * (4 * ω₃ * shortDwellQ₀ ω₃) -
        (1 / 2) * Real.besselJ 2 1 := by
    simp only [shortDwellV₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply, avgInputMatrix_apply,
      avgDisturbance_apply_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, hcos_p, hcos_m, hg₀_eq]
    field_simp [hω₃_pos.ne']
    ring_nf
    rw [hsq2]
    ring
  have hv₀2_eq : shortDwellV₀ ω₃ 2 = -(4 * ω₃ * shortDwellQ₀ ω₃) := by
    simp only [shortDwellV₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply, avgInputMatrix_apply,
      avgDisturbance_apply_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, hg₀_eq]
    ring
  have hALv₀1_eq : (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 1 =
      -2 * Real.besselJ 2 1 * ω₃ * shortDwellQ₀ ω₃ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      avgStateMatrix_apply, hcos_m, hv₀2_eq, zero_mul, zero_add]
    have hcancel : (1 / ω₃) * ω₃ = 1 := one_div_mul_cancel hω₃_pos.ne'
    calc (Real.sqrt 2 / 2) * (1 / ω₃) * ω₃ * (Real.sqrt 2 / 2) * Real.besselJ 2 1 *
          -(4 * ω₃ * shortDwellQ₀ ω₃)
        = ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) * ((1 / ω₃) * ω₃) *
            Real.besselJ 2 1 * -(4 * ω₃ * shortDwellQ₀ ω₃) := by ring
      _ = (1 / 2) * 1 * Real.besselJ 2 1 * -(4 * ω₃ * shortDwellQ₀ ω₃) := by rw [hsqrt, hcancel]
      _ = -2 * Real.besselJ 2 1 * ω₃ * shortDwellQ₀ ω₃ := by ring
  exact ⟨hQ₀_ge, hQ₀_le, hqTilde0, hqTilde_deriv, htrig0, houter0, hv₀1_eq, hv₀2_eq, hALv₀1_eq⟩

private lemma shortDwell_end_trigger {α ω₃ : ℝ} (hα_ge1 : 1 ≤ α) (hω₃_8 : 8 ≤ ω₃)
    (hQ₀_ge : (7 / 8 : ℝ) ≤ shortDwellQ₀ ω₃)
    (hv₀1_eq : shortDwellV₀ ω₃ 1 =
      -(1 / 2 - (1 / 2) * Real.besselJ 0 1) * (4 * ω₃ * shortDwellQ₀ ω₃) -
        (1 / 2) * Real.besselJ 2 1)
    (hv₀2_eq : shortDwellV₀ ω₃ 2 = -(4 * ω₃ * shortDwellQ₀ ω₃))
    (hALv₀1_eq : (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 1 =
      -2 * Real.besselJ 2 1 * ω₃ * shortDwellQ₀ ω₃) :
    triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (shortDwellGHat ω₃ (Real.pi / (2 * ω₃)))
      (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ (Real.pi / (2 * ω₃))) < 0 ∧
    sInf {s : ℝ | 0 < s ∧
      triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (shortDwellGHat ω₃ s)
        (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ s) < 0} ≤ Real.pi / (2 * ω₃) := by
  have hα_pos : 0 < α := by linarith only [hα_ge1]
  have hω₃_pos : 0 < ω₃ := by linarith only [hω₃_8]
  have hQ₀_pos : 0 < shortDwellQ₀ ω₃ := by linarith only [hQ₀_ge]
  have hJ0_pos : 0 < Real.besselJ 0 1 := besselJ_zero_one_pos
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hJ0_le : Real.besselJ 0 1 ≤ 1 := by
    simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 0 1)).2
  have hJ2_le : Real.besselJ 2 1 ≤ 1 := by
    simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 2 1)).2
  have hω₃_sq64 : (64 : ℝ) ≤ ω₃ ^ 2 := by nlinarith only [hω₃_8]
  have hinv_le : 1 / (8 * ω₃ ^ 2) ≤ (1 / 512 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hω₃_sq64]
  let tEnd : ℝ := Real.pi / (2 * ω₃)
  have htEnd_pos : 0 < tEnd := div_pos Real.pi_pos (by positivity)
  have htEnd_le : tEnd ≤ 2 / ω₃ := by
    dsimp [tEnd]
    rw [div_le_div_iff₀ (by positivity) hω₃_pos]
    nlinarith only [Real.pi_le_four, hω₃_pos]
  have hv₀1_bd : shortDwellV₀ ω₃ 1 ≤ 2 * ω₃ + 1 / 2 := by
    have hb1_nn : 0 ≤ 1 / 2 - (1 / 2) * Real.besselJ 0 1 := by linarith only [hJ0_le]
    have hb1_le : 1 / 2 - (1 / 2) * Real.besselJ 0 1 ≤ 1 / 2 := by linarith only [hJ0_pos]
    have hterm1_nn : 0 ≤ (1 / 2 - (1 / 2) * Real.besselJ 0 1) * (4 * ω₃ * shortDwellQ₀ ω₃) := by
      positivity
    rw [hv₀1_eq]
    linarith only [hterm1_nn, hJ2_pos, hω₃_pos]
  have hALv₀1_bd :
      (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 1 ≤ 2 * ω₃ := by
    have h2 : 0 ≤ 2 * Real.besselJ 2 1 * ω₃ * shortDwellQ₀ ω₃ := by positivity
    rw [hALv₀1_eq]
    linarith only [h2, hω₃_pos]
  have hq1_le_5 : shortDwellQTilde ω₃ tEnd 1 ≤ 5 := by
    have hq1_eq : shortDwellQTilde ω₃ tEnd 1 =
        tEnd * shortDwellV₀ ω₃ 1 +
          (1 / 2 : ℝ) * tEnd ^ 2 *
            (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 1 := by
      rw [shortDwellQTilde]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : tEnd * shortDwellV₀ ω₃ 1 ≤ (2 / ω₃) * (2 * ω₃ + 1 / 2) :=
      (mul_le_mul_of_nonneg_left hv₀1_bd htEnd_pos.le).trans
        (mul_le_mul_of_nonneg_right htEnd_le (by positivity))
    have h1' : (2 / ω₃) * (2 * ω₃ + 1 / 2) = 4 + 1 / ω₃ := by
      field_simp [hω₃_pos.ne']
      ring
    have hsq_le : tEnd ^ 2 ≤ (2 / ω₃) ^ 2 := pow_le_pow_left₀ htEnd_pos.le htEnd_le 2
    have h2 : (1 / 2 : ℝ) * tEnd ^ 2 *
          (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 1 ≤
        (1 / 2 : ℝ) * (2 / ω₃) ^ 2 * (2 * ω₃) :=
      (mul_le_mul_of_nonneg_left hALv₀1_bd (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
          (by positivity))
    have h2' : (1 / 2 : ℝ) * (2 / ω₃) ^ 2 * (2 * ω₃) = 4 / ω₃ := by
      field_simp [hω₃_pos.ne']
      ring
    have hinv8 : 1 / ω₃ ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hω₃_8
    have h48 : 4 / ω₃ ≤ 4 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hω₃_8
    linarith only [hq1_eq, h1, h1', h2, h2', hinv8, h48]
  have hq2_eq : shortDwellQTilde ω₃ tEnd 2 = -2 * Real.pi * shortDwellQ₀ ω₃ := by
    have hq2 : shortDwellQTilde ω₃ tEnd 2 =
        tEnd * shortDwellV₀ ω₃ 2 +
          (1 / 2 : ℝ) * tEnd ^ 2 *
            (Matrix.toEuclideanLin (avgStateMatrix (1 / ω₃) 1 ω₃ 0) (shortDwellV₀ ω₃)) 2 := by
      rw [shortDwellQTilde]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hq2, avgStateMatrix_mulVec_two, mul_zero, add_zero, hv₀2_eq]
    dsimp [tEnd]
    field_simp [hω₃_pos.ne']
    ring
  set Q_lin : ℝ :=
    linearizedSignalField 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ tEnd
      (shortDwellQTilde ω₃ tEnd)
  have ha1 : 2 * (2 * ω₃) * tEnd = 2 * Real.pi := by dsimp [tEnd]; field_simp [hω₃_pos.ne']
  have ha2 : 2 * ω₃ * tEnd = Real.pi := by dsimp [tEnd]; field_simp [hω₃_pos.ne']
  have ha3 : ω₃ * tEnd = Real.pi / 2 := by dsimp [tEnd]; field_simp [hω₃_pos.ne']
  have hQ_lin_eq :
      Q_lin = 7 / 8 - 1 / (8 * ω₃ ^ 2) - shortDwellQTilde ω₃ tEnd 1 / (2 * ω₃) +
        Real.pi * shortDwellQ₀ ω₃ := by
    simp only [Q_lin, linearizedSignalField_apply, ha1, ha2, ha3, Real.cos_two_pi,
      Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two, hq2_eq, mul_zero, zero_mul]
    field_simp [hω₃_pos.ne']
    ring
  have hQ_lin_ge2 : 2 ≤ Q_lin := by
    have hdiv_le : shortDwellQTilde ω₃ tEnd 1 / (2 * ω₃) ≤ 5 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hq1_le_5, hω₃_8]
    have hpi_Q₀ : 3 * (7 / 8 : ℝ) ≤ Real.pi * shortDwellQ₀ ω₃ :=
      mul_le_mul Real.pi_gt_three.le hQ₀_ge (by norm_num) (by positivity)
    rw [hQ_lin_eq]
    linarith only [hinv_le, hdiv_le, hpi_Q₀]
  have hQ_lin_pos : 0 < Q_lin := by linarith only [hQ_lin_ge2]
  have hg₀_eq := shortDwell_g₀_eq hω₃_pos
  have hgHat0 : shortDwellGHat ω₃ 0 = shortDwellG₀ ω₃ := by
    have hq0 : shortDwellQTilde ω₃ 0 = 0 := by simp [shortDwellQTilde]
    rw [shortDwellGHat, hq0, shortDwellG₀]
  have hgHat_end :
      shortDwellGHat ω₃ tEnd = WithLp.toLp 2 ![0, -4 * ω₃ * Q_lin, -4 * Q_lin] := by
    have hgHat_end' : shortDwellGHat ω₃ tEnd =
        Q_lin • demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ tEnd := rfl
    have h0 : (Q_lin • demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ tEnd) 0 =
        0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_zero, ha2, Real.sin_pi,
        mul_zero]
    have h1 : (Q_lin • demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ tEnd) 1 =
        -4 * ω₃ * Q_lin := by
      simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_one, ha2, Real.cos_pi]
      field_simp [hω₃_pos.ne']
    have h2 : (Q_lin • demodulationVector (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ tEnd) 2 =
        -4 * Q_lin := by
      simp only [PiLp.smul_apply, smul_eq_mul, demodulationVector_apply_two, ha3,
        Real.sin_pi_div_two]
      ring
    rw [hgHat_end']
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hgHat_end_norm : ‖shortDwellGHat ω₃ tEnd‖ ≤ 8 * ω₃ * Q_lin := by
    have hsq : ‖shortDwellGHat ω₃ tEnd‖ ^ 2 ≤ (8 * ω₃ * Q_lin) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hgHat_end]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hωsq : 1 ≤ ω₃ ^ 2 := by nlinarith only [hω₃_8]
      have hQsq : 0 ≤ Q_lin ^ 2 := sq_nonneg Q_lin
      nlinarith only [hωsq, hQsq]
    exact le_of_sq_le_sq hsq (by positivity)
  have herr_ge : 4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin) ≤
      ‖shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd‖ := by
    have hdiff1 : (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd) 1 =
        4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin) := by
      rw [PiLp.sub_apply, hgHat0, hg₀_eq, hgHat_end]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    have hnonneg : 0 ≤ 4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin) := by positivity
    calc 4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin)
        = |4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin)| := (abs_of_nonneg hnonneg).symm
      _ = ‖(shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd) 1‖ := by rw [hdiff1, Real.norm_eq_abs]
      _ ≤ ‖shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd‖ := PiLp.norm_apply_le _ 1
  have hbias_eq : (1 / ω₃) * ω₃ * |Real.besselJ 2 1| = Real.besselJ 2 1 := by
    rw [one_div_mul_cancel hω₃_pos.ne', one_mul, abs_of_pos hJ2_pos]
  have htrig_end : triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (shortDwellGHat ω₃ tEnd)
      (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd) < 0 := by
    rw [triggerFunctional_apply, hbias_eq]
    have hα_err : 4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin) ≤
        α * ‖shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd‖ := by
      calc 4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin)
          = 1 * (4 * ω₃ * (shortDwellQ₀ ω₃ + Q_lin)) := (one_mul _).symm
        _ ≤ α * ‖shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ tEnd‖ :=
            mul_le_mul hα_ge1 herr_ge (by positivity) hα_pos.le
    have hbias_nn : 0 ≤ α * Real.besselJ 2 1 := by positivity
    have hneg_term : 0 < 4 * ω₃ * shortDwellQ₀ ω₃ := by positivity
    linarith only [hgHat_end_norm, herr_ge, hα_err, hbias_nn, hneg_term]
  have hsInf_le : sInf {s : ℝ | 0 < s ∧
      triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (shortDwellGHat ω₃ s)
        (shortDwellGHat ω₃ 0 - shortDwellGHat ω₃ s) < 0} ≤ tEnd :=
    csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨htEnd_pos, htrig_end⟩
  exact ⟨htrig_end, hsInf_le⟩

private lemma shortDwell_for_omega3 {α : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hα_ge1 : 1 ≤ α)
    (hadm : IsAdmissibleGain 1 1 1 0 α (Matrix.of ![![1, 1, 0], ![-1, 1, 2]]) P 1)
    {ω₃ : ℝ} (hω₃_ge : max 8 (2 * α) ≤ ω₃) :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    IsAdmissibleGain (1 / ω₃) 1 ω₃ 0 α K P 1 ∧
    ∃ qTilde gHat : ℝ → EuclideanSpace ℝ (Fin 3),
      qTilde 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt qTilde
        (demodulatedClosedLoopRhs 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ 0 0 0 0 K
          (qTilde s) (gHat 0 - gHat s) s) s) ∧
      (∀ s : ℝ, gHat s = gradientEstimate 1 (1 / ω₃) (1 / ω₃) 1 (2 * ω₃) (2 * ω₃) ω₃ s
        (qTilde s)) ∧
      0 < triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (gHat 0) 0 ∧
      (1 / ω₃) * ω₃ * |Real.besselJ 2 1| ≤ (1 / (4 * α)) * ‖gHat 0‖ ∧
      triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃
        (gHat (Real.pi / (2 * ω₃))) (gHat 0 - gHat (Real.pi / (2 * ω₃))) < 0 ∧
      sInf {s : ℝ | 0 < s ∧
        triggerFunctional (1 / 2) α (1 / ω₃) 1 ω₃ (gHat s) (gHat 0 - gHat s) < 0} ≤
          Real.pi / (2 * ω₃) := by
  dsimp only
  have hω₃_8 : (8 : ℝ) ≤ ω₃ := (le_max_left 8 (2 * α)).trans hω₃_ge
  have hω₃_2α : 2 * α ≤ ω₃ := (le_max_right 8 (2 * α)).trans hω₃_ge
  have hω₃_pos : 0 < ω₃ := by linarith only [hω₃_8]
  have hadm_ω₃ := shortDwell_admissible hadm hω₃_pos
  obtain ⟨hQ₀_ge, _, hqTilde0, hqTilde_deriv, htrig0, houter0, hv₀1_eq, hv₀2_eq, hALv₀1_eq⟩ :=
    shortDwell_traj_props hα_ge1 hω₃_8 hω₃_2α
  obtain ⟨htrig_end, hsInf_le⟩ :=
    shortDwell_end_trigger hα_ge1 hω₃_8 hQ₀_ge hv₀1_eq hv₀2_eq hALv₀1_eq
  exact ⟨hadm_ω₃, shortDwellQTilde ω₃, shortDwellGHat ω₃, hqTilde0, hqTilde_deriv,
    fun _ ↦ rfl, htrig0, houter0, htrig_end, hsInf_le⟩

/-- **Original-system short-dwell counterexample (`eq:phi_t`–`eq:hatPhi_t`, `L1030`–`L1047`)**:
with `a₃ = 1`, `Q* = 1`, `θ* = 0`, `σ = 1 / 2`, fixed `K = ![![1, 1, 0], ![-1, 1, 2]]`, and fixed
`(α, P)` from `unit_admissible_gain_with_eq_alpha` (`1 ≤ α`, independent of `ω₃`, satisfying both
`IsAdmissibleGain` and printed `eq:alpha`), setting `a₁ = a₂ = 1 / ω₃` for every
`ω₃ ≥ max 8 (2 * α)` preserves `IsAdmissibleGain` unchanged and produces an exact global
closed-loop trajectory `qTilde` of `demodulatedClosedLoopRhs` (with valid zero-mean perturbations
`0, 0, 0`) starting at `q̃(0) = 0` in the outer
regime (`Ξ(gHat 0, 0) > 0` and `a₁ ω₃ |J₂(a₃)| ≤ (1 / (4 α)) ‖gHat 0‖`) that triggers by
`tEnd = π / (2 ω₃)` (`sInf {s > 0 | Ξ(s) < 0} ≤ π / (2 ω₃)`). Consequently, for every fixed
positive threshold `τ_min > 0` (including any `ω₃`-independent positive dwell time `τ*` in `L1045`),
taking `ω₃ ≥ max (max 8 (2 * α)) (2 / τ_min)` yields `sInf {s > 0 | Ξ(s) < 0} < τ_min`. -/
theorem erratum_originalSystem_short_dwell_counterexample :
    let a₃ : ℝ := 1
    let QStar : ℝ := 1
    let thetaStar : ℝ := 0
    let σ : ℝ := 1 / 2
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    ∃ (α : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ),
      1 ≤ α ∧
      IsAdmissibleGain 1 a₃ 1 thetaStar α K P 1 ∧
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (P * (avgStateMatrix 1 a₃ 1 thetaStar - avgInputMatrix a₃ thetaStar * K)))‖ /
        minEigenvalue Matrix.isSymm_one < α ∧
      (∀ ω₃ : ℝ, max 8 (2 * α) ≤ ω₃ →
        let a₁ : ℝ := 1 / ω₃
        let a₂ : ℝ := 1 / ω₃
        let ω₁ : ℝ := 2 * ω₃
        let ω₂ : ℝ := 2 * ω₃
        IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P 1 ∧
        ∃ qTilde gHat : ℝ → EuclideanSpace ℝ (Fin 3),
          qTilde 0 = 0 ∧
          (∀ s : ℝ, HasDerivAt qTilde
            (demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar 0 0 0 K
              (qTilde s) (gHat 0 - gHat s) s) s) ∧
          (∀ s : ℝ, gHat s = gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde s)) ∧
          0 < triggerFunctional σ α a₁ a₃ ω₃ (gHat 0) 0 ∧
          a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ (1 / (4 * α)) * ‖gHat 0‖ ∧
          triggerFunctional σ α a₁ a₃ ω₃
            (gHat (Real.pi / (2 * ω₃))) (gHat 0 - gHat (Real.pi / (2 * ω₃))) < 0 ∧
          sInf {s : ℝ | 0 < s ∧
            triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0} ≤
              Real.pi / (2 * ω₃)) ∧
      (∀ τ_min : ℝ, 0 < τ_min → ∀ ω₃ : ℝ, max (max 8 (2 * α)) (2 / τ_min) ≤ ω₃ →
        let a₁ : ℝ := 1 / ω₃
        let a₂ : ℝ := 1 / ω₃
        let ω₁ : ℝ := 2 * ω₃
        let ω₂ : ℝ := 2 * ω₃
        ∃ qTilde gHat : ℝ → EuclideanSpace ℝ (Fin 3),
          qTilde 0 = 0 ∧
          (∀ s : ℝ, HasDerivAt qTilde
            (demodulatedClosedLoopRhs QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar 0 0 0 K
              (qTilde s) (gHat 0 - gHat s) s) s) ∧
          (∀ s : ℝ, gHat s = gradientEstimate QStar a₁ a₂ a₃ ω₁ ω₂ ω₃ s (qTilde s)) ∧
          0 < triggerFunctional σ α a₁ a₃ ω₃ (gHat 0) 0 ∧
          a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ (1 / (4 * α)) * ‖gHat 0‖ ∧
          sInf {s : ℝ | 0 < s ∧
            triggerFunctional σ α a₁ a₃ ω₃ (gHat s) (gHat 0 - gHat s) < 0} < τ_min) := by
  dsimp only
  obtain ⟨α, P, hα_ge1, hadm, heq_alpha⟩ := unit_admissible_gain_with_eq_alpha
  have hmain : ∀ ω₃ : ℝ, max 8 (2 * α) ≤ ω₃ → _ :=
    fun ω₃ hω₃_ge ↦ shortDwell_for_omega3 hα_ge1 hadm hω₃_ge
  refine ⟨α, P, hα_ge1, hadm, heq_alpha, hmain, fun τ_min hτ ω₃ hω₃_ge ↦ ?_⟩
  have hω₃_main : max 8 (2 * α) ≤ ω₃ := (le_max_left _ _).trans hω₃_ge
  have hω₃_τ : 2 / τ_min ≤ ω₃ := (le_max_right _ _).trans hω₃_ge
  have hω₃_pos : 0 < ω₃ := lt_of_lt_of_le (by norm_num) ((le_max_left 8 (2 * α)).trans hω₃_main)
  obtain ⟨_, qTilde, gHat, hq0, hderiv, hg_eq, htrig0, houter0, _, hsInf_le⟩ :=
    hmain ω₃ hω₃_main
  have hpi_lt : Real.pi / (2 * ω₃) < 2 / ω₃ := by
    rw [div_lt_div_iff₀ (by positivity) hω₃_pos]
    nlinarith [Real.pi_lt_four]
  have h2_le : 2 / ω₃ ≤ τ_min := (div_le_iff₀ hω₃_pos).mpr
    (by have := (div_le_iff₀ hτ).mp hω₃_τ; linarith)
  exact ⟨qTilde, gHat, hq0, hderiv, hg_eq, htrig0, houter0,
    hsInf_le.trans_lt (hpi_lt.trans_le h2_le)⟩

end

end Papers.arxiv_2504_07797
