module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.RungeKuttaExpansion

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Runge-Kutta-Type Solver for the Parabolic Scheme

Formalization of the $O(h^2)$ local error theorem (`lem:rk`, Appendix C) and the Section 4.1
Stratonovich-versus-Itô drift counterexample and repaired bound for `arXiv:2511.08021v1`.

## Main declarations

- `rkParabolaApprox_error_le`: `O(h²)` local error bound for `rkParabolaApprox` (`lem:rk`).
- `sec41ItoApprox`, `sec41RepairedApprox`: printed vs Stratonovich-drift Section 4.1 formulas.
- `errata_sec41_ito_drift_not_order_two`: counterexample showing `sec41ItoApprox` fails `O(h²)`.
- `sec41RepairedApprox_error_le`: `O(h²)` local error bound for `sec41RepairedApprox`.

## Source correspondence

- Section 4.1 (`eq:basic_sde_strato`, lines 930--989): `sec41ItoApprox`,
  `sec41RepairedApprox`, `errata_sec41_ito_drift_not_order_two`, `sec41RepairedApprox_error_le`.
- Appendix C (`app:solvesde`, `eq:odeapp1`, `lem:rk`, `eq:lemrk`, lines 2050--2161):
  `rkParabolaApprox_error_le`.

## Formalization Notes

- Section 4.1 (`z_h`, lines 964--983): the ODE in lines 962--966 uses the Stratonovich drift
  `b̃ = b - (1 / 2) σ' σ`, whereas the explicit scheme formula at lines 970--983 substitutes
  `B₁ = b(z₀ + h^{1/2} S₀ I₃)` instead of `b̃(z₀ + h^{1/2} S₀ I₃)`. When `σ` is non-constant,
  this introduces an `O(h)` error (`errata_sec41_ito_drift_not_order_two`); replacing `b` by
  `stratonovichDrift b σ` restores the `O(h²)` bound (`sec41RepairedApprox_error_le`).
- Appendix C (`eq:odeapp1`, line 2058): prints `b(u)` instead of `b(z(u))`; in the proof of
  `lem:rk` (line 2153), the LHS omits the `1 / 6` factor from `I₅ = I₁³ / 6`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

namespace Papers.arxiv_2511_08021

/-- Local `O(h²)` error bound for the four-stage parabolic Runge-Kutta-type solver (`lem:rk`,
Appendix C). Assuming `b` is `C²` with derivatives bounded by `M`, `σ` is `C³` with derivatives
bounded by `M`, and `P` is continuous, any solution `z` to `ż(u) = h b(z(u)) + √h P(u) σ(z(u))`
with `z(0) = z₀` satisfies `‖z(1) - z_h(1)‖ ≤ C h²` uniformly for `h ∈ (0, 1]`. -/
theorem rkParabolaApprox_error_le {p : ℕ}
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hb : ContDiff ℝ 2 b) (hb_bd : ∀ x, ‖b x‖ ≤ M) (hb'_bd : ∀ x, ‖fderiv ℝ b x‖ ≤ M)
    (hb''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ M)
    (hσ : ContDiff ℝ 3 σ) (hσ_bd : ∀ x, ‖σ x‖ ≤ M) (hσ'_bd : ∀ x, ‖fderiv ℝ σ x‖ ≤ M)
    (hσ''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ σ) x‖ ≤ M)
    (hσ'''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ σ)) x‖ ≤ M)
    {P : ℝ → ℝ} (hP : Continuous P) (z₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ), h ∈ Ioc (0 : ℝ) 1 → ∀ (z : ℝ → EuclideanSpace ℝ (Fin p)),
        z 0 = z₀ →
        (∀ u ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u) →
        ‖z 1 - rkParabolaApprox b σ z₀ P h‖ ≤ C * h ^ 2 := by
  have hP_bd_ex : ∃ C_P : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, |P u| ≤ C_P := by
    obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
      hP.abs.continuousOn
    exact ⟨|P u_max|, fun u hu ↦ hu_max hu⟩
  rcases hP_bd_ex with ⟨C_P, hP_bd⟩
  have hCP_nn : 0 ≤ C_P := (abs_nonneg (P 0)).trans (hP_bd 0 ⟨le_rfl, zero_le_one⟩)
  let D : ℝ := M + M * C_P
  let K_b : ℝ := M ^ 2 + 2 * M ^ 2 * C_P * D
  let K_σ : ℝ := 2 * M ^ 2 * D + C_P * (M ^ 2 + M ^ 2) * M + C_P ^ 2 * (6 * M ^ 3) * D
  have hI1_bd : |rkI1 P| ≤ C_P := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C_P) (f := P) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact hP_bd u ⟨hu.1.le, hu.2⟩
    simpa [rkI1_def] using hi
  have hI4_bd : |rkI4 P| ≤ C_P := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C_P) (f := fun u ↦ u * P u) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1.le]
        exact (mul_le_mul hu.2 (hP_bd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    simpa [rkI4_def] using hi
  have hI2_bd : |rkI2 P| ≤ C_P ^ 2 / 2 := by
    rw [rkI2_eq hP, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hI3_bd : |rkI3 P| ≤ 2 * C_P := by
    rw [rkI3_eq hP]
    calc |rkI1 P - rkI4 P| ≤ |rkI1 P| + |rkI4 P| := abs_sub _ _
      _ ≤ C_P + C_P := add_le_add hI1_bd hI4_bd
      _ = 2 * C_P := by ring
  let C_exp : ℝ := K_b + C_P * K_σ
  let C_B1 : ℝ := M * (2 * C_P * M) ^ 2
  let C_S2 : ℝ := M * ((C_P ^ 2 / 2) * M + C_P * M) ^ 2 + C_P * M * (M * (2 * C_P * M))
  let R₁ : ℝ := C_P * M
  let R₂ : ℝ := 2 * C_P * M
  let C_S3 : ℝ := (C_P / 6) * (
    (M / 2) * R₂ ^ 3 + 2 * ((M / 2) * R₁ ^ 3) +
    C_P * M * (M * R₁ ^ 2) + 3 * C_P ^ 2 * M ^ 3 * R₁)
  refine ⟨C_exp + C_B1 + C_S2 + C_S3, ?_, ?_⟩
  · have hD_nn : 0 ≤ D := by positivity
    have hKb_nn : 0 ≤ K_b := by positivity
    have hKσ_nn : 0 ≤ K_σ := by positivity
    have hR1_nn : 0 ≤ R₁ := by positivity
    have hR2_nn : 0 ≤ R₂ := by positivity
    positivity
  · intro h hh z hz0 hz
    have hh0 : 0 ≤ h := hh.1.le
    have hsqrt0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have h_pow32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := rkMulSqrtEqRpow hh.1
    have h_h32_sqrt : Real.sqrt h * h ^ (3 / 2 : ℝ) = h ^ 2 := by
      rw [← h_pow32]
      calc Real.sqrt h * (h * Real.sqrt h) = h * (Real.sqrt h * Real.sqrt h) := by ring
        _ = h * h := by rw [Real.mul_self_sqrt hh0]
        _ = h ^ 2 := (sq h).symm
    have h_sqrt3 : (Real.sqrt h) ^ 3 = h ^ (3 / 2 : ℝ) := by
      calc (Real.sqrt h) ^ 3 = (Real.sqrt h * Real.sqrt h) * Real.sqrt h := by ring
        _ = h * Real.sqrt h := by rw [Real.mul_self_sqrt hh0]
        _ = h ^ (3 / 2 : ℝ) := h_pow32
    have hz_ftc : z 1 - z₀ =
        h • (∫ u in (0 : ℝ)..1, b (z u)) +
        Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) := by
      have h1 := rkIterFtcFirstOrder (f := id) contDiff_id hb.continuous hσ.continuous hP hz
        ⟨zero_le_one, le_rfl⟩
      rw [hz0] at h1
      simpa using h1
    have hb_exp := rkDriftIntegralExp hM hb hb_bd hb'_bd hb''_bd
      (hσ.of_le (by decide)) hσ_bd hσ'_bd hP hP_bd hh hz0 hz
    have hσ_exp := rkDiffIntegralExp hM (hb.of_le (by decide)) hb_bd hb'_bd
      hσ hσ_bd hσ'_bd hσ''_bd hσ'''_bd hP hP_bd hh hz0 hz
    let S₀ := σ z₀
    let B₁ := b (z₀ + (Real.sqrt h * rkI3 P) • S₀)
    let S₁ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀)
    let S₂ := σ (z₀ + (h * rkI2 P) • S₀ + (h * Real.sqrt h * rkI4 P) • B₁)
    let S₃ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀ + (Real.sqrt h * rkI1 P) • S₁)
    let z_exp := z₀ +
      (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀) +
      ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
        (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀) +
        (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀)
    have h_z_exp_err : ‖z 1 - z_exp‖ ≤ C_exp * h ^ 2 := by
      have hsplit : z 1 - z_exp =
          (h • (∫ u in (0 : ℝ)..1, b (z u)) -
            (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)) +
          (Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) -
            (Real.sqrt h * rkI1 P) • S₀ - (h * rkI2 P) • fderiv ℝ σ z₀ S₀ -
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀) -
            (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀) := by
        have hz1_eq : z 1 = z₀ + h • (∫ u in (0 : ℝ)..1, b (z u)) +
            Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) := by
          rw [add_assoc]; exact eq_add_of_sub_eq' hz_ftc
        rw [hz1_eq]
        dsimp only [z_exp, S₀]
        abel
      rw [hsplit]
      dsimp only [S₀]
      exact ((norm_add_le _ _).trans (add_le_add hb_exp hσ_exp)).trans_eq
        (by dsimp only [C_exp, K_b, K_σ]; ring)
    have h_B1_err :
        ‖h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)‖ ≤
          C_B1 * h ^ 2 := by
      let v₁ := (Real.sqrt h * rkI3 P) • S₀
      have hv1_norm : ‖v₁‖ ≤ (2 * C_P * M) * Real.sqrt h := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt0]
        calc Real.sqrt h * |rkI3 P| * ‖S₀‖
            ≤ Real.sqrt h * (2 * C_P) * M := by gcongr; exact hσ_bd z₀
          _ = (2 * C_P * M) * Real.sqrt h := by ring
      have htaylor := rkNormTaylorOneLe hM (hb.of_le (by decide)) hb''_bd z₀ v₁
      have hsplit : h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀) =
          h • (b (z₀ + v₁) - b z₀ - fderiv ℝ b z₀ v₁) := by
        have hlin : (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀ = h • fderiv ℝ b z₀ v₁ := by
          simp only [v₁, map_smul, smul_smul]
          ring_nf
        rw [hlin, smul_sub, smul_sub]
        dsimp only [B₁, v₁]
        abel
      rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0]
      calc h * ‖b (z₀ + v₁) - b z₀ - fderiv ℝ b z₀ v₁‖
          ≤ h * (M * ‖v₁‖ ^ 2) := mul_le_mul_of_nonneg_left htaylor hh0
        _ ≤ h * (M * ((2 * C_P * M) * Real.sqrt h) ^ 2) := by gcongr
        _ = M * (2 * C_P * M) ^ 2 * (h * (Real.sqrt h * Real.sqrt h)) := by ring
        _ = C_B1 * h ^ 2 := by rw [Real.mul_self_sqrt hh0]; ring
    have h_S2_err :
        ‖(S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
          ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))‖ ≤
          C_S2 * h ^ 2 := by
      let v₂ := (h * rkI2 P) • S₀ + (h * Real.sqrt h * rkI4 P) • B₁
      have hv2_norm : ‖v₂‖ ≤ ((C_P ^ 2 / 2) * M + C_P * M) * h := by
        have h1 : ‖(h * rkI2 P) • S₀‖ ≤ ((C_P ^ 2 / 2) * M) * h := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh0]
          calc h * |rkI2 P| * ‖S₀‖ ≤ h * (C_P ^ 2 / 2) * M := by gcongr; exact hσ_bd z₀
            _ = ((C_P ^ 2 / 2) * M) * h := by ring
        have h2 : ‖(h * Real.sqrt h * rkI4 P) • B₁‖ ≤ (C_P * M) * h := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hh0,
            abs_of_nonneg hsqrt0]
          have hs1 : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh.2
          calc h * Real.sqrt h * |rkI4 P| * ‖B₁‖
              ≤ h * 1 * C_P * M := by gcongr; exact hb_bd _
            _ = (C_P * M) * h := by ring
        exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
      have htaylor := rkNormTaylorOneLe hM (hσ.of_le (by decide)) hσ''_bd z₀ v₂
      have hB1_diff : ‖B₁ - b z₀‖ ≤ (M * (2 * C_P * M)) * Real.sqrt h := by
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ (hb.differentiable (by decide)) w) (fun w _ ↦ hb'_bd w)
          (mem_univ z₀) (mem_univ (z₀ + (Real.sqrt h * rkI3 P) • S₀))
        have hsubv : z₀ + (Real.sqrt h * rkI3 P) • S₀ - z₀ = (Real.sqrt h * rkI3 P) • S₀ := by
          abel
        rw [hsubv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt0] at hmv
        calc ‖B₁ - b z₀‖ ≤ M * (Real.sqrt h * |rkI3 P| * ‖S₀‖) := hmv
          _ ≤ M * (Real.sqrt h * (2 * C_P) * M) := by gcongr; exact hσ_bd z₀
          _ = (M * (2 * C_P * M)) * Real.sqrt h := by ring
      have h_lin_err : ‖fderiv ℝ σ z₀ v₂ - ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
          (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))‖ ≤
          (C_P * M * (M * (2 * C_P * M))) * h ^ 2 := by
        have heq : fderiv ℝ σ z₀ v₂ - ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀)) =
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (B₁ - b z₀) := by
          simp only [v₂, map_add, map_smul, map_sub, smul_sub]
          abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hh0,
          abs_of_nonneg hsqrt0]
        calc h * Real.sqrt h * |rkI4 P| * ‖fderiv ℝ σ z₀ (B₁ - b z₀)‖
            ≤ h * Real.sqrt h * C_P * (‖fderiv ℝ σ z₀‖ * ‖B₁ - b z₀‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ h * Real.sqrt h * C_P * (M * ((M * (2 * C_P * M)) * Real.sqrt h)) := by
              gcongr; exact hσ'_bd z₀
          _ = (C_P * M * (M * (2 * C_P * M))) * (h * (Real.sqrt h * Real.sqrt h)) := by ring
          _ = (C_P * M * (M * (2 * C_P * M))) * h ^ 2 := by
              rw [Real.mul_self_sqrt hh0]; ring
      have hsplit : (S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
          ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀)) =
          (σ (z₀ + v₂) - σ z₀ - fderiv ℝ σ z₀ v₂) +
          (fderiv ℝ σ z₀ v₂ - ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
            (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))) := by
        have h00 : S₀ - (1 - Real.sqrt h * rkI1 P) • S₀ = (Real.sqrt h * rkI1 P) • S₀ := by
          rw [sub_smul, one_smul]
          abel
        have h_eq : (S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
            (Real.sqrt h * rkI1 P) • S₀ = S₂ - S₀ := by
          rw [← h00]
          abel
        calc (S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
              ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))
            = (S₂ - (1 - Real.sqrt h * rkI1 P) • S₀ - (Real.sqrt h * rkI1 P) • S₀) -
                ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                  (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀)) := by abel
          _ = (σ (z₀ + v₂) - σ z₀) - ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀)) := by
              rw [h_eq]; dsimp only [S₂, S₀, v₂]; rw [add_assoc]
          _ = (σ (z₀ + v₂) - σ z₀ - fderiv ℝ σ z₀ v₂) +
                (fderiv ℝ σ z₀ v₂ - ((h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                  (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))) := by abel
      rw [hsplit]
      have h_quad : ‖σ (z₀ + v₂) - σ z₀ - fderiv ℝ σ z₀ v₂‖ ≤
          M * ((C_P ^ 2 / 2) * M + C_P * M) ^ 2 * h ^ 2 := by
        calc ‖σ (z₀ + v₂) - σ z₀ - fderiv ℝ σ z₀ v₂‖ ≤ M * ‖v₂‖ ^ 2 := htaylor
          _ ≤ M * (((C_P ^ 2 / 2) * M + C_P * M) * h) ^ 2 := by gcongr
          _ = M * ((C_P ^ 2 / 2) * M + C_P * M) ^ 2 * h ^ 2 := by ring
      exact ((norm_add_le _ _).trans (add_le_add h_quad h_lin_err)).trans_eq
        (by dsimp [C_S2]; ring)
    have h_S3_err :
        ‖(Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) -
          (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀‖ ≤
          C_S3 * h ^ 2 := by
      let α : ℝ := Real.sqrt h * rkI1 P
      have hα_abs : |α| ≤ C_P * Real.sqrt h := by
        rw [abs_mul, abs_of_nonneg hsqrt0]
        calc Real.sqrt h * |rkI1 P| ≤ Real.sqrt h * C_P := mul_le_mul_of_nonneg_left hI1_bd hsqrt0
          _ = C_P * Real.sqrt h := by ring
      let w₁ : EuclideanSpace ℝ (Fin p) := α • S₀
      have hw1_norm : ‖w₁‖ ≤ R₁ * Real.sqrt h := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt0]
        calc Real.sqrt h * |rkI1 P| * ‖S₀‖ ≤ Real.sqrt h * C_P * M := by gcongr; exact hσ_bd z₀
          _ = R₁ * Real.sqrt h := by ring
      have hS1_diff : ‖S₁ - S₀‖ ≤ (M * R₁) * Real.sqrt h := by
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ (hσ.differentiable (by decide)) w) (fun w _ ↦ hσ'_bd w)
          (mem_univ z₀) (mem_univ (z₀ + w₁))
        have hsubv : z₀ + w₁ - z₀ = w₁ := by abel
        rw [hsubv] at hmv
        calc ‖S₁ - S₀‖ ≤ M * ‖w₁‖ := hmv
          _ ≤ M * (R₁ * Real.sqrt h) := mul_le_mul_of_nonneg_left hw1_norm hM
          _ = (M * R₁) * Real.sqrt h := by ring
      let w₂ : EuclideanSpace ℝ (Fin p) := α • (S₀ + S₁)
      have hw2_norm : ‖w₂‖ ≤ R₂ * Real.sqrt h := by
        have hS01 : ‖S₀ + S₁‖ ≤ 2 * M :=
          ((norm_add_le _ _).trans (add_le_add (hσ_bd z₀) (hσ_bd _))).trans_eq (by ring)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt0]
        calc Real.sqrt h * |rkI1 P| * ‖S₀ + S₁‖ ≤ Real.sqrt h * C_P * (2 * M) := by gcongr
          _ = R₂ * Real.sqrt h := by ring
      let σ₁ := fderiv ℝ σ z₀
      let σ₂ := fderiv ℝ (fderiv ℝ σ) z₀
      have hT3 := rkNormTaylorTwoLe hM hσ hσ'''_bd z₀ w₂
      have hT1 := rkNormTaylorTwoLe hM hσ hσ'''_bd z₀ w₁
      have hS1_rem1 : ‖S₁ - S₀ - α • σ₁ S₀‖ ≤ M * R₁ ^ 2 * h := by
        have ht1 := rkNormTaylorOneLe hM (hσ.of_le (by decide)) hσ''_bd z₀ w₁
        have hlin : σ₁ w₁ = α • σ₁ S₀ := map_smul σ₁ α S₀
        rw [← hlin]
        refine ht1.trans ?_
        calc M * ‖w₁‖ ^ 2 ≤ M * (R₁ * Real.sqrt h) ^ 2 := by gcongr
          _ = M * R₁ ^ 2 * (Real.sqrt h * Real.sqrt h) := by ring
          _ = M * R₁ ^ 2 * h := by rw [Real.mul_self_sqrt hh0]
      have h_lin_diff :
          ‖σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀)‖ ≤
            (C_P * M * (M * R₁ ^ 2)) * h ^ (3 / 2 : ℝ) := by
        have hsplit : σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀) =
            α • σ₁ (S₁ - S₀ - α • σ₁ S₀) := by
          have hw2_eq : w₂ = (2 : ℝ) • w₁ + α • (S₁ - S₀) := by
            simp only [w₂, w₁, two_smul, smul_add, smul_sub]
            abel
          rw [hw2_eq, map_add, map_smul, map_smul, map_sub, map_smul, smul_sub,
            show α • σ₁ (α • σ₁ S₀) = α ^ 2 • σ₁ (σ₁ S₀) by rw [map_smul, smul_smul, ← sq]]
          abel
        rw [hsplit, norm_smul, Real.norm_eq_abs]
        calc |α| * ‖σ₁ (S₁ - S₀ - α • σ₁ S₀)‖
            ≤ (C_P * Real.sqrt h) * (‖σ₁‖ * ‖S₁ - S₀ - α • σ₁ S₀‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_P * Real.sqrt h) * (M * (M * R₁ ^ 2 * h)) := by
              gcongr; exact hσ'_bd z₀
          _ = (C_P * M * (M * R₁ ^ 2)) * (h * Real.sqrt h) := by ring
          _ = (C_P * M * (M * R₁ ^ 2)) * h ^ (3 / 2 : ℝ) := by rw [h_pow32]
      have h_quad_diff :
          ‖(1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) -
            α ^ 2 • σ₂ S₀ S₀‖ ≤ (3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by
        let Δ := S₁ - S₀
        have hw2_eq : w₂ = α • ((2 : ℝ) • S₀ + Δ) := by
          simp only [w₂, Δ, two_smul, smul_add, smul_sub]
          abel
        have h_simple :
            (1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) -
              α ^ 2 • σ₂ S₀ S₀ =
              α ^ 2 • (σ₂ S₀ Δ + σ₂ Δ S₀ + (1 / 2 : ℝ) • σ₂ Δ Δ) := by
          have h_bilin_smul : ∀ (c : ℝ) (u v : EuclideanSpace ℝ (Fin p)),
              σ₂ (c • u) (c • v) = c ^ 2 • σ₂ u v := by
            intro c u v
            rw [map_smul σ₂ c u, map_smul, FunLike.coe_smul, Pi.smul_apply,
              smul_smul, ← sq]
          have h1 : σ₂ w₂ w₂ = α ^ 2 • σ₂ ((2 : ℝ) • S₀ + Δ) ((2 : ℝ) • S₀ + Δ) := by
            rw [hw2_eq, h_bilin_smul]
          have h2 : σ₂ w₁ w₁ = α ^ 2 • σ₂ S₀ S₀ := by
            dsimp only [w₁]
            rw [h_bilin_smul]
          have h3 : σ₂ ((2 : ℝ) • S₀ + Δ) ((2 : ℝ) • S₀ + Δ) =
              (4 : ℝ) • σ₂ S₀ S₀ + (2 : ℝ) • σ₂ S₀ Δ + (2 : ℝ) • σ₂ Δ S₀ + σ₂ Δ Δ := by
            rw [map_add σ₂ ((2 : ℝ) • S₀) Δ, map_smul σ₂ 2 S₀]
            rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply]
            rw [map_add (σ₂ S₀), map_add (σ₂ Δ), map_smul (σ₂ S₀), map_smul (σ₂ Δ),
              smul_add, smul_smul]
            norm_num
            abel
          rw [h1, h2, h3]
          have ha : (1 / 2 : ℝ) • α ^ 2 •
              ((4 : ℝ) • σ₂ S₀ S₀ + (2 : ℝ) • σ₂ S₀ Δ + (2 : ℝ) • σ₂ Δ S₀ + σ₂ Δ Δ) =
              α ^ 2 • ((2 : ℝ) • σ₂ S₀ S₀ + σ₂ S₀ Δ + σ₂ Δ S₀ + (1 / 2 : ℝ) • σ₂ Δ Δ) := by
            rw [smul_comm (1 / 2 : ℝ) (α ^ 2)]
            congr 1
            simp only [smul_add, smul_smul]
            norm_num
          have hb : (2 : ℝ) • ((1 / 2 : ℝ) • (α ^ 2 • σ₂ S₀ S₀)) = α ^ 2 • σ₂ S₀ S₀ := by
            rw [smul_smul]; norm_num
          rw [ha, hb]
          simp only [smul_add, two_smul]
          abel
        rw [h_simple, norm_smul, Real.norm_eq_abs, abs_sq]
        have hΔ : ‖Δ‖ ≤ (M * R₁) * Real.sqrt h := hS1_diff
        have hΔ_bd : ‖Δ‖ ≤ 2 * M :=
          ((norm_sub_le _ _).trans (add_le_add (hσ_bd _) (hσ_bd z₀))).trans_eq (by ring)
        have h_t1 : ‖σ₂ S₀ Δ‖ ≤ (M ^ 3 * R₁) * Real.sqrt h := by
          calc ‖σ₂ S₀ Δ‖ ≤ ‖σ₂ S₀‖ * ‖Δ‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖σ₂‖ * ‖S₀‖) * ‖Δ‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M * M) * ((M * R₁) * Real.sqrt h) := by
                gcongr
                · exact hσ''_bd z₀
                · exact hσ_bd z₀
            _ = (M ^ 3 * R₁) * Real.sqrt h := by ring
        have h_t2 : ‖σ₂ Δ S₀‖ ≤ (M ^ 3 * R₁) * Real.sqrt h := by
          calc ‖σ₂ Δ S₀‖ ≤ ‖σ₂ Δ‖ * ‖S₀‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖σ₂‖ * ‖Δ‖) * ‖S₀‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M * ((M * R₁) * Real.sqrt h)) * M := by
                gcongr
                · exact hσ''_bd z₀
                · exact hσ_bd z₀
            _ = (M ^ 3 * R₁) * Real.sqrt h := by ring
        have h_t3 : ‖(1 / 2 : ℝ) • σ₂ Δ Δ‖ ≤ (M ^ 3 * R₁) * Real.sqrt h := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          calc (1 / 2 : ℝ) * ‖σ₂ Δ Δ‖
              ≤ (1 / 2 : ℝ) * (‖σ₂ Δ‖ * ‖Δ‖) := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / 2 : ℝ) * ((‖σ₂‖ * ‖Δ‖) * ‖Δ‖) := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / 2 : ℝ) * ((M * (2 * M)) * ((M * R₁) * Real.sqrt h)) := by
                gcongr; exact hσ''_bd z₀
            _ = (M ^ 3 * R₁) * Real.sqrt h := by ring
        have hα2 : α ^ 2 ≤ C_P ^ 2 * h := by
          rw [← sq_abs α]
          calc |α| ^ 2 ≤ (C_P * Real.sqrt h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα_abs 2
            _ = C_P ^ 2 * (Real.sqrt h * Real.sqrt h) := by ring
            _ = C_P ^ 2 * h := by rw [Real.mul_self_sqrt hh0]
        have hsum3 : ‖σ₂ S₀ Δ + σ₂ Δ S₀ + (1 / 2 : ℝ) • σ₂ Δ Δ‖ ≤
            (3 * M ^ 3 * R₁) * Real.sqrt h := by
          calc ‖σ₂ S₀ Δ + σ₂ Δ S₀ + (1 / 2 : ℝ) • σ₂ Δ Δ‖
              ≤ ‖σ₂ S₀ Δ + σ₂ Δ S₀‖ + ‖(1 / 2 : ℝ) • σ₂ Δ Δ‖ := norm_add_le _ _
            _ ≤ ‖σ₂ S₀ Δ‖ + ‖σ₂ Δ S₀‖ + ‖(1 / 2 : ℝ) • σ₂ Δ Δ‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ (M ^ 3 * R₁) * Real.sqrt h + (M ^ 3 * R₁) * Real.sqrt h +
                (M ^ 3 * R₁) * Real.sqrt h := by gcongr
            _ = (3 * M ^ 3 * R₁) * Real.sqrt h := by ring
        calc α ^ 2 * ‖σ₂ S₀ Δ + σ₂ Δ S₀ + (1 / 2 : ℝ) • σ₂ Δ Δ‖
            ≤ (C_P ^ 2 * h) * ((3 * M ^ 3 * R₁) * Real.sqrt h) :=
              mul_le_mul hα2 hsum3 (norm_nonneg _) (by positivity)
          _ = (3 * C_P ^ 2 * M ^ 3 * R₁) * (h * Real.sqrt h) := by ring
          _ = (3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by rw [h_pow32]
      have h_inner_diff :
          ‖(S₃ - (2 : ℝ) • S₁ + S₀) - α ^ 2 • rkOp2 σ σ z₀‖ ≤
            ((M / 2) * R₂ ^ 3 + 2 * ((M / 2) * R₁ ^ 3) +
              C_P * M * (M * R₁ ^ 2) + 3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by
        have hsplit : (S₃ - (2 : ℝ) • S₁ + S₀) - α ^ 2 • rkOp2 σ σ z₀ =
            (σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂) -
            (2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁) +
            (σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀)) +
            ((1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) - α ^ 2 • σ₂ S₀ S₀) := by
          have h_op2 : rkOp2 σ σ z₀ = σ₂ S₀ S₀ + σ₁ (σ₁ S₀) := rkOp2_apply σ σ z₀
          have hS3_eq : S₃ = σ (z₀ + w₂) := by
            dsimp only [S₃, w₂, S₁, S₀, α]
            rw [smul_add, add_assoc]
          have hS1_eq : S₁ = σ (z₀ + w₁) := rfl
          rw [hS3_eq, hS1_eq, h_op2]
          dsimp only [S₀]
          have h_sm1 : α ^ 2 • ((σ₂ (σ z₀)) (σ z₀) + σ₁ (σ₁ (σ z₀))) =
              α ^ 2 • (σ₂ (σ z₀)) (σ z₀) + α ^ 2 • σ₁ (σ₁ (σ z₀)) := smul_add _ _ _
          have h_sm2 : (2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • (σ₂ w₁) w₁) =
              (2 : ℝ) • σ (z₀ + w₁) - (2 : ℝ) • σ z₀ - (2 : ℝ) • σ₁ w₁ -
                (2 : ℝ) • ((1 / 2 : ℝ) • (σ₂ w₁) w₁) := by
            simp only [smul_sub]
          have h_2s : (2 : ℝ) • σ z₀ - σ z₀ = σ z₀ := by rw [two_smul]; abel
          rw [h_sm1, h_sm2]
          calc σ (z₀ + w₂) - (2 : ℝ) • σ (z₀ + w₁) + σ z₀ -
                (α ^ 2 • (σ₂ (σ z₀)) (σ z₀) + α ^ 2 • σ₁ (σ₁ (σ z₀)))
              = σ (z₀ + w₂) - (2 : ℝ) • σ (z₀ + w₁) + ((2 : ℝ) • σ z₀ - σ z₀) -
                  (α ^ 2 • (σ₂ (σ z₀)) (σ z₀) + α ^ 2 • σ₁ (σ₁ (σ z₀))) := by rw [h_2s]
            _ = _ := by abel
        rw [hsplit]
        have hT3' : ‖σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂‖ ≤
            ((M / 2) * R₂ ^ 3) * h ^ (3 / 2 : ℝ) := by
          refine hT3.trans ?_
          calc (M / 2) * ‖w₂‖ ^ 3 ≤ (M / 2) * (R₂ * Real.sqrt h) ^ 3 := by gcongr
            _ = (M / 2) * R₂ ^ 3 * (Real.sqrt h) ^ 3 := by ring
            _ = ((M / 2) * R₂ ^ 3) * h ^ (3 / 2 : ℝ) := by rw [h_sqrt3]
        have hT1' : ‖(2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁)‖ ≤
            (2 * ((M / 2) * R₁ ^ 3)) * h ^ (3 / 2 : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : ‖σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁‖ ≤
              ((M / 2) * R₁ ^ 3) * h ^ (3 / 2 : ℝ) := by
            refine hT1.trans ?_
            calc (M / 2) * ‖w₁‖ ^ 3 ≤ (M / 2) * (R₁ * Real.sqrt h) ^ 3 := by gcongr
              _ = (M / 2) * R₁ ^ 3 * (Real.sqrt h) ^ 3 := by ring
              _ = ((M / 2) * R₁ ^ 3) * h ^ (3 / 2 : ℝ) := by rw [h_sqrt3]
          linarith
        calc ‖(σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂) -
                (2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁) +
                (σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀)) +
                ((1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) - α ^ 2 • σ₂ S₀ S₀)‖
            ≤ ‖(σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂) -
                (2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁) +
                (σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀))‖ +
                ‖(1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) - α ^ 2 • σ₂ S₀ S₀‖ :=
              norm_add_le _ _
          _ ≤ (‖(σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂) -
                (2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁)‖ +
                ‖σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀)‖) +
                ‖(1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) - α ^ 2 • σ₂ S₀ S₀‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖σ (z₀ + w₂) - σ z₀ - σ₁ w₂ - (1 / 2 : ℝ) • σ₂ w₂ w₂‖ +
                ‖(2 : ℝ) • (σ (z₀ + w₁) - σ z₀ - σ₁ w₁ - (1 / 2 : ℝ) • σ₂ w₁ w₁)‖) +
                ‖σ₁ w₂ - (2 : ℝ) • σ₁ w₁ - α ^ 2 • σ₁ (σ₁ S₀)‖) +
                ‖(1 / 2 : ℝ) • σ₂ w₂ w₂ - (2 : ℝ) • ((1 / 2 : ℝ) • σ₂ w₁ w₁) - α ^ 2 • σ₂ S₀ S₀‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ ≤ ((((M / 2) * R₂ ^ 3) * h ^ (3 / 2 : ℝ) +
                (2 * ((M / 2) * R₁ ^ 3)) * h ^ (3 / 2 : ℝ)) +
                (C_P * M * (M * R₁ ^ 2)) * h ^ (3 / 2 : ℝ)) +
                (3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by gcongr
          _ = ((M / 2) * R₂ ^ 3 + 2 * ((M / 2) * R₁ ^ 3) +
                C_P * M * (M * R₁ ^ 2) + 3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by ring
      have h_coeff_eq :
          (Real.sqrt h * rkI1 P / 6) • (α ^ 2 • rkOp2 σ σ z₀) =
            (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀ := by
        rw [smul_smul, rkI5_eq hP]
        congr 1
        dsimp only [α]
        calc (Real.sqrt h * rkI1 P / 6) * (Real.sqrt h * rkI1 P) ^ 2
            = (Real.sqrt h * Real.sqrt h) * Real.sqrt h * ((rkI1 P) ^ 3 / 6) := by ring
          _ = h * Real.sqrt h * ((rkI1 P) ^ 3 / 6) := by rw [Real.mul_self_sqrt hh0]
      rw [← h_coeff_eq, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have h_pre_abs : |Real.sqrt h * rkI1 P / 6| ≤ (C_P / 6) * Real.sqrt h := by
        rw [abs_div, abs_mul, abs_of_nonneg hsqrt0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        calc Real.sqrt h * |rkI1 P| / 6 ≤ Real.sqrt h * C_P / 6 := by gcongr
          _ = (C_P / 6) * Real.sqrt h := by ring
      have h_rhs_nn : 0 ≤ ((M / 2) * R₂ ^ 3 + 2 * ((M / 2) * R₁ ^ 3) +
          C_P * M * (M * R₁ ^ 2) + 3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ) := by
        have h1 : 0 ≤ R₁ := by positivity
        have h2 : 0 ≤ R₂ := by positivity
        have h3 : 0 ≤ h ^ (3 / 2 : ℝ) := by positivity
        positivity
      calc |Real.sqrt h * rkI1 P / 6| * ‖(S₃ - (2 : ℝ) • S₁ + S₀) - α ^ 2 • rkOp2 σ σ z₀‖
          ≤ ((C_P / 6) * Real.sqrt h) *
              (((M / 2) * R₂ ^ 3 + 2 * ((M / 2) * R₁ ^ 3) +
                C_P * M * (M * R₁ ^ 2) + 3 * C_P ^ 2 * M ^ 3 * R₁) * h ^ (3 / 2 : ℝ)) :=
            mul_le_mul h_pre_abs h_inner_diff (norm_nonneg _) (by positivity)
        _ = C_S3 * (Real.sqrt h * h ^ (3 / 2 : ℝ)) := by dsimp only [C_S3]; ring
        _ = C_S3 * h ^ 2 := by rw [h_h32_sqrt]
    have h_rk_eq : rkParabolaApprox b σ z₀ P h =
        z₀ + h • B₁ + (S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) +
          (Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) := by
      rw [rkParabolaApprox_def]
      dsimp only
      abel
    have h_exp_split : z_exp - rkParabolaApprox b σ z₀ P h =
        -((h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)) +
          ((S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
            ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
              (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))) +
          ((Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) -
            (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀)) := by
      rw [h_rk_eq]
      dsimp only [z_exp]
      abel
    have h_rk_err : ‖z_exp - rkParabolaApprox b σ z₀ P h‖ ≤ (C_B1 + C_S2 + C_S3) * h ^ 2 := by
      rw [h_exp_split, norm_neg]
      calc ‖(h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)) +
              ((S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
                ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                  (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))) +
              ((Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) -
                (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀)‖
          ≤ ‖(h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)) +
              ((S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
                ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                  (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀)))‖ +
              ‖(Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) -
                (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀‖ := norm_add_le _ _
        _ ≤ (‖h • B₁ - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • fderiv ℝ b z₀ S₀)‖ +
              ‖(S₂ - (1 - Real.sqrt h * rkI1 P) • S₀) -
                ((Real.sqrt h * rkI1 P) • S₀ + (h * rkI2 P) • fderiv ℝ σ z₀ S₀ +
                  (h * Real.sqrt h * rkI4 P) • fderiv ℝ σ z₀ (b z₀))‖) +
              ‖(Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) -
                (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (C_B1 * h ^ 2 + C_S2 * h ^ 2) + C_S3 * h ^ 2 := by gcongr
        _ = (C_B1 + C_S2 + C_S3) * h ^ 2 := by ring
    calc ‖z 1 - rkParabolaApprox b σ z₀ P h‖
        = ‖(z 1 - z_exp) + (z_exp - rkParabolaApprox b σ z₀ P h)‖ := by congr 1; abel
      _ ≤ ‖z 1 - z_exp‖ + ‖z_exp - rkParabolaApprox b σ z₀ P h‖ := norm_add_le _ _
      _ ≤ C_exp * h ^ 2 + (C_B1 + C_S2 + C_S3) * h ^ 2 := add_le_add h_z_exp_err h_rk_err
      _ = (C_exp + C_B1 + C_S2 + C_S3) * h ^ 2 := by ring

section Section41

/-- Section 4.1 printed scheme `z_h(1; z₀, A, B)` (lines 970–983), which uses the Itô drift `b`
instead of the Stratonovich drift `stratonovichDrift b σ`. -/
noncomputable def sec41ItoApprox {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (A B h : ℝ) : EuclideanSpace ℝ (Fin p) :=
  rkParabolaApprox b σ z₀ (parabDrive A B) h

/-- Definitional expansion of `sec41ItoApprox`. -/
theorem sec41ItoApprox_def {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (A B h : ℝ) :
    sec41ItoApprox b σ z₀ A B h = rkParabolaApprox b σ z₀ (parabDrive A B) h := rfl

/-- Repaired Section 4.1 scheme replacing `b` with `stratonovichDrift b σ`. -/
noncomputable def sec41RepairedApprox {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (A B h : ℝ) : EuclideanSpace ℝ (Fin p) :=
  rkParabolaApprox (stratonovichDrift b σ) σ z₀ (parabDrive A B) h

/-- Definitional expansion of `sec41RepairedApprox`. -/
theorem sec41RepairedApprox_def {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (A B h : ℝ) :
    sec41RepairedApprox b σ z₀ A B h =
      rkParabolaApprox (stratonovichDrift b σ) σ z₀ (parabDrive A B) h := rfl

/-- Counterexample demonstrating the Section 4.1 drift erratum: for `p = 1`, `b = 0`,
`σ(x) = sin(x₀) e₀`, `z₀ = (π / 4) e₀`, `A = B = 0`, the Stratonovich drift satisfies
`stratonovichDrift 0 σ z₀ 0 = -1 / 4`, the Stratonovich ODE solution moves by at least
`c * h` for small `h > 0`, while the printed formula `sec41ItoApprox 0 σ z₀ 0 0 h` stays at
`z₀`, so no `O(h²)` local error bound holds for `sec41ItoApprox`. -/
theorem errata_sec41_ito_drift_not_order_two :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ Real.sin (x 0) • e0
    let z₀ : EuclideanSpace ℝ (Fin 1) := (Real.pi / 4) • e0
    stratonovichDrift b σ z₀ 0 = -(1 / 4 : ℝ) ∧
    (∀ C : ℝ, ∃ h ∈ Ioc (0 : ℝ) 1, ∃ z : ℝ → EuclideanSpace ℝ (Fin 1),
      z 0 = z₀ ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt z
          (h • stratonovichDrift b σ (z u) + Real.sqrt h • (parabDrive 0 0 u • σ (z u)))
          (Icc 0 1) u) ∧
      C * h ^ 2 < ‖z 1 - sec41ItoApprox b σ z₀ 0 0 h‖) := by
  intro e0 b σ z₀
  have he0_0 : e0 0 = 1 := by simp [e0]
  have hz0_0 : z₀ 0 = Real.pi / 4 := by simp [z₀, he0_0]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hσ_diff : Differentiable ℝ σ := by
    have hcoord : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ proj0 x) :=
      proj0.differentiable
    exact (hcoord.sin).smul (differentiable_const e0)
  have h_strato_coord : ∀ x : EuclideanSpace ℝ (Fin 1),
      stratonovichDrift b σ x 0 = -(1 / 2 : ℝ) * Real.cos (x 0) * Real.sin (x 0) := by
    intro x
    rw [stratonovichDrift_apply (hσ_diff x) 0, Fin.sum_univ_one]
    have h_fderiv :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ σ y 0) x (EuclideanSpace.single 0 1) =
          Real.cos (x 0) := by
      have hp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ σ y 0) = Real.sin ∘ proj0 := by
        ext y
        simp [σ, proj0, he0_0]
      rw [hp]
      have hproj : HasFDerivAt proj0 proj0 x := proj0.hasFDerivAt
      have hsin := Real.hasDerivAt_sin (x 0)
      have hcomp := hsin.comp_hasFDerivAt x hproj
      rw [hcomp.fderiv]
      simp [proj0]
    rw [h_fderiv]
    simp only [b, PiLp.zero_apply, σ, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one, zero_sub]
    ring
  refine ⟨?_, ?_⟩
  · rw [h_strato_coord z₀, hz0_0]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc -(1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = -(1 / 8 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = -(1 / 8 : ℝ) * 2 := by rw [hsq]
      _ = -(1 / 4 : ℝ) := by ring
  · intro C
    have h_choice : ∃ h ∈ Ioc (0 : ℝ) 1,
        C * h ^ 2 < |Real.arctan (Real.exp (-h / 2)) - Real.pi / 4| := by
      have h_lower : ∀ h ∈ Ioc (0 : ℝ) 1,
          h / 8 ≤ |Real.arctan (Real.exp (-h / 2)) - Real.pi / 4| := by
        intro h hh
        let φ : ℝ → ℝ := fun t ↦ Real.arctan (Real.exp (-t / 2))
        have hφ_deriv : ∀ t : ℝ,
            HasDerivAt φ (-(1 / 2 : ℝ) * Real.exp (-t / 2) / (1 + (Real.exp (-t / 2)) ^ 2)) t := by
          intro t
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
              (Real.exp (-t / 2) * (-(1 / 2 : ℝ))) t := by
            have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
              have h1 : HasDerivAt (fun s : ℝ ↦ (-1 / 2 : ℝ) * s) (-1 / 2 : ℝ) t := by
                simpa using (hasDerivAt_id t).const_mul (-1 / 2 : ℝ)
              convert h1 using 1
              · ext s; ring
              · norm_num
            exact (Real.hasDerivAt_exp _).comp t hlin
          have harctan := (Real.hasDerivAt_arctan (Real.exp (-t / 2))).comp t hexp
          convert harctan using 1
          · ext s; rfl
          · ring
        have hφ'_ub : ∀ t ∈ Icc (0 : ℝ) h,
            -(1 / 2 : ℝ) * Real.exp (-t / 2) / (1 + (Real.exp (-t / 2)) ^ 2) ≤ -(1 / 8 : ℝ) := by
          intro t ht
          have h_exp_ge : 1 / 2 ≤ Real.exp (-t / 2) := by
            have h1 : -(1 / 2 : ℝ) ≤ -t / 2 := by linarith [ht.2, hh.2]
            have h2 := Real.exp_le_exp.mpr h1
            have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            linarith
          have h_exp_le : Real.exp (-t / 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            linarith [ht.1]
          have h_denom_le : 1 + (Real.exp (-t / 2)) ^ 2 ≤ 2 := by
            have : (Real.exp (-t / 2)) ^ 2 ≤ 1 := by
              have h0 : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
              nlinarith
            linarith
          have h_denom_pos : 0 < 1 + (Real.exp (-t / 2)) ^ 2 := by positivity
          rw [div_le_iff₀ h_denom_pos]
          nlinarith
        have hφ_int : φ h - φ 0 = ∫ t in (0 : ℝ)..h,
            (-(1 / 2 : ℝ) * Real.exp (-t / 2) / (1 + (Real.exp (-t / 2)) ^ 2)) := by
          have hc : Continuous fun t : ℝ ↦
              -(1 / 2 : ℝ) * Real.exp (-t / 2) / (1 + (Real.exp (-t / 2)) ^ 2) := by
            refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity
          symm
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
            (hc.intervalIntegrable 0 h)
        have h_int_le : ∫ t in (0 : ℝ)..h,
            (-(1 / 2 : ℝ) * Real.exp (-t / 2) / (1 + (Real.exp (-t / 2)) ^ 2)) ≤
            ∫ _ in (0 : ℝ)..h, (-(1 / 8 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hh.1.le ?_ intervalIntegrable_const ?_
          · exact (Continuous.div (by fun_prop) (by fun_prop)
              fun t ↦ by positivity).intervalIntegrable 0 h
          · exact hφ'_ub
        have hφ0 : φ 0 = Real.pi / 4 := by simp [φ]
        have h_diff_le : Real.arctan (Real.exp (-h / 2)) - Real.pi / 4 ≤ -(h / 8) := by
          have h_const : ∫ _ in (0 : ℝ)..h, (-(1 / 8 : ℝ)) = -(h / 8) := by
            simp; ring
          linarith [hφ_int, h_int_le, h_const, hφ0]
        have h_neg : Real.arctan (Real.exp (-h / 2)) - Real.pi / 4 < 0 := by linarith [hh.1]
        rw [abs_of_neg h_neg]
        linarith
      let h : ℝ := min 1 (1 / (8 * (max C 0 + 1)))
      have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
      have hh_le1 : h ≤ 1 := min_le_left _ _
      have hh_le_bound : h ≤ 1 / (8 * (max C 0 + 1)) := min_le_right _ _
      refine ⟨h, ⟨hh_pos, hh_le1⟩, ?_⟩
      have h_c_lt : C * h < 1 / 8 := by
        have h1 : C ≤ max C 0 := le_max_left _ _
        have h2 : max C 0 < max C 0 + 1 := by linarith
        have h3 : 8 * (max C 0 + 1) > 0 := by positivity
        calc C * h ≤ (max C 0) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
          _ ≤ (max C 0) * (1 / (8 * (max C 0 + 1))) :=
              mul_le_mul_of_nonneg_left hh_le_bound (le_max_right _ _)
          _ = max C 0 / (8 * (max C 0 + 1)) := by ring
          _ < (max C 0 + 1) / (8 * (max C 0 + 1)) := by gcongr
          _ = 1 / 8 := by field_simp
      have h_lt : C * h ^ 2 < h / 8 := by
        calc C * h ^ 2 = (C * h) * h := by ring
          _ < (1 / 8) * h := mul_lt_mul_of_pos_right h_c_lt hh_pos
          _ = h / 8 := by ring
      exact h_lt.trans_le (h_lower h ⟨hh_pos, hh_le1⟩)
    rcases h_choice with ⟨h, hh, h_ineq⟩
    let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ Real.arctan (Real.exp (-h * u / 2)) • e0
    refine ⟨h, hh, z, ?_, ?_, ?_⟩
    · simp [z, z₀]
    · intro u _
      have hy : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.exp (-h * t / 2)))
          (-(1 / 2 : ℝ) * h * Real.cos (Real.arctan (Real.exp (-h * u / 2))) *
            Real.sin (Real.arctan (Real.exp (-h * u / 2)))) u := by
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-h * t / 2))
            (Real.exp (-h * u / 2) * (-h / 2)) u := by
          have hlin : HasDerivAt (fun t : ℝ ↦ -h * t / 2) (-h / 2) u := by
            have h1 : HasDerivAt (fun t : ℝ ↦ (-h / 2) * t) (-h / 2) u := by
              simpa using (hasDerivAt_id u).const_mul (-h / 2)
            convert h1 using 1
            ext t
            ring
          exact (Real.hasDerivAt_exp _).comp u hlin
        have harctan := (Real.hasDerivAt_arctan (Real.exp (-h * u / 2))).comp u hexp
        have hcos := Real.cos_arctan (Real.exp (-h * u / 2))
        have hsin := Real.sin_arctan (Real.exp (-h * u / 2))
        have hpos : 0 < 1 + (Real.exp (-h * u / 2)) ^ 2 := by positivity
        convert harctan using 1
        · ext t; rfl
        · rw [hcos, hsin]
          have hsq : Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2) *
              Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2) = 1 + Real.exp (-h * u / 2) ^ 2 :=
            Real.mul_self_sqrt hpos.le
          calc -(1 / 2 : ℝ) * h * (1 / Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2)) *
                  (Real.exp (-h * u / 2) / Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2))
              = -(1 / 2 : ℝ) * h * Real.exp (-h * u / 2) /
                  (Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2) *
                    Real.sqrt (1 + Real.exp (-h * u / 2) ^ 2)) := by ring
            _ = -(1 / 2 : ℝ) * h * Real.exp (-h * u / 2) / (1 + Real.exp (-h * u / 2) ^ 2) := by
                rw [hsq]
            _ = 1 / (1 + Real.exp (-h * u / 2) ^ 2) * (Real.exp (-h * u / 2) * (-h / 2)) := by
                ring
      have hz_deriv : HasDerivAt z
          ((-(1 / 2 : ℝ) * h * Real.cos (Real.arctan (Real.exp (-h * u / 2))) *
            Real.sin (Real.arctan (Real.exp (-h * u / 2)))) • e0) u :=
        hy.smul_const e0
      refine hz_deriv.hasDerivWithinAt.congr_deriv ?_
      have h_parab0 : parabDrive 0 0 u = 0 := by simp
      rw [h_parab0, zero_smul, smul_zero, add_zero]
      ext i
      fin_cases i
      have hzu0 : z u 0 = Real.arctan (Real.exp (-h * u / 2)) := by simp [z, he0_0]
      change (-(1 / 2 : ℝ) * h * Real.cos (Real.arctan (Real.exp (-h * u / 2))) *
        Real.sin (Real.arctan (Real.exp (-h * u / 2)))) * e0 0 =
        h * stratonovichDrift b σ (z u) 0
      rw [h_strato_coord (z u), hzu0, he0_0]
      ring
    · have h_ito_eq : sec41ItoApprox b σ z₀ 0 0 h = z₀ := by
        have hI1 : rkI1 (parabDrive 0 0) = 0 := by simp
        have hI2 : rkI2 (parabDrive 0 0) = 0 := by
          rw [rkI2_eq (continuous_parabDrive 0 0), hI1]
          norm_num
        have hI3 : rkI3 (parabDrive 0 0) = 0 := by simp
        have hI4 : rkI4 (parabDrive 0 0) = 0 := by simp
        rw [sec41ItoApprox_def, rkParabolaApprox_def]
        dsimp only
        simp [b, hI1, hI2, hI3, hI4]
      rw [h_ito_eq]
      have h_norm : ‖z 1 - z₀‖ = |Real.arctan (Real.exp (-h / 2)) - Real.pi / 4| := by
        have hdiff : z 1 - z₀ = (Real.arctan (Real.exp (-h / 2)) - Real.pi / 4) • e0 := by
          simp only [z, z₀, mul_one, ← sub_smul]
        have he0_norm : ‖e0‖ = 1 := by
          simp [e0]
        rw [hdiff, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      rw [h_norm]
      exact h_ineq

/-- Repaired local `O(h²)` error bound for Section 4.1 (`sec41RepairedApprox`), applying
`rkParabolaApprox_error_le` to the Stratonovich drift `stratonovichDrift b σ` and `parabDrive A B`
(assuming `stratonovichDrift b σ` is `C²` with derivatives bounded by `M` and `σ` is `C³` with
derivatives bounded by `M`). -/
theorem sec41RepairedApprox_error_le {p : ℕ}
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hb_tilde : ContDiff ℝ 2 (stratonovichDrift b σ))
    (hb_bd : ∀ x, ‖stratonovichDrift b σ x‖ ≤ M)
    (hb'_bd : ∀ x, ‖fderiv ℝ (stratonovichDrift b σ) x‖ ≤ M)
    (hb''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (stratonovichDrift b σ)) x‖ ≤ M)
    (hσ : ContDiff ℝ 3 σ) (hσ_bd : ∀ x, ‖σ x‖ ≤ M) (hσ'_bd : ∀ x, ‖fderiv ℝ σ x‖ ≤ M)
    (hσ''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ σ) x‖ ≤ M)
    (hσ'''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ σ)) x‖ ≤ M)
    (z₀ : EuclideanSpace ℝ (Fin p)) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ), h ∈ Ioc (0 : ℝ) 1 → ∀ (z : ℝ → EuclideanSpace ℝ (Fin p)),
        z 0 = z₀ →
        (∀ u ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt z
            (h • stratonovichDrift b σ (z u) + Real.sqrt h • (parabDrive A B u • σ (z u)))
            (Icc 0 1) u) →
        ‖z 1 - sec41RepairedApprox b σ z₀ A B h‖ ≤ C * h ^ 2 :=
  rkParabolaApprox_error_le hM hb_tilde hb_bd hb'_bd hb''_bd hσ hσ_bd hσ'_bd hσ''_bd hσ'''_bd
    (continuous_parabDrive A B) z₀

end Section41

end Papers.arxiv_2511_08021
