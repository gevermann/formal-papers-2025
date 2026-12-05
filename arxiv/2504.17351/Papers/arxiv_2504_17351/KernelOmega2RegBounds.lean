module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.KernelBounds

/-!
# Global and Local Kernel Bounds for `kernelOmega2Reg`

This module establishes the global and local modulus and two-point difference bounds for the
regularized cancellation remainder kernel `kernelOmega2Reg` supporting Lemma 10 of S. V.
Gryshchuk and S. A. Plaksa, "A hypercomplex method for
solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351v1`), under standard Lean axioms.

## Main declarations

* `exists_bound_kernelOmega2Reg_global`, `exists_bound_kernelOmega2Reg_local`: global and local
  corner-weighted modulus and two-point difference bounds for `kernelOmega2Reg`.

## Source correspondence

Supports Lemma 10 (`\label{BikhIntToInequaliS}`, `\eqref{sumAjBj}`–`\eqref{Dob-drob-oz-2}`) in
`main.tex` (`arXiv:2504.17351v1`) by isolating the regular part
`kernelOmega2Reg` of `kernelOmega2` after extracting `cauchyUnitCircleK` (`Erratum 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Pointwise Algebraic Estimates for `kernelOmega2Reg` -/

section Omega2RegPointwise

private lemma omega2Reg_T1_eq (a d : ℂ) (ha : a ≠ 0) (hd : d ≠ 0) :
    a * starRingEnd ℂ d / d ^ 2 - starRingEnd ℂ a / a =
      (a - d) * starRingEnd ℂ d / d ^ 2 + (starRingEnd ℂ d - starRingEnd ℂ a) / d +
        (starRingEnd ℂ a / a) * ((a - d) / d) := by
  field_simp [ha, hd]; ring

private lemma omega2Reg_T1_norm_le_near {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ‖a * starRingEnd ℂ d / d ^ 2 - starRingEnd ℂ a / a‖ ≤ 3 * (‖a - d‖ / ‖d‖) := by
  rw [omega2Reg_T1_eq a d ha hd]
  have h1 : ‖(a - d) * starRingEnd ℂ d / d ^ 2‖ = ‖a - d‖ / ‖d‖ := by
    rw [norm_div, norm_mul, Complex.norm_conj, norm_pow]; field_simp [norm_ne_zero_iff.mpr hd]
  have h2 : ‖(starRingEnd ℂ d - starRingEnd ℂ a) / d‖ = ‖a - d‖ / ‖d‖ := by
    rw [← map_sub, norm_div, Complex.norm_conj, norm_sub_rev]
  have h3 : ‖(starRingEnd ℂ a / a) * ((a - d) / d)‖ = ‖a - d‖ / ‖d‖ := by
    rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha), one_mul,
      norm_div]
  linarith [norm_add_le ((a - d) * starRingEnd ℂ d / d ^ 2 +
    (starRingEnd ℂ d - starRingEnd ℂ a) / d) ((starRingEnd ℂ a / a) * ((a - d) / d)),
    norm_add_le ((a - d) * starRingEnd ℂ d / d ^ 2) ((starRingEnd ℂ d - starRingEnd ℂ a) / d)]

private lemma omega2Reg_T1_norm_le_far {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ‖a * starRingEnd ℂ d / d ^ 2 - starRingEnd ℂ a / a‖ ≤ ‖a‖ / ‖d‖ + 1 := by
  have h1 : ‖a * starRingEnd ℂ d / d ^ 2‖ = ‖a‖ / ‖d‖ := by
    rw [norm_div, norm_mul, Complex.norm_conj, norm_pow]; field_simp [norm_ne_zero_iff.mpr hd]
  have h2 : ‖starRingEnd ℂ a / a‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]
  linarith [norm_sub_le (a * starRingEnd ℂ d / d ^ 2) (starRingEnd ℂ a / a)]

private lemma unitPair_norm_eq_one {S Z : ℂ} (hSZ : S ≠ Z) :
    ‖(starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)‖ = 1 := by
  rw [← map_sub, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hSZ))]

private lemma unitPair_sub_norm_le {S Z Z₀ : ℂ} (hSZ₀ : S ≠ Z₀)
    (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖) :
    ‖(starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z) -
      (starRingEnd ℂ S - starRingEnd ℂ Z₀) / (S - Z₀)‖ ≤ 4 * (‖Z - Z₀‖ / ‖S - Z₀‖) := by
  have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
  have hSZ_low : ‖S - Z₀‖ / 2 ≤ ‖S - Z‖ := by
    have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
    linarith
  have hSZ_ne : S - Z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hSZ₀_ne : S - Z₀ ≠ 0 := sub_ne_zero.mpr hSZ₀
  rw [show (starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z) -
      (starRingEnd ℂ S - starRingEnd ℂ Z₀) / (S - Z₀) =
    (starRingEnd ℂ (Z₀ - Z) * (S - Z₀) + starRingEnd ℂ (S - Z₀) * (Z - Z₀)) /
      ((S - Z) * (S - Z₀)) by
    simp only [map_sub]; field_simp [hSZ_ne, hSZ₀_ne]; ring]
  rw [norm_div, norm_mul]
  have hnum : ‖starRingEnd ℂ (Z₀ - Z) * (S - Z₀) + starRingEnd ℂ (S - Z₀) * (Z - Z₀)‖ ≤
      2 * ‖Z - Z₀‖ * ‖S - Z₀‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev Z₀ Z]; linarith
  calc _ ≤ (2 * ‖Z - Z₀‖ * ‖S - Z₀‖) / ((‖S - Z₀‖ / 2) * ‖S - Z₀‖) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right hSZ_low (norm_nonneg _))
    _ = 4 * (‖Z - Z₀‖ / ‖S - Z₀‖) := by field_simp [hSZ₀_pos.ne']; ring

private lemma raw_kernelOmega2Reg_pt {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ c₁_nn C_low C₈ : ℝ} (hc_ψ : 0 ≤ c_ψ) (hc₁ : 0 ≤ c₁_nn)
    (hC_low : 0 < C_low) (hC₈ : 0 ≤ C₈) {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁') (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1)
    {S Z : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X) (hSZ : S ≠ Z)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hσ' : ‖σ'Γ S‖ ≤ c₁_nn * ∏ k, ‖S - X k‖ ^ (β k)) (hσ'_ne : σ'Γ S ≠ 0)
    (hlow : C_low * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z‖)
    (hsub : ‖σ'Γ S - conformalQuot σ S Z‖ ≤ C₈ * min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 *
        (∏ k, ‖S - X k‖ ^ (β k) + ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) :
    ‖kernelOmega2Reg ψ σ σ'Γ S Z‖ ≤
      (c_ψ * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (c₁_nn / C_low + 1))) *
        min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1 *
        ((∏ k, ‖S - X k‖ ^ (-(γ k))) *
          (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_SZ := ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
    cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
  have hPSZ_pos : 0 < P_SZ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hd_pos : 0 < ‖conformalQuot σ S Z‖ := lt_of_lt_of_le (mul_pos hC_low hPSZ_pos) hlow
  have hd_ne : conformalQuot σ S Z ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  have hS1 : ‖S‖ = 1 := mem_sphere_zero_iff_norm.mp hS.1
  have hS2 : ‖S ^ (-2 : ℤ)‖ = 1 := by rw [norm_zpow, hS1, one_zpow]
  have hu : ‖(starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)‖ = 1 := unitPair_norm_eq_one hSZ
  have hT₂ : ‖starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹)‖ =
      ‖σ'Γ S - conformalQuot σ S Z‖ / ‖conformalQuot σ S Z‖ := by
    rw [show starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) =
      (starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((σ'Γ S - conformalQuot σ S Z) / conformalQuot σ S Z) by
        field_simp [hσ'_ne, hd_ne],
      norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hσ'_ne), one_mul,
      norm_div]
  have hT₂_far : ‖starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹)‖ ≤
      ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖ + 1 := by
    rw [mul_sub]
    have h1 : ‖starRingEnd ℂ (σ'Γ S) * (σ'Γ S)⁻¹‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hσ'_ne)]
    calc ‖starRingEnd ℂ (σ'Γ S) * (conformalQuot σ S Z)⁻¹ -
            starRingEnd ℂ (σ'Γ S) * (σ'Γ S)⁻¹‖
        ≤ ‖starRingEnd ℂ (σ'Γ S) * (conformalQuot σ S Z)⁻¹‖ +
            ‖starRingEnd ℂ (σ'Γ S) * (σ'Γ S)⁻¹‖ := norm_sub_le _ _
      _ = ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖ + 1 := by
          rw [norm_mul, Complex.norm_conj, norm_inv, div_eq_mul_inv, h1]
  have hcoef : ‖-((ψ S : ℂ) / (4 * Complex.I))‖ = |ψ S| / 4 := by
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
  have hrat_eq : P_S / P_SZ = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_SZ]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  let C_tot : ℝ := (((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (c₁_nn / C_low + 1)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  suffices hbr : ‖(σ'Γ S * starRingEnd ℂ (conformalQuot σ S Z) / (conformalQuot σ S Z) ^ 2 -
        starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)) +
      starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) * S ^ (-2 : ℤ)‖ ≤
      4 * C_tot * K_min * (1 + P_S / P_SZ) by
    rw [kernelOmega2Reg_apply, norm_mul, hcoef, ← hrat_eq]
    calc (|ψ S| / 4) * _ ≤ ((c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) / 4) *
          (4 * C_tot * K_min * (1 + P_S / P_SZ)) :=
          mul_le_mul (div_le_div_of_nonneg_right hψ (by norm_num)) hbr
            (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [C_tot, K_min]; ring
  have htri_main := norm_add_le
    ((σ'Γ S * starRingEnd ℂ (conformalQuot σ S Z) / (conformalQuot σ S Z) ^ 2 -
        starRingEnd ℂ (σ'Γ S) / σ'Γ S) * ((starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)))
    (starRingEnd ℂ (σ'Γ S) * ((conformalQuot σ S Z)⁻¹ - (σ'Γ S)⁻¹) * S ^ (-2 : ℤ))
  rw [norm_mul, norm_mul, hu, hS2, mul_one, mul_one] at htri_main
  by_cases hfar : mathcalR X Z / 8 ≤ ‖S - Z‖
  · have hq : 1 ≤ 4 * K_min := by
      linarith [cornerModulus_min_ge_quarter r₀ hm hω₁ hω₁' hZ.2 hfar]
    have hT₁ := omega2Reg_T1_norm_le_far hσ'_ne hd_ne
    have hrat_bd : ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖ ≤ (c₁_nn / C_low) * (P_S / P_SZ) := by
      calc ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖
          ≤ (c₁_nn * P_S) / (C_low * P_SZ) := div_le_div₀ (by positivity) hσ'
            (mul_pos hC_low hPSZ_pos) hlow
        _ = (c₁_nn / C_low) * (P_S / P_SZ) := by ring
    have hPS_nn : 0 ≤ P_S := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h1 : ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖ + 1 ≤ (c₁_nn / C_low + 1) * (1 + P_S / P_SZ) := by
      have hdiv_nn : 0 ≤ c₁_nn / C_low := div_nonneg hc₁ hC_low.le
      have hrat_nn : 0 ≤ P_S / P_SZ := div_nonneg hPS_nn hPSZ_pos.le
      calc ‖σ'Γ S‖ / ‖conformalQuot σ S Z‖ + 1
          ≤ (c₁_nn / C_low) * (P_S / P_SZ) + 1 := add_le_add hrat_bd le_rfl
        _ ≤ (c₁_nn / C_low) * (1 + P_S / P_SZ) + 1 * (1 + P_S / P_SZ) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hdiv_nn)
              (by linarith)
        _ = (c₁_nn / C_low + 1) * (1 + P_S / P_SZ) := by ring
    have h2 : 2 * (c₁_nn / C_low + 1) * (1 + P_S / P_SZ) ≤
        4 * C_tot * K_min * (1 + P_S / P_SZ) := by
      have hnn : 0 ≤ c₁_nn / C_low + 1 := by positivity
      have hstep : 2 * (c₁_nn / C_low + 1) ≤ 8 * (c₁_nn / C_low + 1) * K_min :=
        (le_mul_of_one_le_right (by positivity) hq).trans_eq (by ring)
      have hC_le : 2 * (c₁_nn / C_low + 1) ≤ C_tot := le_add_of_nonneg_left (by positivity)
      have hC_le' : 8 * (c₁_nn / C_low + 1) * K_min ≤ 4 * C_tot * K_min := by
        calc 8 * (c₁_nn / C_low + 1) * K_min
            = 4 * (2 * (c₁_nn / C_low + 1)) * K_min := by ring
          _ ≤ 4 * C_tot * K_min :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le zero_le_four) hK_nn
      exact mul_le_mul_of_nonneg_right (hstep.trans hC_le') (by positivity)
    linarith
  · have hnear : ‖S - Z‖ ≤ mathcalR X Z / 8 := (lt_of_not_ge hfar).le
    have hcmp := (prod_rpow_comparable_near hβ hS.2 hZ.2 hnear).1
    have hT₁ := omega2Reg_T1_norm_le_near hσ'_ne hd_ne
    have hsub_rat : ‖σ'Γ S - conformalQuot σ S Z‖ / ‖conformalQuot σ S Z‖ ≤
        (((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min := by
      have hsum : P_S + P_SZ ≤ ((3 : ℝ) ^ m + 1) * P_SZ := by linarith
      calc ‖σ'Γ S - conformalQuot σ S Z‖ / ‖conformalQuot σ S Z‖
          ≤ (C₈ * K_min * (P_S + P_SZ)) / (C_low * P_SZ) :=
            div_le_div₀ (mul_nonneg (mul_nonneg hC₈ hK_nn) (by positivity)) hsub
              (mul_pos hC_low hPSZ_pos) hlow
        _ ≤ (C₈ * K_min * (((3 : ℝ) ^ m + 1) * P_SZ)) / (C_low * P_SZ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₈ hK_nn)) (by positivity)
        _ = (((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min := by field_simp [hC_low.ne', hPSZ_pos.ne']
    have h1_le : 1 ≤ 1 + P_S / P_SZ := le_add_of_nonneg_right (by positivity)
    have hC_le : (((3 : ℝ) ^ m + 1) * C₈ / C_low) ≤ C_tot := le_add_of_nonneg_right (by positivity)
    have h4 : 4 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min) ≤
        4 * C_tot * K_min * (1 + P_S / P_SZ) := by
      calc 4 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min)
          ≤ 4 * (C_tot * K_min) * 1 := by rw [mul_one]; gcongr
        _ ≤ 4 * C_tot * K_min * (1 + P_S / P_SZ) := by
            rw [mul_assoc 4 C_tot K_min]; exact mul_le_mul_of_nonneg_left h1_le (by positivity)
    linarith

private lemma omega2Reg_T1_sub_norm_le {a d d₀ : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    ‖(a * starRingEnd ℂ d / d ^ 2 - starRingEnd ℂ a / a) -
      (a * starRingEnd ℂ d₀ / d₀ ^ 2 - starRingEnd ℂ a / a)‖ ≤
      ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) := by
  have heq : (a * starRingEnd ℂ d / d ^ 2 - starRingEnd ℂ a / a) -
      (a * starRingEnd ℂ d₀ / d₀ ^ 2 - starRingEnd ℂ a / a) =
      a * (starRingEnd ℂ (d - d₀) / d ^ 2 +
        (starRingEnd ℂ d₀ / d₀) * (((d₀ - d) * (d₀ + d)) / (d ^ 2 * d₀))) := by
    rw [map_sub]; field_simp [ha, hd, hd₀]; ring
  rw [heq, norm_mul]
  have h1 : ‖starRingEnd ℂ (d - d₀) / d ^ 2‖ = ‖d - d₀‖ / ‖d‖ ^ 2 := by
    rw [norm_div, Complex.norm_conj, norm_pow]
  have h2 : ‖(starRingEnd ℂ d₀ / d₀) * (((d₀ - d) * (d₀ + d)) / (d ^ 2 * d₀))‖ ≤
      ‖d - d₀‖ * (1 / ‖d‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) := by
    rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd₀), one_mul,
      norm_div, norm_mul, norm_mul, norm_pow, norm_sub_rev d₀ d]
    have hsum : ‖d₀ + d‖ ≤ ‖d₀‖ + ‖d‖ := norm_add_le d₀ d
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hd₀_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr hd₀
    calc (‖d - d₀‖ * ‖d₀ + d‖) / (‖d‖ ^ 2 * ‖d₀‖)
        ≤ (‖d - d₀‖ * (‖d₀‖ + ‖d‖)) / (‖d‖ ^ 2 * ‖d₀‖) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)) (by positivity)
      _ = ‖d - d₀‖ * (1 / ‖d‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) := by
          field_simp [hd_pos.ne', hd₀_pos.ne']
  have h3 := (norm_add_le _ _).trans (add_le_add h1.le h2)
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg a)).trans_eq (by ring)

private lemma raw_kernelOmega2Reg_diff {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ c₁_nn C_low C₈ C₉ : ℝ} (hc_ψ : 0 ≤ c_ψ) (hc₁ : 0 ≤ c₁_nn)
    (hC_low : 0 < C_low) (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hm : 0 < m) (hω₁ : OmegaProps ω₁) (hω₁' : OmegaProps ω₁') (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1)
    {S Z Z₀ : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (_hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X)
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hSZ₀ : S ≠ Z₀) (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hσ' : ‖σ'Γ S‖ ≤ c₁_nn * ∏ k, ‖S - X k‖ ^ (β k)) (hσ'_ne : σ'Γ S ≠ 0)
    (hlowZ : C_low * ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z‖)
    (hlowZ₀ : C_low * ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z₀‖)
    (hsub₀ : ‖σ'Γ S - conformalQuot σ S Z₀‖ ≤ C₈ * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        (∏ k, ‖S - X k‖ ^ (β k) + ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)))
    (hdiff : ‖conformalQuot σ S Z - conformalQuot σ S Z₀‖ ≤
      C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        (∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) + ∏ k, (‖Z - X k‖ + ‖Z₀ - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1) :
    ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖ ≤
      (c_ψ * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
        16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) + c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2)) *
        (‖Z - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        ((∏ k, ‖S - X k‖ ^ (-(γ k))) * (1 + (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
          (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k)))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_SZ := ∏ k, (‖S - X k‖ + ‖Z - X k‖) ^ (β k)
  let P_SZ₀ := ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let P_ZZ₀ := ∏ k, (‖Z - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
    cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
  have hSZ_low : ‖S - Z₀‖ / 2 ≤ ‖S - Z‖ := by
    have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
    linarith
  have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
  have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  have hPSZ_pos : 0 < P_SZ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hPSZ₀_pos : 0 < P_SZ₀ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hd_pos : 0 < ‖conformalQuot σ S Z‖ := lt_of_lt_of_le (mul_pos hC_low hPSZ_pos) hlowZ
  have hd₀_pos : 0 < ‖conformalQuot σ S Z₀‖ := lt_of_lt_of_le (mul_pos hC_low hPSZ₀_pos) hlowZ₀
  have hd_ne : conformalQuot σ S Z ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  have hd₀_ne : conformalQuot σ S Z₀ ≠ 0 := norm_ne_zero_iff.mp hd₀_pos.ne'
  have hS1 : ‖S‖ = 1 := mem_sphere_zero_iff_norm.mp hS.1
  have hS2 : ‖S ^ (-2 : ℤ)‖ = 1 := by rw [norm_zpow, hS1, one_zpow]
  have hu : ‖(starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)‖ = 1 := unitPair_norm_eq_one hSZ
  have hcoef : ‖-((ψ S : ℂ) / (4 * Complex.I))‖ = |ψ S| / 4 := by
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
  let a := σ'Γ S; let d := conformalQuot σ S Z; let d₀ := conformalQuot σ S Z₀
  let u := (starRingEnd ℂ S - starRingEnd ℂ Z) / (S - Z)
  let u₀ := (starRingEnd ℂ S - starRingEnd ℂ Z₀) / (S - Z₀)
  let T₁ : ℂ → ℂ := fun w ↦ a * starRingEnd ℂ w / w ^ 2 - starRingEnd ℂ a / a
  let T₂ : ℂ → ℂ := fun w ↦ starRingEnd ℂ a * (w⁻¹ - a⁻¹)
  have hsplit : kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀ =
      -((ψ S : ℂ) / (4 * Complex.I)) *
        (T₁ d₀ * (u - u₀) + (T₁ d - T₁ d₀) * u + (T₂ d - T₂ d₀) * S ^ (-2 : ℤ)) := by
    simp only [kernelOmega2Reg_apply]; dsimp only [a, d, d₀, u, u₀, T₁, T₂]; ring
  have hT₂_sub : ‖T₂ d - T₂ d₀‖ = ‖a‖ * ‖d - d₀‖ / (‖d‖ * ‖d₀‖) := by
    dsimp only [T₂]
    have hid : d⁻¹ - d₀⁻¹ = (d₀ - d) / (d * d₀) := by
      rw [eq_div_iff (mul_ne_zero hd_ne hd₀_ne), sub_mul,
        inv_mul_cancel_left₀ hd_ne, mul_comm d d₀, inv_mul_cancel_left₀ hd₀_ne]
    rw [show starRingEnd ℂ a * (d⁻¹ - a⁻¹) - starRingEnd ℂ a * (d₀⁻¹ - a⁻¹) =
      starRingEnd ℂ a * (d⁻¹ - d₀⁻¹) by ring, hid, norm_mul, norm_div, norm_mul,
      Complex.norm_conj, norm_sub_rev d₀ d]; ring
  have hu_sub : ‖u - u₀‖ ≤ 4 * (‖Z - Z₀‖ / ‖S - Z₀‖) := unitPair_sub_norm_le hSZ₀ h2
  have hcmp := prod_rpow_comparable_two_point hβ hS.2 hZ₀.2 h2
  have h_sum_2 : ‖T₁ d - T₁ d₀‖ * ‖u‖ + ‖T₂ d - T₂ d₀‖ * ‖S ^ (-2 : ℤ)‖ ≤
      4 * (c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
        ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
    rw [hu, hS2, mul_one, mul_one, hT₂_sub]
    have hT₁ := omega2Reg_T1_sub_norm_le hσ'_ne hd_ne hd₀_ne
    have h_inv_bd : 2 / ‖d‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖) ≤
        2 * ((3 : ℝ) ^ m + 1) / (C_low ^ 2 * (P_SZ * P_SZ₀)) := by
      have hd_sq : C_low ^ 2 / (3 : ℝ) ^ m * (P_SZ * P_SZ₀) ≤ ‖d‖ ^ 2 := by
        have hsq : C_low ^ 2 * P_SZ ^ 2 ≤ ‖d‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlowZ 2
        have hP_le : P_SZ₀ / (3 : ℝ) ^ m ≤ P_SZ :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [hcmp.1])
        calc C_low ^ 2 / (3 : ℝ) ^ m * (P_SZ * P_SZ₀)
            = C_low ^ 2 * (P_SZ * (P_SZ₀ / (3 : ℝ) ^ m)) := by ring
          _ ≤ C_low ^ 2 * (P_SZ * P_SZ) := by gcongr
          _ = C_low ^ 2 * P_SZ ^ 2 := by ring
          _ ≤ ‖d‖ ^ 2 := hsq
      have hd_prod : C_low ^ 2 * (P_SZ * P_SZ₀) ≤ ‖d‖ * ‖d₀‖ := by
        calc C_low ^ 2 * (P_SZ * P_SZ₀) = (C_low * P_SZ) * (C_low * P_SZ₀) := by ring
          _ ≤ ‖d‖ * ‖d₀‖ := mul_le_mul hlowZ hlowZ₀ (by positivity) (norm_nonneg _)
      have h1 : 2 / ‖d‖ ^ 2 ≤ 2 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_SZ * P_SZ₀)) := by
        calc 2 / ‖d‖ ^ 2 ≤ 2 / (C_low ^ 2 / (3 : ℝ) ^ m * (P_SZ * P_SZ₀)) :=
              div_le_div_of_nonneg_left zero_le_two (by positivity) hd_sq
          _ = 2 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_SZ * P_SZ₀)) := by
              simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have h2' : 2 / (‖d‖ * ‖d₀‖) ≤ 2 / (C_low ^ 2 * (P_SZ * P_SZ₀)) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hd_prod
      linarith [show 2 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_SZ * P_SZ₀)) +
        2 / (C_low ^ 2 * (P_SZ * P_SZ₀)) =
        2 * ((3 : ℝ) ^ m + 1) / (C_low ^ 2 * (P_SZ * P_SZ₀)) by ring]
    have hpow_le : (2 * ((3 : ℝ) ^ m + 1) : ℝ) ≤ 4 * (3 : ℝ) ^ m := by
      have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    have hcomb : ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖)) ≤
        4 * (c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
          ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
      calc ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖))
          ≤ (c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀)) *
              (2 * ((3 : ℝ) ^ m + 1) / (C_low ^ 2 * (P_SZ * P_SZ₀))) :=
            mul_le_mul (mul_le_mul hσ' hdiff (norm_nonneg _) (by positivity)) h_inv_bd
              (by positivity) (by positivity)
        _ ≤ (c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀)) *
              (4 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_SZ * P_SZ₀))) := by gcongr
        _ ≤ 4 * (c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
              ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
            have h9 : (3 : ℝ) ^ m ≤ (9 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
            have heq : (c₁_nn * P_S) * (C₉ * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_ZZ₀)) *
                (4 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_SZ * P_SZ₀))) =
                4 * (c₁_nn * (3 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
                  ((P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
              field_simp [hC_low.ne', hPSZ_pos.ne', hPSZ₀_pos.ne']
            rw [heq]; gcongr
    have hsplit_norm : ‖T₁ d - T₁ d₀‖ + ‖a‖ * ‖d - d₀‖ / (‖d‖ * ‖d₀‖) ≤
        ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖)) :=
      calc ‖T₁ d - T₁ d₀‖ + ‖a‖ * ‖d - d₀‖ / (‖d‖ * ‖d₀‖)
          ≤ ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) +
              ‖a‖ * ‖d - d₀‖ * (1 / (‖d‖ * ‖d₀‖)) :=
            add_le_add hT₁ (le_of_eq (by ring))
        _ = ‖a‖ * ‖d - d₀‖ * (2 / ‖d‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖)) := by ring
    exact hsplit_norm.trans hcomb
  have hT₁_term : ‖T₁ d₀ * (u - u₀)‖ ≤
      4 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low + 16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) *
        (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
    rw [norm_mul]
    by_cases hfar : mathcalR X Z₀ / 8 ≤ ‖S - Z₀‖
    · have hq : 1 ≤ 4 * K_min := by
        linarith [cornerModulus_min_ge_quarter r₀ hm hω₁ hω₁' hZ₀.2 hfar]
      have hT₁ := omega2Reg_T1_norm_le_far hσ'_ne hd₀_ne
      have hrat_bd : ‖a‖ / ‖d₀‖ ≤ (c₁_nn * (3 : ℝ) ^ m / C_low) * (P_S / P_SZ) := by
        have hP_le : P_SZ / (3 : ℝ) ^ m ≤ P_SZ₀ :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [hcmp.2])
        calc ‖a‖ / ‖d₀‖ ≤ (c₁_nn * P_S) / (C_low * P_SZ₀) :=
              div_le_div₀ (by positivity) hσ' (mul_pos hC_low hPSZ₀_pos) hlowZ₀
          _ ≤ (c₁_nn * P_S) / (C_low * (P_SZ / (3 : ℝ) ^ m)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hP_le hC_low.le)
          _ = (c₁_nn * (3 : ℝ) ^ m / C_low) * (P_S / P_SZ) := by
              simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have hT₁_le : ‖T₁ d₀‖ ≤ (c₁_nn * (3 : ℝ) ^ m / C_low + 1) *
          (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
        let X_fac := (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)
        have hX_nn : 0 ≤ X_fac := by positivity
        have h1 : P_S / P_SZ ≤ X_fac :=
          le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
        have hA_nn : 0 ≤ c₁_nn * (3 : ℝ) ^ m / C_low := by positivity
        calc ‖T₁ d₀‖ ≤ ‖a‖ / ‖d₀‖ + 1 := hT₁
          _ ≤ (c₁_nn * (3 : ℝ) ^ m / C_low) * X_fac + 1 :=
              add_le_add (hrat_bd.trans (mul_le_mul_of_nonneg_left h1 hA_nn)) le_rfl
          _ ≤ (c₁_nn * (3 : ℝ) ^ m / C_low) * X_fac + X_fac + (c₁_nn * (3 : ℝ) ^ m / C_low) + 1 :=
              by linarith
          _ = (c₁_nn * (3 : ℝ) ^ m / C_low + 1) * (1 + X_fac) := by ring
      have hle : 4 * (4 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) ≤
          4 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
            16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) := by
        have : 0 ≤ 12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low := by positivity
        linarith [show 0 ≤ c₁_nn * (3 : ℝ) ^ m / C_low + 1 by positivity]
      calc ‖T₁ d₀‖ * ‖u - u₀‖
          ≤ ((c₁_nn * (3 : ℝ) ^ m / C_low + 1) * (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀))) *
              (4 * (‖Z - Z₀‖ / ‖S - Z₀‖) * (4 * K_min)) :=
            mul_le_mul hT₁_le (hu_sub.trans (le_mul_of_one_le_right (by positivity) hq))
              (norm_nonneg _) (by positivity)
        _ = 4 * (4 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
              (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (by positivity)) hK_nn) (by positivity)
    · have hnear : ‖S - Z₀‖ ≤ mathcalR X Z₀ / 8 := (lt_of_not_ge hfar).le
      have hcmp₀ := (prod_rpow_comparable_near hβ hS.2 hZ₀.2 hnear).1
      have hT₁ := omega2Reg_T1_norm_le_near hσ'_ne hd₀_ne
      have hrat_bd : ‖a - d₀‖ / ‖d₀‖ ≤ (((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min := by
        have hsum : P_S + P_SZ₀ ≤ ((3 : ℝ) ^ m + 1) * P_SZ₀ := by linarith
        calc ‖a - d₀‖ / ‖d₀‖ ≤ (C₈ * K_min * (P_S + P_SZ₀)) / (C_low * P_SZ₀) :=
              div_le_div₀ (by positivity) hsub₀ (mul_pos hC_low hPSZ₀_pos) hlowZ₀
          _ ≤ (C₈ * K_min * (((3 : ℝ) ^ m + 1) * P_SZ₀)) / (C_low * P_SZ₀) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
                (by positivity)
          _ = (((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min := by
              field_simp [hC_low.ne', hPSZ₀_pos.ne']
      have h1 : 1 ≤ 1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀) :=
        le_add_of_nonneg_right (by positivity)
      calc ‖T₁ d₀‖ * ‖u - u₀‖
          ≤ (3 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) * K_min)) * (4 * (‖Z - Z₀‖ / ‖S - Z₀‖)) :=
            mul_le_mul (hT₁.trans (mul_le_mul_of_nonneg_left hrat_bd zero_le_three)) hu_sub
              (norm_nonneg _) (by positivity)
        _ = 4 * (3 * (((3 : ℝ) ^ m + 1) * C₈ / C_low)) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * 1 := by
            ring
        _ ≤ 4 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low + 16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) *
              (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min * (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (by positivity)) hK_nn) h1 zero_le_one (by positivity)
            have h3 : 3 * (((3 : ℝ) ^ m + 1) * C₈ / C_low) ≤
                12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low := by
              have hnn : 0 ≤ ((3 : ℝ) ^ m + 1) * C₈ / C_low := by positivity
              calc 3 * (((3 : ℝ) ^ m + 1) * C₈ / C_low)
                  ≤ 12 * (((3 : ℝ) ^ m + 1) * C₈ / C_low) := by linarith
                _ = 12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low := by ring
            have : 0 ≤ 16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1) := by positivity
            linarith
  have h_prod_one_le : (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀) ≤
      1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀) := le_add_of_nonneg_left zero_le_one
  have hrat1 : P_S / P_SZ = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_SZ]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  have hrat2 : P_ZZ₀ / P_SZ₀ =
      ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) := by
    dsimp only [P_ZZ₀, P_SZ₀]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (by positivity) (by positivity) (β k)).symm
  let C_eff := 12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low + 16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1) +
    c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2
  have hC_eff_le : C_eff ≤ 3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
      16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) + c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2 := by
    dsimp only [C_eff]; linarith [show 0 ≤ 12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
      16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1) by positivity]
  have hbr : ‖T₁ d₀ * (u - u₀) + (T₁ d - T₁ d₀) * u + (T₂ d - T₂ d₀) * S ^ (-2 : ℤ)‖ ≤
      4 * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low + 16 * (c₁_nn * (3 : ℝ) ^ m / C_low + 1)) +
        c₁_nn * (9 : ℝ) ^ m * C₉ / C_low ^ 2) * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
        (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
    have htri1 :=
      norm_add_le (T₁ d₀ * (u - u₀)) ((T₁ d - T₁ d₀) * u + (T₂ d - T₂ d₀) * S ^ (-2 : ℤ))
    have htri2 := norm_add_le ((T₁ d - T₁ d₀) * u) ((T₂ d - T₂ d₀) * S ^ (-2 : ℤ))
    rw [add_assoc]
    calc ‖T₁ d₀ * (u - u₀) + ((T₁ d - T₁ d₀) * u + (T₂ d - T₂ d₀) * S ^ (-2 : ℤ))‖
        ≤ ‖T₁ d₀ * (u - u₀)‖ + (‖T₁ d - T₁ d₀‖ * ‖u‖ + ‖T₂ d - T₂ d₀‖ * ‖S ^ (-2 : ℤ)‖) := by
          rw [← norm_mul, ← norm_mul]; exact htri1.trans (add_le_add le_rfl htri2)
      _ ≤ 4 * C_eff * (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
            (1 + (P_S / P_SZ) * (1 + P_ZZ₀ / P_SZ₀)) := by
          have h2' := h_sum_2.trans (mul_le_mul_of_nonneg_left h_prod_one_le (by positivity))
          exact (add_le_add hT₁_term h2').trans_eq (by dsimp only [C_eff]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC_eff_le zero_le_four) (by positivity)) hK_nn) (by positivity)
  rw [hsplit, norm_mul, hcoef, ← hrat1, ← hrat2]
  calc (|ψ S| / 4) * _
      ≤ ((c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) / 4) * _ :=
        mul_le_mul (div_le_div_of_nonneg_right hψ (by norm_num)) hbr (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Omega2RegPointwise

/-! ### Section 2: Global and Local Lemma 10 Bounds for `kernelOmega2Reg` -/

section Omega2RegBounds

/-- Global modulus and two-point difference bounds for `kernelOmega2Reg` in Lemma 10 part 1. -/
theorem exists_bound_kernelOmega2Reg_global {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {r₀ c₁ c₂ c_ψ β_top β₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ} {ψ : ℂ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hγ_nn : ∀ k, 0 ≤ γ k) (hβ_top : ∀ k, γ k + max 0 (-β k) ≤ β_top)
    (hβ₀ : ∀ k, max 0 (-β k) ≤ β₀)
    (hψ_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    ∃ C ≥ 0,
      (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ Z →
        ‖kernelOmega2Reg ψ σ σ'Γ S Z‖ ≤ (C / (mathcalR X S) ^ β_top) *
          min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
            cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖ ≤
          (C / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
              cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  have hc_ψ : 0 ≤ max c_ψ 0 := le_max_right _ _
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  obtain ⟨C₈, hC₈, hsub⟩ := exists_upper_bound_deriv_sub_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₉, hC₉, hdiff⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_q, hCq_nn, hCq⟩ := prod_rpow_quot_global_le hm hX hX_inj hγ_nn hβ_top
  obtain ⟨C_d, hCd_nn, hCd⟩ := prod_rpow_diff_global_le hm hX hX_inj hγ_nn hβ_top hβ₀
  have hω₁_p : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁'_p : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  let A₁ := max c_ψ 0 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (max c₁ 0 / C_low + 1)) * C_q
  let A₂ := max c_ψ 0 * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
    16 * (max c₁ 0 * (3 : ℝ) ^ m / C_low + 1)) + max c₁ 0 * (9 : ℝ) ^ m * C₉ / C_low ^ 2) *
    (C_q * 2 ^ β₀ + C_d)
  refine ⟨max A₁ A₂, by positivity, fun Z hZ S hS hSZ ↦ ?_, fun Z₀ hZ₀ Z hZ S hS h2 hSZ₀ ↦ ?_⟩
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z).mpr hZ.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
      have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩
      rw [Complex.derivExt_of_mem_sphere hS.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hsub' := hsub Z hZ S hS hSZ; rw [Complex.derivExt_of_mem_sphere hS.1] at hsub'
    have hraw := raw_kernelOmega2Reg_pt hc_ψ hc₁ hC_low hC₈.le hm hω₁_p hω₁'_p hβ hS hZ hSZ hψ'
      hσ' (hσ'Γ_ne S hS) (hlow Z hZ S hS hSZ) hsub' hK_nn
    calc ‖kernelOmega2Reg ψ σ σ'Γ S Z‖
        ≤ max c_ψ 0 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (max c₁ 0 / C_low + 1)) *
            K_min * (C_q / (mathcalR X S) ^ β_top) :=
          hraw.trans (mul_le_mul_of_nonneg_left (hCq S hS Z hZ.1) (by positivity))
      _ = (A₁ / (mathcalR X S) ^ β_top) * K_min := by dsimp [A₁]; ring
      _ ≤ (max A₁ A₂ / (mathcalR X S) ^ β_top) * K_min :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left A₁ A₂)
              (Real.rpow_nonneg (mathcalR_nonneg X S) _)) hK_nn
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z₀
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
      have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS.2⟩
      rw [Complex.derivExt_of_mem_sphere hS.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
      have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
      have : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀); linarith))
    have hsub₀' := hsub Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀
    rw [Complex.derivExt_of_mem_sphere hS.1] at hsub₀'
    have hraw := raw_kernelOmega2Reg_diff hc_ψ hc₁ hC_low hC₈.le hC₉.le hm hω₁_p hω₁'_p hβ hS
      hZ hZ₀ hSZ₀ h2 hψ' hσ' (hσ'Γ_ne S hS) (hlow Z hZ S hS hSZ)
      (hlow Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀) hsub₀'
      (hdiff Z₀ hZ₀ Z hZ S hS h2 hSZ₀) hK_nn
    have hRZ₀_pos := (mathcalR_pos_iff hm Z₀).mpr hZ₀.2
    have hRZ₀_le2 : mathcalR X Z₀ ≤ 2 := by
      let j₀ : Fin m := ⟨0, hm⟩
      linarith [mathcalR_le_norm_sub X Z₀ j₀, norm_sub_le Z₀ (X j₀),
        mem_sphere_zero_iff_norm.1 hZ₀.1, mem_sphere_zero_iff_norm.1 (hX j₀)]
    have hβ₀_nn : 0 ≤ β₀ := (le_max_left 0 (-β ⟨0, hm⟩)).trans (hβ₀ ⟨0, hm⟩)
    have h2pow : (mathcalR X Z₀) ^ β₀ ≤ 2 ^ β₀ :=
      Real.rpow_le_rpow hRZ₀_pos.le hRZ₀_le2 hβ₀_nn
    have hpr1 : ∏ k, ‖S - X k‖ ^ (-(γ k)) ≤
        C_q * 2 ^ β₀ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
      have hq1 : ∏ k, ‖S - X k‖ ^ (-(γ k)) ≤ C_q / (mathcalR X S) ^ β_top :=
        (le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ ↦
            Real.rpow_nonneg (by positivity) _))).trans (hCq S hS Z hZ.1)
      have hR_nn' : 0 ≤ (mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀ :=
        mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
          (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
      calc ∏ k, ‖S - X k‖ ^ (-(γ k)) ≤ C_q / (mathcalR X S) ^ β_top := hq1
        _ = (C_q * (mathcalR X Z₀) ^ β₀) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
            field_simp [(Real.rpow_pos_of_pos hRZ₀_pos β₀).ne']
        _ ≤ C_q * 2 ^ β₀ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow hCq_nn) hR_nn'
    have hpr : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
        (1 + (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
          (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k))) ≤
        (C_q * 2 ^ β₀ + C_d) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀) := by
      rw [mul_add, mul_one, ← mul_assoc]
      exact (add_le_add hpr1 (hCd S hS Z₀ hZ₀ Z hZ.1 h2)).trans_eq (by ring)
    have hR_nn : 0 ≤ (mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀ :=
      mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
        (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
    calc ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖
        ≤ max c_ψ 0 * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
            16 * (max c₁ 0 * (3 : ℝ) ^ m / C_low + 1)) +
            max c₁ 0 * (9 : ℝ) ^ m * C₉ / C_low ^ 2) *
            (‖Z - Z₀‖ / ‖S - Z₀‖) * K_min *
            ((C_q * 2 ^ β₀ + C_d) / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) :=
          hraw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      _ = (A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖Z - Z₀‖ / ‖S - Z₀‖) := by dsimp [A₂]; ring
      _ ≤ (max A₁ A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖Z - Z₀‖ / ‖S - Z₀‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right A₁ A₂) hR_nn) hK_nn)
            (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Local corner modulus and two-point difference bounds for `kernelOmega2Reg` in Lemma 10 part
2. -/
theorem exists_bound_kernelOmega2Reg_local {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {r₀ c₁ c₂ c_ψ : ℝ} {ω₁ ω₁' : ℝ → ℝ} {ψ : ℂ → ℝ}
    (hm : 0 < m) (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁) (hγ_nn : ∀ k, 0 ≤ γ k)
    (hψ_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    let γ' : Fin m → ℝ := fun k ↦ if β k < 0 then -β k else 0
    ∃ C ≥ 0,
      (∀ j : Fin m, ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR0 X / 2) (X j) \ cornerSet X,
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X, S ≠ Z →
        ‖kernelOmega2Reg ψ σ σ'Γ S Z‖ ≤
          C * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) / (mathcalR X S) ^ (γ j + γ' j)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
              cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) ∧
      (∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
        ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
        2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
        ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖ ≤
          C * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  intro γ'
  have hc_ψ : 0 ≤ max c_ψ 0 := le_max_right _ _
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  obtain ⟨C₈, hC₈, hsub⟩ := exists_upper_bound_deriv_sub_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₉, hC₉, hdiff⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_q, hCq_nn, hCq⟩ := prod_rpow_quot_local_le hX hX_inj hr₀_lt hγ_nn
  obtain ⟨C_d, hCd_nn, hCd⟩ := prod_rpow_diff_local_le hX hX_inj hr₀_pos hr₀_lt hγ_nn
  obtain ⟨C_s, hCs_nn, hCs⟩ := prod_rpow_neg_local_le hX_inj hr₀_lt hγ_nn
  have hω₁_p : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁'_p : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  let A₁ := max c_ψ 0 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (max c₁ 0 / C_low + 1)) * C_q
  let A₂ := max c_ψ 0 * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
    16 * (max c₁ 0 * (3 : ℝ) ^ m / C_low + 1)) + max c₁ 0 * (9 : ℝ) ^ m * C₉ / C_low ^ 2) *
    (C_s + C_d)
  refine ⟨max A₁ A₂, by positivity, fun j S hS Z hZ hSZ ↦ ?_,
    fun j Z₀ hZ₀ Z hZ S hS h2 ↦ ?_⟩
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
      cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z).mpr hZ.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S ⟨hS.1.1, hS.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
      have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1.1, hS.2⟩
      rw [Complex.derivExt_of_mem_sphere hS.1.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hsub' := hsub Z ⟨hZ.1.1, hZ.2⟩ S ⟨hS.1.1, hS.2⟩ hSZ
    rw [Complex.derivExt_of_mem_sphere hS.1.1] at hsub'
    have hraw := raw_kernelOmega2Reg_pt hc_ψ hc₁ hC_low hC₈.le hm hω₁_p hω₁'_p hβ
      ⟨hS.1.1, hS.2⟩ ⟨hZ.1.1, hZ.2⟩ hSZ hψ' hσ' (hσ'Γ_ne S ⟨hS.1.1, hS.2⟩)
      (hlow Z ⟨hZ.1.1, hZ.2⟩ S ⟨hS.1.1, hS.2⟩ hSZ) hsub' hK_nn
    have hpr : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
        (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) ≤
        C_q * ((max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) /
          (mathcalR X S) ^ (γ j + γ' j)) := hCq j S hS Z hZ
    let W := (max (mathcalR X S) (mathcalR X Z)) ^ (γ' j) / (mathcalR X S) ^ (γ j + γ' j)
    have hW_nn : 0 ≤ W := div_nonneg (Real.rpow_nonneg (le_max_of_le_left (mathcalR_nonneg X S)) _)
      (Real.rpow_nonneg (mathcalR_nonneg X S) _)
    calc ‖kernelOmega2Reg ψ σ σ'Γ S Z‖
        ≤ max c_ψ 0 * ((((3 : ℝ) ^ m + 1) * C₈ / C_low) + 2 * (max c₁ 0 / C_low + 1)) *
            K_min * (C_q * W) :=
          hraw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      _ = A₁ * W * K_min := by dsimp [A₁]; ring
      _ ≤ max A₁ A₂ * W * K_min :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hW_nn) hK_nn
  · by_cases hSZ₀ : S = Z₀
    · have : Z = Z₀ := by
        rw [hSZ₀, sub_self, norm_zero] at h2
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (Z - Z₀)]))
      subst hSZ₀; subst this; simp
    · have hRZ₀ := mathcalR_eq_norm_sub_of_lt
        (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by linarith [hZ₀.1.2, hr₀_lt])
      have hZ₀_not : Z₀ ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · exact hZ₀.2 hk.symm
        · have := hRZ₀.2 k hkj; rw [hk, sub_self, norm_zero] at this; linarith
      have hS_not : S ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        have hRk := mathcalR_le_norm_sub X Z₀ k
        have htri : ‖Z₀ - X k‖ ≤ ‖Z₀ - S‖ + ‖S - X k‖ := by
          rw [show Z₀ - X k = (Z₀ - S) + (S - X k) by ring]; exact norm_add_le _ _
        have hlt : ‖Z₀ - S‖ < mathcalR X Z₀ := by
          rw [norm_sub_rev]; linarith [hS.2, (mathcalR_pos_iff hm Z₀).mpr hZ₀_not]
        have hSXk : ‖S - X k‖ = 0 := by rw [hk, sub_self, norm_zero]
        linarith
      have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
        have hRk := mathcalR_le_norm_sub X Z₀ k
        have htri : ‖Z₀ - X k‖ ≤ ‖Z₀ - Z‖ + ‖Z - X k‖ := by
          rw [show Z₀ - X k = (Z₀ - Z) + (Z - X k) by ring]; exact norm_add_le _ _
        have hlt : ‖Z₀ - Z‖ < mathcalR X Z₀ := by
          rw [norm_sub_rev]; linarith [hZ.2, (mathcalR_pos_iff hm Z₀).mpr hZ₀_not]
        have hZXk : ‖Z - X k‖ = 0 := by rw [hk, sub_self, norm_zero]
        linarith
      have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
        have := norm_add_le (S - Z) (Z - Z₀); rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at this
        have : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀); linarith))
      have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p Z₀
      let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
      have hK_le1 : K_min ≤ 1 := min_le_right _ _
      have hK_nn : 0 ≤ K_min :=
        le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
          (hcm.1 _ (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀_not))).le) zero_le_one
      have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
        (hψ_bd S ⟨hS.1, hS_not⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      have hσ' : ‖σ'Γ S‖ ≤ max c₁ 0 * ∏ k, ‖S - X k‖ ^ (β k) := by
        have h1 := h_deriv_bound S ⟨sphere_subset_closedBall hS.1, hS_not⟩
        rw [Complex.derivExt_of_mem_sphere hS.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      have hsub₀' := hsub Z₀ ⟨sphere_subset_closedBall hZ₀.1.1, hZ₀_not⟩ S ⟨hS.1, hS_not⟩ hSZ₀
      rw [Complex.derivExt_of_mem_sphere hS.1] at hsub₀'
      have hraw := raw_kernelOmega2Reg_diff hc_ψ hc₁ hC_low hC₈.le hC₉.le hm hω₁_p hω₁'_p hβ
        ⟨hS.1, hS_not⟩ ⟨hZ.1, hZ_not⟩ ⟨hZ₀.1.1, hZ₀_not⟩ hSZ₀ h2 hψ' hσ'
        (hσ'Γ_ne S ⟨hS.1, hS_not⟩) (hlow Z ⟨hZ.1, hZ_not⟩ S ⟨hS.1, hS_not⟩ hSZ)
        (hlow Z₀ ⟨sphere_subset_closedBall hZ₀.1.1, hZ₀_not⟩ S ⟨hS.1, hS_not⟩ hSZ₀) hsub₀'
        (hdiff Z₀ ⟨hZ₀.1.1, hZ₀_not⟩ Z ⟨hZ.1, hZ_not⟩ S ⟨hS.1, hS_not⟩ h2 hSZ₀) hK_nn
      have hpr1 := hCs j Z₀ hZ₀ S hS
      have hpr2 := hCd j Z₀ hZ₀ Z hZ S hS
      have hpr : (∏ k, ‖S - X k‖ ^ (-(γ k))) *
          (1 + (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖Z - X k‖)) ^ (β k)) *
            (1 + ∏ k, ((‖Z - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k))) ≤
          (C_s + C_d) / (mathcalR X Z₀) ^ (γ j) := by
        rw [mul_add, mul_one, ← mul_assoc]; exact (add_le_add hpr1 hpr2).trans_eq (by ring)
      have hR_nn : 0 ≤ (1 : ℝ) / (mathcalR X Z₀) ^ (γ j) :=
        div_nonneg zero_le_one (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
      calc ‖kernelOmega2Reg ψ σ σ'Γ S Z - kernelOmega2Reg ψ σ σ'Γ S Z₀‖
          ≤ max c_ψ 0 * (3 * (12 * ((3 : ℝ) ^ m + 1) * C₈ / C_low +
              16 * (max c₁ 0 * (3 : ℝ) ^ m / C_low + 1)) +
              max c₁ 0 * (9 : ℝ) ^ m * C₉ / C_low ^ 2) *
              (‖Z - Z₀‖ / ‖S - Z₀‖) * 1 * ((C_s + C_d) / (mathcalR X Z₀) ^ (γ j)) :=
            hraw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK_le1 (by positivity)) hpr
              (by positivity) (by positivity))
        _ = A₂ * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) := by dsimp [A₂]; ring
        _ ≤ max A₁ A₂ * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hR_nn)
              (div_nonneg (norm_nonneg _) (norm_nonneg _))

end Omega2RegBounds

end Papers.arxiv_2504_17351
