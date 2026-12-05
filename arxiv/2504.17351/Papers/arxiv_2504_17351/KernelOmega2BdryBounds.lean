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
# Boundary Kernel Bounds for `kernelOmega2`

This module establishes the boundary modulus and two-point difference bounds for `kernelOmega2`
on `sphere 0 1 \ cornerSet X` in Lemma 10 of S. V. Gryshchuk and
S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic problem in
domains with corner points" (`arXiv:2504.17351v1`), under standard Lean axioms.

## Main declarations

* `exists_bound_kernelOmega2_bdry`: boundary modulus and two-point difference bounds for
  `kernelOmega2` on `sphere 0 1 \ cornerSet X`.

## Source correspondence

Formalizes the boundary `Ω₂` estimates of Lemma 10 (`\label{BikhIntToInequaliS}`,
`\eqref{Omeg2-trans}`, `\eqref{sumAjBj}`–`\eqref{Dob-drob-oz-2}`) in
`main.tex` (`arXiv:2504.17351v1`), reflecting the sharp boundary
locus (`Erratum 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Pointwise Boundary Algebraic Estimates for `kernelOmega2` -/

section Omega2BdryPointwise

private lemma norm_circleDerivIm_le {σ'Γ : ℂ → ℂ} {S : ℂ} (hS : S ∈ sphere (0 : ℂ) 1) :
    ‖circleDerivIm σ'Γ S‖ ≤ ‖σ'Γ S‖ := by
  have hS1 : ‖S‖ = 1 := mem_sphere_zero_iff_norm.mp hS
  have hzp : ‖S ^ (-2 : ℤ)‖ = 1 := by rw [norm_zpow, hS1, one_zpow]
  rw [circleDerivIm_apply, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc ‖σ'Γ S + starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)‖ / 2
      ≤ (‖σ'Γ S‖ + ‖starRingEnd ℂ (σ'Γ S) * S ^ (-2 : ℤ)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    _ = ‖σ'Γ S‖ := by rw [norm_mul, Complex.norm_conj, hzp, mul_one]; ring

private lemma raw_kernelOmega2_bdry_pt {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ C_low C_comp : ℝ} (hc_ψ : 0 ≤ c_ψ) (hC_low : 0 < C_low)
    (hC_comp : 0 ≤ C_comp) {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    {S T : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hlow : C_low * ∏ k, (‖S - X k‖ + ‖T - X k‖) ^ (β k) ≤ ‖conformalQuot σ S T‖)
    (hsub : ‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
        ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖ ≤
      C_comp * min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
        cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 *
        (∏ k, ‖S - X k‖ ^ (β k) + ∏ k, (‖S - X k‖ + ‖T - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
      cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) :
    ‖kernelOmega2 ψ σ σ'Γ S T‖ ≤ ((c_ψ / 2) * C_comp / C_low) *
      min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
        cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 *
      ((∏ k, ‖S - X k‖ ^ (-(γ k))) *
        (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖T - X k‖)) ^ (β k))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_ST := ∏ k, (‖S - X k‖ + ‖T - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
    cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1
  have hPST_pos : 0 < P_ST := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hd_pos : 0 < ‖conformalQuot σ S T‖ := lt_of_lt_of_le (mul_pos hC_low hPST_pos) hlow
  have hnum : ‖conformalQuotIm σ S T * (circleDerivRe σ'Γ S - conformalQuotRe σ S T) -
      conformalQuotRe σ S T * (circleDerivIm σ'Γ S - conformalQuotIm σ S T)‖ ≤
      ‖conformalQuot σ S T‖ * (‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
        ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖) := by
    have htri := norm_sub_le (conformalQuotIm σ S T * (circleDerivRe σ'Γ S - conformalQuotRe σ S T))
      (conformalQuotRe σ S T * (circleDerivIm σ'Γ S - conformalQuotIm σ S T))
    rw [norm_mul, norm_mul] at htri
    calc _ ≤ ‖conformalQuot σ S T‖ * ‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
          ‖conformalQuot σ S T‖ * ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖ :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_right (norm_conformalQuotIm_le σ S T)
            (norm_nonneg _)) (mul_le_mul_of_nonneg_right (norm_conformalQuotRe_le σ S T)
            (norm_nonneg _)))
      _ = _ := by ring
  have hfrac : ‖(conformalQuotIm σ S T * (circleDerivRe σ'Γ S - conformalQuotRe σ S T) -
        conformalQuotRe σ S T * (circleDerivIm σ'Γ S - conformalQuotIm σ S T)) /
      (conformalQuot σ S T) ^ 2‖ ≤
      (C_comp / C_low) * K_min * (1 + P_S / P_ST) := by
    rw [norm_div, norm_pow]
    calc _ ≤ (‖conformalQuot σ S T‖ * (‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
            ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖)) / ‖conformalQuot σ S T‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (‖circleDerivRe σ'Γ S - conformalQuotRe σ S T‖ +
            ‖circleDerivIm σ'Γ S - conformalQuotIm σ S T‖) / ‖conformalQuot σ S T‖ := by
          field_simp [hd_pos.ne']
      _ ≤ (C_comp * K_min * (P_S + P_ST)) / (C_low * P_ST) :=
          div_le_div₀ (mul_nonneg (mul_nonneg hC_comp hK_nn) (by positivity)) hsub
            (mul_pos hC_low hPST_pos) hlow
      _ = (C_comp / C_low) * K_min * (1 + P_S / P_ST) := by
          field_simp [hC_low.ne', hPST_pos.ne']; ring
  have hrat_eq : P_S / P_ST = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖T - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_ST]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  rw [kernelOmega2_eq_cross_diff, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat]
  rw [hrat_eq] at hfrac
  calc (|ψ S| / 2) * _ ≤ ((c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) / 2) *
        ((C_comp / C_low) * K_min *
          (1 + ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖T - X k‖)) ^ (β k))) :=
        mul_le_mul (div_le_div_of_nonneg_right hψ zero_le_two) hfrac (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma raw_kernelOmega2_bdry_diff {m : ℕ} {X : Fin m → ℂ} {ψ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    {β γ : Fin m → ℝ} {c_ψ c₁_nn C_low C₉ C_db : ℝ} (hc_ψ : 0 ≤ c_ψ) (hc₁ : 0 ≤ c₁_nn)
    (hC_low : 0 < C_low) (hC₉ : 0 ≤ C₉) (hC_db : 0 ≤ C_db) {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    {S T Z₀ : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hβ : ∀ k, β k ∈ Ioc (-1 : ℝ) 1) (h2 : 2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖)
    (hψ : |ψ S| ≤ c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k)))
    (hσ' : ‖σ'Γ S‖ ≤ c₁_nn * ∏ k, ‖S - X k‖ ^ (β k))
    (hlowT : C_low * ∏ k, (‖S - X k‖ + ‖T - X k‖) ^ (β k) ≤ ‖conformalQuot σ S T‖)
    (hlowZ₀ : C_low * ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) ≤ ‖conformalQuot σ S Z₀‖)
    (hdiff : ‖conformalQuot σ S T - conformalQuot σ S Z₀‖ ≤
      C₉ * (‖T - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        (∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) + ∏ k, (‖T - X k‖ + ‖Z₀ - X k‖) ^ (β k)))
    (hdiff_b : ‖conformalQuotRe σ S T - conformalQuotRe σ S Z₀‖ +
        ‖conformalQuotIm σ S T - conformalQuotIm σ S Z₀‖ ≤
      C_db * (‖T - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        (∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k) + ∏ k, (‖T - X k‖ + ‖Z₀ - X k‖) ^ (β k)))
    (hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
      cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1) :
    ‖kernelOmega2 ψ σ σ'Γ S T - kernelOmega2 ψ σ σ'Γ S Z₀‖ ≤
      ((c_ψ / 2) * c₁_nn * (3 : ℝ) ^ m * (C_db + 3 * C₉) / C_low ^ 2) *
        (‖T - Z₀‖ / ‖S - Z₀‖) * min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
        ((∏ k, ‖S - X k‖ ^ (-(γ k))) *
          (∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖T - X k‖)) ^ (β k)) *
          (1 + ∏ k, ((‖T - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k))) := by
  let P_S := ∏ k, ‖S - X k‖ ^ (β k); let P_ST := ∏ k, (‖S - X k‖ + ‖T - X k‖) ^ (β k)
  let P_SZ₀ := ∏ k, (‖S - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let P_TZ₀ := ∏ k, (‖T - X k‖ + ‖Z₀ - X k‖) ^ (β k)
  let K_min := min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
    cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1
  have hPST_pos : 0 < P_ST := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hPSZ₀_pos : 0 < P_SZ₀ := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hS.2 ⟨k, h.symm⟩))
      (norm_nonneg _)) _
  have hdT_pos : 0 < ‖conformalQuot σ S T‖ := lt_of_lt_of_le (mul_pos hC_low hPST_pos) hlowT
  have hdZ₀_pos : 0 < ‖conformalQuot σ S Z₀‖ := lt_of_lt_of_le (mul_pos hC_low hPSZ₀_pos) hlowZ₀
  have hdT_ne : conformalQuot σ S T ≠ 0 := norm_ne_zero_iff.mp hdT_pos.ne'
  have hdZ₀_ne : conformalQuot σ S Z₀ ≠ 0 := norm_ne_zero_iff.mp hdZ₀_pos.ne'
  let a := σ'Γ S; let a₂ := circleDerivIm σ'Γ S
  let d := conformalQuot σ S T; let d₂ := conformalQuotIm σ S T
  let d₀ := conformalQuot σ S Z₀; let d₂₀ := conformalQuotIm σ S Z₀
  have halg : kernelOmega2 ψ σ σ'Γ S T - kernelOmega2 ψ σ σ'Γ S Z₀ = ((ψ S : ℂ) / 2) *
      (a * ((d₂ - d₂₀) / d₀ ^ 2 + d₂ * ((d₀ - d) * (d₀ + d)) / (d ^ 2 * d₀ ^ 2)) +
        a₂ * ((d - d₀) / (d * d₀))) := by
    simp only [kernelOmega2_apply]; dsimp only [a, a₂, d, d₂, d₀, d₂₀]
    field_simp [hdT_ne, hdZ₀_ne]; ring
  have h_br : ‖a * ((d₂ - d₂₀) / d₀ ^ 2 + d₂ * ((d₀ - d) * (d₀ + d)) / (d ^ 2 * d₀ ^ 2)) +
      a₂ * ((d - d₀) / (d * d₀))‖ ≤
      ‖a‖ * (‖d₂ - d₂₀‖ / ‖d₀‖ ^ 2 + ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖))) := by
    have ha₂ : ‖a₂‖ ≤ ‖a‖ := norm_circleDerivIm_le hS.1
    have hd₂ : ‖d₂‖ ≤ ‖d‖ := norm_conformalQuotIm_le σ S T
    have h1 : ‖a * ((d₂ - d₂₀) / d₀ ^ 2)‖ ≤ ‖a‖ * (‖d₂ - d₂₀‖ / ‖d₀‖ ^ 2) := by
      rw [norm_mul, norm_div, norm_pow]
    have h2 : ‖a * (d₂ * ((d₀ - d) * (d₀ + d)) / (d ^ 2 * d₀ ^ 2))‖ ≤
        ‖a‖ * (‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖))) := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev d₀ d]
      have hdiv : ‖d₂‖ * (‖d - d₀‖ * ‖d₀ + d‖) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) ≤
          ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) := by
        have hnum : ‖d₂‖ * (‖d - d₀‖ * ‖d₀ + d‖) ≤ ‖d‖ * (‖d - d₀‖ * (‖d₀‖ + ‖d‖)) :=
          mul_le_mul hd₂ (mul_le_mul_of_nonneg_left (norm_add_le d₀ d) (norm_nonneg _))
            (by positivity) (norm_nonneg _)
        calc ‖d₂‖ * (‖d - d₀‖ * ‖d₀ + d‖) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2)
            ≤ ‖d‖ * (‖d - d₀‖ * (‖d₀‖ + ‖d‖)) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 1 / (‖d‖ * ‖d₀‖)) := by
              have hne1 : ‖d‖ ≠ 0 := hdT_pos.ne'
              have hne2 : ‖d₀‖ ≠ 0 := hdZ₀_pos.ne'
              have h1' : ‖d‖ ^ 2 / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) = 1 / ‖d₀‖ ^ 2 :=
                (div_mul_cancel_left₀ (pow_ne_zero 2 hne1) (‖d₀‖ ^ 2)).trans (one_div _).symm
              have h2' : (‖d‖ * ‖d₀‖) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) = 1 / (‖d‖ * ‖d₀‖) := by
                rw [show ‖d‖ ^ 2 * ‖d₀‖ ^ 2 = (‖d‖ * ‖d₀‖) * (‖d‖ * ‖d₀‖) by ring,
                  div_mul_cancel_left₀ (mul_ne_zero hne1 hne2)]
                exact (one_div _).symm
              rw [show (‖d‖ * (‖d - d₀‖ * (‖d₀‖ + ‖d‖))) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) =
                ‖d - d₀‖ * (‖d‖ ^ 2 / (‖d‖ ^ 2 * ‖d₀‖ ^ 2) +
                  (‖d‖ * ‖d₀‖) / (‖d‖ ^ 2 * ‖d₀‖ ^ 2)) by ring, h1', h2']
      exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg a)
    have h3 : ‖a₂ * ((d - d₀) / (d * d₀))‖ ≤ ‖a‖ * (‖d - d₀‖ * (1 / (‖d‖ * ‖d₀‖))) := by
      rw [norm_mul, norm_div, norm_mul]
      calc ‖a₂‖ * (‖d - d₀‖ / (‖d‖ * ‖d₀‖)) = ‖a₂‖ * (‖d - d₀‖ * (1 / (‖d‖ * ‖d₀‖))) := by ring
        _ ≤ ‖a‖ * (‖d - d₀‖ * (1 / (‖d‖ * ‖d₀‖))) := mul_le_mul_of_nonneg_right ha₂ (by positivity)
    rw [mul_add]
    have hadd :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    exact hadd.trans_eq (by ring)
  have hd₂_sub : ‖d₂ - d₂₀‖ ≤
      C_db * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀) := by
    have := hdiff_b; have := norm_nonneg (conformalQuotRe σ S T - conformalQuotRe σ S Z₀); linarith
  have hcmp := prod_rpow_comparable_two_point hβ hS.2 hZ₀.2 h2
  have hd₀_sq : C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀) ≤ ‖d₀‖ ^ 2 := by
    have hsq : C_low ^ 2 * P_SZ₀ ^ 2 ≤ ‖d₀‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlowZ₀ 2
    have hP_le : P_ST / (3 : ℝ) ^ m ≤ P_SZ₀ :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [hcmp.2])
    calc C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀) = C_low ^ 2 * ((P_ST / (3 : ℝ) ^ m) * P_SZ₀) :=
          by ring
      _ ≤ C_low ^ 2 * (P_SZ₀ * P_SZ₀) := by gcongr
      _ = C_low ^ 2 * P_SZ₀ ^ 2 := by ring
      _ ≤ ‖d₀‖ ^ 2 := hsq
  have hd_prod : C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀) ≤ ‖d‖ * ‖d₀‖ := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    calc C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀) ≤ C_low ^ 2 * (P_ST * P_SZ₀) :=
          mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg C_low) h1) (by positivity)
      _ = (C_low * P_ST) * (C_low * P_SZ₀) := by ring
      _ ≤ ‖d‖ * ‖d₀‖ := mul_le_mul hlowT hlowZ₀ (by positivity) (norm_nonneg _)
  have h_inv_sq : 1 / ‖d₀‖ ^ 2 ≤ (3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀)) := by
    calc 1 / ‖d₀‖ ^ 2 ≤ 1 / (C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hd₀_sq
      _ = (3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀)) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have h_inv_prod : 2 / (‖d‖ * ‖d₀‖) ≤ 2 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀)) := by
    calc 2 / (‖d‖ * ‖d₀‖) ≤ 2 / (C_low ^ 2 / (3 : ℝ) ^ m * (P_ST * P_SZ₀)) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hd_prod
      _ = 2 * (3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀)) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hrat1 : P_S / P_ST = ∏ k, (‖S - X k‖ / (‖S - X k‖ + ‖T - X k‖)) ^ (β k) := by
    dsimp only [P_S, P_ST]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (norm_nonneg _) (by positivity) (β k)).symm
  have hrat2 : P_TZ₀ / P_SZ₀ =
      ∏ k, ((‖T - X k‖ + ‖Z₀ - X k‖) / (‖S - X k‖ + ‖Z₀ - X k‖)) ^ (β k) := by
    dsimp only [P_TZ₀, P_SZ₀]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦
      (Real.div_rpow (by positivity) (by positivity) (β k)).symm
  have h_mid : ‖a‖ * (‖d₂ - d₂₀‖ / ‖d₀‖ ^ 2 + ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖))) ≤
      (c₁_nn * (3 : ℝ) ^ m * (C_db + 3 * C₉) / C_low ^ 2) * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min *
        ((P_S / P_ST) * (1 + P_TZ₀ / P_SZ₀)) := by
    have hterm : ‖d₂ - d₂₀‖ / ‖d₀‖ ^ 2 + ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖)) ≤
        (C_db + 3 * C₉) * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀) *
          ((3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀))) := by
      have hA : ‖d₂ - d₂₀‖ / ‖d₀‖ ^ 2 ≤
          C_db * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀) *
            ((3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀))) :=
        (mul_le_mul hd₂_sub h_inv_sq (by positivity) (by positivity)).trans_eq' (by ring)
      have hB : ‖d - d₀‖ * (1 / ‖d₀‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖)) ≤
          3 * C₉ * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min * (P_SZ₀ + P_TZ₀) *
            ((3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀))) := by
        have hsum_inv : 1 / ‖d₀‖ ^ 2 + 2 / (‖d‖ * ‖d₀‖) ≤
            3 * ((3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀))) :=
          (add_le_add h_inv_sq h_inv_prod).trans_eq (by ring)
        exact (mul_le_mul hdiff hsum_inv (by positivity) (by positivity)).trans_eq (by ring)
      linarith
    calc _ ≤ (c₁_nn * P_S) * ((C_db + 3 * C₉) * (‖T - Z₀‖ / ‖S - Z₀‖) * K_min *
              (P_SZ₀ + P_TZ₀) * ((3 : ℝ) ^ m / (C_low ^ 2 * (P_ST * P_SZ₀)))) :=
          mul_le_mul hσ' hterm (by positivity) (by positivity)
      _ = _ := by field_simp [hC_low.ne', hPST_pos.ne', hPSZ₀_pos.ne']
  rw [halg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  rw [hrat1, hrat2] at h_mid
  calc (|ψ S| / 2) * _ ≤ ((c_ψ * ∏ k, ‖S - X k‖ ^ (-(γ k))) / 2) * _ :=
        mul_le_mul (div_le_div_of_nonneg_right hψ zero_le_two) (h_br.trans h_mid)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Omega2BdryPointwise

/-! ### Section 2: Global Boundary Lemma 10 Bounds for `kernelOmega2` -/

section Omega2BdryBounds

/-- Global boundary modulus and two-point difference bounds for `kernelOmega2` on
`sphere 0 1 \ cornerSet X` in Lemma 10 part 1. -/
theorem exists_bound_kernelOmega2_bdry {m : ℕ} {X : Fin m → ℂ} {σ σ'Γ : ℂ → ℂ}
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
      (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖kernelOmega2 ψ σ σ'Γ S T‖ ≤ (C / (mathcalR X S) ^ β_top) *
          min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
            cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
        ‖kernelOmega2 ψ σ σ'Γ S T - kernelOmega2 ψ σ σ'Γ S Z₀‖ ≤
          (C / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
            min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
              cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
            (‖T - Z₀‖ / ‖S - Z₀‖)) := by
  have hc_ψ : 0 ≤ max c_ψ 0 := le_max_right _ _
  have hc₁ : 0 ≤ max c₁ 0 := le_max_right _ _
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lower_bound_conformalQuot hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low
  obtain ⟨C_comp, hC_comp, hcomp⟩ := exists_upper_bound_circleDeriv_sub_conformalQuot_components
    hm hX hX_inj hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound
    hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C₉, hC₉, hdiff⟩ := exists_upper_bound_diff_conformalQuot hm hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
    hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_db, hC_db, hdiff_b⟩ := exists_upper_bound_diff_conformalQuot_components_boundary
    hm hX hX_inj hσ_cont hσ_diff hσ'Γ_deriv hσ'Γ_cont hr₀_pos hβ h_deriv_bound
    hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far
  obtain ⟨C_q, hCq_nn, hCq⟩ := prod_rpow_quot_global_le hm hX hX_inj hγ_nn hβ_top
  obtain ⟨C_d, hCd_nn, hCd⟩ := prod_rpow_diff_global_le hm hX hX_inj hγ_nn hβ_top hβ₀
  have hω₁_p : OmegaProps ω₁ := ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
  have hω₁'_p : OmegaProps ω₁' := ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩
  let A₁ := max c_ψ 0 / 2 * C_comp / C_low * C_q
  let A₂ := max c_ψ 0 / 2 * max c₁ 0 * (3 : ℝ) ^ m * (C_db + 3 * C₉) / C_low ^ 2 * C_d
  refine ⟨max A₁ A₂, by positivity, fun S hS T hT hST ↦ ?_, fun Z₀ hZ₀ T hT S hS h2 hSZ₀ ↦ ?_⟩
  · have hcm := cornerModulus_props X r₀ hω₁_p hω₁'_p T
    let K_min := min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
      cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1
    have hK_nn : 0 ≤ K_min :=
      le_min (div_nonneg (hcm.1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hST))).le
        (hcm.1 _ (half_pos ((mathcalR_pos_iff hm T).mpr hT.2))).le) zero_le_one
    have hψ' : |ψ S| ≤ max c_ψ 0 * ∏ k, ‖S - X k‖ ^ (-(γ k)) :=
      (hψ_bd S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    have hraw := raw_kernelOmega2_bdry_pt hc_ψ hC_low hC_comp.le hS hψ'
      (hlow T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS hST) (hcomp T hT S hS hST) hK_nn
    calc ‖kernelOmega2 ψ σ σ'Γ S T‖
        ≤ ((max c_ψ 0 / 2) * C_comp / C_low) * K_min * (C_q / (mathcalR X S) ^ β_top) :=
          hraw.trans (mul_le_mul_of_nonneg_left (hCq S hS T (sphere_subset_closedBall hT.1))
            (by positivity))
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
    have hST : S ≠ T := sub_ne_zero.mp (norm_pos_iff.mp (by
      have := norm_add_le (S - T) (T - Z₀); rw [show (S - T) + (T - Z₀) = S - Z₀ by ring] at this
      have : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀); linarith))
    have hraw := raw_kernelOmega2_bdry_diff hc_ψ hc₁ hC_low hC₉.le hC_db.le hS hZ₀ hβ h2 hψ' hσ'
      (hlow T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS hST)
      (hlow Z₀ ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩ S hS hSZ₀)
      (hdiff Z₀ hZ₀ T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS h2 hSZ₀)
      (hdiff_b Z₀ hZ₀ T hT S hS h2 hSZ₀) hK_nn
    have hR_nn : 0 ≤ (mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀ :=
      mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
        (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _)
    calc ‖kernelOmega2 ψ σ σ'Γ S T - kernelOmega2 ψ σ σ'Γ S Z₀‖
        ≤ ((max c_ψ 0 / 2) * max c₁ 0 * (3 : ℝ) ^ m * (C_db + 3 * C₉) / C_low ^ 2) *
            (‖T - Z₀‖ / ‖S - Z₀‖) * K_min *
            (C_d / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) :=
          hraw.trans (mul_le_mul_of_nonneg_left
            (hCd S hS Z₀ hZ₀ T (sphere_subset_closedBall hT.1) h2) (by positivity))
      _ = (A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖T - Z₀‖ / ‖S - Z₀‖) := by dsimp [A₂]; ring
      _ ≤ (max A₁ A₂ / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) * K_min *
            (‖T - Z₀‖ / ‖S - Z₀‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right A₁ A₂) hR_nn) hK_nn)
            (div_nonneg (norm_nonneg _) (norm_nonneg _))

end Omega2BdryBounds

end Papers.arxiv_2504_17351
