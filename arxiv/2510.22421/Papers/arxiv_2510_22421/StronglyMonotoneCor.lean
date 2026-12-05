module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2510_22421.OneStep
import Papers.arxiv_2510_22421.PropEquiv

/-!
# Repaired Corollary 3.3 and Counterexample (`arXiv:2510.22421`)

Formalizes Corollary 3.3 (`\label{corollary:1symm_strongmonotone}`,
`\eqref{corollary:1symm_strongmonotone_eq1}`) and Appendix D.2 of Sayantan Choudhury and Nicolas
Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*
(`arXiv:2510.22421`).

## Main declarations

- **Repaired Corollary 3.3**:
  `Papers.arxiv_2510_22421.strongMono_alpha1_iter_complexity`, with `Nat.ceil`, `max 0`,
  squared ratio `(2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)`, and `L₁ = 0` handling.
- **Counterexample to literal Corollary 3.3**:
  `Papers.arxiv_2510_22421.corStrongMono1_literal_disproof` on `F(x) = L₀ * x` over `ℝ`.

## Source correspondence

- Corollary 3.3 (`\label{corollary:1symm_strongmonotone}`, Eq.
  `\eqref{corollary:1symm_strongmonotone_eq1}`): `strongMono_alpha1_iter_complexity` (repaired)
  and `corStrongMono1_literal_disproof` (counterexample to the literal statement).

## Formalization Notes

See `README.md#formalization-notes`: Corollary 3.3 (`\eqref{corollary:1symm_strongmonotone_eq1}`)
omits `Nat.ceil`,
`max 0`, the `L₁ = 0` branch, and squares on `L₁` and `L₀` in Term II
(`2 L₁² ‖x₀ - x_*‖² / (ζ² L₀²)` vs `2 L₁ ‖x₀ - x_*‖² / (ζ² L₀)`), refuted by
`corStrongMono1_literal_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

section StronglyMonotoneCorollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired Corollary 3.3**: for `ν > 0`
satisfying `1 - 4ν - 2ν² exp(2ν) = 0`, `μ > 0`, and accuracy `ε > 0`, let
`ζ = ν / (L₀ (1 + L₁ exp(L₁ ‖x₀ - xStar‖) ‖x₀ - xStar‖))`,
`K' = if L₁ = 0 then 0 else Nat.ceil (max 0 (log ((2 L₁² ‖x₀ - xStar‖²) / (ζ² L₀²)) / (ζ μ)))`,
and `K₁ = Nat.ceil (max 0 ((2 L₀ / (ν μ)) log (‖x₀ - xStar‖² / ε)))`.
Then after `K = K₁ + K'` steps, `‖x (K + 1) - xStar‖² ≤ ε`. -/
theorem strongMono_alpha1_iter_complexity {L₀ L₁ μ ν ε : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hsm : IsStronglyMonotoneOperator μ F)
    {xStar : E} (hxStar : F xStar = 0) (hμ : 0 < μ) (hε : 0 < ε)
    (hν : 0 < ν) (hnu_eq : 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0) (x₀ : E) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    let ζ : ℝ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
    let kPrime : ℕ :=
      if L₁ = 0 then 0
      else Nat.ceil (max 0
        (Real.log ((2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)) / (ζ * μ)))
    let K : ℕ :=
      Nat.ceil (max 0 ((2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε))) + kPrime
    ‖x (K + 1) - xStar‖ ^ 2 ≤ ε := by
  intro γ x ζ kPrime K
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hk : x (K + 1) = xStar := Subsingleton.elim _ _
    rw [hk, sub_self, norm_zero, zero_pow two_ne_zero]
    exact hε.le
  · have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hμ (mu_le_L0_of_eq_zero hF hsm hxStar)
    have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
    have hexp2_pos : 0 < Real.exp (2 * ν) := Real.exp_pos _
    have h4ν_lt1 : 4 * ν < 1 := by nlinarith [sq_pos_of_pos hν, hexp2_pos]
    have hnu_ge_half : 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) = 1 / 2 := by linarith
    have hA_ge1 : 1 ≤ 1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
      have : 0 ≤ L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by positivity
      linarith
    have hζ_pos : 0 < ζ := div_pos hν (mul_pos hL₀_pos (by linarith))
    have hζ_le : ζ ≤ ν / L₀ := by
      refine div_le_div_of_nonneg_left hν.le hL₀_pos ?_
      exact le_mul_of_one_le_right hL₀_pos.le hA_ge1
    have hζμ_lt1 : ζ * μ < 1 := by
      have h1 : ζ * μ ≤ (ν / L₀) * L₀ :=
        mul_le_mul hζ_le (mu_le_L0_of_eq_zero hF hsm hxStar) hμ.le (by positivity)
      rw [div_mul_cancel₀ _ hL₀_pos.ne'] at h1
      linarith
    have hνμ_2L0_pos : 0 < ν * μ / (2 * L₀) := by positivity
    have hνμ_2L0_lt1 : ν * μ / (2 * L₀) < 1 := by
      rw [div_lt_one (by positivity)]
      have hμL : μ ≤ L₀ := mu_le_L0_of_eq_zero hF hsm hxStar
      nlinarith
    have hstep_tight : ∀ y : E,
        ‖extragradientStep F (γ y) (γ y) y - xStar‖ ^ 2 ≤
          (1 - γ y * μ) * ‖y - xStar‖ ^ 2 - (γ y ^ 2 / 2) * ‖F y‖ ^ 2 := fun y ↦ by
      have hden_pos : 0 < L₀ + L₁ * ‖F y‖ := by positivity
      have hγ_eq : γ y = ν / (L₀ + L₁ * ‖F y‖) := stepAlpha1_apply F ν L₀ L₁ y
      have hγ_pos : 0 < γ y := by rw [hγ_eq]; exact div_pos hν hden_pos
      have hmu_le : μ ≤ L₀ + L₁ * ‖F y‖ := by
        simpa [Real.rpow_one] using mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1 hF hsm y
      have hγμ_le : γ y * μ ≤ ν := by
        rw [hγ_eq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        exact mul_le_mul_of_nonneg_left hmu_le hν.le
      have hstep1 := extragradient_strongMono_oneStep hsm hxStar (γ y) hγ_pos.le hμ.le (x := y)
      have hlip_bound := stepAlpha1_sq_norm_sub_le hF hν.le y
      have hcoeff : 1 / 2 ≤ 1 - 2 * γ y * μ - ν ^ 2 * Real.exp (2 * ν) := by linarith
      have hquad : (γ y ^ 2 / 2) * ‖F y‖ ^ 2 ≤
          (1 - 2 * γ y * μ - ν ^ 2 * Real.exp (2 * ν)) * (γ y ^ 2 * ‖F y‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ γ y ^ 2 * ‖F y‖ ^ 2)
        linarith
      linarith [hstep1, hlip_bound, hquad]
    have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
      intro m
      induction m with
      | zero => simp [x]
      | succ j ih =>
        have h1 := hstep_tight (x j)
        have hden_pos : 0 < L₀ + L₁ * ‖F (x j)‖ := by positivity
        have hγ_pos : 0 < γ (x j) := by
          dsimp only [γ]; rw [stepAlpha1_apply]; exact div_pos hν hden_pos
        have hle1 : 1 - γ (x j) * μ ≤ 1 := by linarith [mul_pos hγ_pos hμ]
        have hnn : 0 ≤ γ (x j) ^ 2 / 2 * ‖F (x j)‖ ^ 2 := by positivity
        have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
          calc ‖x (j + 1) - xStar‖ ^ 2
              ≤ (1 - γ (x j) * μ) * ‖x j - xStar‖ ^ 2 - (γ (x j) ^ 2 / 2) * ‖F (x j)‖ ^ 2 := h1
            _ ≤ (1 - γ (x j) * μ) * ‖x j - xStar‖ ^ 2 := by linarith
            _ ≤ 1 * ‖x j - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
            _ = ‖x j - xStar‖ ^ 2 := one_mul _
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
    have hγ_ge_ζ : ∀ m : ℕ, ζ ≤ γ (x m) := fun m ↦ by
      have hFx_bound : ‖F (x m)‖ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
        have h2 := hF.norm_sub_le_exp xStar (x m)
        rw [hxStar, zero_sub, norm_neg, norm_zero, mul_zero, add_zero, norm_sub_rev] at h2
        have hm_le := hmono_dist m
        have hexp_le : Real.exp (L₁ * ‖x m - xStar‖) ≤ Real.exp (L₁ * ‖x₀ - xStar‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hL₁_nn)
        calc ‖F (x m)‖ ≤ L₀ * Real.exp (L₁ * ‖x m - xStar‖) * ‖x m - xStar‖ := h2
          _ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by gcongr
      dsimp only [γ, ζ]
      rw [stepAlpha1_apply]
      refine div_le_div_of_nonneg_left hν.le (by positivity) ?_
      have hden_le : L₀ + L₁ * ‖F (x m)‖ ≤
          L₀ + L₁ * (L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) := by gcongr
      exact hden_le.trans_eq (by ring)
    have hphase1 : ∀ m : ℕ, ‖x m - xStar‖ ^ 2 ≤ (1 - ζ * μ) ^ m * ‖x₀ - xStar‖ ^ 2 := by
      intro m
      induction m with
      | zero => simp [x]
      | succ j ih =>
        have h1 := hstep_tight (x j)
        have hnn : 0 ≤ γ (x j) ^ 2 / 2 * ‖F (x j)‖ ^ 2 := by positivity
        have hcoeff : 1 - γ (x j) * μ ≤ 1 - ζ * μ := by nlinarith [hγ_ge_ζ j]
        have h01 : 0 ≤ 1 - ζ * μ := by linarith
        calc ‖x (j + 1) - xStar‖ ^ 2
            ≤ (1 - γ (x j) * μ) * ‖x j - xStar‖ ^ 2 - (γ (x j) ^ 2 / 2) * ‖F (x j)‖ ^ 2 := h1
          _ ≤ (1 - γ (x j) * μ) * ‖x j - xStar‖ ^ 2 := by linarith
          _ ≤ (1 - ζ * μ) * ‖x j - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          _ ≤ (1 - ζ * μ) * ((1 - ζ * μ) ^ j * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih h01
          _ = (1 - ζ * μ) ^ (j + 1) * ‖x₀ - xStar‖ ^ 2 := by ring
    rcases eq_or_ne x₀ xStar with rfl | hx0_ne
    · have h_zero : ∀ m : ℕ, x m = x₀ := fun m ↦ by
        have h1 := hmono_dist m
        rw [sub_self, norm_zero] at h1
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
      rw [h_zero (K + 1), sub_self, norm_zero, zero_pow two_ne_zero]
      exact hε.le
    have hx0_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0_ne)
    have hγ_ge_phase2 : ∀ m : ℕ, kPrime ≤ m → ν / (2 * L₀) ≤ γ (x m) := by
      intro m hm
      by_cases hL₁0 : L₁ = 0
      · dsimp only [γ]
        rw [stepAlpha1_apply, hL₁0, zero_mul, add_zero]
        exact div_le_div_of_nonneg_left hν.le hL₀_pos (by linarith)
      · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁_nn (Ne.symm hL₁0)
        have hk_def : kPrime = Nat.ceil (max 0
            (Real.log ((2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)) / (ζ * μ))) := by
          simp [kPrime, hL₁0]
        have hFk_bound : ‖F (x m)‖ ^ 2 ≤ (2 / ζ ^ 2) * (1 - ζ * μ) ^ m * ‖x₀ - xStar‖ ^ 2 := by
          have hstep_m := hstep_tight (x m)
          have hγm_ge := hγ_ge_ζ m
          have h1 : (ζ ^ 2 / 2) * ‖F (x m)‖ ^ 2 ≤ (γ (x m) ^ 2 / 2) * ‖F (x m)‖ ^ 2 := by
            gcongr
          have h2 : (γ (x m) ^ 2 / 2) * ‖F (x m)‖ ^ 2 ≤ (1 - γ (x m) * μ) * ‖x m - xStar‖ ^ 2 := by
            have := sq_nonneg ‖x (m + 1) - xStar‖
            change ‖x (m + 1) - xStar‖ ^ 2 ≤
              (1 - γ (x m) * μ) * ‖x m - xStar‖ ^ 2 - (γ (x m) ^ 2 / 2) * ‖F (x m)‖ ^ 2 at hstep_m
            linarith
          have h3 : (1 - γ (x m) * μ) * ‖x m - xStar‖ ^ 2 ≤ 1 * ‖x m - xStar‖ ^ 2 := by
            have hden_pos : 0 < L₀ + L₁ * ‖F (x m)‖ := by positivity
            have hγ_pos : 0 < γ (x m) := by
              dsimp only [γ]; rw [stepAlpha1_apply]; exact div_pos hν hden_pos
            exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hγ_pos hμ]) (sq_nonneg _)
          have h4 : (ζ ^ 2 / 2) * ‖F (x m)‖ ^ 2 ≤ (1 - ζ * μ) ^ m * ‖x₀ - xStar‖ ^ 2 :=
            h1.trans (h2.trans (h3.trans (by simpa using hphase1 m)))
          have hmul := mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_two (sq_nonneg ζ))
          have hcancel : (2 / ζ ^ 2) * ((ζ ^ 2 / 2) * ‖F (x m)‖ ^ 2) = ‖F (x m)‖ ^ 2 := by
            field_simp [hζ_pos.ne']
          linarith [hcancel]
        have hpow_le_ratio : (1 - ζ * μ) ^ m ≤
            (ζ ^ 2 * L₀ ^ 2) / (2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
          have hk_real :
              Real.log ((2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)) / (ζ * μ) ≤
                (m : ℝ) := by
            have hm_cast : (kPrime : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            rw [hk_def] at hm_cast
            exact (le_max_right 0 _).trans ((Nat.le_ceil _).trans hm_cast)
          have hmul : Real.log ((2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)) ≤
              (m : ℝ) * (ζ * μ) := by
            rwa [div_le_iff₀ (mul_pos hζ_pos hμ)] at hk_real
          have hexp_le : (2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2) ≤
              Real.exp ((m : ℝ) * (ζ * μ)) := by
            have hlog_exp := Real.exp_le_exp.mpr hmul
            rwa [Real.exp_log (by positivity)] at hlog_exp
          have h1sub_le_exp : 1 - ζ * μ ≤ Real.exp (-(ζ * μ)) := by
            linarith [Real.add_one_le_exp (-(ζ * μ))]
          have hpow_exp : (1 - ζ * μ) ^ m ≤ Real.exp (-(ζ * μ)) ^ m :=
            pow_le_pow_left₀ (by linarith) h1sub_le_exp m
          have hexp_pow : Real.exp (-(ζ * μ)) ^ m = (Real.exp ((m : ℝ) * (ζ * μ)))⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]
            congr 1; ring
          rw [hexp_pow] at hpow_exp
          have hinv_le : (Real.exp ((m : ℝ) * (ζ * μ)))⁻¹ ≤
              (ζ ^ 2 * L₀ ^ 2) / (2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
            rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
            linarith [show 1 * (2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) =
                2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 by ring,
              (div_le_iff₀ (by positivity : 0 < ζ ^ 2 * L₀ ^ 2)).mp hexp_le]
          exact hpow_exp.trans hinv_le
        have hF_sq_le : ‖F (x m)‖ ^ 2 ≤ (L₀ / L₁) ^ 2 := by
          calc ‖F (x m)‖ ^ 2 ≤ (2 / ζ ^ 2) * (1 - ζ * μ) ^ m * ‖x₀ - xStar‖ ^ 2 := hFk_bound
            _ ≤ (2 / ζ ^ 2) * ((ζ ^ 2 * L₀ ^ 2) / (2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2)) *
                  ‖x₀ - xStar‖ ^ 2 := by gcongr
            _ = (L₀ / L₁) ^ 2 := by
                field_simp [hζ_pos.ne', hL₁_pos.ne', hx0_pos.ne']
        have hF_le : ‖F (x m)‖ ≤ L₀ / L₁ :=
          (sq_le_sq₀ (norm_nonneg _) (div_nonneg hL₀_pos.le hL₁_pos.le)).mp hF_sq_le
        have hL₁F_le : L₁ * ‖F (x m)‖ ≤ L₀ := by rwa [← le_div_iff₀' hL₁_pos]
        dsimp only [γ]
        rw [stepAlpha1_apply]
        exact div_le_div_of_nonneg_left hν.le (by positivity) (by linarith)
    have hphase2 : ∀ j : ℕ,
        ‖x (kPrime + j) - xStar‖ ^ 2 ≤ (1 - ν * μ / (2 * L₀)) ^ j * ‖x₀ - xStar‖ ^ 2 := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmono_dist kPrime) 2
      | succ m ih =>
        have h1 := hstep_tight (x (kPrime + m))
        have hγm := hγ_ge_phase2 (kPrime + m) (Nat.le_add_right _ _)
        have hcoeff : 1 - γ (x (kPrime + m)) * μ ≤ 1 - ν * μ / (2 * L₀) := by
          have : ν * μ / (2 * L₀) ≤ γ (x (kPrime + m)) * μ := by
            calc ν * μ / (2 * L₀) = (ν / (2 * L₀)) * μ := by ring
              _ ≤ γ (x (kPrime + m)) * μ := mul_le_mul_of_nonneg_right hγm hμ.le
          linarith
        have hnn : 0 ≤ γ (x (kPrime + m)) ^ 2 / 2 * ‖F (x (kPrime + m))‖ ^ 2 := by positivity
        have h01 : 0 ≤ 1 - ν * μ / (2 * L₀) := by linarith
        rw [show kPrime + (m + 1) = (kPrime + m) + 1 by omega]
        calc ‖x ((kPrime + m) + 1) - xStar‖ ^ 2
            ≤ (1 - γ (x (kPrime + m)) * μ) * ‖x (kPrime + m) - xStar‖ ^ 2 -
                (γ (x (kPrime + m)) ^ 2 / 2) * ‖F (x (kPrime + m))‖ ^ 2 := h1
          _ ≤ (1 - γ (x (kPrime + m)) * μ) * ‖x (kPrime + m) - xStar‖ ^ 2 := by linarith
          _ ≤ (1 - ν * μ / (2 * L₀)) * ‖x (kPrime + m) - xStar‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          _ ≤ (1 - ν * μ / (2 * L₀)) * ((1 - ν * μ / (2 * L₀)) ^ m * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih h01
          _ = (1 - ν * μ / (2 * L₀)) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2 := by ring
    set k₁ : ℕ := Nat.ceil (max 0 ((2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε)))
    have hK_eq : K + 1 = kPrime + (k₁ + 1) := by dsimp only [K, k₁]; omega
    rw [hK_eq]
    have hp2 := hphase2 (k₁ + 1)
    have h1sub_le_exp : 1 - ν * μ / (2 * L₀) ≤ Real.exp (-(ν * μ / (2 * L₀))) := by
      linarith [Real.add_one_le_exp (-(ν * μ / (2 * L₀)))]
    have hpow_le : (1 - ν * μ / (2 * L₀)) ^ (k₁ + 1) ≤ (1 - ν * μ / (2 * L₀)) ^ k₁ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k₁)
    have hpow_exp :
        (1 - ν * μ / (2 * L₀)) ^ k₁ ≤ Real.exp (-((k₁ : ℝ) * (ν * μ / (2 * L₀)))) := by
      calc (1 - ν * μ / (2 * L₀)) ^ k₁ ≤ Real.exp (-(ν * μ / (2 * L₀))) ^ k₁ :=
            pow_le_pow_left₀ (by linarith) h1sub_le_exp k₁
        _ = Real.exp (-((k₁ : ℝ) * (ν * μ / (2 * L₀)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hk1_ge : (2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤ (k₁ : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have hlog_le : Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤ (k₁ : ℝ) * (ν * μ / (2 * L₀)) := by
      have hmul := mul_le_mul_of_nonneg_right hk1_ge hνμ_2L0_pos.le
      rwa [show (2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε) * (ν * μ / (2 * L₀)) =
          Real.log (‖x₀ - xStar‖ ^ 2 / ε) by field_simp [hν.ne', hμ.ne', hL₀_pos.ne']] at hmul
    have hexp_bound : Real.exp (-((k₁ : ℝ) * (ν * μ / (2 * L₀)))) ≤ ε / ‖x₀ - xStar‖ ^ 2 := by
      have hneg : -((k₁ : ℝ) * (ν * μ / (2 * L₀))) ≤ Real.log (ε / ‖x₀ - xStar‖ ^ 2) := by
        have hlog_inv : Real.log (ε / ‖x₀ - xStar‖ ^ 2) = -Real.log (‖x₀ - xStar‖ ^ 2 / ε) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hexp := Real.exp_le_exp.mpr hneg
      rwa [Real.exp_log (div_pos hε (sq_pos_of_pos hx0_pos))] at hexp
    calc ‖x (kPrime + (k₁ + 1)) - xStar‖ ^ 2
        ≤ (1 - ν * μ / (2 * L₀)) ^ (k₁ + 1) * ‖x₀ - xStar‖ ^ 2 := hp2
      _ ≤ (1 - ν * μ / (2 * L₀)) ^ k₁ * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      _ ≤ Real.exp (-((k₁ : ℝ) * (ν * μ / (2 * L₀)))) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)
      _ ≤ (ε / ‖x₀ - xStar‖ ^ 2) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg _)
      _ = ε := div_mul_cancel₀ ε (sq_pos_of_pos hx0_pos).ne'

/-- **Counterexample to literal Corollary 3.3**:
on `E = ℝ` with `F(x) = L₀ * x` (`x_* = 0`), `L₁ = 1`, `x₀ = 20`, `A = 1 + 20 * exp(20)`,
`L₀ = (ν² / (800 * A²)) * exp(ν / A)`, `ε = 400 * exp(-ν)` where `1 - 4ν - 2ν² exp(2ν) = 0`,
all assumptions of Corollary 3.3 hold with `μ = L₀ > 0`, the literal Term I + Term II formula
evaluates to exactly `K = 3`, yet `‖x_{3+1} - 0‖² = x_4² > ε`. -/
theorem corStrongMono1_literal_disproof :
    ∃ (L₀ L₁ μ ν ε : ℝ) (F : ℝ → ℝ) (xStar x₀ : ℝ) (K : ℕ),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ IsStronglyMonotoneOperator μ F ∧
      F xStar = 0 ∧ 0 < μ ∧ 0 < ε ∧ 0 < ν ∧
      1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0 ∧
      let ζ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
      (K : ℝ) = (2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε) +
        (1 / (ζ * μ)) * Real.log ((2 * L₁ * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀)) ∧
      let γ := stepAlpha1 F ν L₀ L₁
      ε < ‖extragradientIter F γ γ x₀ (K + 1) - xStar‖ ^ 2 := by
  obtain ⟨ν, hν_pos, _, hν_eq⟩ := exists_root_corStrongMono1
  have hν_upper : 4 * ν < 1 := by
    nlinarith [sq_pos_of_pos hν_pos, Real.exp_pos (2 * ν)]
  have hν_lower : (1 / 6 : ℝ) < ν := by
    by_contra hle
    push Not at hle
    have hexp : Real.exp (2 * ν) ≤ 3 / 2 := by
      have h1 : 2 * ν ≤ 1 / 3 := by linarith
      have h2 : Real.exp (2 * ν) ≤ Real.exp (1 / 3) := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hsub := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        have hval := (abs_le.mp hsub).2
        norm_num [Finset.sum_range_succ, Nat.factorial] at hval
        linarith
      exact h2.trans h3
    have h4 : 4 * ν ≤ 2 / 3 := by linarith
    have h5 : 2 * ν ^ 2 * Real.exp (2 * ν) ≤ 2 * (1 / 6) ^ 2 * (3 / 2) := by
      have hsq : ν ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
      nlinarith
    linarith
  set x₀ : ℝ := 20
  set L₁ : ℝ := 1
  set A : ℝ := 1 + 20 * Real.exp 20
  have hA_gt : 1 < A := by
    have : 0 < Real.exp 20 := Real.exp_pos 20
    dsimp only [A]; linarith
  set L₀ : ℝ := (ν ^ 2 / (800 * A ^ 2)) * Real.exp (ν / A)
  have hL₀_pos : 0 < L₀ := by positivity
  have hL₀_ne : L₀ ≠ 0 := hL₀_pos.ne'
  let μ : ℝ := L₀
  set ε : ℝ := 400 * Real.exp (-ν)
  have hε_pos : 0 < ε := by positivity
  let F : ℝ → ℝ := fun y ↦ L₀ * y
  have hF_lip : IsAlphaSymL0L1 1 L₀ L₁ F := by
    have hL : IsAlphaSymL0L1 1 L₀ 0 F :=
      isAlphaSymL0L1_of_lipschitz zero_lt_one le_rfl hL₀_pos.le fun a b ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          show F a - F b = L₀ * (a - b) by dsimp only [F]; ring, abs_mul, abs_of_pos hL₀_pos]
    exact hL.mono le_rfl zero_le_one
  have hF_sm : IsStronglyMonotoneOperator μ F := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have : (a - b) * (F a - F b) = μ * (a - b) ^ 2 := by dsimp only [F, μ]; ring
    exact le_of_eq this.symm
  refine ⟨L₀, L₁, μ, ν, ε, F, 0, x₀, 3, hF_lip, hF_sm, by simp [F], hL₀_pos, hε_pos, hν_pos,
    hν_eq, ?_, ?_⟩
  · have hnorm_x0 : ‖x₀ - (0 : ℝ)‖ = 20 := by simp [x₀]
    set ζ : ℝ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - (0 : ℝ)‖) * ‖x₀ - (0 : ℝ)‖))
    have hζ_eq : ζ = ν / (L₀ * A) := by
      dsimp only [ζ, A, L₁]
      rw [hnorm_x0, one_mul, one_mul]
      ring_nf
    have hlog1 : Real.log (‖x₀ - (0 : ℝ)‖ ^ 2 / ε) = ν := by
      rw [hnorm_x0]
      have hrew : (20 : ℝ) ^ 2 / ε = Real.exp ν := by
        dsimp only [ε]
        rw [Real.exp_neg]
        field_simp
        norm_num
      rw [hrew, Real.log_exp]
    have hterm1 : (2 * L₀ / (ν * μ)) * Real.log (‖x₀ - (0 : ℝ)‖ ^ 2 / ε) = 2 := by
      rw [hlog1]
      dsimp only [μ]
      field_simp [hν_pos.ne', hL₀_ne]
    have hlog2 : Real.log ((2 * L₁ * ‖x₀ - (0 : ℝ)‖ ^ 2) / (ζ ^ 2 * L₀)) = ν / A := by
      rw [hnorm_x0, hζ_eq]
      have hrew : (2 * L₁ * (20 : ℝ) ^ 2) / ((ν / (L₀ * A)) ^ 2 * L₀) = Real.exp (ν / A) := by
        dsimp only [L₀, L₁]
        field_simp [hν_pos.ne', hA_gt.ne']
        norm_num
      rw [hrew, Real.log_exp]
    have hterm2 : (1 / (ζ * μ)) * Real.log ((2 * L₁ * ‖x₀ - (0 : ℝ)‖ ^ 2) / (ζ ^ 2 * L₀)) = 1 := by
      rw [hlog2, hζ_eq]
      dsimp only [μ]
      field_simp [hν_pos.ne', hL₀_ne, hA_gt.ne']
    rw [hterm1, hterm2]
    norm_num
  · have hstep_lin : ∀ z : ℝ,
        extragradientStep F (stepAlpha1 F ν L₀ L₁ z) (stepAlpha1 F ν L₀ L₁ z) z =
          (1 - ν / (1 + |z|) + (ν / (1 + |z|)) ^ 2) * z := fun z ↦ by
      have ht_eq : stepAlpha1 F ν L₀ L₁ z * L₀ = ν / (1 + |z|) := by
        rw [stepAlpha1_apply]
        have hFz : ‖F z‖ = L₀ * |z| := by
          rw [Real.norm_eq_abs, show F z = L₀ * z from rfl, abs_mul, abs_of_pos hL₀_pos]
        rw [hFz]
        dsimp only [L₁]
        have hden_ne : L₀ + 1 * (L₀ * |z|) ≠ 0 := by positivity
        field_simp [hL₀_ne, hden_ne]
      have h1 : extragradientMid F (stepAlpha1 F ν L₀ L₁ z) z =
          (1 - stepAlpha1 F ν L₀ L₁ z * L₀) * z := by
        rw [extragradientMid_apply, show F z = L₀ * z from rfl]
        dsimp only [smul_eq_mul]; ring
      rw [extragradientStep_apply, h1, show F ((1 - stepAlpha1 F ν L₀ L₁ z * L₀) * z) =
          L₀ * ((1 - stepAlpha1 F ν L₀ L₁ z * L₀) * z) from rfl]
      dsimp only [smul_eq_mul]
      rw [show z - stepAlpha1 F ν L₀ L₁ z * (L₀ * ((1 - stepAlpha1 F ν L₀ L₁ z * L₀) * z)) =
          (1 - stepAlpha1 F ν L₀ L₁ z * L₀ + (stepAlpha1 F ν L₀ L₁ z * L₀) ^ 2) * z by ring]
      rw [ht_eq]
    have hstep_pos : ∀ z : ℝ, 10 ≤ z →
        (1 - ν / 11) * z ≤
          extragradientStep F (stepAlpha1 F ν L₀ L₁ z) (stepAlpha1 F ν L₀ L₁ z) z := fun z hz ↦ by
      rw [hstep_lin z, abs_of_nonneg (by linarith)]
      have hdiv_le : ν / (1 + z) ≤ ν / 11 :=
        div_le_div_of_nonneg_left hν_pos.le (by norm_num) (by linarith)
      have h1 : (1 - ν / (1 + z)) * z ≤ (1 - ν / (1 + z) + (ν / (1 + z)) ^ 2) * z := by
        nlinarith [sq_nonneg (ν / (1 + z))]
      have h2 : (1 - ν / 11) * z ≤ (1 - ν / (1 + z)) * z := by nlinarith
      exact h2.trans h1
    set iter := extragradientIter F (stepAlpha1 F ν L₀ L₁) (stepAlpha1 F ν L₀ L₁) x₀
    have hcoeff_ge : (10 / 11 : ℝ) ≤ 1 - ν / 11 := by linarith
    have hx0_ge : (20 : ℝ) ≤ iter 0 := by simp [iter, x₀]
    have hx1_ge : (18 : ℝ) ≤ iter 1 := by
      have h := hstep_pos (iter 0) (by linarith)
      change _ ≤ iter 1 at h
      nlinarith
    have hx2_ge : (16 : ℝ) ≤ iter 2 := by
      have h := hstep_pos (iter 1) (by linarith)
      change _ ≤ iter 2 at h
      nlinarith
    have hx3_ge : (14 : ℝ) ≤ iter 3 := by
      have h := hstep_pos (iter 2) (by linarith)
      change _ ≤ iter 3 at h
      nlinarith
    have hx4_ge : (1 - ν / 11) ^ 4 * 20 ≤ iter 4 := by
      have h0 := hstep_pos (iter 0) (by linarith)
      have h1 := hstep_pos (iter 1) (by linarith)
      have h2 := hstep_pos (iter 2) (by linarith)
      have h3 := hstep_pos (iter 3) (by linarith)
      change _ ≤ iter 1 at h0
      change _ ≤ iter 2 at h1
      change _ ≤ iter 3 at h2
      change _ ≤ iter 4 at h3
      have h0eq : iter 0 = 20 := rfl
      rw [h0eq] at h0
      have h01 : 0 ≤ 1 - ν / 11 := by linarith
      calc (1 - ν / 11) ^ 4 * 20
          = (1 - ν / 11) * ((1 - ν / 11) * ((1 - ν / 11) * ((1 - ν / 11) * 20))) := by ring
        _ ≤ (1 - ν / 11) * ((1 - ν / 11) * ((1 - ν / 11) * iter 1)) := by gcongr
        _ ≤ (1 - ν / 11) * ((1 - ν / 11) * iter 2) := by gcongr
        _ ≤ (1 - ν / 11) * iter 3 := by gcongr
        _ ≤ iter 4 := h3
    have hpow8_gt : Real.exp (-ν) < (1 - ν / 11) ^ 8 := by
      have hexp_le : Real.exp (-ν) ≤ 1 - ν + ν ^ 2 / 2 + 2 / 9 * ν ^ 3 := by
        have hsub := Real.exp_bound (x := -ν) (n := 3) (by
          rw [abs_neg, abs_of_pos hν_pos]; linarith) (by norm_num)
        have hup := (abs_le.mp hsub).2
        norm_num [Finset.sum_range_succ, Nat.factorial] at hup
        rw [abs_of_pos hν_pos] at hup
        nlinarith
      have hlow8 : 1 - 8 * (ν / 11) ≤ (1 - ν / 11) ^ 8 := by
        have h1 := one_add_mul_le_pow (a := -(ν / 11)) (by linarith) 8
        linarith
      have hnu2_le : ν ^ 2 ≤ (1 / 4 : ℝ) * ν := by nlinarith
      have hnu3_le : ν ^ 3 ≤ (1 / 16 : ℝ) * ν := by nlinarith
      nlinarith
    have h4_sq : ε < iter 4 ^ 2 := by
      have hpos : 0 ≤ (1 - ν / 11) ^ 4 * 20 := by
        have : 0 ≤ 1 - ν / 11 := by linarith
        positivity
      have hsq : ((1 - ν / 11) ^ 4 * 20) ^ 2 ≤ iter 4 ^ 2 :=
        pow_le_pow_left₀ hpos hx4_ge 2
      have hrew : ((1 - ν / 11) ^ 4 * 20) ^ 2 = 400 * (1 - ν / 11) ^ 8 := by ring
      rw [hrew] at hsq
      dsimp only [ε]
      nlinarith
    simpa [iter, sub_zero, Real.norm_eq_abs, sq_abs] using h4_sq

end StronglyMonotoneCorollary

end Papers.arxiv_2510_22421
