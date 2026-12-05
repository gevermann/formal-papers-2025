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

import Papers.arxiv_2510_22421.OneStep
import Papers.arxiv_2510_22421.PropEquiv

/-!
# Strongly Monotone Convergence Guarantees (Theorems 3.2 and 3.4, `arXiv:2510.22421`)

Formalizes Section 3.1 and Appendix D.2 of Sayantan Choudhury and
Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*
(`arXiv:2510.22421`).

## Main declarations

- **Theorem 3.2**:
  `Papers.arxiv_2510_22421.strongMono_alpha1_rate`, proving linear convergence
  `‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - ζ * μ) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2` where
  `ζ = ν / (L₀ * (1 + L₁ * exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))`
  for `1`-symmetric `(L₀, L₁)`-Lipschitz `μ`-strongly monotone operators on any real inner
  product space.
- **Theorem 3.4**:
  `Papers.arxiv_2510_22421.strongMono_alpha01_rate`, proving linear convergence for `α ∈ (0, 1)`.

## Source correspondence

- Theorem 3.2: `strongMono_alpha1_rate`.
- Theorem 3.4: `strongMono_alpha01_rate`.

## Formalization Notes

None in this module (see `StronglyMonotoneCor.lean` and `README.md#formalization-notes` for
Corollary 3.3).
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

section StronglyMonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma strongMono_alpha1_oneStep_core [Nontrivial E] {L₀ L₁ μ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hsm : IsStronglyMonotoneOperator μ F)
    {xStar : E} (hxStar : F xStar = 0) (hμ : 0 < μ) (hν : 0 < ν)
    (hnu_ineq : 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν)) (x : E) :
    let γ := stepAlpha1 F ν L₀ L₁ x
    let xNext := extragradientStep F γ γ x
    0 < L₀ ∧ 0 < γ ∧ γ * μ < 1 ∧
      ‖xNext - xStar‖ ^ 2 ≤ (1 - γ * μ) * ‖x - xStar‖ ^ 2 := by
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hμ (mu_le_L0_of_eq_zero hF hsm hxStar)
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hden_pos : 0 < L₀ + L₁ * ‖F x‖ := by positivity
  set γ : ℝ := stepAlpha1 F ν L₀ L₁ x
  have hγ_eq : γ = ν / (L₀ + L₁ * ‖F x‖) := stepAlpha1_apply F ν L₀ L₁ x
  have hγ_pos : 0 < γ := by rw [hγ_eq]; exact div_pos hν hden_pos
  have hmu_le : μ ≤ L₀ + L₁ * ‖F x‖ := by
    simpa [Real.rpow_one] using mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1 hF hsm x
  have hγμ_le : γ * μ ≤ ν := by
    rw [hγ_eq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hmu_le hν.le
  have hexp_pos : 0 < Real.exp (2 * ν) := Real.exp_pos _
  have hν_lt_half : 2 * ν < 1 := by nlinarith [sq_pos_of_pos hν, hexp_pos]
  have hγμ_lt1 : γ * μ < 1 := lt_of_le_of_lt hγμ_le (by linarith)
  have hstep1 := extragradient_strongMono_oneStep hsm hxStar γ hγ_pos.le hμ.le (x := x)
  have hlip_bound := stepAlpha1_sq_norm_sub_le hF hν.le x
  have hquad : 0 ≤ (1 - 2 * γ * μ - ν ^ 2 * Real.exp (2 * ν)) * (γ ^ 2 * ‖F x‖ ^ 2) := by
    have hcoeff : 0 ≤ 1 - 2 * γ * μ - ν ^ 2 * Real.exp (2 * ν) := by linarith
    exact mul_nonneg hcoeff (by positivity)
  refine ⟨hL₀_pos, hγ_pos, hγμ_lt1, ?_⟩
  linarith [hstep1, hlip_bound, hquad]

/-- **Theorem 3.2**: for any `μ`-strongly monotone and
`1`-symmetric `(L₀, L₁)`-Lipschitz operator `F : E → E` on a real inner product space with root
`F xStar = 0`, extragradient with `γ_k = ω_k = ν / (L₀ + L₁ ‖F x_k‖)` where `ν > 0` satisfies
`1 - 2ν - ν² exp(2ν) = 0` achieves linear convergence
`‖x_{k+1} - xStar‖² ≤ (1 - ζ μ) ^ (k + 1) * ‖x₀ - xStar‖²`. -/
theorem strongMono_alpha1_rate {L₀ L₁ μ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hsm : IsStronglyMonotoneOperator μ F)
    {xStar : E} (hxStar : F xStar = 0) (hμ : 0 < μ)
    (hν : 0 < ν) (hnu_eq : 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) = 0) (x₀ : E) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    let ζ : ℝ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
    ∀ k : ℕ, ‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - ζ * μ) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  intro γ x ζ
  rcases subsingleton_or_nontrivial E with hsub | _
  · intro k
    have hk : x (k + 1) = xStar := Subsingleton.elim _ _
    have h0 : x₀ = xStar := Subsingleton.elim _ _
    simp [hk, h0]
  · have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hμ (mu_le_L0_of_eq_zero hF hsm hxStar)
    have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
    have hA_ge1 : 1 ≤ 1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
      have : 0 ≤ L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by positivity
      linarith
    have hζ_pos : 0 < ζ := div_pos hν (mul_pos hL₀_pos (by linarith))
    have hζ_le : ζ ≤ ν / L₀ := by
      refine div_le_div_of_nonneg_left hν.le hL₀_pos ?_
      exact le_mul_of_one_le_right hL₀_pos.le hA_ge1
    have hexp2_pos : 0 < Real.exp (2 * ν) := Real.exp_pos _
    have h2ν_lt1 : 2 * ν < 1 := by nlinarith [sq_pos_of_pos hν, hexp2_pos]
    have hζμ_lt1 : ζ * μ < 1 := by
      have h1 : ζ * μ ≤ (ν / L₀) * L₀ :=
        mul_le_mul hζ_le (mu_le_L0_of_eq_zero hF hsm hxStar) hμ.le (by positivity)
      rw [div_mul_cancel₀ _ hL₀_pos.ne'] at h1
      linarith
    have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
      intro m
      induction m with
      | zero => simp [x]
      | succ j ih =>
        have hstep := strongMono_alpha1_oneStep_core hF hsm hxStar hμ hν (by linarith) (x j)
        have h1 : 1 - stepAlpha1 F ν L₀ L₁ (x j) * μ ≤ 1 := by
          linarith [mul_pos hstep.2.1 hμ]
        have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
          have hstep_m := hstep.2.2.2
          change ‖x (j + 1) - xStar‖ ^ 2 ≤ (1 - γ (x j) * μ) * ‖x j - xStar‖ ^ 2 at hstep_m
          exact hstep_m.trans (mul_le_of_le_one_left (sq_nonneg _) h1)
        have hnorm_le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        exact hnorm_le.trans ih
    have hstep_rate : ∀ m : ℕ, ‖x (m + 1) - xStar‖ ^ 2 ≤ (1 - ζ * μ) * ‖x m - xStar‖ ^ 2 := by
      intro m
      have hstep := strongMono_alpha1_oneStep_core hF hsm hxStar hμ hν (by linarith) (x m)
      have hFx_bound : ‖F (x m)‖ ≤
          L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
        have h2 := hF.norm_sub_le_exp xStar (x m)
        rw [hxStar, zero_sub, norm_neg, norm_zero, mul_zero, add_zero, norm_sub_rev] at h2
        have hm_le := hmono_dist m
        have hexp_le : Real.exp (L₁ * ‖x m - xStar‖) ≤ Real.exp (L₁ * ‖x₀ - xStar‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hL₁_nn)
        calc ‖F (x m)‖ ≤ L₀ * Real.exp (L₁ * ‖x m - xStar‖) * ‖x m - xStar‖ := h2
          _ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by gcongr
      have hγm_ge : ζ ≤ γ (x m) := by
        dsimp only [γ, ζ]
        rw [stepAlpha1_apply]
        refine div_le_div_of_nonneg_left hν.le (by positivity) ?_
        have hden_le : L₀ + L₁ * ‖F (x m)‖ ≤
            L₀ + L₁ * (L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) := by gcongr
        exact hden_le.trans_eq (by ring)
      have hcoeff : 1 - γ (x m) * μ ≤ 1 - ζ * μ := by nlinarith
      exact hstep.2.2.2.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
    intro k
    induction k with
    | zero => simpa [x] using hstep_rate 0
    | succ m ih =>
      have h1 := hstep_rate (m + 1)
      have h01 : 0 ≤ 1 - ζ * μ := by linarith
      calc ‖x (m + 2) - xStar‖ ^ 2
          ≤ (1 - ζ * μ) * ‖x (m + 1) - xStar‖ ^ 2 := h1
        _ ≤ (1 - ζ * μ) * ((1 - ζ * μ) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih h01
        _ = (1 - ζ * μ) ^ (m + 2) * ‖x₀ - xStar‖ ^ 2 := by ring

/-- **Theorem 3.4**: for `α ∈ (0, 1)`,
`μ`-strongly monotone and `α`-symmetric `(L₀, L₁)`-Lipschitz `F : E → E` with `F xStar = 0`,
extragradient with `γ_k = ω_k = stepStrongMono01 F ν α L₀ L₁ x_k` where `ν ∈ (0, 1)` satisfies
`1 - ν - ν² = 0` achieves linear convergence. -/
theorem strongMono_alpha01_rate {α L₀ L₁ μ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (hsm : IsStronglyMonotoneOperator μ F)
    {xStar : E} (hxStar : F xStar = 0) (hμ : 0 < μ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hnu_eq : 1 - ν - ν ^ 2 = 0) (x₀ : E) :
    let γ : E → ℝ := stepStrongMono01 F ν α L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    let denom : ℝ :=
      2 * propK0 α L₀ +
        (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖
    ∀ k : ℕ, ‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - ν * μ / denom) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  intro γ x denom
  rcases subsingleton_or_nontrivial E with hsub | _
  · intro k
    have hk : x (k + 1) = xStar := Subsingleton.elim _ _
    have h0 : x₀ = xStar := Subsingleton.elim _ _
    simp [hk, h0]
  · have hα0 : 0 < α := hF.alpha_pos
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hμ (mu_le_L0_of_eq_zero hF hsm hxStar)
    have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
    have hK0_pos : 0 < propK0 α L₀ := by
      rw [propK0_def]
      have h2 : 0 < (2 : ℝ) ^ (α ^ 2 / (1 - α)) := Real.rpow_pos_of_pos two_pos _
      exact mul_pos hL₀_pos (by linarith)
    have hK1_nn : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁_nn
    have hK2_nn : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hL₁_nn
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hstep_one : ∀ y : E,
        0 < γ y ∧ γ y * μ < 1 ∧
          ‖extragradientStep F (γ y) (γ y) y - xStar‖ ^ 2 ≤ (1 - γ y * μ) * ‖y - xStar‖ ^ 2 := by
      intro y
      set d : ℝ := 2 * propK0 α L₀ +
        (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) * ‖F y‖ ^ α
      have hd_pos : 0 < d := by positivity
      have hγ_eq : γ y = ν / d := stepStrongMono01_apply F ν α L₀ L₁ y
      have hγ_pos : 0 < γ y := by rw [hγ_eq]; exact div_pos hν0 hd_pos
      have hμK0 : μ ≤ propK0 α L₀ := mu_le_propK0_of_eq_zero hF hα1 hsm hxStar
      have h2μ_d : 2 * μ ≤ d := by
        have : 0 ≤ (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) * ‖F y‖ ^ α := by
          positivity
        linarith
      have hγμ_le : γ y * μ ≤ ν / 2 := by
        rw [hγ_eq, div_mul_eq_mul_div, div_le_div_iff₀ hd_pos zero_lt_two]
        nlinarith [hν0.le]
      have hγμ_lt1 : γ y * μ < 1 := lt_of_le_of_lt hγμ_le (by linarith)
      have hstep1 := extragradient_strongMono_oneStep hsm hxStar (γ y) hγ_pos.le hμ.le (x := y)
      set yHat := extragradientMid F (γ y) y
      have hdiff_norm : y - yHat = γ y • F y := by simp [yHat]
      have hlip := hF.norm_sub_le_alpha hα1 y yHat
      rw [hdiff_norm, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hlip
      have hA_le : γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α) ≤ ν / 2 := by
        have h1 : propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α ≤ d / 2 := by
          have : 0 ≤ 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α := by positivity
          dsimp only [d]; linarith
        calc γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α)
            = (ν / d) * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α) := by rw [hγ_eq]
          _ ≤ (ν / d) * (d / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ν / 2 := by field_simp [hd_pos.ne']
      have hB_le : γ y ^ (1 / (1 - α)) * propK2 α L₁ * ‖F y‖ ^ (α / (1 - α)) ≤ ν / 2 := by
        have hbase_le : γ y * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α ≤ ν / (2 ^ (1 - α)) := by
          have h1 : 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α ≤ d := by
            have : 0 ≤ 2 * propK0 α L₀ + 2 * propK1 α L₁ * ‖F y‖ ^ α := by positivity
            dsimp only [d]; linarith
          have h2 : γ y * (2 ^ (1 - α) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α) ≤ ν := by
            calc γ y * (2 ^ (1 - α) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α)
                = (ν / d) * (2 ^ (1 - α) * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α) := by rw [hγ_eq]
              _ ≤ (ν / d) * d := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ν := div_mul_cancel₀ ν hd_pos.ne'
          have hpow2_pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos two_pos _
          rw [le_div_iff₀ hpow2_pos]
          linarith
        have hrpow := Real.rpow_le_rpow (by positivity) hbase_le (one_div_pos.mpr h1a).le
        have hlhs_eq : (γ y * propK2 α L₁ ^ (1 - α) * ‖F y‖ ^ α) ^ (1 / (1 - α)) =
            γ y ^ (1 / (1 - α)) * propK2 α L₁ * ‖F y‖ ^ (α / (1 - α)) := by
          rw [Real.mul_rpow (mul_nonneg hγ_pos.le (by positivity)) (by positivity),
            Real.mul_rpow hγ_pos.le (by positivity), ← Real.rpow_mul hK2_nn,
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h1a.ne', Real.rpow_one]
          congr 2
          ring
        have hrhs_eq : (ν / (2 : ℝ) ^ (1 - α)) ^ (1 / (1 - α)) = ν ^ (1 / (1 - α)) / 2 := by
          rw [Real.div_rpow hν0.le (by positivity), ← Real.rpow_mul two_pos.le,
            mul_one_div_cancel h1a.ne', Real.rpow_one]
        rw [hlhs_eq, hrhs_eq] at hrpow
        have hν_pow : ν ^ (1 / (1 - α)) ≤ ν := by
          have hge1 : 1 ≤ 1 / (1 - α) := (one_le_div h1a).mpr (by linarith)
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hν0 hν1.le hge1
        exact hrpow.trans (div_le_div_of_nonneg_right hν_pow zero_le_two)
      have hcomb_eq : γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α +
          propK2 α L₁ * (γ y * ‖F y‖) ^ (α / (1 - α))) =
          γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α) +
            γ y ^ (1 / (1 - α)) * propK2 α L₁ * ‖F y‖ ^ (α / (1 - α)) := by
        have hpow_g : γ y * (γ y ^ (α / (1 - α))) = γ y ^ (1 / (1 - α)) := by
          calc γ y * γ y ^ (α / (1 - α))
              = γ y ^ (1 : ℝ) * γ y ^ (α / (1 - α)) := by rw [Real.rpow_one]
            _ = γ y ^ (1 + α / (1 - α)) := (Real.rpow_add hγ_pos _ _).symm
            _ = γ y ^ (1 / (1 - α)) := by congr 1; field_simp [h1a.ne']; ring
        rw [Real.mul_rpow hγ_pos.le (norm_nonneg _)]
        calc γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α +
                propK2 α L₁ * (γ y ^ (α / (1 - α)) * ‖F y‖ ^ (α / (1 - α))))
            = γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α) +
                (γ y * γ y ^ (α / (1 - α))) * propK2 α L₁ * ‖F y‖ ^ (α / (1 - α)) := by ring
          _ = γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α) +
                γ y ^ (1 / (1 - α)) * propK2 α L₁ * ‖F y‖ ^ (α / (1 - α)) := by rw [hpow_g]
      have hsum_le : γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α +
          propK2 α L₁ * (γ y * ‖F y‖) ^ (α / (1 - α))) ≤ ν := by
        rw [hcomb_eq]; linarith
      have hlip_sq : γ y ^ 2 * ‖F y - F yHat‖ ^ 2 ≤ γ y ^ 2 * ν ^ 2 * ‖F y‖ ^ 2 := by
        have h1 : γ y * ‖F y - F yHat‖ ≤ ν * (γ y * ‖F y‖) := by
          calc γ y * ‖F y - F yHat‖
              ≤ γ y * ((propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α +
                  propK2 α L₁ * (γ y * ‖F y‖) ^ (α / (1 - α))) * (γ y * ‖F y‖)) :=
                mul_le_mul_of_nonneg_left hlip hγ_pos.le
            _ = (γ y * (propK0 α L₀ + propK1 α L₁ * ‖F y‖ ^ α +
                  propK2 α L₁ * (γ y * ‖F y‖) ^ (α / (1 - α)))) * (γ y * ‖F y‖) := by ring
            _ ≤ ν * (γ y * ‖F y‖) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (γ y * ‖F y - F yHat‖) ^ 2 = γ y ^ 2 * ‖F y - F yHat‖ ^ 2 by ring,
          show (ν * (γ y * ‖F y‖)) ^ 2 = γ y ^ 2 * ν ^ 2 * ‖F y‖ ^ 2 by ring]
      have hcoeff : 0 ≤ 1 - 2 * γ y * μ - ν ^ 2 := by linarith
      have hquad : 0 ≤ (1 - 2 * γ y * μ - ν ^ 2) * (γ y ^ 2 * ‖F y‖ ^ 2) :=
        mul_nonneg hcoeff (by positivity)
      exact ⟨hγ_pos, hγμ_lt1, by linarith⟩
    have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
      intro m
      induction m with
      | zero => simp [x]
      | succ j ih =>
        have h1 := hstep_one (x j)
        have hle1 : 1 - γ (x j) * μ ≤ 1 := by linarith [mul_pos h1.1 hμ]
        have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 :=
          h1.2.2.trans (mul_le_of_le_one_left (sq_nonneg _) hle1)
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
    have hdenom_pos : 0 < denom := by
      have ha_nn : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
        alphaNormBound_nonneg hα1.le hF.L₀_nonneg hL₁_nn (norm_nonneg _)
      positivity
    have hrate_lt1 : ν * μ / denom < 1 := by
      rw [div_lt_one hdenom_pos]
      have hμK0 : μ ≤ propK0 α L₀ := mu_le_propK0_of_eq_zero hF hα1 hsm hxStar
      have ha_nn : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
        alphaNormBound_nonneg hα1.le hF.L₀_nonneg hL₁_nn (norm_nonneg _)
      have hnn : 0 ≤ (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := by positivity
      nlinarith [hν0.le, hν1.le, hμ.le]
    have hstep_rate : ∀ m : ℕ,
        ‖x (m + 1) - xStar‖ ^ 2 ≤ (1 - ν * μ / denom) * ‖x m - xStar‖ ^ 2 := by
      intro m
      have h1 := hstep_one (x m)
      have hFx_bound : ‖F (x m)‖ ^ α ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := by
        have hm_le := hmono_dist m
        have hlip := hF.norm_sub_le_alpha hα1 xStar (x m)
        rw [hxStar, zero_sub, norm_neg, norm_zero, Real.zero_rpow hα0.ne', mul_zero, add_zero,
          norm_sub_rev xStar] at hlip
        have hF_le : ‖F (x m)‖ ≤
            (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) * ‖x₀ - xStar‖ := by
          have h1' : propK0 α L₀ + propK2 α L₁ * ‖x m - xStar‖ ^ (α / (1 - α)) ≤
              propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α)) := by
            gcongr
          calc ‖F (x m)‖
              ≤ (propK0 α L₀ + propK2 α L₁ * ‖x m - xStar‖ ^ (α / (1 - α))) *
                  ‖x m - xStar‖ := hlip
            _ ≤ (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) *
                  ‖x₀ - xStar‖ := by gcongr
        have hrpow := Real.rpow_le_rpow (norm_nonneg _) hF_le hα0.le
        rwa [Real.mul_rpow (by positivity) (norm_nonneg _), ← alphaNormBound_def] at hrpow
      have hγm_ge : ν / denom ≤ γ (x m) := by
        dsimp only [γ, denom]
        rw [stepStrongMono01_apply]
        refine div_le_div_of_nonneg_left hν0.le (by positivity) ?_
        gcongr
      have hcoeff : 1 - γ (x m) * μ ≤ 1 - ν * μ / denom := by
        have : ν * μ / denom ≤ γ (x m) * μ := by
          calc ν * μ / denom = (ν / denom) * μ := by ring
            _ ≤ γ (x m) * μ := mul_le_mul_of_nonneg_right hγm_ge hμ.le
        linarith
      exact h1.2.2.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
    intro k
    induction k with
    | zero => simpa [x] using hstep_rate 0
    | succ m ih =>
      have h1 := hstep_rate (m + 1)
      have h01 : 0 ≤ 1 - ν * μ / denom := by linarith
      calc ‖x (m + 2) - xStar‖ ^ 2
          ≤ (1 - ν * μ / denom) * ‖x (m + 1) - xStar‖ ^ 2 := h1
        _ ≤ (1 - ν * μ / denom) * ((1 - ν * μ / denom) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih h01
        _ = (1 - ν * μ / denom) ^ (m + 2) * ‖x₀ - xStar‖ ^ 2 := by ring

end StronglyMonotone

end Papers.arxiv_2510_22421
