module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/


public import Papers.arxiv_2505_03506.ScalarRecurrence

/-!
# Global Forward Euler Discretization Error

Formalization of Theorem 1 (`\label{thm:convergence}`, `Complexity.tex`, Section 3, lines 422–522)
from Chen–Kelley–Wang (`arXiv:2505.03506`) under standard Lean axioms.

## Main declarations

- `forwardEuler_discretization_error` (Theorem 1).

## Source correspondence

- `Complexity.tex`, Section 3 (`\label{thm:convergence}`,
  lines 422–522): `forwardEuler_discretization_error`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2505_03506

/-! ### 1. Global Forward Euler Discretization Error (Theorem 1) -/

section DiscretizationError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma stepCountCondition_delta_bound {μ α β δ M T : ℝ} {K : ℕ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hM : 0 < M)
    (hT : 0 < T) (hK : stepCountCondition μ α β δ M T K) :
    discretizationConst μ α β M * (T / (K : ℝ)) ^ α ≤ δ := by
  let cE := discretizationConst μ α β M
  have hcE : 0 < cE := discretizationConst_pos hμ hβ hM
  have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le hT hK.1
  have hK4 : cE ^ (1 / α) * T / δ ^ (1 / α) ≤ (K : ℝ) := hK.2.2.2.1
  have hpow := Real.rpow_le_rpow (by positivity) hK4 hα.le
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hcE.le _) hT.le,
    ← Real.rpow_mul hcE.le, ← Real.rpow_mul hδ.le,
    one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hmul : cE * T ^ α ≤ (K : ℝ) ^ α * δ := (div_le_iff₀ hδ).mp hpow
  rw [Real.div_rpow hT.le hK_pos.le α, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hK_pos α)]
  linarith

private lemma stepCountCondition_last_bound {μ α β δ M T : ℝ} {K : ℕ}
    (hμ : 0 < μ) (hβ : 0 < β) (hM : 0 < M)
    (hT : 0 < T) (hK : stepCountCondition μ α β δ M T K) :
    2 * (K : ℝ) * (β ^ 2 * (discretizationConst μ α β M) ^ (2 * α) *
      (T / (K : ℝ)) ^ (2 + 2 * α ^ 2)) ≤
      (discretizationConst μ α β M * (T / (K : ℝ)) ^ α) ^ 2 := by
  let cE := discretizationConst μ α β M
  let d := holderExponentDenom α
  let τ := T / (K : ℝ)
  have hcE : 0 < cE := discretizationConst_pos hμ hβ hM
  have hd : 0 < d := holderExponentDenom_pos α
  have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le hT hK.1
  have hτ_pos : 0 < τ := div_pos hT hK_pos
  have hKτ : (K : ℝ) * τ = T := mul_div_cancel₀ T hK_pos.ne'
  have hK5 : (2 * β ^ 2) ^ (1 / d) * T ^ (1 + 1 / d) / cE ^ (2 * (1 - α) / d) ≤ (K : ℝ) :=
    hK.2.2.2.2
  have hpow := Real.rpow_le_rpow (by positivity) hK5 hd.le
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hT.le, ← Real.rpow_mul hcE.le] at hpow
  have hd1 : (1 / d) * d = 1 := one_div_mul_cancel hd.ne'
  have hd2 : (1 + 1 / d) * d = d + 1 := by
    calc (1 + 1 / d) * d = 1 * d + (1 / d) * d := add_mul 1 (1 / d) d
      _ = d + 1 := by rw [one_mul, hd1]
  have hd3 : (2 * (1 - α) / d) * d = 2 * (1 - α) := div_mul_cancel₀ _ hd.ne'
  rw [hd1, hd2, hd3, Real.rpow_one] at hpow
  have hmul_cE : 2 * β ^ 2 * T ^ (d + 1) ≤ (K : ℝ) ^ d * cE ^ (2 * (1 - α)) :=
    (div_le_iff₀ (by positivity)).mp hpow
  have hτ_d : τ ^ d = T ^ d / (K : ℝ) ^ d := Real.div_rpow hT.le hK_pos.le d
  have hT_d1 : T ^ (d + 1) = T * T ^ d := by
    rw [Real.rpow_add hT d 1, Real.rpow_one, mul_comm]
  have hcore : 2 * β ^ 2 * T * τ ^ d ≤ cE ^ (2 * (1 - α)) := by
    rw [hτ_d, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc 2 * β ^ 2 * T * T ^ d = 2 * β ^ 2 * (T * T ^ d) := by ring
      _ = 2 * β ^ 2 * T ^ (d + 1) := by rw [hT_d1]
      _ ≤ (K : ℝ) ^ d * cE ^ (2 * (1 - α)) := hmul_cE
      _ = cE ^ (2 * (1 - α)) * (K : ℝ) ^ d := mul_comm _ _
  have h_exp_τ : τ ^ (2 + 2 * α ^ 2) = τ * (τ ^ d * τ ^ (2 * α)) := by
    have h1 : (2 : ℝ) + 2 * α ^ 2 = 1 + (d + 2 * α) := by
      dsimp [d]; rw [holderExponentDenom_def]; ring
    rw [h1, Real.rpow_add hτ_pos 1 (d + 2 * α), Real.rpow_one, Real.rpow_add hτ_pos d (2 * α)]
  have h_exp_cE : cE ^ (2 : ℝ) = cE ^ (2 * (1 - α)) * cE ^ (2 * α) := by
    have h1 : (2 : ℝ) = 2 * (1 - α) + 2 * α := by ring
    conv_lhs => rw [h1]
    exact Real.rpow_add hcE (2 * (1 - α)) (2 * α)
  calc 2 * (K : ℝ) * (β ^ 2 * cE ^ (2 * α) * τ ^ (2 + 2 * α ^ 2))
      = 2 * ((K : ℝ) * τ) * β ^ 2 * cE ^ (2 * α) * (τ ^ d * τ ^ (2 * α)) := by
          rw [h_exp_τ]; ring
    _ = (2 * β ^ 2 * T * τ ^ d) * (cE ^ (2 * α) * τ ^ (2 * α)) := by
          rw [hKτ]; ring
    _ ≤ cE ^ (2 * (1 - α)) * (cE ^ (2 * α) * τ ^ (2 * α)) :=
          mul_le_mul_of_nonneg_right hcore (by positivity)
    _ = (cE ^ (2 * (1 - α)) * cE ^ (2 * α)) * (τ ^ α) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hτ_pos.le]; ring_nf
    _ = (cE * τ ^ α) ^ 2 := by
          rw [← h_exp_cE, Real.rpow_two, Real.rpow_two, mul_pow]

/-- **Theorem 1**: Global forward Euler discretization error bound
on `[0, T]` with `K` uniform time steps `τ = T / K` under `StrongConvexGradientAssumptions` and
`stepCountCondition`. -/
theorem forwardEuler_discretization_error {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ)
    {u₀ : H} {u : ℝ → H} (hu : IsGradientFlowSolution f u₀ u)
    {M : ℝ} (hM : 0 < M) (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {K : ℕ} (hK : stepCountCondition μ α β δ M T K)
    {l : ℕ} (hl : l ≤ K) :
    ‖gradientDescentIterate f (T / K) u₀ l - u ((T / K) * l)‖ ≤
      discretizationConst μ α β M * (T / K) ^ α := by
  let cE := discretizationConst μ α β M
  let τ := T / (K : ℝ)
  have hcE : 0 < cE := discretizationConst_pos h.mu_pos h.beta_pos hM
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [gradientDescentIterate_zero_step, hu.apply_zero, Real.zero_rpow h.alpha_pos.ne']
  · have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le hT_pos hK.1
    have hτ_pos : 0 < τ := div_pos hT_pos hK_pos
    have h4μτ : 4 * μ * τ ≤ 1 := by
      have h1 : 4 * μ * τ = (4 * μ * T) / (K : ℝ) := by dsimp [τ]; ring
      rw [h1]
      exact div_le_one_of_le₀ hK.2.1 hK_pos.le
    have hμτ_pos : 0 < μ * τ := mul_pos h.mu_pos hτ_pos
    have hμτ_le : μ * τ ≤ 1 / 4 := by linarith
    have hτ_δ : τ ≤ δ / M := by
      have h1 : M * T ≤ (K : ℝ) * δ := (div_le_iff₀ h.delta_pos).mp hK.2.2.1
      exact (div_le_div_iff₀ hK_pos hM).mpr (by linarith)
    let C := cE * τ ^ α
    let B := β ^ 2 * cE ^ (2 * α) * τ ^ (2 + 2 * α ^ 2)
    have hC_pos : 0 < C := mul_pos hcE (Real.rpow_pos_of_pos hτ_pos α)
    have hB_nonneg : 0 ≤ B := by positivity
    have hC_δ : C ≤ δ :=
      stepCountCondition_delta_bound h.mu_pos h.alpha_pos h.beta_pos h.delta_pos hM hT_pos hK
    have hKB : 2 * (K : ℝ) * B ≤ C ^ 2 :=
      stepCountCondition_last_bound h.mu_pos h.beta_pos hM hT_pos hK
    have hbK : 2 * (K : ℝ) * (B / C ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (sq_pos_of_pos hC_pos)]
      exact hKB
    have hB_ident :
        B / C ^ 2 = (β * τ ^ α / M ^ (1 - α)) ^ (2 * α) * (μ * τ) ^ (2 * (1 - α)) := by
      dsimp [B, C, cE]
      rw [discretizationConst_def]
      have hnum1 : 0 ≤ β * M ^ α := mul_nonneg h.beta_pos.le (Real.rpow_nonneg hM.le α)
      have hnum2 : 0 ≤ β * τ ^ α := mul_nonneg h.beta_pos.le (Real.rpow_nonneg hτ_pos.le α)
      have hden2 : 0 ≤ M ^ (1 - α) := Real.rpow_nonneg hM.le (1 - α)
      have h1 : (β * M ^ α / μ) ^ (2 * α) =
          β ^ (2 * α) * M ^ (α * (2 * α)) / μ ^ (2 * α) := by
        rw [Real.div_rpow hnum1 h.mu_pos.le,
          Real.mul_rpow h.beta_pos.le (Real.rpow_nonneg hM.le α),
          ← Real.rpow_mul hM.le]
      have h2 : ((β * M ^ α / μ) * τ ^ α) ^ 2 =
          β ^ 2 * M ^ (α * 2) / μ ^ (2 : ℝ) * τ ^ (α * 2) := by
        have hM2 : (M ^ α) ^ 2 = M ^ (α * 2) := by
          rw [← Real.rpow_two (M ^ α), ← Real.rpow_mul hM.le]
        have hτ2 : (τ ^ α) ^ 2 = τ ^ (α * 2) := by
          rw [← Real.rpow_two (τ ^ α), ← Real.rpow_mul hτ_pos.le]
        rw [Real.rpow_two μ, mul_pow, div_pow, mul_pow, hM2, hτ2]
      have h3 : (β * τ ^ α / M ^ (1 - α)) ^ (2 * α) =
          β ^ (2 * α) * τ ^ (α * (2 * α)) / M ^ ((1 - α) * (2 * α)) := by
        rw [Real.div_rpow hnum2 hden2,
          Real.mul_rpow h.beta_pos.le (Real.rpow_nonneg hτ_pos.le α),
          ← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hM.le]
      have h4 : (μ * τ) ^ (2 * (1 - α)) = μ ^ (2 * (1 - α)) * τ ^ (2 * (1 - α)) :=
        Real.mul_rpow h.mu_pos.le hτ_pos.le
      rw [h1, h2, h3, h4]
      have hM_comb : M ^ (α * (2 * α)) * M ^ ((1 - α) * (2 * α)) = M ^ (α * 2) := by
        rw [← Real.rpow_add hM]; congr 1; ring
      have hμ_comb : μ ^ (2 * α) * μ ^ (2 * (1 - α)) = μ ^ (2 : ℝ) := by
        rw [← Real.rpow_add h.mu_pos]; congr 1; ring
      have hτ_comb :
          τ ^ (2 + 2 * α ^ 2) = τ ^ (α * 2) * (τ ^ (α * (2 * α)) * τ ^ (2 * (1 - α))) := by
        rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; ring
      rw [hτ_comb, ← hM_comb, ← hμ_comb]
      field_simp [h.mu_pos.ne', h.beta_pos.ne', (Real.rpow_pos_of_pos hM (α * (2 * α))).ne',
        (Real.rpow_pos_of_pos hM ((1 - α) * (2 * α))).ne',
        (Real.rpow_pos_of_pos hτ_pos (α * 2)).ne',
        (Real.rpow_pos_of_pos hτ_pos (α * (2 * α))).ne',
        (Real.rpow_pos_of_pos hτ_pos (2 * (1 - α))).ne',
        (Real.rpow_pos_of_pos h.mu_pos (2 * α)).ne',
        (Real.rpow_pos_of_pos h.mu_pos (2 * (1 - α))).ne']
    have hC_ratio_eq : C = (β * τ ^ α / M ^ (1 - α)) * (M / μ) := by
      dsimp [C, cE]
      rw [discretizationConst_def]
      have hM1 : M ^ (1 : ℝ) = M ^ (1 - α) * M ^ α := by
        rw [← Real.rpow_add hM]; congr 1; ring
      rw [Real.rpow_one] at hM1
      have hM1a : 0 < M ^ (1 - α) := Real.rpow_pos_of_pos hM (1 - α)
      calc (β * M ^ α / μ) * τ ^ α
          = (β * τ ^ α * (M ^ (1 - α) * M ^ α)) / (M ^ (1 - α) * μ) := by
              field_simp [h.mu_pos.ne', hM1a.ne']
        _ = (β * τ ^ α / M ^ (1 - α)) * (M / μ) := by
              rw [← hM1]; field_simp [h.mu_pos.ne', hM1a.ne']
    let ustar := strongConvexMinimizer h.mu_pos h.strongConvexOn
    have hgrad_ustar : gradient f ustar = 0 :=
      gradient_strongConvexMinimizer_eq_zero h.mu_pos h.strongConvexOn h.contDiff
    have hu0_ustar : ‖u₀ - ustar‖ ≤ M / μ := by
      have hsc0 := h.inner_sub_ge ustar u₀
      rw [hgrad_ustar, sub_zero] at hsc0
      have hip : ⟪gradient f u₀, u₀ - ustar⟫_ℝ ≤ M * ‖u₀ - ustar‖ := by
        have h1 := real_inner_le_norm (gradient f u₀) (u₀ - ustar)
        have h2 : ‖gradient f u₀‖ ≤ M := by
          have h0 := hgrad 0 le_rfl
          rwa [hu.apply_zero] at h0
        nlinarith only [h1, h2, norm_nonneg (u₀ - ustar)]
      have hmul : μ * ‖u₀ - ustar‖ ^ 2 ≤ M * ‖u₀ - ustar‖ := hsc0.trans hip
      rw [le_div_iff₀ h.mu_pos]
      rcases (norm_nonneg (u₀ - ustar)).eq_or_lt with h0 | hpos
      · rw [← h0]; linarith only [hM]
      · nlinarith only [hmul, hpos]
    have hstep_ustar : ∀ {x : H}, ‖x - ustar‖ ≤ C →
        ‖(x - τ • gradient f x) - ustar‖ ^ 2 ≤ (1 - 2 * μ * τ) * ‖x - ustar‖ ^ 2 + B := by
      intro x hxC
      have hxδ : ‖x - ustar‖ ≤ δ := hxC.trans hC_δ
      have hvec : (x - τ • gradient f x) - ustar =
          (x - ustar) - τ • (gradient f x - gradient f ustar) := by
        rw [hgrad_ustar, sub_zero]; abel
      rw [hvec, norm_sub_sq_real]
      have hsc := h.inner_sub_ge ustar x
      have hinner :
          ⟪x - ustar, τ • (gradient f x - gradient f ustar)⟫_ℝ ≥
            τ * (μ * ‖x - ustar‖ ^ 2) := by
        rw [inner_smul_right, real_inner_comm]
        exact mul_le_mul_of_nonneg_left hsc hτ_pos.le
      have hholder := h.locallyHolderUniform.apply_le hxδ
      have hrpow : ‖x - ustar‖ ^ (2 * α) ≤ C ^ (2 * α) :=
        Real.rpow_le_rpow (norm_nonneg _) hxC (by linarith [h.alpha_pos])
      have hβE : 0 ≤ β * ‖x - ustar‖ ^ α :=
        mul_nonneg h.beta_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      have hholder_sq : ‖τ • (gradient f x - gradient f ustar)‖ ^ 2 ≤ B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_pos.le, mul_pow]
        have hsq1 :
            ‖gradient f x - gradient f ustar‖ ^ 2 ≤ β ^ 2 * ‖x - ustar‖ ^ (2 * α) := by
          calc ‖gradient f x - gradient f ustar‖ ^ 2
              ≤ (β * ‖x - ustar‖ ^ α) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hβE]
                  exact hholder)
            _ = β ^ 2 * (‖x - ustar‖ ^ α) ^ (2 : ℝ) := by
                rw [mul_pow, Real.rpow_two]
            _ = β ^ 2 * ‖x - ustar‖ ^ (2 * α) := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_comm α 2]
        have hC_eq : C ^ (2 * α) = cE ^ (2 * α) * τ ^ (2 * α ^ 2) := by
          dsimp [C]
          rw [Real.mul_rpow hcE.le (Real.rpow_nonneg hτ_pos.le α),
            ← Real.rpow_mul hτ_pos.le]
          have ha2 : α * (2 * α) = 2 * α ^ 2 := by ring
          rw [ha2]
        have hτ_pow : τ ^ 2 * τ ^ (2 * α ^ 2) = τ ^ (2 + 2 * α ^ 2) := by
          rw [← Real.rpow_two τ, ← Real.rpow_add hτ_pos 2 (2 * α ^ 2)]
        calc τ ^ 2 * ‖gradient f x - gradient f ustar‖ ^ 2
            ≤ τ ^ 2 * (β ^ 2 * C ^ (2 * α)) :=
              mul_le_mul_of_nonneg_left (hsq1.trans (by gcongr)) (sq_nonneg τ)
          _ = β ^ 2 * cE ^ (2 * α) * (τ ^ 2 * τ ^ (2 * α ^ 2)) := by
              rw [hC_eq]; ring
          _ = B := by rw [hτ_pow]
      linarith only [hinner, hholder_sq]
    by_cases hcase1 : M / μ ≤ (1 / 2) * C ∧ B / C ^ 2 ≤ (1 / 2) * (μ * τ)
    · obtain ⟨hM_half, hb_half⟩ := hcase1
      have hut_ustar : ‖u (τ * l) - ustar‖ ≤ (1 / 2) * C := by
        have ht_nn : 0 ≤ τ * (l : ℝ) := mul_nonneg hτ_pos.le (Nat.cast_nonneg l)
        have h1 :=
          (existsUnique_gradientFlowSolution h.mu_pos h.strongConvexOn h.contDiff u₀).2.2.1
            u hu (τ * l) ht_nn
        have hexp : Real.exp (-μ * (τ * l)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [h.mu_pos, ht_nn])
        have h2 : ‖u₀ - ustar‖ * Real.exp (-μ * (τ * l)) ≤ ‖u₀ - ustar‖ := by
          nlinarith only [hexp, norm_nonneg (u₀ - ustar)]
        linarith only [h1, h2, hu0_ustar, hM_half]
      have huj_ustar : ∀ j ≤ K, ‖gradientDescentIterate f τ u₀ j - ustar‖ ≤ (1 / 2) * C := by
        intro j
        induction j with
        | zero => intro _; rw [gradientDescentIterate_zero]; linarith only [hu0_ustar, hM_half]
        | succ m ih =>
            intro hm1
            have ihm := ih (Nat.le_of_succ_le hm1)
            have hstep := hstep_ustar (ihm.trans (by linarith only [hC_pos]))
            have hB_le : B ≤ (1 / 2) * (μ * τ) * C ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right hb_half (sq_nonneg C)
              rwa [div_mul_cancel₀ _ (sq_pos_of_pos hC_pos).ne'] at h1
            have hum_sq : ‖gradientDescentIterate f τ u₀ m - ustar‖ ^ 2 ≤ ((1 / 2) * C) ^ 2 := by
              nlinarith only [ihm, norm_nonneg (gradientDescentIterate f τ u₀ m - ustar)]
            have h12 : 0 ≤ 1 - 2 * μ * τ := by linarith only [h4μτ, hμτ_pos]
            have hnext_sq :
                ‖gradientDescentIterate f τ u₀ (m + 1) - ustar‖ ^ 2 ≤ ((1 / 2) * C) ^ 2 := by
              rw [gradientDescentIterate_succ]
              nlinarith only [hstep, hum_sq, h12, hB_le, sq_nonneg C]
            nlinarith only [hnext_sq, hC_pos,
              norm_nonneg (gradientDescentIterate f τ u₀ (m + 1) - ustar)]
      have htri :
          ‖gradientDescentIterate f τ u₀ l - u (τ * l)‖ ≤
            ‖gradientDescentIterate f τ u₀ l - ustar‖ + ‖u (τ * l) - ustar‖ := by
        have hsub : gradientDescentIterate f τ u₀ l - u (τ * l) =
            (gradientDescentIterate f τ u₀ l - ustar) - (u (τ * l) - ustar) := by abel
        rw [hsub]; exact norm_sub_le _ _
      linarith only [htri, hut_ustar, huj_ustar l hl]
    · by_cases hcase2 : M / μ ≤ (1 / 4) * C
      · have hut_ustar : ‖u (τ * l) - ustar‖ ≤ (1 / 4) * C := by
          have ht_nn : 0 ≤ τ * (l : ℝ) := mul_nonneg hτ_pos.le (Nat.cast_nonneg l)
          have h1 :=
            (existsUnique_gradientFlowSolution h.mu_pos h.strongConvexOn h.contDiff u₀).2.2.1
              u hu (τ * l) ht_nn
          have hexp : Real.exp (-μ * (τ * l)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [h.mu_pos, ht_nn])
          have h2 : ‖u₀ - ustar‖ * Real.exp (-μ * (τ * l)) ≤ ‖u₀ - ustar‖ := by
            nlinarith only [hexp, norm_nonneg (u₀ - ustar)]
          linarith only [h1, h2, hu0_ustar, hcase2]
        have hind : ∀ j ≤ K,
            ‖gradientDescentIterate f τ u₀ j - ustar‖ ^ 2 ≤
              (1 / 16 + (j : ℝ) * (B / C ^ 2)) * C ^ 2 := by
          intro j
          induction j with
          | zero =>
              intro _
              rw [gradientDescentIterate_zero]
              simp only [Nat.cast_zero, zero_mul, add_zero]
              have h0 : ‖u₀ - ustar‖ ≤ (1 / 4) * C := hu0_ustar.trans hcase2
              nlinarith only [h0, norm_nonneg (u₀ - ustar)]
          | succ m ih =>
              intro hm1
              have hm : m < K := hm1
              have ihm := ih hm.le
              have hmK : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hm.le
              have hsum_le : 1 / 16 + (m : ℝ) * (B / C ^ 2) ≤ 9 / 16 := by
                have hmb : (m : ℝ) * (B / C ^ 2) ≤ (K : ℝ) * (B / C ^ 2) :=
                  mul_le_mul_of_nonneg_right hmK (div_nonneg hB_nonneg (sq_nonneg C))
                linarith only [hmb, hbK]
              have hum_sq_le :
                  ‖gradientDescentIterate f τ u₀ m - ustar‖ ^ 2 ≤ C ^ 2 := by
                nlinarith only [ihm, hsum_le, sq_nonneg C]
              have hum_le_C : ‖gradientDescentIterate f τ u₀ m - ustar‖ ≤ C := by
                nlinarith only [hum_sq_le, hC_pos,
                  norm_nonneg (gradientDescentIterate f τ u₀ m - ustar)]
              have hstep := hstep_ustar hum_le_C
              have hB_eq : B = (B / C ^ 2) * C ^ 2 :=
                (div_mul_cancel₀ _ (sq_pos_of_pos hC_pos).ne').symm
              have hdrop :
                  (1 - 2 * μ * τ) * ‖gradientDescentIterate f τ u₀ m - ustar‖ ^ 2 ≤
                    ‖gradientDescentIterate f τ u₀ m - ustar‖ ^ 2 := by
                nlinarith only [hμτ_pos,
                  sq_nonneg ‖gradientDescentIterate f τ u₀ m - ustar‖]
              have hcast :
                  (1 / 16 + (m : ℝ) * (B / C ^ 2)) * C ^ 2 + (B / C ^ 2) * C ^ 2 =
                    (1 / 16 + ((m + 1 : ℕ) : ℝ) * (B / C ^ 2)) * C ^ 2 := by
                push_cast; ring
              rw [gradientDescentIterate_succ]
              linarith only [hstep, hdrop, ihm, hB_eq, hcast]
        have hsq := hind l hl
        have hlK : (l : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hl
        have hsum : 1 / 16 + (l : ℝ) * (B / C ^ 2) ≤ 9 / 16 := by
          have hlb : (l : ℝ) * (B / C ^ 2) ≤ (K : ℝ) * (B / C ^ 2) :=
            mul_le_mul_of_nonneg_right hlK (div_nonneg hB_nonneg (sq_nonneg C))
          linarith only [hlb, hbK]
        have hsq2 : ‖gradientDescentIterate f τ u₀ l - ustar‖ ^ 2 ≤ ((3 / 4) * C) ^ 2 := by
          nlinarith only [hsq, hsum, sq_nonneg C]
        have huj_le : ‖gradientDescentIterate f τ u₀ l - ustar‖ ≤ (3 / 4) * C := by
          nlinarith only [hsq2, hC_pos, norm_nonneg (gradientDescentIterate f τ u₀ l - ustar)]
        have htri :
            ‖gradientDescentIterate f τ u₀ l - u (τ * l)‖ ≤
              ‖gradientDescentIterate f τ u₀ l - ustar‖ + ‖u (τ * l) - ustar‖ := by
          have hsub : gradientDescentIterate f τ u₀ l - u (τ * l) =
              (gradientDescentIterate f τ u₀ l - ustar) - (u (τ * l) - ustar) := by abel
          rw [hsub]; exact norm_sub_le _ _
        linarith only [htri, huj_le, hut_ustar]
      · push Not at hcase2
        have hMμ_pos : 0 < M / μ := div_pos hM h.mu_pos
        have hb_small_alpha :
            α ≤ 1 / 10 → B / C ^ 2 ≤ (2 : ℝ) ^ (2 * α) * (μ * τ) ^ (2 * (1 - α)) := by
          intro hα_le
          have hM_half : (1 / 2) * C < M / μ := by
            by_contra hle
            push Not at hle
            apply hcase1
            refine ⟨hle, ?_⟩
            have hratio4 : β * τ ^ α / M ^ (1 - α) ≤ 4 := by
              have hC_lt : C < 4 * (M / μ) := by linarith only [hcase2, hMμ_pos]
              rw [hC_ratio_eq] at hC_lt
              nlinarith only [hC_lt, hMμ_pos]
            have hb4 : B / C ^ 2 ≤ (4 : ℝ) ^ (2 * α) * (μ * τ) ^ (2 * (1 - α)) := by
              rw [hB_ident]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow
                  (div_nonneg (mul_nonneg h.beta_pos.le (Real.rpow_nonneg hτ_pos.le _))
                    (Real.rpow_nonneg hM.le _))
                  hratio4 (by linarith only [h.alpha_pos]))
                (Real.rpow_nonneg hμτ_pos.le _)
            have h4pow : (4 : ℝ) ^ (2 * α) ≤ (4 : ℝ) ^ (1 / 5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα_le])
            have hspow : (μ * τ) ^ (2 * (1 - α)) ≤ (μ * τ) ^ (1 + 4 / 5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hμτ_pos
                (by linarith only [hμτ_le]) (by linarith only [hα_le])
            have hsplit : (μ * τ) ^ (1 + 4 / 5 : ℝ) = (μ * τ) * (μ * τ) ^ (4 / 5 : ℝ) := by
              rw [Real.rpow_add hμτ_pos 1 (4 / 5), Real.rpow_one]
            have hqpow : (μ * τ) ^ (4 / 5 : ℝ) ≤ (1 / 4 : ℝ) ^ (4 / 5 : ℝ) :=
              Real.rpow_le_rpow hμτ_pos.le hμτ_le (by norm_num)
            have h5 : ((4 : ℝ) ^ (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) ≤
                (1 / 2 : ℝ) ^ (5 : ℕ) := by
              rw [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (1 / 5 : ℝ)) 5,
                ← Real.rpow_natCast ((1 / 4 : ℝ) ^ (4 / 5 : ℝ)) 5,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
              norm_num
            have hprod_le : (4 : ℝ) ^ (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (4 / 5 : ℝ) ≤ 1 / 2 :=
              le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
            have hmul1 :
                (4 : ℝ) ^ (2 * α) * (μ * τ) ^ (2 * (1 - α)) ≤
                  (4 : ℝ) ^ (1 / 5 : ℝ) * ((μ * τ) * (1 / 4 : ℝ) ^ (4 / 5 : ℝ)) := by
              rw [hsplit] at hspow
              exact mul_le_mul h4pow (hspow.trans (mul_le_mul_of_nonneg_left hqpow hμτ_pos.le))
                (Real.rpow_nonneg hμτ_pos.le _) (by positivity)
            nlinarith only [hb4, hmul1, hprod_le, hμτ_pos]
          have hratio2 : β * τ ^ α / M ^ (1 - α) ≤ 2 := by
            have hC_lt : C < 2 * (M / μ) := by linarith only [hM_half]
            rw [hC_ratio_eq] at hC_lt
            nlinarith only [hC_lt, hMμ_pos]
          rw [hB_ident]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow
              (div_nonneg (mul_nonneg h.beta_pos.le (Real.rpow_nonneg hτ_pos.le _))
                (Real.rpow_nonneg hM.le _))
              hratio2 (by linarith only [h.alpha_pos]))
            (Real.rpow_nonneg hμτ_pos.le _)
        let E : ℕ → ℝ := fun j ↦ ‖gradientDescentIterate f τ u₀ j - u (τ * j)‖
        let y : ℕ → ℝ := fun j ↦ E j / C
        have hy0 : y 0 = 0 := by simp [y, E, hu.apply_zero]
        have hy_step : ∀ j < K, 0 ≤ y (j + 1) ∧
            (max 0 (y (j + 1) - (μ * τ) / (1 + α))) ^ 2 ≤
              (1 - 2 * (μ * τ)) * y j ^ 2 + (B / C ^ 2) * y j ^ (2 * α) := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ih_step =>
              intro hj
              have hy_le1_prev : ∀ i ≤ j, y i ≤ 1 :=
                scalar_recurrence_le_one h.alpha_pos h.alpha_le_one hμτ_pos hμτ_le
                  (div_nonneg hB_nonneg (sq_nonneg C))
                  (by
                    have hjK : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj.le
                    have hmul : 2 * (j : ℝ) * (B / C ^ 2) ≤ 2 * (K : ℝ) * (B / C ^ 2) := by gcongr
                    exact hmul.trans hbK)
                  hb_small_alpha hy0 (fun m hm ↦ ih_step m hm (hm.trans hj))
              have hEj_le_C : E j ≤ C := by
                have h1 := (div_le_iff₀ hC_pos).mp (hy_le1_prev j le_rfl)
                linarith only [h1]
              let tj := τ * (j : ℝ)
              let uj := gradientDescentIterate f τ u₀ j
              let yj_vec := u tj - τ • gradient f (u tj)
              have htj_nonneg : 0 ≤ tj := mul_nonneg hτ_pos.le (Nat.cast_nonneg j)
              have hEj_δ : ‖u tj - uj‖ ≤ δ := by
                have hnorm_eq : ‖u tj - uj‖ = E j := norm_sub_rev _ _
                rw [hnorm_eq]
                exact hEj_le_C.trans hC_δ
              have hy_vec_step :
                  ‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ ^ 2 ≤
                    (1 - 2 * μ * τ) * E j ^ 2 + B * y j ^ (2 * α) := by
                have hvec : yj_vec - gradientDescentIterate f τ u₀ (j + 1) =
                    (u tj - uj) - τ • (gradient f (u tj) - gradient f uj) := by
                  rw [gradientDescentIterate_succ]
                  dsimp [yj_vec, uj]
                  rw [smul_sub]
                  abel
                rw [hvec, norm_sub_sq_real]
                have hsc : μ * E j ^ 2 ≤ ⟪gradient f (u tj) - gradient f uj, u tj - uj⟫_ℝ := by
                  have hsc0 := h.inner_sub_ge uj (u tj)
                  have hnorm_eq : ‖u tj - uj‖ = E j := norm_sub_rev _ _
                  rwa [hnorm_eq] at hsc0
                have hinner :
                    ⟪u tj - uj, τ • (gradient f (u tj) - gradient f uj)⟫_ℝ ≥
                      τ * (μ * E j ^ 2) := by
                  rw [inner_smul_right, real_inner_comm]
                  exact mul_le_mul_of_nonneg_left hsc hτ_pos.le
                have hholder : ‖gradient f (u tj) - gradient f uj‖ ≤ β * E j ^ α := by
                  have h1 := h.locallyHolderUniform.apply_le hEj_δ
                  have hnorm_eq : ‖u tj - uj‖ = E j := norm_sub_rev _ _
                  rwa [hnorm_eq] at h1
                have hβE : 0 ≤ β * E j ^ α :=
                  mul_nonneg h.beta_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
                have hholder_sq :
                    ‖τ • (gradient f (u tj) - gradient f uj)‖ ^ 2 ≤ B * y j ^ (2 * α) := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_pos.le, mul_pow]
                  have hsq1 : ‖gradient f (u tj) - gradient f uj‖ ^ 2 ≤ β ^ 2 * E j ^ (2 * α) := by
                    calc ‖gradient f (u tj) - gradient f uj‖ ^ 2
                        ≤ (β * E j ^ α) ^ 2 :=
                          sq_le_sq.mpr (by
                            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hβE]
                            exact hholder)
                      _ = β ^ 2 * (E j ^ α) ^ (2 : ℝ) := by
                          rw [mul_pow, Real.rpow_two]
                      _ = β ^ 2 * E j ^ (2 * α) := by
                          rw [← Real.rpow_mul (norm_nonneg _), mul_comm α 2]
                  have hEj_eq : E j ^ (2 * α) = cE ^ (2 * α) * τ ^ (2 * α ^ 2) * y j ^ (2 * α) := by
                    have hEC : E j = C * y j := by
                      dsimp [y]; exact (mul_div_cancel₀ _ hC_pos.ne').symm
                    rw [hEC, Real.mul_rpow hC_pos.le (div_nonneg (norm_nonneg _) hC_pos.le)]
                    dsimp [C]
                    rw [Real.mul_rpow hcE.le (Real.rpow_nonneg hτ_pos.le α),
                      ← Real.rpow_mul hτ_pos.le]
                    have ha2 : α * (2 * α) = 2 * α ^ 2 := by ring
                    rw [ha2]
                  have hτ_pow : τ ^ 2 * τ ^ (2 * α ^ 2) = τ ^ (2 + 2 * α ^ 2) := by
                    rw [← Real.rpow_two τ, ← Real.rpow_add hτ_pos 2 (2 * α ^ 2)]
                  calc τ ^ 2 * ‖gradient f (u tj) - gradient f uj‖ ^ 2
                      ≤ τ ^ 2 * (β ^ 2 * (cE ^ (2 * α) * τ ^ (2 * α ^ 2) * y j ^ (2 * α))) :=
                        mul_le_mul_of_nonneg_left (hsq1.trans_eq (by rw [hEj_eq])) (sq_nonneg τ)
                    _ = β ^ 2 * cE ^ (2 * α) * (τ ^ 2 * τ ^ (2 * α ^ 2)) * y j ^ (2 * α) := by ring
                    _ = B * y j ^ (2 * α) := by rw [hτ_pow]
                have hnorm_a : ‖u tj - uj‖ ^ 2 = E j ^ 2 := by
                  rw [norm_sub_rev]
                rw [hnorm_a]
                linarith only [hinner, hholder_sq]
              have htrunc : ‖yj_vec - u (tj + τ)‖ ≤ ((μ * τ) / (1 + α)) * C := by
                have h1 := forwardEuler_local_truncation_error_sharp h hu hM hgrad htj_nonneg
                  hτ_pos.le hτ_δ
                have h1α_pos : 0 < 1 + α := by linarith only [h.alpha_pos]
                have h2 : (β * M ^ α / (1 + α)) * τ ^ (1 + α) = ((μ * τ) / (1 + α)) * C := by
                  rw [Real.rpow_add hτ_pos 1 α, Real.rpow_one]
                  dsimp [C, cE]
                  rw [discretizationConst_def]
                  field_simp [h.mu_pos.ne', h1α_pos.ne']
                exact h1.trans_eq h2
              have htj1 : tj + τ = τ * ((j + 1 : ℕ) : ℝ) := by
                dsimp [tj]; push_cast; ring
              have htri : E (j + 1) ≤
                  ‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ + ‖yj_vec - u (tj + τ)‖ := by
                have hE_eq : E (j + 1) = ‖gradientDescentIterate f τ u₀ (j + 1) - u (tj + τ)‖ := by
                  dsimp [E]; rw [← htj1]
                rw [hE_eq]
                have hsub : gradientDescentIterate f τ u₀ (j + 1) - u (tj + τ) =
                    (yj_vec - u (tj + τ)) - (yj_vec - gradientDescentIterate f τ u₀ (j + 1)) := by
                  abel
                rw [hsub, add_comm ‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖]
                exact norm_sub_le (yj_vec - u (tj + τ))
                  (yj_vec - gradientDescentIterate f τ u₀ (j + 1))
              refine ⟨div_nonneg (norm_nonneg _) hC_pos.le, ?_⟩
              have hdiff_le : max 0 (y (j + 1) - (μ * τ) / (1 + α)) ≤
                  ‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ / C := by
                refine max_le (div_nonneg (norm_nonneg _) hC_pos.le) ?_
                change E (j + 1) / C - (μ * τ) / (1 + α) ≤
                  ‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ / C
                rw [sub_le_iff_le_add, div_le_iff₀ hC_pos, add_mul, div_mul_cancel₀ _ hC_pos.ne']
                linarith only [htri, htrunc]
              have hsq_max : (max 0 (y (j + 1) - (μ * τ) / (1 + α))) ^ 2 ≤
                  (‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ / C) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (le_max_left _ _),
                    abs_of_nonneg (div_nonneg (norm_nonneg _) hC_pos.le)]
                  exact hdiff_le)
              have hdiv_step : (‖yj_vec - gradientDescentIterate f τ u₀ (j + 1)‖ / C) ^ 2 ≤
                  (1 - 2 * (μ * τ)) * y j ^ 2 + (B / C ^ 2) * y j ^ (2 * α) := by
                rw [div_pow, div_le_iff₀ (sq_pos_of_pos hC_pos), add_mul]
                have hyj_mul : (1 - 2 * (μ * τ)) * y j ^ 2 * C ^ 2 = (1 - 2 * μ * τ) * E j ^ 2 := by
                  dsimp [y]
                  field_simp [hC_pos.ne']
                have hbyj_mul : (B / C ^ 2) * y j ^ (2 * α) * C ^ 2 = B * y j ^ (2 * α) := by
                  rw [mul_right_comm, div_mul_cancel₀ _ (sq_pos_of_pos hC_pos).ne']
                linarith only [hy_vec_step, hyj_mul, hbyj_mul]
              exact hsq_max.trans hdiv_step
        have hyl := scalar_recurrence_le_one h.alpha_pos h.alpha_le_one hμτ_pos hμτ_le
          (div_nonneg hB_nonneg (sq_nonneg C)) hbK hb_small_alpha hy0 hy_step l hl
        have h1 := (div_le_iff₀ hC_pos).mp hyl
        linarith only [h1]

end DiscretizationError

end Papers.arxiv_2505_03506
