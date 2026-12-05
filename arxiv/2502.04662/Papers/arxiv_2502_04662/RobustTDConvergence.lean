module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04662.RobustTDMarkovBias

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Time Mean-Square Error Convergence of Robust-TD

This module formalizes the main finite-time mean-square error convergence theorem for `Robust-TD`
and an explicit two-state non-vacuity witness for Sreejeet Maity and Aritra Mitra,
*Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`).

## Main declarations

- `Papers.arxiv_2502_04662.horizonConst`, `Papers.arxiv_2502_04662.mainBoundConst`:
  explicit universal constants for the horizon lower bound and main MSE bound.
- `Papers.arxiv_2502_04662.robustTD_mse_bound_of_huberProcess`,
  `Papers.arxiv_2502_04662.robustTD_mse_bound_onlineLaw`,
  `Papers.arxiv_2502_04662.exists_robustTD_mse_bound`:
  main finite-time MSE guarantee $\tilde{O}(\bar{\tau}_{\mathrm{mix}}\sigma^2 G / T) +
  O(\epsilon \sigma_1^2 G)$.
- `Papers.arxiv_2502_04662.witness_flipChainFinTwo_robustTD`:
  concrete joint non-vacuity witness on `S = Fin 2`.

## Source correspondence

- `\label{thm:main_result}`,
  `\label{eqn:finalbnd2}` (`Main.tex:376–390`, `994–1043`):
  `horizonConst`, `mainBoundConst`, `robustTD_mse_bound_of_huberProcess`,
  `robustTD_mse_bound_onlineLaw`, `exists_robustTD_mse_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Main Finite-Time Mean-Square Error Convergence Bound -/

section MainConvergence

/-- Explicit horizon constant `c₂ = max 32 (8 * (12 + markovBiasConst rumemUniversalConst))`. -/
def horizonConst : ℝ :=
  max 32 (8 * (12 + markovBiasConst rumemUniversalConst))

lemma horizonConst_def :
    horizonConst = max 32 (8 * (12 + markovBiasConst rumemUniversalConst)) := by
  rfl

lemma one_le_horizonConst : 1 ≤ horizonConst := by
  rw [horizonConst_def]; exact (by norm_num : (1 : ℝ) ≤ 32).trans (le_max_left _ _)

/-- Explicit main MSE constant for `Robust-TD`. -/
noncomputable def mainBoundConst (c₁ : ℝ) : ℝ :=
  let C := rumemUniversalConst
  let C_step := 24 + 12 * (2 * C + 1) ^ 2 + markovBiasConst C
  max (2 * adversarialPerturbConst)
    (2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2 + 8 * C_step * (13 / 9) ^ 3 +
      12 * adversarialPerturbConst)

lemma mainBoundConst_pos (c₁ : ℝ) : 0 < mainBoundConst c₁ := by
  dsimp only [mainBoundConst]
  have hap : 0 < adversarialPerturbConst := by
    rw [adversarialPerturbConst_def, rumemUniversalConst_def]
    norm_num
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma unroll_geom_rec {D : ℕ → ℝ} {r A B : ℝ} {t₀ : ℕ} (hr : 0 ≤ r) {c : ℕ → ℝ} :
    ∀ m : ℕ, (∀ k < m, D (k + 1) ≤ r * D k + A + B * c (t₀ + k)) →
      D m ≤ r ^ m * D 0 + A * (∑ j ∈ range m, r ^ j) +
        B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)
  | 0, _ => by simp
  | m + 1, hrec => by
      have ih := unroll_geom_rec hr m (fun k hk ↦ hrec k (Nat.lt_succ_of_lt hk))
      have hm := hrec m (Nat.lt_succ_self m)
      have hsum_r : r * (B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)) =
          B * ∑ j ∈ range m, r ^ (m - j) * c (t₀ + j) := by
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m := mem_range.mp hj
        rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
        ring
      have hsum_geom : r * (A * ∑ j ∈ range m, r ^ j) + A = A * ∑ j ∈ range (m + 1), r ^ j := by
        rw [sum_range_succ', pow_zero, mul_add, mul_one]
        have hmul : ∑ j ∈ range m, r ^ (j + 1) = r * ∑ j ∈ range m, r ^ j := by
          simp_rw [pow_succ', mul_sum]
        rw [hmul]
        ring
      have h1 : r * (r ^ m * D 0 + A * (∑ j ∈ range m, r ^ j) +
            B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)) + A + B * c (t₀ + m) =
          r ^ (m + 1) * D 0 + A * (∑ j ∈ range (m + 1), r ^ j) +
            B * ∑ j ∈ range (m + 1), r ^ (m - j) * c (t₀ + j) := by
        have hsum_c :
            B * ∑ j ∈ range (m + 1), r ^ (m - j) * c (t₀ + j) =
              B * (∑ j ∈ range m, r ^ (m - j) * c (t₀ + j)) + B * c (t₀ + m) := by
          rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add]
        calc
          r * (r ^ m * D 0 + A * ∑ j ∈ range m, r ^ j +
                B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)) + A + B * c (t₀ + m)
              = (r * r ^ m) * D 0 + (r * (A * ∑ j ∈ range m, r ^ j) + A) +
                  (r * (B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)) + B * c (t₀ + m)) := by
                ring
          _ = r ^ (m + 1) * D 0 + A * ∑ j ∈ range (m + 1), r ^ j +
                B * ∑ j ∈ range (m + 1), r ^ (m - j) * c (t₀ + j) := by
              rw [← pow_succ', hsum_geom, hsum_r, hsum_c]
      have h2 : r * D m + A + B * c (t₀ + m) ≤
          r * (r ^ m * D 0 + A * (∑ j ∈ range m, r ^ j) +
            B * ∑ j ∈ range m, r ^ (m - 1 - j) * c (t₀ + j)) + A + B * c (t₀ + m) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih hr) le_rfl) le_rfl
      simpa only [Nat.add_sub_cancel] using (hm.trans h2).trans_eq h1

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ range m, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine (le_div_iff₀ h1r).mpr ?_
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr0 m]

private lemma sum_inv_Ico_le_one_add_log_pred :
    ∀ T : ℕ, 2 ≤ T → ∑ k ∈ Finset.Ico 1 T, (1 / (k : ℝ)) ≤ 1 + Real.log ((T - 1 : ℕ) : ℝ)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
      have hIco : Finset.Ico 1 2 = {1} := by decide
      simp [hIco]
  | n + 3, _ => by
      have ih := sum_inv_Ico_le_one_add_log_pred (n + 2) (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2)]
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hexp : 1 - 1 / ((n + 2 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((n + 2 : ℕ) : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / ((n + 2 : ℕ) : ℝ)))]
      have hdiv : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) = 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hn2_pos.ne']; ring
      have hlog_le := (Real.log_le_iff_le_exp (by positivity :
        0 < ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))).mpr (hdiv ▸ hexp)
      rw [Real.log_div hn1_pos.ne' hn2_pos.ne'] at hlog_le
      have hstep : 1 / ((n + 2 : ℕ) : ℝ) ≤
          Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by linarith
      have hsub1 : n + 2 - 1 = n + 1 := by omega
      have hsub2 : n + 3 - 1 = n + 2 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      linarith

private lemma sum_inv_Ico_le_one_add_log {T : ℕ} (hT : 2 ≤ T) :
    ∑ k ∈ Finset.Ico 1 T, (1 / (k : ℝ)) ≤ 1 + Real.log (T : ℝ) := by
  have h1 := sum_inv_Ico_le_one_add_log_pred T hT
  have hp : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T - 1)
  have hle : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
  exact h1.trans (add_le_add le_rfl (Real.log_le_log hp hle))

private lemma mse_step_combine {dNext dt Mt α β r mbC C σ K τPrime Bterm Bcoeff c_t : ℝ}
    (hrec : dNext ≤ (1 - α * β + 12 * α ^ 2) * dt +
      (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2 + (α / β) * Bterm + Mt)
    (hM : Mt ≤ mbC * α ^ 2 * τPrime * dt + mbC * α ^ 2 * τPrime * K * σ ^ 2)
    (hcontr : 12 * α ^ 2 + mbC * α ^ 2 * τPrime ≤ α * β / 2)
    (hr : r = 1 - α * β / 2)
    (hB : (α / β) * Bterm = Bcoeff * c_t)
    (hdt : 0 ≤ dt) (hτ1 : 1 ≤ τPrime) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    dNext ≤ r * dt + (24 + 12 * (2 * C + 1) ^ 2 + mbC) * α ^ 2 * τPrime * K * σ ^ 2 +
      Bcoeff * c_t := by
  have hcoeff : 1 - α * β + 12 * α ^ 2 + mbC * α ^ 2 * τPrime ≤ r := by
    rw [hr]; linarith only [hcontr]
  have hdt_bd : (1 - α * β + 12 * α ^ 2 + mbC * α ^ 2 * τPrime) * dt ≤ r * dt :=
    mul_le_mul_of_nonneg_right hcoeff hdt
  have h24_nn : 0 ≤ (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2 := by positivity
  have h24_bd : (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2 ≤
      (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * τPrime * K * σ ^ 2 := by
    calc
      (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2
          = ((24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2) * 1 := (mul_one _).symm
      _ ≤ ((24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * K * σ ^ 2) * τPrime :=
          mul_le_mul_of_nonneg_left hτ1 h24_nn
      _ = (24 + 12 * (2 * C + 1) ^ 2) * α ^ 2 * τPrime * K * σ ^ 2 := by ring
  linarith only [hrec, hM, hdt_bd, h24_bd, hB]

private lemma mse_decay_pow_le {r α β c₁ L : ℝ} {τPrime τMix τBar TBar T : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr_eq : r = 1 - α * β / 2)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_eq : α = 4 * Real.log (T : ℝ) / (β * (T : ℝ)))
    (hT_pos : 0 < (T : ℝ)) (hc1_1 : 1 ≤ c₁) (hτP1 : 1 ≤ τPrime) (hτM1 : 1 ≤ τMix)
    (hτP_bar : (τPrime : ℝ) ≤ (τBar : ℝ)) (hτM_bar : (τMix : ℝ) ≤ (τBar : ℝ))
    (hlogKT : (9 / 13 : ℝ) < L) (hT_burn : TBar + τPrime ≤ T)
    (hTBar_le : (TBar : ℝ) ≤ c₁ * (τMix : ℝ) * L ^ 2 + 1) :
    r ^ (T - (TBar + τPrime)) ≤ 2 * (c₁ + 5) * (τBar : ℝ) * L ^ 2 / (T : ℝ) := by
  let t₀ := TBar + τPrime
  have hL2 : (9 / 13 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogKT]
  by_cases hhalf : (t₀ : ℝ) ≤ (T : ℝ) / 2
  · have hexp_ge : (T : ℝ) / 2 ≤ ((T - t₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hT_burn]; linarith only [hhalf]
    have hr_exp : r ≤ Real.exp (-(α * β / 2)) := by
      simpa [hr_eq, sub_eq_neg_add, add_comm] using Real.add_one_le_exp (-(α * β / 2))
    have hr_pow_exp : r ^ (T - t₀) ≤ Real.exp (-(α * β / 2) * ((T - t₀ : ℕ) : ℝ)) := by
      rw [Real.exp_mul]; simpa [Real.rpow_natCast] using pow_le_pow_left₀ hr0 hr_exp (T - t₀)
    have hT_exp : -(α * β / 2) * ((T - t₀ : ℕ) : ℝ) ≤ -Real.log (T : ℝ) := by
      have habT : (α * β / 2) * ((T : ℝ) / 2) = Real.log (T : ℝ) := by
        rw [hα_eq]; field_simp [hβ_pos.ne', hT_pos.ne']; ring
      have hpos : 0 < α * β / 2 := by positivity
      nlinarith only [hexp_ge, habT, hpos]
    have h1T : r ^ (T - t₀) ≤ 1 / (T : ℝ) :=
      hr_pow_exp.trans ((Real.exp_le_exp.mpr hT_exp).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hT_pos, one_div]))
    have hτB_1 : (1 : ℝ) ≤ (τBar : ℝ) := (by exact_mod_cast hτP1 : (1 : ℝ) ≤ τPrime).trans hτP_bar
    have h2c : 12 ≤ 2 * (c₁ + 5) * (τBar : ℝ) := by nlinarith only [hc1_1, hτB_1]
    have h1τ : 1 ≤ 2 * (c₁ + 5) * (τBar : ℝ) * L ^ 2 := by nlinarith only [h2c, hL2]
    exact h1T.trans (div_le_div_of_nonneg_right h1τ hT_pos.le)
  · have hhalf' : (T : ℝ) < 2 * (t₀ : ℝ) := by linarith only [hhalf]
    have hr1_pow : r ^ (T - t₀) ≤ 1 := pow_le_one₀ hr0 hr1.le
    have hT_div : 1 ≤ 2 * (t₀ : ℝ) / (T : ℝ) := (one_le_div hT_pos).mpr hhalf'.le
    have h2L : 2 ≤ 5 * L ^ 2 := by nlinarith only [hL2]
    have hτ1 : (1 : ℝ) ≤ (τBar : ℝ) := (by exact_mod_cast hτM1 : (1 : ℝ) ≤ τMix).trans hτM_bar
    have h2τ : 1 + (τPrime : ℝ) ≤ 2 * (τBar : ℝ) := by linarith only [hτ1, hτP_bar]
    have h1τL : 1 + (τPrime : ℝ) ≤ 5 * (τBar : ℝ) * L ^ 2 := by
      have h25 : 2 * (τBar : ℝ) ≤ 5 * L ^ 2 * (τBar : ℝ) :=
        mul_le_mul_of_nonneg_right h2L (by positivity)
      linarith only [h2τ, h25]
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    have hc1_nn : 0 ≤ c₁ := by linarith only [hc1_1]
    have hcτ : c₁ * (τMix : ℝ) * L ^ 2 ≤ c₁ * (τBar : ℝ) * L ^ 2 := by gcongr
    have ht0_bd : (t₀ : ℝ) ≤ (c₁ + 5) * (τBar : ℝ) * L ^ 2 := by
      have ht0_cast : (t₀ : ℝ) = (TBar : ℝ) + (τPrime : ℝ) := by push_cast [t₀]; rfl
      linarith only [ht0_cast, hTBar_le, hcτ, h1τL]
    exact hr1_pow.trans (hT_div.trans (div_le_div_of_nonneg_right (by linarith only [ht0_bd])
      hT_pos.le))

private lemma mse_final_bound_combine
    {E_T E₀ r_pow sum_r sum_c A_step B_coeff c₁ C C_step α β σ σ₁ G L ε apConst : ℝ}
    {K τPrime τMix τBar T : ℕ}
    (hunroll : E_T ≤ r_pow * E₀ + A_step * sum_r + B_coeff * sum_c)
    (hr_pow_le : r_pow ≤ 2 * (c₁ + 5) * (τBar : ℝ) * L ^ 2 / (T : ℝ))
    (hD0_le : E₀ ≤ (2 * C + 4) ^ 2 * (K : ℝ) * σ ^ 2)
    (hsum_r : sum_r ≤ 2 / (α * β))
    (hsum_c : sum_c ≤ ε * (2 / (α * β)) + L ^ 2 * (τMix : ℝ) * (1 + Real.log (T : ℝ)))
    (hA_eq : A_step = C_step * α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2)
    (hB_eq : B_coeff = (α / β) * apConst * (K : ℝ) * σ₁ ^ 2)
    (hα_eq : α = 4 * Real.log (T : ℝ) / (β * (T : ℝ)))
    (hK_eq_G : (K : ℝ) / β ^ 2 = G)
    (h1_le_KG : (K : ℝ) ≤ G)
    (hτP_bar : (τPrime : ℝ) ≤ (τBar : ℝ))
    (hτM_bar : (τMix : ℝ) ≤ (τBar : ℝ))
    (hlogT : (9 / 13 : ℝ) < Real.log (T : ℝ))
    (hlogT_le_L : Real.log (T : ℝ) ≤ L)
    (hlogKT : (9 / 13 : ℝ) < L)
    (hσ₁_sq : σ₁ ^ 2 ≤ σ ^ 2)
    (hE₀_nn : 0 ≤ E₀) (hc₁_1 : 1 ≤ c₁) (hC0 : 0 ≤ C) (hCstep0 : 0 ≤ C_step)
    (hap0 : 0 ≤ apConst) (hε0 : 0 ≤ ε) (hα_pos : 0 < α) (hβ_pos : 0 < β) (hT_pos : 0 < (T : ℝ))
    (hG : 0 ≤ G) :
    let mBound := max (2 * apConst)
      (2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2 + 8 * C_step * (13 / 9) ^ 3 +
        12 * apConst)
    E_T ≤ mBound * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) + mBound * (ε * σ₁ ^ 2 * G) := by
  intro mBound
  have hL_nn : 0 ≤ L := by linarith only [hlogKT]
  have h1_le_L : (1 : ℝ) ≤ (13 / 9) * L := by linarith only [hlogKT]
  have h1add_logT : 1 + Real.log (T : ℝ) ≤ 3 * L := by linarith only [h1_le_L, hlogT_le_L]
  have hTerm1 : r_pow * E₀ ≤
      (2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2) *
        ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by
    have h1 : r_pow * E₀ ≤
        (2 * (c₁ + 5) * (τBar : ℝ) * L ^ 2 / (T : ℝ)) * ((2 * C + 4) ^ 2 * (K : ℝ) * σ ^ 2) :=
      mul_le_mul hr_pow_le hD0_le hE₀_nn (by positivity)
    have hL2_L4 : L ^ 2 ≤ L ^ 4 * (13 / 9) ^ 2 := by
      have h13 : (1 : ℝ) ≤ ((13 / 9 : ℝ) * L) ^ 2 := by nlinarith only [h1_le_L]
      nlinarith only [h13, sq_nonneg L]
    calc
      r_pow * E₀ ≤ (2 * (c₁ + 5) * (τBar : ℝ) * L ^ 2 / (T : ℝ)) *
          ((2 * C + 4) ^ 2 * (K : ℝ) * σ ^ 2) := h1
      _ = 2 * (c₁ + 5) * (2 * C + 4) ^ 2 * ((τBar : ℝ) * L ^ 2 * ((K : ℝ) * σ ^ 2) / (T : ℝ)) := by
            ring
      _ ≤ 2 * (c₁ + 5) * (2 * C + 4) ^ 2 *
            ((τBar : ℝ) * (L ^ 4 * (13 / 9) ^ 2) * (G * σ ^ 2) / (T : ℝ)) := by
            gcongr
      _ = (2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2) *
            ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by ring
  have hTerm2 : A_step * sum_r ≤
      (8 * C_step * (13 / 9) ^ 3) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by
    have hA0 : 0 ≤ A_step := by rw [hA_eq]; positivity
    have h1 : A_step * sum_r ≤ A_step * (2 / (α * β)) := mul_le_mul_of_nonneg_left hsum_r hA0
    have h2 : A_step * (2 / (α * β)) =
        8 * C_step * ((τPrime : ℝ) * Real.log (T : ℝ) * σ ^ 2 * G / (T : ℝ)) := by
      rw [hA_eq, ← hK_eq_G, hα_eq]; field_simp [hα_pos.ne', hβ_pos.ne', hT_pos.ne']; ring
    have hL1_4 : Real.log (T : ℝ) ≤ (13 / 9) ^ 3 * L ^ 4 := by
      have hsq : (1 : ℝ) ≤ ((13 / 9 : ℝ) * L) ^ 2 := by nlinarith only [h1_le_L]
      have h13 : (1 : ℝ) ≤ ((13 / 9 : ℝ) * L) ^ 3 := by nlinarith only [h1_le_L, hsq]
      exact hlogT_le_L.trans ((le_mul_of_one_le_right hL_nn h13).trans_eq (by ring))
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := by linarith only [hlogT]
    calc
      A_step * sum_r ≤ A_step * (2 / (α * β)) := h1
      _ = 8 * C_step * ((τPrime : ℝ) * Real.log (T : ℝ) * σ ^ 2 * G / (T : ℝ)) := h2
      _ ≤ 8 * C_step * ((τBar : ℝ) * ((13 / 9) ^ 3 * L ^ 4) * σ ^ 2 * G / (T : ℝ)) := by
            gcongr
      _ = (8 * C_step * (13 / 9) ^ 3) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by ring
  have hTerm3 : B_coeff * sum_c ≤
      (2 * apConst) * (ε * σ₁ ^ 2 * G) +
        (12 * apConst) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by
    have hB0 : 0 ≤ B_coeff := by rw [hB_eq]; positivity
    have h1 := (mul_le_mul_of_nonneg_left hsum_c hB0).trans_eq (mul_add _ _ _)
    have h3a : B_coeff * (ε * (2 / (α * β))) = 2 * apConst * (ε * σ₁ ^ 2 * G) := by
      rw [hB_eq, ← hK_eq_G]; field_simp [hα_pos.ne', hβ_pos.ne']
    have h3b : B_coeff * (L ^ 2 * (τMix : ℝ) * (1 + Real.log (T : ℝ))) =
        4 * apConst * ((τMix : ℝ) * L ^ 2 * Real.log (T : ℝ) *
          (1 + Real.log (T : ℝ)) * σ₁ ^ 2 * G / (T : ℝ)) := by
      rw [hB_eq, ← hK_eq_G, hα_eq]; field_simp [hβ_pos.ne', hT_pos.ne']
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := by linarith only [hlogT]
    have hL4 : L ^ 2 * Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) ≤ 3 * L ^ 4 := by
      have h13 : Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) ≤ L * (3 * L) :=
        mul_le_mul hlogT_le_L h1add_logT (by positivity) hL_nn
      nlinarith only [h13, sq_nonneg L]
    have h3b_le : B_coeff * (L ^ 2 * (τMix : ℝ) * (1 + Real.log (T : ℝ))) ≤
        (12 * apConst) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by
      rw [h3b]
      have hmul : (τMix : ℝ) * (L ^ 2 * Real.log (T : ℝ) * (1 + Real.log (T : ℝ))) * σ₁ ^ 2 * G /
            (T : ℝ) ≤
          (τBar : ℝ) * (3 * L ^ 4) * σ ^ 2 * G / (T : ℝ) := by
        gcongr
      calc
        4 * apConst * ((τMix : ℝ) * L ^ 2 * Real.log (T : ℝ) * (1 + Real.log (T : ℝ)) *
              σ₁ ^ 2 * G / (T : ℝ))
            = 4 * apConst * ((τMix : ℝ) * (L ^ 2 * Real.log (T : ℝ) * (1 + Real.log (T : ℝ))) *
                σ₁ ^ 2 * G / (T : ℝ)) := by ring
        _ ≤ 4 * apConst * ((τBar : ℝ) * (3 * L ^ 4) * σ ^ 2 * G / (T : ℝ)) := by
              gcongr
        _ = (12 * apConst) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) := by ring
    linarith only [h1, h3a, h3b_le]
  have hcomb : E_T ≤
      (2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2 + 8 * C_step * (13 / 9) ^ 3 +
        12 * apConst) * ((τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ)) +
      (2 * apConst) * (ε * σ₁ ^ 2 * G) := by
    linarith only [hunroll, hTerm1, hTerm2, hTerm3]
  have hm1 : 2 * apConst ≤ mBound := le_max_left _ _
  have hm2 : 2 * (c₁ + 5) * (2 * C + 4) ^ 2 * (13 / 9) ^ 2 + 8 * C_step * (13 / 9) ^ 3 +
      12 * apConst ≤ mBound := le_max_right _ _
  have hq1 : 0 ≤ (τBar : ℝ) * L ^ 4 * σ ^ 2 * G / (T : ℝ) := by positivity
  have hq2 : 0 ≤ ε * σ₁ ^ 2 * G := by positivity
  exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_right hm2 hq1)
    (mul_le_mul_of_nonneg_right hm1 hq2))

/-- Main finite-time mean-square error guarantee for `Robust-TD` on any adapted Huber-contaminated
Markovian trajectory process. -/
theorem robustTD_mse_bound_of_huberProcess {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {D : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hD_L2 : ∀ x, MemLp id 2 (D x)) {R : S → ℝ} {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ)
    (hD_mean : ∀ x, ∫ r, r ∂(D x) = R x) (hR : ∀ x, |R x| ≤ rBar) (hD_var : ∀ x,
      variance id (D x) ≤ ρ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {T : ℕ} (hK : 1 ≤ K)
    (hT : 2 ≤ T) {γ ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hω_pos : 0 < ω)
    (hω : IsMinEigenvalueBound ϕ π ω) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁)
    (hT_burn : robustTDBurnIn c₁ (markovMixingTime P π) K T +
      operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) ≤ T)
    (hT_hor : horizonConst * (operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) : ℝ) *
      Real.log (T : ℝ) / (ω ^ 2 * (1 - γ) ^ 2) ≤ (T : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin K)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ → Ω → S) (rClean : ℕ → Ω → ℝ) (W : ℕ → Ω → Bool)
    (rAdv : ℕ → Ω → ℝ) (hs_meas : ∀ k, Measurable (s k)) (hrClean_meas : ∀ k, Measurable (rClean k))
    (hW_meas : ∀ k, Measurable (W k)) (hrAdv_meas : ∀ k, Measurable (rAdv k))
    (hIndep : ∀ t ≤ T, IndepFun (fun ω ↦ (fun k : Fin (t + 1) ↦ s k.val ω,
      fun k : Fin (t + 1) ↦ rClean k.val ω)) (fun ω (k : Fin (t + 1)) ↦ W k.val ω) μ)
    (hW_law : ∀ t ≤ T, μ.map (fun ω (k : Fin (t + 1)) ↦ W k.val ω) =
      Measure.pi fun _ : Fin (t + 1) ↦ corruptionCoinMeasure ε)
    (hXF_law : ∀ t ≤ T, μ.map (fun ω ↦ (fun k : Fin (t + 1) ↦ s k.val ω,
      fun k : Fin (t + 1) ↦ rClean k.val ω)) = markovPrefixLaw hP hπ_prob (t + 1) ⊗ₘ
        cleanProductKernel D (t + 1))
    (hMarkov : ∀ k d (u v : S),
      μ[fun ω ↦ if s (k + d) ω = u ∧ s (k + d + 1) ω = v then (1 : ℝ) else 0 |
          tdHistorySigma s (fun n ω ↦ if W n ω then rAdv n ω else rClean n ω) k] =ᵐ[μ]
        fun ω ↦ (P ^ d) (s k ω) u * P u v) :
    let τMix := markovMixingTime P π
    let α := robustTDStepSize ω γ T
    let τPrime := operatorMixingTime P π ϕ γ α
    let τBar := combinedMixingTime τPrime τMix
    let TBar := robustTDBurnIn c₁ τMix K T
    let θStar := tdFixedPoint P π ϕ R γ
    let σ₁ := noiseScale rBar ρ
    let σ := instanceScale θStar θ₀ rBar ρ
    let G := problemComplexityG K ω γ
    let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst τMix T TBar σ₁ ε θ₀
      (fun n ↦ s n ω) (fun n ↦ if W n ω then rAdv n ω else rClean n ω) k
    ∫ ω, tdErrorSq (θ T ω) θStar ∂μ ≤
      mainBoundConst c₁ * ((τBar : ℝ) * Real.log ((K : ℝ) * (T : ℝ)) ^ 4 * σ ^ 2 * G / (T : ℝ)) +
        mainBoundConst c₁ * (ε * σ₁ ^ 2 * G) := by
  intro τMix α τPrime τBar TBar θStar σ₁ σ G θ
  have : NeZero K := ⟨by omega⟩
  have hω1 : ω ≤ 1 := minEigenvalueBound_le_one hϕ hπ_prob hω
  have hγ_sub : 0 < 1 - γ := sub_pos.mpr hγ1
  have hγ_sub1 : 1 - γ ≤ 1 := by linarith only [hγ0]
  let β := ω * (1 - γ)
  have hβ_pos : 0 < β := mul_pos hω_pos hγ_sub
  have hβ_le1 : β ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ_sub1 hω_pos.le).trans (by linarith only [hω1])
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT : (9 / 13 : ℝ) < Real.log (T : ℝ) := (by linarith [Real.log_two_gt_d9] :
    (9 / 13 : ℝ) < Real.log 2).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hT))
  have hlogKT : (9 / 13 : ℝ) < Real.log ((K : ℝ) * (T : ℝ)) :=
    hlogT.trans_le (Real.log_le_log hT_pos (le_mul_of_one_le_left hT_pos.le
      (Nat.one_le_cast.mpr hK)))
  have hα_pos : 0 < α := by dsimp only [α]; rw [robustTDStepSize_def]; positivity
  have hop := operatorMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat hϕ hγ0 hγ1.le
    hα_pos
  have hτP1 : 1 ≤ τPrime := hop.1
  have hτM1 := (markovMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat).1
  have hC0 : 0 ≤ rumemUniversalConst := by rw [rumemUniversalConst_def]; norm_num
  have hmb_pos := markovBiasConst_pos rumemUniversalConst
  have hβ2_le_β : β ^ 2 ≤ β := by nlinarith only [hβ_pos, hβ_le1]
  rw [← mul_pow] at hT_hor
  have hT_hor' : horizonConst * (τPrime : ℝ) * Real.log (T : ℝ) ≤ β ^ 2 * (T : ℝ) := by
    dsimp only [τPrime, α, β]
    exact ((div_le_iff₀ (sq_pos_of_pos hβ_pos)).mp hT_hor).trans_eq (mul_comm _ _)
  have hα_eq : α = 4 * Real.log (T : ℝ) / (β * (T : ℝ)) := by
    dsimp only [α, β]; rw [robustTDStepSize_def]; field_simp [hω_pos.ne', hγ_sub.ne', hT_pos.ne']
  have hατ_le : α * (τPrime : ℝ) ≤ 1 / 8 := by
    have h32 : 32 * (τPrime : ℝ) * Real.log (T : ℝ) ≤ β * (T : ℝ) := by
      have hhor32 : 32 ≤ horizonConst := by rw [horizonConst_def]; exact le_max_left _ _
      have hmul : 32 * (τPrime : ℝ) * Real.log (T : ℝ) ≤
          horizonConst * (τPrime : ℝ) * Real.log (T : ℝ) := by gcongr
      exact hmul.trans (hT_hor'.trans (mul_le_mul_of_nonneg_right hβ2_le_β hT_pos.le))
    rw [hα_eq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hβ_pos hT_pos)]
    linarith only [h32]
  have hstep_contr :
      12 * α ^ 2 + markovBiasConst rumemUniversalConst * α ^ 2 * (τPrime : ℝ) ≤ α * β / 2 := by
    have h8 : 8 * (12 + markovBiasConst rumemUniversalConst) ≤ horizonConst := by
      rw [horizonConst_def]; exact le_max_right _ _
    have hτP_real : (1 : ℝ) ≤ (τPrime : ℝ) := by exact_mod_cast hτP1
    have h_hor2 : 8 * (12 + markovBiasConst rumemUniversalConst) * (τPrime : ℝ) * Real.log (T : ℝ) ≤
        β ^ 2 * (T : ℝ) := by
      have hm : 8 * (12 + markovBiasConst rumemUniversalConst) * (τPrime : ℝ) * Real.log (T : ℝ) ≤
          horizonConst * (τPrime : ℝ) * Real.log (T : ℝ) := by gcongr
      exact hm.trans hT_hor'
    have h_lin : (12 + markovBiasConst rumemUniversalConst * (τPrime : ℝ)) * α ≤ β / 2 := by
      have h12 : 12 + markovBiasConst rumemUniversalConst * (τPrime : ℝ) ≤
          (12 + markovBiasConst rumemUniversalConst) * (τPrime : ℝ) := by
        nlinarith only [hmb_pos, hτP_real]
      have hα_bd : (12 + markovBiasConst rumemUniversalConst) * (τPrime : ℝ) * α ≤ β / 2 := by
        rw [hα_eq, mul_div_assoc', div_le_iff₀ (mul_pos hβ_pos hT_pos)]
        linarith only [h_hor2]
      exact (mul_le_mul_of_nonneg_right h12 hα_pos.le).trans hα_bd
    have hmul := mul_le_mul_of_nonneg_left h_lin hα_pos.le
    linarith only [hmul]
  let r := 1 - α * β / 2
  have hr_ge0 : 0 ≤ r := by
    have h1 : α * β ≤ α * (τPrime : ℝ) := mul_le_mul_of_nonneg_left
      (hβ_le1.trans (by exact_mod_cast hτP1)) hα_pos.le
    dsimp only [r]; linarith only [h1, hατ_le]
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith only [mul_pos hα_pos hβ_pos]
  let C := rumemUniversalConst
  let C_step := 24 + 12 * (2 * C + 1) ^ 2 + markovBiasConst C
  let A_step := C_step * α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2
  let B_coeff := (α / β) * adversarialPerturbConst * (K : ℝ) * σ₁ ^ 2
  let L := Real.log ((K : ℝ) * (T : ℝ))
  let t₀ := TBar + τPrime
  have hrTm : ∀ k, Measurable (fun ω ↦ if W k ω then rAdv k ω else rClean k ω) := fun k ↦
    .ite ((hW_meas k) (measurableSet_singleton true)) (hrAdv_meas k) (hrClean_meas k)
  have h12_le : Real.log (12 * (K : ℝ) * T ^ 3) ≤ 7 * L := by
    have h12 : Real.log 12 < 5 / 2 := by
      rw [show (12 : ℝ) = 3 * 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
    have hK0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK)
    rw [mul_assoc, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    dsimp only [L]
    rw [Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith only [h12, hK0, hlogT]
  have hb_det (ω : Ω) (t : ℕ) (ht : TBar ≤ t) :
      ‖robustRewardVec ϕ C τMix T σ₁ ε (fun n ↦ s n ω)
          (fun n ↦ if W n ω then rAdv n ω else rClean n ω) t‖ ≤
        (2 * C * Real.sqrt (K : ℝ) + 1) * σ := by
    have ht_lb : 140000 * (τMix : ℝ) * L ^ 2 ≤ t :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (burnInConst_def ▸ hc₁)
        (Nat.cast_nonneg _)) (sq_nonneg L)).trans ((robustTDBurnIn_def c₁ τMix K T ▸
        Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    have hL12_0 : 0 ≤ Real.log (12 * (K : ℝ) * T ^ 3) := Real.log_nonneg
      ((by norm_num : (1 : ℝ) ≤ 12 * 1 * 2 ^ 3).trans (by gcongr <;> exact_mod_cast ‹_›))
    have hquad : (τMix : ℝ) * (2 * Real.log (12 * (K : ℝ) * T ^ 3)) ^ 2 ≤ t := by
      have hsq : (2 * Real.log (12 * (K : ℝ) * T ^ 3)) ^ 2 ≤ 196 * L ^ 2 := by
        nlinarith only [h12_le, hL12_0, hlogKT]
      nlinarith only [ht_lb, hsq, Nat.cast_nonneg (α := ℝ) τMix]
    exact norm_robustRewardVec_le_instanceScale
      (add_nonneg (robustTDThreshold_nonneg hC0 (noiseScale_nonneg rBar ρ) hK (by omega))
        (noiseScale_nonneg rBar ρ))
      (robustTDThreshold_le_two_mul hC0 (noiseScale_nonneg rBar ρ) hK hT hτM1
        (by linarith only [hε1]) hquad) hC0 (noiseScale_le_instanceScale θStar θ₀ rBar ρ)
  have hrec (k : ℕ) (hk : k < T - t₀) :
      ∫ ω, tdErrorSq (θ (t₀ + (k + 1)) ω) θStar ∂μ ≤
        r * (∫ ω, tdErrorSq (θ (t₀ + k) ω) θStar ∂μ) + A_step +
          B_coeff * (ε + L ^ 2 * (τMix : ℝ) * (1 / ((t₀ + k : ℕ) : ℝ))) := by
    let t := t₀ + k
    have ht_ge : TBar ≤ t := by omega
    have ht_le : t ≤ T := by omega
    have ht_lag : TBar + τPrime ≤ t := by omega
    have hrec_err := integral_tdErrorSq_succ_le hP hMC hπ_prob hπ_stat hϕ hD_prob hD_L2 hrBar hρ
      hD_mean hR hD_var hε0 hε1 hK hT hc₁ ht_ge ht_le hγ0 hγ1 hω_pos hω hα_pos θ₀ s rClean W rAdv
      hs_meas hrClean_meas hW_meas hrAdv_meas (hIndep t ht_le) (hW_law t ht_le) (hXF_law t ht_le)
    have hM_le := integral_markovBiasTerm_le hP hπ_prob hϕ θ₀ θStar hs_meas hrTm hγ0 hγ1.le hα_pos
      hτP1 hατ_le hK hC0 (instanceScale_nonneg ..) (norm_θStar_le_instanceScale ..) hb_det ht_lag
      (fun s₀ s₁ ↦ hop.2 τPrime le_rfl s₀ s₁) (fun u v ↦ by
        have hidx1 : (t - τPrime + 1) + (τPrime - 1) = t := by omega
        simpa only [hidx1] using hMarkov (t - τPrime + 1) (τPrime - 1) u v)
    have hdt_nn : 0 ≤ ∫ ω, tdErrorSq (θ t ω) θStar ∂μ :=
      integral_nonneg fun ω ↦ by rw [tdErrorSq_def]; exact sq_nonneg _
    have hBt_eq : (α / β) * perturbationBoundBt adversarialPerturbConst ε K T τMix t σ₁ =
        B_coeff * (ε + L ^ 2 * (τMix : ℝ) * (1 / ((t : ℕ) : ℝ))) := by
      rw [perturbationBoundBt_def]; dsimp only [B_coeff, L]; ring
    exact mse_step_combine hrec_err hM_le hstep_contr rfl hBt_eq hdt_nn
      (by exact_mod_cast hτP1) (Nat.cast_nonneg K) hC0
  let c : ℕ → ℝ := fun k ↦ ε + L ^ 2 * (τMix : ℝ) * (1 / (k : ℝ))
  have hunroll := unroll_geom_rec (D := fun k ↦ ∫ ω, tdErrorSq (θ (t₀ + k) ω) θStar ∂μ)
    (A := A_step) (B := B_coeff) (t₀ := t₀) (c := c) hr_ge0 (T - t₀) hrec
  rw [Nat.add_sub_of_le (hT_burn : t₀ ≤ T), Nat.add_zero] at hunroll
  have hsum_r : ∑ j ∈ range (T - t₀), r ^ j ≤ 2 / (α * β) :=
    (sum_geom_le hr_ge0 hr_lt1 (T - t₀)).trans_eq
      (by dsimp only [r]; rw [sub_sub_cancel]; field_simp [hα_pos.ne', hβ_pos.ne'])
  have hsum_c : ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) * c (t₀ + j) ≤
      ε * (2 / (α * β)) + L ^ 2 * (τMix : ℝ) * (1 + Real.log (T : ℝ)) := by
    have hsplit : ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) * c (t₀ + j) =
        ε * (∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j)) +
          L ^ 2 * (τMix : ℝ) *
            ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) * (1 / ((t₀ + j : ℕ) : ℝ)) := by
      simp_rw [c, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> refine sum_congr rfl fun j _ ↦ by ring
    have hgeom_rev : ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) =
        ∑ j ∈ range (T - t₀), r ^ j := by
      by_cases hm0 : T - t₀ = 0
      · simp [hm0]
      · exact Finset.sum_range_reflect (fun j ↦ r ^ j) (T - t₀)
    have ht0_1 : 1 ≤ TBar := by
      have hτM_real : (1 : ℝ) ≤ (τMix : ℝ) := by exact_mod_cast hτM1
      have hL2 : (9 / 13 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hlogKT]
      have hc1_14 : 140000 ≤ c₁ := burnInConst_def ▸ hc₁
      have hmul : (140000 : ℝ) ≤ c₁ * (τMix : ℝ) := by nlinarith only [hc1_14, hτM_real]
      have h14 : (0 : ℝ) < c₁ * (τMix : ℝ) * L ^ 2 := by nlinarith only [hmul, hL2]
      dsimp only [TBar, L] at h14 ⊢
      rw [robustTDBurnIn_def]
      exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr h14)
    have hinv_le :
        ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) * (1 / ((t₀ + j : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Ico 1 T, (1 / (k : ℝ)) := by
      have h1 : ∑ j ∈ range (T - t₀), r ^ (T - t₀ - 1 - j) * (1 / ((t₀ + j : ℕ) : ℝ)) ≤
          ∑ j ∈ range (T - t₀), (1 / ((t₀ + j : ℕ) : ℝ)) :=
        sum_le_sum fun j _ ↦ mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ hr_ge0 hr_lt1.le)
      have h2 : ∑ j ∈ range (T - t₀), (1 / ((t₀ + j : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico t₀ T, (1 / (k : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range]
      have h3 : ∑ k ∈ Finset.Ico t₀ T, (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Ico 1 T, (1 / (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ by positivity
      exact h1.trans (h2.trans_le h3)
    have hinv_log := hinv_le.trans (sum_inv_Ico_le_one_add_log hT)
    rw [hsplit, hgeom_rev]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum_r hε0)
      (mul_le_mul_of_nonneg_left hinv_log (by positivity))
  have hD0_le : ∫ ω, tdErrorSq (θ t₀ ω) θStar ∂μ ≤ (2 * C + 4) ^ 2 * (K : ℝ) * σ ^ 2 := by
    refine (integral_mono (integrable_tdErrorSq_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ θStar
      hs_meas hrTm t₀) (integrable_const _) fun ω ↦ tdErrorSq_burnIn_add_lag_le hϕ θ₀ θStar hγ0
      hγ1.le hα_pos.le hατ_le hK hC0 (instanceScale_nonneg ..) (norm_θStar_le_instanceScale ..)
      (norm_θ₀_le_instanceScale ..) (hb_det ω)).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hc₁_1 : 1 ≤ c₁ := (by norm_num : (1 : ℝ) ≤ 140000).trans (burnInConst_def ▸ hc₁)
  have hτP_bar : (τPrime : ℝ) ≤ (τBar : ℝ) := by
    dsimp only [τBar]; rw [combinedMixingTime_def]; exact_mod_cast le_max_left τPrime τMix
  have hτM_bar : (τMix : ℝ) ≤ (τBar : ℝ) := by
    dsimp only [τBar]; rw [combinedMixingTime_def]; exact_mod_cast le_max_right τPrime τMix
  have hTBar_bd : (TBar : ℝ) ≤ c₁ * (τMix : ℝ) * L ^ 2 + 1 := by
    dsimp only [TBar]; rw [robustTDBurnIn_def]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr_pow_le := mse_decay_pow_le hr_ge0 hr_lt1 rfl hα_pos hβ_pos hα_eq hT_pos hc₁_1 hτP1 hτM1
    hτP_bar hτM_bar hlogKT hT_burn hTBar_bd
  have h1_le_KG : (K : ℝ) ≤ G := by
    have hβ2_1 : β ^ 2 ≤ 1 := by nlinarith only [hβ_pos, hβ_le1]
    dsimp only [G]; rw [problemComplexityG_def]
    exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hω_pos) (sq_pos_of_pos hγ_sub))).mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (by rw [← mul_pow]; exact hβ2_1))
  have hK_eq_G : (K : ℝ) / β ^ 2 = G := by
    dsimp only [G, β]; rw [problemComplexityG_def, mul_pow]
  have hlogT_le_L : Real.log (T : ℝ) ≤ L :=
    Real.log_le_log hT_pos (le_mul_of_one_le_left hT_pos.le (Nat.one_le_cast.mpr hK))
  have hσ₁_sq : σ₁ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (noiseScale_nonneg rBar ρ)
    (noiseScale_le_instanceScale θStar θ₀ rBar ρ) 2
  have hE₀_nn : 0 ≤ ∫ ω, tdErrorSq (θ t₀ ω) θStar ∂μ :=
    integral_nonneg fun ω ↦ by rw [tdErrorSq_def]; exact sq_nonneg _
  have hap0 : 0 ≤ adversarialPerturbConst := by
    rw [adversarialPerturbConst_def]; positivity
  have hG_nn : 0 ≤ G := by dsimp only [G]; rw [problemComplexityG_def]; positivity
  exact mse_final_bound_combine hunroll hr_pow_le hD0_le hsum_r hsum_c rfl rfl hα_eq hK_eq_G
    h1_le_KG hτP_bar hτM_bar hlogT hlogT_le_L hlogKT hσ₁_sq hE₀_nn hc₁_1 hC0 (by positivity) hap0
    hε0 hα_pos hβ_pos hT_pos hG_nn

/-- Canonical-space specialization of `robustTD_mse_bound_of_huberProcess` onto
`onlineHuberTDLaw`. -/
theorem robustTD_mse_bound_onlineLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) (hD_L2 : ∀ x, MemLp id 2 (D x)) {R : S → ℝ}
    {rBar ρ : ℝ} (hrBar : 0 ≤ rBar) (hρ : 0 ≤ ρ) (hD_mean : ∀ x, ∫ r, r ∂(D x) = R x) (hR : ∀ x,
      |R x| ≤ rBar) (hD_var : ∀ x, variance id (D x) ≤ ρ ^ 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 /
      2) {T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) {γ ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hω_pos : 0 < ω)
    (hω : IsMinEigenvalueBound ϕ π ω) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁)
    (hT_burn : robustTDBurnIn c₁ (markovMixingTime P π) K T +
      operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) ≤ T)
    (hT_hor : horizonConst * (operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) : ℝ) *
      Real.log (T : ℝ) / (ω ^ 2 * (1 - γ) ^ 2) ≤ (T : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin K)) :
    let τMix := markovMixingTime P π
    let α := robustTDStepSize ω γ T
    let θStar := tdFixedPoint P π ϕ R γ
    let σ₁ := noiseScale rBar ρ
    let G := problemComplexityG K ω γ
    let μ := onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 (by linarith only [hε1] : ε ≤ 1)
    let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst τMix T
      (robustTDBurnIn c₁ τMix K T) σ₁ ε θ₀ (trajState ω) (trajObsReward ω) k
    ∫ ω, tdErrorSq (θ T ω) θStar ∂μ ≤
      mainBoundConst c₁ * ((combinedMixingTime (operatorMixingTime P π ϕ γ α) τMix : ℝ) *
          Real.log ((K : ℝ) * (T : ℝ)) ^ 4 * instanceScale θStar θ₀ rBar ρ ^ 2 * G /
          (T : ℝ)) +
        mainBoundConst c₁ * (ε * σ₁ ^ 2 * G) := by
  have hmS : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajState ω k) := by
    intro k; simp_rw [trajState_apply]; exact (measurable_pi_apply k).comp measurable_fst
  have hmC : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajCleanReward ω k) := by
    intro k; simp_rw [trajCleanReward_apply]
    exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hmW : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajCoin ω k) := by
    intro k; simp_rw [trajCoin_apply]
    exact (measurable_pi_apply k).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hmA : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajAdvReward ω k) := by
    intro k; simp_rw [trajAdvReward_apply]
    exact (measurable_pi_apply k).comp ((measurable_snd.comp measurable_snd).comp measurable_snd)
  have hε1' : ε ≤ 1 := by linarith only [hε1]
  have heq : (fun n (ω : OnlineHuberTDPath S) ↦ if trajCoin ω n then trajAdvReward ω n else
      trajCleanReward ω n) = fun n (ω : OnlineHuberTDPath S) ↦ trajObsReward ω n := by
    ext n ω
    exact (trajObsReward_apply ω n).symm
  have hmain := robustTD_mse_bound_of_huberProcess hP hMC hπ_prob hπ_stat hϕ hD_prob hD_L2 hrBar hρ
    hD_mean hR hD_var hε0 hε1 hK hT hγ0 hγ1 hω_pos hω hc₁ hT_burn hT_hor θ₀
    (fun k ω ↦ trajState ω k) (fun k ω ↦ trajCleanReward ω k) (fun k ω ↦ trajCoin ω k)
    (fun k ω ↦ trajAdvReward ω k) hmS hmC hmW hmA
    (fun t _ ↦ indepFun_prefix_coin_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1' (t + 1))
    (fun t _ ↦ onlineHuberTDLaw_map_coin hP hπ_prob hD_prob hQ_prob hε0 hε1' (t + 1))
    (fun t _ ↦ onlineHuberTDLaw_map_state_cleanReward hP hπ_prob hD_prob hQ_prob hε0 hε1' (t + 1))
    (fun k d u v ↦ by
      simpa only [heq] using
        condExp_pair_succ_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1' k d u v)
  simpa (config := { zetaHave := true }) only [← trajObsReward_apply] using hmain

/-- Existential universal-constant formulation of the main `Robust-TD` finite-time MSE guarantee. -/
theorem exists_robustTD_mse_bound.{u} :
    ∃ c₁ c₂ C_main : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 0 < C_main ∧
      ∀ {S : Type u} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
        {K : ℕ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P), IsErgodicMarkovChain P →
        ∀ {π : S → ℝ} (hπ_prob : IsProbDist π), IsStationaryMeasure P π →
        ∀ {ϕ : S → EuclideanSpace ℝ (Fin K)}, IsNormalizedFeature ϕ →
        ∀ {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
          (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)), (∀ x, MemLp id 2 (D x)) →
        ∀ {R : S → ℝ} {rBar ρ : ℝ}, 0 ≤ rBar → 0 ≤ ρ → (∀ x, ∫ r, r ∂(D x) = R x) →
        (∀ x, |R x| ≤ rBar) → (∀ x, variance id (D x) ≤ ρ ^ 2) →
        ∀ {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2),
        ∀ {T : ℕ}, 1 ≤ K → 2 ≤ T →
        ∀ {γ ω : ℝ}, 0 ≤ γ → γ < 1 → 0 < ω → IsMinEigenvalueBound ϕ π ω →
        robustTDBurnIn c₁ (markovMixingTime P π) K T +
          operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) ≤ T →
        c₂ * (operatorMixingTime P π ϕ γ (robustTDStepSize ω γ T) : ℝ) *
          Real.log (T : ℝ) / (ω ^ 2 * (1 - γ) ^ 2) ≤ (T : ℝ) →
        ∀ θ₀ : EuclideanSpace ℝ (Fin K),
        let α := robustTDStepSize ω γ T
        let τBar := combinedMixingTime (operatorMixingTime P π ϕ γ α) (markovMixingTime P π)
        let θStar := tdFixedPoint P π ϕ R γ
        let G := problemComplexityG K ω γ
        let μ := onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 (by linarith only [hε1] : ε ≤ 1)
        let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst (markovMixingTime P π) T
          (robustTDBurnIn c₁ (markovMixingTime P π) K T) (noiseScale rBar ρ) ε θ₀
          (trajState ω) (trajObsReward ω) k
        ∫ ω, tdErrorSq (θ T ω) θStar ∂μ ≤
          C_main * ((τBar : ℝ) * Real.log ((K : ℝ) * (T : ℝ)) ^ 4 *
              instanceScale θStar θ₀ rBar ρ ^ 2 * G / (T : ℝ)) +
            C_main * (ε * noiseScale rBar ρ ^ 2 * G) := by
  refine ⟨burnInConst, horizonConst, mainBoundConst burnInConst,
    by rw [burnInConst_def]; norm_num, one_le_horizonConst,
    mainBoundConst_pos burnInConst, fun {S} _ _ _ _ {K P} hP hMC {π}
      hπ_prob hπ_stat {ϕ} hϕ {D Q} hD_prob hQ_prob hD_L2 {R rBar ρ} hrBar hρ hD_mean hR hD_var
      {ε} hε0 hε1 {T} hK hT {γ ω} hγ0 hγ1 hω_pos hω hT_burn hT_hor θ₀ ↦
    robustTD_mse_bound_onlineLaw hP hMC hπ_prob hπ_stat hϕ hD_prob hQ_prob hD_L2 hrBar hρ hD_mean
      hR hD_var hε0 hε1 hK hT hγ0 hγ1 hω_pos hω le_rfl hT_burn hT_hor θ₀⟩

end MainConvergence

/-! ### 2. Intended-Domain Joint Non-Vacuity Witness -/

section Witness

/-- Concrete joint non-vacuity witness on `S = Fin 2` (`K = 1`, `P = Matrix.flipChainFinTwo`,
`γ = 1/2`, `ω = 1/2`, `ε = 1/100`, `Q = δ_{10000}`, `T = 2^44`) verifying that all hypotheses of
`robustTD_mse_bound_onlineLaw` hold simultaneously. -/
theorem witness_flipChainFinTwo_robustTD :
    let P := Matrix.flipChainFinTwo
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ϕ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ WithLp.toLp 2 fun _ ↦ if s = 0 then (1 : ℝ) else 1 / 2
    let D : Fin 2 → Measure ℝ := fun s ↦ Measure.dirac (if s = 0 then 1 else -1)
    let Q : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac (100 / (1 / 100))
    let R : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else -1
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    ∃ T : ℕ, 2 ≤ T ∧
      robustTDBurnIn burnInConst (markovMixingTime P π) 1 T +
        operatorMixingTime P π ϕ (1 / 2) (robustTDStepSize (1 / 2) (1 / 2) T) ≤ T ∧
      horizonConst * (operatorMixingTime P π ϕ (1 / 2) (robustTDStepSize (1 / 2) (1 / 2) T) : ℝ) *
        Real.log (T : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2) ≤ (T : ℝ) ∧
      let τMix := markovMixingTime P π
      let α := robustTDStepSize (1 / 2) (1 / 2) T
      let τPrime := operatorMixingTime P π ϕ (1 / 2) α
      let τBar := combinedMixingTime τPrime τMix
      let TBar := robustTDBurnIn burnInConst τMix 1 T
      let θStar := tdFixedPoint P π ϕ R (1 / 2)
      let σ₁ := noiseScale 1 0
      let σ := instanceScale θStar θ₀ 1 0
      let G := problemComplexityG 1 (1 / 2) (1 / 2)
      let μ := onlineHuberTDLaw (D := D) (Q := Q) (ε := 1 / 100)
        Matrix.isStochasticMatrix_flipChainFinTwo
        (⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two, π]⟩ : IsProbDist π)
        (fun s ↦ show IsProbabilityMeasure (D s) from by dsimp [D]; infer_instance)
        (fun s ↦ show IsProbabilityMeasure (Q s) from by dsimp [Q]; infer_instance)
        (by norm_num) (by norm_num)
      let θ := fun k ω ↦ robustTDIter ϕ (1 / 2) α rumemUniversalConst τMix T TBar σ₁ (1 / 100)
        θ₀ (trajState ω) (trajObsReward ω) k
      ∫ ω, tdErrorSq (θ T ω) θStar ∂μ ≤
        mainBoundConst burnInConst *
            ((τBar : ℝ) * Real.log ((1 : ℝ) * (T : ℝ)) ^ 4 * σ ^ 2 * G / (T : ℝ)) +
          mainBoundConst burnInConst * ((1 / 100 : ℝ) * σ₁ ^ 2 * G) := by
  intro P π ϕ D Q R θ₀
  have hP := Matrix.isStochasticMatrix_flipChainFinTwo
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two, π]⟩
  have hπ_stat : IsStationaryMeasure P π :=
    Matrix.isReversibleMeasure_flipChainFinTwo.isStationaryMeasure hP
  have hMC : IsErgodicMarkovChain P := by
    rw [isErgodicMarkovChain_iff_isPrimitive]
    refine ⟨hP.nonneg, 1, zero_lt_one, fun i j ↦ ?_⟩
    simp only [pow_one, P, Matrix.flipChainFinTwo_apply]; fin_cases i <;> fin_cases j <;> norm_num
  have hϕ : IsNormalizedFeature ϕ := by
    rw [isNormalizedFeature_iff]; intro s; fin_cases s
    · simp [ϕ, PiLp.norm_eq_of_L2]
    · simp [ϕ, PiLp.norm_eq_of_L2]; norm_num
  have hω : IsMinEigenvalueBound ϕ π (1 / 2) := by
    rw [isMinEigenvalueBound_def]; intro θ
    rw [inner_featureCovCLM_self, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, PiLp.inner_apply, ϕ, π]
    nlinarith only [sq_nonneg (θ 0)]
  have hD_L2 : ∀ x, MemLp id 2 (D x) := fun x ↦ by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact ⟨(measurable_id.pow_const 2).aestronglyMeasurable,
      by simp [D, HasFiniteIntegral, lintegral_dirac]⟩
  have hmix1 : mixingDist P π 1 ≤ 1 / 4 := by
    rw [mixingDist_le_iff (by norm_num)]; intro x
    rw [pow_one, tvDistVec_apply]
    fin_cases x <;> simp [P, π, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply] <;> norm_num
  have hτMix_le1 : markovMixingTime P π ≤ 1 := by
    rw [markovMixingTime_def]; exact markovMixingTimeEta_le le_rfl hmix1
  let T : ℕ := 2 ^ 44
  have hT2 : 2 ≤ T := by norm_num [T]
  have hlogT_gt : (9 / 13 : ℝ) < Real.log (T : ℝ) := (by linarith [Real.log_two_gt_d9] :
    (9 / 13 : ℝ) < Real.log 2).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hT2))
  have hlogT_le : Real.log (T : ℝ) ≤ 31 := by
    have hpow : (T : ℝ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num [T]
    rw [hpow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by norm_num [T])
  have hα_pos : 0 < robustTDStepSize (1 / 2) (1 / 2) T := by
    rw [robustTDStepSize_def]; positivity
  have hτP45 : operatorMixingTime P π ϕ (1 / 2) (robustTDStepSize (1 / 2) (1 / 2) T) ≤ 45 := by
    have hop_le := operatorMixingTime_le_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat hϕ
      (γ := 1 / 2) (by norm_num) (by norm_num) hα_pos
    have hdiv_le : 4 / robustTDStepSize (1 / 2) (1 / 2) T ≤ (2 : ℝ) ^ (44 : ℕ) := by
      rw [robustTDStepSize_def]
      have hT_eq : (T : ℝ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num [T]
      have h1 : 4 / (4 / ((1 / 2 : ℝ) * (1 - 1 / 2)) * (Real.log (T : ℝ) / (T : ℝ))) =
          (T : ℝ) / (4 * Real.log (T : ℝ)) := by
        field_simp [hlogT_gt.ne']
        ring
      rw [h1, ← hT_eq]
      have h4log : (1 : ℝ) ≤ 4 * Real.log (T : ℝ) :=
        (by norm_num : (1 : ℝ) ≤ 4 * (9 / 13)).trans
          (mul_le_mul_of_nonneg_left hlogT_gt.le (by norm_num))
      exact div_le_self (Nat.cast_nonneg T) h4log
    have hlogb_le : Real.logb 2 (4 / robustTDStepSize (1 / 2) (1 / 2) T) ≤ 44 := by
      refine ((Real.logb_le_logb (by norm_num) (div_pos (by norm_num) hα_pos)
        (by positivity)).mpr hdiv_le).trans_eq ?_
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
      norm_num
    have hceil : Nat.ceil (Real.logb 2 (4 / robustTDStepSize (1 / 2) (1 / 2) T)) ≤ 44 :=
      Nat.ceil_le.mpr (by simpa using hlogb_le)
    have hmul : Nat.ceil (Real.logb 2 (4 / robustTDStepSize (1 / 2) (1 / 2) T)) *
        markovMixingTime P π + 1 ≤ 44 * 1 + 1 := by
      gcongr
    exact hop_le.trans (by omega)
  have hTBar_le : robustTDBurnIn burnInConst (markovMixingTime P π) 1 T ≤ 134540001 := by
    rw [robustTDBurnIn_def, burnInConst_def]
    refine Nat.ceil_le.mpr ?_
    have hτM_real : (markovMixingTime P π : ℝ) ≤ 1 := by exact_mod_cast hτMix_le1
    have hsq : Real.log ((1 : ℝ) * (T : ℝ)) ^ 2 ≤ 961 := by
      rw [one_mul]; nlinarith only [hlogT_le, hlog_nn]
    have hbd : (140000 : ℝ) * (markovMixingTime P π : ℝ) * Real.log ((1 : ℝ) * (T : ℝ)) ^ 2 ≤
        134540001 := by
      nlinarith only [hsq, hτM_real, sq_nonneg (Real.log ((1 : ℝ) * (T : ℝ))),
        Nat.cast_nonneg (α := ℝ) (markovMixingTime P π)]
    simpa using hbd
  have hT_burn : robustTDBurnIn burnInConst (markovMixingTime P π) 1 T +
      operatorMixingTime P π ϕ (1 / 2) (robustTDStepSize (1 / 2) (1 / 2) T) ≤ T := by
    have hnum : (134540001 : ℕ) + 45 ≤ 2 ^ 44 := by norm_num
    omega
  have hT_hor : horizonConst * (operatorMixingTime P π ϕ (1 / 2)
      (robustTDStepSize (1 / 2) (1 / 2) T) : ℝ) * Real.log (T : ℝ) /
      ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2) ≤ (T : ℝ) := by
    have hhor_eq : horizonConst = 132797136 := by
      rw [horizonConst_def, markovBiasConst_def, driftConst_def, driftScaleConst_def,
        rumemUniversalConst_def]
      norm_num
    have hτP_real : (operatorMixingTime P π ϕ (1 / 2)
        (robustTDStepSize (1 / 2) (1 / 2) T) : ℝ) ≤ 45 := by exact_mod_cast hτP45
    rw [hhor_eq]
    have hmul : 132797136 * (operatorMixingTime P π ϕ (1 / 2)
          (robustTDStepSize (1 / 2) (1 / 2) T) : ℝ) * Real.log (T : ℝ) ≤
        132797136 * 45 * 31 := by
      gcongr
    have hnum := div_le_div_of_nonneg_right hmul
      (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2 * (1 - 1 / 2) ^ 2)
    have h244 : 132797136 * 45 * 31 / ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2) ≤ (T : ℝ) := by
      norm_num [T]
    exact hnum.trans h244
  refine ⟨T, hT2, hT_burn, hT_hor, ?_⟩
  have hmain := robustTD_mse_bound_onlineLaw hP hMC hπ_prob hπ_stat hϕ (R := R) (ε := 1 / 100)
    (fun s ↦ show IsProbabilityMeasure (D s) from by dsimp [D]; infer_instance)
    (fun s ↦ show IsProbabilityMeasure (Q s) from by dsimp [Q]; infer_instance)
    hD_L2 zero_le_one le_rfl (fun _ ↦ by simp [D, R])
    (fun x ↦ by fin_cases x <;> norm_num [R])
    (fun x ↦ by rw [variance_eq_integral measurable_id.aemeasurable]; fin_cases x <;> simp [D])
    (by norm_num) (by norm_num) le_rfl hT2 (by norm_num) (by norm_num) (by norm_num) hω le_rfl
    hT_burn hT_hor θ₀
  simpa (config := { zetaHave := true }) only [Nat.cast_one] using hmain

end Witness

end Papers.arxiv_2502_04662
