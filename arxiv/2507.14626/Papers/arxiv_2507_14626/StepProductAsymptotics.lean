module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.Defs

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step-Product Asymptotics and Bias-Decay Criteria for Stochastic Approximation CLTs

Formalizes the asymptotic rate of the linear contraction products
`\beta_n = \prod_{i=N_1}^n (1 - \tau / (i + 1))` (`\eqref{beta_{n}_growth_rate}`), the Stolz–Cesàro
asymptotics of the variance weights `\sum_{i=N_1}^n \gamma_i^2 / \beta_i^2`
(`\eqref{gamma_beta_ratio_series_tau_geq_1/2}`), and the unified bias-decay conditions
`\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}`.

## Main declarations

* `Papers.arxiv_2507_14626.stepContractionProd`: linear contraction product
  `\prod_{i=N_1}^n (1 - \tau / (i + 1))`.
* `Papers.arxiv_2507_14626.tendsto_stepContractionProd_mul_rpow`:
  `(n + 1)^\tau \beta_n \to c > 0` (`\eqref{beta_{n}_growth_rate}`).
* `Papers.arxiv_2507_14626.tendsto_inv_log_mul_sum_stepContractionRatio_sq`,
  `Papers.arxiv_2507_14626.tendsto_rpow_mul_sum_stepContractionRatio_sq`:
  Stolz–Cesàro variance-series limits (`\eqref{gamma_beta_ratio_series_tau_geq_1/2}`).
* `Papers.arxiv_2507_14626.DriftBiasDecay`, `Papers.arxiv_2507_14626.driftBiasDecay_zero`,
  `Papers.arxiv_2507_14626.driftBiasDecay_mul_const`,
  `Papers.arxiv_2507_14626.driftBiasDecay_of_eventually_le`,
  `Papers.arxiv_2507_14626.driftBiasDecay_of_isTheta_rpow`,
  `Papers.arxiv_2507_14626.driftBiasDecay_of_inv_succ`: unified bias-decay criteria for
  Theorems 4.7 and 4.12 and Corollary 4.8 (with `driftBiasDecay_zero` for Theorems 4.5 and 4.11).

## Source correspondence

* `Revision_first_draft.tex`:
  - `\eqref{many_definitions}`, `\eqref{beta_{n}_growth_rate}`:
    `stepContractionProd`, `tendsto_stepContractionProd_mul_rpow`.
  - `\eqref{gamma_beta_ratio_series_tau_geq_1/2}`:
    `tendsto_inv_log_mul_sum_stepContractionRatio_sq`,
    `tendsto_rpow_mul_sum_stepContractionRatio_sq`.
  - `\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}`,
    `\label{cor:main_1}`:
    `DriftBiasDecay`, `driftBiasDecay_of_isTheta_rpow`, `driftBiasDecay_of_inv_succ`.

## Formalization notes

* In `\eqref{many_definitions}` and `\eqref{beta_{n}_growth_rate}`, the source starts the
  product `\beta_n = \prod_{i=1}^n (1 - \tau \gamma_i)` at `i = 1`, which vanishes identically
  when `\tau = i + 1` for some small `i \ge 1`. Starting the product at `N_1 > 2 \tau - 1`
  avoids division by zero while preserving the exact asymptotic `(n + 1)^\tau \beta_n \to c > 0`.
* In `\eqref{series_convergence_criterion_5}`–`\eqref{series_convergence_criterion_7}`, pulling
  `(i + 1)^{2 \kappa}` outside the inner sum in the proof of Theorem 4.7 yields a double sum
  bounded below by `c_0 \sum (i + 1)^{\tau - 1}` that diverges for every `k(n) \ge 1`.
  `DriftBiasDecay` preserves the sharp unloosened weight `(t + 1)^{2 \kappa - 1}` inside the inner
  sum, which genuinely holds whenever `k(n) = \Theta(n^\alpha)` as in Corollary 4.8.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Linear Contraction Product Asymptotics (`\eqref{beta_{n}_growth_rate}`) -/

/-- Linear contraction product `\beta_n = \prod_{i = N_1}^n (1 - \tau / (i + 1))`
(`\eqref{many_definitions}`), started at `N_1` large enough that each factor lies in `(1/2, 1)`. -/
def stepContractionProd (N₁ : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc N₁ n, (1 - τ / ((i : ℝ) + 1))

theorem stepContractionProd_def (N₁ : ℕ) (τ : ℝ) (n : ℕ) :
    stepContractionProd N₁ τ n = ∏ i ∈ Finset.Icc N₁ n, (1 - τ / ((i : ℝ) + 1)) := by
  unfold stepContractionProd; rfl

theorem stepContractionProd_succ {N₁ n : ℕ} (hn : N₁ ≤ n) (τ : ℝ) :
    stepContractionProd N₁ τ (n + 1) =
      stepContractionProd N₁ τ n * (1 - τ / (((n + 1 : ℕ) : ℝ) + 1)) := by
  rw [stepContractionProd_def, stepContractionProd_def,
    Finset.prod_Icc_succ_top (by omega : N₁ ≤ n + 1)]

theorem stepContractionProd_pos {N₁ : ℕ} {τ : ℝ} (hN₁ : 2 * τ < (N₁ : ℝ) + 1) (n : ℕ) :
    0 < stepContractionProd N₁ τ n := by
  rw [stepContractionProd_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hiN : (N₁ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
  have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [sub_pos, div_lt_one hipos]
  linarith

private lemma neg_log_one_sub_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  constructor
  · have hle := Real.log_le_sub_one_of_pos h1x
    linarith
  · have hlog_inv : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := (Real.log_inv (1 - x)).symm
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [hlog_inv]
    have hdiff : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [h1x.ne']
      ring
    have hquad : x / (1 - x) ≤ x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith [sq_nonneg x]
    linarith

private lemma log_succ_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ∧
    Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  constructor
  · have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = Real.log (k : ℝ) - Real.log ((k : ℝ) + 1) :=
      Real.log_div hk0.ne' hk1.ne'
    have hle := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    have hinv : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']; ring
    rw [hlog, hinv] at hle
    linarith
  · have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
      Real.log_div hk1.ne' hk0.ne'
    have hle := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
    have hdiv : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      field_simp [hk0.ne']
    rw [hlog, hdiv] at hle
    linarith

private lemma tendsto_shifted_of_antitone_bddBelow {u : ℕ → ℝ} {N₁ : ℕ}
    (hanti : ∀ m ≥ N₁, u (m + 1) ≤ u m)
    {B₀ : ℝ} (hB₀ : ∀ m ≥ N₁, B₀ ≤ u m) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  let v : ℕ → ℝ := fun k ↦ u (N₁ + k)
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    dsimp [v]; rw [Nat.add_succ]; exact hanti (N₁ + k) (by omega)
  have hv_bdd : BddBelow (range v) := ⟨B₀, by rintro _ ⟨k, rfl⟩; exact hB₀ (N₁ + k) (by omega)⟩
  refine ⟨⨅ k, v k, ?_⟩
  have hlim := tendsto_atTop_ciInf hv_anti hv_bdd
  have hshift := hlim.comp (tendsto_sub_atTop_nat N₁)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop N₁] with n hn
  simp [v, Nat.add_sub_of_le hn]

private lemma tendsto_shifted_of_monotone_bddAbove {u : ℕ → ℝ} {N₁ : ℕ}
    (hmono : ∀ m ≥ N₁, u m ≤ u (m + 1)) {B₀ : ℝ} (hB₀ : ∀ m ≥ N₁, u m ≤ B₀) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  let v : ℕ → ℝ := fun k ↦ u (N₁ + k)
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun k ↦ by
    dsimp [v]; rw [Nat.add_succ]; exact hmono (N₁ + k) (by omega)
  have hv_bdd : BddAbove (range v) := ⟨B₀, by rintro _ ⟨k, rfl⟩; exact hB₀ (N₁ + k) (by omega)⟩
  refine ⟨⨆ k, v k, ?_⟩
  have hlim := tendsto_atTop_ciSup hv_mono hv_bdd
  have hshift := hlim.comp (tendsto_sub_atTop_nat N₁)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop N₁] with n hn
  simp [v, Nat.add_sub_of_le hn]

/-- **Linear contraction product asymptotic** (`\eqref{beta_{n}_growth_rate}`): for `0 < τ` and
`2 * τ < N₁ + 1`, there exists `c > 0` such that `(n + 1)^τ * β_n → c` as `n → ∞`. -/
theorem tendsto_stepContractionProd_mul_rpow {N₁ : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hN₁ : 2 * τ < (N₁ : ℝ) + 1) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ τ * stepContractionProd N₁ τ n) atTop (𝓝 c) := by
  let d : ℕ → ℝ := fun n ↦
    (∑ i ∈ Finset.Icc N₁ n, 1 / ((i : ℝ) + 1)) - Real.log ((n : ℝ) + 1)
  have hd_anti : ∀ m ≥ N₁, d (m + 1) ≤ d m := by
    intro m hm
    dsimp [d]
    rw [Finset.sum_Icc_succ_top (by omega : N₁ ≤ m + 1)]
    have hlog := (log_succ_sub_log_bounds (by omega : 1 ≤ m + 1)).1
    push_cast at hlog ⊢
    linarith
  have hd_low : ∀ n ≥ N₁, -Real.log ((N₁ : ℝ) + 1) ≤ d n := by
    intro n hn
    dsimp [d]
    have htel : Real.log ((n : ℝ) + 2) - Real.log ((N₁ : ℝ) + 1) ≤
        ∑ i ∈ Finset.Icc N₁ n, 1 / ((i : ℝ) + 1) := by
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have h := (log_succ_sub_log_bounds (by omega : 1 ≤ N₁ + 1)).2
        push_cast at h ⊢
        linarith [show Real.log ((N₁ : ℝ) + 2) = Real.log ((N₁ : ℝ) + 1 + 1) by ring_nf]
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega : N₁ ≤ m + 1)]
        have h := (log_succ_sub_log_bounds (by omega : 1 ≤ m + 2)).2
        push_cast at h ⊢
        have h' : Real.log ((m : ℝ) + 1 + 2) - Real.log ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1 + 1) := by
          convert h using 2 <;> ring
        calc Real.log ((m : ℝ) + 1 + 2) - Real.log ((N₁ : ℝ) + 1)
            = (Real.log ((m : ℝ) + 1 + 2) - Real.log ((m : ℝ) + 2)) +
                (Real.log ((m : ℝ) + 2) - Real.log ((N₁ : ℝ) + 1)) := by ring
          _ ≤ 1 / ((m : ℝ) + 1 + 1) + ∑ i ∈ Finset.Icc N₁ m, 1 / ((i : ℝ) + 1) :=
              add_le_add h' ih
          _ = ∑ i ∈ Finset.Icc N₁ m, 1 / ((i : ℝ) + 1) + 1 / ((m : ℝ) + 1 + 1) := by ring
    have hlog_mono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  obtain ⟨Ld, hLd⟩ := tendsto_shifted_of_antitone_bddBelow hd_anti hd_low
  let rem : ℕ → ℝ := fun i ↦ -Real.log (1 - τ / ((i : ℝ) + 1)) - τ / ((i : ℝ) + 1)
  have hrem_bounds : ∀ i ≥ N₁, 0 ≤ rem i ∧ rem i ≤ 2 * τ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i hi
    have hiN : (N₁ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hx1 : τ / ((i : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hipos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hb := neg_log_one_sub_bounds hx1
    dsimp [rem]
    refine ⟨by linarith [hb.1], ?_⟩
    have hsq : 2 * (τ / ((i : ℝ) + 1)) ^ 2 = 2 * τ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
      rw [div_pow, one_div]; ring
    linarith [hb.2, hsq]
  let e : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc N₁ n, rem i
  have hsum_inv_sq : Summable (fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun i : ℕ ↦ (1 : ℝ) / (i : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa using (summable_nat_add_iff 1).mpr hp
  obtain ⟨Le, hLe⟩ := tendsto_shifted_of_monotone_bddAbove (u := e) (N₁ := N₁)
    (fun m hm ↦ by
      dsimp only [e]
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
      linarith [(hrem_bounds (m + 1) (Nat.le_succ_of_le hm)).1])
    (B₀ := 2 * τ ^ 2 * ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2)
    (fun n _ ↦ by
      dsimp only [e]
      calc ∑ i ∈ Finset.Icc N₁ n, rem i
          ≤ ∑ i ∈ Finset.Icc N₁ n, 2 * τ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum fun i hi ↦ (hrem_bounds i (Finset.mem_Icc.mp hi).1).2
        _ = 2 * τ ^ 2 * ∑ i ∈ Finset.Icc N₁ n, 1 / ((i : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 2 * τ ^ 2 * ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2 := by
            gcongr; exact hsum_inv_sq.sum_le_tsum _ fun _ _ ↦ by positivity)
  refine ⟨Real.exp (-(τ * Ld + Le)), Real.exp_pos _, ?_⟩
  have hcomb : Tendsto (fun n : ℕ ↦ Real.exp (-(τ * d n + e n))) atTop
      (𝓝 (Real.exp (-(τ * Ld + Le)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds.mul hLd).add hLe).neg)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop N₁] with n _
  have hprod_pos := stepContractionProd_pos hN₁ n
  have hlog_prod : Real.log (stepContractionProd N₁ τ n) =
      ∑ i ∈ Finset.Icc N₁ n, Real.log (1 - τ / ((i : ℝ) + 1)) := by
    rw [stepContractionProd_def, Real.log_prod]
    intro i hi
    have hiN : (N₁ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
    have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hlt : τ / ((i : ℝ) + 1) < 1 := (div_lt_one hipos).mpr (by linarith)
    linarith
  have harg : -(τ * d n + e n) =
      Real.log (((n : ℝ) + 1) ^ τ * stepContractionProd N₁ τ n) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.log_mul (Real.rpow_pos_of_pos hn1 τ).ne' hprod_pos.ne',
      Real.log_rpow hn1, hlog_prod]
    dsimp only [d, e, rem]
    rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsum_eq : ∑ i ∈ Finset.Icc N₁ n,
        (τ * (1 / ((i : ℝ) + 1)) + (-Real.log (1 - τ / ((i : ℝ) + 1)) - τ / ((i : ℝ) + 1))) =
        ∑ i ∈ Finset.Icc N₁ n, -Real.log (1 - τ / ((i : ℝ) + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, Finset.sum_neg_distrib]
    ring
  rw [harg, Real.exp_log (mul_pos (Real.rpow_pos_of_pos (by positivity) τ) hprod_pos)]

/-! ### Stolz–Cesàro Variance-Series Limits (`\eqref{gamma_beta_ratio_series_tau_geq_1/2}`) -/

private lemma tendsto_one_add_inv_rpow (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) ^ p) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase

/-- Variance-series limit at the critical exponent `τ = 1/2`
(`\eqref{gamma_beta_ratio_series_tau_geq_1/2}`):
`(log(n + 1))⁻¹ * ∑_{i=N₁}^n (i + 1)⁻² / β_i^2 → c⁻²`. -/
theorem tendsto_inv_log_mul_sum_stepContractionRatio_sq {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {c : ℝ}
    (hc : 0 < c)
    (hbeta : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
      stepContractionProd N₁ (1 / 2) n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
      ∑ i ∈ Finset.Icc N₁ n, (((i : ℝ) + 1)⁻¹) ^ 2 /
        (stepContractionProd N₁ (1 / 2) i) ^ 2) atTop (𝓝 (c⁻¹ ^ 2)) := by
  let a : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.Icc N₁ (m - 1),
    (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ (1 / 2) i) ^ 2
  let b : ℕ → ℝ := fun m ↦ Real.log ((m : ℝ) + 1)
  have hb_mono : StrictMono b := fun m n hmn ↦
    Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hb_top : Tendsto b atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hbeta_pos : ∀ n, 0 < stepContractionProd N₁ (1 / 2) n :=
    stepContractionProd_pos (by
      have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith)
  have hratio_term : Tendsto (fun m : ℕ ↦
      ((((m : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ (1 / 2) m) ^ 2) *
        ((m : ℝ) + 1)) atTop (𝓝 (c⁻¹ ^ 2)) := by
    refine ((hbeta.inv₀ hc.ne').pow 2).congr fun m ↦ ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsq : (((m : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm1.le]; norm_num
    rw [mul_inv, mul_pow, inv_pow, hsq]
    field_simp [hm1.ne', (hbeta_pos m).ne']
  have hlog_step : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (b (m + 1) - b m)) atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          fun m : ℕ ↦ 1 - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        ext m; push_cast; field_simp; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m _
      dsimp [b]
      have h := (log_succ_sub_log_bounds (by omega : 1 ≤ m + 1)).1
      push_cast at h ⊢
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc ((m : ℝ) + 1) / ((m : ℝ) + 2) = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1 + 1)) := by ring
        _ ≤ ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h hm1.le
    · filter_upwards [eventually_ge_atTop 1] with m _
      dsimp [b]
      have h := (log_succ_sub_log_bounds (by omega : 1 ≤ m + 1)).2
      push_cast at h ⊢
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left h hm1.le
        _ = 1 := mul_one_div_cancel hm1.ne'
  have hsc : Tendsto (fun m : ℕ ↦ (b (m + 1) - b m)⁻¹ * (a (m + 1) - a m)) atTop (𝓝 (c⁻¹ ^ 2)) := by
    have hdiv := hratio_term.div hlog_step one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with m hm
    dsimp [a]
    have hm_sub : m - 1 + 1 = m := by omega
    have hsplit : ∑ i ∈ Finset.Icc N₁ m,
          (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ (1 / 2) i) ^ 2 =
        ∑ i ∈ Finset.Icc N₁ (m - 1),
          (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ (1 / 2) i) ^ 2 +
        (((m : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ (1 / 2) m) ^ 2 := by
      conv_lhs => rw [← hm_sub]
      rw [Finset.sum_Icc_succ_top (by omega : N₁ ≤ m - 1 + 1), hm_sub]
    rw [hsplit, add_sub_cancel_left]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbm : b (m + 1) - b m ≠ 0 := (sub_pos.mpr (hb_mono (Nat.lt_succ_self m))).ne'
    field_simp [hm1.ne', hbm]
  have hshift :=
    (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hsc).comp (tendsto_add_atTop_nat 1)
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℕ) : ℝ) + 1) /
      Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hdiff0 : Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sub_nonneg.mpr
          (Real.log_le_log (by positivity) (by push_cast; linarith)))
        (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      have h := (log_succ_sub_log_bounds (by omega : 1 ≤ n + 1)).2
      push_cast at h ⊢
      exact h
    have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hb_top
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add (hdiff0.mul hinv_log)
    rw [mul_zero, add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hlog0 : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    field_simp [hlog0]; ring
  have hmul := hshift.mul hlog_ratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp [a, b, smul_eq_mul]
  have hlog0 : Real.log ((n : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  have hlog1 : Real.log (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1 + 1))).ne'
  field_simp [hlog0, hlog1]

/-- Variance-series limit in the supercritical regime `τ > 1/2`
(`\eqref{gamma_beta_ratio_series_tau_geq_1/2}`):
`(n + 1)^{1 - 2τ} * ∑_{i=N₁}^n (i + 1)⁻² / β_i^2 → c⁻² / (2τ - 1)`. -/
theorem tendsto_rpow_mul_sum_stepContractionRatio_sq {N₁ : ℕ} {τ c : ℝ} (hτ : 1 / 2 < τ)
    (hN₁ : 2 * τ < (N₁ : ℝ) + 1) (hc : 0 < c)
    (hbeta : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ τ *
      stepContractionProd N₁ τ n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - 2 * τ) *
      ∑ i ∈ Finset.Icc N₁ n, (((i : ℝ) + 1)⁻¹) ^ 2 /
        (stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 (c⁻¹ ^ 2 / (2 * τ - 1))) := by
  have h2τ : 0 < 2 * τ - 1 := by linarith
  have hN₁_pos : 1 ≤ N₁ := by
    have hgt1 : (1 : ℝ) < (N₁ : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (N₁ : ℝ) := by linarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  let a : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.Icc N₁ (m - 1),
    (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2
  let b : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (2 * τ - 1)
  have hb_mono : StrictMono b := fun m n hmn ↦
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1) h2τ
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop h2τ).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hbeta_pos : ∀ n, 0 < stepContractionProd N₁ τ n := stepContractionProd_pos hN₁
  have hratio_term : Tendsto (fun m : ℕ ↦
      ((((m : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ m) ^ 2) *
        ((m : ℝ) + 1) ^ (2 - 2 * τ)) atTop (𝓝 (c⁻¹ ^ 2)) := by
    refine ((hbeta.inv₀ hc.ne').pow 2).congr fun m ↦ ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [mul_inv, mul_pow, inv_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ τ),
      ← Real.rpow_mul hm1.le, ← Real.rpow_neg hm1.le, inv_pow, inv_pow, div_eq_mul_inv]
    have hpow_comb : ((m : ℝ) + 1) ^ (-(2 : ℝ)) * ((m : ℝ) + 1) ^ (2 - 2 * τ) =
        ((m : ℝ) + 1) ^ (-(τ * (2 : ℕ))) := by
      rw [← Real.rpow_add hm1]; congr 1; push_cast; ring
    have hinv_sq : (((m : ℝ) + 1) ^ 2)⁻¹ = ((m : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hm1.le]; norm_num
    rw [hinv_sq]
    calc ((m : ℝ) + 1) ^ (-(τ * (2 : ℕ))) * ((stepContractionProd N₁ τ m) ^ 2)⁻¹
        = (((m : ℝ) + 1) ^ (-(2 : ℝ)) * ((m : ℝ) + 1) ^ (2 - 2 * τ)) *
            ((stepContractionProd N₁ τ m) ^ 2)⁻¹ := by rw [hpow_comb]
      _ = ((m : ℝ) + 1) ^ (-(2 : ℝ)) * ((stepContractionProd N₁ τ m) ^ 2)⁻¹ *
            ((m : ℝ) + 1) ^ (2 - 2 * τ) := by ring
  have hb_step : Tendsto (fun m : ℕ ↦ (b (m + 1) - b m) * ((m : ℝ) + 1) ^ (2 - 2 * τ))
      atTop (𝓝 (2 * τ - 1)) := by
    have hderiv_at1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * τ - 1)) (2 * τ - 1) 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := 2 * τ - 1) (x := 1) (Or.inl one_ne_zero)
    have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div _,
        Eventually.of_forall fun m ↦ inv_ne_zero (by positivity)⟩
    refine (hderiv_at1.tendsto_slope_zero.comp hseq).congr fun m ↦ ?_
    simp only [Function.comp_def, smul_eq_mul, inv_inv, Real.one_rpow, b]
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1_eq : 1 + ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
    rw [h1_eq, Real.div_rpow (by positivity) hm1.le, div_sub_one
      (Real.rpow_pos_of_pos hm1 _).ne', mul_div_assoc', div_eq_mul_inv, ← Real.rpow_neg hm1.le]
    have hpow_merge : ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (-(2 * τ - 1)) =
        ((m : ℝ) + 1) ^ (2 - 2 * τ) := by
      rw [show (2 - 2 * τ : ℝ) = 1 + -(2 * τ - 1) by ring, Real.rpow_add hm1, Real.rpow_one]
    calc ((m : ℝ) + 1) *
          (((m : ℝ) + 1 + 1) ^ (2 * τ - 1) - ((m : ℝ) + 1) ^ (2 * τ - 1)) *
            ((m : ℝ) + 1) ^ (-(2 * τ - 1))
        = (((m : ℝ) + 1 + 1) ^ (2 * τ - 1) - ((m : ℝ) + 1) ^ (2 * τ - 1)) *
            (((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (-(2 * τ - 1))) := by ring
      _ = (((m : ℝ) + 1 + 1) ^ (2 * τ - 1) - ((m : ℝ) + 1) ^ (2 * τ - 1)) *
            ((m : ℝ) + 1) ^ (2 - 2 * τ) := by rw [hpow_merge]
  have hsc : Tendsto (fun m : ℕ ↦ (b (m + 1) - b m)⁻¹ * (a (m + 1) - a m))
      atTop (𝓝 (c⁻¹ ^ 2 / (2 * τ - 1))) := by
    refine (hratio_term.div hb_step h2τ.ne').congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with m hm
    dsimp [a]
    have hm_sub : m - 1 + 1 = m := by omega
    have hsplit : ∑ i ∈ Finset.Icc N₁ m,
          (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2 =
        ∑ i ∈ Finset.Icc N₁ (m - 1),
          (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2 +
        (((m : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ m) ^ 2 := by
      conv_lhs => rw [← hm_sub]
      rw [Finset.sum_Icc_succ_top (by omega : N₁ ≤ m - 1 + 1), hm_sub]
    rw [hsplit, add_sub_cancel_left]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpow_ne : ((m : ℝ) + 1) ^ (2 - 2 * τ) ≠ 0 := (Real.rpow_pos_of_pos hm1 _).ne'
    have hbm : b (m + 1) - b m ≠ 0 := (sub_pos.mpr (hb_mono (Nat.lt_succ_self m))).ne'
    field_simp [hpow_ne, hbm]
  have hshift :=
    (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hsc).comp (tendsto_add_atTop_nat 1)
  have hb_ratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) := by
    refine (tendsto_one_add_inv_rpow (2 * τ - 1)).congr fun n ↦ ?_
    dsimp [b]; push_cast
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← Real.div_rpow (by positivity) hn1.le]
    congr 1; field_simp [hn1.ne']
  have hmul := hshift.mul hb_ratio
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  dsimp [a, b, smul_eq_mul]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbn : ((n : ℝ) + 1) ^ (2 * τ - 1) ≠ 0 := (Real.rpow_pos_of_pos hn1 _).ne'
  have hbn1 : (((n + 1 : ℕ) : ℝ) + 1) ^ (2 * τ - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hrpow_eq : ((n : ℝ) + 1) ^ (1 - 2 * τ) = (((n : ℝ) + 1) ^ (2 * τ - 1))⁻¹ := by
    rw [show (1 - 2 * τ : ℝ) = -(2 * τ - 1) by ring, Real.rpow_neg hn1.le]
  rw [hrpow_eq]
  field_simp [hbn, hbn1]

/-! ### Unified Bias-Decay Criteria -/

/-- Unified drift-bias decay condition on an upper bound sequence `b : ℕ → ℝ` for
`sup_{y ∈ [-1, 1]} |h_n(y) - h(y)|`, generalizing `\eqref{series_convergence_criterion_5}`–
`\eqref{series_convergence_criterion_7}` across both constant and growing sample sizes. -/
def DriftBiasDecay (n₀ : ℕ) (τ : ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ n ≥ n₀, 0 ≤ b n) ∧
  (τ < 1 / 2 →
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) * b i) ∧
    ∃ κ : ℝ, τ / 2 < κ ∧ κ < τ ∧
      Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t)) ∧
  (τ = 1 / 2 →
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * b i) atTop (𝓝 0) ∧
    ∃ κ : ℝ, 1 / 4 < κ ∧ κ < 1 / 2 ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
        ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0)) ∧
  (1 / 2 < τ →
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i) atTop (𝓝 0) ∧
    ∃ κ : ℝ, 1 / 2 < κ ∧ κ < τ ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
        ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0))

/-- Definitional characterization of `DriftBiasDecay`. -/
theorem driftBiasDecay_def (n₀ : ℕ) (τ : ℝ) (b : ℕ → ℝ) :
    DriftBiasDecay n₀ τ b ↔
      (∀ n ≥ n₀, 0 ≤ b n) ∧
      (τ < 1 / 2 →
        Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) * b i) ∧
        ∃ κ : ℝ, τ / 2 < κ ∧ κ < τ ∧
          Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t)) ∧
      (τ = 1 / 2 →
        Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * b i) atTop (𝓝 0) ∧
        ∃ κ : ℝ, 1 / 4 < κ ∧ κ < 1 / 2 ∧
          Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0)) ∧
      (1 / 2 < τ →
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i) atTop (𝓝 0) ∧
        ∃ κ : ℝ, 1 / 2 < κ ∧ κ < τ ∧
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
            ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0)) := by
  unfold DriftBiasDecay; rfl

theorem driftBiasDecay_zero (n₀ : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    DriftBiasDecay n₀ τ (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ le_rfl, fun hlt ↦ ?_, fun _ ↦ ?_, fun hgt ↦ ?_⟩
  · refine ⟨by simp, 3 * τ / 4, by linarith, by linarith, ?_⟩
    simp
  · refine ⟨by simp, 3 / 8, by norm_num, by norm_num, by simp⟩
  · refine ⟨by simp, (τ + 1 / 2) / 2, by linarith, by linarith, by simp⟩

private lemma summable_one_add_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ α) := by
  have hp : Summable (fun i : ℕ ↦ ((i : ℝ) ^ (-α))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine ((summable_nat_add_iff 1).mpr hp).congr fun i ↦ ?_
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  push_cast
  rw [← Real.rpow_neg hi1.le, neg_neg]

private lemma sum_Icc_rpow_le (n₀ m : ℕ) {α : ℝ} (hα : -1 < α) :
    ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α ≤ 1 + (α + 1)⁻¹ * ((m : ℝ) + 2) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hderiv : ∀ {a b : ℝ}, 0 < a → a < b →
      ∃ ξ ∈ Ioo a b, b ^ (α + 1) - a ^ (α + 1) = (α + 1) * ξ ^ α * (b - a) := by
    intro a b ha hab
    have hd : ∀ x ∈ Ioo a b,
        HasDerivAt (fun u : ℝ ↦ u ^ (α + 1)) ((α + 1) * x ^ α) x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      simpa using Real.hasDerivAt_rpow_const (p := α + 1) (x := x) (Or.inl hx0)
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (α + 1)) (Icc a b) := fun x hx ↦
      (Real.continuousAt_rpow_const x (α + 1)
        (Or.inl (by linarith [hx.1]))).continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (α + 1))
      (fun x ↦ (α + 1) * x ^ α) hab hcont hd
    exact ⟨ξ, hξ, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hmv.symm⟩
  by_cases hα0 : 0 ≤ α
  · have hstep : ∀ t : ℕ, ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * (((t + 1 : ℕ) : ℝ) + 1) ^ (α + 1) -
        (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) := by
      intro t
      obtain ⟨ξ, hξ, hsl⟩ := hderiv (by positivity : (0 : ℝ) < (t : ℝ) + 1)
        (by linarith : (t : ℝ) + 1 < (t : ℝ) + 2)
      have hpow : ((t : ℝ) + 1) ^ α ≤ ξ ^ α := Real.rpow_le_rpow (by positivity) hξ.1.le hα0
      push_cast
      have hsl' : ((t : ℝ) + 2) ^ (α + 1) - ((t : ℝ) + 1) ^ (α + 1) = (α + 1) * ξ ^ α := by
        linarith
      have h2 : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
      rw [h2]
      calc ((t : ℝ) + 1) ^ α ≤ ξ ^ α := hpow
        _ = (α + 1)⁻¹ * ((α + 1) * ξ ^ α) := by field_simp [hα1.ne']
        _ = (α + 1)⁻¹ * (((t : ℝ) + 2) ^ (α + 1) - ((t : ℝ) + 1) ^ (α + 1)) := by rw [hsl']
        _ = (α + 1)⁻¹ * ((t : ℝ) + 2) ^ (α + 1) - (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) := by ring
    by_cases hnm : n₀ ≤ m
    · have htel : ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α ≤
          (α + 1)⁻¹ * (((m + 1 : ℕ) : ℝ) + 1) ^ (α + 1) -
          (α + 1)⁻¹ * ((n₀ : ℝ) + 1) ^ (α + 1) := by
        induction m, hnm using Nat.le_induction with
        | base => simpa using hstep n₀
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega : n₀ ≤ k + 1)]
          linarith [ih, hstep (k + 1)]
      have hcast_eq : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast_eq] at htel
      have hnonneg1 : 0 ≤ (α + 1)⁻¹ * ((n₀ : ℝ) + 1) ^ (α + 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      linarith
    · rw [Finset.Icc_eq_empty (by omega : ¬ n₀ ≤ m), Finset.sum_empty]
      have hnonneg : 0 ≤ (α + 1)⁻¹ * ((m : ℝ) + 2) ^ (α + 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      linarith
  · push Not at hα0
    have hstep1 : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) - (α + 1)⁻¹ * (t : ℝ) ^ (α + 1) := by
      intro t ht
      have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨ξ, hξ, hsl⟩ := hderiv ht0 (by linarith : (t : ℝ) < (t : ℝ) + 1)
      have hpow : ((t : ℝ) + 1) ^ α ≤ ξ ^ α :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ht0 hξ.1) hξ.2.le hα0.le
      have hdiff : ((t : ℝ) + 1) - (t : ℝ) = 1 := by ring
      rw [hdiff, mul_one] at hsl
      calc ((t : ℝ) + 1) ^ α ≤ ξ ^ α := hpow
        _ = (α + 1)⁻¹ * ((α + 1) * ξ ^ α) := by field_simp [hα1.ne']
        _ = (α + 1)⁻¹ * (((t : ℝ) + 1) ^ (α + 1) - (t : ℝ) ^ (α + 1)) := by rw [hsl]
        _ = (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) - (α + 1)⁻¹ * (t : ℝ) ^ (α + 1) := by ring
    by_cases hm1 : 1 ≤ m
    · have htel : ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1) ^ α ≤
          (α + 1)⁻¹ * ((m : ℝ) + 1) ^ (α + 1) - (α + 1)⁻¹ * (1 : ℝ) ^ (α + 1) := by
        induction m, hm1 using Nat.le_induction with
        | base => simpa using hstep1 1 le_rfl
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
          have hs := hstep1 (k + 1) (by omega)
          push_cast at hs ⊢
          linarith [ih, hs]
      have hsub : Finset.Icc n₀ m ⊆ insert 0 (Finset.Icc 1 m) := by
        intro t ht; simp only [Finset.mem_Icc, Finset.mem_insert] at ht ⊢; omega
      have hle_split : ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α ≤
          1 + ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1) ^ α := by
        calc ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α
            ≤ ∑ t ∈ insert 0 (Finset.Icc 1 m), ((t : ℝ) + 1) ^ α :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
          _ = 1 + ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1) ^ α := by
              rw [Finset.sum_insert (by simp)]; simp
      have hpow_le : ((m : ℝ) + 1) ^ (α + 1) ≤ ((m : ℝ) + 2) ^ (α + 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hα1.le
      have hnonneg2 : 0 ≤ (α + 1)⁻¹ * (1 : ℝ) ^ (α + 1) := by positivity
      have hmul_le : (α + 1)⁻¹ * ((m : ℝ) + 1) ^ (α + 1) ≤
          (α + 1)⁻¹ * ((m : ℝ) + 2) ^ (α + 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    · have hm0 : m = 0 := by omega
      subst hm0
      have hsub0 : Finset.Icc n₀ 0 ⊆ {0} := by
        intro t ht; simp only [Finset.mem_Icc, Finset.mem_singleton] at ht ⊢; omega
      have hle0 : ∑ t ∈ Finset.Icc n₀ 0, ((t : ℝ) + 1) ^ α ≤ 1 := by
        calc ∑ t ∈ Finset.Icc n₀ 0, ((t : ℝ) + 1) ^ α
            ≤ ∑ t ∈ ({0} : Finset ℕ), ((t : ℝ) + 1) ^ α :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub0
                fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
          _ = 1 := by simp
      have hnonneg3 : 0 ≤ (α + 1)⁻¹ * ((0 : ℝ) + 2) ^ (α + 1) := by positivity
      linarith

private lemma sum_Icc_inv_succ_le (n₀ m : ℕ) :
    ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((m : ℝ) + 1) := by
  by_cases hm1 : 1 ≤ m
  · have htel : ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1)⁻¹ ≤
        Real.log ((m : ℝ) + 1) - Real.log 1 := by
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
        have h := (log_succ_sub_log_bounds le_rfl).1
        simpa [one_div] using h
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have h := (log_succ_sub_log_bounds (by omega : 1 ≤ k + 1)).1
        push_cast at h ⊢
        rw [one_div] at h
        linarith
    have hsub : Finset.Icc n₀ m ⊆ insert 0 (Finset.Icc 1 m) := by
      intro t ht; simp only [Finset.mem_Icc, Finset.mem_insert] at ht ⊢; omega
    have hle_split : ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1)⁻¹ ≤
        1 + ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1)⁻¹ := by
      calc ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1)⁻¹
          ≤ ∑ t ∈ insert 0 (Finset.Icc 1 m), ((t : ℝ) + 1)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 1 + ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1)⁻¹ := by
            rw [Finset.sum_insert (by simp)]; simp
    rw [Real.log_one, sub_zero] at htel
    linarith
  · have hm0 : m = 0 := by omega
    subst hm0
    have hsub0 : Finset.Icc n₀ 0 ⊆ {0} := by
      intro t ht; simp only [Finset.mem_Icc, Finset.mem_singleton] at ht ⊢; omega
    have hle0 : ∑ t ∈ Finset.Icc n₀ 0, ((t : ℝ) + 1)⁻¹ ≤ 1 := by
      calc ∑ t ∈ Finset.Icc n₀ 0, ((t : ℝ) + 1)⁻¹
          ≤ ∑ t ∈ ({0} : Finset ℕ), ((t : ℝ) + 1)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ ↦ by positivity
        _ = 1 := by simp
    simp [hle0]

private lemma tendsto_one_add_rpow_neg_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-γ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hγ).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def] using h

private lemma tendsto_rpow_mul_sum_Icc_rpow_zero {n₀ : ℕ} {β α : ℝ} (hβ : β < 0)
    (hβα : β + α + 1 < 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ α)
      atTop (𝓝 0) := by
  by_cases hα_lt : α < -1
  · let S := ∑' i : ℕ, ((i : ℝ) + 1) ^ α
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * S) atTop (𝓝 0) := by
      have h1 := (tendsto_one_add_rpow_neg_zero (by linarith : 0 < -β)).mul_const S
      rw [zero_mul] at h1
      simpa [neg_neg] using h1
    refine squeeze_zero
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        ((summable_one_add_rpow_of_lt_neg_one hα_lt).sum_le_tsum (Finset.Icc n₀ n)
          fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
      hlim
  · by_cases hα_eq : α = -1
    · subst hα_eq
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * (1 + Real.log ((n : ℝ) + 1)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_one_add_rpow_neg_zero (by linarith : 0 < -β)
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * Real.log ((n : ℝ) + 1))
            atTop (𝓝 0) := by
          set γ := -β
          have hγ : 0 < γ := by dsimp [γ]; linarith
          have hhalf : 0 < γ / 2 := by positivity
          have hlog1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            ((tendsto_rpow_atTop hhalf).comp
              (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
          have hpow1 := tendsto_one_add_rpow_neg_zero hhalf
          have hprod := (hpow1.mul hlog1).const_mul (2 / γ)
          rw [zero_mul, mul_zero] at hprod
          refine hprod.congr fun n ↦ ?_
          simp only [Function.comp_def, pow_one, one_mul, add_zero]
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [Real.log_rpow hn1]
          have hdiv_rpow : (γ / 2 * Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (γ / 2) =
              (γ / 2) * Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(γ / 2)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hn1.le]
          rw [hdiv_rpow]
          calc (2 / γ) * (((n : ℝ) + 1) ^ (-(γ / 2)) *
                ((γ / 2) * Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(γ / 2))))
              = ((2 / γ) * (γ / 2)) *
                  (((n : ℝ) + 1) ^ (-(γ / 2)) * ((n : ℝ) + 1) ^ (-(γ / 2))) *
                  Real.log ((n : ℝ) + 1) := by ring
            _ = ((n : ℝ) + 1) ^ β * Real.log ((n : ℝ) + 1) := by
                rw [← Real.rpow_add hn1, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ.ne'],
                  one_mul, show -(γ / 2) + -(γ / 2) = β by dsimp [γ]; ring]
        simpa [mul_add] using h1.add h2
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
        (fun n ↦ ?_) hlim
      have heq : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-1 : ℝ) =
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ Real.rpow_neg_one ((i : ℝ) + 1)
      rw [heq]
      exact mul_le_mul_of_nonneg_left (sum_Icc_inv_succ_le n₀ n)
        (Real.rpow_nonneg (by positivity) _)
    · have hα_gt : -1 < α := lt_of_le_of_ne (not_lt.mp hα_lt) (Ne.symm hα_eq)
      have hα1 : 0 < α + 1 := by linarith
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β) atTop (𝓝 0) := by
        simpa [neg_neg] using tendsto_one_add_rpow_neg_zero (by linarith : 0 < -β)
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (β + α + 1) *
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (α + 1)) atTop (𝓝 0) := by
        have hp1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (β + α + 1)) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_one_add_rpow_neg_zero (by linarith : 0 < -(β + α + 1))
        have hp2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (α + 1))
            atTop (𝓝 1) := by
          refine (tendsto_one_add_inv_rpow (α + 1)).congr fun n ↦ ?_
          congr 1; field_simp; ring
        simpa using hp1.mul hp2
      have hlim := h1.add (by simpa using h2.const_mul (α + 1)⁻¹)
      rw [add_zero] at hlim
      refine squeeze_zero
        (g := fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * (1 + (α + 1)⁻¹ * ((n : ℝ) + 2) ^ (α + 1)))
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
        (fun n ↦ mul_le_mul_of_nonneg_left (sum_Icc_rpow_le n₀ n hα_gt)
          (Real.rpow_nonneg (by positivity) _))
        (hlim.congr fun n ↦ ?_)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.div_rpow (by positivity) hn1.le, mul_add]
      congr 1
      · rw [mul_one]
      · have hcomb : ((n : ℝ) + 1) ^ (β + α + 1) =
            ((n : ℝ) + 1) ^ β * ((n : ℝ) + 1) ^ (α + 1) := by
          rw [show β + α + 1 = β + (α + 1) by ring, Real.rpow_add hn1]
        rw [hcomb]
        field_simp [(Real.rpow_pos_of_pos hn1 (α + 1)).ne']

private lemma tendsto_log_add_one_rpow_neg_half :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  simpa only [Function.comp_def] using h

/-- Constant-sample without-replacement bias `b n = C / (n + 1)` satisfies `DriftBiasDecay n₀ τ b`
for all `n₀ ≥ 1` and `τ > 0` (used in Theorem 4.11). -/
theorem driftBiasDecay_of_inv_succ (n₀ : ℕ) {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) :
    DriftBiasDecay n₀ τ (fun n ↦ C / ((n : ℝ) + 1)) := by
  have hterm_eq : ∀ (p : ℝ) (t : ℕ),
      ((t : ℝ) + 1) ^ p * (C / ((t : ℝ) + 1)) = C * ((t : ℝ) + 1) ^ (p - 1) := by
    intro p t
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← mul_assoc, mul_comm _ C, mul_assoc,
      ← Real.rpow_add ht1, ← sub_eq_add_neg]
  have hlog_ge1 : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨fun _ _ ↦ by positivity, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · refine ⟨((summable_one_add_rpow_of_lt_neg_one (by linarith : τ - 2 < -1)).mul_left C).congr
        fun i ↦ by dsimp; rw [hterm_eq (τ - 1) i]; ring_nf,
      3 * τ / 4, by linarith, by linarith, ?_⟩
    have hinner_exp : 2 * (3 * τ / 4) - 2 < -1 := by linarith
    let S := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * (3 * τ / 4) - 2)
    have houter_exp : τ - 2 * (3 * τ / 4) - 1 < -1 := by linarith
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (by positivity)))
      (fun i ↦ ?_)
      ((summable_one_add_rpow_of_lt_neg_one houter_exp).mul_left (C * S))
    have hinner_le : ∑ t ∈ Finset.Icc n₀ (i - 1),
        ((t : ℝ) + 1) ^ (2 * (3 * τ / 4) - 1) * (C / ((t : ℝ) + 1)) ≤ C * S := by
      calc ∑ t ∈ Finset.Icc n₀ (i - 1),
            ((t : ℝ) + 1) ^ (2 * (3 * τ / 4) - 1) * (C / ((t : ℝ) + 1))
          = C * ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * (3 * τ / 4) - 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hterm_eq (2 * (3 * τ / 4) - 1) t]; ring_nf
        _ ≤ C * S := mul_le_mul_of_nonneg_left
            ((summable_one_add_rpow_of_lt_neg_one hinner_exp).sum_le_tsum _
              fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hC
    calc ((i : ℝ) + 1) ^ (τ - 2 * (3 * τ / 4) - 1) *
          ∑ t ∈ Finset.Icc n₀ (i - 1),
            ((t : ℝ) + 1) ^ (2 * (3 * τ / 4) - 1) * (C / ((t : ℝ) + 1))
        ≤ ((i : ℝ) + 1) ^ (τ - 2 * (3 * τ / 4) - 1) * (C * S) :=
          mul_le_mul_of_nonneg_left hinner_le (Real.rpow_nonneg (by positivity) _)
      _ = C * S * ((i : ℝ) + 1) ^ (τ - 2 * (3 * τ / 4) - 1) := by ring
  · subst heq
    let S₁ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    let S₂ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(5 / 4 : ℝ))
    have hlim_s1 := tendsto_log_add_one_rpow_neg_half.mul_const (C * S₁)
    rw [zero_mul] at hlim_s1
    have hlim_s2 := tendsto_log_add_one_rpow_neg_half.mul_const (C * S₂ * S₂)
    rw [zero_mul] at hlim_s2
    refine ⟨?_, 3 / 8, by norm_num, by norm_num, ?_⟩
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (by positivity)))
        (fun n ↦ ?_) hlim_s1
      dsimp only
      have hsum_le : ∑ i ∈ Finset.Icc n₀ n,
          ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (C / ((i : ℝ) + 1)) ≤ C * S₁ := by
        calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (C / ((i : ℝ) + 1))
            = C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hterm_eq (-(1 / 2 : ℝ)) i]; ring_nf
          _ ≤ C * S₁ := mul_le_mul_of_nonneg_left
              ((summable_one_add_rpow_of_lt_neg_one (by norm_num : -(3 / 2 : ℝ) < -1)).sum_le_tsum
                _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hC
      exact mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (by positivity))))
        (fun n ↦ ?_) hlim_s2
      dsimp only
      have hsum_le : ∑ i ∈ Finset.Icc n₀ n,
          ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * (3 / 8)) *
            ∑ t ∈ Finset.Icc n₀ (i - 1),
              ((t : ℝ) + 1) ^ ((2 : ℝ) * (3 / 8) - 1) * (C / ((t : ℝ) + 1)) ≤ C * S₂ * S₂ := by
        calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * (3 / 8)) *
              ∑ t ∈ Finset.Icc n₀ (i - 1),
                ((t : ℝ) + 1) ^ ((2 : ℝ) * (3 / 8) - 1) * (C / ((t : ℝ) + 1))
            ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * (C * S₂) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [show -(1 / 2 : ℝ) - 2 * (3 / 8) = -(5 / 4 : ℝ) by ring]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
              calc ∑ t ∈ Finset.Icc n₀ (i - 1),
                    ((t : ℝ) + 1) ^ ((2 : ℝ) * (3 / 8) - 1) * (C / ((t : ℝ) + 1))
                  = C * ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
                    rw [hterm_eq ((2 : ℝ) * (3 / 8) - 1) t,
                      show (2 : ℝ) * (3 / 8) - 1 - 1 = -(5 / 4 : ℝ) by ring]
                _ ≤ C * S₂ := mul_le_mul_of_nonneg_left
                    ((summable_one_add_rpow_of_lt_neg_one
                      (by norm_num : -(5 / 4 : ℝ) < -1)).sum_le_tsum _
                      fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hC
          _ = C * S₂ * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ C * S₂ * S₂ := mul_le_mul_of_nonneg_left
              ((summable_one_add_rpow_of_lt_neg_one (by norm_num : -(5 / 4 : ℝ) < -1)).sum_le_tsum
                _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
              (mul_nonneg hC (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))
      exact mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
  · have hlim1 : Tendsto (fun n : ℕ ↦ C * (((n : ℝ) + 1) ^ (1 / 2 - τ) *
        ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ) (α := τ - 2)
        (by linarith) (by linarith)).const_mul C
    refine ⟨?_, (τ + 1 / 2) / 2, by linarith, by linarith, ?_⟩
    · refine hlim1.congr fun n ↦ ?_
      rw [← mul_assoc C, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp; rw [hterm_eq (τ - 1) i]; ring_nf
    · set κ := (τ + 1 / 2) / 2
      have hα_inner : -1 < 2 * κ - 2 := by dsimp [κ]; linarith
      have h2κ : 0 < 2 * κ - 1 := by dsimp [κ]; linarith
      have hlim_a : Tendsto (fun n : ℕ ↦ C * (((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ)
          (α := τ - 2 * κ - 1) (by linarith) (by dsimp [κ]; linarith)).const_mul C
      have hlim_b : Tendsto (fun n : ℕ ↦ C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) *
          (((n : ℝ) + 1) ^ (1 / 2 - τ) *
            ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ) (α := τ - 2)
          (by linarith) (by linarith)).const_mul (C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1))
      have hlim_ab := hlim_a.add hlim_b
      rw [add_zero] at hlim_ab
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (by positivity))))
        (fun n ↦ ?_) hlim_ab
      dsimp only
      have hsum_le : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * (C / ((t : ℝ) + 1)) ≤
          C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
            C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) *
              ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hinner : ∑ t ∈ Finset.Icc n₀ (i - 1),
              ((t : ℝ) + 1) ^ (2 * κ - 1) * (C / ((t : ℝ) + 1)) ≤
            C + C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
          have hrew : ∑ t ∈ Finset.Icc n₀ (i - 1),
                ((t : ℝ) + 1) ^ (2 * κ - 1) * (C / ((t : ℝ) + 1)) =
              C * ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hterm_eq (2 * κ - 1) t]; ring_nf
          rw [hrew]
          have hbound := sum_Icc_rpow_le n₀ (i - 1) hα_inner
          have hpow2 : (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1) ≤
              2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
            have hbase : ((i - 1 : ℕ) : ℝ) + 2 ≤ 2 * ((i : ℝ) + 1) := by
              have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.sub_le i 1)
              linarith
            calc (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1)
                ≤ (2 * ((i : ℝ) + 1)) ^ (2 * κ - 1) :=
                  Real.rpow_le_rpow (by positivity) hbase h2κ.le
              _ = 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) :=
                  Real.mul_rpow (by norm_num) (by positivity)
          have hmul_b : (2 * κ - 2 + 1)⁻¹ * (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 2 + 1) ≤
              (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
            rw [show 2 * κ - 2 + 1 = 2 * κ - 1 by ring]
            calc (2 * κ - 1)⁻¹ * (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1)
                ≤ (2 * κ - 1)⁻¹ * (2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1)) :=
                  mul_le_mul_of_nonneg_left hpow2 (by positivity)
              _ = (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by ring
          nlinarith [hbound, hmul_b]
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        calc ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * (C / ((t : ℝ) + 1))
            ≤ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
                (C + C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1)) :=
              mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by positivity) _)
          _ = C * ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
                C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) *
                  (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1)) := by ring
          _ = C * ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
                C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (τ - 2) := by
              rw [← Real.rpow_add hi1, show τ - 2 * κ - 1 + (2 * κ - 1) = τ - 2 by ring]
      calc ((n : ℝ) + 1) ^ (1 / 2 - τ) *
            ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * (C / ((t : ℝ) + 1))
          ≤ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
              (C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
                C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) *
                  ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by positivity) _)
        _ = C * (((n : ℝ) + 1) ^ (1 / 2 - τ) *
              ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) +
            C * (2 * κ - 1)⁻¹ * 2 ^ (2 * κ - 1) *
              (((n : ℝ) + 1) ^ (1 / 2 - τ) *
                ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2)) := by ring

private lemma sum_Icc_eventually_le {n₀ M₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {w g h : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t) (hg : ∀ t ≥ n₀, 0 ≤ g t)
    (hh : ∀ t ≥ n₀, 0 ≤ h t) (hgh : ∀ t ≥ M₀, g t ≤ C * h t) (m : ℕ) :
    ∑ t ∈ Finset.Icc n₀ m, w t * g t ≤
      (∑ t ∈ Finset.Ico n₀ M₀, w t * g t) + C * ∑ t ∈ Finset.Icc n₀ m, w t * h t := by
  have hsplit : ∑ t ∈ Finset.Icc n₀ m, w t * g t ≤
      ∑ t ∈ Finset.Icc n₀ m,
        ((if t ∈ Finset.Ico n₀ M₀ then w t * g t else 0) + C * (w t * h t)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htn : n₀ ≤ t := (Finset.mem_Icc.mp ht).1
    by_cases hlt : t < M₀
    · have hmem : t ∈ Finset.Ico n₀ M₀ := Finset.mem_Ico.mpr ⟨htn, hlt⟩
      simp only [hmem, ↓reduceIte]
      linarith [mul_nonneg hC (mul_nonneg (hw t) (hh t htn))]
    · have hnmem : t ∉ Finset.Ico n₀ M₀ := by simp [Finset.mem_Ico]; omega
      simp only [hnmem, ↓reduceIte, zero_add]
      calc w t * g t ≤ w t * (C * h t) := mul_le_mul_of_nonneg_left (hgh t (by omega)) (hw t)
        _ = C * (w t * h t) := by ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsplit
  have hprefix : ∑ t ∈ Finset.Icc n₀ m, (if t ∈ Finset.Ico n₀ M₀ then w t * g t else 0) ≤
      ∑ t ∈ Finset.Ico n₀ M₀, w t * g t := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      fun t ht _ ↦ mul_nonneg (hw t) (hg t (Finset.mem_Ico.mp ht).1)
  linarith

/-- Dominance and asymptotic tail closure for `DriftBiasDecay`: if `b₁ ≥ 0` on `[n₀, ∞)` and
`b₁ n ≤ C * b₂ n` eventually, then `DriftBiasDecay n₀ τ b₂` implies `DriftBiasDecay n₀ τ b₁`. -/
theorem driftBiasDecay_of_eventually_le {n₀ : ℕ} {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    {b₁ b₂ : ℕ → ℝ} (hb₁ : ∀ n ≥ n₀, 0 ≤ b₁ n)
    (hle : ∀ᶠ n in atTop, b₁ n ≤ C * b₂ n) (hb₂ : DriftBiasDecay n₀ τ b₂) :
    DriftBiasDecay n₀ τ b₁ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  let M₀ := max n₀ N
  have hM₀_le : ∀ n ≥ M₀, b₁ n ≤ C * b₂ n := fun n hn ↦ hN n ((le_max_right n₀ N).trans hn)
  have hlog_ge1 : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hb₁, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hs1, κ, hκ1, hκ2, hs2⟩ := hb₂.2.1 hlt
    refine ⟨?_, κ, hκ1, hκ2, ?_⟩
    · rw [← summable_nat_add_iff M₀]
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (hb₁ (m + M₀) (by omega)))
        (fun m ↦ ?_) ((summable_nat_add_iff M₀).mpr (hs1.mul_left C))
      calc (((m + M₀ : ℕ) : ℝ) + 1) ^ (τ - 1) * b₁ (m + M₀)
          ≤ (((m + M₀ : ℕ) : ℝ) + 1) ^ (τ - 1) * (C * b₂ (m + M₀)) :=
            mul_le_mul_of_nonneg_left (hM₀_le (m + M₀) (by omega))
              (Real.rpow_nonneg (by positivity) _)
        _ = C * ((((m + M₀ : ℕ) : ℝ) + 1) ^ (τ - 1) * b₂ (m + M₀)) := by ring
    · let A := ∑ t ∈ Finset.Ico n₀ M₀, ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t
      have hdom := (summable_one_add_rpow_of_lt_neg_one (by linarith : τ - 2 * κ - 1 < -1)).mul_left
        A |>.add (hs2.mul_left C)
      refine Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (hb₁ t (Finset.mem_Icc.mp ht).1)))
        (fun i ↦ ?_) hdom
      have hin := sum_Icc_eventually_le hC
        (fun t ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) (2 * κ - 1))
        hb₁ hb₂.1 hM₀_le (i - 1)
      have hmul := mul_le_mul_of_nonneg_left hin
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (τ - 2 * κ - 1))
      linarith
  · subst heq
    obtain ⟨ht1, κ, hκ1, hκ2, ht2⟩ := hb₂.2.2.1 rfl
    refine ⟨?_, κ, hκ1, hκ2, ?_⟩
    · let A := ∑ i ∈ Finset.Ico n₀ M₀, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * b₁ i
      have hlim :=
        (tendsto_log_add_one_rpow_neg_half.mul_const A).add (by simpa using ht1.const_mul C)
      rw [zero_mul, add_zero] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (hb₁ i (Finset.mem_Icc.mp hi).1)))
        (fun n ↦ ?_) hlim
      have hin := sum_Icc_eventually_le hC
        (fun i ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (-(1 / 2 : ℝ)))
        hb₁ hb₂.1 hM₀_le n
      have hmul := mul_le_mul_of_nonneg_left hin
        (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) (-(1 / 2 : ℝ)))
      linarith
    · let A := ∑ t ∈ Finset.Ico n₀ M₀, ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t
      let S := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)
      have hS_sum : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)) :=
        summable_one_add_rpow_of_lt_neg_one (by linarith)
      have hlim :=
        (tendsto_log_add_one_rpow_neg_half.mul_const (A * S)).add (by simpa using ht2.const_mul C)
      rw [zero_mul, add_zero] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb₁ t (Finset.mem_Icc.mp ht).1))))
        (fun n ↦ ?_) hlim
      have hsum_le : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t ≤
          A * S + C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t := by
        calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t
            ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
                (A + C * ∑ t ∈ Finset.Icc n₀ (i - 1),
                  ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (sum_Icc_eventually_le hC
                  (fun t ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) (2 * κ - 1))
                  hb₁ hb₂.1 hM₀_le (i - 1))
                (Real.rpow_nonneg (by positivity) _)
          _ = A * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) +
              C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
                ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ A * S + C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
                ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t := by
              gcongr
              · exact Finset.sum_nonneg fun t ht ↦
                  mul_nonneg (Real.rpow_nonneg (by positivity) _)
                    (hb₁ t (Finset.mem_Ico.mp ht).1)
              · exact hS_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) (-(1 / 2 : ℝ)))
      linarith
  · obtain ⟨ht1, κ, hκ1, hκ2, ht2⟩ := hb₂.2.2.2 hgt
    refine ⟨?_, κ, hκ1, hκ2, ?_⟩
    · let A := ∑ i ∈ Finset.Ico n₀ M₀, ((i : ℝ) + 1) ^ (τ - 1) * b₁ i
      have hpow0 := (tendsto_one_add_rpow_neg_zero (by linarith : 0 < τ - 1 / 2)).mul_const A
      rw [zero_mul] at hpow0
      have hlim := hpow0.add (by simpa using ht1.const_mul C)
      rw [add_zero] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (hb₁ i (Finset.mem_Icc.mp hi).1)))
        (fun n ↦ ?_) hlim
      have hin := sum_Icc_eventually_le hC
        (fun i ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (τ - 1))
        hb₁ hb₂.1 hM₀_le n
      have hmul := mul_le_mul_of_nonneg_left hin
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (1 / 2 - τ))
      rw [show -(τ - 1 / 2) = 1 / 2 - τ by ring]
      linarith
    · let A := ∑ t ∈ Finset.Ico n₀ M₀, ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t
      have hpow_sum : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0) :=
        tendsto_rpow_mul_sum_Icc_rpow_zero (by linarith) (by linarith)
      have hlim := (hpow_sum.const_mul A).add (by simpa using ht2.const_mul C)
      rw [mul_zero, add_zero] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb₁ t (Finset.mem_Icc.mp ht).1))))
        (fun n ↦ ?_) hlim
      have hsum_le : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t ≤
          A * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
            C * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t := by
        calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b₁ t
            ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
                (A + C * ∑ t ∈ Finset.Icc n₀ (i - 1),
                  ((t : ℝ) + 1) ^ (2 * κ - 1) * b₂ t) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (sum_Icc_eventually_le hC
                  (fun t ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) (2 * κ - 1))
                  hb₁ hb₂.1 hM₀_le (i - 1))
                (Real.rpow_nonneg (by positivity) _)
          _ = _ := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (1 / 2 - τ))
      linarith

theorem driftBiasDecay_mul_const (n₀ : ℕ) {τ C : ℝ} {b : ℕ → ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hb : DriftBiasDecay n₀ τ b) :
    DriftBiasDecay n₀ τ (fun n ↦ C * b n) :=
  driftBiasDecay_of_eventually_le hτ hC (fun n hn ↦ mul_nonneg hC (hb.1 n hn))
    (Eventually.of_forall fun _ ↦ le_rfl) hb

private lemma driftBiasDecay_rpow_neg {n₀ : ℕ} {τ α : ℝ} (hτ : 0 < τ)
    (hα : (τ ≤ 1 / 2 → τ < α) ∧ (1 / 2 < τ → 1 / 2 < α)) :
    DriftBiasDecay n₀ τ (fun n ↦ ((n : ℝ) + 1) ^ (-α)) := by
  have hcomb : ∀ (p q : ℝ) (t : ℕ),
      ((t : ℝ) + 1) ^ p * ((t : ℝ) + 1) ^ q = ((t : ℝ) + 1) ^ (p + q) := fun p q t ↦
    (Real.rpow_add (by positivity : (0 : ℝ) < (t : ℝ) + 1) p q).symm
  have hlog_ge1 : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨fun _ _ ↦ Real.rpow_nonneg (by positivity) _, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hα_gt : τ < α := hα.1 hlt.le
    refine ⟨(summable_one_add_rpow_of_lt_neg_one (by linarith : τ - 1 - α < -1)).congr fun i ↦ by
        dsimp; rw [hcomb]; congr 1, ?_⟩
    set κ := (τ / 2 + min τ (α / 2)) / 2
    have hmin_gt : τ / 2 < min τ (α / 2) := lt_min (by linarith) (by linarith)
    have hκ_lo : τ / 2 < κ := by dsimp [κ]; linarith
    have hκ_hi : κ < τ := lt_of_lt_of_le (by dsimp [κ]; linarith) (min_le_left τ (α / 2))
    have hκ_α : κ < α / 2 := lt_of_lt_of_le (by dsimp [κ]; linarith) (min_le_right τ (α / 2))
    let S := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 1 - α)
    have hS_sum : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (2 * κ - 1 - α)) :=
      summable_one_add_rpow_of_lt_neg_one (by linarith)
    refine ⟨κ, hκ_lo, hκ_hi, Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _)))
      (fun i ↦ ?_)
      ((summable_one_add_rpow_of_lt_neg_one (by linarith : τ - 2 * κ - 1 < -1)).mul_left S)⟩
    have hinner : ∑ t ∈ Finset.Icc n₀ (i - 1),
        ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α) ≤ S := by
      calc ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
          = ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1 - α) := by
            refine Finset.sum_congr rfl fun t _ ↦ by rw [hcomb]; congr 1
        _ ≤ S := hS_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    calc ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
        ≤ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * S :=
          mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by positivity) _)
      _ = S * ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) := by ring
  · subst heq
    have hα_gt : 1 / 2 < α := hα.1 le_rfl
    let S₁ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - α)
    have hS₁ : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - α)) :=
      summable_one_add_rpow_of_lt_neg_one (by linarith)
    set κ := (1 / 4 + min (1 / 2 : ℝ) (α / 2)) / 2
    have hmin_gt : 1 / 4 < min (1 / 2 : ℝ) (α / 2) := lt_min (by norm_num) (by linarith)
    have hκ_lo : 1 / 4 < κ := by dsimp [κ]; linarith
    have hκ_hi : κ < 1 / 2 :=
      lt_of_lt_of_le (by dsimp [κ]; linarith) (min_le_left (1 / 2 : ℝ) (α / 2))
    have hκ_α : κ < α / 2 :=
      lt_of_lt_of_le (by dsimp [κ]; linarith) (min_le_right (1 / 2 : ℝ) (α / 2))
    let S₂ := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 1 - α)
    have hS₂ : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (2 * κ - 1 - α)) :=
      summable_one_add_rpow_of_lt_neg_one (by linarith)
    let S₃ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)
    have hS₃ : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)) :=
      summable_one_add_rpow_of_lt_neg_one (by linarith)
    refine ⟨?_, κ, hκ_lo, hκ_hi, ?_⟩
    · have hlim := tendsto_log_add_one_rpow_neg_half.mul_const S₁
      rw [zero_mul] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (by positivity) _)))
        (fun n ↦ ?_) hlim
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
      calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((i : ℝ) + 1) ^ (-α)
          = ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - α) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hcomb]; congr 1
        _ ≤ S₁ := hS₁.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    · have hlim := tendsto_log_add_one_rpow_neg_half.mul_const (S₂ * S₃)
      rw [zero_mul] at hlim
      refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (by positivity) _))))
        (fun n ↦ ?_) hlim
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
      have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
      calc ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
          ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) * S₂ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
              (Real.rpow_nonneg (by positivity) _)
            calc ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
                = ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1 - α) := by
                  refine Finset.sum_congr rfl fun t _ ↦ by rw [hcomb]; congr 1
              _ ≤ S₂ := hS₂.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        _ = S₂ * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ S₂ * S₃ := mul_le_mul_of_nonneg_left
            (hS₃.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hS₂_nn
  · have hα_gt : 1 / 2 < α := hα.2 hgt
    refine ⟨(tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ) (α := τ - 1 - α)
        (by linarith) (by linarith)).congr fun n ↦ ?_, ?_⟩
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hcomb]; congr 1
    · set κ := if α = 1 / 2 + τ then (3 / 4 : ℝ) * (1 / 2) + (1 / 4) * τ else (1 / 2 + τ) / 2
      have hκ_lo : 1 / 2 < κ := by dsimp [κ]; split_ifs <;> linarith
      have hκ_hi : κ < τ := by dsimp [κ]; split_ifs <;> linarith
      have hκ_ne : 2 * κ ≠ α := by
        dsimp [κ]
        split_ifs with h
        · intro heq'; linarith
        · intro heq'; apply h; linarith
      refine ⟨κ, hκ_lo, hκ_hi, ?_⟩
      rcases lt_or_gt_of_ne hκ_ne with h2κα | hα2κ
      · let S := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 1 - α)
        have hS : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (2 * κ - 1 - α)) :=
          summable_one_add_rpow_of_lt_neg_one (by linarith)
        have hlim := (tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ)
          (α := τ - 2 * κ - 1) (by linarith) (by linarith)).const_mul S
        rw [mul_zero] at hlim
        refine squeeze_zero
          (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (by positivity) _))))
          (fun n ↦ ?_) hlim
        have hsum_le : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α) ≤
            S * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_comm S]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          calc ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
              = ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1 - α) := by
                refine Finset.sum_congr rfl fun t _ ↦ by rw [hcomb]; congr 1
            _ ≤ S := hS.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        calc ((n : ℝ) + 1) ^ (1 / 2 - τ) *
              ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
                ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
            ≤ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
                (S * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by positivity) _)
          _ = S * (((n : ℝ) + 1) ^ (1 / 2 - τ) *
                ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) := by ring
      · have hα_inner : -1 < 2 * κ - 1 - α := by linarith
        have h2κα_pos : 0 < 2 * κ - α := by linarith
        let C₂ := (2 * κ - α)⁻¹ * 2 ^ (2 * κ - α)
        have hlim_a := tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ)
          (α := τ - 2 * κ - 1) (by linarith) (by linarith)
        have hlim_b := (tendsto_rpow_mul_sum_Icc_rpow_zero (n₀ := n₀) (β := 1 / 2 - τ)
          (α := τ - 1 - α) (by linarith) (by linarith)).const_mul C₂
        rw [mul_zero] at hlim_b
        have hlim_ab := hlim_a.add hlim_b
        rw [add_zero] at hlim_ab
        refine squeeze_zero
          (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (by positivity) _))))
          (fun n ↦ ?_) hlim_ab
        have hsum_le : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α) ≤
            ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
              C₂ * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1 - α) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hinner : ∑ t ∈ Finset.Icc n₀ (i - 1),
              ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α) ≤
              1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - α) := by
            calc ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
                = ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1 - α) := by
                  refine Finset.sum_congr rfl fun t _ ↦ by rw [hcomb]; congr 1
              _ ≤ 1 + (2 * κ - 1 - α + 1)⁻¹ * (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1 - α + 1) :=
                  sum_Icc_rpow_le n₀ (i - 1) hα_inner
              _ = 1 + (2 * κ - α)⁻¹ * (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - α) := by ring_nf
              _ ≤ 1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - α) := by
                  have hbase : ((i - 1 : ℕ) : ℝ) + 2 ≤ 2 * ((i : ℝ) + 1) := by
                    have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.sub_le i 1)
                    linarith
                  have hpow2 : (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - α) ≤
                      2 ^ (2 * κ - α) * ((i : ℝ) + 1) ^ (2 * κ - α) := by
                    calc (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - α)
                        ≤ (2 * ((i : ℝ) + 1)) ^ (2 * κ - α) :=
                          Real.rpow_le_rpow (by positivity) hbase h2κα_pos.le
                      _ = 2 ^ (2 * κ - α) * ((i : ℝ) + 1) ^ (2 * κ - α) :=
                          Real.mul_rpow (by norm_num) (by positivity)
                  have hmul_b := mul_le_mul_of_nonneg_left hpow2 (inv_nonneg.mpr h2κα_pos.le)
                  dsimp [C₂]; linarith
          calc ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
                ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
              ≤ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * (1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - α)) :=
                mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by positivity) _)
            _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
                  C₂ * (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - α)) := by ring
            _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) + C₂ * ((i : ℝ) + 1) ^ (τ - 1 - α) := by
                rw [hcomb]; congr 2; ring
        calc ((n : ℝ) + 1) ^ (1 / 2 - τ) *
              ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
                ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * ((t : ℝ) + 1) ^ (-α)
            ≤ ((n : ℝ) + 1) ^ (1 / 2 - τ) *
                (∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
                  C₂ * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1 - α)) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by positivity) _)
          _ = ((n : ℝ) + 1) ^ (1 / 2 - τ) *
                ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
              C₂ * (((n : ℝ) + 1) ^ (1 / 2 - τ) *
                ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1 - α)) := by ring

/-- **Corollary 4.8** bias-decay verification: if `k(n) = Θ(n^α)` with
`α > τ` for `τ ≤ 1/2` and `α > 1/2` for `τ > 1/2`, then `b(n) = (k(n))⁻¹` satisfies
`DriftBiasDecay n₀ τ b` and `(F4)` (`\eqref{series_convergence_criterion_4}`). -/
theorem driftBiasDecay_of_isTheta_rpow (n₀ : ℕ) {k : ℕ → ℕ} {τ α : ℝ} (hτ : 0 < τ)
    (hα : (τ ≤ 1 / 2 → τ < α) ∧ (1 / 2 < τ → 1 / 2 < α))
    (hΘ : IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ α)) :
    DriftBiasDecay n₀ τ (fun n ↦ (k n : ℝ)⁻¹) ∧
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹) := by
  have hα_pos : 0 < α := by
    rcases le_or_gt τ (1 / 2) with h | h
    · linarith [hα.1 h]
    · linarith [hα.2 h]
  rw [isTheta_def] at hΘ
  obtain ⟨C₁, C₂, hC₁, _, hEv⟩ := hΘ
  have hle_ev : ∀ᶠ n in atTop, (k n : ℝ)⁻¹ ≤ (2 ^ α / C₁) * ((n : ℝ) + 1) ^ (-α) := by
    filter_upwards [hEv, eventually_ge_atTop 1] with n ⟨hlo, _⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by
      rw [abs_of_pos hrpow_pos, abs_of_nonneg (Nat.cast_nonneg (k n))] at hlo
      linarith [mul_pos hC₁ hrpow_pos]
    have hkn : C₁ * (n : ℝ) ^ α < (k n : ℝ) := by
      rwa [abs_of_pos hrpow_pos, abs_of_nonneg (Nat.cast_nonneg (k n))] at hlo
    have h12 : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn1]
    have hpow_le : ((n : ℝ) + 1) ^ α ≤ 2 ^ α * (n : ℝ) ^ α := by
      calc ((n : ℝ) + 1) ^ α ≤ (2 * (n : ℝ)) ^ α :=
            Real.rpow_le_rpow (by positivity) h12 hα_pos.le
        _ = 2 ^ α * (n : ℝ) ^ α := Real.mul_rpow (by norm_num) hn_pos.le
    have hinv_le : (k n : ℝ)⁻¹ ≤ (C₁ * (n : ℝ) ^ α)⁻¹ :=
      (inv_le_inv₀ hk_pos (mul_pos hC₁ hrpow_pos)).mpr hkn.le
    have hrew : (2 ^ α / C₁) * ((n : ℝ) + 1) ^ (-α) =
        (C₁ * (2 ^ (-α) * ((n : ℝ) + 1) ^ α))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num), mul_inv, mul_inv, inv_inv]
      ring
    have hden_pos : 0 < C₁ * (2 ^ (-α) * ((n : ℝ) + 1) ^ α) :=
      mul_pos hC₁ (mul_pos (Real.rpow_pos_of_pos (by norm_num) (-α))
        (Real.rpow_pos_of_pos (by positivity) α))
    calc (k n : ℝ)⁻¹ ≤ (C₁ * (n : ℝ) ^ α)⁻¹ := hinv_le
      _ ≤ (C₁ * (2 ^ (-α) * ((n : ℝ) + 1) ^ α))⁻¹ := by
          refine (inv_le_inv₀ (mul_pos hC₁ hrpow_pos) hden_pos).mpr ?_
          refine mul_le_mul_of_nonneg_left ?_ hC₁.le
          rw [Real.rpow_neg (by norm_num),
            inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)]
          exact hpow_le
      _ = (2 ^ α / C₁) * ((n : ℝ) + 1) ^ (-α) := hrew.symm
  have hdecay := driftBiasDecay_of_eventually_le (n₀ := n₀) hτ (by positivity : 0 ≤ 2 ^ α / C₁)
    (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg (k n))) hle_ev
    (driftBiasDecay_rpow_neg (n₀ := n₀) hτ hα)
  refine ⟨hdecay, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle_ev
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun m : ℕ ↦ (2 ^ α / C₁) * (((m + N : ℕ) : ℝ) + 1) ^ (-1 - α)) := by
    have hbase := (summable_nat_add_iff N).mpr
      (summable_one_add_rpow_of_lt_neg_one (by linarith : -1 - α < -1))
    exact hbase.mul_left (2 ^ α / C₁)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hdom
  have h1 : ((k (m + N) : ℝ))⁻¹ ≤ (2 ^ α / C₁) * (((m + N : ℕ) : ℝ) + 1) ^ (-α) :=
    hN (m + N) (Nat.le_add_left N m)
  have hm1 : (0 : ℝ) < ((m + N : ℕ) : ℝ) + 1 := by positivity
  calc (((m + N : ℕ) : ℝ) + 1)⁻¹ * (k (m + N) : ℝ)⁻¹
      ≤ (((m + N : ℕ) : ℝ) + 1)⁻¹ * ((2 ^ α / C₁) * (((m + N : ℕ) : ℝ) + 1) ^ (-α)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm1.le)
    _ = (2 ^ α / C₁) * ((((m + N : ℕ) : ℝ) + 1) ^ (-1 : ℝ) *
          (((m + N : ℕ) : ℝ) + 1) ^ (-α)) := by
        rw [Real.rpow_neg_one]; ring
    _ = (2 ^ α / C₁) * (((m + N : ℕ) : ℝ) + 1) ^ (-1 - α) := by
        rw [← Real.rpow_add hm1, show (-1 : ℝ) + -α = -1 - α by ring]

/-- Remark after Theorem 4.7: when `0 < τ < 1/2`, the first criterion of `DriftBiasDecay 1 τ b`
already implies the `(F4)` summability `\eqref{series_convergence_criterion_4}`. -/
theorem summable_inv_succ_of_driftBiasDecay_lt_half {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1 / 2)
    {b : ℕ → ℝ} (hb : DriftBiasDecay 1 τ b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * b n) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hb.1 (m + 1) (by omega)))
    (fun m ↦ ?_) ((summable_nat_add_iff 1).mpr (hb.2.1 hτ1).1)
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow : (((m + 1 : ℕ) : ℝ) + 1) ^ (-1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (τ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  rw [Real.rpow_neg_one] at hpow
  exact mul_le_mul_of_nonneg_right hpow (hb.1 (m + 1) (by omega))

end

end Papers.arxiv_2507_14626
