module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Positivity

/-!
# Section 4 Asymptotic Rate Bounds and Parameter Feasibility

This module formalizes the deterministic asymptotic estimates and tuning parameter regimes of
Section 4 (`main.tex`, lines 294–323):

* Elementary Taylor-series and factorial bounds: `sum_div_factorial_le_exp`,
  `sum_pow_div_factorial_sq_le`, and `inv_factorial_sq_le_exp`.
* Parameter tuning definitions (eq. (4.3)): `IsAsympLogPow` ($J \asymp (\log n)^{D_0}$),
  `canonicalJ` ($\lceil (\log n)^{D_0} \rceil$), and `canonicalK`
  ($\lfloor D_1 \log n / \log \log n \rfloor$).
* Convergence rate limits under conditions (4.4), repaired (4.5), and (4.6):
  `tendsto_covTailRate_mul_rpow_zero`, `tendsto_smoothRate_mul_rpow_zero`,
  `tendsto_varBiasRate_mul_rpow_zero`, and `tendsto_section4_upperBoundRate_mul_rpow_zero`.
* Simultaneous feasibility `exists_section4_params` for $\gamma > (16 c_1 + 5)/2$.
* Verification of Errata 2 and 3 (`erratum2_cond4_5_unsatisfiable` and
  `erratum3_rate_exponent_counterexample`).

## Source correspondence

* Section 4 (`main.tex`, lines 294–323): all declarations in this module.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2504_05819

section ElementaryBounds

/-- Partial exponential tail bound $\sum_{k=1}^{K-1} \frac{\delta^{k-1}}{(k-1)!} \le \exp \delta$
for $\delta \ge 0$ (linking condition (4.1) to condition (3.10)). -/
theorem sum_div_factorial_le_exp {δ : ℝ} (hδ : 0 ≤ δ) (K : ℕ) :
    (∑ k ∈ Finset.Ico 1 K, δ ^ (k - 1) / ((k - 1).factorial : ℝ)) ≤ Real.exp δ := by
  cases K with
  | zero => simp [(Real.exp_pos δ).le]
  | succ K' =>
    have hshift :
        (∑ k ∈ Finset.Ico 1 (K' + 1), δ ^ (k - 1) / ((k - 1).factorial : ℝ)) =
          ∑ k ∈ Finset.range K', δ ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hshift]
    exact Real.sum_le_exp_of_nonneg hδ K'

/-- Finite-sum bound $\sum_{d=0}^{K-1} \frac{J^d}{d!^2} \le e J^K$ for $J \ge 1$
(`main.tex`, line 313). -/
theorem sum_pow_div_factorial_sq_le {J : ℕ} (hJ : 1 ≤ J) (K : ℕ) :
    (∑ d ∈ Finset.range K, (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2)) ≤
      Real.exp 1 * (J : ℝ) ^ K := by
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hterm : ∀ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) ≤
        ((1 : ℝ) ^ d / (d.factorial : ℝ)) * (J : ℝ) ^ K := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hpow : (J : ℝ) ^ d ≤ (J : ℝ) ^ K := pow_le_pow_right₀ hJ_ge1 hd.le
    have hfact_ge1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hfact_sq : (d.factorial : ℝ) ≤ (d.factorial : ℝ) ^ 2 := by nlinarith
    have hinv : ((d.factorial : ℝ) ^ 2)⁻¹ ≤ (d.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfact_sq
    calc
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2)
        = (J : ℝ) ^ d * ((d.factorial : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (J : ℝ) ^ K * (d.factorial : ℝ)⁻¹ :=
          mul_le_mul hpow hinv (by positivity) (by positivity)
      _ = ((1 : ℝ) ^ d / (d.factorial : ℝ)) * (J : ℝ) ^ K := by
          rw [one_pow, div_eq_mul_inv, one_mul, mul_comm]
  calc
    (∑ d ∈ Finset.range K, (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2))
      ≤ ∑ d ∈ Finset.range K, ((1 : ℝ) ^ d / (d.factorial : ℝ)) * (J : ℝ) ^ K :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.range K, (1 : ℝ) ^ d / (d.factorial : ℝ)) * (J : ℝ) ^ K := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp 1 * (J : ℝ) ^ K :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg zero_le_one K) (by positivity)

/-- Factorial lower-bound corollary $\frac{1}{(K!)^2} \le \exp(2 K - 2 K \log K)$ for $K \ge 1$
(`main.tex`, lines 306–307). -/
theorem inv_factorial_sq_le_exp {K : ℕ} (hK : 1 ≤ K) :
    (1 : ℝ) / ((K.factorial : ℝ) ^ 2) ≤
      Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (K : ℝ)) hK_pos.le K
  have hpow_pos : (0 : ℝ) < (K : ℝ) ^ K := pow_pos hK_pos K
  have h1 : (1 : ℝ) / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) / (K : ℝ) ^ K := by
    rw [div_le_div_iff₀ (by positivity) hpow_pos, one_mul]
    exact (div_le_iff₀ (by positivity)).mp hpow
  have hpow_exp : (K : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (K : ℝ)) := by
    rw [← Real.rpow_natCast (K : ℝ) K, Real.rpow_def_of_pos hK_pos, mul_comm]
  have h2 : (1 : ℝ) / (K.factorial : ℝ) ≤ Real.exp ((K : ℝ) - (K : ℝ) * Real.log (K : ℝ)) := by
    rwa [hpow_exp, ← Real.exp_sub] at h1
  have hsq : ((1 : ℝ) / (K.factorial : ℝ)) ^ 2 ≤
      (Real.exp ((K : ℝ) - (K : ℝ) * Real.log (K : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc
    (1 : ℝ) / ((K.factorial : ℝ) ^ 2) = ((1 : ℝ) / (K.factorial : ℝ)) ^ 2 := by ring
    _ ≤ (Real.exp ((K : ℝ) - (K : ℝ) * Real.log (K : ℝ))) ^ 2 := hsq
    _ = Real.exp (2 * ((K : ℝ) - (K : ℝ) * Real.log (K : ℝ))) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ = Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) := by ring_nf

end ElementaryBounds

section TuningParameters

/-- Asymptotic growth condition $J(n) \asymp (\log n)^{D_0}$ (`main.tex`, eq. (4.3)). -/
def IsAsympLogPow (J : ℕ → ℕ) (D₀ : ℝ) : Prop :=
  ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
    ∀ᶠ n : ℕ in atTop,
      c_lo * (Real.log (n : ℝ)) ^ D₀ ≤ (J n : ℝ) ∧
        (J n : ℝ) ≤ c_hi * (Real.log (n : ℝ)) ^ D₀

/-- Definitional unfolding of `IsAsympLogPow`. -/
theorem isAsympLogPow_def (J : ℕ → ℕ) (D₀ : ℝ) :
    IsAsympLogPow J D₀ ↔
      ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
        ∀ᶠ n : ℕ in atTop,
          c_lo * (Real.log (n : ℝ)) ^ D₀ ≤ (J n : ℝ) ∧
            (J n : ℝ) ≤ c_hi * (Real.log (n : ℝ)) ^ D₀ := by
  rfl

/-- Canonical truncation dimension $J(n) = \lceil (\log n)^{D_0} \rceil$. -/
def canonicalJ (D₀ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((Real.log (n : ℝ)) ^ D₀)

/-- Definitional unfolding of `canonicalJ`. -/
theorem canonicalJ_def (D₀ : ℝ) (n : ℕ) :
    canonicalJ D₀ n = Nat.ceil ((Real.log (n : ℝ)) ^ D₀) := by
  rfl

/-- Canonical polynomial degree $K(n) = \lfloor D_1 \log n / \log \log n \rfloor$
(`main.tex`, eq. (4.3)). -/
def canonicalK (D₁ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))

/-- Definitional unfolding of `canonicalK`. -/
theorem canonicalK_def (D₁ : ℝ) (n : ℕ) :
    canonicalK D₁ n = Nat.floor (D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  rfl

private theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private theorem tendsto_log_rpow_nat_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_log_nat_atTop

private theorem tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero

private theorem tendsto_log_log_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
  tendsto_log_div_id_atTop.comp tendsto_log_nat_atTop

private theorem tendsto_log_log_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) :=
  tendsto_log_div_id_atTop.comp tendsto_log_log_nat_atTop

/-- `canonicalJ D₀` satisfies `IsAsympLogPow (canonicalJ D₀) D₀` for any $D_0 > 0$. -/
theorem canonicalJ_isAsympLogPow {D₀ : ℝ} (hD₀ : 0 < D₀) :
    IsAsympLogPow (canonicalJ D₀) D₀ := by
  refine ⟨1, 2, zero_lt_one, by norm_num, ?_⟩
  filter_upwards [(tendsto_log_rpow_nat_atTop hD₀).eventually_ge_atTop 1] with n hn
  have hceil_ge : (Real.log (n : ℝ)) ^ D₀ ≤ (canonicalJ D₀ n : ℝ) := Nat.le_ceil _
  have hceil_lt : (canonicalJ D₀ n : ℝ) < (Real.log (n : ℝ)) ^ D₀ + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨by linarith, by linarith⟩

/-- Any $J \asymp (\log n)^{D_0}$ with $D_0 > 0$ satisfies $J(n) \ge 2$ eventually. -/
theorem eventually_two_le_of_isAsympLogPow {J : ℕ → ℕ} {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hJ : IsAsympLogPow J D₀) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ J n := by
  rcases hJ with ⟨c_lo, _, hc_lo, _, hJ_ev⟩
  have hpow_ev := (tendsto_log_rpow_nat_atTop hD₀).eventually_ge_atTop (2 / c_lo)
  filter_upwards [hJ_ev, hpow_ev] with n hnJ hnpow
  have h2_le : (2 : ℝ) ≤ (J n : ℝ) := by
    have hmul : 2 ≤ c_lo * (Real.log (n : ℝ)) ^ D₀ := by
      have h1 := mul_le_mul_of_nonneg_left hnpow hc_lo.le
      rwa [mul_div_cancel₀ _ hc_lo.ne'] at h1
    exact hmul.trans hnJ.1
  exact_mod_cast h2_le

/-- `canonicalK D₁ n` is eventually at least `1` whenever $D_1 > 0$. -/
theorem eventually_one_le_canonicalK {D₁ : ℝ} (hD₁ : 0 < D₁) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ canonicalK D₁ n := by
  have hℓ_pos := tendsto_log_log_nat_atTop.eventually_gt_atTop 0
  have hinv : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))⁻¹)
      atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_log_log_div_log_atTop, ?_⟩
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0, hℓ_pos] with n hL hℓ
    exact div_pos hℓ hL
  have hratio : Tendsto (fun n : ℕ ↦ D₁ * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop atTop := by
    have h1 := Tendsto.const_mul_atTop hD₁ hinv
    simpa [inv_div] using h1
  filter_upwards [hℓ_pos, hratio.eventually_ge_atTop 1] with n _ h1
  have hle : (1 : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    simpa [mul_div_assoc] using h1
  exact Nat.floor_pos.mpr hle

end TuningParameters

section AsymptoticLimits

private theorem exp_neg_mul_log_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.exp ((-a) * Real.log (n : ℝ))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_log_nat_atTop

private theorem exp_pos_mul_log_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.exp (a * Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop ha tendsto_log_nat_atTop)

private theorem tendsto_canonicalK_ratio {D₁ : ℝ} (hD₁ : 0 < D₁) :
    Tendsto (fun n : ℕ ↦ (canonicalK D₁ n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 D₁) := by
  have hL_pos := tendsto_log_nat_atTop.eventually_gt_atTop 0
  have hℓ_pos := tendsto_log_log_nat_atTop.eventually_gt_atTop 0
  have hlo : Tendsto (fun n : ℕ ↦ D₁ - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 D₁) := by
    simpa using tendsto_const_nhds.sub tendsto_log_log_div_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hL_pos, hℓ_pos, eventually_one_le_canonicalK hD₁] with n hL hℓ _
    have hgt : D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) - 1 <
        (canonicalK D₁ n : ℝ) := by
      rw [canonicalK_def]
      exact Nat.sub_one_lt_floor _
    have hmul := mul_lt_mul_of_pos_right hgt hℓ
    have hdiv := div_lt_div_of_pos_right hmul hL
    have heq : (D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) - 1) *
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) =
        D₁ - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hL.ne', hℓ.ne']
    exact (heq ▸ hdiv).le
  · filter_upwards [hL_pos, hℓ_pos] with n hL hℓ
    have hle : (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [canonicalK_def]
      exact Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hle hℓ.le
    have hdiv := div_le_div_of_nonneg_right hmul hL.le
    have heq : D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) *
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) = D₁ := by
      field_simp [hL.ne', hℓ.ne']
    exact hdiv.trans_eq heq

private theorem tendsto_log_canonicalK_div {D₁ : ℝ} (hD₁ : 0 < D₁) :
    Tendsto (fun n : ℕ ↦ Real.log (canonicalK D₁ n : ℝ) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  have hL_pos := tendsto_log_nat_atTop.eventually_gt_atTop 0
  have hℓ_pos := tendsto_log_log_nat_atTop.eventually_gt_atTop 0
  have hrat := tendsto_canonicalK_ratio hD₁
  have hK_ge_half : ∀ᶠ n : ℕ in atTop,
      (D₁ / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (canonicalK D₁ n : ℝ) := by
    filter_upwards [hL_pos, hℓ_pos, hrat.eventually (Ioi_mem_nhds (by linarith : D₁ / 2 < D₁))]
      with n hL hℓ hgt
    have h1 : (D₁ / 2) * Real.log (n : ℝ) < (canonicalK D₁ n : ℝ) * Real.log (Real.log (n : ℝ)) :=
      (lt_div_iff₀ hL).mp hgt
    have h2 :
        (D₁ / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) < (canonicalK D₁ n : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hℓ]
      exact h1
    exact h2.le
  have hK_le : ∀ᶠ n : ℕ in atTop, (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) := by
    filter_upwards [hL_pos, tendsto_log_log_nat_atTop.eventually_ge_atTop 1] with n _ hℓ1
    have h1 : (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [canonicalK_def]
      exact Nat.floor_le (by positivity)
    exact h1.trans (div_le_self (by positivity) hℓ1)
  have hlo : Tendsto (fun n : ℕ ↦
      1 + Real.log (D₁ / 2) / Real.log (Real.log (n : ℝ)) -
        Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (D₁ / 2) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_log_nat_atTop
    simpa using (tendsto_const_nhds.add h1).sub tendsto_log_log_log_div_log_log_atTop
  have hup_lim : Tendsto (fun n : ℕ ↦
      Real.log D₁ / Real.log (Real.log (n : ℝ)) +
        Real.log (Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        Real.log D₁ / Real.log (Real.log (n : ℝ)) + (1 : ℝ)) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds (x := Real.log D₁)).div_atTop tendsto_log_log_nat_atTop |>.add
        tendsto_const_nhds
    rw [zero_add] at hdiv
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [hℓ_pos] with n hℓ
    simp [div_self hℓ.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← eventually_atTop]
  have hlo_ev := hlo.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))
  have hup_ev := hup_lim.eventually (Iio_mem_nhds (by linarith : 1 < 1 + ε))
  filter_upwards [hL_pos, hℓ_pos, hK_ge_half, hK_le, hlo_ev, hup_ev,
    tendsto_log_log_nat_atTop.eventually_ge_atTop 2] with n hL hℓ hK_lo hK_hi hlo_n hup_n _
  have hD2_pos : 0 < (D₁ / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by positivity
  have hlog_lo : Real.log (D₁ / 2) + Real.log (Real.log (n : ℝ)) -
      Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log (canonicalK D₁ n : ℝ) := by
    have h1 := Real.log_le_log hD2_pos hK_lo
    rw [Real.log_mul (by positivity) (div_pos hL hℓ).ne', Real.log_div hL.ne' hℓ.ne'] at h1
    linarith
  have hlog_hi : Real.log (canonicalK D₁ n : ℝ) ≤ Real.log D₁ + Real.log (Real.log (n : ℝ)) := by
    have hK_pos : (0 : ℝ) < (canonicalK D₁ n : ℝ) := hD2_pos.trans_le hK_lo
    have h1 := Real.log_le_log hK_pos hK_hi
    rwa [Real.log_mul hD₁.ne' hL.ne'] at h1
  have hdiv_lo : 1 - ε < Real.log (canonicalK D₁ n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    have h1 : (Real.log (D₁ / 2) + Real.log (Real.log (n : ℝ)) -
        Real.log (Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (n : ℝ)) =
        1 + Real.log (D₁ / 2) / Real.log (Real.log (n : ℝ)) -
          Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) := by
      field_simp [hℓ.ne']; ring
    have h2 := div_le_div_of_nonneg_right hlog_lo hℓ.le
    rw [h1] at h2
    exact lt_of_lt_of_le hlo_n h2
  have hdiv_hi : Real.log (canonicalK D₁ n : ℝ) / Real.log (Real.log (n : ℝ)) < 1 + ε := by
    have h1 : (Real.log D₁ + Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) =
        Real.log D₁ / Real.log (Real.log (n : ℝ)) +
          Real.log (Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) := add_div _ _ _
    have h2 := div_le_div_of_nonneg_right hlog_hi hℓ.le
    rw [h1] at h2
    exact lt_of_le_of_lt h2 hup_n
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private theorem log_J_upper_and_mul_K_le {J : ℕ} {D₀ D₁ c_hi L : ℝ} {K : ℕ}
    (hJ2 : 2 ≤ J) (hL : 0 < L) (hℓ : 0 < Real.log L) (hc_hi : 0 < c_hi) (hD₁ : 0 < D₁)
    (hJ_hi : (J : ℝ) ≤ c_hi * L ^ D₀) (hK_le : (K : ℝ) ≤ D₁ * L / Real.log L)
    (K_factor : ℝ) (hKf_le : K_factor ≤ (K : ℝ)) :
    K_factor * Real.log (J : ℝ) ≤
      (D₁ * D₀ + D₁ * |Real.log c_hi| / Real.log L) * L := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
  have hlogJ_nonneg : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ_ge1
  have hlogJ_le : Real.log (J : ℝ) ≤ |Real.log c_hi| + D₀ * Real.log L := by
    have h1 := Real.log_le_log hJ_pos hJ_hi
    rw [Real.log_mul hc_hi.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow hL] at h1
    linarith [le_abs_self (Real.log c_hi)]
  have hKf_bound : K_factor ≤ D₁ * L / Real.log L := hKf_le.trans hK_le
  have hprod : K_factor * Real.log (J : ℝ) ≤
      (D₁ * L / Real.log L) * (|Real.log c_hi| + D₀ * Real.log L) :=
    mul_le_mul hKf_bound hlogJ_le hlogJ_nonneg (by positivity)
  have hprod_eq : (D₁ * L / Real.log L) * (|Real.log c_hi| + D₀ * Real.log L) =
      (D₁ * D₀ + D₁ * |Real.log c_hi| / Real.log L) * L := by
    field_simp [hℓ.ne']; ring
  exact hprod.trans_eq hprod_eq

/-- Covariance tail rate bound (`main.tex`, lines 298–304): under condition (4.4)
$\gamma D_0 > 1$ with $J \asymp (\log n)^{D_0}$ and
$K = \lfloor D_1 \log n / \log \log n \rfloor$, the exponential tail covariance term decays faster
than $n^{-\kappa}$ for every $\kappa \in \mathbb{R}$ (in particular $\kappa = 1$). -/
theorem tendsto_covTailRate_mul_rpow_zero {J : ℕ → ℕ} {D₀ D₁ c₁ C_Γ1 C_Γ2 γ κ : ℝ}
    (hc₁ : 0 < c₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ)
    (hcond44 : 1 < γ * D₀) (hJ : IsAsympLogPow J D₀) :
    Tendsto (fun n : ℕ ↦
      C_Γ2 * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) -
        C_Γ1 * (J n : ℝ) ^ γ) * (n : ℝ) ^ κ) atTop (𝓝 0) := by
  rcases hJ with ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hlo_hi
  have hB_pos : 0 < C_Γ1 * c_lo ^ γ := by positivity
  set A : ℝ := 8 * c₁ * D₁ + (8 * c₁ + 2) * D₁ * (D₀ + |Real.log c_hi|) + |κ|
  set B : ℝ := C_Γ1 * c_lo ^ γ
  have hexp_diff : 0 < γ * D₀ - 1 := sub_pos.mpr hcond44
  have hpow_atTop := (tendsto_log_rpow_nat_atTop hexp_diff).eventually_ge_atTop ((A + 1) / B)
  have hev_le : ∀ᶠ n : ℕ in atTop,
      Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) -
        C_Γ1 * (J n : ℝ) ^ γ) * (n : ℝ) ^ κ ≤
      Real.exp ((-1 : ℝ) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_canonicalK hD₁,
      eventually_two_le_of_isAsympLogPow hD₀ ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩,
      hJ_ev, tendsto_log_log_nat_atTop.eventually_ge_atTop 1, hpow_atTop,
      tendsto_log_nat_atTop.eventually_gt_atTop 1]
      with n hn1 hK1 hJ2 hnJ hℓ hn_pow hL1
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hℓ_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hK_le : (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [canonicalK_def]; exact Nat.floor_le (by positivity)
    have hKm1_nonneg : 0 ≤ (canonicalK D₁ n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (canonicalK D₁ n : ℝ) := by exact_mod_cast hK1
      linarith
    have hKm1_le : (canonicalK D₁ n : ℝ) - 1 ≤ D₁ * Real.log (n : ℝ) :=
      (show (canonicalK D₁ n : ℝ) - 1 ≤ (canonicalK D₁ n : ℝ) by linarith).trans
        (hK_le.trans (div_le_self (by positivity) hℓ))
    have hmul_logJ := log_J_upper_and_mul_K_le hJ2 hL_pos hℓ_pos hc_hi hD₁ hnJ.2 hK_le
      ((canonicalK D₁ n : ℝ) - 1) (by linarith)
    have hdiv_le : |Real.log c_hi| / Real.log (Real.log (n : ℝ)) ≤ |Real.log c_hi| :=
      div_le_self (abs_nonneg _) hℓ
    have hterm2 : (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) ≤
        (8 * c₁ + 2) * D₁ * (D₀ + |Real.log c_hi|) * Real.log (n : ℝ) := by
      have h1 : D₁ * D₀ + D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) ≤
          D₁ * (D₀ + |Real.log c_hi|) := by
        have : D₁ * (|Real.log c_hi| / Real.log (Real.log (n : ℝ))) ≤ D₁ * |Real.log c_hi| :=
          mul_le_mul_of_nonneg_left hdiv_le hD₁.le
        linarith [show D₁ * D₀ + D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) =
          D₁ * D₀ + D₁ * (|Real.log c_hi| / Real.log (Real.log (n : ℝ))) by ring]
      have h2 := hmul_logJ.trans (mul_le_mul_of_nonneg_right h1 hL_pos.le)
      have h8 : 0 ≤ 8 * c₁ + 2 := by positivity
      calc
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ)
          = (8 * c₁ + 2) * (((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ)) := by ring
        _ ≤ (8 * c₁ + 2) * (D₁ * (D₀ + |Real.log c_hi|) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 h8
        _ = (8 * c₁ + 2) * D₁ * (D₀ + |Real.log c_hi|) * Real.log (n : ℝ) := by ring
    have hJgam : B * (Real.log (n : ℝ)) ^ (γ * D₀) ≤ C_Γ1 * (J n : ℝ) ^ γ := by
      have hpow_lo : (c_lo * (Real.log (n : ℝ)) ^ D₀) ^ γ ≤ (J n : ℝ) ^ γ :=
        Real.rpow_le_rpow (by positivity) hnJ.1 hγ.le
      rw [Real.mul_rpow hc_lo.le (by positivity),
        ← Real.rpow_mul hL_pos.le, mul_comm D₀ γ] at hpow_lo
      dsimp only [B]
      nlinarith
    have hrpow_n : (n : ℝ) ^ κ = Real.exp (κ * Real.log (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have hκ_le : κ * Real.log (n : ℝ) ≤ |κ| * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self κ) hL_pos.le
    have hB_pow : (A + 1) * Real.log (n : ℝ) ≤ B * (Real.log (n : ℝ)) ^ (γ * D₀) := by
      have h1 : A + 1 ≤ B * (Real.log (n : ℝ)) ^ (γ * D₀ - 1) := by
        have h := mul_le_mul_of_nonneg_left hn_pow hB_pos.le
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at h
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      have hpow_eq : (Real.log (n : ℝ)) ^ (γ * D₀ - 1) * Real.log (n : ℝ) =
          (Real.log (n : ℝ)) ^ (γ * D₀) := by
        rw [← Real.rpow_add_one hL_pos.ne']
        congr 1; ring
      calc
        (A + 1) * Real.log (n : ℝ) ≤ B * (Real.log (n : ℝ)) ^ (γ * D₀ - 1) * Real.log (n : ℝ) := h2
        _ = B * ((Real.log (n : ℝ)) ^ (γ * D₀ - 1) * Real.log (n : ℝ)) := by ring
        _ = B * (Real.log (n : ℝ)) ^ (γ * D₀) := by rw [hpow_eq]
    rw [hrpow_n, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) ≤ 8 * c₁ * D₁ * Real.log (n : ℝ) := by nlinarith
    have hA_eq : A * Real.log (n : ℝ) = 8 * c₁ * D₁ * Real.log (n : ℝ) +
        (8 * c₁ + 2) * D₁ * (D₀ + |Real.log c_hi|) * Real.log (n : ℝ) + |κ| * Real.log (n : ℝ) := by
      dsimp only [A]; ring
    linarith
  have hzero : Tendsto (fun n : ℕ ↦
      Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) -
        C_Γ1 * (J n : ℝ) ^ γ) * (n : ℝ) ^ κ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_neg_mul_log_tendsto_zero zero_lt_one)
      (Eventually.of_forall fun n ↦ by positivity) hev_le
  simpa only [mul_zero, mul_assoc] using (tendsto_const_nhds (x := C_Γ2)).mul hzero

/-- Smoothness remainder rate bound (`main.tex`, lines 305–312): under the repaired condition (4.5)
$(4 c_1 + 1) D_0 < 1$ and $2 D_1 (1 - (4 c_1 + 1) D_0) > 1$, with $J \asymp (\log n)^{D_0}$ and
$K = \lfloor D_1 \log n / \log \log n \rfloor$, the smoothness remainder term decays faster than
$n^{-\kappa}$ for every $\kappa \le 1$. -/
theorem tendsto_smoothRate_mul_rpow_zero {J : ℕ → ℕ} {D₀ D₁ c₁ C κ : ℝ}
    (hc₁ : 0 < c₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hcond45b : 1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀))
    (hκ : κ ≤ 1) (hJ : IsAsympLogPow J D₀) :
    Tendsto (fun n : ℕ ↦
      C * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
        2 * (canonicalK D₁ n : ℝ) -
        2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ)) *
        (n : ℝ) ^ κ) atTop (𝓝 0) := by
  rcases hJ with ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hlo_hi
  set μ : ℝ := κ - 2 * D₁ * (1 - (4 * c₁ + 1) * D₀)
  have hμ_neg : μ < 0 := by dsimp only [μ]; linarith
  have hnegμ_pos : 0 < -μ := neg_pos.mpr hμ_neg
  set ε : ℝ := min (1 / 2) ((-μ) / (2 * (2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1)))
  have hε_pos : 0 < ε := by positivity
  have hrat_ev :=
    (tendsto_canonicalK_ratio hD₁).eventually (Ioi_mem_nhds (by linarith : D₁ - ε < D₁))
  have hlogK_ev := (tendsto_log_canonicalK_div hD₁).eventually
    (Ioi_mem_nhds (by linarith : 1 - ε < 1))
  have hℓ_atTop := tendsto_log_log_nat_atTop.eventually_ge_atTop
    (max 1 ((8 * c₁ * D₁ + 2 * D₁ + (8 * c₁ + 2) * D₁ * |Real.log c_hi|) / ε))
  have hev_le : ∀ᶠ n : ℕ in atTop,
      Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
        2 * (canonicalK D₁ n : ℝ) -
        2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ)) * (n : ℝ) ^ κ ≤
      Real.exp ((-((-μ) / 2)) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_canonicalK hD₁,
      eventually_two_le_of_isAsympLogPow hD₀ ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩,
      hJ_ev, hrat_ev, hlogK_ev, hℓ_atTop, tendsto_log_nat_atTop.eventually_gt_atTop 1]
      with n hn1 hK1 hJ2 hnJ hrat hlogK hℓ hnL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hℓ_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hℓ
    have hℓ_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hK_le : (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [canonicalK_def]; exact Nat.floor_le (by positivity)
    have hKm1_nonneg : 0 ≤ (canonicalK D₁ n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (canonicalK D₁ n : ℝ) := by exact_mod_cast hK1
      linarith
    have hKm1_le :
        (canonicalK D₁ n : ℝ) - 1 ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      linarith
    have hmul_logJ := log_J_upper_and_mul_K_le hJ2 hL_pos hℓ_pos hc_hi hD₁ hnJ.2 hK_le
      ((canonicalK D₁ n : ℝ) - 1) (by linarith)
    have hterm1 : 8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) ≤
        (8 * c₁ * D₁ / Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have h1 : 8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) ≤
          8 * c₁ * (D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hKm1_le (by positivity)
      exact h1.trans_eq (by ring)
    have hterm2 : (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) ≤
        ((8 * c₁ + 2) * D₁ * D₀ + (8 * c₁ + 2) * D₁ * |Real.log c_hi| /
          Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have h8 : 0 ≤ 8 * c₁ + 2 := by positivity
      calc
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ)
          = (8 * c₁ + 2) * (((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ)) := by ring
        _ ≤ (8 * c₁ + 2) * ((D₁ * D₀ + D₁ * |Real.log c_hi| /
              Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_logJ h8
        _ = ((8 * c₁ + 2) * D₁ * D₀ +
              (8 * c₁ + 2) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ))) *
            Real.log (n : ℝ) := by ring
    have hterm3 : 2 * (canonicalK D₁ n : ℝ) ≤
        (2 * D₁ / Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have h1 : 2 * (canonicalK D₁ n : ℝ) ≤
          2 * (D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by linarith
      exact h1.trans_eq (by ring)
    have hterm4 : 2 * (D₁ - ε) * (1 - ε) * Real.log (n : ℝ) ≤
        2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ) := by
      have h1 : (D₁ - ε) * Real.log (n : ℝ) ≤
          (canonicalK D₁ n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        ((lt_div_iff₀ hL_pos).mp hrat).le
      have h2 : (1 - ε) * Real.log (Real.log (n : ℝ)) ≤ Real.log (canonicalK D₁ n : ℝ) :=
        ((lt_div_iff₀ hℓ_pos).mp hlogK).le
      have h1ε_nonneg : 0 ≤ 1 - ε := by
        have hε_half : ε ≤ 1 / 2 := min_le_left _ _
        linarith
      have hmul : (canonicalK D₁ n : ℝ) * ((1 - ε) * Real.log (Real.log (n : ℝ))) ≤
          (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hmul2 : (1 - ε) * ((D₁ - ε) * Real.log (n : ℝ)) ≤
          (1 - ε) * ((canonicalK D₁ n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 h1ε_nonneg
      nlinarith
    have hsmall : 8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
        2 * D₁ / Real.log (Real.log (n : ℝ)) +
        (8 * c₁ + 2) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) ≤ ε := by
      have hℓ_bound : (8 * c₁ * D₁ + 2 * D₁ + (8 * c₁ + 2) * D₁ * |Real.log c_hi|) / ε ≤
          Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hℓ
      rw [div_le_iff₀ hε_pos] at hℓ_bound
      have hdiv : (8 * c₁ * D₁ + 2 * D₁ + (8 * c₁ + 2) * D₁ * |Real.log c_hi|) /
          Real.log (Real.log (n : ℝ)) ≤ ε := (div_le_iff₀ hℓ_pos).mpr (by linarith)
      linarith [show (8 * c₁ * D₁ + 2 * D₁ + (8 * c₁ + 2) * D₁ * |Real.log c_hi|) /
          Real.log (Real.log (n : ℝ)) =
        8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
          2 * D₁ / Real.log (Real.log (n : ℝ)) +
          (8 * c₁ + 2) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) by ring]
    have hε_bound : ε * (2 * (D₁ + 1) + 1) ≤ (-μ) / 2 := by
      have hε_le : ε ≤ (-μ) / (2 * (2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1)) :=
        min_le_right _ _
      have hden_pos : 0 < 2 * (2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1) := by positivity
      have hle_den : 2 * (D₁ + 1) + 1 ≤ 2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1 := by
        have : 0 ≤ (8 * c₁ + 2) * D₁ * D₀ := by positivity
        linarith
      calc
        ε * (2 * (D₁ + 1) + 1)
          ≤ ((-μ) / (2 * (2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1))) *
              (2 * (D₁ + 1) + (8 * c₁ + 2) * D₁ * D₀ + 1) :=
              mul_le_mul hε_le hle_den (by positivity) (by positivity)
        _ = (-μ) / 2 := by field_simp [hden_pos.ne']
    have hcoeff_comb : (8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
        (8 * c₁ + 2) * D₁ * D₀ +
        (8 * c₁ + 2) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) +
        2 * D₁ / Real.log (Real.log (n : ℝ)) - 2 * (D₁ - ε) * (1 - ε) + κ) ≤
        -((-μ) / 2) := by
      have h2D : 2 * (D₁ - ε) * (1 - ε) ≥ 2 * D₁ - 2 * ε * (D₁ + 1) := by nlinarith [sq_nonneg ε]
      have hμ_eq : μ = κ + (8 * c₁ + 2) * D₁ * D₀ - 2 * D₁ := by dsimp only [μ]; ring
      linarith
    have hrpow_n : (n : ℝ) ^ κ = Real.exp (κ * Real.log (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hrpow_n, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc
      8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
          (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
          2 * (canonicalK D₁ n : ℝ) -
          2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ) +
          κ * Real.log (n : ℝ)
        ≤ (8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
            (8 * c₁ + 2) * D₁ * D₀ +
            (8 * c₁ + 2) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) +
            2 * D₁ / Real.log (Real.log (n : ℝ)) - 2 * (D₁ - ε) * (1 - ε) + κ) *
            Real.log (n : ℝ) := by linarith
      _ ≤ (-((-μ) / 2)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff_comb hL_pos.le
  have hzero : Tendsto (fun n : ℕ ↦
      Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
        2 * (canonicalK D₁ n : ℝ) -
        2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ)) * (n : ℝ) ^ κ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_neg_mul_log_tendsto_zero (by linarith))
      (Eventually.of_forall fun n ↦ by positivity) hev_le
  simpa only [mul_zero, mul_assoc] using (tendsto_const_nhds (x := C)).mul hzero

/-- Variance and regularization-bias rate bound (`main.tex`, lines 313–320): under condition (4.6)
$(8 c_1 + 3) D_0 D_1 < 1$ and the repaired exponent inequality $\kappa < 1 - (8 c_1 + 3) D_0 D_1$,
the term $C \exp(8 c_1 K + (8 c_1 + 3) K \log J - \log n)$ is $o(n^{-\kappa})$. -/
theorem tendsto_varBiasRate_mul_rpow_zero {J : ℕ → ℕ} {D₀ D₁ c₁ C κ : ℝ}
    (hc₁ : 0 < c₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hκ : κ < 1 - (8 * c₁ + 3) * D₀ * D₁) (hJ : IsAsympLogPow J D₀) :
    Tendsto (fun n : ℕ ↦
      C * Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ)) * (n : ℝ) ^ κ) atTop (𝓝 0) := by
  rcases hJ with ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hlo_hi
  set μ : ℝ := (8 * c₁ + 3) * D₀ * D₁ + (κ - 1)
  have hμ_neg : μ < 0 := by dsimp only [μ]; linarith
  have hnegμ_pos : 0 < -μ := neg_pos.mpr hμ_neg
  set ε : ℝ := (-μ) / 2
  have hε_pos : 0 < ε := by positivity
  have hℓ_atTop := tendsto_log_log_nat_atTop.eventually_ge_atTop
    (max 1 ((8 * c₁ * D₁ + (8 * c₁ + 3) * D₁ * |Real.log c_hi|) / ε))
  have hev_le : ∀ᶠ n : ℕ in atTop,
      Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ)) * (n : ℝ) ^ κ ≤
      Real.exp ((-((-μ) / 2)) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_canonicalK hD₁,
      eventually_two_le_of_isAsympLogPow hD₀ ⟨c_lo, c_hi, hc_lo, hlo_hi, hJ_ev⟩,
      hJ_ev, hℓ_atTop, tendsto_log_nat_atTop.eventually_gt_atTop 1]
      with n hn1 _ hJ2 hnJ hℓ hnL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hℓ_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hℓ
    have hℓ_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hK_le : (canonicalK D₁ n : ℝ) ≤ D₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [canonicalK_def]; exact Nat.floor_le (by positivity)
    have hmul_logJ := log_J_upper_and_mul_K_le hJ2 hL_pos hℓ_pos hc_hi hD₁ hnJ.2 hK_le
      (canonicalK D₁ n : ℝ) le_rfl
    have hterm1 : 8 * c₁ * (canonicalK D₁ n : ℝ) ≤
        (8 * c₁ * D₁ / Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 8 * c₁)
      exact h1.trans_eq (by ring)
    have hterm2 : (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) ≤
        ((8 * c₁ + 3) * D₁ * D₀ + (8 * c₁ + 3) * D₁ * |Real.log c_hi| /
          Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have h8 : 0 ≤ 8 * c₁ + 3 := by positivity
      calc
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ)
          = (8 * c₁ + 3) * ((canonicalK D₁ n : ℝ) * Real.log (J n : ℝ)) := by ring
        _ ≤ (8 * c₁ + 3) * ((D₁ * D₀ + D₁ * |Real.log c_hi| /
              Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_logJ h8
        _ = ((8 * c₁ + 3) * D₁ * D₀ +
              (8 * c₁ + 3) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ))) *
            Real.log (n : ℝ) := by ring
    have hsmall : 8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
        (8 * c₁ + 3) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) ≤ ε := by
      have hℓ_bound : (8 * c₁ * D₁ + (8 * c₁ + 3) * D₁ * |Real.log c_hi|) / ε ≤
          Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hℓ
      rw [div_le_iff₀ hε_pos] at hℓ_bound
      have hdiv : (8 * c₁ * D₁ + (8 * c₁ + 3) * D₁ * |Real.log c_hi|) /
          Real.log (Real.log (n : ℝ)) ≤ ε := (div_le_iff₀ hℓ_pos).mpr (by linarith)
      linarith [show (8 * c₁ * D₁ + (8 * c₁ + 3) * D₁ * |Real.log c_hi|) /
          Real.log (Real.log (n : ℝ)) =
        8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) +
          (8 * c₁ + 3) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) by ring]
    have hrpow_n : (n : ℝ) ^ κ = Real.exp (κ * Real.log (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have hcoeff : 8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) + (8 * c₁ + 3) * D₁ * D₀ +
        (8 * c₁ + 3) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) + (κ - 1) ≤
        -((-μ) / 2) := by
      have hμ_eq : μ = (8 * c₁ + 3) * D₁ * D₀ + (κ - 1) := by dsimp only [μ]; ring
      dsimp only [ε] at hsmall
      linarith
    rw [hrpow_n, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc
      8 * c₁ * (canonicalK D₁ n : ℝ) +
          (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
          Real.log (n : ℝ) + κ * Real.log (n : ℝ)
        ≤ (8 * c₁ * D₁ / Real.log (Real.log (n : ℝ)) + (8 * c₁ + 3) * D₁ * D₀ +
            (8 * c₁ + 3) * D₁ * |Real.log c_hi| / Real.log (Real.log (n : ℝ)) +
            (κ - 1)) * Real.log (n : ℝ) := by linarith
      _ ≤ (-((-μ) / 2)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff hL_pos.le
  have hzero : Tendsto (fun n : ℕ ↦
      Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ)) * (n : ℝ) ^ κ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_neg_mul_log_tendsto_zero (by linarith))
      (Eventually.of_forall fun n ↦ by positivity) hev_le
  simpa only [mul_zero, mul_assoc] using (tendsto_const_nhds (x := C)).mul hzero

/-- Combined Section 4 deterministic rate limit: under conditions (4.4), repaired (4.5), (4.6),
and $\kappa < 1 - (8 c_1 + 3) D_0 D_1$, the sum of the three asymptotic rate bounds decays faster
than $n^{-\kappa}$. -/
theorem tendsto_section4_upperBoundRate_mul_rpow_zero {J : ℕ → ℕ}
    {D₀ D₁ c₁ C_Γ1 C_Γ2 C_smooth C_var γ κ : ℝ}
    (hc₁ : 0 < c₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ)
    (hcond44 : 1 < γ * D₀)
    (hcond45b : 1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀))
    (hκ : κ < 1 - (8 * c₁ + 3) * D₀ * D₁) (hJ : IsAsympLogPow J D₀) :
    Tendsto (fun n : ℕ ↦
      (C_Γ2 * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
          (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) -
          C_Γ1 * (J n : ℝ) ^ γ) +
       C_smooth * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
          (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
          2 * (canonicalK D₁ n : ℝ) -
          2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ)) +
       C_var * Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
          (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
          Real.log (n : ℝ))) * (n : ℝ) ^ κ) atTop (𝓝 0) := by
  have hκ_le1 : κ ≤ 1 := by
    have : 0 < (8 * c₁ + 3) * D₀ * D₁ := by positivity
    linarith
  have h1 := tendsto_covTailRate_mul_rpow_zero (J := J) (C_Γ2 := C_Γ2) (κ := κ)
    hc₁ hD₀ hD₁ hΓ1 hγ hcond44 hJ
  have h2 := tendsto_smoothRate_mul_rpow_zero (J := J) (C := C_smooth) (κ := κ)
    hc₁ hD₀ hD₁ hcond45b hκ_le1 hJ
  have h3 := tendsto_varBiasRate_mul_rpow_zero (J := J) (C := C_var) (κ := κ)
    hc₁ hD₀ hD₁ hκ hJ
  have hsum := (h1.add h2).add h3
  simpa [add_mul] using hsum

end AsymptoticLimits

section ParameterFeasibilityAndErrata

/-- Simultaneous feasibility of Section 4 conditions (4.4), repaired (4.5), (4.6), and positive
polynomial rate $\kappa \in (0, 1 - (8 c_1 + 3) D_0 D_1)$ whenever $\gamma > (16 c_1 + 5)/2$
(`main.tex`, line 321). -/
theorem exists_section4_params {c₁ γ : ℝ} (hc₁ : 0 < c₁)
    (hγ : (16 * c₁ + 5) / 2 < γ) :
    ∃ D₀ D₁ κ : ℝ, 0 < D₀ ∧ 0 < D₁ ∧ 0 < κ ∧
      1 < γ * D₀ ∧
      (4 * c₁ + 1) * D₀ < 1 ∧
      1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀) ∧
      (8 * c₁ + 3) * D₀ * D₁ < 1 ∧
      κ < 1 - (8 * c₁ + 3) * D₀ * D₁ := by
  have hγ_pos : 0 < γ := by linarith
  have hlo_lt_hi : 1 / γ < 2 / (16 * c₁ + 5) := by
    rw [div_lt_div_iff₀ hγ_pos (by positivity), one_mul]
    linarith
  set D₀ : ℝ := (1 / γ + 2 / (16 * c₁ + 5)) / 2
  have hD₀_gt : 1 / γ < D₀ := by dsimp only [D₀]; linarith
  have hD₀_lt : D₀ < 2 / (16 * c₁ + 5) := by dsimp only [D₀]; linarith
  have hD₀_pos : 0 < D₀ := lt_trans (one_div_pos.mpr hγ_pos) hD₀_gt
  have hcond44 : 1 < γ * D₀ := by
    rw [div_lt_iff₀ hγ_pos] at hD₀_gt
    linarith
  have h16_lt2 : (16 * c₁ + 5) * D₀ < 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 16 * c₁ + 5)).mp hD₀_lt]
  have hcond45a : (4 * c₁ + 1) * D₀ < 1 := by
    have : 2 * ((4 * c₁ + 1) * D₀) < (16 * c₁ + 5) * D₀ := by nlinarith
    linarith
  have hrem_pos : 0 < 1 - (4 * c₁ + 1) * D₀ := sub_pos.mpr hcond45a
  have h8_pos : 0 < (8 * c₁ + 3) * D₀ := by positivity
  set lo : ℝ := 1 / (2 * (1 - (4 * c₁ + 1) * D₀))
  set hi : ℝ := 1 / ((8 * c₁ + 3) * D₀)
  have hlo_pos : 0 < lo := by positivity
  have hlo_lt_hi1 : lo < hi := by
    dsimp only [lo, hi]
    rw [div_lt_div_iff₀ (by positivity) h8_pos, one_mul, one_mul]
    linarith
  set D₁ : ℝ := (lo + hi) / 2
  have hD₁_gt : lo < D₁ := by dsimp only [D₁]; linarith
  have hD₁_lt : D₁ < hi := by dsimp only [D₁]; linarith
  have hD₁_pos : 0 < D₁ := lt_trans hlo_pos hD₁_gt
  have hcond45b : 1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀) := by
    dsimp only [lo] at hD₁_gt
    rw [div_lt_iff₀ (by positivity)] at hD₁_gt
    linarith
  have hcond46 : (8 * c₁ + 3) * D₀ * D₁ < 1 := by
    dsimp only [hi] at hD₁_lt
    rw [lt_div_iff₀ h8_pos] at hD₁_lt
    linarith
  set κ : ℝ := (1 - (8 * c₁ + 3) * D₀ * D₁) / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hκ_lt : κ < 1 - (8 * c₁ + 3) * D₀ * D₁ := by dsimp only [κ]; linarith
  exact ⟨D₀, D₁, κ, hD₀_pos, hD₁_pos, hκ_pos, hcond44, hcond45a, hcond45b, hcond46, hκ_lt⟩

/-- Verification of Erratum 2 (`main.tex`, eq. (4.5), line 311): for any positive $D_1 > 0$,
$(4 c_1 + 1) D_0 < 1$ and $2 D_1 ((4 c_1 + 1) D_0 - 1) > 1$ are mutually contradictory. -/
theorem erratum2_cond4_5_unsatisfiable (c₁ D₀ D₁ : ℝ) (hD₁ : 0 < D₁) :
    ¬ ((4 * c₁ + 1) * D₀ < 1 ∧ 1 < 2 * D₁ * ((4 * c₁ + 1) * D₀ - 1)) := by
  rintro ⟨h1, h2⟩
  have hneg : 2 * D₁ * ((4 * c₁ + 1) * D₀ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-- Verification of Erratum 3 (deterministic rate divergence, `main.tex`, lines 315–322): for
$c_1, D_0, D_1 > 0$, $C > 0$, and $J \asymp (\log n)^{D_0}$, whenever
$\kappa > 1 - (8 c_1 + 3) D_0 D_1$, the rate term
$C \exp(8 c_1 K + (8 c_1 + 3) K \log J - \log n) n^\kappa$ diverges to $+\infty$. -/
theorem erratum3_rate_exponent_counterexample {J : ℕ → ℕ} {D₀ D₁ c₁ C κ : ℝ}
    (hc₁ : 0 < c₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hC : 0 < C)
    (hκ : 1 - (8 * c₁ + 3) * D₀ * D₁ < κ) (hJ : IsAsympLogPow J D₀) :
    Tendsto (fun n : ℕ ↦
      C * Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ)) * (n : ℝ) ^ κ) atTop atTop := by
  rcases hJ with ⟨c_lo, _, hc_lo, _, hJ_ev⟩
  set μ : ℝ := (8 * c₁ + 3) * D₀ * D₁ + (κ - 1)
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  set δ₁ : ℝ := min (D₁ / 2) (μ / (4 * ((8 * c₁ + 3) * (D₀ + 1))))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hrat_ev :=
    (tendsto_canonicalK_ratio hD₁).eventually (Ioi_mem_nhds (by linarith : D₁ - δ₁ < D₁))
  have hℓ_ge := tendsto_log_log_nat_atTop.eventually_ge_atTop
    (max 1 (|Real.log c_lo| / min (D₀ / 2) (μ / (4 * ((8 * c₁ + 3) * D₁)))))
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      Real.exp ((μ / 2) * Real.log (n : ℝ)) ≤
        Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
          (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
          Real.log (n : ℝ)) * (n : ℝ) ^ κ := by
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_canonicalK hD₁, hJ_ev, hrat_ev, hℓ_ge,
      tendsto_log_nat_atTop.eventually_gt_atTop 1]
      with n hn1 _ hnJ hrat hℓ hnL
    have hL_pos : 0 < Real.log (n : ℝ) := by linarith
    have hℓ_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hℓ
    have hℓ_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hK_lo : (D₁ - δ₁) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        (canonicalK D₁ n : ℝ) := by
      have h1 : (D₁ - δ₁) * Real.log (n : ℝ) ≤
          (canonicalK D₁ n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        ((lt_div_iff₀ hL_pos).mp hrat).le
      exact (div_le_iff₀ hℓ_pos).mpr h1
    have hlogJ_lo : (D₀ - |Real.log c_lo| / Real.log (Real.log (n : ℝ))) *
        Real.log (Real.log (n : ℝ)) ≤ Real.log (J n : ℝ) := by
      have hcL_pos : 0 < c_lo * (Real.log (n : ℝ)) ^ D₀ := by positivity
      have h1 := Real.log_le_log hcL_pos hnJ.1
      rw [Real.log_mul hc_lo.ne' (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos] at h1
      have h2 : -|Real.log c_lo| ≤ Real.log c_lo := neg_abs_le _
      have h3 : (D₀ - |Real.log c_lo| / Real.log (Real.log (n : ℝ))) *
          Real.log (Real.log (n : ℝ)) =
          D₀ * Real.log (Real.log (n : ℝ)) - |Real.log c_lo| := by
        field_simp [hℓ_pos.ne']
      linarith
    set δ₂ := min (D₀ / 2) (μ / (4 * ((8 * c₁ + 3) * D₁)))
    have hδ₂_le : |Real.log c_lo| / Real.log (Real.log (n : ℝ)) ≤ δ₂ := by
      have hδ₂_pos : 0 < δ₂ := by positivity
      have hℓ_b : |Real.log c_lo| / δ₂ ≤ Real.log (Real.log (n : ℝ)) :=
        le_trans (le_max_right _ _) hℓ
      rw [div_le_iff₀ hδ₂_pos] at hℓ_b
      exact (div_le_iff₀ hℓ_pos).mpr (by linarith)
    have hD₁_sub_nonneg : 0 ≤ D₁ - δ₁ := by
      have : δ₁ ≤ D₁ / 2 := min_le_left _ _
      linarith
    have hD₀_sub_nonneg : 0 ≤ D₀ - δ₂ := by
      have : δ₂ ≤ D₀ / 2 := min_le_left _ _
      linarith
    have hlogJ_lo' : (D₀ - δ₂) * Real.log (Real.log (n : ℝ)) ≤ Real.log (J n : ℝ) := by
      have : (D₀ - δ₂) * Real.log (Real.log (n : ℝ)) ≤
          (D₀ - |Real.log c_lo| / Real.log (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hℓ_pos.le
      exact this.trans hlogJ_lo
    have hK_mul_J : (D₁ - δ₁) * (D₀ - δ₂) * Real.log (n : ℝ) ≤
        (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) := by
      have hprod := mul_le_mul hK_lo hlogJ_lo' (mul_nonneg hD₀_sub_nonneg hℓ_pos.le)
        (by positivity)
      have hprod_eq : ((D₁ - δ₁) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          ((D₀ - δ₂) * Real.log (Real.log (n : ℝ))) = (D₁ - δ₁) * (D₀ - δ₂) * Real.log (n : ℝ) := by
        field_simp [hℓ_pos.ne']
      exact hprod_eq ▸ hprod
    have hδ1_b : δ₁ * ((8 * c₁ + 3) * D₀) ≤ μ / 4 := by
      have h1 : δ₁ ≤ μ / (4 * ((8 * c₁ + 3) * (D₀ + 1))) := min_le_right _ _
      have hden_pos : 0 < 4 * ((8 * c₁ + 3) * (D₀ + 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (8 * c₁ + 3) * (D₀ + 1))
      have hlt : δ₁ * ((8 * c₁ + 3) * D₀) ≤ δ₁ * ((8 * c₁ + 3) * (D₀ + 1)) := by
        gcongr; linarith
      calc
        δ₁ * ((8 * c₁ + 3) * D₀) ≤ δ₁ * ((8 * c₁ + 3) * (D₀ + 1)) := hlt
        _ ≤ μ / (4 * ((8 * c₁ + 3) * (D₀ + 1))) * ((8 * c₁ + 3) * (D₀ + 1)) := hmul
        _ = μ / 4 := by field_simp [hden_pos.ne']
    have hδ2_b : δ₂ * ((8 * c₁ + 3) * D₁) ≤ μ / 4 := by
      have h1 : δ₂ ≤ μ / (4 * ((8 * c₁ + 3) * D₁)) := min_le_right _ _
      have hden_pos : 0 < 4 * ((8 * c₁ + 3) * D₁) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (8 * c₁ + 3) * D₁)
      have heq : μ / (4 * ((8 * c₁ + 3) * D₁)) * ((8 * c₁ + 3) * D₁) = μ / 4 := by
        field_simp [hden_pos.ne']
      exact hmul.trans_eq heq
    have hcoeff_ge : μ / 2 ≤ (8 * c₁ + 3) * ((D₁ - δ₁) * (D₀ - δ₂)) + (κ - 1) := by
      have hδ1_δ2 : 0 ≤ (8 * c₁ + 3) * (δ₁ * δ₂) := by positivity
      have hμ_eq : μ = (8 * c₁ + 3) * D₁ * D₀ + (κ - 1) := by dsimp only [μ]; ring
      linarith [hδ1_b, hδ2_b, hδ1_δ2, show (8 * c₁ + 3) * ((D₁ - δ₁) * (D₀ - δ₂)) =
        (8 * c₁ + 3) * D₁ * D₀ - δ₁ * ((8 * c₁ + 3) * D₀) - δ₂ * ((8 * c₁ + 3) * D₁) +
          (8 * c₁ + 3) * (δ₁ * δ₂) by ring]
    have hrpow_n : (n : ℝ) ^ κ = Real.exp (κ * Real.log (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hrpow_n, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hK_nonneg : 0 ≤ 8 * c₁ * (canonicalK D₁ n : ℝ) := by positivity
    have h8_nonneg : 0 ≤ 8 * c₁ + 3 := by positivity
    calc
      (μ / 2) * Real.log (n : ℝ)
        ≤ ((8 * c₁ + 3) * ((D₁ - δ₁) * (D₀ - δ₂)) + (κ - 1)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_ge hL_pos.le
      _ = (8 * c₁ + 3) * ((D₁ - δ₁) * (D₀ - δ₂) * Real.log (n : ℝ)) +
            (κ - 1) * Real.log (n : ℝ) := by ring
      _ ≤ (8 * c₁ + 3) * ((canonicalK D₁ n : ℝ) * Real.log (J n : ℝ)) +
            (κ - 1) * Real.log (n : ℝ) := by gcongr
      _ ≤ 8 * c₁ * (canonicalK D₁ n : ℝ) +
            (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
            Real.log (n : ℝ) + κ * Real.log (n : ℝ) := by linarith
  have hexp_atTop : Tendsto (fun n : ℕ ↦
      Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ)) * (n : ℝ) ^ κ) atTop atTop :=
    tendsto_atTop_mono' atTop hev_ge (exp_pos_mul_log_tendsto_atTop (by positivity))
  have hfinal := (tendsto_const_nhds (x := C)).pos_mul_atTop hC hexp_atTop
  simpa only [mul_assoc] using hfinal

end ParameterFeasibilityAndErrata

end Papers.arxiv_2504_05819
