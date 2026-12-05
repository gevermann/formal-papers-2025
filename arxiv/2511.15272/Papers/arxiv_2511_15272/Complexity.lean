module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2511_15272.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QADR Protocol: Communication, Key-Consumption, and Latency Complexity Analysis

Formalizes the asymptotic cost, QKD key consumption, verifiable shuffle trade-off, and latency
analyses from Section VII.B of *QADR: A Scalable, Quantum-Resistant Protocol for Anonymous Data
Reporting* by Nilesh Vyas and Konstantin Baier (`arXiv:2511.15272`).

## Main results

* `apmtBulkCost_isBigO`, `apmtBulkCost_isTheta`: effective bulk APMT cost for `n` sequential
  messages scales as `O(n⁴)` and (for `β > 0`) `Θ(n⁴)` (`main.tex:434-437`).
* `qadrBandwidthCost_isBigO`, `qadrBandwidthCost_isTheta`: QADR parallel bandwidth scales as
  `O(n²)` and `Θ(n²)` (Eq. (18), `main.tex:441-444`).
* `qadrKeyCost_isBigO`, `qadrKeyCost_isTheta`: QADR QKD key consumption scales as `O(n²)` and
  `Θ(n²)` (Eq. (19), `main.tex:446-449`).
* `qadrShuffleKeyCost_isBigO`, `qadrShuffleKeyCost_lt_qadrKeyCost`,
  `qadrShuffleKeyCost_div_qadrKeyCost`: verifiable oblivious shuffle reduces QKD key consumption
  by the exact factor `2 / (r + 2)` (`main.tex:472-476`).
* `qadrBandwidthCost_isLittleO_apmtBulkCost`, `qadrKeyCost_isLittleO_apmtBulkCost`,
  `eventually_qadrTotalCost_lt_apmtBulkCost`: QADR costs are strictly `o(n · c_APMT)` (`O(n²)`
  vs `Θ(n⁴)`) (`main.tex:40,73,454`).
* `qadrSetupLatency_isBigO_one`, `apmtBulkLatency_isTheta_id`,
  `qadrSetupLatency_isLittleO_apmtBulkLatency`: constant `O(1)` QADR setup latency versus linear
  `Θ(n)` APMT bulk latency (`main.tex:456-460`).
* `benchmark_qadr_lt_apmt`: explicit crossover at `n ≥ 7` under the paper's Figure 4 benchmark
  parameters `β = 16, l_srm = 256, l_mes = 1024, γ = 3, r = 3, λ = 256` (`main.tex:424,454`).
-/

public section

namespace Papers.arxiv_2511_15272

open Asymptotics Filter

/-! ### APMT Bulk Cost `Θ(n⁴)` (Section VII.B, Eq. (17)) -/

/-- **APMT Bulk Cost Upper Bound (`main.tex:434-437`)**: for fixed message length `m` and security
parameter `β`, the effective bulk APMT cost `n · c_APMT` is `O(n⁴)`. -/
theorem apmtBulkCost_isBigO (m β : ℝ) :
    (fun n : ℕ ↦ apmtBulkCost (n : ℝ) m β) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4) := by
  let a : ℝ := (m + 2 * (Real.logb 2 (m + 1) + β)) / 2
  let C : ℝ := |2 * β| + |a - 2 * β| + |a|
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : (n : ℝ) ^ 2 * 1 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hn3_le : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have hcu : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg hn0 3
    have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (n : ℝ) := by nlinarith
    linarith
  have hexp : apmtBulkCost (n : ℝ) m β =
      2 * β * (n : ℝ) ^ 4 + (a - 2 * β) * (n : ℝ) ^ 3 - a * (n : ℝ) ^ 2 :=
    apmtBulkCost_eq (n : ℝ) m β
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn0 4), hexp]
  have h1 : |2 * β * (n : ℝ) ^ 4 + (a - 2 * β) * (n : ℝ) ^ 3 - a * (n : ℝ) ^ 2| ≤
      |2 * β * (n : ℝ) ^ 4| + |(a - 2 * β) * (n : ℝ) ^ 3| + |a * (n : ℝ) ^ 2| := by
    calc |2 * β * (n : ℝ) ^ 4 + (a - 2 * β) * (n : ℝ) ^ 3 - a * (n : ℝ) ^ 2|
        ≤ |2 * β * (n : ℝ) ^ 4 + (a - 2 * β) * (n : ℝ) ^ 3| + |a * (n : ℝ) ^ 2| :=
          abs_sub _ _
      _ ≤ |2 * β * (n : ℝ) ^ 4| + |(a - 2 * β) * (n : ℝ) ^ 3| + |a * (n : ℝ) ^ 2| := by
          gcongr
          exact abs_add_le _ _
  have h2 : |2 * β * (n : ℝ) ^ 4| = |2 * β| * (n : ℝ) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn0 4)]
  have h3 : |(a - 2 * β) * (n : ℝ) ^ 3| ≤ |a - 2 * β| * (n : ℝ) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn0 3)]
    exact mul_le_mul_of_nonneg_left hn3_le (abs_nonneg _)
  have h4 : |a * (n : ℝ) ^ 2| ≤ |a| * (n : ℝ) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn0 2)]
    exact mul_le_mul_of_nonneg_left hn2_le (abs_nonneg _)
  dsimp only [C]
  linarith

/-- Lower bound for `apmtBulkCost` when `β > 0`: eventually `β · n⁴ ≤ apmtBulkCost n m β`. -/
theorem eventually_le_apmtBulkCost (m : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, β * (n : ℝ) ^ 4 ≤ apmtBulkCost (n : ℝ) m β := by
  let a : ℝ := (m + 2 * (Real.logb 2 (m + 1) + β)) / 2
  obtain ⟨N, hN⟩ := exists_nat_gt ((|a - 2 * β| + |a|) / β + 1)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hnN : (|a - 2 * β| + |a|) / β + 1 < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have hbound : |a - 2 * β| + |a| ≤ β * (n : ℝ) := by
    have hmul := (div_lt_iff₀ hβ).mp (by linarith : (|a - 2 * β| + |a|) / β < (n : ℝ))
    linarith
  have hexp : apmtBulkCost (n : ℝ) m β =
      2 * β * (n : ℝ) ^ 4 + (a - 2 * β) * (n : ℝ) ^ 3 - a * (n : ℝ) ^ 2 :=
    apmtBulkCost_eq (n : ℝ) m β
  rw [hexp]
  have hlower1 : -|a - 2 * β| * (n : ℝ) ^ 3 ≤ (a - 2 * β) * (n : ℝ) ^ 3 := by
    have : -|a - 2 * β| ≤ a - 2 * β := neg_abs_le _
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) 3]
  have hlower2 : -|a| * (n : ℝ) ^ 3 ≤ -(a * (n : ℝ) ^ 2) := by
    have ha : a ≤ |a| := le_abs_self a
    have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h1 : a * (n : ℝ) ^ 2 ≤ |a| * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have h2 : |a| * (n : ℝ) ^ 2 ≤ |a| * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left h23 (abs_nonneg a)
    linarith
  have h34 : (|a - 2 * β| + |a|) * (n : ℝ) ^ 3 ≤ β * (n : ℝ) ^ 4 := by
    have hpow : (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 := by ring
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (by positivity)
  linarith

/-- **APMT Bulk Cost Exact Scaling (`main.tex:434-437`)**: for positive security parameter `β > 0`,
the bulk APMT cost is `Θ(n⁴)`. -/
theorem apmtBulkCost_isTheta (m : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ ↦ apmtBulkCost (n : ℝ) m β) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4) := by
  refine ⟨apmtBulkCost_isBigO m β, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨β⁻¹, (eventually_le_apmtBulkCost m hβ).mono fun n hn ↦ ?_⟩
  have hpos : 0 ≤ apmtBulkCost (n : ℝ) m β := le_trans (by positivity) hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hpos]
  have hmul := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (le_of_lt hβ))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hβ), one_mul] at hmul

/-! ### QADR Bandwidth and QKD Key Cost `O(n²)` / `Θ(n²)` (Section VII.B, Eqs. (18)–(19)) -/

/-- **QADR Bandwidth Scaling (Eq. (18), `main.tex:441-444`)**: `BW_QADR = O(n²)`. -/
theorem qadrBandwidthCost_isBigO (r γ lSrm lMes : ℝ) :
    (fun n : ℕ ↦ qadrBandwidthCost (n : ℝ) r γ lSrm lMes) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|r * γ * lSrm + lMes|, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [qadrBandwidthCost_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- When the bandwidth coefficient `r · γ · l_srm + l_mes` is nonzero, `BW_QADR = Θ(n²)`. -/
theorem qadrBandwidthCost_isTheta {r γ lSrm lMes : ℝ} (hc : r * γ * lSrm + lMes ≠ 0) :
    (fun n : ℕ ↦ qadrBandwidthCost (n : ℝ) r γ lSrm lMes) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨qadrBandwidthCost_isBigO r γ lSrm lMes, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨|r * γ * lSrm + lMes|⁻¹, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [qadrBandwidthCost_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- **QADR Key Consumption Scaling (Eq. (19), `main.tex:446-449`)**: `c_QADR = O(n²)`. -/
theorem qadrKeyCost_isBigO (r lam : ℝ) :
    (fun n : ℕ ↦ qadrKeyCost (n : ℝ) r lam) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|(r + 2) * lam / 2|, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hle : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hexp : qadrKeyCost (n : ℝ) r lam = ((r + 2) * lam / 2) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [qadrKeyCost_eq]
    ring
  rw [hexp, abs_mul, abs_of_nonneg hprod]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- When `r + 2 > 0` and `λ > 0`, `c_QADR = Θ(n²)`. -/
theorem qadrKeyCost_isTheta {r lam : ℝ} (hr : 0 < r + 2) (hlam : 0 < lam) :
    (fun n : ℕ ↦ qadrKeyCost (n : ℝ) r lam) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨qadrKeyCost_isBigO r lam, ?_⟩
  have hc : 0 < (r + 2) * lam / 4 := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨((r + 2) * lam / 4)⁻¹, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hhalf : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hexp : qadrKeyCost (n : ℝ) r lam = ((r + 2) * lam / 2) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [qadrKeyCost_eq]
    ring
  have hlower : ((r + 2) * lam / 4) * (n : ℝ) ^ 2 ≤ qadrKeyCost (n : ℝ) r lam := by
    rw [hexp]
    have hcoeff : 0 ≤ (r + 2) * lam / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hhalf hcoeff
    linarith
  have hnonneg : 0 ≤ qadrKeyCost (n : ℝ) r lam := le_trans (by positivity) hlower
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)), abs_of_nonneg hnonneg]
  have hmul := mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr (le_of_lt hc))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul] at hmul

/-! ### Verifiable Oblivious Shuffle Key Savings (Section VII.B.2, `main.tex:472-476`) -/

/-- Shuffle-mode QKD key consumption also scales as `O(n²)`. -/
theorem qadrShuffleKeyCost_isBigO (lam : ℝ) :
    (fun n : ℕ ↦ qadrShuffleKeyCost (n : ℝ) lam) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have heq : (fun n : ℕ ↦ qadrShuffleKeyCost (n : ℝ) lam) =
      (fun n : ℕ ↦ qadrKeyCost (n : ℝ) 0 lam) := by
    funext n
    rw [qadrShuffleKeyCost_eq, qadrKeyCost_eq]
    ring
  rw [heq]
  exact qadrKeyCost_isBigO 0 lam

/-- **Shuffle QKD Key Reduction (`main.tex:472-476`)**: for any `r > 0` reservation rounds,
`λ > 0`, and `n > 1` participants, the verifiable shuffle variant consumes strictly fewer QKD
key bits than the iterative collision-based protocol. -/
theorem qadrShuffleKeyCost_lt_qadrKeyCost {n r lam : ℝ}
    (hn : 1 < n) (hr : 0 < r) (hlam : 0 < lam) :
    qadrShuffleKeyCost n lam < qadrKeyCost n r lam := by
  rw [qadrShuffleKeyCost_eq, qadrKeyCost_eq]
  have hpair : 0 < n * (n - 1) := by nlinarith
  have hdiff : ((r + 2) * lam / 2 * n ^ 2 - (r + 2) * lam / 2 * n) - lam * n * (n - 1) =
      r * lam / 2 * (n * (n - 1)) := by ring
  have hpos : 0 < r * lam / 2 * (n * (n - 1)) := by positivity
  linarith

/-- Exact reduction factor `KeyBits_{QADR-Shuffle} / c_QADR = 2 / (r + 2)` (`main.tex:472-474`). -/
theorem qadrShuffleKeyCost_div_qadrKeyCost {n r lam : ℝ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hr : r + 2 ≠ 0) (hlam : lam ≠ 0) :
    qadrShuffleKeyCost n lam / qadrKeyCost n r lam = 2 / (r + 2) := by
  rw [qadrShuffleKeyCost_eq, qadrKeyCost_eq]
  have hsub : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
  have hfac : (r + 2) * lam / 2 * n ^ 2 - (r + 2) * lam / 2 * n =
      (r + 2) * lam * n * (n - 1) / 2 := by ring
  rw [hfac]
  field_simp [hn0, hsub, hr, hlam]

/-! ### Strict Asymptotic Separation: QADR `O(n²)` vs. APMT `Θ(n⁴)` -/

/-- Auxiliary: `(n : ℝ) ^ 2 = o((n : ℝ) ^ 4)` as `n → ∞`. -/
private lemma sq_isLittleO_pow_four :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hnN : c⁻¹ < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have hcn : 1 ≤ c * (n : ℝ) ^ 2 := by
    have h1 : 1 < c * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hnN hc
      rwa [mul_inv_cancel₀ (ne_of_gt hc)] at this
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Bandwidth Asymptotic Superiority (`main.tex:40,73,454`)**: for any `β > 0`, QADR bandwidth
is strictly little-o of bulk APMT cost (`O(n²)` vs `Θ(n⁴)`). -/
theorem qadrBandwidthCost_isLittleO_apmtBulkCost (m r γ lSrm lMes : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ ↦ qadrBandwidthCost (n : ℝ) r γ lSrm lMes) =o[atTop]
      (fun n : ℕ ↦ apmtBulkCost (n : ℝ) m β) :=
  ((qadrBandwidthCost_isBigO r γ lSrm lMes).trans_isLittleO sq_isLittleO_pow_four).trans_isBigO
    (apmtBulkCost_isTheta m hβ).symm.isBigO

/-- **Key-Consumption Asymptotic Superiority (`main.tex:446-454`)**: for any `β > 0`, QADR QKD
key consumption is strictly little-o of bulk APMT cost. -/
theorem qadrKeyCost_isLittleO_apmtBulkCost (m r lam : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ ↦ qadrKeyCost (n : ℝ) r lam) =o[atTop]
      (fun n : ℕ ↦ apmtBulkCost (n : ℝ) m β) :=
  ((qadrKeyCost_isBigO r lam).trans_isLittleO sq_isLittleO_pow_four).trans_isBigO
    (apmtBulkCost_isTheta m hβ).symm.isBigO

/-- Eventually (for all sufficiently large `n`), QADR's combined bandwidth and QKD key cost is
strictly smaller than APMT's bulk secret-bit cost (`main.tex:454`). -/
theorem eventually_qadrTotalCost_lt_apmtBulkCost (m r γ lSrm lMes lam : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop,
      qadrBandwidthCost (n : ℝ) r γ lSrm lMes + qadrKeyCost (n : ℝ) r lam <
        apmtBulkCost (n : ℝ) m β := by
  have hsum :
      (fun n : ℕ ↦ qadrBandwidthCost (n : ℝ) r γ lSrm lMes + qadrKeyCost (n : ℝ) r lam) =o[atTop]
        (fun n : ℕ ↦ apmtBulkCost (n : ℝ) m β) :=
    (qadrBandwidthCost_isLittleO_apmtBulkCost m r γ lSrm lMes hβ).add
      (qadrKeyCost_isLittleO_apmtBulkCost m r lam hβ)
  have hbound := hsum.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpos := eventually_le_apmtBulkCost m hβ
  filter_upwards [hbound, hpos, Filter.eventually_ge_atTop 1] with n hle hlow hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hapmtPos : 0 < apmtBulkCost (n : ℝ) m β := lt_of_lt_of_le (by positivity) hlow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hapmtPos] at hle
  linarith [le_abs_self (qadrBandwidthCost (n : ℝ) r γ lSrm lMes + qadrKeyCost (n : ℝ) r lam)]

/-! ### Latency Scaling: QADR `O(1)` vs. APMT `Θ(n)` (Section VII.B.1, `main.tex:456-460`) -/

/-- **QADR Constant Setup Latency (`main.tex:457`)**: for fixed round count `r` and RTT `τ`,
QADR setup latency `r · τ` is `O(1)` with respect to network size `n`. -/
theorem qadrSetupLatency_isBigO_one (r τ : ℝ) :
    (fun _n : ℕ ↦ qadrSetupLatency r τ) =O[atTop] (fun _n : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|r * τ|, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  simp [qadrSetupLatency_eq]

/-- **APMT Linear Bulk Latency (`main.tex:459`)**: for `k > 0` interactive rounds per message
and RTT `τ > 0`, APMT bulk latency `n · k · τ` is `Θ(n)`. -/
theorem apmtBulkLatency_isTheta_id {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    (fun n : ℕ ↦ apmtBulkLatency (n : ℝ) k τ) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hkt : 0 < k * τ := mul_pos hk hτ
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨k * τ, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [apmtBulkLatency_eq, mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hkt, mul_comm]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(k * τ)⁻¹, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [apmtBulkLatency_eq, mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hkt, mul_comm |(n : ℝ)|, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hkt), one_mul]

/-- QADR constant setup latency is strictly `o(apmtBulkLatency)` as `n → ∞` (`main.tex:457-459`). -/
theorem qadrSetupLatency_isLittleO_apmtBulkLatency (r : ℝ) {k τ : ℝ}
    (hk : 0 < k) (hτ : 0 < τ) :
    (fun _n : ℕ ↦ qadrSetupLatency r τ) =o[atTop]
      (fun n : ℕ ↦ apmtBulkLatency (n : ℝ) k τ) := by
  have hone : (fun _n : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hnN : c⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hmul := mul_lt_mul_of_pos_left hnN hc
    rw [mul_inv_cancel₀ (ne_of_gt hc)] at hmul
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (Nat.cast_nonneg n)]
    exact le_of_lt hmul
  exact ((qadrSetupLatency_isBigO_one r τ).trans_isLittleO hone).trans_isBigO
    (apmtBulkLatency_isTheta_id hk hτ).symm.isBigO

/-! ### Benchmark Parameter Evaluation (Figure 4, `main.tex:424,454`) -/

/-- Exact closed forms and crossover threshold for the paper's Figure 4 benchmark parameters
(`β = 16`, `l_srm = 256`, `l_mes = 1024`, `γ = 3`, `r = 3`, `λ = 256`): for every `n ≥ 7`,
QADR's combined bandwidth and key cost is strictly less than APMT's bulk secret-bit cost. -/
theorem benchmark_qadr_lt_apmt (n : ℕ) (hn : 7 ≤ n) :
    qadrBandwidthCost (n : ℝ) 3 3 256 1024 = 3328 * (n : ℝ) ^ 2 ∧
      qadrKeyCost (n : ℝ) 3 256 = 640 * (n : ℝ) * ((n : ℝ) - 1) ∧
      qadrBandwidthCost (n : ℝ) 3 3 256 1024 + qadrKeyCost (n : ℝ) 3 256 <
        apmtBulkCost (n : ℝ) 1024 16 := by
  have hbw : qadrBandwidthCost (n : ℝ) 3 3 256 1024 = 3328 * (n : ℝ) ^ 2 := by
    rw [qadrBandwidthCost_eq]
    ring
  have hkey : qadrKeyCost (n : ℝ) 3 256 = 640 * (n : ℝ) * ((n : ℝ) - 1) := by
    rw [qadrKeyCost_eq]
    ring
  refine ⟨hbw, hkey, ?_⟩
  rw [hbw, hkey, apmtBulkCost_eq]
  have hlog : (10 : ℝ) ≤ Real.logb 2 (1024 + 1 : ℝ) := by
    have hpow : (2 : ℝ) ^ (10 : ℝ) ≤ (1024 + 1 : ℝ) := by norm_num
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr hpow
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiff : 0 ≤ (n : ℝ) ^ 3 - (n : ℝ) ^ 2 := by nlinarith
  have hlogMul : 10 * ((n : ℝ) ^ 3 - (n : ℝ) ^ 2) ≤
      Real.logb 2 (1024 + 1 : ℝ) * ((n : ℝ) ^ 3 - (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hlog hdiff
  have hfac :
      (32 * (n : ℝ) ^ 4 + 506 * (n : ℝ) ^ 3 - 538 * (n : ℝ) ^ 2) -
        (3328 * (n : ℝ) ^ 2 + 640 * (n : ℝ) * ((n : ℝ) - 1)) =
      32 * ((n : ℝ) - 7) ^ 4 + 1402 * ((n : ℝ) - 7) ^ 3 + 15528 * ((n : ℝ) - 7) ^ 2 +
        55842 * ((n : ℝ) - 7) + 34076 := by ring
  have hpoly :
      3328 * (n : ℝ) ^ 2 + 640 * (n : ℝ) * ((n : ℝ) - 1) <
        32 * (n : ℝ) ^ 4 + 506 * (n : ℝ) ^ 3 - 538 * (n : ℝ) ^ 2 := by
    have h1 : 0 ≤ (n : ℝ) - 7 := by linarith
    nlinarith [sq_nonneg ((n : ℝ) - 7), pow_nonneg h1 3, pow_nonneg h1 4]
  have hrew :
      2 * 16 * (n : ℝ) ^ 4 +
          ((1024 + 2 * (Real.logb 2 (1024 + 1) + 16)) / 2 - 2 * 16) * (n : ℝ) ^ 3 -
          (1024 + 2 * (Real.logb 2 (1024 + 1) + 16)) / 2 * (n : ℝ) ^ 2 =
        32 * (n : ℝ) ^ 4 + 496 * (n : ℝ) ^ 3 - 528 * (n : ℝ) ^ 2 +
          Real.logb 2 (1024 + 1) * ((n : ℝ) ^ 3 - (n : ℝ) ^ 2) := by ring
  rw [hrew]
  linarith

end Papers.arxiv_2511_15272
