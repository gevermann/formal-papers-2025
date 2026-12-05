module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model
public import Papers.arxiv_2509_14876.ExamplesCore

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic and CARA Production Examples

Formalization of the logarithmic (`logProd`, `f(k) = Real.log (1 + k)`) and CARA (`caraProd`,
`f(k) = 1 - Real.exp (-k)`) production examples (`arXiv:2509.14876v1`, Section 3.3) under standard
Lean axioms: `NeoclassicalProduction` verification, `0⁺` Inada failure (`f'(0⁺) = 1`), unique
Solow (`0 < m < 1`) and Ramsey (`0 < ρ + δ + ν < 1`) steady states, unimodality of `avgMinusMarg`
around `logCriticalPoint ∈ (2.16, 2.17)` and `caraCriticalPoint ∈ (1.79, 1.80)`, and both sign
regimes (`D_x > 0` and `D_x < 0`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

private theorem existsUnique_solowSteadyState_of_div_limits (P : NeoclassicalProduction)
    (h0 : Tendsto (fun k ↦ perCapitaOutput P k / k) (𝓝[>] 0) (𝓝 1))
    (htop : Tendsto (fun k ↦ perCapitaOutput P k / k) atTop (𝓝 0))
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! k : ℝ, 0 < k ∧ perCapitaOutput P k / k = m := by
  obtain ⟨a, ha_gt, ha_pos⟩ := ((h0.eventually (Ioi_mem_nhds hm1)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp htop (m / 2) (half_pos hm0)
  let b := max (a + 1) B
  have hab : a < b := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hb_mem := hB b (le_max_right _ _)
  rw [Real.dist_eq, sub_zero,
    abs_of_pos (div_pos (perCapitaOutput_pos P (ha_pos.trans hab)) (ha_pos.trans hab))] at hb_mem
  have hcont : ContinuousOn (fun k ↦ perCapitaOutput P k / k) (Icc a b) :=
    (P.continuousOn_perCapita.mono fun _ (hx : _ ∈ Icc a b) ↦ ha_pos.le.trans hx.1).div
      continuousOn_id fun _ (hx : _ ∈ Icc a b) ↦ (ha_pos.trans_le hx.1).ne'
  obtain ⟨k, hk_icc, hk_eq⟩ := intermediate_value_Icc' hab.le hcont
    (⟨by linarith, by linarith⟩ : m ∈ Icc (perCapitaOutput P b / b) (perCapitaOutput P a / a))
  exact ⟨k, ⟨ha_pos.trans_le hk_icc.1, hk_eq⟩, fun _ ⟨hk', hk'_eq⟩ ↦
    eq_of_perCapitaOutput_div_eq P hk' (ha_pos.trans_le hk_icc.1) hk'_eq hk_eq⟩

/-! ## Example 2: Logarithmic Production `f(k) = Real.log (1 + k)` -/

/-- Logarithmic constant-returns-to-scale production function
`F(K, L) = L * Real.log (1 + max K 0 / L)` for `L > 0` and `0` otherwise. -/
def logProd : NeoclassicalProduction :=
  mkSublinearProd (fun k ↦ Real.log (1 + k)) (fun k ↦ 1 / (1 + k)) (fun k ↦ -1 / (1 + k) ^ 2)
    ((continuousOn_const.add continuousOn_id).log fun k hk ↦
      (by linarith [mem_Ici.mp hk] : (1 : ℝ) + k ≠ 0))
    (by simp)
    (fun k hk ↦ ((hasDerivAt_id' k).const_add 1).log (by linarith))
    (fun _ hk ↦ one_div_pos.mpr (by linarith))
    (fun k hk ↦ ((hasDerivAt_const k (1 : ℝ)).div ((hasDerivAt_id' k).const_add 1)
      (by linarith)).congr_deriv (by ring))
    (fun _ hk ↦ div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith)))

/-- Per-capita output of `logProd` for `k ≥ 0`: `f(k) = Real.log (1 + k)`. -/
theorem perCapitaOutput_logProd_of_nonneg {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput logProd k = Real.log (1 + k) :=
  perCapitaOutput_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Pointwise derivative of `perCapitaOutput logProd` for `k > 0`: `f'(k) = 1 / (1 + k)`. -/
theorem hasDerivAt_perCapitaOutput_logProd {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput logProd) (1 / (1 + k)) k :=
  hasDerivAt_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Value of `deriv (perCapitaOutput logProd) k` for `k > 0`. -/
theorem deriv_perCapitaOutput_logProd {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput logProd) k = 1 / (1 + k) :=
  (hasDerivAt_perCapitaOutput_logProd hk).deriv

/-- Marginal product of `logProd` converges to `1` as `k → 0⁺`. -/
theorem tendsto_deriv_perCapitaOutput_logProd_zero :
    Tendsto (deriv (perCapitaOutput logProd)) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun k : ℝ ↦ 1 / (1 + k)) (𝓝[>] 0) (𝓝 (1 / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add continuousWithinAt_id) (by norm_num)
  rw [add_zero, div_one] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun k hk ↦
    (deriv_perCapitaOutput_logProd hk).symm)

/-- Marginal product of `logProd` vanishes as `k → +∞`. -/
theorem tendsto_deriv_perCapitaOutput_logProd_atTop :
    Tendsto (deriv (perCapitaOutput logProd)) atTop (𝓝 0) := by
  refine (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [deriv_perCapitaOutput_logProd hk]

/-- `logProd` does not satisfy the `0⁺` Inada condition since `lim_{k → 0⁺} f'(k) = 1 < +∞`. -/
theorem not_hasInadaConditions_logProd : ¬ HasInadaConditions logProd := by
  rintro ⟨h0, _⟩
  have hev1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), deriv (perCapitaOutput logProd) k < 1 := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [deriv_perCapitaOutput_logProd hk]
    exact (div_lt_one (by linarith [mem_Ioi.mp hk])).mpr (by linarith [mem_Ioi.mp hk])
  obtain ⟨k, hk1, hk2⟩ := (hev1.and (tendsto_atTop.mp h0 2)).exists
  linarith

private theorem logProd_inv_spec :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 < (1 - y) / y) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, deriv (perCapitaOutput logProd) ((1 - y) / y) = y) :=
  ⟨fun _ hy ↦ div_pos (sub_pos.mpr hy.2) hy.1, fun y hy ↦ by
    rw [deriv_perCapitaOutput_logProd (div_pos (sub_pos.mpr hy.2) hy.1)]
    field_simp [hy.1.ne']; ring⟩

/-- For any `y ∈ (0, 1)`, there is a unique `k > 0` solving `f'(k) = y` for `logProd`. -/
theorem existsUnique_ramseySteadyState_logProd {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput logProd) k = y :=
  existsUnique_ramseySteadyState_of_inv logProd _ logProd_inv_spec.1 logProd_inv_spec.2 hy0 hy1

/-- Closed-form modified golden-rule steady state `k_{∞, ν} = (1 - (ρ + δ + ν)) / (ρ + δ + ν)`
for `logProd` when `0 < ρ + δ + ν < 1`. -/
theorem ramseySteadyState_logProd_eq {ρ δ ν : ℝ} (h0 : 0 < ρ + δ + ν) (h1 : ρ + δ + ν < 1) :
    ramseySteadyState logProd ρ δ ν = (1 - (ρ + δ + ν)) / (ρ + δ + ν) :=
  ramseySteadyState_eq_of_inv logProd _ logProd_inv_spec.1 logProd_inv_spec.2 h0 h1

/-- Average product `perCapitaOutput logProd k / k` converges to `1` as `k → 0⁺`. -/
theorem tendsto_perCapitaOutput_div_logProd_zero :
    Tendsto (fun k ↦ perCapitaOutput logProd k / k) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  refine hd.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun k hk ↦ ?_)
  dsimp only
  rw [perCapitaOutput_logProd_of_nonneg (mem_Ioi.mp hk).le, zero_add, add_zero, Real.log_one,
    sub_zero, smul_eq_mul, div_eq_inv_mul]

/-- Average product `perCapitaOutput logProd k / k` converges to `0` as `k → +∞`. -/
theorem tendsto_perCapitaOutput_div_logProd_atTop :
    Tendsto (fun k ↦ perCapitaOutput logProd k / k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ ↦ Real.log (1 + k) / (1 + k)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have hm := h1.mul (tendsto_inv_atTop_zero.add_const (1 : ℝ))
  rw [zero_add, zero_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [perCapitaOutput_logProd_of_nonneg hk.le]
  have h1k : (1 : ℝ) + k ≠ 0 := by linarith
  field_simp [hk.ne', h1k]

/-- For any effective depreciation rate `0 < m < 1`, there is a unique Solow–Swan steady state
`k > 0` solving `perCapitaOutput logProd k / k = m`. -/
theorem existsUnique_solowSteadyState_logProd {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! k : ℝ, 0 < k ∧ perCapitaOutput logProd k / k = m :=
  existsUnique_solowSteadyState_of_div_limits logProd
    tendsto_perCapitaOutput_div_logProd_zero tendsto_perCapitaOutput_div_logProd_atTop hm0 hm1

/-- Explicit formula `avgMinusMarg logProd k = Real.log (1 + k) / k - 1 / (1 + k)` for `k > 0`. -/
theorem avgMinusMarg_logProd {k : ℝ} (hk : 0 < k) :
    avgMinusMarg logProd k = Real.log (1 + k) / k - 1 / (1 + k) := by
  rw [avgMinusMarg_apply, perCapitaOutput_logProd_of_nonneg hk.le,
    deriv_perCapitaOutput_logProd hk]

/-- Derivative of `avgMinusMarg logProd` for `k > 0`:
`h'(k) = (k / (1 + k) - Real.log (1 + k)) / k ^ 2 + 1 / (1 + k) ^ 2`. -/
theorem hasDerivAt_avgMinusMarg_logProd {k : ℝ} (hk : 0 < k) :
    HasDerivAt (avgMinusMarg logProd)
      ((k / (1 + k) - Real.log (1 + k)) / k ^ 2 + 1 / (1 + k) ^ 2) k := by
  have h1k : (1 : ℝ) + k ≠ 0 := by linarith
  have hid := hasDerivAt_id k
  have h1 := ((hid.const_add 1).log h1k).div hid hk.ne'
  have h2 := (hid.const_add 1).inv h1k
  have hloc : avgMinusMarg logProd =ᶠ[𝓝 k] fun x : ℝ ↦ Real.log (1 + x) / x - (1 + x)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hk] with x hx; rw [avgMinusMarg_logProd hx, one_div]
  refine ((h1.sub h2).congr_of_eventuallyEq hloc).congr_deriv ?_
  simp only [id_eq]; ring

private def logPhi (k : ℝ) : ℝ := (2 * k ^ 2 + k) / (1 + k) ^ 2 - Real.log (1 + k)

private theorem deriv_avgMinusMarg_logProd_eq {k : ℝ} (hk : 0 < k) :
    deriv (avgMinusMarg logProd) k = (1 / k ^ 2) * logPhi k := by
  rw [(hasDerivAt_avgMinusMarg_logProd hk).deriv, logPhi]
  have h1k : 1 + k ≠ 0 := by linarith
  field_simp [hk.ne', h1k]; ring

private theorem hasDerivAt_logPhi {k : ℝ} (hk : -1 < k) :
    HasDerivAt logPhi (k * (1 - k) / (1 + k) ^ 3) k := by
  have h1k : 1 + k ≠ 0 := by linarith
  have hid := hasDerivAt_id k
  have hnum := ((hasDerivAt_pow 2 k).const_mul 2).fun_add hid
  have hden := (hid.const_add 1).fun_pow 2
  refine ((hnum.fun_div hden (pow_ne_zero 2 h1k)).fun_sub
    ((hid.const_add 1).log h1k)).congr_deriv ?_
  simp only [id_eq]; field_simp [h1k]; ring

/-- Canonical critical point `k*_{\log}` of `avgMinusMarg logProd`. -/
@[expose] def logCriticalPoint : ℝ :=
  Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg logProd) kStar = 0)

/-- Definitional equation for `logCriticalPoint`. -/
theorem logCriticalPoint_def :
    logCriticalPoint =
      Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg logProd) kStar = 0) := rfl

private theorem logProd_unimodal_aux :
    (∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg logProd) kStar = 0) ∧
      (216 / 100 < logCriticalPoint ∧ logCriticalPoint < 217 / 100) ∧
      StrictMonoOn (avgMinusMarg logProd) (Ioc 0 logCriticalPoint) ∧
      StrictAntiOn (avgMinusMarg logProd) (Ici logCriticalPoint) := by
  refine unimodal_avgMinusMarg_of_factor logProd logPhi logPhi (fun k ↦ 1 / k ^ 2)
    (by norm_num) (by norm_num) (fun _ hk ↦ deriv_avgMinusMarg_logProd_eq hk)
    (fun _ hk ↦ one_div_pos.mpr (sq_pos_of_pos hk)) (fun _ h ↦ h) (fun _ ↦ Iff.rfl)
    (fun _ ↦ Iff.rfl)
    (fun _ hx ↦ (hasDerivAt_logPhi (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun _ hx ↦ (hasDerivAt_logPhi (by linarith [hx.1])).continuousAt.continuousWithinAt)
      fun _ hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_logPhi (by linarith [hx.1])).deriv]
        exact div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (pow_pos (by linarith [hx.1]) 3))
    (by simp [logPhi])
    (strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
      (fun _ hx ↦ (hasDerivAt_logPhi (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      fun _ hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_logPhi (by linarith [mem_Ioi.mp hx])).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [mem_Ioi.mp hx])
          (sub_neg.mpr (mem_Ioi.mp hx))) (pow_pos (by linarith [mem_Ioi.mp hx]) 3)) ?_ ?_
  · have hub := Real.log_div_le_sum_range_add (x := 27 / 52) (by norm_num) (by norm_num) 8
    rw [show (1 + (27 / 52 : ℝ)) / (1 - 27 / 52) = 1 + 216 / 100 by norm_num] at hub
    rw [logPhi]
    linarith [show 2 * ((∑ i ∈ Finset.range 8, (27 / 52 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
        (27 / 52 : ℝ) ^ (2 * 8 + 1) / (1 - (27 / 52 : ℝ) ^ 2)) <
        (2 * (216 / 100 : ℝ) ^ 2 + 216 / 100) / (1 + 216 / 100 : ℝ) ^ 2 by
      norm_num [Finset.sum_range_succ]]
  · have hlb := Real.sum_range_le_log_div (x := 217 / 417) (by norm_num) (by norm_num) 6
    rw [show (1 + (217 / 417 : ℝ)) / (1 - 217 / 417) = 1 + 217 / 100 by norm_num] at hlb
    rw [logPhi]
    linarith [show (2 * (217 / 100 : ℝ) ^ 2 + 217 / 100) / (1 + 217 / 100 : ℝ) ^ 2 <
        2 * ∑ i ∈ Finset.range 6, (217 / 417 : ℝ) ^ (2 * i + 1) / (2 * i + 1) by
      norm_num [Finset.sum_range_succ]]

/-- Unique critical point `k* > 0` of `avgMinusMarg logProd` (`h'(k*) = 0`). -/
theorem existsUnique_logProd_criticalPoint :
    ∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg logProd) kStar = 0 :=
  logProd_unimodal_aux.1

/-- Specification of `logCriticalPoint`: `0 < logCriticalPoint` and
`deriv (avgMinusMarg logProd) logCriticalPoint = 0`. -/
theorem logCriticalPoint_spec :
    0 < logCriticalPoint ∧ deriv (avgMinusMarg logProd) logCriticalPoint = 0 :=
  Classical.epsilon_spec existsUnique_logProd_criticalPoint.exists

/-- Strict bracketing `2.16 < logCriticalPoint ∧ logCriticalPoint < 2.17`. -/
theorem logCriticalPoint_bounds :
    216 / 100 < logCriticalPoint ∧ logCriticalPoint < 217 / 100 :=
  logProd_unimodal_aux.2.1

/-- `avgMinusMarg logProd` is strictly increasing on `(0, logCriticalPoint]`. -/
theorem strictMonoOn_avgMinusMarg_logProd :
    StrictMonoOn (avgMinusMarg logProd) (Ioc 0 logCriticalPoint) :=
  logProd_unimodal_aux.2.2.1

/-- `avgMinusMarg logProd` is strictly decreasing on `[logCriticalPoint, ∞)`. -/
theorem strictAntiOn_avgMinusMarg_logProd :
    StrictAntiOn (avgMinusMarg logProd) (Ici logCriticalPoint) :=
  logProd_unimodal_aux.2.2.2

/-- For `logProd`, when `k_{∞, -r} ≤ logCriticalPoint`, `avgMinusMarg` increases from `k_{∞, 0}`
to `k_{∞, -r}` (`D_x > 0`). -/
theorem logProd_dx_pos_of_le (R : RamseyParams) (A : AlleeParams)
    (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : ramseySteadyState logProd R.ρ R.δ (-A.r) ≤ logCriticalPoint) :
    avgMinusMarg logProd (ramseySteadyState logProd R.ρ R.δ 0) <
      avgMinusMarg logProd (ramseySteadyState logProd R.ρ R.δ (-A.r)) :=
  dx_pos_of_strictMonoOn (fun _ hy ↦ existsUnique_ramseySteadyState_logProd hy.1 hy.2)
    strictMonoOn_avgMinusMarg_logProd R A h_low h_high hle

/-- For `logProd`, when `logCriticalPoint ≤ k_{∞, 0}`, `avgMinusMarg` decreases from `k_{∞, 0}`
to `k_{∞, -r}` (`D_x < 0`). -/
theorem logProd_dx_neg_of_le (R : RamseyParams) (A : AlleeParams)
    (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : logCriticalPoint ≤ ramseySteadyState logProd R.ρ R.δ 0) :
    avgMinusMarg logProd (ramseySteadyState logProd R.ρ R.δ (-A.r)) <
      avgMinusMarg logProd (ramseySteadyState logProd R.ρ R.δ 0) :=
  dx_neg_of_strictAntiOn (fun _ hy ↦ existsUnique_ramseySteadyState_logProd hy.1 hy.2)
    strictAntiOn_avgMinusMarg_logProd R A h_low h_high hle

/-- Logarithmic production high-rate regime (`δ = 0.75, ρ = 0.2, r = 0.25`):
`k_{∞, 0} = 1 / 19 < k_{∞, -r} = 3 / 7 < 2.16 < logCriticalPoint`, hence `D_x > 0`. -/
theorem logProd_highRate_dx_pos (σ N M : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hNM : N < M) :
    let R : RamseyParams := ⟨2 / 10, 75 / 100, σ, by norm_num, by norm_num, hσ⟩
    let A : AlleeParams := ⟨25 / 100, N, M, by norm_num, hN, hNM⟩
    ramseySteadyState logProd R.ρ R.δ 0 = 1 / 19 ∧
      ramseySteadyState logProd R.ρ R.δ (-A.r) = 3 / 7 ∧
      0 < ramseySteadyConsumption logProd R (-A.r) / ramseySteadyState logProd R.ρ R.δ (-A.r) -
        ramseySteadyConsumption logProd R 0 / ramseySteadyState logProd R.ρ R.δ 0 := by
  intro R A
  have h0 : R.ρ + R.δ + 0 = 19 / 20 := by dsimp [R]; norm_num
  have hr : R.ρ + R.δ + (-A.r) = 7 / 10 := by dsimp [R, A]; norm_num
  have hk0 : ramseySteadyState logProd R.ρ R.δ 0 = 1 / 19 := by
    rw [ramseySteadyState_logProd_eq (by rw [h0]; norm_num) (by rw [h0]; norm_num), h0]; norm_num
  have hkr : ramseySteadyState logProd R.ρ R.δ (-A.r) = 3 / 7 := by
    rw [ramseySteadyState_logProd_eq (by rw [hr]; norm_num) (by rw [hr]; norm_num), hr]; norm_num
  refine ⟨hk0, hkr, ?_⟩
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub logProd R A
    (existsUnique_ramseySteadyState_logProd (by rw [hr]; norm_num) (by rw [hr]; norm_num)).exists
    (existsUnique_ramseySteadyState_logProd (by rw [h0]; norm_num) (by rw [h0]; norm_num)).exists,
    sub_pos]
  exact logProd_dx_pos_of_le R A (by dsimp [R, A]; norm_num) (by dsimp [R]; norm_num)
    (hkr ▸ le_of_lt (lt_trans (by norm_num) logCriticalPoint_bounds.1))

/-- Logarithmic production low-rate regime (`δ = 0.075, ρ = 0.02, r = 0.025`):
`logCriticalPoint < 2.17 < 181 / 19 = k_{∞, 0} < 93 / 7 = k_{∞, -r}`, hence `D_x < 0`. -/
theorem logProd_lowRate_dx_neg (σ N M : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hNM : N < M) :
    let R : RamseyParams := ⟨2 / 100, 75 / 1000, σ, by norm_num, by norm_num, hσ⟩
    let A : AlleeParams := ⟨25 / 1000, N, M, by norm_num, hN, hNM⟩
    ramseySteadyState logProd R.ρ R.δ 0 = 181 / 19 ∧
      ramseySteadyState logProd R.ρ R.δ (-A.r) = 93 / 7 ∧
      ramseySteadyConsumption logProd R (-A.r) / ramseySteadyState logProd R.ρ R.δ (-A.r) -
        ramseySteadyConsumption logProd R 0 / ramseySteadyState logProd R.ρ R.δ 0 < 0 := by
  intro R A
  have h0 : R.ρ + R.δ + 0 = 19 / 200 := by dsimp [R]; norm_num
  have hr : R.ρ + R.δ + (-A.r) = 7 / 100 := by dsimp [R, A]; norm_num
  have hk0 : ramseySteadyState logProd R.ρ R.δ 0 = 181 / 19 := by
    rw [ramseySteadyState_logProd_eq (by rw [h0]; norm_num) (by rw [h0]; norm_num), h0]; norm_num
  have hkr : ramseySteadyState logProd R.ρ R.δ (-A.r) = 93 / 7 := by
    rw [ramseySteadyState_logProd_eq (by rw [hr]; norm_num) (by rw [hr]; norm_num), hr]; norm_num
  refine ⟨hk0, hkr, ?_⟩
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub logProd R A
    (existsUnique_ramseySteadyState_logProd (by rw [hr]; norm_num) (by rw [hr]; norm_num)).exists
    (existsUnique_ramseySteadyState_logProd (by rw [h0]; norm_num) (by rw [h0]; norm_num)).exists,
    sub_neg]
  exact logProd_dx_neg_of_le R A (by dsimp [R, A]; norm_num) (by dsimp [R]; norm_num)
    (hk0 ▸ le_of_lt (lt_trans logCriticalPoint_bounds.2 (by norm_num)))

/-! ## Example 3: CARA Production `f(k) = 1 - Real.exp (-k)` -/

/-- Constant absolute risk-aversion (CARA) production function
`F(K, L) = L * (1 - Real.exp (-max K 0 / L))` for `L > 0` and `0` otherwise. -/
def caraProd : NeoclassicalProduction :=
  mkSublinearProd (fun k ↦ 1 - Real.exp (-k)) (fun k ↦ Real.exp (-k)) (fun k ↦ -Real.exp (-k))
    (continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn
    (by simp)
    (fun k _ ↦ ((hasDerivAt_const k (1 : ℝ)).fun_sub (hasDerivAt_id k).neg.exp).congr_deriv
      (by simp))
    (fun k _ ↦ Real.exp_pos (-k))
    (fun k _ ↦ (hasDerivAt_id k).neg.exp.congr_deriv (by simp))
    (fun k _ ↦ neg_neg_of_pos (Real.exp_pos (-k)))

/-- Per-capita output of `caraProd` for `k ≥ 0`: `f(k) = 1 - Real.exp (-k)`. -/
theorem perCapitaOutput_caraProd_of_nonneg {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput caraProd k = 1 - Real.exp (-k) :=
  perCapitaOutput_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Pointwise derivative of `perCapitaOutput caraProd` for `k > 0`: `f'(k) = Real.exp (-k)`. -/
theorem hasDerivAt_perCapitaOutput_caraProd {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput caraProd) (Real.exp (-k)) k :=
  hasDerivAt_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Value of `deriv (perCapitaOutput caraProd) k` for `k > 0`. -/
theorem deriv_perCapitaOutput_caraProd {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput caraProd) k = Real.exp (-k) :=
  (hasDerivAt_perCapitaOutput_caraProd hk).deriv

/-- Marginal product of `caraProd` converges to `1` as `k → 0⁺`. -/
theorem tendsto_deriv_perCapitaOutput_caraProd_zero :
    Tendsto (deriv (perCapitaOutput caraProd)) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun k : ℝ ↦ Real.exp (-k)) (𝓝[>] 0) (𝓝 (Real.exp (-0))) :=
    (continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt
  rw [neg_zero, Real.exp_zero] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun k hk ↦
    (deriv_perCapitaOutput_caraProd hk).symm)

/-- Marginal product of `caraProd` vanishes as `k → +∞`. -/
theorem tendsto_deriv_perCapitaOutput_caraProd_atTop :
    Tendsto (deriv (perCapitaOutput caraProd)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (deriv_perCapitaOutput_caraProd hk).symm

/-- `caraProd` does not satisfy the `0⁺` Inada condition since `lim_{k → 0⁺} f'(k) = 1 < +∞`. -/
theorem not_hasInadaConditions_caraProd : ¬ HasInadaConditions caraProd := by
  rintro ⟨h0, _⟩
  have hev1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), deriv (perCapitaOutput caraProd) k < 1 := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [deriv_perCapitaOutput_caraProd hk, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mem_Ioi.mp hk)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and (tendsto_atTop.mp h0 2)).exists
  linarith

private theorem caraProd_inv_spec :
    (∀ y ∈ Ioo (0 : ℝ) 1, 0 < -Real.log y) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, deriv (perCapitaOutput caraProd) (-Real.log y) = y) :=
  ⟨fun _ hy ↦ neg_pos.mpr (Real.log_neg hy.1 hy.2), fun y hy ↦ by
    rw [deriv_perCapitaOutput_caraProd (neg_pos.mpr (Real.log_neg hy.1 hy.2)),
      neg_neg, Real.exp_log hy.1]⟩

/-- For any `y ∈ (0, 1)`, there is a unique `k > 0` solving `f'(k) = y` for `caraProd`. -/
theorem existsUnique_ramseySteadyState_caraProd {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput caraProd) k = y :=
  existsUnique_ramseySteadyState_of_inv caraProd _ caraProd_inv_spec.1 caraProd_inv_spec.2 hy0 hy1

/-- Closed-form modified golden-rule steady state `k_{∞, ν} = -Real.log (ρ + δ + ν)`
for `caraProd` when `0 < ρ + δ + ν < 1`. -/
theorem ramseySteadyState_caraProd_eq {ρ δ ν : ℝ} (h0 : 0 < ρ + δ + ν) (h1 : ρ + δ + ν < 1) :
    ramseySteadyState caraProd ρ δ ν = -Real.log (ρ + δ + ν) :=
  ramseySteadyState_eq_of_inv caraProd _ caraProd_inv_spec.1 caraProd_inv_spec.2 h0 h1

/-- Average product `perCapitaOutput caraProd k / k` converges to `1` as `k → 0⁺`. -/
theorem tendsto_perCapitaOutput_div_caraProd_zero :
    Tendsto (fun k ↦ perCapitaOutput caraProd k / k) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ)).neg.exp).congr_deriv
      (by simp)
  refine hd.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun k hk ↦ ?_)
  dsimp only
  rw [perCapitaOutput_caraProd_of_nonneg (mem_Ioi.mp hk).le, zero_add, neg_zero, Real.exp_zero,
    sub_self, sub_zero, smul_eq_mul, div_eq_inv_mul]

/-- Average product `perCapitaOutput caraProd k / k` converges to `0` as `k → +∞`. -/
theorem tendsto_perCapitaOutput_div_caraProd_atTop :
    Tendsto (fun k ↦ perCapitaOutput caraProd k / k) atTop (𝓝 0) := by
  have hm := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).div_atTop tendsto_id
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  dsimp only [id_eq]
  rw [perCapitaOutput_caraProd_of_nonneg hk.le]

/-- For any effective depreciation rate `0 < m < 1`, there is a unique Solow–Swan steady state
`k > 0` solving `perCapitaOutput caraProd k / k = m`. -/
theorem existsUnique_solowSteadyState_caraProd {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! k : ℝ, 0 < k ∧ perCapitaOutput caraProd k / k = m :=
  existsUnique_solowSteadyState_of_div_limits caraProd
    tendsto_perCapitaOutput_div_caraProd_zero tendsto_perCapitaOutput_div_caraProd_atTop hm0 hm1

/-- Explicit formula `avgMinusMarg caraProd k = (1 - Real.exp (-k)) / k - Real.exp (-k)`
for `k > 0`. -/
theorem avgMinusMarg_caraProd {k : ℝ} (hk : 0 < k) :
    avgMinusMarg caraProd k = (1 - Real.exp (-k)) / k - Real.exp (-k) := by
  rw [avgMinusMarg_apply, perCapitaOutput_caraProd_of_nonneg hk.le,
    deriv_perCapitaOutput_caraProd hk]

/-- Derivative of `avgMinusMarg caraProd` for `k > 0`:
`h'(k) = (k * Real.exp (-k) - (1 - Real.exp (-k))) / k ^ 2 + Real.exp (-k)`. -/
theorem hasDerivAt_avgMinusMarg_caraProd {k : ℝ} (hk : 0 < k) :
    HasDerivAt (avgMinusMarg caraProd)
      ((k * Real.exp (-k) - (1 - Real.exp (-k))) / k ^ 2 + Real.exp (-k)) k := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) / x)
      (((0 - Real.exp (-k) * -1) * k - (1 - Real.exp (-k)) * 1) / k ^ 2) k :=
    ((hasDerivAt_const k (1 : ℝ)).fun_sub (hasDerivAt_id k).neg.exp).div (hasDerivAt_id k) hk.ne'
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-k) * -1) k :=
    (hasDerivAt_id k).neg.exp
  have hloc : avgMinusMarg caraProd =ᶠ[𝓝 k]
      fun x : ℝ ↦ (1 - Real.exp (-x)) / x - Real.exp (-x) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx; exact avgMinusMarg_caraProd hx
  refine ((h1.sub h2).congr_of_eventuallyEq hloc).congr_deriv ?_
  ring

private def caraEta (k : ℝ) : ℝ := Real.log (k ^ 2 + k + 1) - k

private theorem poly_pos_cara (k : ℝ) : 0 < k ^ 2 + k + 1 := by nlinarith [sq_nonneg (k + 1 / 2)]

private theorem deriv_avgMinusMarg_caraProd_eq {k : ℝ} (hk : 0 < k) :
    deriv (avgMinusMarg caraProd) k =
      (Real.exp (-k) / k ^ 2) * (k ^ 2 + k + 1 - Real.exp k) := by
  rw [(hasDerivAt_avgMinusMarg_caraProd hk).deriv, mul_sub,
    show (Real.exp (-k) / k ^ 2) * Real.exp k = (Real.exp (-k) * Real.exp k) / k ^ 2 by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hk.ne']; ring

private theorem hasDerivAt_caraEta (k : ℝ) :
    HasDerivAt caraEta (k * (1 - k) / (k ^ 2 + k + 1)) k := by
  have hp : 0 < (1 : ℝ) + k + k ^ 2 := by nlinarith [sq_nonneg (k + 1 / 2)]
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 k := hasDerivAt_id k
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2) (1 + 2 * k) k :=
    (((hasDerivAt_const k (1 : ℝ)).fun_add hid).fun_add (hasDerivAt_pow 2 k)).congr_deriv (by ring)
  have heq_fn : (fun x : ℝ ↦ 1 + x + x ^ 2) = fun x : ℝ ↦ x ^ 2 + x + 1 := by ext x; ring
  refine (((heq_fn ▸ hd1).log (by linarith)).fun_sub hid).congr_deriv ?_
  have hinv : (1 + k + k ^ 2) * (1 + k + k ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  rw [div_eq_mul_inv, show k ^ 2 + k + 1 = 1 + k + k ^ 2 by ring]
  linear_combination hinv

/-- Canonical critical point `k*_{\mathrm{CARA}}` of `avgMinusMarg caraProd`. -/
@[expose] def caraCriticalPoint : ℝ :=
  Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg caraProd) kStar = 0)

/-- Definitional equation for `caraCriticalPoint`. -/
theorem caraCriticalPoint_def :
    caraCriticalPoint =
      Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg caraProd) kStar = 0) := rfl

private theorem caraProd_unimodal_aux :
    (∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg caraProd) kStar = 0) ∧
      (179 / 100 < caraCriticalPoint ∧ caraCriticalPoint < 9 / 5) ∧
      StrictMonoOn (avgMinusMarg caraProd) (Ioc 0 caraCriticalPoint) ∧
      StrictAntiOn (avgMinusMarg caraProd) (Ici caraCriticalPoint) := by
  refine unimodal_avgMinusMarg_of_factor caraProd caraEta (fun k ↦ k ^ 2 + k + 1 - Real.exp k)
    (fun k ↦ Real.exp (-k) / k ^ 2) (by norm_num) (by norm_num)
    (fun _ hk ↦ deriv_avgMinusMarg_caraProd_eq hk)
    (fun _ hk ↦ div_pos (Real.exp_pos _) (sq_pos_of_pos hk))
    (fun k h ↦ by rw [caraEta, sub_eq_zero, sub_eq_zero.mp h, Real.log_exp])
    (fun k ↦ by rw [caraEta, sub_pos, sub_pos, lt_log_iff_exp_lt (poly_pos_cara k)])
    (fun k ↦ by rw [caraEta, sub_neg, sub_neg, log_lt_iff_lt_exp (poly_pos_cara k)])
    (fun x _ ↦ (hasDerivAt_caraEta x).continuousAt.continuousWithinAt)
    (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun x _ ↦ (hasDerivAt_caraEta x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_caraEta x).deriv]
        exact div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (poly_pos_cara x))
    (by simp [caraEta])
    (strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
      (fun x _ ↦ (hasDerivAt_caraEta x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_caraEta x).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [mem_Ioi.mp hx])
          (sub_neg.mpr (mem_Ioi.mp hx))) (poly_pos_cara x)) ?_ ?_
  · have hlb := Real.sum_range_le_log_div (x := 49941 / 69941) (by norm_num) (by norm_num) 11
    rw [show (1 + (49941 / 69941 : ℝ)) / (1 - 49941 / 69941) =
      (179 / 100 : ℝ) ^ 2 + 179 / 100 + 1 by norm_num] at hlb
    rw [caraEta]
    linarith [show (179 / 100 : ℝ) <
        2 * ∑ i ∈ Finset.range 11, (49941 / 69941 : ℝ) ^ (2 * i + 1) / (2 * i + 1) by
      norm_num [Finset.sum_range_succ]]
  · have hub := Real.log_div_le_sum_range_add (x := 63 / 88) (by norm_num) (by norm_num) 14
    rw [show (1 + (63 / 88 : ℝ)) / (1 - 63 / 88) =
      (9 / 5 : ℝ) ^ 2 + 9 / 5 + 1 by norm_num] at hub
    rw [caraEta]
    linarith [show 2 * ((∑ i ∈ Finset.range 14, (63 / 88 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
        (63 / 88 : ℝ) ^ (2 * 14 + 1) / (1 - (63 / 88 : ℝ) ^ 2)) < (9 / 5 : ℝ) by
      norm_num [Finset.sum_range_succ]]

/-- Unique critical point `k* > 0` of `avgMinusMarg caraProd` (`h'(k*) = 0`). -/
theorem existsUnique_caraProd_criticalPoint :
    ∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg caraProd) kStar = 0 :=
  caraProd_unimodal_aux.1

/-- Specification of `caraCriticalPoint`: `0 < caraCriticalPoint` and
`deriv (avgMinusMarg caraProd) caraCriticalPoint = 0`. -/
theorem caraCriticalPoint_spec :
    0 < caraCriticalPoint ∧ deriv (avgMinusMarg caraProd) caraCriticalPoint = 0 :=
  Classical.epsilon_spec existsUnique_caraProd_criticalPoint.exists

/-- Strict bracketing `1.79 < caraCriticalPoint ∧ caraCriticalPoint < 1.80`. -/
theorem caraCriticalPoint_bounds :
    179 / 100 < caraCriticalPoint ∧ caraCriticalPoint < 9 / 5 :=
  caraProd_unimodal_aux.2.1

/-- `avgMinusMarg caraProd` is strictly increasing on `(0, caraCriticalPoint]`. -/
theorem strictMonoOn_avgMinusMarg_caraProd :
    StrictMonoOn (avgMinusMarg caraProd) (Ioc 0 caraCriticalPoint) :=
  caraProd_unimodal_aux.2.2.1

/-- `avgMinusMarg caraProd` is strictly decreasing on `[caraCriticalPoint, ∞)`. -/
theorem strictAntiOn_avgMinusMarg_caraProd :
    StrictAntiOn (avgMinusMarg caraProd) (Ici caraCriticalPoint) :=
  caraProd_unimodal_aux.2.2.2

/-- For `caraProd`, when `k_{∞, -r} ≤ caraCriticalPoint`, `avgMinusMarg` increases from `k_{∞, 0}`
to `k_{∞, -r}` (`D_x > 0`). -/
theorem caraProd_dx_pos_of_le (R : RamseyParams) (A : AlleeParams)
    (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : ramseySteadyState caraProd R.ρ R.δ (-A.r) ≤ caraCriticalPoint) :
    avgMinusMarg caraProd (ramseySteadyState caraProd R.ρ R.δ 0) <
      avgMinusMarg caraProd (ramseySteadyState caraProd R.ρ R.δ (-A.r)) :=
  dx_pos_of_strictMonoOn (fun _ hy ↦ existsUnique_ramseySteadyState_caraProd hy.1 hy.2)
    strictMonoOn_avgMinusMarg_caraProd R A h_low h_high hle

/-- For `caraProd`, when `caraCriticalPoint ≤ k_{∞, 0}`, `avgMinusMarg` decreases from `k_{∞, 0}`
to `k_{∞, -r}` (`D_x < 0`). -/
theorem caraProd_dx_neg_of_le (R : RamseyParams) (A : AlleeParams)
    (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : caraCriticalPoint ≤ ramseySteadyState caraProd R.ρ R.δ 0) :
    avgMinusMarg caraProd (ramseySteadyState caraProd R.ρ R.δ (-A.r)) <
      avgMinusMarg caraProd (ramseySteadyState caraProd R.ρ R.δ 0) :=
  dx_neg_of_strictAntiOn (fun _ hy ↦ existsUnique_ramseySteadyState_caraProd hy.1 hy.2)
    strictAntiOn_avgMinusMarg_caraProd R A h_low h_high hle

/-- CARA production high-rate regime (`δ = 0.75, ρ = 0.2, r = 0.25`):
`0 < k_{∞, 0} < k_{∞, -r} < 1.79 < caraCriticalPoint`, hence `D_x > 0`. -/
theorem caraProd_highRate_dx_pos (σ N M : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hNM : N < M) :
    let R : RamseyParams := ⟨2 / 10, 75 / 100, σ, by norm_num, by norm_num, hσ⟩
    let A : AlleeParams := ⟨25 / 100, N, M, by norm_num, hN, hNM⟩
    0 < ramseySteadyState caraProd R.ρ R.δ 0 ∧
      ramseySteadyState caraProd R.ρ R.δ 0 < ramseySteadyState caraProd R.ρ R.δ (-A.r) ∧
      ramseySteadyState caraProd R.ρ R.δ (-A.r) < 179 / 100 ∧
      0 < ramseySteadyConsumption caraProd R (-A.r) / ramseySteadyState caraProd R.ρ R.δ (-A.r) -
        ramseySteadyConsumption caraProd R 0 / ramseySteadyState caraProd R.ρ R.δ 0 := by
  intro R A
  have h0 : R.ρ + R.δ + 0 = 19 / 20 := by dsimp [R]; norm_num
  have hr : R.ρ + R.δ + (-A.r) = 7 / 10 := by dsimp [R, A]; norm_num
  have hkr : ramseySteadyState caraProd R.ρ R.δ (-A.r) = -Real.log (7 / 10) := by
    rw [ramseySteadyState_caraProd_eq (by rw [hr]; norm_num) (by rw [hr]; norm_num), hr]
  have hkr_ub : ramseySteadyState caraProd R.ρ R.δ (-A.r) < 179 / 100 := by
    rw [hkr, ← Real.log_inv (7 / 10)]
    linarith [Real.log_le_sub_one_of_pos (x := (7 / 10 : ℝ)⁻¹) (by norm_num)]
  have hex1 := (existsUnique_ramseySteadyState_caraProd (y := R.ρ + R.δ + (-A.r))
    (by rw [hr]; norm_num) (by rw [hr]; norm_num)).exists
  have hex2 := (existsUnique_ramseySteadyState_caraProd (y := R.ρ + R.δ + 0)
    (by rw [h0]; norm_num) (by rw [h0]; norm_num)).exists
  refine ⟨(ramseySteadyState_spec_of_exists caraProd hex2).1,
    ramseySteadyState_lt_of_lt caraProd hex1 hex2 (neg_lt_zero.mpr A.r_pos), hkr_ub, ?_⟩
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub caraProd R A hex1 hex2, sub_pos]
  exact caraProd_dx_pos_of_le R A (by dsimp [R, A]; norm_num) (by dsimp [R]; norm_num)
    (le_of_lt (hkr_ub.trans caraCriticalPoint_bounds.1))

/-- CARA production low-rate regime (`δ = 0.075, ρ = 0.02, r = 0.025`):
`caraCriticalPoint < 1.80 < k_{∞, 0} < k_{∞, -r}`, hence `D_x < 0`. -/
theorem caraProd_lowRate_dx_neg (σ N M : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hNM : N < M) :
    let R : RamseyParams := ⟨2 / 100, 75 / 1000, σ, by norm_num, by norm_num, hσ⟩
    let A : AlleeParams := ⟨25 / 1000, N, M, by norm_num, hN, hNM⟩
    9 / 5 < ramseySteadyState caraProd R.ρ R.δ 0 ∧
      ramseySteadyState caraProd R.ρ R.δ 0 < ramseySteadyState caraProd R.ρ R.δ (-A.r) ∧
      ramseySteadyConsumption caraProd R (-A.r) / ramseySteadyState caraProd R.ρ R.δ (-A.r) -
        ramseySteadyConsumption caraProd R 0 / ramseySteadyState caraProd R.ρ R.δ 0 < 0 := by
  intro R A
  have h0 : R.ρ + R.δ + 0 = 19 / 200 := by dsimp [R]; norm_num
  have hr : R.ρ + R.δ + (-A.r) = 7 / 100 := by dsimp [R, A]; norm_num
  have hk0 : ramseySteadyState caraProd R.ρ R.δ 0 = -Real.log (19 / 200) := by
    rw [ramseySteadyState_caraProd_eq (by rw [h0]; norm_num) (by rw [h0]; norm_num), h0]
  have hk0_lb : 9 / 5 < ramseySteadyState caraProd R.ρ R.δ 0 := by
    rw [hk0, ← Real.log_inv (19 / 200), lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp (9 / 50) ≤ 50 / 41 := by
      rw [show (9 / 50 : ℝ) = -(-9 / 50) by ring, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (-9 / 50 : ℝ)])
    have h2 : Real.exp (9 / 5) ≤ (50 / 41 : ℝ) ^ 10 := by
      rw [show Real.exp (9 / 5) = Real.exp (9 / 50) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h1 10
    linarith [show (50 / 41 : ℝ) ^ 10 < (19 / 200 : ℝ)⁻¹ by norm_num]
  have hex1 := (existsUnique_ramseySteadyState_caraProd (y := R.ρ + R.δ + (-A.r))
    (by rw [hr]; norm_num) (by rw [hr]; norm_num)).exists
  have hex2 := (existsUnique_ramseySteadyState_caraProd (y := R.ρ + R.δ + 0)
    (by rw [h0]; norm_num) (by rw [h0]; norm_num)).exists
  refine ⟨hk0_lb, ramseySteadyState_lt_of_lt caraProd hex1 hex2 (neg_lt_zero.mpr A.r_pos), ?_⟩
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub caraProd R A hex1 hex2, sub_neg]
  exact caraProd_dx_neg_of_le R A (by dsimp [R, A]; norm_num) (by dsimp [R]; norm_num)
    (le_of_lt (caraCriticalPoint_bounds.2.trans hk0_lb))

end Papers.arxiv_2509_14876

end
