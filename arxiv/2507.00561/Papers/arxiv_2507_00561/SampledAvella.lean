module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Defs_Sampling
public import Papers.arxiv_2507_00561.UnderlyingGame
public import Papers.arxiv_2507_00561.SamplingConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Avella-Medina Operator-Norm Concentration Rates (Lemma 5.5)

This module formalizes the Avella-Medina et al. (2018) operator-norm concentration rates
(`lemma:avella`, `eq:rho(N)`, `eq:rho'(N)`) and asymptotic helper bounds from Section 5 of Neuman
and Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), completely under
standard Lean axioms without `sorry`:

1. `avellaRhoPrime`, `avellaDN_le_four_mul_sqrt`, `avellaRho_le_rpow_quarter`,
   `sqrt_simpleGraph_rate_le_rpow_half`, and convergence of `avellaDN`, `avellaRho`, and
   `avellaRhoPrime` to `0`.
2. **Lemma 5.5 (`lemma:avella`)**: `lemma_avella_weighted_bad_le`, `lemma_avella_weighted`,
   `lemma_avella_simple_fixed`, and `lemma_avella` (with weighted bounds decoupled from `κ`).
3. **Literal-bound counterexample**: `counterexample_literal_lemma_avella_weighted` showing the
   necessity of `2 * K * d_N ≤ 1` for the literal radicand in `eq:rho(N)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal Matrix.Norms.L2Operator Topology unitInterval

/-! ### 1. Asymptotic rates and measurability helpers -/

/-- Combined graphon-to-simple-sample $L^2$ operator-norm error rate
$\rho'(N) = \sqrt{4 \kappa^{-1} \log(2N / \delta) / N} + \rho(N)$ (`eq:rho'(N)`). -/
def avellaRhoPrime (L : ℝ) (K N : ℕ) (κ δ : ℝ) : ℝ :=
  Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) + avellaRho L K N δ

/-- Definitional formula for `avellaRhoPrime`. -/
theorem avellaRhoPrime_def (L : ℝ) (K N : ℕ) (κ δ : ℝ) :
    avellaRhoPrime L K N κ δ =
      Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) + avellaRho L K N δ := by rfl

/-- `avellaRho L K N δ` is nonnegative. -/
theorem avellaRho_nonneg (L : ℝ) (K N : ℕ) (δ : ℝ) : 0 ≤ avellaRho L K N δ := by
  rw [avellaRho_def]; positivity

/-- `avellaRhoPrime L K N κ δ` is nonnegative. -/
theorem avellaRhoPrime_nonneg (L : ℝ) (K N : ℕ) (κ δ : ℝ) : 0 ≤ avellaRhoPrime L K N κ δ := by
  rw [avellaRhoPrime_def]; exact add_nonneg (Real.sqrt_nonneg _) (avellaRho_nonneg L K N δ)

private lemma one_lt_log_div_of_lt_exp_neg_one {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) : 1 < Real.log ((N : ℝ) / δ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hδ0).mpr ?_)
  have h1 := mul_lt_mul_of_pos_left hδ1 (Real.exp_pos 1)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])

/-- Explicit upper bound `avellaDN N δ ≤ 4 * √(log(N / δ) / N)` for all `N ≥ 1` and
`0 < δ < exp (-1)`. -/
theorem avellaDN_le_four_mul_sqrt {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    avellaDN N δ ≤ 4 * Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one hδ0 hδ1
  have h1 : (N : ℝ)⁻¹ ≤ Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ)) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), inv_pow, inv_eq_one_div, sq,
      div_le_div_iff₀ (by positivity) hNpos]; nlinarith
  have h2 : Real.sqrt (8 * Real.log ((N : ℝ) / δ) / ((N : ℝ) + 1)) ≤
      Real.sqrt 8 * Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hNpos]; nlinarith
  have hsqrt8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [avellaDN_def]; nlinarith [Real.sqrt_nonneg (Real.log ((N : ℝ) / δ) / (N : ℝ))]

/-- Explicit `O((log(N / δ) / N)^(1/4))` upper bound on `avellaRho L K N δ` whenever
`avellaDN N δ ≤ 1`. -/
theorem avellaRho_le_rpow_quarter {L : ℝ} {K N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hd1 : avellaDN N δ ≤ 1) :
    avellaRho L K N δ ≤
      4 * Real.sqrt (L ^ 2 + (K : ℝ)) * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
  have hd0 : 0 ≤ avellaDN N δ := avellaDN_nonneg N δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one hδ0 hδ1
  have hu0 : 0 ≤ Real.log ((N : ℝ) / δ) / (N : ℝ) := by positivity
  have hinner : (L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ ≤
      (L ^ 2 + (K : ℝ)) * avellaDN N δ := by
    have hsq : (avellaDN N δ) ^ 2 ≤ avellaDN N δ := by nlinarith
    have hK2 : 0 ≤ (K : ℝ) ^ 2 * (avellaDN N δ) ^ 2 := by positivity
    nlinarith [sq_nonneg L]
  have hsqrt_d : Real.sqrt (avellaDN N δ) ≤
      2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
    calc Real.sqrt (avellaDN N δ)
        ≤ Real.sqrt (4 * Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ))) :=
          Real.sqrt_le_sqrt (avellaDN_le_four_mul_sqrt hδ0 hδ1)
      _ = 2 * Real.sqrt (Real.sqrt (Real.log ((N : ℝ) / δ) / (N : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = 2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
          congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0]; norm_num
  rw [avellaRho_def]
  calc 2 * Real.sqrt ((L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ)
      ≤ 2 * Real.sqrt ((L ^ 2 + (K : ℝ)) * avellaDN N δ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by norm_num)
    _ = 2 * Real.sqrt (L ^ 2 + (K : ℝ)) * Real.sqrt (avellaDN N δ) := by
        rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ 2 * Real.sqrt (L ^ 2 + (K : ℝ)) * (2 * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_d (by positivity)
    _ = 4 * Real.sqrt (L ^ 2 + (K : ℝ)) * (Real.log ((N : ℝ) / δ) / (N : ℝ)) ^ (1 / 4 : ℝ) := by
        ring

/-- Explicit `O((log(N / δ) / (κ * N))^(1/2))` upper bound on the simple-graph Bernstein rate. -/
theorem sqrt_simpleGraph_rate_le_rpow_half {N : ℕ} [NeZero N] {κ δ : ℝ}
    (hκ0 : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) ≤
      Real.sqrt 8 * (Real.log ((N : ℝ) / δ) / (κ * (N : ℝ))) ^ (1 / 2 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := one_lt_log_div_of_lt_exp_neg_one hδ0 hδ1
  have hlog2N : Real.log (2 * (N : ℝ) / δ) ≤ 2 * Real.log ((N : ℝ) / δ) := by
    rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos hNpos hδ0).ne']
    linarith [log_two_le_one]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  refine Real.sqrt_le_sqrt ?_
  have hrw : 4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ) =
      4 * Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) := by field_simp [hκ0.ne', hNpos.ne']
  rw [hrw, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hκ0 hNpos]

/-- Logarithmic ratio `log (N / δ) / N` tends to `0` as `N → ∞`. -/
theorem tendsto_log_nat_div_nat :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hlo : (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) = fun x : ℝ ↦ Real.log x / x := by
    ext x; rw [Real.rpow_one]
  exact (by rw [← hlo]; exact (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_mul_of_densityDecay {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ) :
    Tendsto (fun N : ℕ ↦ (κ N * (N : ℝ))⁻¹) atTop (𝓝 0) := by
  rw [densityDecayCondition_iff] at hκ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine squeeze_zero' (Eventually.of_forall fun N ↦
      inv_nonneg.mpr (mul_nonneg (hκ.1 N).1.le (Nat.cast_nonneg N))) ?_
    (by simpa only [mul_zero] using hκ.2.const_mul (Real.log 2)⁻¹)
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log two_pos hN2
  have hden : 0 < κ N * (N : ℝ) := mul_pos (hκ.1 N).1 (by linarith)
  calc (κ N * (N : ℝ))⁻¹
      = (Real.log 2)⁻¹ * (Real.log 2 / (κ N * (N : ℝ))) := by field_simp [hlog2.ne', hden.ne']
    _ ≤ (Real.log 2)⁻¹ * (Real.log (N : ℝ) / (κ N * (N : ℝ))) := by gcongr

/-- Rescaled logarithmic ratio `log (2 N / δ) / (κ N * N)` tends to `0` under
`DensityDecayCondition κ`. -/
theorem tendsto_log_two_div_density {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ)
    {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ) / δ) / (κ N * (N : ℝ))) atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ Real.log (2 * (N : ℝ) / δ) / (κ N * (N : ℝ))) =ᶠ[atTop]
      fun N : ℕ ↦ Real.log (2 / δ) * (κ N * (N : ℝ))⁻¹ + Real.log (N : ℝ) / (κ N * (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [show 2 * (N : ℝ) / δ = (2 / δ) * (N : ℝ) by ring,
      Real.log_mul (div_pos two_pos hδ0).ne' hNpos.ne', add_div, div_eq_mul_inv]
  refine Tendsto.congr' heq.symm ?_
  simpa using (((tendsto_inv_mul_of_densityDecay hκ).const_mul (Real.log (2 / δ))).add
    ((densityDecayCondition_iff κ).mp hκ).2)

/-- Square-root Matrix Bernstein rate tends to `0` under `DensityDecayCondition κ`. -/
theorem tendsto_simple_bernstein_rate {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ)
    {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)))
      atTop (𝓝 0) := by
  have h4 : Tendsto (fun N : ℕ ↦ 4 * (κ N)⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ))
      atTop (𝓝 0) := by
    refine Tendsto.congr' ?_
      (by simpa only [mul_zero] using (tendsto_log_two_div_density hκ hδ0).const_mul (4 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hκ0 : 0 < κ N := ((densityDecayCondition_iff κ).mp hκ).1 N |>.1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    field_simp [hκ0.ne', hNpos.ne']
  simpa only [Real.sqrt_zero] using h4.sqrt

/-- `avellaDN N δ → 0` as `N → ∞` for every `0 < δ < exp (-1)`. -/
theorem tendsto_avellaDN {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    Tendsto (fun N : ℕ ↦ avellaDN N δ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / δ) / (N : ℝ)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ Real.log ((N : ℝ) / δ) / (N : ℝ)) =ᶠ[atTop]
        fun N : ℕ ↦ Real.log δ⁻¹ * (N : ℝ)⁻¹ + Real.log (N : ℝ) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [show (N : ℝ) / δ = δ⁻¹ * (N : ℝ) by ring,
        Real.log_mul (inv_pos.mpr hδ0).ne' hNpos.ne', add_div, div_eq_mul_inv]
    refine Tendsto.congr' heq.symm ?_
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using ((hinv.const_mul (Real.log δ⁻¹)).add tendsto_log_nat_div_nat)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ avellaDN_nonneg N δ) ?_
    (by simpa only [Real.sqrt_zero, mul_zero] using (hlog.sqrt).const_mul (4 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact avellaDN_le_four_mul_sqrt hδ0 hδ1

/-- `avellaRho L K N δ → 0` as `N → ∞` for every `0 < δ < exp (-1)`. -/
theorem tendsto_avellaRho {L : ℝ} {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    Tendsto (fun N : ℕ ↦ avellaRho L K N δ) atTop (𝓝 0) := by
  have hd := tendsto_avellaDN hδ0 hδ1
  have hinner : Tendsto (fun N : ℕ ↦
      (L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul (L ^ 2 - (K : ℝ) ^ 2)).add (hd.const_mul (K : ℝ))
  simpa only [avellaRho_def, Real.sqrt_zero, mul_zero] using (hinner.sqrt).const_mul (2 : ℝ)

/-- `avellaRhoPrime L K N (κ N) δ → 0` as `N → ∞` under `DensityDecayCondition κ`. -/
theorem tendsto_avellaRhoPrime {L : ℝ} {K : ℕ} {κ : ℕ → ℝ} (hκ : DensityDecayCondition κ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    Tendsto (fun N : ℕ ↦ avellaRhoPrime L K N (κ N) δ) atTop (𝓝 0) := by
  simpa only [avellaRhoPrime_def, add_zero] using
    (tendsto_simple_bernstein_rate hκ hδ0).add (tendsto_avellaRho (L := L) (K := K) hδ0 hδ1)

private lemma measurableSet_orderStatistic_dev_bad {N : ℕ} [NeZero N] (δ : ℝ) :
    MeasurableSet {u : Fin N → unitInterval |
      ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} := by
  let V : Fin N → Set unitInterval := fun i ↦
    ⋃ (x : unitInterval) (_ : cellFin N x = i),
      {v : unitInterval | avellaDN N δ < |(x : ℝ) - (v : ℝ)|}
  have hV_open : ∀ i : Fin N, IsOpen (V i) := fun i ↦
    isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
      isOpen_lt continuous_const (continuous_const.sub continuous_subtype_val).abs
  have heq : {u : Fin N → unitInterval | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|} =
      ⋃ i : Fin N, (TauCeti.orderStatistic i) ⁻¹' (V i) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, V]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨cellFin N x, x, rfl, hx⟩, fun ⟨_, x, rfl, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (hV_open i).measurableSet.preimage (TauCeti.measurable_orderStatistic i)

private lemma measurable_sampledWeightedGraph (W : GraphonSpace) (N : ℕ) :
    Measurable (sampledWeightedGraph W (N := N)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_sampledWeightedGraph_entry W i j

private lemma measurable_sampledSimpleGraphMatrix (W : GraphonSpace) {N : ℕ} (κ : ℝ) :
    Measurable (sampledSimpleGraphMatrix W (N := N) κ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun ω : SampleOmega N ↦ sampledSimpleGraphMatrix W κ ω i j) =
      fun ω ↦ if i ≠ j ∧ (ω.2 s(i, j) : ℝ) <
          κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j) then (1 : ℝ) else 0 := by
    ext ω; rw [sampledSimpleGraphMatrix_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ((sampledSimpleGraph_adj W κ ω i j).mp h1)).elim
    · exact (h1 ((sampledSimpleGraph_adj W κ ω i j).mpr h2)).elim
    · rfl
  rw [heq]
  by_cases hij : i = j
  · simp [hij]
  · have hcoin : Measurable (fun ω : SampleOmega N ↦ (ω.2 s(i, j) : ℝ)) :=
      continuous_subtype_val.measurable.comp ((measurable_pi_apply s(i, j)).comp measurable_snd)
    have hval : Measurable (fun ω : SampleOmega N ↦
        κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) := by
      have h : (fun ω : SampleOmega N ↦
          κ * W (orderedSamplePoints ω i) (orderedSamplePoints ω j)) =
          fun ω ↦ κ * sampledWeightedGraph W ω i j := by
        ext ω; rw [sampledWeightedGraph_apply]
      rw [h]; exact measurable_const.mul (measurable_sampledWeightedGraph_entry W i j)
    exact Measurable.ite (by simpa [hij] using measurableSet_lt hcoin hval)
      measurable_const measurable_const

private lemma continuous_opNorm_sub_symmStepKernel (W : GraphonSpace) (N : ℕ) [NeZero N] :
    Continuous (fun G : Matrix (Fin N) (Fin N) ℝ ↦
      ‖graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (G + G.transpose)) (by
        ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring))‖) := by
  have hsym : ∀ G : Matrix (Fin N) (Fin N) ℝ, ((1 / 2 : ℝ) • (G + G.transpose)).IsSymm := fun G ↦ by
    ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring
  let symLM : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun G ↦ (1 / 2 : ℝ) • (G + G.transpose)
      map_add' := fun A B ↦ by ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring
      map_smul' := fun c A ↦ by ext i j; simp [Matrix.transpose_apply]; ring }
  have hcont_sym : Continuous (fun G : Matrix (Fin N) (Fin N) ℝ ↦
      (1 / 2 : ℝ) • (G + G.transpose)) :=
    symLM.continuous_of_finiteDimensional
  refine continuous_iff_continuousAt.mpr fun G₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousAt_iff.mp (hcont_sym.continuousAt (x := G₀)))
    ((N : ℝ) * ε) (mul_pos hNpos hε)
  refine ⟨δ, hδ, fun G hG ↦ ?_⟩
  have hdist := hδ_spec hG
  rw [Real.dist_eq]
  have hrev := abs_norm_sub_norm_le
    (graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (G + G.transpose)) (hsym G)))
    (graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (G₀ + G₀.transpose)) (hsym G₀)))
  have hdiff : graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (G + G.transpose)) (hsym G)) -
      graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (G₀ + G₀.transpose)) (hsym G₀)) =
      graphonOp (stepKernel ((1 / 2 : ℝ) • (G₀ + G₀.transpose) - (1 / 2 : ℝ) • (G + G.transpose))
        ((hsym G₀).sub (hsym G))) := by
    simp_rw [graphonOp_def, stepKernel_def]
    rw [← kernelIntegralCLM_sub, symmKernelOfSymmMatrix_sub (hsym G₀) (hsym G)]
    congr 1; ext x y; simp only [SymmKernel.coe_sub, Pi.sub_apply]; ring
  rw [hdiff, graphonOp_def, stepKernel_def, norm_kernelIntegralCLM_symmKernelOfSymmMatrix,
    norm_sub_rev] at hrev
  rw [dist_eq_norm] at hdist
  exact lt_of_le_of_lt hrev ((inv_mul_lt_iff₀ hNpos).mpr hdist)

private lemma measurable_opNorm_sub_stepKernel (W : GraphonSpace) {N : ℕ} [NeZero N]
    {G : SampleOmega N → Matrix (Fin N) (Fin N) ℝ}
    (hG_meas : Measurable G) (hG_symm : ∀ ω, (G ω).IsSymm) :
    Measurable (fun ω : SampleOmega N ↦
      ‖graphonOp (W.toSymmKernel - stepKernel (G ω) (hG_symm ω))‖) := by
  have hsym : ∀ M : Matrix (Fin N) (Fin N) ℝ, ((1 / 2 : ℝ) • (M + M.transpose)).IsSymm := fun M ↦ by
    ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring
  have heq : (fun ω : SampleOmega N ↦
      ‖graphonOp (W.toSymmKernel - stepKernel (G ω) (hG_symm ω))‖) =
      (fun M : Matrix (Fin N) (Fin N) ℝ ↦
        ‖graphonOp (W.toSymmKernel - stepKernel ((1 / 2 : ℝ) • (M +
          M.transpose)) (hsym M))‖) ∘ G := by
    ext ω; dsimp only [Function.comp_apply]
    have hM : (1 / 2 : ℝ) • (G ω + (G ω).transpose) = G ω := by
      rw [(hG_symm ω).eq]; ext i j; simp; ring
    have hk : stepKernel (G ω) (hG_symm ω) =
        stepKernel ((1 / 2 : ℝ) • (G ω + (G ω).transpose)) (hsym (G ω)) := by
      ext x y
      simp only [stepKernel_def, symmKernelOfSymmMatrix_apply]
      rw [hM]
    rw [hk]
  rw [heq]; exact (continuous_opNorm_sub_symmStepKernel W N).measurable.comp hG_meas

/-- Underlying symmetric kernel of `stepGraphon (sampledWeightedGraph W ω)` equals `stepKernel`. -/
theorem stepGraphon_sampledWeightedGraph_toSymmKernel (W : GraphonSpace) {N : ℕ} [NeZero N]
    (ω : SampleOmega N) :
    (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel =
      stepKernel (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω) := by
  rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, stepKernel_def]

/-- Measurability of the bad event where weighted-sample operator error exceeds `r`. -/
theorem measurableSet_weightedBad (W : GraphonSpace) {N : ℕ} [NeZero N] (r : ℝ) :
    MeasurableSet {ω : SampleOmega N | r <
      ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} := by
  have heq : {ω : SampleOmega N | r < ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} =
      {ω : SampleOmega N | r < ‖graphonOp (W.toSymmKernel -
        stepKernel (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω))‖} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [stepGraphon_sampledWeightedGraph_toSymmKernel]
  rw [heq]
  exact measurableSet_lt measurable_const
    (measurable_opNorm_sub_stepKernel W (measurable_sampledWeightedGraph W N)
      (isSymm_sampledWeightedGraph W))

/-- Measurability of the Matrix Bernstein bad event for rescaled simple graphs. -/
theorem measurableSet_simpleBernsteinBad (W : GraphonSpace) {N : ℕ} (κ r : ℝ) :
    MeasurableSet {ω : SampleOmega N | r <
      (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖} :=
  measurableSet_lt measurable_const (measurable_const.mul (continuous_norm.measurable.comp
    (((measurable_sampledSimpleGraphMatrix W κ).const_smul κ⁻¹).sub
      (measurable_sampledWeightedGraph W N))))

/-! ### 2. Lemma 5.5 (`lemma:avella`, `eq:rho(N)`, `eq:rho'(N)`) -/

/-- Fixed-`N` weighted-graph Avella-Medina bad-event bound (`eq:rho(N)`). -/
theorem lemma_avella_weighted_bad_le (W : GraphonSpace) {L δ : ℝ} {K N : ℕ} [NeZero N]
    (hLip : AssumptionLipschitzGraphon L K W)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1) :
    (sampleMeasure N).real
      {ω | avellaRho L K N δ <
        ‖graphonOp (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} ≤ δ := by
  obtain ⟨P, hP, hW_lip⟩ := (isBlockwiseLipschitzKernel_iff L K _).mp
    ((assumptionLipschitzGraphon_iff L K W).mp hLip)
  rcases (isIntervalPartition_iff K P).mp hP with ⟨hP_ord, hP_disj, hP_union⟩
  let B_ord : Set (Fin N → unitInterval) :=
    {u | ∃ x : unitInterval, avellaDN N δ <
      |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) u : unitInterval) : ℝ)|}
  have hsub : {ω : SampleOmega N | avellaRho L K N δ <
        ‖graphonOp (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} ⊆ Prod.fst ⁻¹' B_ord := by
    intro ω hω; by_contra hnot
    have hv : ∀ x : unitInterval,
        |(x : ℝ) - ((TauCeti.orderStatistic (cellFin N x) ω.1 : unitInterval) : ℝ)| ≤
          avellaDN N δ := fun x ↦ not_lt.mp fun hx ↦ hnot ⟨x, hx⟩
    have hle := norm_kernelIntegralCLM_sub_weightedSample_le W (avellaDN_nonneg N δ) hKd
      P hP_ord hP_union hP_disj hW_lip (fun k ↦ TauCeti.orderStatistic k ω.1) hv
    have hmat : sampledWeightedGraph W ω =
        Matrix.of fun i j ↦ W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1) := by
      ext i j; simp [sampledWeightedGraph_apply, orderedSamplePoints_apply]
    have heq : (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel =
        symmKernelOfSymmMatrix (Matrix.of fun i j ↦ W (TauCeti.orderStatistic i ω.1)
          (TauCeti.orderStatistic j ω.1)) (by ext i j; exact W.symm _ _) := by
      ext x y
      rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, symmKernelOfSymmMatrix_apply, hmat]
      exact (symmKernelOfSymmMatrix_apply _ _ x y).symm
    change avellaRho L K N δ < _ at hω
    rw [heq, graphonOp_def, avellaRho_def] at hω; linarith
  have hmp : MeasurePreserving Prod.fst (sampleMeasure N)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)) := by
    rw [sampleMeasure_def]; exact MeasureTheory.measurePreserving_fst
  calc (sampleMeasure N).real _
      ≤ (sampleMeasure N).real (Prod.fst ⁻¹' B_ord) := measureReal_mono hsub
    _ = (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).real B_ord := by
        rw [Measure.real, hmp.measure_preimage
          (measurableSet_orderStatistic_dev_bad δ).nullMeasurableSet]; rfl
    _ ≤ δ := probReal_orderStatistic_uniform_dev_le hδ0 hδ1

/-- Fixed-`N` weighted-graph Avella-Medina concentration bound (`eq:rho(N)`), `≥ 1 - δ` form. -/
theorem lemma_avella_weighted (W : GraphonSpace) {L δ : ℝ} {K N : ℕ} [NeZero N]
    (hLip : AssumptionLipschitzGraphon L K W)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1) :
    1 - δ ≤ (sampleMeasure N).real
      {ω | ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ} := by
  have hcompl : ({ω : SampleOmega N | avellaRho L K N δ < ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖})ᶜ =
      {ω | ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ} := by ext ω; simp
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_weightedBad W _)]
  linarith [lemma_avella_weighted_bad_le W hLip hδ0 hδ1 hKd]

/-- Matrix Bernstein tail bound for `‖κ⁻¹ • G_s^N - G_w^N‖ / N`. -/
theorem probReal_simpleGraph_sub_weighted_bad_le (W : GraphonSpace) {N : ℕ} [NeZero N]
    {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
    (hN : 2 ≤ N) (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    (sampleMeasure N).real
      {ω | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖} ≤ δ := by
  have heq : {ω : SampleOmega N |
      Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖} =
      {ω : SampleOmega N | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ω.2 s(i, j) : ℝ) <
              κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
            then (1 : ℝ) else 0) -
          (Matrix.of fun i j : Fin N ↦
            W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1))‖} := by
    ext ω
    have hA : sampledSimpleGraphMatrix W κ ω = Matrix.of fun i j : Fin N ↦
        if i ≠ j ∧ (ω.2 s(i, j) : ℝ) <
            κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
          then (1 : ℝ) else 0 := by
      ext i j; rw [sampledSimpleGraphMatrix_apply, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (by simpa only [orderedSamplePoints_apply] using
          (sampledSimpleGraph_adj W κ ω i j).mp h1)).elim
      · exact (h1 ((sampledSimpleGraph_adj W κ ω i j).mpr (by
          simpa only [orderedSamplePoints_apply] using h2))).elim
      · rfl
    have hW : sampledWeightedGraph W ω = Matrix.of fun i j : Fin N ↦
        W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1) := by
      ext i j; simp [sampledWeightedGraph_apply, orderedSamplePoints_apply]
    simp only [Set.mem_ofPred_eq, hA, hW]
  rw [heq, sampleMeasure_def]
  exact probReal_prod_simpleGraph_sub_weighted_l2OpNorm_sym2_le W hκ0 hκ1 hδ0 hδ1 hN hsmall

/-- Operator norm identity between step-kernel difference and matrix L2 operator norm. -/
theorem opNorm_simple_sub_weighted_eq (W : GraphonSpace) {N : ℕ} [NeZero N] (κ : ℝ)
    (ω : SampleOmega N) :
    ‖graphonOp (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
          (isSymm_sampledSimpleGraphMatrix W κ ω) -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ =
      (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ := by
  have hk : κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω) -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel =
      symmKernelOfSymmMatrix (κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω)
        (((isSymm_sampledSimpleGraphMatrix W κ ω).smul κ⁻¹).sub
          (isSymm_sampledWeightedGraph W ω)) := by
    rw [stepGraphon_sampledWeightedGraph_toSymmKernel, stepKernel_def, stepKernel_def,
      ← symmKernelOfSymmMatrix_smul, symmKernelOfSymmMatrix_sub]
  rw [hk, graphonOp_def, norm_kernelIntegralCLM_symmKernelOfSymmMatrix]

/-- Triangle inequality separating weighted-sample and simple-graph operator errors. -/
theorem opNorm_W_sub_simple_le (W : GraphonSpace) {N : ℕ} [NeZero N] (κ : ℝ)
    (ω : SampleOmega N) :
    ‖graphonOp (W.toSymmKernel - κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤
      ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ +
      (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ := by
  have hsplit : graphonOp (W.toSymmKernel -
      κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω)) =
      graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) -
      graphonOp (κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
          (isSymm_sampledSimpleGraphMatrix W κ ω) -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel) := by
    rw [graphonOp_def, graphonOp_def, graphonOp_def, ← kernelIntegralCLM_sub]
    congr 1; ext x y; simp [SymmKernel.coe_sub]
  rw [hsplit]
  exact (norm_sub_le _ _).trans_eq (by rw [opNorm_simple_sub_weighted_eq])

/-- Fixed-`N` simple-graph Avella-Medina concentration bound (`eq:rho'(N)`). -/
theorem lemma_avella_simple_fixed (W : GraphonSpace) {L κ δ : ℝ} {K N : ℕ} [NeZero N]
    (hLip : AssumptionLipschitzGraphon L K W)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
    (hN : 2 ≤ N) (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    (sampleMeasure N).real
      {ω | avellaRhoPrime L K N κ δ <
        ‖graphonOp (W.toSymmKernel -
          κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
            (isSymm_sampledSimpleGraphMatrix W κ ω))‖} ≤ 2 * δ ∧
    1 - 2 * δ ≤ (sampleMeasure N).real
      {ω | ‖graphonOp (W.toSymmKernel -
        κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
          (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤ avellaRhoPrime L K N κ δ} := by
  let Bw := {ω : SampleOmega N | avellaRho L K N δ < ‖graphonOp (W.toSymmKernel -
    (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
      (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖}
  let Bs := {ω : SampleOmega N | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
    (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖}
  have hsub : {ω : SampleOmega N | avellaRhoPrime L K N κ δ <
      ‖graphonOp (W.toSymmKernel - κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))‖} ⊆ Bw ∪ Bs := by
    intro ω hω; by_contra hnot
    have h1 : ‖graphonOp (W.toSymmKernel -
        (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
          (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ :=
      not_lt.mp fun h ↦ hnot (Or.inl h)
    have h2 : (N : ℝ)⁻¹ * ‖κ⁻¹ • sampledSimpleGraphMatrix W κ ω - sampledWeightedGraph W ω‖ ≤
        Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) :=
      not_lt.mp fun h ↦ hnot (Or.inr h)
    have htri : ‖graphonOp (W.toSymmKernel - κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤ avellaRhoPrime L K N κ δ := by
      rw [avellaRhoPrime_def]
      exact (opNorm_W_sub_simple_le W κ ω).trans (by linarith)
    exact not_lt_of_ge htri hω
  have hbad : (sampleMeasure N).real (Bw ∪ Bs) ≤ 2 * δ := by
    calc (sampleMeasure N).real (Bw ∪ Bs)
        ≤ (sampleMeasure N).real Bw + (sampleMeasure N).real Bs := measureReal_union_le _ _
      _ ≤ δ + δ := add_le_add (lemma_avella_weighted_bad_le W hLip hδ0 hδ1 hKd)
          (probReal_simpleGraph_sub_weighted_bad_le W hκ0 hκ1 hδ0 hδ1 hN hsmall)
      _ = 2 * δ := by ring
  refine ⟨(measureReal_mono hsub).trans hbad, ?_⟩
  have hmeas_union : MeasurableSet (Bw ∪ Bs) :=
    (measurableSet_weightedBad W _).union (measurableSet_simpleBernsteinBad W κ _)
  have hcompl_sub : (Bw ∪ Bs)ᶜ ⊆ {ω : SampleOmega N |
      ‖graphonOp (W.toSymmKernel - κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
        (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤ avellaRhoPrime L K N κ δ} := fun ω hω ↦
    show ‖graphonOp (W.toSymmKernel - κ⁻¹ • stepKernel (sampledSimpleGraphMatrix W κ ω)
      (isSymm_sampledSimpleGraphMatrix W κ ω))‖ ≤ avellaRhoPrime L K N κ δ from
      not_lt.mp fun h ↦ hω (hsub h)
  have h1 : 1 - 2 * δ ≤ (sampleMeasure N).real (Bw ∪ Bs)ᶜ := by
    rw [probReal_compl_eq_one_sub hmeas_union]; linarith
  exact h1.trans (measureReal_mono hcompl_sub)

/-- **Lemma 5.5 (`lemma:avella`, `eq:rho(N)`, `eq:rho'(N)`)**: high-probability $L^2$ operator-norm
concentration bounds for the weighted sampled graph $G_w^N(W)$ (decoupled from any sparsity
sequence `κ`) and rescaled simple sampled graph $\kappa_N^{-1} G_s^N(W)$ around a
blockwise-Lipschitz graphon $W$. -/
theorem lemma_avella (W : GraphonSpace) {L δ : ℝ} {K : ℕ}
    (hLip : AssumptionLipschitzGraphon L K W)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    (∀ (N : ℕ) [NeZero N], 2 * (K : ℝ) * avellaDN N δ ≤ 1 →
      (sampleMeasure N).real
        {ω | avellaRho L K N δ <
          ‖graphonOp (W.toSymmKernel -
            (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
              (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} ≤ δ ∧
      1 - δ ≤ (sampleMeasure N).real
        {ω | ‖graphonOp (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ}) ∧
    (∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ (N : ℕ) [NeZero N], N₁ ≤ N →
      (sampleMeasure N).real
        {ω | avellaRho L K N δ <
          ‖graphonOp (W.toSymmKernel -
            (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
              (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖} ≤ δ ∧
      1 - δ ≤ (sampleMeasure N).real
        {ω | ‖graphonOp (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ}) ∧
    (∀ (κ : ℕ → ℝ), DensityDecayCondition κ →
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        (sampleMeasure N).real
          {ω | avellaRhoPrime L K N (κ N) δ <
            ‖graphonOp (W.toSymmKernel -
              (κ N)⁻¹ • stepKernel (sampledSimpleGraphMatrix W (κ N) ω)
                (isSymm_sampledSimpleGraphMatrix W (κ N) ω))‖} ≤ 2 * δ ∧
        1 - 2 * δ ≤ (sampleMeasure N).real
          {ω | ‖graphonOp (W.toSymmKernel -
            (κ N)⁻¹ • stepKernel (sampledSimpleGraphMatrix W (κ N) ω)
              (isSymm_sampledSimpleGraphMatrix W (κ N) ω))‖ ≤ avellaRhoPrime L K N (κ N) δ}) := by
  have hpart1 := fun (N : ℕ) [NeZero N] (hKd : 2 * (K : ℝ) * avellaDN N δ ≤ 1) ↦
    And.intro (lemma_avella_weighted_bad_le W hLip hδ0 hδ1 hKd)
      (lemma_avella_weighted W hLip hδ0 hδ1 hKd)
  have htKd : Tendsto (fun N : ℕ ↦ 2 * (K : ℝ) * avellaDN N δ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_avellaDN hδ0 hδ1).const_mul (2 * (K : ℝ))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    (htKd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine ⟨hpart1, ⟨max M₁ 1, le_max_right _ _, fun N _ hN ↦
    hpart1 N (hM₁ N (le_trans (le_max_left _ _) hN))⟩, fun κ hκ ↦ ?_⟩
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp <|
    ((tendsto_log_two_div_density hκ hδ0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun _ h ↦ h.le
  refine ⟨max (max M₁ M₂) 2, le_max_right _ _, fun N _ hN ↦ ?_⟩
  have hκN := ((densityDecayCondition_iff κ).mp hκ).1 N
  exact lemma_avella_simple_fixed W hLip hκN.1 hκN.2 hδ0 hδ1 (le_trans (le_max_right _ _) hN)
    (hM₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN))
    (hM₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN))

/-- Two-interval partition `{[0, 1/2), [1/2, 1]}` of `unitInterval`. -/
theorem isIntervalPartition_half :
    IsIntervalPartition 1
      ![{x : unitInterval | (x : ℝ) < 1 / 2}, {x : unitInterval | 1 / 2 ≤ (x : ℝ)}] := by
  rw [isIntervalPartition_iff]
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ =>
      change Set.OrdConnected {x : unitInterval | (x : ℝ) < 1 / 2}
      exact ⟨fun _ _ _ hb _ hx ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mpr hx.2) hb⟩
    | ⟨1, _⟩ =>
      change Set.OrdConnected {x : unitInterval | 1 / 2 ≤ (x : ℝ)}
      exact ⟨fun _ ha _ _ _ hx ↦ le_trans ha (Subtype.coe_le_coe.mpr hx.1)⟩
  · match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change Disjoint {x : unitInterval | (x : ℝ) < 1 / 2} {x : unitInterval | 1 / 2 ≤ (x : ℝ)}
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt.mpr (Set.mem_ofPred_eq.mp h2) (Set.mem_ofPred_eq.mp h1)
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change Disjoint {x : unitInterval | 1 / 2 ≤ (x : ℝ)} {x : unitInterval | (x : ℝ) < 1 / 2}
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt.mpr (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_or_ge (x : ℝ) (1 / 2) with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

/-- Counterexample showing that the literal weighted bound (`eq:rho(N)`) of Lemma 5.5
(`lemma:avella`) fails without the additional condition `2 * K * d_N ≤ 1` (or sufficiently large
`N`): for the two-block graphon `W = 1_{[0, 1/2)²}` (`L = 0, K = 1`), `N = 25`, and
`δ = 1 / 3 ∈ (25 * exp (-25 / 5), exp (-1))`, the literal radicand `(L² - K²) d_N² + K d_N` is
strictly negative (so `avellaRho 0 1 25 (1 / 3) = 0`) while the operator-norm error is strictly
positive for every sample, giving good-event probability `0 < 1 - 1 / 3`. -/
theorem counterexample_literal_lemma_avella_weighted :
    ∃ (W : GraphonSpace) (L : ℝ) (K N : ℕ) (_ : NeZero N) (δ : ℝ),
      AssumptionLipschitzGraphon L K W ∧
      0 < δ ∧ (N : ℝ) * Real.exp (-(N : ℝ) / 5) < δ ∧ δ < Real.exp (-1) ∧
      (L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ < 0 ∧
      (sampleMeasure N).real
        {ω | ‖graphonOp (W.toSymmKernel -
          (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
            (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho L K N δ} < 1 - δ := by
  let W : GraphonSpace :=
    { toFun := fun x y ↦ if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0
      meas' := Measurable.ite
        ((measurableSet_lt (continuous_subtype_val.measurable.comp measurable_fst)
          measurable_const).inter
          (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd)
            measurable_const))
        measurable_const measurable_const
      symm' := fun x y ↦ by simp only [and_comm]
      bdd' := ⟨1, fun x y ↦ by split_ifs <;> norm_num⟩
      mem01' := fun x y ↦ by split_ifs <;> norm_num }
  have hLip : AssumptionLipschitzGraphon 0 1 W := by
    rw [assumptionLipschitzGraphon_iff, isBlockwiseLipschitzKernel_iff]
    refine ⟨_, isIntervalPartition_half, fun k l x hx x' hx' y hy y' hy' ↦ ?_⟩
    fin_cases k <;> fin_cases l
    · change (x : ℝ) < 1 / 2 at hx; change (x' : ℝ) < 1 / 2 at hx'
      change (y : ℝ) < 1 / 2 at hy; change (y' : ℝ) < 1 / 2 at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then 1 else 0)| ≤ _
      split_ifs with h1 h2
      · norm_num
      · exact (h2 ⟨hx', hy'⟩).elim
      · exact (h1 ⟨hx, hy⟩).elim
      · norm_num
    · change (x : ℝ) < 1 / 2 at hx; change (x' : ℝ) < 1 / 2 at hx'
      change 1 / 2 ≤ (y : ℝ) at hy; change 1 / 2 ≤ (y' : ℝ) at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then 1 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · norm_num
      · linarith [h1.2]
      · linarith [h3.2]
      · norm_num
    · change 1 / 2 ≤ (x : ℝ) at hx; change 1 / 2 ≤ (x' : ℝ) at hx'
      change (y : ℝ) < 1 / 2 at hy; change (y' : ℝ) < 1 / 2 at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then 1 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · norm_num
      · linarith [h1.1]
      · linarith [h3.1]
      · norm_num
    · change 1 / 2 ≤ (x : ℝ) at hx; change 1 / 2 ≤ (x' : ℝ) at hx'
      change 1 / 2 ≤ (y : ℝ) at hy; change 1 / 2 ≤ (y' : ℝ) at hy'
      change |(if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0) -
        (if (x' : ℝ) < 1 / 2 ∧ (y' : ℝ) < 1 / 2 then 1 else 0)| ≤ _
      split_ifs with h1 h2 h3
      · norm_num
      · linarith [h1.1]
      · linarith [h3.1]
      · norm_num
  have he_lo : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hδ_hi : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
  have hδ_lo : ((25 : ℕ) : ℝ) * Real.exp (-((25 : ℕ) : ℝ) / 5) < 1 / 3 := by
    have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show -((25 : ℕ) : ℝ) / 5 = -(5 : ℝ) by norm_num, Real.exp_neg, hexp5]
    have hpow : (75 : ℝ) < Real.exp 1 ^ 5 := by
      calc (75 : ℝ) < (5 / 2 : ℝ) ^ 5 := by norm_num
        _ < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
    have hpos : 0 < Real.exp 1 ^ 5 := by positivity
    rw [mul_inv_lt_iff₀ hpos]; norm_num; linarith
  have hd_gt : (1 : ℝ) < avellaDN 25 (1 / 3) := by
    have hlog4 : (4 : ℝ) < Real.log ((25 : ℝ) / (1 / 3)) := by
      rw [← Real.log_exp 4]
      refine Real.log_lt_log (Real.exp_pos 4) ?_
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      calc Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
        _ < (25 : ℝ) / (1 / 3) := by norm_num
    have hsqrt_gt : (1 : ℝ) < Real.sqrt (8 * Real.log ((25 : ℝ) / (1 / 3)) / ((25 : ℝ) + 1)) := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    rw [avellaDN_def]; norm_num at hsqrt_gt ⊢; linarith
  have hrad : ((0 : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) * (avellaDN 25 (1 / 3)) ^ 2 +
      ((1 : ℕ) : ℝ) * avellaDN 25 (1 / 3) < 0 := by push_cast; nlinarith
  have hrho0 : avellaRho 0 1 25 (1 / 3) = 0 := by
    rw [avellaRho_def, Real.sqrt_eq_zero_of_nonpos hrad.le, mul_zero]
  have hemp : {ω : SampleOmega 25 | ‖graphonOp (W.toSymmKernel -
      (stepGraphon (sampledWeightedGraph W ω) (isSymm_sampledWeightedGraph W ω)
        (sampledWeightedGraph_mem_Icc W ω)).toSymmKernel)‖ ≤ avellaRho 0 1 25 (1 / 3)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hrho0]
    rw [stepGraphon_sampledWeightedGraph_toSymmKernel, stepKernel_def, graphonOp_def]
    exact norm_kernelIntegralCLM_halfBlock_sub_step25_pos W (fun _ _ ↦ rfl) _ _
  refine ⟨W, 0, 1, 25, inferInstance, 1 / 3, hLip, by norm_num, hδ_lo, hδ_hi, hrad, ?_⟩
  rw [hemp, measureReal_empty]; norm_num


end Papers.arxiv_2507_00561

end
