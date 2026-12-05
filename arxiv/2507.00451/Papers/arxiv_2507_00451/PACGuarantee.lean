module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv-2507.00451/README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_00451.ProblemSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# PAC Confidence Interval and Fixed-Confidence Stopping Guarantee
Formalizes Section 3.3.6 and Appendix D (`app:pac`) of `arXiv:2507.00451v1` (*Best Agent
Identification for General Game Playing*) under standard Lean axioms.

## Main declarations
* `pacAlphaAdapt`, `pacBetaAdapt`, `pacRawInterval`, `pacInterval`,
  `hoeffding_sampleMean_unit_interval`, `tsum_pacAlphaAdapt_eq_delta`, `uniformCoverageEvent`,
  `prob_uniformCoverageEvent_ge`, `prob_uniformCoverageEventRaw_ge_of_pos_pulls`,
  `prob_uniformCoverageEventRaw_ge_of_delta_le`, `IsSeparatedAt`, `pacStoppingTime`,
  `pac_prob_exists_notMem_optimalArms_le`, `pac_avgProbError_le`, `pac_expectedSimpleRegret_le`.

## Source correspondence
* Section 3.3.6 (`\label{Equation:6}`, `\label{Equation:5}`) & Appendix D (`\label{eq:delta_mkt}`,
  `\label{eq:beta_mkt}`, `\label{eq:CI_mkt}`): `pacAlphaAdapt`, `pacBetaAdapt`, `pacRawInterval`,
  `pacInterval`, `pacBetaAdapt_anti_samples`, `pacBetaAdapt_mono_round`.
* Appendix D (`\label{eq:E_event}`, `\label{lem:uniform_coverage}`, `\label{eq:stop_rule_full}`):
  `hoeffding_sampleMean_unit_interval`, `tsum_pacAlphaAdapt_eq_delta`, `IsSeparatedAt`,
  `prob_uniformCoverageEvent_ge`, `pacStoppingTime`, `pac_prob_exists_notMem_optimalArms_le`.

## Formalization notes
* Zero-pull corner case in `\label{lem:uniform_coverage}` (`arXiv:2507.00451v1`, Appendix D): at
  `T_{m,k}(t) = 0`, `pacRawInterval = (0, 1)` for `δ ≤ π^2 * totalArms K / (3 * e^2)` (all
  `δ ∈ (0, 1]` when `totalArms K ≥ 3`), while at `totalArms K = 2, δ = 19 / 20` an unpulled arm at
  `t = 1` has `β_{m,k}(1) < 1` (`exists_prob_uniformCoverageEventRaw_lt_one_sub_delta`). Section 4's
  `(0, 1)` convention (`pacInterval`) or 1-pull initialization holds for all `δ > 0`. -/

public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace Papers.arxiv_2507_00451

/-! ### 1. PAC Confidence Allocation and Interval API -/

/-- Adaptive error budget `6 * δ / (π^2 * Ktotal * t^2)` per bandit-arm pair at round `t`. -/
noncomputable def pacAlphaAdapt (δ : ℝ) (Ktotal t : ℕ) : ℝ :=
  6 * δ / (Real.pi ^ 2 * (Ktotal : ℝ) * (t : ℝ) ^ 2)
theorem pacAlphaAdapt_def (δ : ℝ) (Ktotal t : ℕ) : pacAlphaAdapt δ Ktotal t =
    6 * δ / (Real.pi ^ 2 * (Ktotal : ℝ) * (t : ℝ) ^ 2) := by rfl
/-- Under uniform arm counts `K m = K₀`, `pacAlphaAdapt` equals `6 * δ / (π^2 * M * K₀ * t^2)`. -/
theorem pacAlphaAdapt_const (δ : ℝ) (M K₀ t : ℕ) :
    pacAlphaAdapt δ (totalArms (fun _ : Fin M ↦ K₀)) t =
      6 * δ / (Real.pi ^ 2 * (M : ℝ) * (K₀ : ℝ) * (t : ℝ) ^ 2) := by
  rw [totalArms_const, pacAlphaAdapt_def]; push_cast; ring
/-- `pacAlphaAdapt` is non-negative whenever `0 ≤ δ`. -/
theorem pacAlphaAdapt_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (Ktotal t : ℕ) :
    0 ≤ pacAlphaAdapt δ Ktotal t := by rw [pacAlphaAdapt_def]; positivity
/-- `pacAlphaAdapt` is strictly positive for `0 < δ`, `0 < Ktotal`, and `0 < t`. -/
theorem pacAlphaAdapt_pos {δ : ℝ} {Ktotal t : ℕ} (hδ : 0 < δ) (hK : 0 < Ktotal) (ht : 0 < t) :
    0 < pacAlphaAdapt δ Ktotal t := by
  rw [pacAlphaAdapt_def]; have : (0 : ℝ) < Ktotal := Nat.cast_pos.mpr hK
  have : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have := Real.pi_pos; positivity
/-- For `0 ≤ δ`, `pacAlphaAdapt δ Ktotal t` is antitone in the round index `t ≥ 1`. -/
theorem pacAlphaAdapt_anti_round {δ : ℝ} (hδ : 0 ≤ δ) (Ktotal : ℕ) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) : pacAlphaAdapt δ Ktotal t₂ ≤ pacAlphaAdapt δ Ktotal t₁ := by
  rcases eq_or_ne Ktotal 0 with rfl | hK0; · simp [pacAlphaAdapt]
  rw [pacAlphaAdapt_def, pacAlphaAdapt_def]
  have : (0 : ℝ) < Ktotal := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
  have : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (by omega)
  have : (t₁ : ℝ) ≤ t₂ := Nat.cast_le.mpr ht; have := Real.pi_pos; gcongr
/-- Adaptive Hoeffding confidence radius `√(log(2 / pacAlphaAdapt δ Ktotal t) / (2 * max 1 n))`. -/
noncomputable def pacBetaAdapt (δ : ℝ) (Ktotal t n : ℕ) : ℝ :=
  Real.sqrt (Real.log (2 / pacAlphaAdapt δ Ktotal t) / (2 * max 1 (n : ℝ)))
theorem pacBetaAdapt_def (δ : ℝ) (Ktotal t n : ℕ) : pacBetaAdapt δ Ktotal t n =
    Real.sqrt (Real.log (2 / pacAlphaAdapt δ Ktotal t) / (2 * max 1 (n : ℝ))) := by rfl
/-- The adaptive confidence radius `pacBetaAdapt` is always non-negative. -/
theorem pacBetaAdapt_nonneg (δ : ℝ) (Ktotal t n : ℕ) : 0 ≤ pacBetaAdapt δ Ktotal t n :=
  Real.sqrt_nonneg _
@[simp] theorem pacBetaAdapt_zero_samples (δ : ℝ) (Ktotal t : ℕ) : pacBetaAdapt δ Ktotal t 0 =
    Real.sqrt (Real.log (2 / pacAlphaAdapt δ Ktotal t) / 2) := by simp [pacBetaAdapt]
/-- For `0 < n` samples, `pacBetaAdapt` simplifies to `√(log(2 / α) / (2 * n))`. -/
theorem pacBetaAdapt_of_pos (δ : ℝ) (Ktotal t : ℕ) {n : ℕ} (hn : 0 < n) :
    pacBetaAdapt δ Ktotal t n =
      Real.sqrt (Real.log (2 / pacAlphaAdapt δ Ktotal t) / (2 * (n : ℝ))) := by
  rw [pacBetaAdapt_def, max_eq_right (by exact_mod_cast Nat.succ_le_of_lt hn)]
/-- The confidence radius `pacBetaAdapt` shrinks monotonically as the sample count `n` grows. -/
theorem pacBetaAdapt_anti_samples (δ : ℝ) (Ktotal t : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    pacBetaAdapt δ Ktotal t n₂ ≤ pacBetaAdapt δ Ktotal t n₁ := by
  rw [pacBetaAdapt_def, pacBetaAdapt_def]
  rcases le_or_gt (Real.log (2 / pacAlphaAdapt δ Ktotal t)) 0 with hlog | hlog
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog (by positivity))]
    exact Real.sqrt_nonneg _
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog.le (by positivity)
      (by have := max_le_max_left (1 : ℝ) (Nat.cast_le.mpr hn); linarith))
/-- For `0 < δ` and `0 < Ktotal`, `pacBetaAdapt` grows monotonically with round index `t ≥ 1`. -/
theorem pacBetaAdapt_mono_round {δ : ℝ} {Ktotal t₁ t₂ : ℕ} (hδ : 0 < δ) (hK : 0 < Ktotal)
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    pacBetaAdapt δ Ktotal t₁ n ≤ pacBetaAdapt δ Ktotal t₂ n := by
  rw [pacBetaAdapt_def, pacBetaAdapt_def]
  have hlog := Real.log_le_log (div_pos zero_lt_two (pacAlphaAdapt_pos hδ hK (by omega)))
    (div_le_div_of_nonneg_left (by positivity) (pacAlphaAdapt_pos hδ hK (by omega))
      (pacAlphaAdapt_anti_round hδ.le Ktotal ht₁ ht))
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog (by positivity))
/-- When `0 < pacAlphaAdapt δ Ktotal t ≤ 2 * exp(-2)`, `1 ≤ pacBetaAdapt δ Ktotal t 0`. -/
theorem one_le_pacBetaAdapt_zero {δ : ℝ} {Ktotal t : ℕ}
    (hpos : 0 < pacAlphaAdapt δ Ktotal t) (hle : pacAlphaAdapt δ Ktotal t ≤ 2 * Real.exp (-2)) :
    1 ≤ pacBetaAdapt δ Ktotal t 0 := by
  rw [pacBetaAdapt_zero_samples, ← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
  have hexp : Real.exp 2 ≤ 2 / pacAlphaAdapt δ Ktotal t := (le_div_iff₀ hpos).mpr <| by
    calc Real.exp 2 * pacAlphaAdapt δ Ktotal t ≤ Real.exp 2 * (2 * Real.exp (-2)) := by gcongr
      _ = 2 := by rw [show Real.exp 2 * (2 * Real.exp (-2)) = 2 * (Real.exp 2 * Real.exp (-2))
        by ring, ← Real.exp_add]; norm_num
  linarith [(Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hexp)]
/-- Literal clipped PAC confidence interval `(max 0 (pHat - β), min 1 (pHat + β))`. -/
noncomputable def pacRawInterval (pHat δ : ℝ) (Ktotal t n : ℕ) : ℝ × ℝ :=
  (max 0 (pHat - pacBetaAdapt δ Ktotal t n), min 1 (pHat + pacBetaAdapt δ Ktotal t n))
theorem pacRawInterval_def (pHat δ : ℝ) (Ktotal t n : ℕ) : pacRawInterval pHat δ Ktotal t n =
    (max 0 (pHat - pacBetaAdapt δ Ktotal t n), min 1 (pHat + pacBetaAdapt δ Ktotal t n)) := by rfl
@[simp] theorem pacRawInterval_fst (pHat δ : ℝ) (Ktotal t n : ℕ) :
    (pacRawInterval pHat δ Ktotal t n).1 = max 0 (pHat - pacBetaAdapt δ Ktotal t n) := by rfl
@[simp] theorem pacRawInterval_snd (pHat δ : ℝ) (Ktotal t n : ℕ) :
    (pacRawInterval pHat δ Ktotal t n).2 = min 1 (pHat + pacBetaAdapt δ Ktotal t n) := by rfl
/-- At `n = 0, pHat = 0`, `pacRawInterval = (0, 1)` when `0 < α ≤ 2 * exp(-2)`. -/
theorem pacRawInterval_eq_zero_one_of_zero {δ : ℝ} {Ktotal t : ℕ}
    (hpos : 0 < pacAlphaAdapt δ Ktotal t) (hle : pacAlphaAdapt δ Ktotal t ≤ 2 * Real.exp (-2)) :
    pacRawInterval 0 δ Ktotal t 0 = (0, 1) := by
  have hb := one_le_pacBetaAdapt_zero hpos hle; rw [pacRawInterval_def, Prod.mk.injEq]
  exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩
/-- For fixed `(pHat, n)`, the lower bound of `pacRawInterval` decreases as `t ≥ 1` grows. -/
theorem pacRawInterval_fst_anti_round (pHat : ℝ) {δ : ℝ} {Ktotal t₁ t₂ : ℕ}
    (hδ : 0 < δ) (hK : 0 < Ktotal) (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    (pacRawInterval pHat δ Ktotal t₂ n).1 ≤ (pacRawInterval pHat δ Ktotal t₁ n).1 :=
  max_le_max_left 0 (sub_le_sub_left (pacBetaAdapt_mono_round hδ hK ht₁ ht n) pHat)
/-- For fixed `(pHat, n)`, the upper bound of `pacRawInterval` increases as `t ≥ 1` grows. -/
theorem pacRawInterval_snd_mono_round (pHat : ℝ) {δ : ℝ} {Ktotal t₁ t₂ : ℕ}
    (hδ : 0 < δ) (hK : 0 < Ktotal) (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    (pacRawInterval pHat δ Ktotal t₁ n).2 ≤ (pacRawInterval pHat δ Ktotal t₂ n).2 :=
  min_le_min_left 1 (add_le_add_right (pacBetaAdapt_mono_round hδ hK ht₁ ht n) pHat)
/-- PAC confidence interval returning `(0, 1)` when `n = 0` and `pacRawInterval` when `n ≥ 1`. -/
noncomputable def pacInterval (pHat δ : ℝ) (Ktotal t n : ℕ) : ℝ × ℝ :=
  if n = 0 then (0, 1) else pacRawInterval pHat δ Ktotal t n
theorem pacInterval_def (pHat δ : ℝ) (Ktotal t n : ℕ) : pacInterval pHat δ Ktotal t n =
    if n = 0 then (0, 1) else pacRawInterval pHat δ Ktotal t n := by rfl
@[simp] theorem pacInterval_zero (pHat δ : ℝ) (Ktotal t : ℕ) :
    pacInterval pHat δ Ktotal t 0 = (0, 1) := by simp [pacInterval]
theorem pacInterval_of_ne_zero (pHat δ : ℝ) (Ktotal t : ℕ) {n : ℕ} (hn : n ≠ 0) :
    pacInterval pHat δ Ktotal t n = pacRawInterval pHat δ Ktotal t n := by simp [pacInterval, hn]
/-- While an arm is not pulled, the lower bound of `pacInterval` decreases with `t ≥ 1`. -/
theorem pacInterval_fst_anti_round (pHat : ℝ) {δ : ℝ} {Ktotal t₁ t₂ : ℕ}
    (hδ : 0 < δ) (hK : 0 < Ktotal) (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    (pacInterval pHat δ Ktotal t₂ n).1 ≤ (pacInterval pHat δ Ktotal t₁ n).1 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simpa [pacInterval_of_ne_zero _ _ _ _ hn] using pacRawInterval_fst_anti_round pHat hδ hK ht₁ ht n
/-- While an arm is not pulled, the upper bound of `pacInterval` increases with `t ≥ 1`. -/
theorem pacInterval_snd_mono_round (pHat : ℝ) {δ : ℝ} {Ktotal t₁ t₂ : ℕ}
    (hδ : 0 < δ) (hK : 0 < Ktotal) (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    (pacInterval pHat δ Ktotal t₁ n).2 ≤ (pacInterval pHat δ Ktotal t₂ n).2 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simpa [pacInterval_of_ne_zero _ _ _ _ hn] using pacRawInterval_snd_mono_round pHat hδ hK ht₁ ht n
/-- Clipping `(pHat - β, pHat + β)` to `[0, 1]` preserves coverage of `μ ∈ [0, 1]`. -/
theorem mem_Icc_pacRawInterval_of_abs_sub_le {pHat μ δ : ℝ} {Ktotal t n : ℕ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hdev : |pHat - μ| ≤ pacBetaAdapt δ Ktotal t n) :
    μ ∈ Set.Icc (pacRawInterval pHat δ Ktotal t n).1 (pacRawInterval pHat δ Ktotal t n).2 := by
  rw [abs_le] at hdev; exact ⟨max_le hμ.1 (by linarith), le_min hμ.2 (by linarith)⟩

/-! ### 2. Two-Sided `[0, 1]` Hoeffding Inequality and Basel Budget Sum -/

/-- **Two-sided Hoeffding inequality on `[0, 1]`** for independent `[0, 1]` random variables. -/
theorem hoeffding_sampleMean_unit_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) {n : ℕ}
    (h_meas : ∀ s < n, AEMeasurable (X s) P) (h_bound : ∀ s < n, ∀ᵐ ω ∂P, X s ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} (h_mean : ∀ s < n, P[X s] = μ) (hn : 0 < n) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    P.real {ω | |sampleMean (fun s ↦ X s ω) n - μ| >
      Real.sqrt (Real.log (2 / δ₀) / (2 * (n : ℝ)))} ≤ δ₀ := by
  rcases le_or_gt 2 δ₀ with hδ2 | hδ2; · exact measureReal_le_one.trans (by linarith)
  set r : ℝ := Real.sqrt (Real.log (2 / δ₀) / (2 * (n : ℝ)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (2 / δ₀) := Real.log_pos ((one_lt_div hδ).mpr hδ2)
  let Y : ℕ → Ω → ℝ := fun s ω ↦ X s ω - μ; let Z : ℕ → Ω → ℝ := fun s ω ↦ -(X s ω - μ)
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_indep : iIndepFun Z P := hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hc_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
  have hY_subG : ∀ s < n, HasSubgaussianMGF (Y s) (1 / 4 : ℝ≥0) P := fun s hs ↦ by
    simpa only [h_mean s hs, hc_eq] using hasSubgaussianMGF_of_mem_Icc (h_meas s hs) (h_bound s hs)
  have hZ_subG : ∀ s < n, HasSubgaussianMGF (Z s) (1 / 4 : ℝ≥0) P := fun s hs ↦ (hY_subG s hs).neg
  set ε : ℝ := (n : ℝ) * r; have hε : 0 ≤ ε := mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * (n : ℝ) * ((1 / 4 : ℝ≥0) : ℝ))) = δ₀ / 2 := by
    have hsq : r ^ 2 = Real.log (2 / δ₀) / (2 * (n : ℝ)) := Real.sq_sqrt (by positivity)
    have harg : -ε ^ 2 / (2 * (n : ℝ) * ((1 / 4 : ℝ≥0) : ℝ)) = -Real.log (2 / δ₀) := by
      have := hn_pos.ne'; push_cast
      rw [show ((n : ℝ) * r) ^ 2 = (n : ℝ) ^ 2 * r ^ 2 by ring, hsq]; field_simp; ring
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
  have htailY :=
    (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep hY_subG hε).trans_eq hexp_eq
  have htailZ :=
    (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hZ_indep hZ_subG hε).trans_eq hexp_eq
  have hsub : {ω | |sampleMean (fun s ↦ X s ω) n - μ| > r} ⊆
      {ω | ε ≤ ∑ s ∈ Finset.range n, Y s ω} ∪ {ω | ε ≤ ∑ s ∈ Finset.range n, Z s ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, gt_iff_lt, sampleMean_of_ne_zero _ hn.ne'] at hω
    have hdiv : (∑ s ∈ Finset.range n, Y s ω) / (n : ℝ) =
        (∑ s ∈ Finset.range n, X s ω) / (n : ℝ) - μ := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := hn_pos.ne'; field_simp
    rw [← hdiv, lt_abs] at hω; rcases hω with hpos | hneg
    · left; simp only [Set.mem_ofPred_eq, ε]; rw [mul_comm]; exact ((lt_div_iff₀ hn_pos).mp hpos).le
    · right; simp only [Set.mem_ofPred_eq, ε, Z, Finset.sum_neg_distrib]; rw [mul_comm]
      exact ((lt_div_iff₀ hn_pos).mp
        (by linarith [neg_div (n : ℝ) (∑ s ∈ Finset.range n, (X s ω - μ))])).le
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add htailY htailZ).trans_eq (add_halves δ₀)))
/-- For `0 < Ktotal`, `pacAlphaAdapt δ Ktotal (t + 1)` summed over `t : ℕ` equals `δ / Ktotal`. -/
theorem hasSum_pacAlphaAdapt_single {Ktotal : ℕ} (hK : 0 < Ktotal) (δ : ℝ) :
    HasSum (fun t : ℕ ↦ pacAlphaAdapt δ Ktotal (t + 1)) (δ / (Ktotal : ℝ)) := by
  have hzeta1 : HasSum (fun t : ℕ ↦ (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  have hmul := hzeta1.mul_left (6 * δ / (Real.pi ^ 2 * (Ktotal : ℝ)))
  have hfun : (fun t : ℕ ↦ 6 * δ / (Real.pi ^ 2 * (Ktotal : ℝ)) *
      ((1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2)) = fun t : ℕ ↦ pacAlphaAdapt δ Ktotal (t + 1) := by
    ext t; rw [pacAlphaAdapt_def]; ring
  have hval : 6 * δ / (Real.pi ^ 2 * (Ktotal : ℝ)) * (Real.pi ^ 2 / 6) = δ / (Ktotal : ℝ) := by
    have := Real.pi_ne_zero; have : (Ktotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; field_simp
  rwa [hfun, hval] at hmul
/-- Summing `pacAlphaAdapt` across all bandit-arm pairs and rounds `t + 1 ≥ 1` yields `δ`. -/
theorem hasSum_sum_pacAlphaAdapt {M : ℕ} (K : Fin M → ℕ) [NeZero M] [∀ m, NeZero (K m)] (δ : ℝ) :
    HasSum (fun t : ℕ ↦ ∑ _p : ArmIndex K, pacAlphaAdapt δ (totalArms K) (t + 1)) δ := by
  have hK : 0 < totalArms K := totalArms_pos K
  have hsingle := (hasSum_pacAlphaAdapt_single hK δ).mul_left (totalArms K : ℝ)
  have hfun : (fun t : ℕ ↦ (totalArms K : ℝ) * pacAlphaAdapt δ (totalArms K) (t + 1)) =
      fun t : ℕ ↦ ∑ _p : ArmIndex K, pacAlphaAdapt δ (totalArms K) (t + 1) := by
    ext t; rw [Finset.sum_const, Finset.card_univ, card_armIndex, nsmul_eq_mul]
  rwa [hfun, mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hK.ne')] at hsingle
/-- Total series identity `∑' t, ∑ _p, pacAlphaAdapt δ (totalArms K) (t + 1) = δ`. -/
theorem tsum_pacAlphaAdapt_eq_delta {M : ℕ} (K : Fin M → ℕ) [NeZero M] [∀ m, NeZero (K m)]
    (δ : ℝ) : (∑' t : ℕ, ∑ _p : ArmIndex K, pacAlphaAdapt δ (totalArms K) (t + 1)) = δ :=
  (hasSum_sum_pacAlphaAdapt K δ).tsum_eq

/-! ### 3. Trajectory Confidence Intervals and Anytime Uniform Coverage -/

section CoverageDefs
variable {M : ℕ} {K : Fin M → ℕ} {Ω : Type*}
section IntervalEvents
variable (env : MultiBanditEnv M K) (δ : ℝ) (I : Ω → ℕ → ArmIndex K)
  (X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ)
/-- Trajectory-level PAC confidence interval after `t` rounds, returning `(0, 1)` at `0` pulls. -/
noncomputable def armPacInterval (ω : Ω) (t : ℕ) (m : Fin M) (k : Fin (K m)) : ℝ × ℝ :=
  pacInterval (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) δ (totalArms K) t
    (pullCount (I ω) t m k)
theorem armPacInterval_def (ω : Ω) (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    armPacInterval δ I X ω t m k = pacInterval
      (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) δ (totalArms K) t
      (pullCount (I ω) t m k) := by rfl
/-- Trajectory-level PAC confidence interval using the literal `pacRawInterval` formula. -/
noncomputable def armPacRawInterval (ω : Ω) (t : ℕ) (m : Fin M) (k : Fin (K m)) : ℝ × ℝ :=
  pacRawInterval (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) δ (totalArms K) t
    (pullCount (I ω) t m k)
theorem armPacRawInterval_def (ω : Ω) (t : ℕ) (m : Fin M) (k : Fin (K m)) :
    armPacRawInterval δ I X ω t m k = pacRawInterval
      (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) δ (totalArms K) t
      (pullCount (I ω) t m k) := by rfl
/-- Simultaneous coverage event requiring `env.mean m k ∈ armPacInterval` for all `t ≥ 1, m, k`. -/
def uniformCoverageEvent : Set Ω := {ω | ∀ t, 1 ≤ t → ∀ m k,
  env.mean m k ∈ Set.Icc (armPacInterval δ I X ω t m k).1 (armPacInterval δ I X ω t m k).2}
@[simp, grind =] theorem mem_uniformCoverageEvent_iff (ω : Ω) : ω ∈ uniformCoverageEvent env δ I X ↔
    ∀ t, 1 ≤ t → ∀ m k, env.mean m k ∈
      Set.Icc (armPacInterval δ I X ω t m k).1 (armPacInterval δ I X ω t m k).2 := by rfl
/-- Simultaneous coverage event across all `t ≥ 1, m, k` using `armPacRawInterval`. -/
def uniformCoverageEventRaw : Set Ω := {ω | ∀ t, 1 ≤ t → ∀ m k,
  env.mean m k ∈ Set.Icc (armPacRawInterval δ I X ω t m k).1 (armPacRawInterval δ I X ω t m k).2}
@[simp, grind =] theorem mem_uniformCoverageEventRaw_iff (ω : Ω) :
    ω ∈ uniformCoverageEventRaw env δ I X ↔ ∀ t, 1 ≤ t → ∀ m k, env.mean m k ∈
      Set.Icc (armPacRawInterval δ I X ω t m k).1 (armPacRawInterval δ I X ω t m k).2 := by rfl
end IntervalEvents
private theorem measurableSet_pullCount_eq [MeasurableSpace Ω]
    {I : Ω → ℕ → ArmIndex K} (hI : ∀ s, Measurable fun ω ↦ I ω s) (t : ℕ) (m : Fin M)
    (k : Fin (K m)) (n : ℕ) : MeasurableSet {ω | pullCount (I ω) t m k = n} := by
  induction t generalizing n with
  | zero => simp only [pullCount_zero]; exact MeasurableSet.const _
  | succ t ih =>
    have hsing : MeasurableSet ({(⟨m, k⟩ : ArmIndex K)} : Set (ArmIndex K)) :=
      (MeasurableSpace.measurableSet_iInf (m := fun a ↦
        MeasurableSpace.map (Sigma.mk a) inferInstance)).mpr fun _ ↦
          MeasurableSpace.map_def.mpr MeasurableSet.of_discrete
    have hhit : MeasurableSet {ω | I ω t = ⟨m, k⟩} := (hI t hsing).congr (by ext; simp)
    rcases n with _ | n
    · exact ((ih 0).inter hhit.compl).congr
        (by ext ω; by_cases h : I ω t = ⟨m, k⟩ <;> simp [pullCount_succ, h])
    · exact (((ih n).inter hhit).union ((ih (n + 1)).inter hhit.compl)).congr
        (by ext ω; by_cases h : I ω t = ⟨m, k⟩ <;> simp [pullCount_succ, h])
private theorem measurable_pacRawInterval_left (δ : ℝ) (Ktotal t n : ℕ) :
    Measurable fun pHat : ℝ ↦ pacRawInterval pHat δ Ktotal t n :=
  (by simp only [pacRawInterval_def]; fun_prop :
    Continuous fun pHat : ℝ ↦ pacRawInterval pHat δ Ktotal t n).measurable
private theorem measurable_pacInterval_left (δ : ℝ) (Ktotal t n : ℕ) :
    Measurable fun pHat : ℝ ↦ pacInterval pHat δ Ktotal t n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [measurable_const]
  simp_rw [pacInterval_of_ne_zero _ δ Ktotal t hn]
  exact measurable_pacRawInterval_left δ Ktotal t n
private theorem measurableSet_coverageAux [MeasurableSpace Ω] (env : MultiBanditEnv M K)
    (ci : ℝ → ℕ → ℕ → ℝ × ℝ) (hci : ∀ t n, Measurable fun pHat ↦ ci pHat t n)
    {I : Ω → ℕ → ArmIndex K} (hI : ∀ s, Measurable fun ω ↦ I ω s)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) :
    MeasurableSet {ω | ∀ t, 1 ≤ t → ∀ m k, env.mean m k ∈ Set.Icc
      (ci (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) t (pullCount (I ω) t m k)).1
      (ci (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) t
        (pullCount (I ω) t m k)).2} := by
  have hprod : ∀ μ : ℝ, MeasurableSet {q : ℝ × ℝ | μ ∈ Set.Icc q.1 q.2} := fun μ ↦
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)).measurableSet
  have hsm : ∀ m k n, Measurable fun ω ↦ sampleMean (fun s ↦ X m k s ω) n := fun m k n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp [measurable_const]
    simp_rw [sampleMean_of_ne_zero _ hn]
    exact (Finset.measurable_sum (Finset.range n) fun s _ ↦ hX m k s).div_const _
  suffices MeasurableSet (⋂ (r : ℕ) (m : Fin M) (k : Fin (K m)),
      ⋃ n ∈ Finset.range (r + 2), ({ω | pullCount (I ω) (r + 1) m k = n} ∩
        (fun ω ↦ ci (sampleMean (fun s ↦ X m k s ω) n) (r + 1) n) ⁻¹'
          {q : ℝ × ℝ | env.mean m k ∈ Set.Icc q.1 q.2})) from this.congr <| by
    ext ω; simp only [empiricalMean_def, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun h t ht m k ↦ ?_, fun h r m k ↦ ⟨pullCount (I ω) (r + 1) m k,
      by have := pullCount_le (I ω) (r + 1) m k; omega, rfl, h (r + 1) (by omega) m k⟩⟩
    obtain ⟨n, _, rfl, hn⟩ := h (t - 1) m k; simpa [Nat.sub_add_cancel ht] using hn
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun k ↦
    Finset.measurableSet_biUnion _ fun n _ ↦ (measurableSet_pullCount_eq hI (r + 1) m k n).inter
      (((hci (r + 1) n).comp (hsm m k n)) (hprod (env.mean m k)))
/-- When `I` and `X` are measurable, `uniformCoverageEvent` is a measurable set. -/
theorem measurableSet_uniformCoverageEvent [MeasurableSpace Ω] (env : MultiBanditEnv M K) (δ : ℝ)
    {I : Ω → ℕ → ArmIndex K} (hI : ∀ s, Measurable fun ω ↦ I ω s)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) :
    MeasurableSet (uniformCoverageEvent env δ I X) :=
  measurableSet_coverageAux env (fun pHat t n ↦ pacInterval pHat δ (totalArms K) t n)
    (measurable_pacInterval_left δ (totalArms K)) hI hX
/-- When `I` and `X` are measurable, `uniformCoverageEventRaw` is a measurable set. -/
theorem measurableSet_uniformCoverageEventRaw [MeasurableSpace Ω] (env : MultiBanditEnv M K)
    (δ : ℝ) {I : Ω → ℕ → ArmIndex K} (hI : ∀ s, Measurable fun ω ↦ I ω s)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) :
    MeasurableSet (uniformCoverageEventRaw env δ I X) :=
  measurableSet_coverageAux env (fun pHat t n ↦ pacRawInterval pHat δ (totalArms K) t n)
    (measurable_pacRawInterval_left δ (totalArms K)) hI hX
private theorem nullMeasurableSet_coverageAux [MeasurableSpace Ω] {P : Measure Ω}
    (env : MultiBanditEnv M K) (ci : ℝ → ℕ → ℕ → ℝ × ℝ)
    (hci : ∀ t n, Measurable fun pHat ↦ ci pHat t n) {I : Ω → ℕ → ArmIndex K}
    (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P) {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
    (hX : ∀ m k s, AEMeasurable (X m k s) P) : NullMeasurableSet {ω | ∀ t, 1 ≤ t → ∀ m k,
      env.mean m k ∈ Set.Icc
        (ci (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) t (pullCount (I ω) t m k)).1
        (ci (empiricalMean (I ω) (fun m' k' s ↦ X m' k' s ω) t m k) t
          (pullCount (I ω) t m k)).2} P :=
  @measurableSet_coverageAux M K (NullMeasurableSpace Ω P) _ env ci hci I
    (fun s ↦ (hI s).nullMeasurable.measurable') X
    (fun m k s ↦ (hX m k s).nullMeasurable.measurable')
end CoverageDefs

section CoverageBounds
variable {M : ℕ} {K : Fin M → ℕ} [NeZero M] [∀ m, NeZero (K m)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (env : MultiBanditEnv M K) {δ : ℝ} {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
private def badSampleEvent (r : ℕ) (p : ArmIndex K) : Set Ω :=
  {ω | |sampleMean (fun s ↦ X p.1 p.2 s ω) (r + 1) - env.mean p.1 p.2| >
    Real.sqrt (Real.log (2 / pacAlphaAdapt δ (totalArms K) (r + 1)) / (2 * ((r + 1 : ℕ) : ℝ)))}
private theorem mean_mem_unit_of_ae_Icc {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P)
    (hY_bound : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hmean : P[Y] = μ) :
    μ ∈ Set.Icc (0 : ℝ) 1 := by
  subst hmean; have hle := integral_mono_ae (Integrable.of_mem_Icc 0 1 hY_meas hY_bound)
    (integrable_const (1 : ℝ)) (hY_bound.mono fun _ h ↦ h.2)
  exact ⟨integral_nonneg_of_ae (hY_bound.mono fun _ h ↦ h.1), by simpa using hle⟩
private theorem one_sub_le_prob_of_measure_compl_le {E : Set Ω} (hδ : 0 ≤ δ)
    (hnull : NullMeasurableSet E P) (hm : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E := by
  have hcompl : P.real Eᶜ ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hδ)
  rw [probReal_compl_eq_one_sub₀ hnull] at hcompl; linarith
/-- Outer-measure bound `P (uniformCoverageEvent env δ I X)ᶜ ≤ ENNReal.ofReal δ` for any `I`. -/
theorem measure_compl_uniformCoverageEvent_le (hδ : 0 < δ) (I : Ω → ℕ → ArmIndex K)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    P (uniformCoverageEvent env δ I X)ᶜ ≤ ENNReal.ofReal δ := by
  have hK : 0 < totalArms K := totalArms_pos K
  have hsub : (uniformCoverageEvent env δ I X)ᶜ ⊆
      ⋃ (r : ℕ) (p : ArmIndex K), badSampleEvent env (δ := δ) (X := X) r p := by
    intro ω hω; simp only [Set.mem_compl_iff, mem_uniformCoverageEvent_iff, not_forall] at hω
    obtain ⟨t, _, m, k, hnot⟩ := hω
    have hμ := mean_mem_unit_of_ae_Icc (hX_meas m k 0) (hX_bound m k 0) (hX_mean m k 0)
    rw [armPacInterval_def, empiricalMean_def] at hnot; set n := pullCount (I ω) t m k
    rcases eq_or_ne n 0 with hn0 | hn0
    · rw [hn0, pacInterval_zero] at hnot; exact False.elim (hnot hμ)
    · rw [pacInterval_of_ne_zero _ _ _ _ hn0] at hnot
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdev : pacBetaAdapt δ (totalArms K) t n <
          |sampleMean (fun s ↦ X m k s ω) n - env.mean m k| := by
        by_contra hle; push Not at hle; exact hnot (mem_Icc_pacRawInterval_of_abs_sub_le hμ hle)
      refine Set.mem_iUnion.mpr ⟨n - 1, Set.mem_iUnion.mpr ⟨⟨m, k⟩, ?_⟩⟩
      simp only [badSampleEvent, Set.mem_ofPred_eq, gt_iff_lt, Nat.sub_add_cancel hn_pos]
      rw [← pacBetaAdapt_of_pos δ (totalArms K) n hn_pos]
      exact (pacBetaAdapt_mono_round hδ hK (Nat.succ_le_of_lt hn_pos)
        (pullCount_le (I ω) t m k) n).trans_lt hdev
  have hcell : ∀ (r : ℕ) (p : ArmIndex K), P (badSampleEvent env (δ := δ) (X := X) r p) ≤
      ENNReal.ofReal (pacAlphaAdapt δ (totalArms K) (r + 1)) := fun r p ↦ by
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hoeffding_sampleMean_unit_interval (hX_indep p.1 p.2)
      (fun s _ ↦ hX_meas p.1 p.2 s) (fun s _ ↦ hX_bound p.1 p.2 s) (fun s _ ↦ hX_mean p.1 p.2 s)
      (Nat.succ_pos r) (pacAlphaAdapt_pos hδ hK (Nat.succ_pos r)))
  calc P (uniformCoverageEvent env δ I X)ᶜ
      ≤ ∑' r : ℕ, P (⋃ p : ArmIndex K, badSampleEvent env (δ := δ) (X := X) r p) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' r : ℕ, ∑ p : ArmIndex K, P (badSampleEvent env (δ := δ) (X := X) r p) :=
        tsum_le_tsum fun r ↦ (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ ∑' r : ℕ, ∑ _p : ArmIndex K, ENNReal.ofReal (pacAlphaAdapt δ (totalArms K) (r + 1)) :=
        tsum_le_tsum fun r ↦ Finset.sum_le_sum fun p _ ↦ hcell r p
    _ = ∑' r : ℕ, ENNReal.ofReal (∑ _p : ArmIndex K, pacAlphaAdapt δ (totalArms K) (r + 1)) := by
        congr 1; ext r; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          pacAlphaAdapt_nonneg hδ.le (totalArms K) (r + 1)).symm
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ Finset.sum_nonneg fun _ _ ↦
          pacAlphaAdapt_nonneg hδ.le (totalArms K) (r + 1))
          (hasSum_sum_pacAlphaAdapt K δ).summable, tsum_pacAlphaAdapt_eq_delta]
/-- Failure probability bound `P.real (uniformCoverageEvent env δ I X)ᶜ ≤ δ` for arbitrary `I`. -/
theorem prob_compl_uniformCoverageEvent_le (hδ : 0 < δ) (I : Ω → ℕ → ArmIndex K)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) : P.real (uniformCoverageEvent env δ I X)ᶜ ≤ δ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (measure_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean)).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
/-- **Anytime uniform PAC coverage**: `armPacInterval` covers all arm means w.p. `≥ 1 - δ`. -/
theorem prob_uniformCoverageEvent_ge (hδ : 0 < δ) {I : Ω → ℕ → ArmIndex K}
    (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P) (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEvent env δ I X) :=
  one_sub_le_prob_of_measure_compl_le hδ.le
    (nullMeasurableSet_coverageAux env (fun pHat t n ↦ pacInterval pHat δ (totalArms K) t n)
      (measurable_pacInterval_left δ (totalArms K)) hI hX_meas)
    (measure_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean)
/-- **Uniform PAC coverage for `armPacRawInterval` under positive pulls** (`pullCount ≥ 1`). -/
theorem prob_uniformCoverageEventRaw_ge_of_pos_pulls (hδ : 0 < δ) {I : Ω → ℕ → ArmIndex K}
    (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P)
    (hpulls : ∀ ω t m k, 1 ≤ t → 1 ≤ pullCount (I ω) t m k)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEventRaw env δ I X) := by
  have hsub : (uniformCoverageEventRaw env δ I X)ᶜ ⊆ (uniformCoverageEvent env δ I X)ᶜ :=
    fun ω hω hcov ↦ hω fun t ht m k ↦ by
      rw [armPacRawInterval_def, ← pacInterval_of_ne_zero _ _ _ _
        (Nat.ne_of_gt (hpulls ω t m k ht)), ← armPacInterval_def]; exact hcov t ht m k
  exact one_sub_le_prob_of_measure_compl_le hδ.le
    (nullMeasurableSet_coverageAux env (fun pHat t n ↦ pacRawInterval pHat δ (totalArms K) t n)
      (measurable_pacRawInterval_left δ (totalArms K)) hI hX_meas)
    ((measure_mono hsub).trans
      (measure_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean))
private theorem measure_compl_uniformCoverageEventRaw_le_of_delta_le (hδ : 0 < δ)
    (hδ_le : δ ≤ Real.pi ^ 2 * (totalArms K : ℝ) / (3 * Real.exp 2)) (I : Ω → ℕ → ArmIndex K)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    P (uniformCoverageEventRaw env δ I X)ᶜ ≤ ENNReal.ofReal δ := by
  have hK : 0 < totalArms K := totalArms_pos K
  have hsub : (uniformCoverageEventRaw env δ I X)ᶜ ⊆ (uniformCoverageEvent env δ I X)ᶜ :=
    fun ω hω hcov ↦ hω fun t ht m k ↦ by
      have heq : armPacRawInterval δ I X ω t m k = armPacInterval δ I X ω t m k := by
        rw [armPacInterval_def, armPacRawInterval_def]
        rcases eq_or_ne (pullCount (I ω) t m k) 0 with hn0 | hn0
        · rw [empiricalMean_def, hn0, sampleMean_zero, pacInterval_zero]
          have hα_exp : pacAlphaAdapt δ (totalArms K) 1 ≤ 2 * Real.exp (-2) := by
            rw [pacAlphaAdapt_def, Nat.cast_one, one_pow, mul_one]
            have hdenom : 0 < Real.pi ^ 2 * (totalArms K : ℝ) := by
              have := Real.pi_pos; have : (0 : ℝ) < totalArms K := Nat.cast_pos.mpr hK; positivity
            rw [div_le_iff₀ hdenom]; linarith [show 6 * (Real.pi ^ 2 * (totalArms K : ℝ) /
              (3 * Real.exp 2)) = 2 * Real.exp (-2) * (Real.pi ^ 2 * (totalArms K : ℝ)) by
                rw [Real.exp_neg]; have := (Real.exp_pos 2).ne'; field_simp; ring]
          exact pacRawInterval_eq_zero_one_of_zero (pacAlphaAdapt_pos hδ hK (by omega))
            ((pacAlphaAdapt_anti_round hδ.le (totalArms K) le_rfl ht).trans hα_exp)
        · rw [pacInterval_of_ne_zero _ _ _ _ hn0]
      rw [heq]; exact hcov t ht m k
  exact (measure_mono hsub).trans
    (measure_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean)
/-- **Uniform PAC coverage for `armPacRawInterval`** when `0 < δ ≤ π^2 * totalArms K / (3e^2)`. -/
theorem prob_uniformCoverageEventRaw_ge_of_delta_le (hδ : 0 < δ)
    (hδ_le : δ ≤ Real.pi ^ 2 * (totalArms K : ℝ) / (3 * Real.exp 2)) {I : Ω → ℕ → ArmIndex K}
    (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P) (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEventRaw env δ I X) :=
  one_sub_le_prob_of_measure_compl_le hδ.le
    (nullMeasurableSet_coverageAux env (fun pHat t n ↦ pacRawInterval pHat δ (totalArms K) t n)
      (measurable_pacRawInterval_left δ (totalArms K)) hI hX_meas)
    (measure_compl_uniformCoverageEventRaw_le_of_delta_le env hδ hδ_le I hX_indep hX_meas
      hX_bound hX_mean)
/-- Whenever `3 ≤ totalArms K` and `δ ∈ (0, 1]`, `armPacRawInterval` has coverage `≥ 1 - δ`. -/
theorem prob_uniformCoverageEventRaw_ge_of_three_le_totalArms (hK3 : 3 ≤ totalArms K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {I : Ω → ℕ → ArmIndex K}
    (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P) (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEventRaw env δ I X) := by
  have hexp_lt_pi : Real.exp 2 < Real.pi ^ 2 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.pi_gt_three, Real.exp_pos 1]
  have hδ_le : δ ≤ Real.pi ^ 2 * (totalArms K : ℝ) / (3 * Real.exp 2) := by
    have : (3 : ℝ) ≤ totalArms K := by exact_mod_cast hK3
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg Real.pi]
  exact prob_uniformCoverageEventRaw_ge_of_delta_le env hδ0 hδ_le hI hX_indep hX_meas
    hX_bound hX_mean
end CoverageBounds

/-- Uniform arm-count specialization `K = fun _ ↦ K₀` (`totalArms = M * K₀`) of coverage. -/
theorem prob_uniformCoverageEvent_const_arms_ge {M K₀ : ℕ} [NeZero M] [NeZero K₀]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (env : MultiBanditEnv M (fun _ : Fin M ↦ K₀)) {δ : ℝ} (hδ : 0 < δ)
    {I : Ω → ℕ → ArmIndex (fun _ : Fin M ↦ K₀)} (hI : ∀ s, AEMeasurable (fun ω ↦ I ω s) P)
    {X : (m : Fin M) → Fin K₀ → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEvent env δ I X) :=
  prob_uniformCoverageEvent_ge env hδ hI hX_indep hX_meas hX_bound hX_mean
/-- Sharpness witness at `M = 1, K = 2, δ = 19 / 20`: `armPacRawInterval` fails at `t = 1`. -/
theorem exists_prob_uniformCoverageEventRaw_lt_one_sub_delta :
    ∃ (env : MultiBanditEnv 1 (fun _ : Fin 1 ↦ 2)) (I : Unit → ℕ → ArmIndex (fun _ : Fin 1 ↦ 2))
      (X : (m : Fin 1) → Fin 2 → ℕ → Unit → ℝ), env.IsUnitBounded ∧
      (∀ s, Measurable fun ω ↦ I ω s) ∧ (∀ m k, iIndepFun (X m k) (Measure.dirac ())) ∧
      (∀ m k s, Measurable (X m k s)) ∧
      (∀ m k s, ∀ᵐ ω ∂(Measure.dirac ()), X m k s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m k s, (Measure.dirac ())[X m k s] = env.mean m k) ∧
      (Measure.dirac ()).real (uniformCoverageEventRaw env (19 / 20) I X) < 1 - 19 / 20 := by
  let env : MultiBanditEnv 1 (fun _ : Fin 1 ↦ 2) :=
    ⟨1, zero_le_one, fun _ _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let I : Unit → ℕ → ArmIndex (fun _ : Fin 1 ↦ 2) := fun _ _ ↦ ⟨0, 0⟩
  let X : (m : Fin 1) → Fin 2 → ℕ → Unit → ℝ := fun _ _ _ _ ↦ 1
  refine ⟨env, I, X, env.isUnitBounded_iff.mpr rfl, fun _ ↦ measurable_const, ?_,
    fun _ _ _ ↦ measurable_const, fun _ _ _ ↦ .of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ _ _ ↦ by simp [env, X], ?_⟩
  · intro m k; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases h1 : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · rw [(by ext; simpa [X] using h1 : (⋂ i ∈ S, X m k i ⁻¹' sets i) = Set.univ),
        measure_univ, Finset.prod_eq_one]; intro i hi
      rw [(by ext; simp [X, h1 i hi] : X m k i ⁻¹' sets i = Set.univ), measure_univ]
    · push Not at h1; obtain ⟨i₀, hi₀, hnot⟩ := h1
      rw [(by ext; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_forall, X]; exact ⟨i₀, hi₀, hnot⟩ : (⋂ i ∈ S, X m k i ⁻¹' sets i) = ∅),
        measure_empty, eq_comm]
      exact Finset.prod_eq_zero hi₀
        (by rw [(by ext; simp [X, hnot] : X m k i₀ ⁻¹' sets i₀ = ∅), measure_empty])
  · have hempty : uniformCoverageEventRaw env (19 / 20) I X = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro hcov
      have h1 := hcov 1 le_rfl 0 1
      have hp0 : pullCount (I ω) 1 0 1 = 0 := by simp [pullCount_succ, I]
      rw [armPacRawInterval_def, empiricalMean_def, hp0, sampleMean_zero, totalArms_const] at h1
      have hbeta_lt : pacBetaAdapt (19 / 20) (1 * 2) 1 0 < 1 := by
        rw [Nat.one_mul, pacBetaAdapt_zero_samples, pacAlphaAdapt_def]; push_cast
        set q := 2 / (6 * (19 / 20 : ℝ) / (Real.pi ^ 2 * 2 * 1 ^ 2))
        have hq_lt : q < Real.exp 2 := by
          rw [(by simp only [q]; field_simp; ring : q = (40 / 57 : ℝ) * Real.pi ^ 2),
            show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
          nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.exp_one_gt_d9]
        have hlog_lt : Real.log q / 2 < 1 := by
          linarith [(Real.log_lt_log (by have := Real.pi_pos; positivity) hq_lt).trans_eq
            (Real.log_exp 2)]
        rcases le_or_gt (Real.log q / 2) 0 with hnp | hp
        · rw [Real.sqrt_eq_zero_of_nonpos hnp]; exact zero_lt_one
        · exact (Real.sqrt_lt_sqrt hp.le hlog_lt).trans_eq Real.sqrt_one
      have : (pacRawInterval 0 (19 / 20) (1 * 2) 1 0).2 < 1 :=
        min_lt_of_right_lt (by simpa using hbeta_lt)
      have : env.mean 0 1 = 1 := rfl; linarith [h1.2]
    rw [hempty, measureReal_empty]; norm_num
/-! ### 4. Confidence-Interval Separation Stopping Rule and PAC Guarantees -/
section StoppingDefs
variable {M : ℕ} {K : Fin M → ℕ} {Ω : Type*}
/-- Confidence-interval separation condition `∀ m k, k ≠ kHat m → U m k ≤ L m (kHat m)`. -/
def IsSeparatedAt (L U : (m : Fin M) → Fin (K m) → ℝ) (kHat : (m : Fin M) → Fin (K m)) : Prop :=
  ∀ m : Fin M, ∀ k : Fin (K m), k ≠ kHat m → U m k ≤ L m (kHat m)
@[simp, grind =] theorem isSeparatedAt_iff (L U : (m : Fin M) → Fin (K m) → ℝ)
    (kHat : (m : Fin M) → Fin (K m)) : IsSeparatedAt L U kHat ↔
      ∀ m : Fin M, ∀ k : Fin (K m), k ≠ kHat m → U m k ≤ L m (kHat m) := by rfl
/-- When `1 < K m` for all `m`, `IsSeparatedAt` is equivalent to `max_{k ≠ kHat m} U m k ≤ L`. -/
theorem isSeparatedAt_iff_sup'_erase_le (hK : ∀ m, 1 < K m)
    (L U : (m : Fin M) → Fin (K m) → ℝ) (kHat : (m : Fin M) → Fin (K m)) :
    IsSeparatedAt L U kHat ↔ ∀ m : Fin M,
      (Finset.univ.erase (kHat m)).sup' ((Finset.erase_nonempty (Finset.mem_univ (kHat m))).mpr
        (Finset.univ_nontrivial_iff.mpr
          ⟨⟨0, Nat.zero_lt_of_lt (hK m)⟩, ⟨1, hK m⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩))
        (fun k ↦ U m k) ≤ L m (kHat m) := by
  simp only [isSeparatedAt_iff, Finset.sup'_le_iff, Finset.mem_erase, Finset.mem_univ, and_true]
/-- Deterministic optimality on a covered round under `IsSeparatedAt`. -/
theorem mem_optimalArms_of_isSeparatedAt [∀ m, NeZero (K m)] (env : MultiBanditEnv M K)
    {L U : (m : Fin M) → Fin (K m) → ℝ} {kHat : (m : Fin M) → Fin (K m)}
    (hcov : ∀ m k, env.mean m k ∈ Set.Icc (L m k) (U m k)) (hsep : IsSeparatedAt L U kHat)
    (m : Fin M) : kHat m ∈ env.optimalArms m := by
  rw [env.mem_optimalArms_iff_forall_le]; intro k; rcases eq_or_ne k (kHat m) with rfl | hne; · rfl
  exact ((hcov m k).2.trans (hsep m k hne)).trans (hcov m (kHat m)).1
/-- Under simultaneous coverage and `IsSeparatedAt`, `env.simpleRegret kHat = 0`. -/
theorem simpleRegret_eq_zero_of_isSeparatedAt [NeZero M] [∀ m, NeZero (K m)]
    (env : MultiBanditEnv M K) {L U : (m : Fin M) → Fin (K m) → ℝ}
    {kHat : (m : Fin M) → Fin (K m)} (hcov : ∀ m k, env.mean m k ∈ Set.Icc (L m k) (U m k))
    (hsep : IsSeparatedAt L U kHat) : env.simpleRegret kHat = 0 :=
  (env.simpleRegret_eq_zero_iff kHat).mpr (mem_optimalArms_of_isSeparatedAt env hcov hsep)
/-- Event on which stopping time `τ` halts at `τ ω ≥ 1` satisfying `IsSeparatedAt`. -/
def pacSeparatedStopEvent (L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ)
    (kHat : Ω → ℕ → (m : Fin M) → Fin (K m)) (τ : Ω → ℕ) : Set Ω :=
  {ω | 1 ≤ τ ω ∧ IsSeparatedAt (L ω (τ ω)) (U ω (τ ω)) (kHat ω (τ ω))}
@[simp, grind =] theorem mem_pacSeparatedStopEvent_iff (L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ)
    (kHat : Ω → ℕ → (m : Fin M) → Fin (K m)) (τ : Ω → ℕ) (ω : Ω) :
    ω ∈ pacSeparatedStopEvent L U kHat τ ↔
      1 ≤ τ ω ∧ IsSeparatedAt (L ω (τ ω)) (U ω (τ ω)) (kHat ω (τ ω)) := by rfl
/-- Canonical first-hitting PAC stopping time (`Nat.find` if separated at `t ≥ 1`, else `0`). -/
noncomputable def pacStoppingTime (L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ)
    (kHat : Ω → ℕ → (m : Fin M) → Fin (K m)) (ω : Ω) : ℕ :=
  @dite _ (∃ t, 1 ≤ t ∧ IsSeparatedAt (L ω t) (U ω t) (kHat ω t)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)
/-- If separation occurs at some `t ≥ 1`, `pacStoppingTime` lies in `pacSeparatedStopEvent`. -/
theorem mem_pacSeparatedStopEvent_pacStoppingTime {L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ}
    {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)} {ω : Ω}
    (hex : ∃ t, 1 ≤ t ∧ IsSeparatedAt (L ω t) (U ω t) (kHat ω t)) :
    ω ∈ pacSeparatedStopEvent L U kHat (pacStoppingTime L U kHat) := by
  rw [mem_pacSeparatedStopEvent_iff, pacStoppingTime, dite_eq_left hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex
/-- Minimality of `pacStoppingTime`: if separation holds at `t ≥ 1`, `pacStoppingTime ≤ t`. -/
theorem pacStoppingTime_le {L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ}
    {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)} {ω : Ω} {t : ℕ}
    (ht : 1 ≤ t) (hsep : IsSeparatedAt (L ω t) (U ω t) (kHat ω t)) :
    pacStoppingTime L U kHat ω ≤ t := by
  have hex : ∃ s, 1 ≤ s ∧ IsSeparatedAt (L ω s) (U ω s) (kHat ω s) := ⟨t, ht, hsep⟩
  rw [pacStoppingTime, dite_eq_left hex]
  exact @Nat.find_min' _ (Classical.decPred _) hex t ⟨ht, hsep⟩
/-- When separation never occurs at any round `t ≥ 1`, `pacStoppingTime` evaluates to `0`. -/
theorem pacStoppingTime_eq_zero_of_not_exists {L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ}
    {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)} {ω : Ω}
    (hnot : ¬∃ t, 1 ≤ t ∧ IsSeparatedAt (L ω t) (U ω t) (kHat ω t)) :
    pacStoppingTime L U kHat ω = 0 := by rw [pacStoppingTime, dite_eq_right hnot]
/-- Measurability of `pacStoppingTime` when `L`, `U`, and `kHat` are round-wise measurable. -/
theorem measurable_pacStoppingTime [MeasurableSpace Ω]
    {L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ} {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)}
    (hL : ∀ t m k, Measurable fun ω ↦ L ω t m k) (hU : ∀ t m k, Measurable fun ω ↦ U ω t m k)
    (hkHat : ∀ t m, Measurable fun ω ↦ kHat ω t m) : Measurable (pacStoppingTime L U kHat) := by
  have hsep_meas : ∀ t : ℕ, MeasurableSet {ω | IsSeparatedAt (L ω t) (U ω t) (kHat ω t)} :=
    fun t ↦ (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun j ↦
      (hkHat t m (measurableSet_singleton j)).compl.union
        (Finset.measurableSet_biInter (Finset.univ.erase j) fun k _ ↦
          measurableSet_le (hU t m k) (hL t m j))).congr <| by
      ext ω; simp only [isSeparatedAt_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h m k hk ↦ (h m (kHat ω t m)).resolve_left (not_not.mpr rfl) k hk,
        fun h m j ↦ by by_cases hj : kHat ω t m = j; exacts [Or.inr (hj ▸ h m), Or.inl hj]⟩
  refine measurable_to_countable' fun n ↦ ?_; rcases n with _ | n
  · refine (MeasurableSet.iInter fun r ↦ (hsep_meas (r + 1)).compl).congr <| by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      refine ⟨fun hall ↦ pacStoppingTime_eq_zero_of_not_exists fun ⟨t, ht, hsep⟩ ↦ ?_,
        fun h0 r hsep ↦ by
          have := (mem_pacSeparatedStopEvent_pacStoppingTime ⟨r + 1, by omega, hsep⟩).1; omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩; exact hall r hsep
  · refine ((hsep_meas (n + 1)).inter (Finset.measurableSet_biInter (Finset.Ico 1 (n + 1))
      fun t _ ↦ (hsep_meas t).compl)).congr <| by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_Ico, Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hsep, hall⟩ ↦ le_antisymm (pacStoppingTime_le (by omega) hsep) ?_, fun hτ ↦ ?_⟩
      · have hmem := mem_pacSeparatedStopEvent_pacStoppingTime ⟨n + 1, by omega, hsep⟩
        by_contra hlt; push Not at hlt
        exact hall (pacStoppingTime L U kHat ω) ⟨hmem.1, hlt⟩ hmem.2
      · have hex : ∃ t, 1 ≤ t ∧ IsSeparatedAt (L ω t) (U ω t) (kHat ω t) := by
          by_contra hnot; have := pacStoppingTime_eq_zero_of_not_exists hnot; omega
        have hmem := mem_pacSeparatedStopEvent_pacStoppingTime hex
        rw [mem_pacSeparatedStopEvent_iff, hτ] at hmem
        exact ⟨hmem.2, fun t ⟨ht1, _⟩ hsept ↦ by have := pacStoppingTime_le ht1 hsept; omega⟩
private theorem prob_exists_notMem_optimalArms_le_of_compl_le [∀ m, NeZero (K m)]
    [MeasurableSpace Ω] {P : Measure Ω} (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 ≤ δ)
    {L U : Ω → ℕ → (m : Fin M) → Fin (K m) → ℝ}
    (hcov_le : P {ω | ∀ t, 1 ≤ t → ∀ m k, env.mean m k ∈ Set.Icc (L ω t m k) (U ω t m k)}ᶜ ≤
      ENNReal.ofReal δ) (kHat : Ω → ℕ → (m : Fin M) → Fin (K m)) (τ : Ω → ℕ)
    (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent L U kHat τ) :
    P.real {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ := by
  have hnull : P (pacSeparatedStopEvent L U kHat τ)ᶜ = 0 := ae_iff.mp hstop
  have hsub : {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ⊆
      {ω | ∀ t, 1 ≤ t → ∀ m k, env.mean m k ∈ Set.Icc (L ω t m k) (U ω t m k)}ᶜ ∪
        (pacSeparatedStopEvent L U kHat τ)ᶜ := fun ω ⟨m, hnot⟩ ↦ by
    by_cases hS : ω ∈ pacSeparatedStopEvent L U kHat τ
    · exact Or.inl fun hcov ↦ hnot (mem_optimalArms_of_isSeparatedAt env (hcov (τ ω) hS.1) hS.2 m)
    · exact Or.inr hS
  have hm : P {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ ENNReal.ofReal δ :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by simpa [hnull] using hcov_le))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hδ)
end StoppingDefs
section StoppingGuarantees
variable {M : ℕ} {K : Fin M → ℕ} [NeZero M] [∀ m, NeZero (K m)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (env : MultiBanditEnv M K) {δ : ℝ} (I : Ω → ℕ → ArmIndex K)
  {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
/-- **Stopped PAC error bound**: recommending a suboptimal arm on separation has prob `≤ δ`. -/
theorem prob_stopped_exists_notMem_optimalArms_le (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (kHat : Ω → ℕ → (m : Fin M) → Fin (K m)) (τ : Ω → ℕ) :
    P.real {ω | ω ∈ pacSeparatedStopEvent (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
        (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ ∧
      ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ := by
  refine (measureReal_mono (s₂ := (uniformCoverageEvent env δ I X)ᶜ) ?_ (measure_ne_top P _)).trans
    (prob_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean)
  exact fun ω ⟨⟨hτ1, hsep⟩, m, hnot⟩ hcov ↦
    hnot (mem_optimalArms_of_isSeparatedAt env (hcov (τ ω) hτ1) hsep m)
/-- **Fixed-confidence PAC familywise error guarantee** under almost-sure separation stopping. -/
theorem pac_prob_exists_notMem_optimalArms_le (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) (kHat : Ω → ℕ → (m : Fin M) → Fin (K m))
    (τ : Ω → ℕ) (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ) :
    P.real {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ :=
  prob_exists_notMem_optimalArms_le_of_compl_le env hδ.le
    (measure_compl_uniformCoverageEvent_le env hδ I hX_indep hX_meas hX_bound hX_mean) kHat τ hstop
/-- **Fixed-confidence PAC average probability of error bound**: `env.avgProbError P J ≤ δ`. -/
theorem pac_avgProbError_le (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) (kHat : Ω → ℕ → (m : Fin M) → Fin (K m))
    (τ : Ω → ℕ) (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ) :
    env.avgProbError P (fun ω ↦ kHat ω (τ ω)) ≤ δ :=
  (env.avgProbError_le_prob_exists_notMem_optimalArms P (fun ω ↦ kHat ω (τ ω))).trans
    (pac_prob_exists_notMem_optimalArms_le env I hδ hX_indep hX_meas hX_bound hX_mean kHat τ hstop)
/-- **Fixed-confidence zero-simple-regret guarantee**: `1 - δ ≤ P.real {simpleRegret = 0}`. -/
theorem pac_prob_simpleRegret_eq_zero_ge (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)} {τ : Ω → ℕ}
    (hJ : ∀ m, Measurable fun ω ↦ kHat ω (τ ω) m)
    (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ) :
    1 - δ ≤ P.real {ω | env.simpleRegret (kHat ω (τ ω)) = 0} := by
  let E : Set Ω := {ω | env.simpleRegret (kHat ω (τ ω)) = 0}
  have hE_meas : MeasurableSet E := (MeasurableSet.iInter fun m ↦
    hJ m (MeasurableSet.of_discrete (s := (env.optimalArms m : Set (Fin (K m)))))).congr
      (by ext; simp [E, env.simpleRegret_eq_zero_iff])
  have herr := pac_prob_exists_notMem_optimalArms_le env I hδ hX_indep hX_meas hX_bound hX_mean
    kHat τ hstop
  rw [← (by ext; simp [E, env.simpleRegret_eq_zero_iff] :
    Eᶜ = {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m}), probReal_compl_eq_one_sub hE_meas] at herr
  linarith
/-- **Fixed-confidence expected simple regret bound**: `expectedSimpleRegret ≤ env.bound * δ`. -/
theorem pac_expectedSimpleRegret_le (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    {kHat : Ω → ℕ → (m : Fin M) → Fin (K m)} {τ : Ω → ℕ}
    (hJ : ∀ m, Measurable fun ω ↦ kHat ω (τ ω) m)
    (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat τ) :
    env.expectedSimpleRegret P (fun ω ↦ kHat ω (τ ω)) ≤ env.bound * δ :=
  (env.expectedSimpleRegret_le_bound_mul_avgProbError P hJ).trans <| mul_le_mul_of_nonneg_left
    (pac_avgProbError_le env I hδ hX_indep hX_meas hX_bound hX_mean kHat τ hstop) env.bound_nonneg
/-- Specialization of `pac_prob_exists_notMem_optimalArms_le` to `pacStoppingTime`. -/
theorem pacStoppingTime_prob_exists_notMem_optimalArms_le (hδ : 0 < δ)
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) (kHat : Ω → ℕ → (m : Fin M) → Fin (K m))
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt (fun m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun m k ↦ (armPacInterval δ I X ω t m k).2) (kHat ω t)) :
    let τ := pacStoppingTime (fun ω t m k ↦ (armPacInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ I X ω t m k).2) kHat
    P.real {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ :=
  pac_prob_exists_notMem_optimalArms_le env I hδ hX_indep hX_meas hX_bound hX_mean kHat _
    (hhalt.mono fun _ hex ↦ mem_pacSeparatedStopEvent_pacStoppingTime hex)
/-- Fixed-confidence PAC familywise error bound using `armPacRawInterval` under bounded `δ`. -/
theorem pacRaw_prob_exists_notMem_optimalArms_le_of_delta_le (hδ : 0 < δ)
    (hδ_le : δ ≤ Real.pi ^ 2 * (totalArms K : ℝ) / (3 * Real.exp 2))
    (hX_indep : ∀ m k, iIndepFun (X m k) P) (hX_meas : ∀ m k s, AEMeasurable (X m k s) P)
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) (kHat : Ω → ℕ → (m : Fin M) → Fin (K m))
    (τ : Ω → ℕ) (hstop : ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent
      (fun ω t m k ↦ (armPacRawInterval δ I X ω t m k).1)
      (fun ω t m k ↦ (armPacRawInterval δ I X ω t m k).2) kHat τ) :
    P.real {ω | ∃ m, kHat ω (τ ω) m ∉ env.optimalArms m} ≤ δ :=
  prob_exists_notMem_optimalArms_le_of_compl_le env hδ.le
    (measure_compl_uniformCoverageEventRaw_le_of_delta_le env hδ hδ_le I hX_indep hX_meas
      hX_bound hX_mean) kHat τ hstop
end StoppingGuarantees
end Papers.arxiv_2507_00451
