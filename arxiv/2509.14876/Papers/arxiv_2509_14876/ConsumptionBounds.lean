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

public import Papers.arxiv_2509_14876.CapitalBounds
public import Papers.arxiv_2509_14876.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation

/-!
# Consumption Bounds for the Ramsey–Allee Model

Formalization of Section 3.2 (`\label{ss:bound-cons}`, Lemma 3.2 `\label{c(t)-lowerbound-infty}`)
of `arXiv:2509.14876v1`:
- Upper bounds on consumption via capital comparison (`perCapitaOutput_eq_sub_add`,
  `consumption_le_perCapitaOutput`, `consumption_le_solowUpper`,
  `consumption_le_perCapitaOutput_regime_one`..`three`).
- Explicit exponential integral formula for consumption (`consumption_eq_exp_on`,
  `consumption_eq_exp`) and concavity-based lower bounds (`consumption_lower_bound_of_le_on`,
  `consumption_lower_bound_of_le`, `capital_le_max_solowSteadyState_on`,
  `capital_le_max_solowSteadyState_lt_M`).
- Asymptotic decay of the consumption lower bound (`consumption_lower_bound_tendsto_zero_on`,
  `consumption_lower_bound_tendsto_zero`, `consumption_lower_bound_tendsto_zero_of_steadyState`,
  `consumption_lower_bound_tendsto_zero_of_abs_le`, and regime lower bounds
  `consumption_lower_bound_regime_one`..`three`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Section 3.2: Bounds for Consumption -/

/-- Shared exponential-decay sandwich helper on `[T, ∞)`. -/
private theorem tendsto_zero_of_exp_decay_tail {f : ℝ → ℝ} {T C γ : ℝ} (hγ : 0 < γ)
    (hnonneg : ∀ t ≥ T, 0 ≤ f t) (hle : ∀ t ≥ T, f t ≤ C * Real.exp (-γ * (t - T))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_exp_neg_mul_sub hγ T).const_mul C)
    ((eventually_ge_atTop T).mono hnonneg) ((eventually_ge_atTop T).mono hle)

/-- Output-allocation identity `f(k(t)) = (f(k(t)) - c(t)) + c(t)`. -/
theorem perCapitaOutput_eq_sub_add (P : NeoclassicalProduction) (k c : ℝ → ℝ) (t : ℝ) :
    perCapitaOutput P (k t) = (perCapitaOutput P (k t) - c t) + c t :=
  (sub_add_cancel _ _).symm

/-- Monotone upper bound `c(t) ≤ f(k₂(t))` whenever per-capita investment `f(k(t)) - c(t)` is
nonnegative and `0 ≤ k(t) ≤ k₂(t)`. -/
theorem consumption_le_perCapitaOutput {P : NeoclassicalProduction} {k c k₂ : ℝ → ℝ} {t : ℝ}
    (hinv : c t ≤ perCapitaOutput P (k t)) (hk_nonneg : 0 ≤ k t) (hk_le : k t ≤ k₂ t) :
    c t ≤ perCapitaOutput P (k₂ t) :=
  hinv.trans ((strictMonoOn_perCapitaOutput P).monotoneOn hk_nonneg (hk_nonneg.trans hk_le) hk_le)

/-- Direct half-line upper bound `c(t) ≤ f(k²(t))` on `[t₀, ∞)` via comparison with a
Solow–Allee upper capital trajectory `k²(t)` whenever `c(t) ≤ f(k(t))` on `[t₀, ∞)` and
`k(t₀) ≤ k²(t₀)`. -/
theorem consumption_le_solowUpper {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c k₂ L : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀) (hsol : IsSolowAlleeSolOn P R A k₂ L t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t)) (hinit : k t₀ ≤ k₂ t₀) :
    ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k₂ t) := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with ⟨_, _, _, hk_pos, _, _, _⟩
  have hk_le := capital_le_solowUpper hram hsol hinit
  exact fun t ht ↦ consumption_le_perCapitaOutput (hinv t ht) (hk_pos t ht).le (hk_le t ht)

/-- Shared consumption upper-bound helper against a constant-growth-rate Solow–Swan capital
trajectory `k_ν(t)`. -/
private theorem consumption_le_constSolow_of_le {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k c L k_nu : ℝ → ℝ} {ν t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀) (hconst : IsConstSolowSolOn P R ν k_nu t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t))
    (hnu : ∀ t ≥ t₀, ν ≤ alleeGrowthRate A (L t)) (hinit : k t₀ ≤ k_nu t₀) :
    ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k_nu t) := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with
    ⟨hL, hkC, _, hk_pos, hc_nonneg, hk', _⟩
  rcases (isConstSolowSolOn_iff P R ν k_nu t₀).mp hconst with ⟨hknuC, hknu_pos, hknu'⟩
  have hqC : ContinuousOn (fun t ↦ R.δ + alleeGrowthRate A (L t)) (Ici t₀) :=
    continuousOn_const.add (continuousOn_alleeGrowthRate hL)
  have hk_le : ∀ t ≥ t₀, k t ≤ k_nu t :=
    solow_type_ode_comparison hkC hknuC hk_pos hknu_pos hqC hc_nonneg hk' hknu'
      (fun t ht ↦ add_le_add_right (hnu t ht.le) R.δ) hinit
  exact fun t ht ↦ consumption_le_perCapitaOutput (hinv t ht) (hk_pos t ht).le (hk_le t ht)

/-- **Consumption upper bound in `L₀ ∈ (0, N)`**: `c(t) ≤ f(k_{-r}(t))` on `[t₀, ∞)`. -/
theorem consumption_le_perCapitaOutput_regime_one {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k c L k_neg_r : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t)) (h0_lt : L t₀ < A.N)
    (hconst : IsConstSolowSolOn P R (-A.r) k_neg_r t₀) (hinit : k t₀ ≤ k_neg_r t₀) :
    ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k_neg_r t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram).1
  obtain ⟨hn_bounds, _, _, _⟩ := alleeGrowthRate_of_lt_N hL h0_lt
  exact consumption_le_constSolow_of_le hram hconst hinv (fun t ht ↦ (hn_bounds t ht).1.le) hinit

/-- **Consumption upper bound in `L₀ ∈ (N, M)`**: `c(t) ≤ f(k_0(t))` on `[t₀, ∞)`. -/
theorem consumption_le_perCapitaOutput_regime_two {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k c L k_zero : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t))
    (h0_gt : A.N < L t₀) (h0_lt : L t₀ < A.M)
    (hconst : IsConstSolowSolOn P R 0 k_zero t₀) (hinit : k t₀ ≤ k_zero t₀) :
    ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k_zero t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram).1
  have hgtN := alleePopulation_gt_N_of_gt hL h0_gt
  have hltM := alleePopulation_lt_M_of_lt hL h0_lt
  exact consumption_le_constSolow_of_le hram hconst hinv
    (fun t ht ↦ (alleeGrowthRate_pos_of_Ioo (hgtN t ht) (hltM t ht)).le) hinit

/-- **Consumption upper bound in `L₀ ∈ (M, ∞)`**: `c(t) ≤ f(k_{n(t₀)}(t))` on `[t₀, ∞)`. -/
theorem consumption_le_perCapitaOutput_regime_three {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k c L k_nt0 : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t)) (h0_gt : A.M < L t₀)
    (hconst : IsConstSolowSolOn P R (alleeGrowthRate A (L t₀)) k_nt0 t₀)
    (hinit : k t₀ ≤ k_nt0 t₀) :
    ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k_nt0 t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram).1
  obtain ⟨_, _, hn_mono, _⟩ := alleeGrowthRate_of_M_lt hL h0_gt
  exact consumption_le_constSolow_of_le hram hconst hinv
    (fun t ht ↦ (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hn_mono le_rfl ht h).le))
    hinit

/-- Exact power-integral identity `L(t₀)^σ * L(t)^(-σ) = exp (-σ * ∫_{t₀}^t n(τ) dτ)`
along any Allee population trajectory. -/
private theorem alleePopulation_rpow_mul_rpow_neg {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) (σ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    (L t₀) ^ σ * (L t) ^ (-σ) =
      Real.exp (-σ * ∫ τ in t₀..t, alleeGrowthRate A (L τ)) := by
  have hL_pos : ∀ s ∈ Ici t₀, 0 < L s := ((isAlleePopulationOn_iff A L t₀).mp hL).2.2
  rw [alleePopulation_eq_exp hL t ht,
    Real.mul_rpow (hL_pos t₀ le_rfl).le (Real.exp_pos _).le, ← Real.exp_mul]
  have h1 : (L t₀) ^ σ * (L t₀) ^ (-σ) = 1 := by
    rw [← Real.rpow_add (hL_pos t₀ le_rfl), add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, h1, one_mul]; congr 1; ring

/-- Explicit exponential integral formula for consumption `c(t)` on `[t₀, ∞)`, including the
`L(t₀) ^ σ` factor. -/
theorem consumption_eq_exp_on {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} {t₀ : ℝ} (hram : IsRamseyAlleeSolOn P R A k c L t₀)
    (hct0 : 0 < c t₀) :
    ∀ t ≥ t₀, 0 < c t ∧
      c t = c t₀ * (L t₀) ^ R.σ *
        Real.exp (R.σ * ∫ τ in t₀..t, deriv (perCapitaOutput P) (k τ)) *
        Real.exp (-R.σ * (R.δ + R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with
    ⟨hL, hkC, hcC, hk_pos, _, _, hc'⟩
  let f' : ℝ → ℝ := fun τ ↦ deriv (perCapitaOutput P) (k τ)
  let n : ℝ → ℝ := fun τ ↦ alleeGrowthRate A (L τ)
  have hf'C : ContinuousOn f' (Ici t₀) :=
    P.differentiableOn_deriv.continuousOn.comp hkC (fun t ht ↦ hk_pos t ht)
  have hnC : ContinuousOn n (Ici t₀) := continuousOn_alleeGrowthRate hL
  let q : ℝ → ℝ := fun τ ↦ R.σ * (f' τ - R.ρ - R.δ - n τ)
  have hqC : ContinuousOn q (Ici t₀) :=
    continuousOn_const.mul (((hf'C.sub continuousOn_const).sub continuousOn_const).sub hnC)
  intro t ht
  have hct_eq : c t = c t₀ * Real.exp (∫ τ in t₀..t, q τ) :=
    eq_mul_exp_integral_of_hasDerivAt ht (hcC.mono Icc_subset_Ici_self)
      (hqC.mono Icc_subset_Ici_self) (fun s hs ↦ (hc' s hs.1).congr_deriv (by
        dsimp [q, f', n]; ring))
  refine ⟨by rw [hct_eq]; exact mul_pos hct0 (Real.exp_pos _), ?_⟩
  have hf'Int : IntervalIntegrable f' volume t₀ t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hf'C.mono Icc_subset_Ici_self)
  have hnInt : IntervalIntegrable n volume t₀ t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hnC.mono Icc_subset_Ici_self)
  have hq_split : (∫ τ in t₀..t, q τ) =
      R.σ * (∫ τ in t₀..t, f' τ) + (-R.σ * (R.δ + R.ρ) * (t - t₀)) +
        (-R.σ * ∫ τ in t₀..t, n τ) := by
    have hq_fun : ∀ τ, q τ = (R.σ * f' τ + -(R.σ * (R.δ + R.ρ))) + -(R.σ * n τ) := fun τ ↦ by
      dsimp [q]; ring
    have h1 : (∫ τ in t₀..t, (R.σ * f' τ + -(R.σ * (R.δ + R.ρ))) + -(R.σ * n τ)) =
        (∫ τ in t₀..t, R.σ * f' τ + -(R.σ * (R.δ + R.ρ))) + ∫ τ in t₀..t, -(R.σ * n τ) :=
      intervalIntegral.integral_add ((hf'Int.const_mul R.σ).add intervalIntegrable_const)
        (hnInt.const_mul R.σ).neg
    have h2 : (∫ τ in t₀..t, R.σ * f' τ + -(R.σ * (R.δ + R.ρ))) =
        (∫ τ in t₀..t, R.σ * f' τ) + ∫ τ in t₀..t, -(R.σ * (R.δ + R.ρ)) :=
      intervalIntegral.integral_add (hf'Int.const_mul R.σ) intervalIntegrable_const
    simp_rw [hq_fun]
    rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    ring
  rw [hct_eq, hq_split, Real.exp_add, Real.exp_add,
    ← alleePopulation_rpow_mul_rpow_neg hL R.σ ht]
  dsimp [f']; ring

/-- Explicit exponential formula for consumption `c(t)` on `[0, ∞)`, including `L(0) ^ σ`. -/
theorem consumption_eq_exp {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0) (hc0 : 0 < c 0) :
    ∀ t ≥ (0 : ℝ), 0 < c t ∧
      c t = c 0 * (L 0) ^ R.σ *
        Real.exp (R.σ * ∫ τ in (0 : ℝ)..t, deriv (perCapitaOutput P) (k τ)) *
        Real.exp (-R.σ * (R.δ + R.ρ) * t) * (L t) ^ (-R.σ) := fun t ht ↦ by
  simpa only [sub_zero] using consumption_eq_exp_on hram hc0 t ht

/-- Concavity-based exponential lower bound on consumption `c(t)` over `[t₀, ∞)` whenever
`k(t) ≤ kCap` for some `kCap > 0`. -/
theorem consumption_lower_bound_of_le_on {P : NeoclassicalProduction} {R : RamseyParams}
    {A : AlleeParams} {k c L : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀) (hct0 : 0 < c t₀)
    {kCap : ℝ} (hkCap_pos : 0 < kCap) (hk_le : ∀ t ≥ t₀, k t ≤ kCap) :
    let B := deriv (perCapitaOutput P) kCap
    ∀ t ≥ t₀,
      c t₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) ≤
        c t := by
  intro B t ht
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with ⟨hL, hkC, _, hk_pos, _, _, _⟩
  have hL_pos : ∀ s ∈ Ici t₀, 0 < L s := ((isAlleePopulationOn_iff A L t₀).mp hL).2.2
  have hf'C : ContinuousOn (fun τ ↦ deriv (perCapitaOutput P) (k τ)) (Ici t₀) :=
    P.differentiableOn_deriv.continuousOn.comp hkC (fun s hs ↦ hk_pos s hs)
  have hf'Int : IntervalIntegrable (fun τ ↦ deriv (perCapitaOutput P) (k τ)) volume t₀ t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hf'C.mono Icc_subset_Ici_self)
  have hint_le : B * (t - t₀) ≤ ∫ τ in t₀..t, deriv (perCapitaOutput P) (k τ) := by
    have hmono := intervalIntegral.integral_mono_on ht intervalIntegrable_const hf'Int
      (fun τ hτ ↦ (strictAntiOn_deriv_perCapitaOutput P).antitoneOn
        (hk_pos τ hτ.1) hkCap_pos (hk_le τ hτ.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have hexp_le : Real.exp (R.σ * B * (t - t₀)) ≤
      Real.exp (R.σ * ∫ τ in t₀..t, deriv (perCapitaOutput P) (k τ)) :=
    Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hint_le R.σ_pos.le)
  rw [(consumption_eq_exp_on hram hct0 t ht).2]
  have hpre_nonneg :
      0 ≤ c t₀ * (L t₀) ^ R.σ * Real.exp (-R.σ * (R.δ + R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) := by
    positivity [hct0, hL_pos t₀ le_rfl, hL_pos t ht]
  have hmul := mul_le_mul_of_nonneg_right hexp_le hpre_nonneg
  have hexp_comb : Real.exp (R.σ * B * (t - t₀)) * Real.exp (-R.σ * (R.δ + R.ρ) * (t - t₀)) =
      Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) := by
    rw [← Real.exp_add]; ring_nf
  have hlhs :
      c t₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) =
      Real.exp (R.σ * B * (t - t₀)) *
        (c t₀ * (L t₀) ^ R.σ * Real.exp (-R.σ * (R.δ + R.ρ) * (t - t₀)) * (L t) ^ (-R.σ)) := by
    rw [← hexp_comb]; ring
  rw [hlhs]; exact hmul.trans_eq (by ring)

/-- Concavity-based exponential lower bound on consumption `c(t)` over `[0, ∞)` whenever
`k(t) ≤ kCap` (`kCap > 0`). -/
theorem consumption_lower_bound_of_le {P : NeoclassicalProduction} {R : RamseyParams}
    {A : AlleeParams} {k c L : ℝ → ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0) {kCap : ℝ} (hkCap_pos : 0 < kCap)
    (hk_le : ∀ t ≥ (0 : ℝ), k t ≤ kCap) :
    let B := deriv (perCapitaOutput P) kCap
    ∀ t ≥ (0 : ℝ),
      c 0 * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ) ≤ c t := by
  intro B t ht
  simpa only [sub_zero] using consumption_lower_bound_of_le_on hram hc0 hkCap_pos hk_le t ht

/-- Explicit uniform upper bound `k(t) ≤ max (k(t₀)) (k*_ν)` whenever `ν ≤ alleeGrowthRate A (L t)`
on `[t₀, ∞)` and `0 < δ + ν`. -/
theorem capital_le_max_solowSteadyState_on {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams} {k c L : ℝ → ℝ} {t₀ ν : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀) (hpos : 0 < R.δ + ν)
    (hnu : ∀ t ≥ t₀, ν ≤ alleeGrowthRate A (L t)) :
    ∀ t ≥ t₀, k t ≤ max (k t₀) (solowSteadyState P R.δ ν) := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with ⟨_, hkC, _, _, hc_nonneg, hk', _⟩
  let kStar := solowSteadyState P R.δ ν
  obtain ⟨hkStar_pos, hkStar_eq⟩ := solowSteadyState_spec P hIn hpos
  let kCap := max (k t₀) kStar
  refine le_const_of_deriv_nonpos_above hkC hk' (le_max_left _ _) fun s hs hgt ↦ ?_
  have hkCap_le : kStar ≤ kCap := le_max_right _ _
  have hs_pos : 0 < k s := hkStar_pos.trans (hkCap_le.trans_lt hgt)
  have hdiv : perCapitaOutput P (k s) / k s < R.δ + ν := by
    rw [← hkStar_eq]
    exact strictAntiOn_perCapitaOutput_div P hkStar_pos hs_pos (hkCap_le.trans_lt hgt)
  have hfy : perCapitaOutput P (k s) < (R.δ + ν) * k s := (div_lt_iff₀ hs_pos).mp hdiv
  have hprod : (R.δ + ν) * k s ≤ (R.δ + alleeGrowthRate A (L s)) * k s :=
    mul_le_mul_of_nonneg_right (add_le_add_right (hnu s hs.le) R.δ) hs_pos.le
  linarith [hc_nonneg s hs.le]

/-- Explicit uniform upper bound `k(t) ≤ max (k(0)) (k*_{n_∞})` in the regimes `L(0) ∈ (0, M)`
when `δ > r`. -/
theorem capital_le_max_solowSteadyState_lt_M {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams} (hdr : A.r < R.δ)
    {k c L : ℝ → ℝ} {n_inf : ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0)
    (hL_lt : L 0 < A.M) (htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf)) :
    0 < R.δ + n_inf ∧ ∀ t ≥ (0 : ℝ), k t ≤ max (k 0) (solowSteadyState P R.δ n_inf) := by
  have hL : IsAlleePopulationOn A L 0 := ((isRamseyAlleeSolOn_iff P R A k c L 0).mp hram).1
  rcases lt_trichotomy (L 0) A.N with hltN | heqN | hgtN
  · obtain ⟨hn_bounds, _, _, htend1⟩ := alleeGrowthRate_of_lt_N hL hltN
    obtain rfl := tendsto_nhds_unique htend htend1
    exact ⟨by linarith, capital_le_max_solowSteadyState_on hIn hram (by linarith)
      (fun t ht ↦ (hn_bounds t ht).1.le)⟩
  · have hconst := alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl heqN)
    obtain rfl := tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hconst t ht).symm))
    exact ⟨by linarith [R.δ_pos], capital_le_max_solowSteadyState_on hIn hram
      (by linarith [R.δ_pos]) fun t ht ↦ (hconst t ht).ge⟩
  · have hgtN' := alleePopulation_gt_N_of_gt hL hgtN
    have hltM' := alleePopulation_lt_M_of_lt hL hL_lt
    have htend2 : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
      rcases le_or_gt (L 0) ((A.N + A.M) / 2) with hm | hm
      · exact (alleeGrowthRate_of_N_lt_le_midpoint hL hgtN hm).2.2
      · exact (alleeGrowthRate_of_midpoint_lt_lt_M hL hm hL_lt).2.2
    obtain rfl := tendsto_nhds_unique htend htend2
    exact ⟨by linarith [R.δ_pos],
      capital_le_max_solowSteadyState_on hIn hram (by linarith [R.δ_pos])
      fun t ht ↦ (alleeGrowthRate_pos_of_Ioo (hgtN' t ht) (hltM' t ht)).le⟩

/-- Helper: `f'(max k₀ k*_ν) < δ + ν` whenever `0 < k₀` and `0 < δ + ν`. -/
private theorem deriv_perCapitaOutput_max_steadyState_lt {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {δ ν k₀ : ℝ} (hk₀ : 0 < k₀) (hpos : 0 < δ + ν) :
    deriv (perCapitaOutput P) (max k₀ (solowSteadyState P δ ν)) < δ + ν := by
  let kStar := solowSteadyState P δ ν
  obtain ⟨hkStar_pos, hkStar_eq⟩ := solowSteadyState_spec P hIn hpos
  let kCap := max k₀ kStar
  have hkCap_pos : 0 < kCap := lt_max_of_lt_left hk₀
  have h1 := deriv_perCapitaOutput_lt_div P hkCap_pos
  have h2 := (strictAntiOn_perCapitaOutput_div P).antitoneOn hkStar_pos hkCap_pos (le_max_right _ _)
  linarith

/-- Convergence to `0` of the exponential consumption lower bound whenever `n(t) → n_inf` and
`B < δ + n_inf + ρ`. -/
private theorem consumption_lower_bound_tendsto_zero_of_lt {R : RamseyParams} {A : AlleeParams}
    {L : ℝ → ℝ} {t₀ n_inf B : ℝ} (hL : IsAlleePopulationOn A L t₀)
    (htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf))
    (hB_lt : B < R.δ + n_inf + R.ρ) (c₀ : ℝ) :
    Tendsto (fun t ↦
      c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
  have hnC : ContinuousOn (fun τ ↦ alleeGrowthRate A (L τ)) (Ici t₀) :=
    continuousOn_alleeGrowthRate hL
  let ε := (R.δ + n_inf + R.ρ - B) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hB_lt)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend ε hε_pos
  let T := max t₀ T₀
  have ht₀_le_T : t₀ ≤ T := le_max_left _ _
  have hn_ge : ∀ τ ≥ T, n_inf - ε ≤ alleeGrowthRate A (L τ) := fun τ hτ ↦ by
    have hmem := hT₀ τ (le_trans (le_max_right _ _) hτ)
    rw [Real.dist_eq] at hmem; linarith [(abs_lt.mp hmem).1]
  let I₀ := ∫ τ in t₀..T, alleeGrowthRate A (L τ)
  let γ := R.σ * ε
  have hγ_pos : 0 < γ := mul_pos R.σ_pos hε_pos
  let C := |c₀| * Real.exp (R.σ * (B - R.δ - R.ρ) * (T - t₀) - R.σ * I₀)
  let f : ℝ → ℝ :=
    fun t ↦ c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ)
  change Tendsto f atTop (𝓝 0)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_zero_of_exp_decay_tail (C := C) (T := T) hγ_pos (fun t _ ↦ abs_nonneg (f t))
    fun t ht ↦ ?_
  have ht₀_le_t : t₀ ≤ t := ht₀_le_T.trans ht
  have hnInt0T : IntervalIntegrable (fun τ ↦ alleeGrowthRate A (L τ)) volume t₀ T :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le ht₀_le_T]; exact hnC.mono Icc_subset_Ici_self)
  have hnIntTt : IntervalIntegrable (fun τ ↦ alleeGrowthRate A (L τ)) volume T t :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le ht]; exact hnC.mono fun x hx ↦ ht₀_le_T.trans hx.1)
  have hexp_rewrite :
      c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) =
        c₀ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀) -
          R.σ * ∫ τ in t₀..t, alleeGrowthRate A (L τ)) := by
    rw [show c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ) =
        c₀ * (Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * ((L t₀) ^ R.σ * (L t) ^ (-R.σ))) by
      ring, alleePopulation_rpow_mul_rpow_neg hL R.σ ht₀_le_t, ← Real.exp_add]
    congr 2; ring
  change |f t| ≤ C * Real.exp (-γ * (t - T))
  dsimp [f]
  rw [hexp_rewrite, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsplit : (∫ τ in t₀..t, alleeGrowthRate A (L τ)) =
      I₀ + ∫ τ in T..t, alleeGrowthRate A (L τ) :=
    (intervalIntegral.integral_add_adjacent_intervals hnInt0T hnIntTt).symm
  have hint_ge : (n_inf - ε) * (t - T) ≤ ∫ τ in T..t, alleeGrowthRate A (L τ) := by
    have h1 := intervalIntegral.integral_mono_on ht intervalIntegrable_const hnIntTt
      (fun τ hτ ↦ hn_ge τ hτ.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have hexp_le : Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀) -
      R.σ * ∫ τ in t₀..t, alleeGrowthRate A (L τ)) ≤
      Real.exp (R.σ * (B - R.δ - R.ρ) * (T - t₀) - R.σ * I₀) * Real.exp (-γ * (t - T)) := by
    rw [← Real.exp_add, hsplit]; refine Real.exp_le_exp.mpr ?_
    let J := ∫ τ in T..t, alleeGrowthRate A (L τ)
    change R.σ * (B - R.δ - R.ρ) * (t - t₀) - R.σ * (I₀ + J) ≤
        R.σ * (B - R.δ - R.ρ) * (T - t₀) - R.σ * I₀ + -γ * (t - T)
    have hmul1 : R.σ * ((n_inf - ε) * (t - T)) ≤ R.σ * J :=
      mul_le_mul_of_nonneg_left hint_ge R.σ_pos.le
    have hid : R.σ * (B - R.δ - R.ρ) * (t - t₀) - R.σ * (I₀ + J) =
        R.σ * (B - R.δ - R.ρ) * (T - t₀) - R.σ * I₀ + -γ * (t - T) +
        (R.σ * ((n_inf - ε) * (t - T)) - R.σ * J) := by dsimp [ε, γ]; ring
    linarith
  exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg c₀)).trans_eq (by dsimp [C]; ring)

/-- **Asymptotic Decay of Exponential Consumption Lower Bound (half-line form)**: if
`|n(t)| ≤ η` on `[t₀, ∞)` and `B ≤ δ - η`, then the exponential consumption lower bound
`c₀ * L(t₀)^σ * exp (σ * (B - δ - ρ) * (t - t₀)) * L(t)^(-σ)` converges to `0` as `t → ∞`. -/
theorem consumption_lower_bound_tendsto_zero_on {R : RamseyParams} {A : AlleeParams}
    {L : ℝ → ℝ} {t₀ η B : ℝ} (hL : IsAlleePopulationOn A L t₀)
    (hbound : ∀ t ≥ t₀, |alleeGrowthRate A (L t)| ≤ η) (hB : B ≤ R.δ - η) (c₀ : ℝ) :
    Tendsto (fun t ↦
      c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
  obtain ⟨n_inf, _, htend⟩ := alleePopulation_exists_tendsto hL
  have hn_ge : -η ≤ n_inf :=
    ge_of_tendsto htend (eventually_ge_atTop t₀ |>.mono fun t ht ↦ neg_le_of_abs_le (hbound t ht))
  exact consumption_lower_bound_tendsto_zero_of_lt hL htend (by linarith [R.ρ_pos]) c₀

/-- **Asymptotic Decay of Exponential Consumption Lower Bound (`t₀ = 0` form)**: if
`|n(t)| ≤ η` on `[0, ∞)` and `B ≤ δ - η`, then the consumption lower bound decays to `0` as
`t → ∞`. -/
theorem consumption_lower_bound_tendsto_zero {R : RamseyParams} {A : AlleeParams}
    {L : ℝ → ℝ} {η B : ℝ} (hL : IsAlleePopulationOn A L 0)
    (hbound : ∀ t ≥ (0 : ℝ), |alleeGrowthRate A (L t)| ≤ η) (hB : B ≤ R.δ - η) (c₀ : ℝ) :
    Tendsto (fun t ↦
      c₀ * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) :=
  by simpa only [sub_zero] using consumption_lower_bound_tendsto_zero_on hL hbound hB c₀

/-- Convergence to `0` of the consumption lower bound for the concrete steady-state bound
`B = f'(max k₀ k*_{n_∞})` whenever `n(t) → n_∞` and `δ + n_∞ > 0`. -/
theorem consumption_lower_bound_tendsto_zero_of_steadyState {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams}
    {L : ℝ → ℝ} {t₀ k₀ n_inf : ℝ} (hL : IsAlleePopulationOn A L t₀) (hk₀ : 0 < k₀)
    (htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf))
    (hpos : 0 < R.δ + n_inf) (c₀ : ℝ) :
    let B := deriv (perCapitaOutput P) (max k₀ (solowSteadyState P R.δ n_inf))
    Tendsto (fun t ↦
      c₀ * (L t₀) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - t₀)) * (L t) ^ (-R.σ))
      atTop (𝓝 0) :=
  consumption_lower_bound_tendsto_zero_of_lt hL htend
    (lt_add_of_lt_of_pos (deriv_perCapitaOutput_max_steadyState_lt hIn hk₀ hpos) R.ρ_pos) c₀

/-- **Lemma 3.2 (`\label{c(t)-lowerbound-infty}`, verbatim)**: if `|n(t)| ≤ η` for all `t ≥ 0`
and `δ > η`, then with `B = f'(max k₀ k*_{n_∞})`, both the exact consumption lower bound
(with `L₀^σ`) and the paper's printed expression `c₀ * exp(σ * (B - δ - ρ) * t) * L(t)^(-σ)`
converge to `0` as `t → +∞` without needing an extra hypothesis `B ≤ δ - η`. -/
theorem consumption_lower_bound_tendsto_zero_of_abs_le {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams}
    {L : ℝ → ℝ} {η k₀ : ℝ} (hL : IsAlleePopulationOn A L 0) (hk₀ : 0 < k₀)
    (hbound : ∀ t ≥ (0 : ℝ), |alleeGrowthRate A (L t)| ≤ η) (hη : η < R.δ) (c₀ : ℝ) :
    let n_inf : ℝ := if L 0 < A.N then -A.r else 0
    let B := deriv (perCapitaOutput P) (max k₀ (solowSteadyState P R.δ n_inf))
    Tendsto (fun t ↦
      c₀ * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) ∧
    Tendsto (fun t ↦ c₀ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
  intro n_inf B
  have hL0_pos : 0 < L 0 := alleePopulation_pos hL 0 le_rfl
  obtain ⟨n_lim, _, htend0⟩ := alleePopulation_exists_tendsto hL
  have hn_eq : n_inf = n_lim := by
    dsimp [n_inf]; split_ifs with hltN
    · exact tendsto_nhds_unique (alleeGrowthRate_of_lt_N hL hltN).2.2.2 htend0
    · rcases eq_or_lt_of_le (le_of_not_gt hltN) with hEqN | hgtN
      · exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
          fun t ht ↦ (alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl hEqN.symm) t ht).symm)) htend0
      · rcases lt_trichotomy (L 0) A.M with hltM | hEqM | hgtM
        · rcases le_or_gt (L 0) ((A.N + A.M) / 2) with hm | hm
          · exact tendsto_nhds_unique (alleeGrowthRate_of_N_lt_le_midpoint hL hgtN hm).2.2 htend0
          · exact tendsto_nhds_unique (alleeGrowthRate_of_midpoint_lt_lt_M hL hm hltM).2.2 htend0
        · exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
            fun t ht ↦ (alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inr hEqM) t ht).symm)) htend0
        · exact tendsto_nhds_unique (alleeGrowthRate_of_M_lt hL hgtM).2.2.2 htend0
  have hn_ge : -η ≤ n_lim :=
    ge_of_tendsto htend0
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ neg_le_of_abs_le (hbound t ht))
  have hB_eq : B = deriv (perCapitaOutput P) (max k₀ (solowSteadyState P R.δ n_lim)) := by
    dsimp [B]; rw [hn_eq]
  have h1 : Tendsto (fun t ↦
      c₀ * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
    rw [hB_eq]
    simpa only [sub_zero] using
      consumption_lower_bound_tendsto_zero_of_steadyState hIn hL hk₀ htend0 (by linarith) c₀
  have hLσ_pos : 0 < (L 0) ^ R.σ := rpow_pos_of_pos hL0_pos R.σ
  refine ⟨h1, ?_⟩
  simpa only [mul_zero] using (h1.const_mul ((L 0) ^ R.σ)⁻¹).congr fun t ↦ by
    field_simp [hLσ_pos.ne']

/-- **Consumption lower bound in `L(0) ∈ (0, N)`**: explicit exponential consumption lower bound
and its convergence to `0` as `t → ∞`. -/
theorem consumption_lower_bound_regime_one {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams} (hdr : A.r < R.δ)
    {k c L : ℝ → ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0) (hc0 : 0 < c 0)
    (h0_lt : L 0 < A.N) :
    let B := deriv (perCapitaOutput P) (max (k 0) (solowSteadyState P R.δ (-A.r)))
    (∀ t ≥ (0 : ℝ),
      c 0 * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ) ≤ c t) ∧
    Tendsto (fun t ↦
      c 0 * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
  intro B
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hram with ⟨hL, _, _, hk_pos, _, _, _⟩
  obtain ⟨_, _, _, htend⟩ := alleeGrowthRate_of_lt_N hL h0_lt
  obtain ⟨hpos, hk_le⟩ :=
    capital_le_max_solowSteadyState_lt_M hIn hdr hram (h0_lt.trans A.N_lt_M) htend
  have hkCap_pos : 0 < max (k 0) (solowSteadyState P R.δ (-A.r)) :=
    lt_max_of_lt_left (hk_pos 0 le_rfl)
  refine ⟨consumption_lower_bound_of_le hram hc0 hkCap_pos hk_le, ?_⟩
  simpa only [sub_zero] using
    consumption_lower_bound_tendsto_zero_of_steadyState hIn hL (hk_pos 0 le_rfl) htend hpos (c 0)

/-- **Consumption lower bound in `L(0) ∈ (N, M)`**: explicit exponential consumption lower bound
and its convergence to `0` as `t → ∞`. -/
theorem consumption_lower_bound_regime_two {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0) (hc0 : 0 < c 0)
    (h0_gt : A.N < L 0) (h0_lt : L 0 < A.M) :
    let B := deriv (perCapitaOutput P) (max (k 0) (solowSteadyState P R.δ 0))
    (∀ t ≥ (0 : ℝ),
      c 0 * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ) ≤ c t) ∧
    Tendsto (fun t ↦
      c 0 * (L 0) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * t) * (L t) ^ (-R.σ))
      atTop (𝓝 0) := by
  intro B
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hram with ⟨hL, _, _, hk_pos, _, _, _⟩
  have hgtN := alleePopulation_gt_N_of_gt hL h0_gt
  have hltM := alleePopulation_lt_M_of_lt hL h0_lt
  have htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
    rcases le_or_gt (L 0) ((A.N + A.M) / 2) with hm | hm
    · exact (alleeGrowthRate_of_N_lt_le_midpoint hL h0_gt hm).2.2
    · exact (alleeGrowthRate_of_midpoint_lt_lt_M hL hm h0_lt).2.2
  have hpos : 0 < R.δ + 0 := by linarith [R.δ_pos]
  have hk_le := capital_le_max_solowSteadyState_on hIn hram hpos
    (fun t ht ↦ (alleeGrowthRate_pos_of_Ioo (hgtN t ht) (hltM t ht)).le)
  have hkCap_pos : 0 < max (k 0) (solowSteadyState P R.δ 0) :=
    lt_max_of_lt_left (hk_pos 0 le_rfl)
  refine ⟨consumption_lower_bound_of_le hram hc0 hkCap_pos hk_le, ?_⟩
  simpa only [sub_zero] using
    consumption_lower_bound_tendsto_zero_of_steadyState hIn hL (hk_pos 0 le_rfl) htend hpos (c 0)

/-- **Consumption lower bound in `L(0) ∈ (M, ∞)`**: for `c(0) > 0`, via time-shift to `tHat ≥ 0`
where `δ + n(tHat) > 0`, explicit exponential consumption lower bound on `[tHat, ∞)` and its
convergence to `0` as `t → ∞`. -/
theorem consumption_lower_bound_regime_three {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams}
    {k c L : ℝ → ℝ} (hram : IsRamseyAlleeSolOn P R A k c L 0)
    (hc0 : 0 < c 0) (h0_gt : A.M < L 0) :
    ∃ tHat ≥ (0 : ℝ), 0 < R.δ + alleeGrowthRate A (L tHat) ∧
      let B := deriv (perCapitaOutput P)
        (max (k tHat) (solowSteadyState P R.δ (alleeGrowthRate A (L tHat))))
      (∀ t ≥ tHat,
        c tHat * (L tHat) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - tHat)) *
          (L t) ^ (-R.σ) ≤ c t) ∧
      Tendsto (fun t ↦
        c tHat * (L tHat) ^ R.σ * Real.exp (R.σ * (B - R.δ - R.ρ) * (t - tHat)) *
          (L t) ^ (-R.σ))
        atTop (𝓝 0) := by
  have hc_pos : ∀ t ≥ (0 : ℝ), 0 < c t := fun t ht ↦ (consumption_eq_exp hram hc0 t ht).1
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hram with
    ⟨hL, hkC, hcC, hk_pos, hc_nonneg, hk', hc'⟩
  rcases (isAlleePopulationOn_iff A L 0).mp hL with ⟨hLC, hL', hLpos⟩
  obtain ⟨hn_neg, _, hn_mono, hn_tend⟩ := alleeGrowthRate_of_M_lt hL h0_gt
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hn_tend R.δ R.δ_pos
  let tHat := max T₀ 1
  have htHat_pos : 0 < tHat := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htHat_nonneg : 0 ≤ tHat := htHat_pos.le
  have hpos_hat : 0 < R.δ + alleeGrowthRate A (L tHat) := by
    have hmem := hT₀ tHat (le_max_left _ _)
    rw [Real.dist_eq] at hmem; linarith [(abs_lt.mp hmem).1]
  have hsub : Ici tHat ⊆ Ici (0 : ℝ) := fun _ hs ↦ htHat_nonneg.trans hs
  have hsub_ioi : Ioi tHat ⊆ Ioi (0 : ℝ) := fun _ hs ↦ htHat_nonneg.trans_lt hs
  have hL_hat : IsAlleePopulationOn A L tHat := (isAlleePopulationOn_iff A L tHat).mpr
    ⟨hLC.mono hsub, fun s hs ↦ hL' s (hsub_ioi hs), fun s hs ↦ hLpos s (hsub hs)⟩
  have hram_hat : IsRamseyAlleeSolOn P R A k c L tHat :=
    (isRamseyAlleeSolOn_iff P R A k c L tHat).mpr
      ⟨hL_hat, hkC.mono hsub, hcC.mono hsub, fun s hs ↦ hk_pos s (hsub hs),
        fun s hs ↦ hc_nonneg s (hsub hs), fun s hs ↦ hk' s (hsub_ioi hs),
        fun s hs ↦ hc' s (hsub_ioi hs)⟩
  have hnu : ∀ t ≥ tHat, alleeGrowthRate A (L tHat) ≤ alleeGrowthRate A (L t) := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ (hn_mono htHat_nonneg (htHat_nonneg.trans ht) h).le)
  have hk_le := capital_le_max_solowSteadyState_on hIn hram_hat hpos_hat hnu
  have hkCap_pos :
      0 < max (k tHat) (solowSteadyState P R.δ (alleeGrowthRate A (L tHat))) :=
    lt_max_of_lt_left (hk_pos tHat htHat_nonneg)
  have hB_lt :
      deriv (perCapitaOutput P)
        (max (k tHat) (solowSteadyState P R.δ (alleeGrowthRate A (L tHat)))) < R.δ + 0 + R.ρ := by
    have h1 := deriv_perCapitaOutput_max_steadyState_lt hIn (hk_pos tHat htHat_nonneg) hpos_hat
    have h2 := (hn_neg tHat htHat_pos).2
    linarith [R.ρ_pos]
  exact ⟨tHat, htHat_nonneg, hpos_hat,
    consumption_lower_bound_of_le_on hram_hat (hc_pos tHat htHat_nonneg) hkCap_pos hk_le,
    consumption_lower_bound_tendsto_zero_of_lt hL_hat hn_tend hB_lt (c tHat)⟩

end Papers.arxiv_2509_14876

end
