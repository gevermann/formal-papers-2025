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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2509_14876.ExamplesCore
public import Papers.arxiv_2509_14876.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation
import Papers.arxiv_2509_14876.CapitalBounds

/-!
# Explicit Solution Producers and Non-Vacuity Witnesses for Section 3.1

Explicit constructive producers and non-degenerate joint witnesses for the three Section 3.1
capital solution predicates of Wang and Shikhman, *"Ramsey model of optimal growth with Allee
effect"* (`arXiv:2509.14876v1`), formalized under standard Lean axioms:

1. **Zero-investment lower capital trajectory (`lowerCapTraj`, `exists_lowerCapSolOn_of_allee`)**:
   For any `IsAlleePopulationOn A L t₀` and `0 < k₀`,
   `k₁(t) = k₀ * (L(t₀) / L(t)) * exp (-R.δ * (t - t₀))` solves `IsLowerCapSolOn R A k₁ L t₀`
   with `k₁(t₀) = k₀`.
2. **Constant-growth-rate Solow–Swan trajectory (`constSolowHalfCap`,
   `exists_constSolowSolOn_cobbDouglas_half`)**:
   Explicit Bernoulli solution `k(t) = u(t) ^ 2` for square-root Cobb–Douglas production
   `f(k) = √k` across all signs of `R.δ + ν`.
3. **Solow–Allee capital trajectory (`solowAlleeHalfCap`,
   `exists_solowAlleeSolOn_cobbDouglas_half`)**:
   Explicit integrating-factor Bernoulli solution `k₂(t) = u(t) ^ 2` with
   `μ(t) = exp ((R.δ / 2) * (t - t₀)) * √(L(t))` along any `IsAlleePopulationOn A L t₀`.
4. **Joint non-vacuity witnesses**:
   Non-constant, non-degenerate witnesses instantiating `solowAllee_regime_one`,
   `solowAllee_regime_two`, `solowAllee_regime_three`, `solowAllee_tendsto_atTop_of_le`, and
   `lowerCap_tendsto_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Zero-Investment Lower Capital Trajectory -/

/-- Explicit zero-investment lower capital trajectory
`k₁(t) = k₀ * (L(t₀) / L(t)) * exp (-R.δ * (t - t₀))` on `[t₀, ∞)`. -/
@[expose] def lowerCapTraj (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ t : ℝ) : ℝ :=
  k₀ * (L t₀ / L t) * Real.exp (-R.δ * (t - t₀))

/-- Definitional equation for `lowerCapTraj`. -/
theorem lowerCapTraj_def (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ : ℝ) :
    lowerCapTraj R L t₀ k₀ = fun t ↦ k₀ * (L t₀ / L t) * Real.exp (-R.δ * (t - t₀)) := rfl

/-- Pointwise evaluation of `lowerCapTraj`. -/
@[simp, grind =]
theorem lowerCapTraj_apply (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ t : ℝ) :
    lowerCapTraj R L t₀ k₀ t = k₀ * (L t₀ / L t) * Real.exp (-R.δ * (t - t₀)) := rfl

/-- Initial value `lowerCapTraj R L t₀ k₀ t₀ = k₀` whenever `L t₀ ≠ 0`. -/
theorem lowerCapTraj_self (R : RamseyParams) {L : ℝ → ℝ} {t₀ k₀ : ℝ} (hL₀ : L t₀ ≠ 0) :
    lowerCapTraj R L t₀ k₀ t₀ = k₀ := by
  rw [lowerCapTraj_apply, div_self hL₀, sub_self, mul_zero, Real.exp_zero, mul_one, mul_one]

/-- The explicit trajectory `lowerCapTraj R L t₀ k₀` solves `IsLowerCapSolOn R A k₁ L t₀`
whenever `IsAlleePopulationOn A L t₀` and `0 < k₀`. -/
theorem isLowerCapSolOn_lowerCapTraj (R : RamseyParams) (A : AlleeParams)
    {L : ℝ → ℝ} {t₀ k₀ : ℝ} (hL : IsAlleePopulationOn A L t₀) (hk₀ : 0 < k₀) :
    IsLowerCapSolOn R A (lowerCapTraj R L t₀ k₀) L t₀ := by
  obtain ⟨hLC, hL', hL_pos⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  rw [isLowerCapSolOn_iff]
  refine ⟨hL, ?_, ?_, ?_⟩
  · rw [lowerCapTraj_def]
    exact (continuousOn_const.mul
      (continuousOn_const.div hLC fun t ht ↦ (hL_pos t ht).ne')).mul
      (by fun_prop : Continuous fun t ↦ Real.exp (-R.δ * (t - t₀))).continuousOn
  · intro t ht
    rw [lowerCapTraj_apply]
    have hL₀ := hL_pos t₀ le_rfl
    have hLt := hL_pos t ht
    positivity
  · intro t ht
    have hLt_pos : 0 < L t := hL_pos t ht.le
    have hInv : HasDerivAt (fun s ↦ k₀ * (L t₀ * (L s)⁻¹))
        (k₀ * (L t₀ * (-(L t * alleeGrowthRate A (L t)) / L t ^ 2))) t :=
      (((hL' t ht).inv hLt_pos.ne').const_mul (L t₀)).const_mul k₀
    have hExp : HasDerivAt (fun s ↦ Real.exp (-R.δ * (s - t₀)))
        (-R.δ * Real.exp (-R.δ * (t - t₀))) t :=
      (((hasDerivAt_id t).sub_const t₀).const_mul (-R.δ)).exp.congr_deriv (by simp; ring)
    refine ((hInv.mul hExp).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
      ?_
    · simp only [Pi.mul_apply, lowerCapTraj_apply, div_eq_mul_inv]
    · rw [lowerCapTraj_apply]
      field_simp [hLt_pos.ne']
      ring

/-- Existence of a zero-investment lower capital solution `IsLowerCapSolOn R A k₁ L t₀` with
`k₁ t₀ = k₀ > 0` for any Allee population trajectory `L` on `[t₀, ∞)`. -/
theorem exists_lowerCapSolOn_of_allee (R : RamseyParams) (A : AlleeParams) {L : ℝ → ℝ}
    {t₀ k₀ : ℝ} (hL : IsAlleePopulationOn A L t₀) (hk₀ : 0 < k₀) :
    ∃ k₁ : ℝ → ℝ, IsLowerCapSolOn R A k₁ L t₀ ∧ k₁ t₀ = k₀ :=
  ⟨lowerCapTraj R L t₀ k₀, isLowerCapSolOn_lowerCapTraj R A hL hk₀,
    lowerCapTraj_self R (alleePopulation_pos hL t₀ le_rfl).ne'⟩

/-! ## Constant-Growth-Rate Solow–Swan Trajectory (`α = 1 / 2`) -/

private theorem perCapitaOutput_half_sq {u : ℝ} (hu : 0 < u) :
    perCapitaOutput (cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)) (u ^ 2) = u := by
  rw [perCapitaOutput_cobbDouglas_of_nonneg (1 / 2) (by norm_num) (by norm_num) (sq_nonneg u),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]

/-- Explicit constant-growth-rate Solow–Swan trajectory `k(t)` on `[t₀, ∞)` for square-root
Cobb–Douglas production `f(k) = √k` starting at `k(t₀) = k₀ > 0`. -/
@[expose] def constSolowHalfCap (R : RamseyParams) (ν t₀ k₀ t : ℝ) : ℝ :=
  (if R.δ + ν = 0 then Real.sqrt k₀ + (t - t₀) / 2
   else (Real.sqrt k₀ - 1 / (R.δ + ν)) * Real.exp (-((R.δ + ν) / 2) * (t - t₀)) +
     1 / (R.δ + ν)) ^ 2

/-- Definitional equation for `constSolowHalfCap`. -/
theorem constSolowHalfCap_def (R : RamseyParams) (ν t₀ k₀ : ℝ) :
    constSolowHalfCap R ν t₀ k₀ = fun t ↦
      (if R.δ + ν = 0 then Real.sqrt k₀ + (t - t₀) / 2
       else (Real.sqrt k₀ - 1 / (R.δ + ν)) * Real.exp (-((R.δ + ν) / 2) * (t - t₀)) +
         1 / (R.δ + ν)) ^ 2 := rfl

/-- Pointwise evaluation of `constSolowHalfCap`. -/
@[simp, grind =]
theorem constSolowHalfCap_apply (R : RamseyParams) (ν t₀ k₀ t : ℝ) :
    constSolowHalfCap R ν t₀ k₀ t =
      (if R.δ + ν = 0 then Real.sqrt k₀ + (t - t₀) / 2
       else (Real.sqrt k₀ - 1 / (R.δ + ν)) * Real.exp (-((R.δ + ν) / 2) * (t - t₀)) +
         1 / (R.δ + ν)) ^ 2 := rfl

/-- Initial value `constSolowHalfCap R ν t₀ k₀ t₀ = k₀` whenever `0 < k₀`. -/
theorem constSolowHalfCap_self (R : RamseyParams) (ν t₀ : ℝ) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    constSolowHalfCap R ν t₀ k₀ t₀ = k₀ := by
  rw [constSolowHalfCap_apply]
  split_ifs <;> simp [Real.sq_sqrt hk₀.le]

private theorem constSolowHalfSqrt_pos (m t₀ k₀ : ℝ) (hk₀ : 0 < k₀) :
    ∀ t ≥ t₀, 0 < if m = 0 then Real.sqrt k₀ + (t - t₀) / 2
      else (Real.sqrt k₀ - 1 / m) * Real.exp (-(m / 2) * (t - t₀)) + 1 / m := by
  intro t ht
  have hs₀ : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀
  split_ifs with hm
  · linarith
  · set E : ℝ := Real.exp (-(m / 2) * (t - t₀))
    have hE_pos : 0 < E := Real.exp_pos _
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hE_ge : 1 ≤ E :=
        Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))
      have hinv_pos : 0 < 1 / (-m) := one_div_pos.mpr (neg_pos.mpr hm_neg)
      have heq : (Real.sqrt k₀ - 1 / m) * E + 1 / m =
          Real.sqrt k₀ * E + (1 / (-m)) * (E - 1) := by field_simp [hm]; ring
      nlinarith
    · exact absurd rfl hm
    · have hE_le : E ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht))
      have hinv_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
      have heq : (Real.sqrt k₀ - 1 / m) * E + 1 / m =
          Real.sqrt k₀ * E + (1 / m) * (1 - E) := by ring
      nlinarith

/-- The explicit trajectory `constSolowHalfCap R ν t₀ k₀` solves the constant-growth-rate
Solow–Swan ODE on `[t₀, ∞)` for square-root Cobb–Douglas production `f(k) = √k`. -/
theorem isConstSolowSolOn_constSolowHalfCap (R : RamseyParams) (ν t₀ : ℝ) {k₀ : ℝ}
    (hk₀ : 0 < k₀) :
    IsConstSolowSolOn (cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)) R ν
      (constSolowHalfCap R ν t₀ k₀) t₀ := by
  let m : ℝ := R.δ + ν
  let u : ℝ → ℝ := fun t ↦ if m = 0 then Real.sqrt k₀ + (t - t₀) / 2
    else (Real.sqrt k₀ - 1 / m) * Real.exp (-(m / 2) * (t - t₀)) + 1 / m
  have hu_pos : ∀ t ∈ Ici t₀, 0 < u t := fun t ht ↦ constSolowHalfSqrt_pos m t₀ k₀ hk₀ t ht
  have huC : Continuous u := by
    by_cases hm : m = 0
    · rw [show u = fun t ↦ Real.sqrt k₀ + (t - t₀) / 2 by ext t; dsimp [u]; split_ifs; rfl]
      fun_prop
    · rw [show u = fun t ↦ (Real.sqrt k₀ - 1 / m) * Real.exp (-(m / 2) * (t - t₀)) + 1 / m by
        ext t; dsimp [u]; split_ifs; rfl]
      fun_prop
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (1 / 2 - (m / 2) * u t) t := fun t ↦ by
    by_cases hm : m = 0
    · rw [show u = fun s ↦ Real.sqrt k₀ + (s - t₀) / 2 by ext s; dsimp [u]; split_ifs; rfl]
      refine ((((hasDerivAt_id t).sub_const t₀).div_const 2).const_add (Real.sqrt k₀)).congr_deriv
        ?_
      simp [hm]
    · rw [show u = fun s ↦ (Real.sqrt k₀ - 1 / m) * Real.exp (-(m / 2) * (s - t₀)) + 1 / m by
        ext s; dsimp [u]; split_ifs; rfl]
      have hExp : HasDerivAt (fun s ↦ Real.exp (-(m / 2) * (s - t₀)))
          (-(m / 2) * Real.exp (-(m / 2) * (t - t₀))) t :=
        (((hasDerivAt_id t).sub_const t₀).const_mul (-(m / 2))).exp.congr_deriv (by simp; ring)
      refine ((hExp.const_mul (Real.sqrt k₀ - 1 / m)).add_const (1 / m)).congr_deriv ?_
      field_simp [hm]; ring
  have hk_eq : constSolowHalfCap R ν t₀ k₀ = fun t ↦ u t ^ 2 := by
    ext t; rw [constSolowHalfCap_apply]
  rw [isConstSolowSolOn_iff, hk_eq]
  refine ⟨(huC.pow 2).continuousOn, fun t ht ↦ sq_pos_of_pos (hu_pos t ht), fun t ht ↦ ?_⟩
  rw [perCapitaOutput_half_sq (hu_pos t ht.le)]
  refine ((hu_deriv t).pow 2).congr_deriv ?_
  change 2 * u t ^ 1 * (1 / 2 - (m / 2) * u t) = u t - m * u t ^ 2
  ring

/-- Existence of a constant-growth-rate Solow–Swan solution `IsConstSolowSolOn` for
square-root Cobb–Douglas production `f(k) = √k` starting at `k t₀ = k₀ > 0`. -/
theorem exists_constSolowSolOn_cobbDouglas_half (R : RamseyParams) (ν t₀ k₀ : ℝ)
    (hk₀ : 0 < k₀) :
    ∃ k : ℝ → ℝ,
      IsConstSolowSolOn (cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)) R ν k t₀ ∧
        k t₀ = k₀ :=
  ⟨constSolowHalfCap R ν t₀ k₀, isConstSolowSolOn_constSolowHalfCap R ν t₀ hk₀,
    constSolowHalfCap_self R ν t₀ hk₀⟩

/-! ## Solow–Allee Capital Trajectory (`α = 1 / 2`) -/

/-- Explicit Solow–Allee capital trajectory `k₂(t)` on `[t₀, ∞)` for square-root Cobb–Douglas
production `f(k) = √k` with `k₂(t₀) = k₀ > 0` along an Allee population trajectory `L`. -/
@[expose] def solowAlleeHalfCap (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ t : ℝ) : ℝ :=
  let μ : ℝ → ℝ := fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)) * Real.sqrt (L s)
  ((μ t)⁻¹ * (μ t₀ * Real.sqrt k₀ + (1 / 2) * ∫ s in t₀..t, μ s)) ^ 2

/-- Definitional equation for `solowAlleeHalfCap`. -/
theorem solowAlleeHalfCap_def (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ : ℝ) :
    solowAlleeHalfCap R L t₀ k₀ = fun t ↦
      let μ : ℝ → ℝ := fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)) * Real.sqrt (L s)
      ((μ t)⁻¹ * (μ t₀ * Real.sqrt k₀ + (1 / 2) * ∫ s in t₀..t, μ s)) ^ 2 := rfl

/-- Pointwise evaluation of `solowAlleeHalfCap`. -/
@[simp, grind =]
theorem solowAlleeHalfCap_apply (R : RamseyParams) (L : ℝ → ℝ) (t₀ k₀ t : ℝ) :
    solowAlleeHalfCap R L t₀ k₀ t =
      let μ : ℝ → ℝ := fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)) * Real.sqrt (L s)
      ((μ t)⁻¹ * (μ t₀ * Real.sqrt k₀ + (1 / 2) * ∫ s in t₀..t, μ s)) ^ 2 := rfl

/-- Initial value `solowAlleeHalfCap R L t₀ k₀ t₀ = k₀` whenever `0 < L t₀` and `0 < k₀`. -/
theorem solowAlleeHalfCap_self (R : RamseyParams) {L : ℝ → ℝ} {t₀ k₀ : ℝ}
    (hL₀ : 0 < L t₀) (hk₀ : 0 < k₀) :
    solowAlleeHalfCap R L t₀ k₀ t₀ = k₀ := by
  rw [solowAlleeHalfCap_apply]
  simp only [intervalIntegral.integral_same, mul_zero, add_zero]
  have hμ₀ : Real.exp ((R.δ / 2) * (t₀ - t₀)) * Real.sqrt (L t₀) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (Real.sqrt_pos.mpr hL₀).ne'
  rw [inv_mul_cancel_left₀ hμ₀, Real.sq_sqrt hk₀.le]

private theorem solowAlleeMu_hasDerivAt (R : RamseyParams) (A : AlleeParams)
    {L : ℝ → ℝ} (t₀ : ℝ) {t : ℝ} (hL' : HasDerivAt L (L t * alleeGrowthRate A (L t)) t)
    (hLt : 0 < L t) :
    HasDerivAt (fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)) * Real.sqrt (L s))
      (((R.δ + alleeGrowthRate A (L t)) / 2) *
        (Real.exp ((R.δ / 2) * (t - t₀)) * Real.sqrt (L t))) t := by
  have hExp : HasDerivAt (fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)))
      ((R.δ / 2) * Real.exp ((R.δ / 2) * (t - t₀))) t :=
    (((hasDerivAt_id t).sub_const t₀).const_mul (R.δ / 2)).exp.congr_deriv (by simp; ring)
  have hSqrt : HasDerivAt (fun s ↦ Real.sqrt (L s))
      ((L t * alleeGrowthRate A (L t)) / (2 * Real.sqrt (L t))) t :=
    hL'.sqrt hLt.ne'
  have hsq : Real.sqrt (L t) * Real.sqrt (L t) = L t := Real.mul_self_sqrt hLt.le
  have hsq_ne : Real.sqrt (L t) ≠ 0 := (Real.sqrt_pos.mpr hLt).ne'
  have hdiv : (L t * alleeGrowthRate A (L t)) / (2 * Real.sqrt (L t)) =
      (alleeGrowthRate A (L t) / 2) * Real.sqrt (L t) := by
    calc (L t * alleeGrowthRate A (L t)) / (2 * Real.sqrt (L t))
        = (Real.sqrt (L t) * Real.sqrt (L t) * alleeGrowthRate A (L t)) /
            (2 * Real.sqrt (L t)) := by rw [hsq]
      _ = (alleeGrowthRate A (L t) / 2) * Real.sqrt (L t) := by
          field_simp [hsq_ne]
  refine (hExp.mul hSqrt).congr_deriv ?_
  rw [hdiv]
  ring

/-- The explicit trajectory `solowAlleeHalfCap R L t₀ k₀` solves the Solow–Allee ODE on `[t₀, ∞)`
for square-root Cobb–Douglas production `f(k) = √k`. -/
theorem isSolowAlleeSolOn_solowAlleeHalfCap (R : RamseyParams) (A : AlleeParams)
    {L : ℝ → ℝ} {t₀ k₀ : ℝ} (hL : IsAlleePopulationOn A L t₀) (hk₀ : 0 < k₀) :
    IsSolowAlleeSolOn (cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)) R A
      (solowAlleeHalfCap R L t₀ k₀) L t₀ := by
  obtain ⟨hLC, hL', hL_pos⟩ := (isAlleePopulationOn_iff A L t₀).mp hL
  let μ : ℝ → ℝ := fun s ↦ Real.exp ((R.δ / 2) * (s - t₀)) * Real.sqrt (L s)
  have hμ_pos : ∀ t ∈ Ici t₀, 0 < μ t := fun t ht ↦
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hL_pos t ht))
  have hμC : ContinuousOn μ (Ici t₀) :=
    (by fun_prop : Continuous fun t ↦ Real.exp ((R.δ / 2) * (t - t₀))).continuousOn.mul hLC.sqrt
  let μ_ext : ℝ → ℝ := fun s ↦ μ (max s t₀)
  have hμextC : Continuous μ_ext :=
    hμC.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s t₀
  have hIext_deriv : ∀ t : ℝ, HasDerivAt (fun r ↦ ∫ s in t₀..r, μ_ext s) (μ_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hμextC.intervalIntegrable t₀ t)
      (hμextC.stronglyMeasurableAtFilter volume (𝓝 t)) hμextC.continuousAt
  have hIextC : Continuous (fun r ↦ ∫ s in t₀..r, μ_ext s) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hIext_deriv r).continuousAt
  have hI_eq : ∀ t ∈ Ici t₀, (∫ s in t₀..t, μ s) = ∫ s in t₀..t, μ_ext s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; dsimp only [μ_ext]; rw [max_eq_left hs.1]
  have hIC : ContinuousOn (fun t ↦ ∫ s in t₀..t, μ s) (Ici t₀) :=
    hIextC.continuousOn.congr hI_eq
  have hI_deriv : ∀ t ∈ Ioi t₀, HasDerivAt (fun r ↦ ∫ s in t₀..r, μ s) (μ t) t := by
    intro t ht
    have hev : (fun r ↦ ∫ s in t₀..r, μ s) =ᶠ[𝓝 t] fun r ↦ ∫ s in t₀..r, μ_ext s :=
      eventually_nhds_iff.mpr ⟨Ioi t₀, fun r hr ↦ hI_eq r (le_of_lt hr), isOpen_Ioi, ht⟩
    have hdt := (hIext_deriv t).congr_of_eventuallyEq hev
    rwa [show μ_ext t = μ t by simp [μ_ext, max_eq_left (le_of_lt ht)]] at hdt
  let u : ℝ → ℝ := fun t ↦ (μ t)⁻¹ * (μ t₀ * Real.sqrt k₀ + (1 / 2) * ∫ s in t₀..t, μ s)
  have hu_pos : ∀ t ∈ Ici t₀, 0 < u t := fun t ht ↦ by
    have hint_nn : 0 ≤ ∫ s in t₀..t, μ s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ (hμ_pos s hs.1).le
    have hμ₀_pos : 0 < μ t₀ := hμ_pos t₀ le_rfl
    have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀
    exact mul_pos (inv_pos.mpr (hμ_pos t ht)) (by positivity)
  have huC : ContinuousOn u (Ici t₀) :=
    (hμC.inv₀ fun t ht ↦ (hμ_pos t ht).ne').mul
      (continuousOn_const.add (continuousOn_const.mul hIC))
  have hu_deriv : ∀ t ∈ Ioi t₀,
      HasDerivAt u (1 / 2 - ((R.δ + alleeGrowthRate A (L t)) / 2) * u t) t := by
    intro t ht
    have hμt_ne : μ t ≠ 0 := (hμ_pos t ht.le).ne'
    have hμd := solowAlleeMu_hasDerivAt R A t₀ (hL' t ht) (hL_pos t ht.le)
    have hnum_d : HasDerivAt (fun r ↦ μ t₀ * Real.sqrt k₀ + (1 / 2) * ∫ s in t₀..r, μ s)
        ((1 / 2) * μ t) t :=
      ((hI_deriv t ht).const_mul (1 / 2)).const_add (μ t₀ * Real.sqrt k₀) |>.congr_deriv (by ring)
    refine ((hμd.inv hμt_ne).mul hnum_d).congr_deriv ?_
    have hsq_ne : Real.sqrt (L t) ≠ 0 := (Real.sqrt_pos.mpr (hL_pos t ht.le)).ne'
    dsimp only [Pi.inv_apply, u, μ]; field_simp [hμt_ne, hsq_ne]; ring
  have hk_eq : solowAlleeHalfCap R L t₀ k₀ = fun t ↦ u t ^ 2 := by
    ext t; rw [solowAlleeHalfCap_apply]
  rw [isSolowAlleeSolOn_iff, hk_eq]
  refine ⟨hL, huC.pow 2, fun t ht ↦ sq_pos_of_pos (hu_pos t ht), fun t ht ↦ ?_⟩
  rw [perCapitaOutput_half_sq (hu_pos t ht.le)]
  exact ((hu_deriv t ht).pow 2).congr_deriv (by ring)

/-- Existence of a Solow–Allee solution `IsSolowAlleeSolOn` for square-root Cobb–Douglas
production `f(k) = √k` starting at `k₂ t₀ = k₀ > 0` along any Allee population trajectory. -/
theorem exists_solowAlleeSolOn_cobbDouglas_half (R : RamseyParams) (A : AlleeParams)
    {L : ℝ → ℝ} {t₀ k₀ : ℝ} (hL : IsAlleePopulationOn A L t₀) (hk₀ : 0 < k₀) :
    ∃ k₂ : ℝ → ℝ,
      IsSolowAlleeSolOn (cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)) R A k₂ L t₀ ∧
        k₂ t₀ = k₀ :=
  ⟨solowAlleeHalfCap R L t₀ k₀, isSolowAlleeSolOn_solowAlleeHalfCap R A hL hk₀,
    solowAlleeHalfCap_self R (alleePopulation_pos hL t₀ le_rfl) hk₀⟩

/-! ## Joint Non-Vacuity Witnesses for Section 3.1 Theorems -/

private theorem alleeClosedForm_hasDerivAt {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (c t : ℝ) (hu : 0 < 1 + c * Real.exp (-A.r * t)) :
    HasDerivAt (fun τ ↦ 1 + s * (1 + c * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ))
      ((1 + s * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) *
        alleeGrowthRate A (1 + s * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ))) t := by
  let u : ℝ → ℝ := fun τ ↦ 1 + c * Real.exp (-A.r * τ)
  have hu_d : HasDerivAt u (-c * A.r * Real.exp (-A.r * t)) t :=
    (((((hasDerivAt_id t).const_mul (-A.r)).exp).const_mul c).const_add 1).congr_deriv
      (by simp; ring)
  have hp_d := (hasDerivAt_const t (1 : ℝ)).add
    ((hu_d.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hu.ne')).const_mul s)
  refine hp_d.congr_deriv ?_
  set w : ℝ := (u t) ^ (-1 / 2 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hu _
  have hw2 : w ^ 2 = (u t)⁻¹ := by
    rw [sq, ← Real.rpow_add hu, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hu_pow : (u t) ^ (-1 / 2 - 1 : ℝ) = w ^ 3 := by
    rw [show (-1 / 2 - 1 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hu,
      Real.rpow_neg_one, ← hw2]
    ring
  have hcexp : c * Real.exp (-A.r * t) = (w ^ 2)⁻¹ - 1 := by
    have : u t - 1 = c * Real.exp (-A.r * t) := by dsimp [u]; ring
    rw [← this, hw2, inv_inv]
  change 0 + s * (-c * A.r * Real.exp (-A.r * t) * (-1 / 2 : ℝ) * (u t) ^ (-1 / 2 - 1 : ℝ)) =
    (1 + s * w) * alleeGrowthRate A (1 + s * w)
  rw [alleeGrowthRate_apply, hN, hM, hu_pow,
    show -c * A.r * Real.exp (-A.r * t) = -A.r * (c * Real.exp (-A.r * t)) by ring, hcexp]
  field_simp [hw_pos.ne']
  rcases hs with rfl | rfl <;> ring

private def subthresholdAllee (A : AlleeParams) (t : ℝ) : ℝ :=
  1 - (1 + 3 * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)

private theorem subthresholdAllee_isSol {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    IsAlleePopulationOn A (subthresholdAllee A) 0 ∧
      subthresholdAllee A 0 = 1 / 2 ∧
      subthresholdAllee A 0 < A.N ∧
      subthresholdAllee A 0 ≠ subthresholdAllee A 1 := by
  let L := subthresholdAllee A
  let u : ℝ → ℝ := fun t ↦ 1 + 3 * Real.exp (-A.r * t)
  have hu_gt1 : ∀ t ≥ (0 : ℝ), 1 < u t := fun t _ ↦
    lt_add_of_pos_right 1 (mul_pos (by norm_num) (Real.exp_pos _))
  have hL_pos : ∀ t ∈ Ici (0 : ℝ), 0 < L t := fun t ht ↦ by
    have hx := hu_gt1 t (mem_Ici.mp ht)
    have hpow : (u t) ^ (-1 / 2 : ℝ) < 1 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by linarith), inv_lt_one_iff₀]
      right
      simpa using Real.one_lt_rpow hx (by norm_num : (0 : ℝ) < 1 / 2)
    change 0 < 1 - (u t) ^ (-1 / 2 : ℝ)
    linarith
  have hLC : ContinuousOn L (Ici 0) :=
    continuousOn_const.sub ((by fun_prop : Continuous u).continuousOn.rpow_const
      fun t ht ↦ Or.inl (by linarith [hu_gt1 t (mem_Ici.mp ht)]))
  have hL_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt L (L t * alleeGrowthRate A (L t)) t := by
    intro t ht
    have hu_pos : 0 < u t := by linarith [hu_gt1 t (mem_Ioi.mp ht).le]
    have hd := alleeClosedForm_hasDerivAt hN hM (Or.inr rfl) 3 t hu_pos
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · change 1 - (1 + 3 * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ) =
        1 + -1 * (1 + 3 * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ)
      ring
    · rw [show 1 + -1 * (1 + 3 * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ) = L t by
        dsimp [L, subthresholdAllee]; ring]
  have hL_sol : IsAlleePopulationOn A L 0 :=
    (isAlleePopulationOn_iff A L 0).mpr ⟨hLC, hL_deriv, hL_pos⟩
  have hL0 : L 0 = 1 / 2 := by
    have h4 : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    change 1 - (1 + 3 * Real.exp (-A.r * 0)) ^ (-1 / 2 : ℝ) = 1 / 2
    simp only [mul_zero, Real.exp_zero, mul_one]
    norm_num [h4]
  have hL0_lt : L 0 < A.N := by rw [hL0, hN]; norm_num
  have hL_ne : L 0 ≠ L 1 :=
    (strictAntiOn_alleePopulation_of_lt_N hL_sol hL0_lt le_rfl zero_le_one zero_lt_one).ne'
  exact ⟨hL_sol, hL0, hL0_lt, hL_ne⟩

/-- Joint non-vacuity witness instantiating `solowAllee_regime_one` on `cobbDouglasProd (1 / 2)`
and a non-constant sub-threshold Allee trajectory `L`, with `L 0 ≠ L 1`, `k₂ 0 ≠ k₂ 1`, and
`k_neg_r 0 ≠ k_neg_r 1`. -/
theorem exists_solowAllee_regime_one_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k₂ L k_neg_r : ℝ → ℝ),
      HasInadaConditions P ∧ A.r < R.δ ∧
      IsSolowAlleeSolOn P R A k₂ L 0 ∧ L 0 < A.N ∧
      IsConstSolowSolOn P R (-A.r) k_neg_r 0 ∧ k₂ 0 ≤ k_neg_r 0 ∧
      Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ (-A.r))) ∧
      (∀ t ≥ (0 : ℝ), k₂ t ≤ k_neg_r t) ∧
      L 0 ≠ L 1 ∧ k₂ 0 ≠ k₂ 1 ∧ k_neg_r 0 ≠ k_neg_r 1 := by
  let P := cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)
  let R : RamseyParams := ⟨1 / 4, 3 / 4, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L := subthresholdAllee A
  let k₂ := solowAlleeHalfCap R L 0 9
  let k_neg_r := constSolowHalfCap R (-A.r) 0 9
  have hIn : HasInadaConditions P :=
    hasInadaConditions_cobbDouglas (1 / 2) (by norm_num) (by norm_num)
  have hdr : A.r < R.δ := by norm_num [A, R]
  obtain ⟨hL_sol, _, hL0_lt, hL_ne⟩ := subthresholdAllee_isSol (A := A) rfl rfl
  have hk₂_sol : IsSolowAlleeSolOn P R A k₂ L 0 :=
    isSolowAlleeSolOn_solowAlleeHalfCap R A hL_sol (by norm_num)
  have hconst_sol : IsConstSolowSolOn P R (-A.r) k_neg_r 0 :=
    isConstSolowSolOn_constSolowHalfCap R (-A.r) 0 (by norm_num)
  have hk₂_0 : k₂ 0 = 9 :=
    solowAlleeHalfCap_self R (alleePopulation_pos hL_sol 0 le_rfl) (by norm_num)
  have hk_neg_0 : k_neg_r 0 = 9 := constSolowHalfCap_self R (-A.r) 0 (by norm_num)
  obtain ⟨htend, hle⟩ := solowAllee_regime_one hIn hdr hk₂_sol hL0_lt hconst_sol (by linarith)
  have hk_neg_1_lt : k_neg_r 1 < 9 := by
    dsimp only [k_neg_r]
    rw [constSolowHalfCap_apply]
    have hm_ne : R.δ + -A.r ≠ 0 := by norm_num [R, A]
    split_ifs with hzero
    · exact absurd hzero hm_ne
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hm_eq : R.δ + -A.r = 1 / 2 := by norm_num [R, A]
    have hval : (Real.sqrt 9 - 1 / (R.δ + -A.r)) * Real.exp (-((R.δ + -A.r) / 2) * (1 - 0)) +
        1 / (R.δ + -A.r) = Real.exp (-1 / 4) + 2 := by
      rw [hs9, hm_eq, show -(1 / 2 / 2 : ℝ) * (1 - 0) = -1 / 4 by norm_num]
      ring
    rw [hval]
    have hexp_pos : 0 < Real.exp (-1 / 4) := Real.exp_pos _
    have hexp_lt : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have hk₂_ne : k₂ 0 ≠ k₂ 1 := by linarith [hle 1 zero_le_one]
  have hk_neg_ne : k_neg_r 0 ≠ k_neg_r 1 := by linarith
  exact ⟨P, R, A, k₂, L, k_neg_r, hIn, hdr, hk₂_sol, hL0_lt, hconst_sol, by linarith,
    htend, hle, hL_ne, hk₂_ne, hk_neg_ne⟩

/-- Joint non-vacuity witness instantiating `solowAllee_tendsto_atTop_of_le` (`R.δ ≤ A.r` and
`L 0 < A.N`) on `cobbDouglasProd (1 / 2)` and a non-constant Allee trajectory `L`, with
`L 0 ≠ L 1` and `k₂ 0 ≠ k₂ 1`. -/
theorem exists_solowAllee_tendsto_atTop_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams) (k₂ L : ℝ → ℝ),
      R.δ ≤ A.r ∧ IsSolowAlleeSolOn P R A k₂ L 0 ∧ L 0 < A.N ∧
      Tendsto k₂ atTop atTop ∧ L 0 ≠ L 1 ∧ k₂ 0 ≠ k₂ 1 := by
  let P := cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)
  let R : RamseyParams := ⟨1 / 4, 1 / 4, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L := subthresholdAllee A
  let k₂ := solowAlleeHalfCap R L 0 1
  have hdr : R.δ ≤ A.r := by norm_num [R, A]
  obtain ⟨hL_sol, hL0, hL0_lt, hL_ne⟩ := subthresholdAllee_isSol (A := A) rfl rfl
  have hk₂_sol : IsSolowAlleeSolOn P R A k₂ L 0 :=
    isSolowAlleeSolOn_solowAlleeHalfCap R A hL_sol one_pos
  have htend : Tendsto k₂ atTop atTop := solowAllee_tendsto_atTop_of_le hdr hk₂_sol hL0_lt
  obtain ⟨_, hk₂C, hk₂_pos, hk₂'⟩ := (isSolowAlleeSolOn_iff P R A k₂ L 0).mp hk₂_sol
  have hn_anti := (alleeGrowthRate_of_lt_N hL_sol hL0_lt).2.2.1
  have hn0 : alleeGrowthRate A (L 0) = -3 / 8 := by
    change A.r * (1 - subthresholdAllee A 0 / A.M) * (subthresholdAllee A 0 / A.N - 1) = -3 / 8
    rw [hL0]
    norm_num [A]
  have hk₂_mono : StrictMonoOn k₂ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hk₂C fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hk₂' t ht).deriv]
    have hnt : alleeGrowthRate A (L t) ≤ -3 / 8 :=
      hn0 ▸ (hn_anti le_rfl ht.le ht).le
    have hrate : R.δ + alleeGrowthRate A (L t) < 0 := by
      have hd : R.δ = 1 / 4 := rfl
      rw [hd]
      linarith
    have hf_pos : 0 < perCapitaOutput P (k₂ t) := perCapitaOutput_pos P (hk₂_pos t ht.le)
    have hmul_neg : (R.δ + alleeGrowthRate A (L t)) * k₂ t < 0 :=
      mul_neg_of_neg_of_pos hrate (hk₂_pos t ht.le)
    linarith
  have hk₂_ne : k₂ 0 ≠ k₂ 1 := (hk₂_mono le_rfl zero_le_one zero_lt_one).ne
  exact ⟨P, R, A, k₂, L, hdr, hk₂_sol, hL0_lt, htend, hL_ne, hk₂_ne⟩

/-- Joint non-vacuity witness instantiating `lowerCap_tendsto_zero` (`A.r < R.δ`) on a
non-constant Allee trajectory `L`, with `L 0 ≠ L 1` and `k₁ 0 ≠ k₁ 1`. -/
theorem exists_lowerCap_tendsto_zero_witness :
    ∃ (R : RamseyParams) (A : AlleeParams) (k₁ L : ℝ → ℝ),
      A.r < R.δ ∧ IsLowerCapSolOn R A k₁ L 0 ∧ Tendsto k₁ atTop (𝓝 0) ∧
      L 0 ≠ L 1 ∧ k₁ 0 ≠ k₁ 1 := by
  let R : RamseyParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L := subthresholdAllee A
  let k₁ := lowerCapTraj R L 0 1
  have hdr : A.r < R.δ := by norm_num [A, R]
  obtain ⟨hL_sol, _, hL0_lt, hL_ne⟩ := subthresholdAllee_isSol (A := A) rfl rfl
  have hk₁_sol : IsLowerCapSolOn R A k₁ L 0 :=
    isLowerCapSolOn_lowerCapTraj R A hL_sol one_pos
  have htend : Tendsto k₁ atTop (𝓝 0) := lowerCap_tendsto_zero hk₁_sol hdr
  obtain ⟨_, hk₁C, hk₁_pos, hk₁'⟩ := (isLowerCapSolOn_iff R A k₁ L 0).mp hk₁_sol
  have hn_bounds := (alleeGrowthRate_of_lt_N hL_sol hL0_lt).1
  have hk₁_anti : StrictAntiOn k₁ (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hk₁C fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hk₁' t ht).deriv]
    have hnt : -A.r < alleeGrowthRate A (L t) := (hn_bounds t ht.le).1
    have hrate : 0 < R.δ + alleeGrowthRate A (L t) := by
      have hr : A.r = 1 / 4 := rfl
      have hd : R.δ = 1 := rfl
      linarith
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hrate) (hk₁_pos t ht.le)
  have hk₁_ne : k₁ 0 ≠ k₁ 1 := (hk₁_anti le_rfl zero_le_one zero_lt_one).ne'
  exact ⟨R, A, k₁, L, hdr, hk₁_sol, htend, hL_ne, hk₁_ne⟩

private theorem constSolowHalfCap_lt_of_gt_inv {R : RamseyParams} {ν t₀ k₀ t : ℝ}
    (hk₀ : 0 < k₀) (hm : 0 < R.δ + ν) (hinv : 1 / (R.δ + ν) < Real.sqrt k₀) (ht : t₀ < t) :
    constSolowHalfCap R ν t₀ k₀ t < k₀ := by
  rw [constSolowHalfCap_apply]
  split_ifs with hzero
  · exact absurd hzero hm.ne'
  set E : ℝ := Real.exp (-((R.δ + ν) / 2) * (t - t₀))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_lt : E < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hm)) (sub_pos.mpr ht))
  have h1E_pos : 0 < 1 - E := sub_pos.mpr hE_lt
  have hs_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀
  have h1m_pos : 0 < 1 / (R.δ + ν) := one_div_pos.mpr hm
  set u : ℝ := (Real.sqrt k₀ - 1 / (R.δ + ν)) * E + 1 / (R.δ + ν)
  have hu_eq : u = Real.sqrt k₀ * E + (1 / (R.δ + ν)) * (1 - E) := by dsimp [u]; ring
  have hu_pos : 0 < u := by
    rw [hu_eq]
    exact add_pos (mul_pos hs_pos hE_pos) (mul_pos h1m_pos h1E_pos)
  have hu_lt : u < Real.sqrt k₀ := by
    rw [hu_eq]
    have hmul : (1 / (R.δ + ν)) * (1 - E) < Real.sqrt k₀ * (1 - E) :=
      mul_lt_mul_of_pos_right hinv h1E_pos
    have hsum : Real.sqrt k₀ * E + Real.sqrt k₀ * (1 - E) = Real.sqrt k₀ := by ring
    linarith
  have hsq_lt : u ^ 2 < (Real.sqrt k₀) ^ 2 := by nlinarith
  rwa [Real.sq_sqrt hk₀.le] at hsq_lt

private def intermediateAllee (A : AlleeParams) (t : ℝ) : ℝ :=
  1 + (1 + Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)

private theorem intermediateAllee_isSol {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    IsAlleePopulationOn A (intermediateAllee A) 0 ∧
      A.N < intermediateAllee A 0 ∧
      intermediateAllee A 0 < A.M ∧
      intermediateAllee A 0 ≠ intermediateAllee A 1 := by
  let L := intermediateAllee A
  let u : ℝ → ℝ := fun t ↦ 1 + Real.exp (-A.r * t)
  have hu_gt1 : ∀ t : ℝ, 1 < u t := fun t ↦ lt_add_of_pos_right 1 (Real.exp_pos _)
  have hw_Ioo : ∀ t : ℝ, 0 < (u t) ^ (-1 / 2 : ℝ) ∧ (u t) ^ (-1 / 2 : ℝ) < 1 := fun t ↦ by
    have hu_pos : 0 < u t := by linarith [hu_gt1 t]
    have hw_pos : 0 < (u t) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hw_lt : (u t) ^ (-1 / 2 : ℝ) < 1 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu_pos.le, inv_lt_one_iff₀]
      right
      simpa using Real.one_lt_rpow (hu_gt1 t) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨hw_pos, hw_lt⟩
  have hL_Ioo : ∀ t : ℝ, 1 < L t ∧ L t < 2 := fun t ↦ by
    obtain ⟨hw_pos, hw_lt⟩ := hw_Ioo t
    change 1 < 1 + (u t) ^ (-1 / 2 : ℝ) ∧ 1 + (u t) ^ (-1 / 2 : ℝ) < 2
    exact ⟨by linarith, by linarith⟩
  have hL_pos : ∀ t ∈ Ici (0 : ℝ), 0 < L t := fun t _ ↦ by linarith [(hL_Ioo t).1]
  have hLC : ContinuousOn L (Ici 0) :=
    continuousOn_const.add ((by fun_prop : Continuous u).continuousOn.rpow_const
      fun t _ ↦ Or.inl (by linarith [hu_gt1 t]))
  have hL_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt L (L t * alleeGrowthRate A (L t)) t := by
    intro t _
    have hu_pos : 0 < u t := by linarith [hu_gt1 t]
    have hd := alleeClosedForm_hasDerivAt hN hM (Or.inl rfl) 1 t (by simpa [u] using hu_pos)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · change 1 + (1 + Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ) =
        1 + 1 * (1 + 1 * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ)
      simp
    · simp [L, intermediateAllee]
  have hL_sol : IsAlleePopulationOn A L 0 :=
    (isAlleePopulationOn_iff A L 0).mpr ⟨hLC, hL_deriv, hL_pos⟩
  have hL0_gt : A.N < L 0 := by rw [hN]; exact (hL_Ioo 0).1
  have hL0_lt : L 0 < A.M := by rw [hM]; exact (hL_Ioo 0).2
  have hL_ne : L 0 ≠ L 1 :=
    (strictMonoOn_alleePopulation_of_Ioo_N_M hL_sol hL0_gt hL0_lt le_rfl zero_le_one
      zero_lt_one).ne
  exact ⟨hL_sol, hL0_gt, hL0_lt, hL_ne⟩

/-- Joint non-vacuity witness instantiating `solowAllee_regime_two` on `cobbDouglasProd (1 / 2)`
and a non-constant intermediate-regime Allee trajectory `L`, with `L 0 ≠ L 1`, `k₂ 0 ≠ k₂ 1`, and
`k_zero 0 ≠ k_zero 1`. -/
theorem exists_solowAllee_regime_two_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k₂ L k_zero : ℝ → ℝ),
      HasInadaConditions P ∧ IsSolowAlleeSolOn P R A k₂ L 0 ∧ A.N < L 0 ∧ L 0 < A.M ∧
      IsConstSolowSolOn P R 0 k_zero 0 ∧ k₂ 0 ≤ k_zero 0 ∧
      Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ 0)) ∧
      (∀ t ≥ (0 : ℝ), k₂ t ≤ k_zero t) ∧ L 0 ≠ L 1 ∧ k₂ 0 ≠ k₂ 1 ∧ k_zero 0 ≠ k_zero 1 := by
  let P := cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)
  let R : RamseyParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L := intermediateAllee A
  let k₂ := solowAlleeHalfCap R L 0 9
  let k_zero := constSolowHalfCap R 0 0 9
  have hIn : HasInadaConditions P :=
    hasInadaConditions_cobbDouglas (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hL_sol, hL0_gt, hL0_lt, hL_ne⟩ := intermediateAllee_isSol (A := A) rfl rfl
  have hk₂_sol : IsSolowAlleeSolOn P R A k₂ L 0 :=
    isSolowAlleeSolOn_solowAlleeHalfCap R A hL_sol (by norm_num)
  have hconst_sol : IsConstSolowSolOn P R 0 k_zero 0 :=
    isConstSolowSolOn_constSolowHalfCap R 0 0 (by norm_num)
  have hk₂_0 : k₂ 0 = 9 :=
    solowAlleeHalfCap_self R (alleePopulation_pos hL_sol 0 le_rfl) (by norm_num)
  have hk_zero_0 : k_zero 0 = 9 := constSolowHalfCap_self R 0 0 (by norm_num)
  obtain ⟨htend, hle⟩ := solowAllee_regime_two hIn hk₂_sol hL0_gt hL0_lt hconst_sol (by linarith)
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm_pos : 0 < R.δ + 0 := by norm_num [R]
  have hinv_lt : 1 / (R.δ + 0) < Real.sqrt 9 := by rw [hs9]; norm_num [R]
  have hk_zero_1_lt : k_zero 1 < 9 :=
    constSolowHalfCap_lt_of_gt_inv (by norm_num) hm_pos hinv_lt zero_lt_one
  have hk₂_ne : k₂ 0 ≠ k₂ 1 := by linarith [hle 1 zero_le_one]
  have hk_zero_ne : k_zero 0 ≠ k_zero 1 := by linarith
  exact ⟨P, R, A, k₂, L, k_zero, hIn, hk₂_sol, hL0_gt, hL0_lt, hconst_sol, by linarith,
    htend, hle, hL_ne, hk₂_ne, hk_zero_ne⟩

private def superCapAllee (A : AlleeParams) (t : ℝ) : ℝ :=
  1 + (1 - (1 / 2) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)

private theorem superCapAllee_isSol {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    IsAlleePopulationOn A (superCapAllee A) 0 ∧
      A.M < superCapAllee A 0 ∧
      superCapAllee A 0 < 3 ∧
      superCapAllee A 0 ≠ superCapAllee A 1 := by
  let L := superCapAllee A
  let u : ℝ → ℝ := fun t ↦ 1 - (1 / 2) * Real.exp (-A.r * t)
  have hu_Ico : ∀ t ∈ Ici (0 : ℝ), 1 / 2 ≤ u t ∧ u t < 1 := fun t ht ↦ by
    have hexp_pos : 0 < Real.exp (-A.r * t) := Real.exp_pos _
    have hexp_le : Real.exp (-A.r * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.r_pos.le) ht)
    change 1 / 2 ≤ 1 - (1 / 2) * Real.exp (-A.r * t) ∧
      1 - (1 / 2) * Real.exp (-A.r * t) < 1
    exact ⟨by linarith, by linarith⟩
  have hw_Ioo : ∀ t ∈ Ici (0 : ℝ), 1 < (u t) ^ (-1 / 2 : ℝ) ∧ (u t) ^ (-1 / 2 : ℝ) < 2 :=
    fun t ht ↦ by
      obtain ⟨hu_ge, hu_lt⟩ := hu_Ico t ht
      have hu_pos : 0 < u t := by linarith
      set w : ℝ := (u t) ^ (-1 / 2 : ℝ)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos hu_pos _
      have hw2 : w ^ 2 = (u t)⁻¹ := by
        rw [sq, ← Real.rpow_add hu_pos, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      have h1_lt_inv : 1 < (u t)⁻¹ := one_lt_inv₀ hu_pos |>.mpr hu_lt
      have hinv_le_2 : (u t)⁻¹ ≤ 2 := (inv_le_comm₀ hu_pos (by norm_num)).mpr (by linarith)
      exact ⟨by nlinarith, by nlinarith⟩
  have hL_Ioo : ∀ t ∈ Ici (0 : ℝ), 2 < L t ∧ L t < 3 := fun t ht ↦ by
    obtain ⟨hw_gt, hw_lt⟩ := hw_Ioo t ht
    change 2 < 1 + (u t) ^ (-1 / 2 : ℝ) ∧ 1 + (u t) ^ (-1 / 2 : ℝ) < 3
    exact ⟨by linarith, by linarith⟩
  have hL_pos : ∀ t ∈ Ici (0 : ℝ), 0 < L t := fun t ht ↦ by linarith [(hL_Ioo t ht).1]
  have hLC : ContinuousOn L (Ici 0) :=
    continuousOn_const.add ((by fun_prop : Continuous u).continuousOn.rpow_const
      fun t ht ↦ Or.inl (by linarith [(hu_Ico t ht).1]))
  have hL_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt L (L t * alleeGrowthRate A (L t)) t := by
    intro t ht
    have hu_pos : 0 < u t := by linarith [(hu_Ico t ht.le).1]
    have hd := alleeClosedForm_hasDerivAt hN hM (Or.inl rfl) (-1 / 2) t
      (by dsimp [u] at hu_pos; linarith)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · change 1 + (1 - (1 / 2) * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ) =
        1 + 1 * (1 + (-1 / 2) * Real.exp (-A.r * τ)) ^ (-1 / 2 : ℝ)
      rw [show 1 - (1 / 2) * Real.exp (-A.r * τ) = 1 + (-1 / 2) * Real.exp (-A.r * τ) by ring,
        one_mul]
    · rw [show 1 + 1 * (1 + (-1 / 2) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ) = L t by
        dsimp [L, superCapAllee]; ring]
  have hL_sol : IsAlleePopulationOn A L 0 :=
    (isAlleePopulationOn_iff A L 0).mpr ⟨hLC, hL_deriv, hL_pos⟩
  have hL0_gt : A.M < L 0 := by rw [hM]; exact (hL_Ioo 0 le_rfl).1
  have hL0_lt3 : L 0 < 3 := (hL_Ioo 0 le_rfl).2
  have hL_ne : L 0 ≠ L 1 :=
    (strictAntiOn_alleePopulation_of_M_lt hL_sol hL0_gt le_rfl zero_le_one zero_lt_one).ne'
  exact ⟨hL_sol, hL0_gt, hL0_lt3, hL_ne⟩

/-- Joint non-vacuity witness instantiating `solowAllee_regime_three` on
`cobbDouglasProd (1 / 2)` and a non-constant super-carrying-capacity Allee trajectory `L`, with
`L 0 ≠ L 1`, `k₂ 0 ≠ k₂ 1`, and `k_nt0 0 ≠ k_nt0 1`. -/
theorem exists_solowAllee_regime_three_witness :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
      (k₂ L k_nt0 : ℝ → ℝ),
      HasInadaConditions P ∧ IsSolowAlleeSolOn P R A k₂ L 0 ∧ A.M < L 0 ∧
      IsConstSolowSolOn P R (alleeGrowthRate A (L 0)) k_nt0 0 ∧ k₂ 0 ≤ k_nt0 0 ∧
      Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ 0)) ∧
      (∀ t ≥ (0 : ℝ), k₂ t ≤ k_nt0 t) ∧ L 0 ≠ L 1 ∧ k₂ 0 ≠ k₂ 1 ∧ k_nt0 0 ≠ k_nt0 1 := by
  let P := cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)
  let R : RamseyParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L := superCapAllee A
  let k₂ := solowAlleeHalfCap R L 0 9
  let k_nt0 := constSolowHalfCap R (alleeGrowthRate A (L 0)) 0 9
  have hIn : HasInadaConditions P :=
    hasInadaConditions_cobbDouglas (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hL_sol, hL0_gt, hL0_lt3, hL_ne⟩ := superCapAllee_isSol (A := A) rfl rfl
  have hk₂_sol : IsSolowAlleeSolOn P R A k₂ L 0 :=
    isSolowAlleeSolOn_solowAlleeHalfCap R A hL_sol (by norm_num)
  have hconst_sol : IsConstSolowSolOn P R (alleeGrowthRate A (L 0)) k_nt0 0 :=
    isConstSolowSolOn_constSolowHalfCap R (alleeGrowthRate A (L 0)) 0 (by norm_num)
  have hk₂_0 : k₂ 0 = 9 :=
    solowAlleeHalfCap_self R (alleePopulation_pos hL_sol 0 le_rfl) (by norm_num)
  have hk_nt0_0 : k_nt0 0 = 9 :=
    constSolowHalfCap_self R (alleeGrowthRate A (L 0)) 0 (by norm_num)
  obtain ⟨htend, hle⟩ := solowAllee_regime_three hIn hk₂_sol hL0_gt hconst_sol (by linarith)
  have hn0_gt : -1 / 4 < alleeGrowthRate A (L 0) := by
    have hL0_pos : 0 < L 0 := by linarith [hL0_gt, A.N_pos, A.N_lt_M]
    have hadd : alleeGrowthRate A (L 0) + 1 / 4 = (1 / 8) * L 0 * (3 - L 0) := by
      rw [alleeGrowthRate_apply]
      have hr : A.r = 1 / 4 := rfl
      have hN : A.N = 1 := rfl
      have hM : A.M = 2 := rfl
      rw [hr, hN, hM]
      ring
    have hpos : 0 < (1 / 8) * L 0 * (3 - L 0) := mul_pos (mul_pos (by norm_num) hL0_pos)
      (sub_pos.mpr hL0_lt3)
    linarith
  have hm_pos : 0 < R.δ + alleeGrowthRate A (L 0) := by
    have hd : R.δ = 1 := rfl
    linarith
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_lt : 1 / (R.δ + alleeGrowthRate A (L 0)) < Real.sqrt 9 := by
    rw [hs9, div_lt_iff₀ hm_pos]
    have hd : R.δ = 1 := rfl
    linarith
  have hk_nt0_1_lt : k_nt0 1 < 9 :=
    constSolowHalfCap_lt_of_gt_inv (by norm_num) hm_pos hinv_lt zero_lt_one
  have hk₂_ne : k₂ 0 ≠ k₂ 1 := by linarith [hle 1 zero_le_one]
  have hk_nt0_ne : k_nt0 0 ≠ k_nt0 1 := by linarith
  exact ⟨P, R, A, k₂, L, k_nt0, hIn, hk₂_sol, hL0_gt, hconst_sol, by linarith,
    htend, hle, hL_ne, hk₂_ne, hk_nt0_ne⟩

end Papers.arxiv_2509_14876

end
