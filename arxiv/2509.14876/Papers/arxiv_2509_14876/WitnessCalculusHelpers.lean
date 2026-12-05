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

public import Papers.arxiv_2509_14876.ExamplesAndSimulations
public import Papers.arxiv_2509_14876.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calculus, Concrete Technology, and ODE Helpers for Ramsey–Allee Witnesses

Shared calculus, concrete neoclassical production, closed-form Allee trajectory, and coupled
Ramsey–Allee ODE helper lemmas for Wang and Shikhman, *"Ramsey model of optimal growth with Allee
effect"* (`arXiv:2509.14876v1`), formalized in Lean with standard Lean axioms:

1. **Calculus helpers**: Monotonicity/tail-positivity from derivatives, FTC for continuous
   integrands, and exponential derivative/limit helpers.
2. **Concrete technologies (`sqrtProd`, `logProdW`, `caraProdW`)**: Square-root, logarithmic, and
   CARA `NeoclassicalProduction` instances, Inada conditions for `sqrtProd`, and steady states.
3. **Closed-form Allee trajectories**: Explicit `IsAlleePopulationOn` solutions in all three open
   regimes `L₀ ∈ (0, N)`, `L₀ ∈ (N, M)`, and `L₀ ∈ (M, ∞)`.
4. **Coupled ODE constructor & unified Allee antiderivative**: Integrating-factor solver
   (`ratioQ`, `ratioMu`, `ratioZ`, `ramseyAllee_of_ratio_ode`) and explicit antiderivative
   `alleePsi` for `exp(-t) / L(t)`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Calculus and Perspective Production Helpers -/

/-- Endpoint monotonicity on `[a, b]` from nonnegative derivative on `(a, b)`. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hd x (Ioo_subset_Icc_self hx)).deriv]; exact hnn x hx
  exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Nonnegativity at `t` from nonpositive derivative on `(t, ∞)` and vanishing tail limit. -/
theorem nonneg_of_hasDerivAt_tail_nonpos {g g' : ℝ → ℝ} {t : ℝ}
    (hgC : ContinuousOn g (Ici t)) (hd : ∀ s ∈ Ioi t, HasDerivAt g (g' s) s)
    (hnp : ∀ s ∈ Ioi t, g' s ≤ 0) (hlim : Tendsto g atTop (𝓝 0)) : 0 ≤ g t := by
  have hanti : AntitoneOn g (Ici t) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t) hgC
      (fun s hs ↦ (hd s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [interior_Ici] at hs; rw [(hd s hs).deriv]; exact hnp s hs
  exact le_of_tendsto hlim ((eventually_ge_atTop t).mono fun T hT ↦ hanti self_mem_Ici hT hT)

/-- FTC derivative for the interval integral of a continuous function. -/
theorem continuous_integral_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

/-- Exponential decay `exp (-a * t / b) → 0` as `t → ∞` for `a, b > 0`. -/
theorem tendsto_exp_neg_div_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * t / b)) atTop (𝓝 0) := by
  rw [show (fun t : ℝ ↦ Real.exp (-a * t / b)) = fun t ↦ Real.exp (-(a / b) * t) by
    ext t; ring_nf]
  have h1 : Tendsto (fun t : ℝ ↦ -(a / b) * t) atTop atBot := by
    rw [show (fun t : ℝ ↦ -(a / b) * t) = Neg.neg ∘ (fun t : ℝ ↦ (a / b) * t) by
      ext t; simp [neg_mul]]
    exact tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop (div_pos ha hb))
  exact Real.tendsto_exp_atBot.comp h1

/-- Derivative of `s ↦ exp (a * s)`. -/
theorem hasDerivAt_exp_mul {a : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  refine ((hasDerivAt_id t).const_mul a).exp.congr_deriv ?_; simp [mul_comm]

/-- Derivative of `t ↦ exp (-t)`. -/
theorem hasDerivAt_neg_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  rw [show (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp (-1 * t) by ext t; ring_nf]
  simpa using hasDerivAt_exp_mul (a := -1) x

/-- Derivative of `s ↦ exp (-a * s / b)`. -/
theorem hasDerivAt_exp_neg_div (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s / b)) (-(a / b) * Real.exp (-a * t / b)) t := by
  rw [show (fun s : ℝ ↦ Real.exp (-a * s / b)) = fun s ↦ Real.exp (-(a / b) * s) by
    ext s; ring_nf]
  exact (hasDerivAt_exp_mul (a := -(a / b)) t).congr_deriv (by ring_nf)

/-- Derivative of `t ↦ c + t`. -/
theorem hasDerivAt_const_add_id (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c + t) 1 x := by
  rw [show (fun t : ℝ ↦ c + t) = (fun _ ↦ c) + id from rfl]
  simpa using (hasDerivAt_const x c).add (hasDerivAt_id x)

/-! ## Concrete Neoclassical Production Functions (`sqrtProd`, `logProdW`, `caraProdW`) -/

/-- Square-root Cobb–Douglas neoclassical production `F(K, L) = √K · √L` on `K, L ≥ 0`. -/
abbrev sqrtProd : NeoclassicalProduction :=
  cobbDouglasProd (1 / 2) (by norm_num) (by norm_num)

/-- Per-capita output of `sqrtProd` on `[0, ∞)` is `√k`. -/
theorem perCapitaOutput_sqrtProd {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput sqrtProd k = Real.sqrt k := by
  rw [perCapitaOutput_cobbDouglas_of_nonneg (1 / 2) (by norm_num) (by norm_num) hk,
    ← Real.sqrt_eq_rpow]

/-- Marginal product `deriv (perCapitaOutput sqrtProd) k = 1 / (2 √k)` for `k > 0`. -/
theorem deriv_perCapitaOutput_sqrtProd {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput sqrtProd) k = 1 / (2 * Real.sqrt k) := by
  rw [deriv_perCapitaOutput_cobbDouglas (1 / 2) (by norm_num) (by norm_num) hk,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]
  ring

/-- `sqrtProd` satisfies the Inada boundary conditions. -/
theorem hasInadaConditions_sqrtProd : HasInadaConditions sqrtProd :=
  hasInadaConditions_cobbDouglas (1 / 2) (by norm_num) (by norm_num)

/-- Closed-form Solow steady state `1 / (δ + ν)^2` for `sqrtProd` when `0 < δ + ν`. -/
theorem solowSteadyState_sqrtProd {δ ν : ℝ} (hpos : 0 < δ + ν) :
    solowSteadyState sqrtProd δ ν = 1 / (δ + ν) ^ 2 := by
  let k₀ : ℝ := 1 / (δ + ν) ^ 2
  have hk₀_pos : 0 < k₀ := by positivity
  have hk₀_eq : perCapitaOutput sqrtProd k₀ / k₀ = δ + ν := by
    rw [perCapitaOutput_sqrtProd hk₀_pos.le, Real.sqrt_div_self']
    dsimp [k₀]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le, one_div_one_div]
  exact (eq_solowSteadyState_of_exists sqrtProd ⟨k₀, hk₀_pos, hk₀_eq⟩ hk₀_pos hk₀_eq).symm

/-- Closed-form Ramsey steady state `1 / (4 (ρ + δ + ν)^2)` for `sqrtProd` when `0 < ρ + δ + ν`. -/
theorem ramseySteadyState_sqrtProd {ρ δ ν : ℝ} (hpos : 0 < ρ + δ + ν) :
    ramseySteadyState sqrtProd ρ δ ν = 1 / (4 * (ρ + δ + ν) ^ 2) := by
  let k₀ : ℝ := 1 / (4 * (ρ + δ + ν) ^ 2)
  have hk₀_pos : 0 < k₀ := by positivity
  have hk₀_eq : deriv (perCapitaOutput sqrtProd) k₀ = ρ + δ + ν := by
    rw [deriv_perCapitaOutput_sqrtProd hk₀_pos]
    have hsq : Real.sqrt k₀ = 1 / (2 * (ρ + δ + ν)) := by
      dsimp [k₀]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show 4 * (ρ + δ + ν) ^ 2 = (2 * (ρ + δ + ν)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsq]; field_simp [hpos.ne']
  exact (eq_ramseySteadyState_of_exists sqrtProd ⟨k₀, hk₀_pos, hk₀_eq⟩ hk₀_pos hk₀_eq).symm

/-- Logarithmic neoclassical production `F(K, L) = L log(1 + K / L)` for `L > 0`. -/
abbrev logProdW : NeoclassicalProduction := logProd

/-- Per-capita output of `logProdW` on `[0, ∞)` is `log(1 + k)`. -/
theorem perCapitaOutput_logProdW {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput logProdW k = Real.log (1 + k) := perCapitaOutput_logProd_of_nonneg hk

/-- Marginal product of `logProdW` at `k > 0` is `1 / (1 + k)`. -/
theorem deriv_perCapitaOutput_logProdW {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput logProdW) k = 1 / (1 + k) := deriv_perCapitaOutput_logProd hk

/-- CARA neoclassical production `F(K, L) = L (1 - exp(-K / L))` for `L > 0`. -/
abbrev caraProdW : NeoclassicalProduction := caraProd

/-- Per-capita output of `caraProdW` on `[0, ∞)` is `1 - exp(-k)`. -/
theorem perCapitaOutput_caraProdW {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput caraProdW k = 1 - Real.exp (-k) := perCapitaOutput_caraProd_of_nonneg hk

/-- Marginal product of `caraProdW` at `k > 0` is `exp(-k)`. -/
theorem deriv_perCapitaOutput_caraProdW {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput caraProdW) k = Real.exp (-k) := deriv_perCapitaOutput_caraProd hk

/-! ## Closed-Form Allee Population Trajectories Across All Three Open Regimes -/

/-- Derivative identity for the closed-form Allee trajectory when `N = 1`, `M = 2`. -/
theorem allee_closedForm_hasDerivAt {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2)
    {ε c t : ℝ} (hε : ε ^ 2 = 1) (hu : 0 < 1 + c * Real.exp (-A.r * t)) :
    HasDerivAt (fun s ↦ 1 + ε * (1 + c * Real.exp (-A.r * s)) ^ (-1 / 2 : ℝ))
      ((1 + ε * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) *
        alleeGrowthRate A (1 + ε * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ))) t := by
  let u : ℝ → ℝ := fun s ↦ 1 + c * Real.exp (-A.r * s)
  have hu_d : HasDerivAt u (-A.r * c * Real.exp (-A.r * t)) t :=
    ((hasDerivAt_exp_mul (a := -A.r) t).const_mul c |>.const_add 1).congr_deriv (by ring)
  have hp_d : HasDerivAt (fun s ↦ 1 + ε * (u s) ^ (-1 / 2 : ℝ))
      (ε * ((-1 / 2 : ℝ) * (u t) ^ (-1 / 2 - 1 : ℝ) * (-A.r * c * Real.exp (-A.r * t)))) t :=
    ((HasDerivAt.rpow_const (p := -1 / 2) hu_d (Or.inl hu.ne')).const_mul ε
      |>.const_add 1).congr_deriv (by ring)
  refine hp_d.congr_deriv ?_
  set w : ℝ := (u t) ^ (-1 / 2 : ℝ)
  have hw_pos : 0 < w := rpow_pos_of_pos hu _
  have hw2 : w ^ 2 = (u t)⁻¹ := by
    rw [sq, ← rpow_add hu, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by ring, rpow_neg_one]
  have hu_pow : (u t) ^ (-1 / 2 - 1 : ℝ) = w ^ 3 := by
    rw [show (-1 / 2 - 1 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) by ring, rpow_add hu, rpow_neg_one, ← hw2]
    ring
  have hc_exp : c * Real.exp (-A.r * t) = (w ^ 2)⁻¹ - 1 := by
    have : u t - 1 = c * Real.exp (-A.r * t) := by dsimp [u]; ring
    rw [← this, hw2, inv_inv]
  rw [alleeGrowthRate_apply, hN, hM, hu_pow,
    show -A.r * c * Real.exp (-A.r * t) = -A.r * (c * Real.exp (-A.r * t)) by ring, hc_exp,
    show (1 + ε * w) * (A.r * (1 - (1 + ε * w) / 2) * ((1 + ε * w) / 1 - 1)) =
      ε * (A.r / 2) * w * (1 - ε ^ 2 * w ^ 2) by ring, hε, one_mul]
  field_simp [hw_pos.ne']

/-- Closed-form Allee solution certificate (`IsAlleePopulationOn`, initial value, and limit). -/
theorem allee_closedForm_isSol {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2)
    {ε c : ℝ} (hε : ε ^ 2 = 1) (hc : -1 < c)
    (hpos : ∀ t ≥ (0 : ℝ), 0 < 1 + ε * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) :
    let L : ℝ → ℝ := fun t ↦ 1 + ε * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = 1 + ε * (1 + c) ^ (-1 / 2 : ℝ) ∧
      Tendsto L atTop (𝓝 (1 + ε)) := by
  intro L
  have hu_pos : ∀ t ≥ (0 : ℝ), 0 < 1 + c * Real.exp (-A.r * t) := fun t ht ↦ by
    rcases le_or_gt 0 c with hc0 | hc0
    · positivity
    · have hexp := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.r_pos.le) ht)
      nlinarith
  have huC : Continuous (fun t : ℝ ↦ 1 + c * Real.exp (-A.r * t)) := by fun_prop
  refine ⟨?_, by simp [L], ?_⟩
  · rw [isAlleePopulationOn_iff]
    refine ⟨continuousOn_const.add (continuousOn_const.mul (huC.continuousOn.rpow_const
      fun t ht ↦ Or.inl (hu_pos t (mem_Ici.mp ht)).ne')),
      fun t ht ↦ allee_closedForm_hasDerivAt hN hM hε (hu_pos t (mem_Ioi.mp ht).le),
      fun t ht ↦ hpos t (mem_Ici.mp ht)⟩
  · have hlim_u : Tendsto (fun t : ℝ ↦ 1 + c * Real.exp (-A.r * t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_exp_neg_div_atTop A.r_pos one_pos).const_mul c)
    have hlim_rpow : Tendsto (fun t : ℝ ↦ (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ))
        atTop (𝓝 1) := by simpa using hlim_u.rpow_const (Or.inl one_ne_zero)
    simpa [L] using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_rpow)

/-- For `x > 1`, `x ^ (-1 / 2) < 1`. -/
theorem rpow_neg_half_lt_one {x : ℝ} (hx : 1 < x) : x ^ (-1 / 2 : ℝ) < 1 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by linarith), inv_lt_one_iff₀]
  right; simpa using Real.one_lt_rpow hx (by norm_num : (0 : ℝ) < 1 / 2)

/-- Simplification `(2 : ℝ) ^ (-1 / 2) = 1 / √2`. -/
theorem two_rpow_neg_half : (2 : ℝ) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow, one_div]

/-- Closed-form Allee trajectory in the survival-to-carrying-capacity regime `L₀ ∈ (N, M)`. -/
theorem allee_regime_two_closedForm {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    let L : ℝ → ℝ := fun t ↦ 1 + (1 + Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = 1 + 1 / Real.sqrt 2 ∧
      L 0 ∈ Ioo A.N A.M ∧ Tendsto L atTop (𝓝 A.M) := by
  intro L
  have hmain := allee_closedForm_isSol hN hM (ε := 1) (c := 1) (by norm_num) (by norm_num)
    fun t _ ↦ by positivity
  rw [show (fun t ↦ 1 + (1 : ℝ) * (1 + (1 : ℝ) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L by
    ext t; simp [L], show (1 : ℝ) + 1 = 2 by norm_num, one_mul, two_rpow_neg_half] at hmain
  have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  refine ⟨hmain.1, hmain.2.1, ?_, by simpa [hM] using hmain.2.2⟩
  rw [hmain.2.1, hN, hM]; exact ⟨by linarith [show 0 < 1 / Real.sqrt 2 by positivity], by linarith⟩

/-- Closed-form Allee trajectory in the lower intermediate regime `L₀ ∈ (N, (N + M) / 2]`
starting at `L₀ = (N + M) / 2` when `N = 1`, `M = 2`. -/
theorem allee_regime_two_midpoint_closedForm {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    let L : ℝ → ℝ := fun t ↦ 1 + (1 + 3 * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = (A.N + A.M) / 2 ∧
      L 0 ∈ Ioc A.N ((A.N + A.M) / 2) ∧ Tendsto L atTop (𝓝 A.M) := by
  intro L
  have hmain := allee_closedForm_isSol hN hM (ε := 1) (c := 3) (by norm_num) (by norm_num)
    fun t _ ↦ by positivity
  have h4 : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (fun t ↦ 1 + (1 : ℝ) * (1 + (3 : ℝ) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L by
    ext t; simp [L], show (1 : ℝ) + 3 = 4 by norm_num, h4, one_mul] at hmain
  have hL0 : L 0 = (A.N + A.M) / 2 := by rw [hN, hM]; linarith [hmain.2.1]
  refine ⟨hmain.1, hL0, ?_, by rw [hM]; convert hmain.2.2; norm_num⟩
  rw [hL0, hN, hM]; exact ⟨by norm_num, by norm_num⟩

/-- Closed-form Allee trajectory in the extinction regime `L₀ ∈ (0, N)` starting at `1 - 1/√2`. -/
theorem allee_regime_one_closedForm {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    let L : ℝ → ℝ := fun t ↦ 1 - (1 + Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = 1 - 1 / Real.sqrt 2 ∧
      L 0 ∈ Ioo 0 A.N ∧ Tendsto L atTop (𝓝 0) := by
  intro L
  have hmain := allee_closedForm_isSol hN hM (ε := -1) (c := 1) (by norm_num) (by norm_num)
    fun t _ ↦ by linarith [rpow_neg_half_lt_one (by linarith [Real.exp_pos (-A.r * t)] :
      1 < 1 + 1 * Real.exp (-A.r * t))]
  rw [show (fun t ↦ 1 + (-1 : ℝ) * (1 + (1 : ℝ) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L by
    ext t; simp [L, sub_eq_add_neg], show (1 : ℝ) + 1 = 2 by norm_num, two_rpow_neg_half,
    neg_one_mul, ← sub_eq_add_neg] at hmain
  have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  refine ⟨hmain.1, hmain.2.1, ?_, by simpa using hmain.2.2⟩
  rw [hmain.2.1, hN]; exact ⟨by linarith, by linarith [show 0 < 1 / Real.sqrt 2 by positivity]⟩

/-- Closed-form Allee trajectory in the extinction regime `L₀ ∈ (0, N)` starting at `L₀ = 1/2`. -/
theorem allee_regime_one_half_closedForm {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    let L : ℝ → ℝ := fun t ↦ 1 - (1 + 3 * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = 1 / 2 ∧ L 0 ∈ Ioo 0 A.N ∧ Tendsto L atTop (𝓝 0) := by
  intro L
  have hmain := allee_closedForm_isSol hN hM (ε := -1) (c := 3) (by norm_num) (by norm_num)
    fun t _ ↦ by linarith [rpow_neg_half_lt_one (by linarith [Real.exp_pos (-A.r * t)] :
      1 < 1 + 3 * Real.exp (-A.r * t))]
  have h4 : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (fun t ↦ 1 + (-1 : ℝ) * (1 + (3 : ℝ) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L by
    ext t; simp [L, sub_eq_add_neg], show (1 : ℝ) + 3 = 4 by norm_num, h4] at hmain
  have hL0 : L 0 = 1 / 2 := by linarith [hmain.2.1]
  refine ⟨hmain.1, hL0, by rw [hL0, hN]; norm_num, by simpa using hmain.2.2⟩

/-- Closed-form Allee trajectory in the overshoot regime `L₀ ∈ (M, ∞)` starting at `1 + √2`. -/
theorem allee_regime_three_closedForm {A : AlleeParams} (hN : A.N = 1) (hM : A.M = 2) :
    let L : ℝ → ℝ := fun t ↦ 1 + (1 - (1 / 2) * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
    IsAlleePopulationOn A L 0 ∧ L 0 = 1 + Real.sqrt 2 ∧ A.M < L 0 ∧ Tendsto L atTop (𝓝 A.M) := by
  intro L
  let c : ℝ := -1 / 2
  have hgt2 : ∀ t ≥ (0 : ℝ),
      2 < 1 + (1 : ℝ) * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ) := fun t ht ↦ by
    have hexp_pos := Real.exp_pos (-A.r * t)
    have hexp_le := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A.r_pos.le) ht)
    have hu_pos : 0 < 1 + c * Real.exp (-A.r * t) := by dsimp [c]; linarith
    have hu_lt : 1 + c * Real.exp (-A.r * t) < 1 := by dsimp [c]; linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu_pos.le]
    linarith [one_lt_inv₀ (Real.rpow_pos_of_pos hu_pos (1 / 2)) |>.mpr
      (Real.rpow_lt_one hu_pos.le hu_lt (by norm_num))]
  have hmain := allee_closedForm_isSol hN hM (ε := 1) (c := c) (by norm_num) (by norm_num [c])
    fun t ht ↦ lt_trans zero_lt_two (hgt2 t ht)
  have hL_eq : (fun t ↦ 1 + (1 : ℝ) * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L := by
    ext t; dsimp [L, c]; ring_nf
  rw [hL_eq] at hmain
  have hL0 : L 0 = 1 + Real.sqrt 2 := by
    have hhalf : (1 + c : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (1 + c : ℝ) = 2⁻¹ by norm_num [c], ← Real.rpow_neg_one,
        ← Real.rpow_mul (by norm_num), show (-1 : ℝ) * (-1 / 2 : ℝ) = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
    linarith [hmain.2.1]
  refine ⟨hmain.1, hL0, ?_, by simpa [hM, show (1 : ℝ) + 1 = 2 by norm_num] using hmain.2.2⟩
  rw [hM]; have h0 := hgt2 0 le_rfl; rwa [← hL_eq]

/-! ## Shared Coupled Ramsey–Allee ODE Constructor and Unified Allee Antiderivative -/

/-- Auxiliary rate `δ + n(L(s)) + 1 / y(s)` appearing in the `√k` ratio ODE. -/
@[expose] def ratioQ (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (s : ℝ) : ℝ :=
  R.δ + alleeGrowthRate A (L s) + 1 / y s

@[simp] theorem ratioQ_apply (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (s : ℝ) :
    ratioQ R A L y s = R.δ + alleeGrowthRate A (L s) + 1 / y s := rfl

/-- Integrating factor `exp ((1 / 2) ∫₀ᵗ ratioQ (max s 0) ds)` for `ratioZ`. -/
@[expose] def ratioMu (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((1 / 2) * ∫ s in (0 : ℝ)..t, ratioQ R A L y (max s 0))

@[simp] theorem ratioMu_apply (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (t : ℝ) :
    ratioMu R A L y t = Real.exp ((1 / 2) * ∫ s in (0 : ℝ)..t, ratioQ R A L y (max s 0)) := rfl

/-- Closed-form integrating-factor solution `z(t) = √(k(t))` of `z' = 1/2 - (1/2) ratioQ z`. -/
@[expose] def ratioZ (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (z₀ t : ℝ) : ℝ :=
  (ratioMu R A L y t)⁻¹ * (z₀ + (1 / 2) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s)

@[simp] theorem ratioZ_apply (R : RamseyParams) (A : AlleeParams) (L y : ℝ → ℝ) (z₀ t : ℝ) :
    ratioZ R A L y z₀ t =
      (ratioMu R A L y t)⁻¹ * (z₀ + (1 / 2) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s) := rfl

/-- Continuity of `ratioQ R A L y` on `[0, ∞)` when `L` is continuous and `y > 0` is continuous. -/
theorem ratioQ_continuousOn {R : RamseyParams} {A : AlleeParams} {L y : ℝ → ℝ}
    (hLC : ContinuousOn L (Ici 0)) (hyC : ContinuousOn y (Ici 0))
    (hy_pos : ∀ t ∈ Ici 0, 0 < y t) : ContinuousOn (ratioQ R A L y) (Ici 0) := by
  have hnC : ContinuousOn (fun s ↦ alleeGrowthRate A (L s)) (Ici 0) := by
    simp_rw [alleeGrowthRate_apply]
    exact (continuousOn_const.mul (continuousOn_const.sub (hLC.div_const A.M))).mul
      ((hLC.div_const A.N).sub continuousOn_const)
  exact (continuousOn_const.add hnC).add (continuousOn_const.div hyC fun s hs ↦ (hy_pos s hs).ne')

/-- Derivative of the integrating factor `ratioMu`. -/
theorem ratioMu_hasDerivAt {R : RamseyParams} {A : AlleeParams} {L y : ℝ → ℝ}
    (hqC : ContinuousOn (ratioQ R A L y) (Ici 0)) (t : ℝ) :
    HasDerivAt (ratioMu R A L y) ((1 / 2) * ratioQ R A L y (max t 0) * ratioMu R A L y t) t := by
  have hqextC : Continuous (fun s ↦ ratioQ R A L y (max s 0)) :=
    hqC.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  refine ((continuous_integral_hasDerivAt hqextC t).const_mul (1 / 2)).exp.congr_deriv ?_
  dsimp [ratioMu]; ring

/-- Derivative of `ratioZ` satisfying the linear ODE `z' = 1/2 - (1/2) ratioQ z`. -/
theorem ratioZ_hasDerivAt {R : RamseyParams} {A : AlleeParams} {L y : ℝ → ℝ}
    (hqC : ContinuousOn (ratioQ R A L y) (Ici 0)) (z₀ t : ℝ) :
    HasDerivAt (ratioZ R A L y z₀)
      (1 / 2 - (1 / 2) * ratioQ R A L y (max t 0) * ratioZ R A L y z₀ t) t := by
  have hμ_d := ratioMu_hasDerivAt hqC
  have hμC : Continuous (ratioMu R A L y) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hμ_d s).continuousAt
  have hμ_pos : 0 < ratioMu R A L y t := Real.exp_pos _
  have hI_d : HasDerivAt (fun r ↦ z₀ + (1 / 2) * ∫ s in (0 : ℝ)..r, ratioMu R A L y s)
      ((1 / 2) * ratioMu R A L y t) t :=
    ((continuous_integral_hasDerivAt hμC t).const_mul (1 / 2) |>.const_add z₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  refine (((hμ_d t).inv hμ_pos.ne').mul hI_d).congr_deriv ?_
  have hne := hμ_pos.ne'; dsimp [ratioZ]; field_simp [hne]; ring

/-- Strict positivity of `ratioZ R A L y z₀ t` on `[0, ∞)` when `0 < z₀`. -/
theorem ratioZ_pos {R : RamseyParams} {A : AlleeParams} {L y : ℝ → ℝ}
    {z₀ : ℝ} (hz₀ : 0 < z₀) {t : ℝ} (ht : t ∈ Ici 0) : 0 < ratioZ R A L y z₀ t := by
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ratioMu R A L y s :=
    intervalIntegral.integral_nonneg (mem_Ici.mp ht) fun s _ ↦ (Real.exp_pos _).le
  exact mul_pos (inv_pos.mpr (Real.exp_pos _)) (by linarith)

/-- Upper bound `ratioZ ≤ 1 / c` on `[0, ∞)` when `z₀ ≤ 1 / c` and `c ≤ ratioQ` on `[0, ∞)`. -/
theorem ratioZ_le_inv_of_ratioQ_ge {R : RamseyParams} {A : AlleeParams}
    {L y : ℝ → ℝ} {z₀ c : ℝ} (hc : 0 < c) (hz₀ : z₀ ≤ 1 / c)
    (hqC : ContinuousOn (ratioQ R A L y) (Ici 0))
    (hq_lb : ∀ s ≥ (0 : ℝ), c ≤ ratioQ R A L y s) {t : ℝ} (ht : 0 ≤ t) :
    ratioZ R A L y z₀ t ≤ 1 / c := by
  have hμ_d := ratioMu_hasDerivAt hqC
  have hμC : Continuous (ratioMu R A L y) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hμ_d s).continuousAt
  have hμ_pos : ∀ s, 0 < ratioMu R A L y s := fun s ↦ Real.exp_pos _
  have hqextC : Continuous (fun s ↦ ratioQ R A L y (max s 0)) :=
    hqC.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hμ_int : IntervalIntegrable
      (fun s ↦ (1 / 2 : ℝ) * ratioQ R A L y (max s 0) * ratioMu R A L y s) volume 0 t :=
    ((continuous_const.mul hqextC).mul hμC).intervalIntegrable 0 t
  have hmono : (c / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s ≤
      ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * ratioQ R A L y (max s 0) * ratioMu R A L y s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht ((continuous_const.mul hμC).intervalIntegrable 0 t)
      hμ_int fun s hs ↦ ?_
    rw [max_eq_left hs.1]; nlinarith [hq_lb s hs.1, hμ_pos s]
  have hftc : ∫ s in (0 : ℝ)..t,
      (1 / 2 : ℝ) * ratioQ R A L y (max s 0) * ratioMu R A L y s =
      ratioMu R A L y t - ratioMu R A L y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hμ_d s) hμ_int
  have hμ0 : ratioMu R A L y 0 = 1 := by simp [ratioMu]
  rw [hftc, hμ0] at hmono
  have hint_le : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s ≤
      (1 / c) * (ratioMu R A L y t - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hmono (one_div_pos.mpr hc).le
    rw [show (1 / c) * ((c / 2) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s) =
      (1 / 2) * ∫ s in (0 : ℝ)..t, ratioMu R A L y s by field_simp [hc.ne']] at h1
    exact h1
  rw [ratioZ_apply, ← div_eq_inv_mul, div_le_iff₀ (hμ_pos t)]; nlinarith

/-- Coupled Ramsey–Allee solution on `sqrtProd` (`σ = 2`) induced by the `k / c` ratio ODE. -/
theorem ramseyAllee_of_ratio_ode {R : RamseyParams} (hσ : R.σ = 2) {A : AlleeParams}
    {L y : ℝ → ℝ} {z₀ : ℝ} (hz₀ : 0 < z₀) (hL : IsAlleePopulationOn A L 0)
    (hyC : ContinuousOn y (Ici 0)) (hy_pos : ∀ t ∈ Ici 0, 0 < y t)
    (hy_deriv : ∀ t ∈ Ioi 0,
      HasDerivAt y ((R.δ + 2 * R.ρ + alleeGrowthRate A (L t)) * y t - 1) t) :
    IsRamseyAlleeSolOn sqrtProd R A (fun t ↦ ratioZ R A L y z₀ t ^ 2)
      (fun t ↦ ratioZ R A L y z₀ t ^ 2 / y t) L 0 ∧
      (∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t) ∧
      (∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t ^ 2) ∧
      (∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t ^ 2 / y t) ∧
      ratioZ R A L y z₀ 0 ^ 2 = z₀ ^ 2 ∧ ratioZ R A L y z₀ 0 ^ 2 / y 0 = z₀ ^ 2 / y 0 := by
  obtain ⟨hLC, _, _⟩ := (isAlleePopulationOn_iff A L 0).mp hL
  have hqC := ratioQ_continuousOn (R := R) (A := A) hLC hyC hy_pos
  have hz_d := ratioZ_hasDerivAt hqC z₀
  have hz_pos : ∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t := fun t ht ↦ ratioZ_pos hz₀ ht
  have hk_pos : ∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t ^ 2 :=
    fun t ht ↦ sq_pos_of_pos (hz_pos t ht)
  have hc_pos : ∀ t ∈ Ici 0, 0 < ratioZ R A L y z₀ t ^ 2 / y t :=
    fun t ht ↦ div_pos (hk_pos t ht) (hy_pos t ht)
  have hk_d : ∀ t ∈ Ioi 0, HasDerivAt (fun r ↦ ratioZ R A L y z₀ r ^ 2)
      (perCapitaOutput sqrtProd (ratioZ R A L y z₀ t ^ 2) -
        (R.δ + alleeGrowthRate A (L t)) * ratioZ R A L y z₀ t ^ 2 -
        ratioZ R A L y z₀ t ^ 2 / y t) t := fun t ht ↦ by
    refine ((hz_d t).mul (hz_d t)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ sq (ratioZ R A L y z₀ r)) |>.congr_deriv ?_
    have hzt := hz_pos t (mem_Ioi.mp ht).le
    rw [perCapitaOutput_sqrtProd (hk_pos t (mem_Ioi.mp ht).le).le, Real.sqrt_sq hzt.le]
    dsimp [ratioQ]; rw [max_eq_left (mem_Ioi.mp ht).le]; ring
  have hc_d : ∀ t ∈ Ioi 0, HasDerivAt (fun r ↦ ratioZ R A L y z₀ r ^ 2 / y r)
      (R.σ * (ratioZ R A L y z₀ t ^ 2 / y t) *
        (deriv (perCapitaOutput sqrtProd) (ratioZ R A L y z₀ t ^ 2) -
          R.ρ - R.δ - alleeGrowthRate A (L t))) t := fun t ht ↦ by
    have hyt : y t ≠ 0 := (hy_pos t (mem_Ioi.mp ht).le).ne'
    have hzt := hz_pos t (mem_Ioi.mp ht).le; have hkt := hk_pos t (mem_Ioi.mp ht).le
    refine ((hk_d t ht).div (hy_deriv t ht) hyt).congr_deriv ?_
    rw [perCapitaOutput_sqrtProd hkt.le, deriv_perCapitaOutput_sqrtProd hkt,
      Real.sqrt_sq hzt.le, hσ]
    field_simp [hyt, hzt.ne']; ring
  have hzC := continuous_iff_continuousAt.mpr fun t ↦ (hz_d t).continuousAt
  have hkC : ContinuousOn (fun r ↦ ratioZ R A L y z₀ r ^ 2) (Ici 0) :=
    (hzC.pow 2).continuousOn
  have hcC := hkC.div hyC fun t ht ↦ (hy_pos t ht).ne'
  have hsol := (isRamseyAlleeSolOn_iff sqrtProd R A (fun r ↦ ratioZ R A L y z₀ r ^ 2)
      (fun r ↦ ratioZ R A L y z₀ r ^ 2 / y r) L 0).mpr
    ⟨hL, hkC, hcC, hk_pos, fun t ht ↦ (hc_pos t ht).le, hk_d, hc_d⟩
  have hz0 : ratioZ R A L y z₀ 0 = z₀ := by simp [ratioZ, ratioMu]
  exact ⟨hsol, hz_pos, hk_pos, hc_pos, by rw [hz0], by rw [hz0]⟩

/-- Product derivative `(L · exp(·) · Φ)' = (δ + 2ρ + n(L)) (L · exp(·) · Φ) - 1`. -/
theorem prod_exp_hasDerivAt {R : RamseyParams} (hR : R.δ + 2 * R.ρ = 1)
    {A : AlleeParams} {L Φ : ℝ → ℝ} {t : ℝ} (hLt : L t ≠ 0)
    (hL_d : HasDerivAt L (L t * alleeGrowthRate A (L t)) t)
    (hΦ_d : HasDerivAt Φ (-Real.exp (-t) / L t) t) :
    HasDerivAt (fun s ↦ L s * Real.exp s * Φ s)
      ((R.δ + 2 * R.ρ + alleeGrowthRate A (L t)) * (L t * Real.exp t * Φ t) - 1) t := by
  refine ((hL_d.mul (hasDerivAt_id t).exp).mul hΦ_d).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hR]; simp only [Pi.mul_apply, id_eq]
  calc
    (L t * alleeGrowthRate A (L t) * Real.exp t + L t * (Real.exp t * 1)) * Φ t +
        L t * Real.exp t * (-Real.exp (-t) / L t)
      = (1 + alleeGrowthRate A (L t)) * (L t * Real.exp t * Φ t) -
          (L t / L t) * (Real.exp t * Real.exp (-t)) := by ring
    _ = (1 + alleeGrowthRate A (L t)) * (L t * Real.exp t * Φ t) - 1 := by
      rw [div_self hLt, hexp, mul_one]

/-- Upgrade a strictly positive `IsRamseyAlleeSolOn` solution to `IsPontryaginExtremalOn`. -/
theorem isPontryaginExtremalOn_of_sol {P : NeoclassicalProduction} {R : RamseyParams}
    {A : AlleeParams} {k c L : ℝ → ℝ} (hsol : IsRamseyAlleeSolOn P R A k c L 0)
    (hc_pos : ∀ t ∈ Ici 0, 0 < c t) :
    IsPontryaginExtremalOn P R A k c
      (fun t ↦ Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) L 0 := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L 0).mp hsol with
    ⟨hL, hkC, hcC, hk_pos, _, hk_d, hc_d⟩
  refine (isPontryaginExtremalOn_iff P R A k c _ L 0).mpr
    ⟨hL, hkC, hcC, hk_pos, hc_pos, fun _ _ ↦ rfl, fun t ht ↦ ?_, hk_d⟩
  have hct := hc_pos t (mem_Ioi.mp ht).le
  have hpow_d : HasDerivAt (fun s : ℝ ↦ (c s) ^ (-1 / R.σ))
      ((-1 / R.σ) * (c t) ^ (-1 / R.σ - 1) *
        (R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t)))) t :=
    (HasDerivAt.rpow_const (p := -1 / R.σ) (hc_d t ht) (Or.inl hct.ne')).congr_deriv (by ring)
  refine ((hasDerivAt_exp_mul (a := -R.ρ) t).mul hpow_d).congr_deriv ?_
  have hsplit : (c t) ^ (-1 / R.σ - 1) * c t = (c t) ^ (-1 / R.σ) := by
    rw [show -1 / R.σ - 1 = -1 / R.σ + (-1 : ℝ) by ring, rpow_add hct, rpow_neg_one,
      mul_assoc, inv_mul_cancel₀ hct.ne', mul_one]
  have hσ_ne := R.σ_pos.ne'
  calc
    -R.ρ * Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) +
        Real.exp (-R.ρ * t) *
          ((-1 / R.σ) * (c t) ^ (-1 / R.σ - 1) *
            (R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))))
      = -R.ρ * (Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) -
          ((-1 / R.σ) * (-R.σ)) * Real.exp (-R.ρ * t) * ((c t) ^ (-1 / R.σ - 1) * c t) *
            (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t)) := by ring
    _ = -(Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) *
          (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t)) := by
      rw [hsplit, show (-1 / R.σ) * (-R.σ) = 1 by field_simp [hσ_ne]]; ring

/-- Closed-form vanishing antiderivative of `-exp(-t) / (1 + ε (1 + c exp(-t/4))^(-1/2))`. -/
@[expose] def alleePsi (ε c t : ℝ) : ℝ :=
  Real.exp (-t) + (4 / (3 * c)) * Real.exp (-3 * t / 4) -
    (8 * ε / c ^ 4) * ((Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 7) / 7 -
      2 * (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 5) / 5 +
      (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 3) / 3 - 8 / 105)

@[simp] theorem alleePsi_apply (ε c t : ℝ) :
    alleePsi ε c t = Real.exp (-t) + (4 / (3 * c)) * Real.exp (-3 * t / 4) -
      (8 * ε / c ^ 4) * ((Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 7) / 7 -
        2 * (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 5) / 5 +
        (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 3) / 3 - 8 / 105) := rfl

/-- Derivative of `alleePsi ε c` matching `-exp(-t) / L(t)` when `ε ^ 2 = 1`. -/
theorem alleePsi_hasDerivAt {ε c t : ℝ} (hε : ε ^ 2 = 1) (hc : c ≠ 0)
    (hu : 0 < 1 + c * Real.exp (-t / 4))
    (hL : 1 + ε * (1 + c * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) ≠ 0) :
    HasDerivAt (alleePsi ε c)
      (-Real.exp (-t) / (1 + ε * (1 + c * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ))) t := by
  let w : ℝ → ℝ := fun s ↦ Real.sqrt (1 + c * Real.exp (-s / 4))
  have hu_d : HasDerivAt (fun s : ℝ ↦ 1 + c * Real.exp (-s / 4))
      (-(1 / 4) * c * Real.exp (-t / 4)) t :=
    ((hasDerivAt_exp_neg_div 1 4 t).const_mul c |>.const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring_nf) |>.congr_deriv (by ring_nf)
  have hw_d := hu_d.sqrt hu.ne'
  have hpoly_d : HasDerivAt
      (fun s ↦ (w s ^ 7) / 7 - 2 * (w s ^ 5) / 5 + (w s ^ 3) / 3 - 8 / 105)
      ((7 * w t ^ 6 / 7 - 2 * (5 * w t ^ 4) / 5 + 3 * w t ^ 2 / 3) *
        ((-(1 / 4) * c * Real.exp (-t / 4)) / (2 * w t))) t := by
    refine (((((hw_d.pow 7).div_const 7).sub (((hw_d.pow 5).const_mul 2).div_const 5)).add
      ((hw_d.pow 3).div_const 3)).sub_const (8 / 105)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ (4 / (3 * c)) * Real.exp (-3 * s / 4))
      (-(1 / c) * Real.exp (-3 * t / 4)) t :=
    ((hasDerivAt_exp_neg_div 3 4 t).const_mul (4 / (3 * c))).congr_deriv (by field_simp [hc])
  refine (((hasDerivAt_neg_exp t).add hd2).sub
    (hpoly_d.const_mul (8 * ε / c ^ 4))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hwt_pos : 0 < w t := Real.sqrt_pos.mpr hu
  have hw2 : w t ^ 2 - 1 = c * Real.exp (-t / 4) := by rw [sq, Real.mul_self_sqrt hu.le]; ring
  have hw2_ne : w t ^ 2 - 1 ≠ 0 := by rw [hw2]; exact mul_ne_zero hc (Real.exp_pos _).ne'
  have hexp1 : Real.exp (-t / 4) = (w t ^ 2 - 1) / c := by rw [hw2]; field_simp [hc]
  have hexp3 : Real.exp (-3 * t / 4) = ((w t ^ 2 - 1) / c) ^ 3 := by
    rw [← hexp1, ← Real.exp_nat_mul]; ring_nf
  have hexp4 : Real.exp (-t) = ((w t ^ 2 - 1) / c) ^ 4 := by
    rw [← hexp1, ← Real.exp_nat_mul]; ring_nf
  have hrp_w : (1 + c * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) = 1 / w t := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow,
      one_div]
  have hwt_ne : w t + ε ≠ 0 := fun heq ↦ hL <| by
    have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
    rw [hrp_w, eq_neg_of_add_eq_zero_left heq]; field_simp [hε_ne]; linarith
  rw [hrp_w, hexp1, hexp3, hexp4]
  field_simp [hc, hwt_pos.ne', hw2_ne, hwt_ne]
  calc
    ((w t ^ 2 - 1) ^ 2 * (-(w t ^ 2 - 1) + -1) * 2 * 4 -
        -(w t * 8 * ε * (w t ^ 2 * (w t ^ 2 - 2) + 1))) * (w t + ε)
      = 8 * w t * (w t ^ 2 - 1) ^ 2 * (ε ^ 2 - w t ^ 2) := by ring
    _ = 8 * w t * (w t ^ 2 - 1) ^ 2 * (1 - w t ^ 2) := by rw [hε]
    _ = -(w t * (w t ^ 2 - 1) ^ 3 * 2 * 4) := by ring

/-- Tail limit `alleePsi ε c t → 0` as `t → ∞`. -/
theorem alleePsi_tendsto_zero (ε c : ℝ) : Tendsto (alleePsi ε c) atTop (𝓝 0) := by
  have h1 := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun t : ℝ ↦ (4 / (3 * c)) * Real.exp (-3 * t / 4)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_div_atTop (a := 3) (b := 4) (by norm_num)
      (by norm_num)).const_mul (4 / (3 * c))
  have hw_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + c * Real.exp (-t / 4))) atTop (𝓝 1) := by
    have hu : Tendsto (fun t : ℝ ↦ 1 + c * Real.exp (-t / 4)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_exp_neg_div_atTop (a := 1) (b := 4) (by norm_num) (by norm_num)).const_mul c)
    have h := continuous_sqrt.continuousAt.tendsto.comp hu
    rw [Real.sqrt_one] at h; exact h
  have hp : Continuous (fun x : ℝ ↦
      (8 * ε / c ^ 4) * (x ^ 7 / 7 - 2 * x ^ 5 / 5 + x ^ 3 / 3 - 8 / 105)) := by fun_prop
  have h3 : Tendsto (fun t : ℝ ↦ (8 * ε / c ^ 4) *
      ((Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 7) / 7 -
        2 * (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 5) / 5 +
        (Real.sqrt (1 + c * Real.exp (-t / 4)) ^ 3) / 3 - 8 / 105)) atTop (𝓝 0) := by
    have h := hp.continuousAt.tendsto.comp hw_lim
    rw [show (8 * ε / c ^ 4) * ((1 : ℝ) ^ 7 / 7 - 2 * (1 : ℝ) ^ 5 / 5 + (1 : ℝ) ^ 3 / 3 -
      8 / 105) = 0 by ring] at h
    exact h
  have h12 : Tendsto (fun t : ℝ ↦ Real.exp (-t) + (4 / (3 * c)) * Real.exp (-3 * t / 4))
      atTop (𝓝 0) := by simpa using h1.add h2
  convert h12.sub h3 using 1
  · ext t; dsimp [alleePsi]
  · norm_num

/-- Monotonicity of the auxiliary polynomial `x^7 / 7 - 2 x^5 / 5 + x^3 / 3 - 8 / 105`. -/
theorem poly_allee_monotone :
    Monotone (fun x : ℝ ↦ x ^ 7 / 7 - 2 * x ^ 5 / 5 + x ^ 3 / 3 - 8 / 105) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 7 / 7 - 2 * y ^ 5 / 5 + y ^ 3 / 3 - 8 / 105)
      (x ^ 2 * (x ^ 2 - 1) ^ 2) x := fun x ↦ by
    refine (((((hasDerivAt_pow 7 x).div_const 7).sub
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 5)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub_const (8 / 105)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  exact monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt)
    fun x ↦ by rw [(hd x).deriv]; positivity

/-- Nonnegativity of `a exp(-t) + b f(t)` when `f → 0` and `-a exp(-s) + b f'(s) ≤ 0`. -/
theorem tail_exp_linear_nonneg {f f' : ℝ → ℝ} (a b : ℝ)
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hlim : Tendsto f atTop (𝓝 0))
    (hnp : ∀ s : ℝ, -a * Real.exp (-s) + b * f' s ≤ 0) (t : ℝ) :
    0 ≤ a * Real.exp (-t) + b * f t := by
  let g : ℝ → ℝ := fun s ↦ a * Real.exp (-s) + b * f s
  have hg_d : ∀ s : ℝ, HasDerivAt g (-a * Real.exp (-s) + b * f' s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ a * Real.exp (-r)) (-a * Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg_exp s).const_mul a
    exact (hd1.add ((hf s).const_mul b)).congr_deriv (by ring)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ a * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_atTop zero_lt_one zero_lt_one).const_mul a
    simpa [g] using h1.add (hlim.const_mul b)
  change 0 ≤ g t
  exact nonneg_of_hasDerivAt_tail_nonpos
    (continuous_iff_continuousAt.mpr fun s ↦ (hg_d s).continuousAt).continuousOn
    (fun s _ ↦ hg_d s) (fun s _ ↦ hnp s) hg_lim

end Papers.arxiv_2509_14876

end
