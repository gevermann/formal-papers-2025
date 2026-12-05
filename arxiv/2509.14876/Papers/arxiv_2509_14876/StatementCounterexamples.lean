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
public import Papers.arxiv_2509_14876.WitnessCalculusHelpers

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramsey Optimal Growth with Allee Effect: Statement Counterexamples

Formal counterexamples to compiled-source statement discrepancies in Wang and Shikhman, *"Ramsey
model of optimal growth with Allee effect"* (`arXiv:2509.14876v1`), formalized in Lean with standard
Lean axioms:

1. **Section 3.2.2 consumption bounds & Case (III) overshoot**: Counterexamples to the missing
   `L₀^σ` factor in the consumption representation and lower bound, plus a coupled trajectory with
   `0 < c(t) < f(k(t))` strictly overshooting `k*_0` (`erratum_case3_transient_overshoot`).
2. **Section 3.3 numerical evaluations**: Exact steady-state and `D_x` bounds for `logProdW` and
   `caraProdW`.
3. **Sections 3.1 & 3.3 comparison and transversality**: Counterexamples without one-sided
   Lipschitz, forward time, or transversality (`erratum_convergence_without_transversality`, also
   satisfying `0 < c(t) < f(k(t))`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## Erratum 1 Counterexamples (Section 3.2.2) -/

/-- Counterexample to the consumption formula `c(t) = c₀ L₀^(-σ) exp(...) L(t)^(-σ)` at `t = 0`:
for any `c₀ > 0`, `σ > 0`, and `L₀ ∈ (0, 1)`, the formula evaluates to `c₀ L₀^(-2σ) ≠ c₀`. -/
theorem erratum_consumption_formula_at_zero {c₀ σ L₀ : ℝ} (hc₀ : 0 < c₀) (hσ : 0 < σ)
    (hL₀ : L₀ ∈ Ioo 0 1) :
    c₀ * L₀ ^ (-σ) * Real.exp 0 * Real.exp 0 * L₀ ^ (-σ) ≠ c₀ := by
  have hgt : 1 < L₀ ^ (-σ) := by
    rw [Real.rpow_neg hL₀.1.le, one_lt_inv₀ (Real.rpow_pos_of_pos hL₀.1 σ)]
    exact Real.rpow_lt_one hL₀.1.le hL₀.2 hσ
  simp only [Real.exp_zero, mul_one]; intro heq
  have h1 := lt_mul_of_one_lt_right hc₀ hgt
  have h2 := lt_mul_of_one_lt_right (mul_pos hc₀ (by linarith)) hgt
  linarith

/-- Counterexample to the consumption formula `c(t) = c₀ L₀^(-σ) exp(...) L(t)^(-σ)` at `t = 0`
for any `c₀ > 0`, `σ > 0`, and `L₀ > 0` with `L₀ ≠ 1`. -/
theorem erratum_consumption_formula_at_zero_ne_one {c₀ σ L₀ : ℝ} (hc₀ : 0 < c₀) (hσ : 0 < σ)
    (hL₀ : 0 < L₀) (hne : L₀ ≠ 1) :
    c₀ * L₀ ^ (-σ) * Real.exp 0 * Real.exp 0 * L₀ ^ (-σ) ≠ c₀ := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact erratum_consumption_formula_at_zero hc₀ hσ ⟨hL₀, hlt⟩
  · have hpow : L₀ ^ (-σ) < 1 := by
      rw [Real.rpow_neg hL₀.le, inv_lt_one₀ (Real.rpow_pos_of_pos hL₀ σ)]
      exact Real.one_lt_rpow hgt hσ
    simp only [Real.exp_zero, mul_one]; intro heq
    have h1 := mul_lt_of_lt_one_right hc₀ hpow
    have h2 := mul_lt_of_lt_one_right (mul_pos hc₀ (Real.rpow_pos_of_pos hL₀ (-σ))) hpow
    linarith

/-- Counterexample to the consumption lower bound `c(t) ≥ c₀ exp(σ(B - δ - ρ)t) L(t)^(-σ)` at
`t = 0`: omitting `L₀^σ` makes the RHS `c₀ L₀^(-σ) > c₀` for `L₀ ∈ (0, 1)`. -/
theorem erratum_consumption_lower_bound_at_zero {c₀ σ L₀ : ℝ} (hc₀ : 0 < c₀) (hσ : 0 < σ)
    (hL₀ : L₀ ∈ Ioo 0 1) : c₀ < c₀ * Real.exp 0 * L₀ ^ (-σ) := by
  have hgt : 1 < L₀ ^ (-σ) := by
    rw [Real.rpow_neg hL₀.1.le, one_lt_inv₀ (Real.rpow_pos_of_pos hL₀.1 σ)]
    exact Real.rpow_lt_one hL₀.1.le hL₀.2 hσ
  simp only [Real.exp_zero, mul_one]; exact lt_mul_of_one_lt_right hc₀ hgt

/-- Concrete coupled Ramsey–Allee trajectory with `L₀ = 1/2 ∈ (0, N)` and `0 < c₀ < f(k₀)`
violating both the paper's consumption representation and lower bound at `t = 0`. -/
theorem erratum_consumption_bounds_coupled_counterexample :
    ∃ (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      HasInadaConditions P ∧ 0 < k 0 ∧ c 0 < perCapitaOutput P (k 0) ∧
      A.r < R.δ ∧ L 0 = 1 / 2 ∧ L 0 ∈ Ioo 0 A.N ∧ IsRamseyAlleeSolOn P R A k c L 0 ∧
      0 < c 0 ∧
      c 0 * (L 0) ^ (-R.σ) * Real.exp 0 * Real.exp 0 * (L 0) ^ (-R.σ) ≠ c 0 ∧
      c 0 < c 0 * Real.exp 0 * (L 0) ^ (-R.σ) := by
  let R : RamseyParams := ⟨1 / 16, 7 / 8, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L : ℝ → ℝ := fun t ↦ 1 - (1 + 3 * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)
  let Φ : ℝ → ℝ := alleePsi (-1) 3
  let y : ℝ → ℝ := fun t ↦ L t * Real.exp t * Φ t
  have hL_pos : ∀ t : ℝ, 0 < L t := fun t ↦ by
    dsimp [L]; linarith [rpow_neg_half_lt_one (by linarith [Real.exp_pos (-A.r * t)] :
      1 < 1 + 3 * Real.exp (-A.r * t))]
  have hL_sol := allee_regime_one_half_closedForm (A := A) rfl rfl
  have hΦ_d : ∀ t : ℝ, HasDerivAt Φ (-Real.exp (-t) / L t) t := fun t ↦ by
    have hL_ne : 1 + (-1 : ℝ) * (1 + (3 : ℝ) * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) ≠ 0 := by
      have h := hL_pos t; dsimp [L, A] at h; ring_nf at h ⊢; linarith
    convert alleePsi_hasDerivAt (ε := -1) (c := 3) (t := t) (by norm_num) (by norm_num)
      (by positivity) hL_ne using 2
    dsimp [L, A]; ring_nf
  have hΦ_pos : ∀ t : ℝ, 0 < Φ t := fun t ↦ by
    have hpoly := poly_allee_monotone (Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-t / 4)] :
        (1 : ℝ) ≤ 1 + 3 * Real.exp (-t / 4))))
    norm_num at hpoly; dsimp only [Φ]; rw [alleePsi_apply]
    linarith [Real.exp_pos (-t), Real.exp_pos (-3 * t / 4)]
  have hy_d : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt y ((R.δ + 2 * R.ρ + alleeGrowthRate A (L t)) * y t - 1) t := fun t ht ↦
    prod_exp_hasDerivAt (by norm_num [R]) (hL_pos t).ne'
      (((isAlleePopulationOn_iff A L 0).mp hL_sol.1).2.1 t ht) (hΦ_d t)
  have hyC : ContinuousOn y (Ici 0) :=
    ((isAlleePopulationOn_iff A L 0).mp hL_sol.1).1.mul continuous_exp.continuousOn |>.mul
      (continuous_iff_continuousAt.mpr fun t ↦ (hΦ_d t).continuousAt).continuousOn
  obtain ⟨hsol, _, hk_pos, hc_pos, _, hc0_eq⟩ := ramseyAllee_of_ratio_ode (R := R) rfl (A := A)
    (L := L) (y := y) (z₀ := 1) one_pos hL_sol.1 hyC
    (fun t _ ↦ mul_pos (mul_pos (hL_pos t) (Real.exp_pos t)) (hΦ_pos t)) hy_d
  have hL0 : L 0 = 1 / 2 := hL_sol.2.1
  have hk0_pos : 0 < ratioZ R A L y 1 0 ^ 2 := hk_pos 0 self_mem_Ici
  have hc0 : 0 < ratioZ R A L y 1 0 ^ 2 / y 0 := hc_pos 0 self_mem_Ici
  have hΦ0 : Φ 0 = 19069 / 8505 := by
    dsimp only [Φ]; rw [alleePsi_apply]
    have hsqrt4 : Real.sqrt (1 + 3 * Real.exp (-0 / 4)) = 2 := by
      rw [show (1 : ℝ) + 3 * Real.exp (-0 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]; norm_num
  have hy0_gt : 1 < y 0 := by
    dsimp only [y]; rw [hL0, Real.exp_zero, hΦ0]; norm_num
  have hc0_lt : ratioZ R A L y 1 0 ^ 2 / y 0 <
      perCapitaOutput sqrtProd (ratioZ R A L y 1 0 ^ 2) := by
    rw [hc0_eq, show ratioZ R A L y 1 0 ^ 2 = 1 by simp,
      perCapitaOutput_sqrtProd zero_le_one, Real.sqrt_one, one_pow]
    exact (div_lt_one (by linarith)).mpr hy0_gt
  exact ⟨sqrtProd, R, A, _, _, L, hasInadaConditions_sqrtProd, hk0_pos, hc0_lt,
    by norm_num [A, R], hL0, hL_sol.2.2.1, hsol, hc0,
    erratum_consumption_formula_at_zero hc0 R.σ_pos (by rw [hL0]; norm_num),
    erratum_consumption_lower_bound_at_zero hc0 R.σ_pos (by rw [hL0]; norm_num)⟩

/-- Counterexample to the transient bound `k(t) ≤ k*_0` in Section 3.2.2 when `L₀ > M`:
with `L₀ = 3 > M = 2`, `r = 1/4`, `δ = 7/8`, a trajectory starting at `k₀ < k*_0 = 64/49`
strictly exceeds `k*_0` at a positive time `t₁ > 0` while satisfying `0 < c(t) < f(k(t))`. -/
theorem erratum_case3_transient_overshoot :
    ∃ (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      A.r = 1 / 4 ∧ A.N = 1 ∧ A.M = 2 ∧ R.δ = 7 / 8 ∧ A.r < R.δ ∧
      L 0 = 3 ∧ A.M < L 0 ∧ IsRamseyAlleeSolOn sqrtProd R A k c L 0 ∧ 0 < c 0 ∧
      k 0 < solowSteadyState sqrtProd (7 / 8) 0 ∧
      (∃ t₁ > (0 : ℝ), solowSteadyState sqrtProd (7 / 8) 0 < k t₁) ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t)) := by
  let R : RamseyParams := ⟨1 / 16, 7 / 8, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L : ℝ → ℝ := fun t ↦ 1 + (1 - (3 / 4) * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ)
  let Φp : ℝ → ℝ := alleePsi 1 (-3 / 4)
  let y : ℝ → ℝ := fun t ↦ L t * Real.exp t * (Φp t + 20)
  have hu_bounds : ∀ t ≥ (0 : ℝ), (1 / 4 : ℝ) ≤ 1 - (3 / 4) * Real.exp (-t / 4) ∧
      1 - (3 / 4) * Real.exp (-t / 4) < 1 := fun t ht ↦ by
    have hpos := Real.exp_pos (-t / 4)
    have hle := Real.exp_le_one_iff.mpr (by linarith : -t / 4 ≤ 0)
    exact ⟨by linarith, by linarith⟩
  have hL_gt2 : ∀ t ≥ (0 : ℝ), 2 < L t := fun t ht ↦ by
    obtain ⟨hu14, hu1⟩ := hu_bounds t ht
    dsimp [L]; rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by linarith)]
    linarith [one_lt_inv₀ (Real.rpow_pos_of_pos (by linarith) (1 / 2)) |>.mpr
      (Real.rpow_lt_one (by linarith) hu1 (by norm_num))]
  have hL_isSol : IsAlleePopulationOn A L 0 := by
    let c : ℝ := -3 / 4
    have hL_eq : (fun t ↦ 1 + (1 : ℝ) * (1 + c * Real.exp (-A.r * t)) ^ (-1 / 2 : ℝ)) = L := by
      ext t; dsimp [L, A, c]; ring_nf
    have hmain := allee_closedForm_isSol (A := A) rfl rfl (ε := 1) (c := c) (by norm_num)
      (by norm_num [c]) fun t ht ↦ by
        have h := hL_gt2 t ht; dsimp [L, A, c] at h ⊢; ring_nf at h ⊢; linarith
    rw [hL_eq] at hmain; exact hmain.1
  have hΦp_d : ∀ t ≥ (0 : ℝ), HasDerivAt Φp (-Real.exp (-t) / L t) t := fun t ht ↦ by
    obtain ⟨hu14, _⟩ := hu_bounds t ht
    have hL_ne : 1 + (1 : ℝ) * (1 + (-3 / 4 : ℝ) * Real.exp (-t / 4)) ^ (-1 / 2 : ℝ) ≠ 0 := by
      have h := hL_gt2 t ht; dsimp [L] at h; ring_nf at h ⊢; linarith
    convert alleePsi_hasDerivAt (ε := 1) (c := -3 / 4) (t := t) (by norm_num) (by norm_num)
      (by linarith) hL_ne using 2
    dsimp [L]; ring_nf
  have hΦp_lb : ∀ t ≥ (0 : ℝ), (18 : ℝ) ≤ Φp t + 20 := fun t ht ↦ by
    obtain ⟨_, hu1⟩ := hu_bounds t ht
    set u : ℝ := Real.sqrt (1 + (-3 / 4 : ℝ) * Real.exp (-t / 4))
    have hwt_le : u ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    have hpoly := poly_allee_monotone hwt_le; norm_num at hpoly
    have hpoly0 : u ^ 7 / 7 - 2 * u ^ 5 / 5 + u ^ 3 / 3 - 8 / 105 ≤ 0 := by linarith
    have hexp1 := Real.exp_le_one_iff.mpr (by linarith : -3 * t / 4 ≤ 0)
    have hexp2 := Real.exp_pos (-t)
    have hΦp_eq : Φp t = Real.exp (-t) - (16 / 9 : ℝ) * Real.exp (-3 * t / 4) -
        (2048 / 81 : ℝ) * (u ^ 7 / 7 - 2 * u ^ 5 / 5 + u ^ 3 / 3 - 8 / 105) := by
      dsimp only [Φp, u]; rw [alleePsi_apply]; norm_num; ring
    rw [hΦp_eq]; linarith
  have hy_lb : ∀ t ≥ (0 : ℝ), 18 * L t * Real.exp t ≤ y t := fun t ht ↦ by
    have h2 := mul_pos (by linarith [hL_gt2 t ht] : 0 < L t) (Real.exp_pos t)
    dsimp [y]; nlinarith [hΦp_lb t ht]
  have hy_d : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt y ((R.δ + 2 * R.ρ + alleeGrowthRate A (L t)) * y t - 1) t := fun t ht ↦
    prod_exp_hasDerivAt (by norm_num [R])
      (by linarith [hL_gt2 t (mem_Ioi.mp ht).le] : 0 < L t).ne'
      (((isAlleePopulationOn_iff A L 0).mp hL_isSol).2.1 t ht)
      (by simpa using (hΦp_d t (mem_Ioi.mp ht).le).add_const 20)
  have hyC : ContinuousOn y (Ici 0) := by
    have hΦC : ContinuousOn Φp (Ici 0) := fun t ht ↦
      (hΦp_d t (mem_Ici.mp ht)).continuousAt.continuousWithinAt
    exact ((isAlleePopulationOn_iff A L 0).mp hL_isSol).1.mul continuous_exp.continuousOn |>.mul
      (hΦC.add continuousOn_const)
  let z₀ : ℝ := 127 / 112
  obtain ⟨hsol, hz_pos, hk_pos, hc_pos, hk0, hc0⟩ := ramseyAllee_of_ratio_ode (R := R) rfl
    (A := A) (L := L) (y := y) (z₀ := z₀) (by norm_num) hL_isSol hyC
    (fun t ht ↦ lt_of_lt_of_le (by positivity [hL_gt2 t (mem_Ici.mp ht)]) (hy_lb t (mem_Ici.mp ht)))
    hy_d
  set z := ratioZ R A L y z₀
  let k : ℝ → ℝ := fun t ↦ z t ^ 2
  let c : ℝ → ℝ := fun t ↦ k t / y t
  have hsolow_eq : solowSteadyState sqrtProd (7 / 8) 0 = 64 / 49 := by
    rw [solowSteadyState_sqrtProd (by norm_num)]; norm_num
  have hquarter : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hL0 : L 0 = 3 := by
    dsimp [L]
    rw [neg_zero, zero_div, Real.exp_zero, mul_one, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
      hquarter]; norm_num
  have hk0_lt : k 0 < solowSteadyState sqrtProd (7 / 8) 0 := by
    dsimp only [k]; rw [hk0, hsolow_eq]; norm_num [z₀]
  have hqC := ratioQ_continuousOn (R := R) (A := A)
    ((isAlleePopulationOn_iff A L 0).mp hL_isSol).1 hyC
    (fun s hs ↦ lt_of_lt_of_le (by positivity [hL_gt2 s (mem_Ici.mp hs)])
      (hy_lb s (mem_Ici.mp hs)))
  have h_overshoot : ∃ t₁ > (0 : ℝ), solowSteadyState sqrtProd (7 / 8) 0 < k t₁ := by
    rw [hsolow_eq]
    by_cases hex : ∃ t₁ ∈ Ioc (0 : ℝ) 1, (8 / 7 : ℝ) < z t₁
    · obtain ⟨t₁, ht₁, hz₁⟩ := hex; exact ⟨t₁, ht₁.1, by dsimp only [k]; nlinarith⟩
    · push Not at hex
      have hz_le01 : ∀ s ∈ Icc (0 : ℝ) 1, z s ≤ 8 / 7 := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · have hz0 : z 0 = z₀ := by dsimp only [z]; simp
          rw [hz0]; norm_num [z₀]
        · exact hex s ⟨hs_pos, hs.2⟩
      have hz_d := ratioZ_hasDerivAt hqC z₀
      have hz_lb_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
          (1 / 56 : ℝ) ≤ 1 / 2 - (1 / 2) * ratioQ R A L y s * z s := fun s hs ↦ by
        have hexp_q : (3 / 4 : ℝ) ≤ Real.exp (-s / 4) := by
          linarith [Real.add_one_lt_exp (by norm_num : (-1 / 4 : ℝ) ≠ 0),
            Real.exp_le_exp.mpr (by linarith [hs.2] : -1 / 4 ≤ -s / 4)]
        have hu_pos : 0 < 1 - (3 / 4 : ℝ) * Real.exp (-s / 4) := by linarith [hu_bounds s hs.1]
        have hu_lt : 1 - (3 / 4 : ℝ) * Real.exp (-s / 4) < 49 / 100 := by linarith
        have hrp_gt : (10 / 7 : ℝ) < (1 - (3 / 4) * Real.exp (-s / 4)) ^ (-1 / 2 : ℝ) := by
          have h49 : (49 / 100 : ℝ) ^ (-1 / 2 : ℝ) = 10 / 7 := by
            rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [← h49]; exact Real.rpow_lt_rpow_of_neg hu_pos hu_lt (by norm_num)
        have hLs_gt : (17 / 7 : ℝ) < L s := by dsimp only [L]; linarith
        have hn_ub : alleeGrowthRate A (L s) < -15 / 196 := by
          rw [alleeGrowthRate_apply]; norm_num [A]; nlinarith
        have hy_gt : (306 / 7 : ℝ) < y s := by
          have h1 := hy_lb s hs.1; have hexp1 := Real.one_le_exp hs.1; nlinarith
        have hy_inv : 1 / y s < 7 / 306 :=
          (one_div_lt_one_div_of_lt (by norm_num) hy_gt).trans_eq (by norm_num)
        have hqs_ub : ratioQ R A L y s < 27 / 32 := by
          rw [ratioQ_apply]; dsimp only [R]; linarith
        nlinarith [hz_pos s hs.1, hz_le01 s hs]
      let g : ℝ → ℝ := fun s ↦ z s - (1 / 56 : ℝ) * s
      have hg_d : ∀ s, HasDerivAt g (1 / 2 - (1 / 2) * ratioQ R A L y (max s 0) * z s - 1 / 56) s :=
        fun s ↦ ((hz_d s).sub ((hasDerivAt_id s).const_mul (1 / 56 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      have hgle := le_of_hasDerivAt_nonneg (a := 0) (b := 1) zero_le_one
        (fun s _ ↦ hg_d s) fun s hs ↦ by
          rw [max_eq_left hs.1.le]; linarith [hz_lb_deriv s (Ioo_subset_Icc_self hs)]
      have hz0 : z 0 = z₀ := by dsimp only [z]; simp
      have hz1_gt : (8 / 7 : ℝ) < z 1 := by
        dsimp only [g] at hgle; rw [hz0] at hgle; norm_num [z₀] at hgle ⊢; linarith
      exact ⟨1, zero_lt_one, by dsimp only [k]; nlinarith⟩
  have hc_savings : ∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t) := fun t ht ↦ by
    have hL_le3 : ∀ s ≥ (0 : ℝ), L s ≤ 3 := fun s hs ↦ by
      obtain ⟨hu14, _⟩ := hu_bounds s hs
      have hle : (1 - (3 / 4) * Real.exp (-s / 4)) ^ (-1 / 2 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hu14 (by norm_num)).trans_eq hquarter
      dsimp only [L]; linarith
    have hq_lb : ∀ s ≥ (0 : ℝ), (5 / 8 : ℝ) ≤ ratioQ R A L y s := fun s hs ↦ by
      have hLs2 := hL_gt2 s hs; have hLs3 := hL_le3 s hs
      have hn : -(1 / 4 : ℝ) ≤ alleeGrowthRate A (L s) := by
        rw [alleeGrowthRate_apply]; norm_num [A]; nlinarith
      have hy_pos_s : 0 < y s := lt_of_lt_of_le (by positivity [hLs2]) (hy_lb s hs)
      have hy_inv := one_div_pos.mpr hy_pos_s
      rw [ratioQ_apply]; dsimp only [R]; linarith
    have hzt_pos : 0 < z t := hz_pos t ht
    have hzt_le : z t ≤ 8 / 5 :=
      (ratioZ_le_inv_of_ratioQ_ge (R := R) (A := A) (L := L) (y := y) (z₀ := z₀)
        (c := 5 / 8) (by norm_num) (by norm_num [z₀]) hqC hq_lb ht).trans_eq (by norm_num)
    have hy_gt36 : (36 : ℝ) < y t := by
      have h1 := hy_lb t ht; have h2 := hL_gt2 t ht; have hexp := Real.one_le_exp ht; nlinarith
    have hfk : perCapitaOutput sqrtProd (k t) = z t := by
      rw [perCapitaOutput_sqrtProd (hk_pos t ht).le, Real.sqrt_sq hzt_pos.le]
    refine ⟨hc_pos t ht, ?_⟩
    rw [hfk]; dsimp only [c, k]
    rw [sq, mul_div_assoc, mul_lt_iff_lt_one_right hzt_pos, div_lt_one (by linarith)]
    linarith
  exact ⟨R, A, k, c, L, rfl, rfl, rfl, rfl, by norm_num [A, R], hL0, by rw [hL0]; norm_num [A],
    hsol, hc_pos 0 self_mem_Ici, hk0_lt, h_overshoot, hc_savings⟩

/-! ## Erratum 2 Counterexamples (Section 3.3 Numerical Evaluations) -/

private theorem log_100_7_and_200_19_bounds :
    (265 / 100 : ℝ) < Real.log (100 / 7) ∧ Real.log (100 / 7) < 266 / 100 ∧
    (235 / 100 : ℝ) < Real.log (200 / 19) ∧ Real.log (200 / 19) < 236 / 100 := by
  have h_ub : ∀ {x y : ℝ}, 0 ≤ x → 0 < y →
      y < ∑ i ∈ Finset.range 11, x ^ i / (Nat.factorial i : ℝ) → Real.log y < x :=
    fun {x y} hx hy h ↦ by
      rw [← Real.log_exp x]; exact Real.log_lt_log hy (h.trans_le (Real.sum_le_exp_of_nonneg hx 11))
  have h_lb : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 →
      (∑ i ∈ Finset.range 5, x ^ i / (Nat.factorial i : ℝ) + x ^ 5 / 96) ^ 4 < y →
      4 * x < Real.log y := fun {x y} hx0 hx1 hlt ↦ by
    have hnorm : ‖x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
    have hb := Real.exp_bound hnorm (n := 5) (by norm_num)
    rw [abs_of_nonneg hx0, abs_sub_le_iff] at hb
    have h5 : x ^ 5 * ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℝ) * 5) ≤ x ^ 5 / 96 := by
      have hnn := pow_nonneg hx0 5; norm_num; linarith
    have hexp1 : Real.exp x ≤ ∑ i ∈ Finset.range 5, x ^ i / (Nat.factorial i : ℝ) + x ^ 5 / 96 :=
      by linarith [hb.2]
    have hexp4 : Real.exp (4 * x) < y := by
      rw [show (4 * x : ℝ) = (4 : ℕ) * x by norm_num, Real.exp_nat_mul]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos x).le hexp1 4) hlt
    rw [← Real.log_exp (4 * x)]; exact Real.log_lt_log (Real.exp_pos _) hexp4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h_lb (x := 53 / 80) (y := 100 / 7) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ]; norm_num)]
  · exact h_ub (x := 266 / 100) (y := 100 / 7) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ]; norm_num)
  · linarith [h_lb (x := 47 / 80) (y := 200 / 19) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ]; norm_num)]
  · exact h_ub (x := 236 / 100) (y := 200 / 19) (by norm_num) (by norm_num)
      (by simp [Finset.sum_range_succ]; norm_num)

private theorem hasDerivAt_sq_div2 (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
  convert (hasDerivAt_pow 2 y).div_const 2 using 1; norm_num

private theorem hasDerivAt_cube_div3 (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (y ^ 2) y := by
  convert (hasDerivAt_pow 3 y).div_const 3 using 1; norm_num

private theorem log_one_add_poly_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hd_log : ∀ y ∈ Icc 0 x, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y :=
    fun y hy ↦ by simpa using (hasDerivAt_const_add_id 1 y).log (by linarith [hy.1])
  refine ⟨?_, ?_⟩
  · simpa using le_of_hasDerivAt_nonneg hx
      (fun y hy ↦ (hd_log y hy).sub ((hasDerivAt_id y).sub (hasDerivAt_sq_div2 y))) fun y hy ↦ by
        have hpos : 0 < 1 + y := by linarith [hy.1]
        rw [show 1 / (1 + y) - (1 - y) = y ^ 2 / (1 + y) by field_simp [hpos.ne']; ring]; positivity
  · simpa using le_of_hasDerivAt_nonneg hx
      (fun y hy ↦ (((hasDerivAt_id y).sub (hasDerivAt_sq_div2 y)).add
        (hasDerivAt_cube_div3 y)).sub (hd_log y hy)) fun y hy ↦ by
        have hy0 := hy.1; have hpos : 0 < 1 + y := by linarith
        rw [show (1 - y + y ^ 2) - 1 / (1 + y) = y ^ 3 / (1 + y) by field_simp [hpos.ne']; ring]
        positivity

private theorem exp_neg_poly_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 : ∀ y : ℝ, 1 - y ≤ Real.exp (-y) := fun y ↦ by linarith [Real.add_one_le_exp (-y)]
  have hd_cube6 : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (z ^ 2 / 2) z := fun z ↦ by
    convert (hasDerivAt_pow 3 z).div_const 6 using 1; norm_num; ring
  have h2 : ∀ y ≥ (0 : ℝ), Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := fun y hy ↦ by
    simpa using le_of_hasDerivAt_nonneg hy
      (fun z _ ↦ (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).add
        (hasDerivAt_sq_div2 z)).sub (hasDerivAt_neg_exp z)) fun z _ ↦ by linarith [h1 z]
  refine ⟨?_, h2 x hx⟩
  simpa using le_of_hasDerivAt_nonneg hx
    (fun z _ ↦ (hasDerivAt_neg_exp z).sub ((((hasDerivAt_const z (1 : ℝ)).sub
      (hasDerivAt_id z)).add (hasDerivAt_sq_div2 z)).sub (hd_cube6 z)))
    fun z hz ↦ by linarith [h2 z hz.1.le]

/-- Counterexample and exact verification for the logarithmic production steady states and ratio
difference `D_x` in Section 3.3 at `(δ, ρ, r) = (0.075, 0.02, 0.025)`. -/
theorem erratum_logProd_steadyStates_and_dx :
    let k_neg_r := ramseySteadyState logProdW (1 / 50) (3 / 40) (-1 / 40)
    let k_zero := ramseySteadyState logProdW (1 / 50) (3 / 40) 0
    let h_log : ℝ → ℝ := fun k ↦ perCapitaOutput logProdW k / k - deriv (perCapitaOutput logProdW) k
    k_neg_r = 93 / 7 ∧ k_zero = 181 / 19 ∧
    deriv (perCapitaOutput logProdW) (42857 / 1000000) ≠ 1 / 50 + 3 / 40 + (-1 / 40) ∧
    deriv (perCapitaOutput logProdW) (5263 / 1000000) ≠ 1 / 50 + 3 / 40 + 0 ∧
    h_log k_neg_r - h_log k_zero < -3 / 200 ∧ (-3 : ℝ) / 200 < -123 / 100000 ∧
    1 / 100 < h_log (42857 / 1000000) - h_log (5263 / 1000000) := by
  intro k_neg_r k_zero h_log
  have hk1 : k_neg_r = 93 / 7 := by
    have hd : deriv (perCapitaOutput logProdW) (93 / 7) = 1 / 50 + 3 / 40 + (-1 / 40) := by
      rw [deriv_perCapitaOutput_logProdW (by norm_num)]; norm_num
    exact (eq_ramseySteadyState_of_exists logProdW ⟨93 / 7, by norm_num, hd⟩ (by norm_num) hd).symm
  have hk0 : k_zero = 181 / 19 := by
    have hd : deriv (perCapitaOutput logProdW) (181 / 19) = 1 / 50 + 3 / 40 + 0 := by
      rw [deriv_perCapitaOutput_logProdW (by norm_num)]; norm_num
    exact (eq_ramseySteadyState_of_exists logProdW ⟨181 / 19, by norm_num, hd⟩
      (by norm_num) hd).symm
  obtain ⟨_, hlog100_ub, hlog200_lb, _⟩ := log_100_7_and_200_19_bounds
  have hdx : h_log k_neg_r - h_log k_zero < -3 / 200 := by
    simp only [h_log]
    rw [hk1, hk0, perCapitaOutput_logProdW (by norm_num), perCapitaOutput_logProdW (by norm_num),
      deriv_perCapitaOutput_logProdW (by norm_num), deriv_perCapitaOutput_logProdW (by norm_num),
      show (1 : ℝ) + 93 / 7 = 100 / 7 by norm_num, show (1 : ℝ) + 181 / 19 = 200 / 19 by norm_num]
    linarith
  have hrep : 1 / 100 < h_log (42857 / 1000000) - h_log (5263 / 1000000) := by
    obtain ⟨hlb1, _⟩ := log_one_add_poly_bounds (x := 42857 / 1000000) (by norm_num)
    obtain ⟨_, hub0⟩ := log_one_add_poly_bounds (x := 5263 / 1000000) (by norm_num)
    simp only [h_log]
    rw [perCapitaOutput_logProdW (by norm_num), perCapitaOutput_logProdW (by norm_num),
      deriv_perCapitaOutput_logProdW (by norm_num), deriv_perCapitaOutput_logProdW (by norm_num)]
    linarith
  refine ⟨hk1, hk0, ?_, ?_, hdx, by norm_num, hrep⟩
  · rw [deriv_perCapitaOutput_logProdW (by norm_num)]; norm_num
  · rw [deriv_perCapitaOutput_logProdW (by norm_num)]; norm_num

/-- Counterexample and exact verification for the CARA production steady states and ratio difference
`D_x` in Section 3.3 at `(δ, ρ, r) = (0.075, 0.02, 0.025)`. -/
theorem erratum_caraProd_steadyStates_and_dx :
    let k_neg_r := ramseySteadyState caraProdW (1 / 50) (3 / 40) (-1 / 40)
    let k_zero := ramseySteadyState caraProdW (1 / 50) (3 / 40) 0
    let h_cara : ℝ → ℝ :=
      fun k ↦ perCapitaOutput caraProdW k / k - deriv (perCapitaOutput caraProdW) k
    k_neg_r = Real.log (100 / 7) ∧ k_zero = Real.log (200 / 19) ∧
    deriv (perCapitaOutput caraProdW) (35667 / 1000000) ≠ 1 / 50 + 3 / 40 + (-1 / 40) ∧
    deriv (perCapitaOutput caraProdW) (5129 / 1000000) ≠ 1 / 50 + 3 / 40 + 0 ∧
    h_cara k_neg_r - h_cara k_zero < -1 / 200 ∧ (-1 : ℝ) / 200 < -145 / 100000 ∧
    1 / 100 < h_cara (35667 / 1000000) - h_cara (5129 / 1000000) := by
  intro k_neg_r k_zero h_cara
  have hk1_pos : 0 < Real.log (100 / 7) := Real.log_pos (by norm_num)
  have hk0_pos : 0 < Real.log (200 / 19) := Real.log_pos (by norm_num)
  have hk1 : k_neg_r = Real.log (100 / 7) := by
    have hd : deriv (perCapitaOutput caraProdW) (Real.log (100 / 7)) =
        1 / 50 + 3 / 40 + (-1 / 40) := by
      rw [deriv_perCapitaOutput_caraProdW hk1_pos, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (eq_ramseySteadyState_of_exists caraProdW ⟨_, hk1_pos, hd⟩ hk1_pos hd).symm
  have hk0 : k_zero = Real.log (200 / 19) := by
    have hd : deriv (perCapitaOutput caraProdW) (Real.log (200 / 19)) = 1 / 50 + 3 / 40 + 0 := by
      rw [deriv_perCapitaOutput_caraProdW hk0_pos, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (eq_ramseySteadyState_of_exists caraProdW ⟨_, hk0_pos, hd⟩ hk0_pos hd).symm
  obtain ⟨hlog100_lb, _, _, hlog200_ub⟩ := log_100_7_and_200_19_bounds
  have hdx : h_cara k_neg_r - h_cara k_zero < -1 / 200 := by
    simp only [h_cara]
    rw [hk1, hk0, perCapitaOutput_caraProdW hk1_pos.le, perCapitaOutput_caraProdW hk0_pos.le,
      deriv_perCapitaOutput_caraProdW hk1_pos, deriv_perCapitaOutput_caraProdW hk0_pos,
      Real.exp_neg, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
    have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 93 / 100) (by norm_num) hlog100_lb
    have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 181 / 200) hk0_pos hlog200_ub
    linarith
  have hrep : 1 / 100 < h_cara (35667 / 1000000) - h_cara (5129 / 1000000) := by
    obtain ⟨_, hub1⟩ := exp_neg_poly_bounds (x := 35667 / 1000000) (by norm_num)
    obtain ⟨hlb0, hub0⟩ := exp_neg_poly_bounds (x := 5129 / 1000000) (by norm_num)
    simp only [h_cara]
    rw [perCapitaOutput_caraProdW (by norm_num), perCapitaOutput_caraProdW (by norm_num),
      deriv_perCapitaOutput_caraProdW (by norm_num), deriv_perCapitaOutput_caraProdW (by norm_num)]
    linarith
  have hne1 : deriv (perCapitaOutput caraProdW) (35667 / 1000000) ≠
      1 / 50 + 3 / 40 + (-1 / 40) := by
    rw [deriv_perCapitaOutput_caraProdW (by norm_num)]
    linarith [(exp_neg_poly_bounds (x := 35667 / 1000000) (by norm_num)).1]
  have hne0 : deriv (perCapitaOutput caraProdW) (5129 / 1000000) ≠ 1 / 50 + 3 / 40 + 0 := by
    rw [deriv_perCapitaOutput_caraProdW (by norm_num)]
    linarith [(exp_neg_poly_bounds (x := 5129 / 1000000) (by norm_num)).1]
  exact ⟨hk1, hk0, hne1, hne0, hdx, by norm_num, hrep⟩

/-! ## Erratum 3 Counterexamples (ODE Comparison and Convergence Without Transversality) -/

/-- Counterexample to Theorem 3.1 without a one-sided Lipschitz hypothesis:
Peano non-uniqueness for `u' = 2 √(max u 0)` with `u₁(0) = u₂(0) = 0`, `u₁(1) = 1 > 0 = u₂(1)`. -/
theorem erratum_comparison_without_lipschitz :
    let φ : ℝ → ℝ → ℝ := fun _ u ↦ 2 * Real.sqrt (max u 0)
    let u₁ : ℝ → ℝ := fun t ↦ if 0 ≤ t then t ^ 2 else 0
    let u₂ : ℝ → ℝ := fun _ ↦ 0
    Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2) ∧ u₁ 0 = u₂ 0 ∧
    (∀ t, HasDerivAt u₁ (φ t (u₁ t)) t) ∧ (∀ t, HasDerivAt u₂ (φ t (u₂ t)) t) ∧
    (∀ t u, φ t u ≤ φ t u) ∧ ¬ (u₁ 1 ≤ u₂ 1) := by
  intro φ u₁ u₂
  refine ⟨by fun_prop, by simp [u₁, u₂], ?_, ?_, fun _ _ ↦ le_rfl, by norm_num [u₁, u₂]⟩
  · intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : u₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact ite_eq_right (not_le_of_gt (mem_Iio.mp hs))
      rw [show φ t (u₁ t) = 0 by simp [φ, u₁, not_le_of_gt ht]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [show φ 0 (u₁ 0) = 0 by simp [φ, u₁], hasDerivAt_iff_tendsto]
      have hbound : Tendsto (fun x : ℝ ↦ ‖x‖) (𝓝 0) (𝓝 0) :=
        continuous_norm.continuousAt.tendsto.trans (by simp)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun x ↦ by positivity) fun x ↦ ?_
      simp only [u₁, le_rfl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_zero, norm_eq_abs]
      split_ifs with hx
      · rw [abs_sq, abs_of_nonneg hx]
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [sq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      · simp
    · have hev : u₁ =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact ite_eq_left (mem_Ioi.mp hs).le
      have hval : φ t (u₁ t) = 2 * t := by
        dsimp [φ, u₁]; rw [ite_eq_left ht.le, max_eq_left (sq_nonneg t), Real.sqrt_sq ht.le]
      rw [hval]; simpa using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hev
  · intro t; simpa [φ, u₂] using hasDerivAt_const t (0 : ℝ)

/-- Counterexample to Theorem 3.1 for backward time `t < 0`:
with `φ₁ = 0 ≤ 1 = φ₂` and `u₁(0) = u₂(0) = 0`, we have `u₁(-1) = 0 > -1 = u₂(-1)`. -/
theorem erratum_comparison_backward_time :
    let φ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let φ₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₁ : ℝ → ℝ := fun _ ↦ 0
    let u₂ : ℝ → ℝ := fun t ↦ t
    u₁ 0 = u₂ 0 ∧ (∀ t, HasDerivAt u₁ (φ₁ t (u₁ t)) t) ∧
    (∀ t, HasDerivAt u₂ (φ₂ t (u₂ t)) t) ∧ (∀ t u, φ₁ t u ≤ φ₂ t u) ∧ ¬ (u₁ (-1) ≤ u₂ (-1)) := by
  intro φ₁ φ₂ u₁ u₂
  exact ⟨rfl, fun t ↦ hasDerivAt_const t 0, fun t ↦ hasDerivAt_id t, fun _ _ ↦ zero_le_one,
    by norm_num [u₁, u₂]⟩

private theorem erratum3_z_le_one :
    let R : RamseyParams := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩
    let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
    let L : ℝ → ℝ := fun _ ↦ 2
    let y : ℝ → ℝ := fun t ↦ (1 + 5 * Real.exp (3 * t)) / 3
    ∀ t ≥ (0 : ℝ), ratioZ R A L y 1 t ≤ 1 := by
  intro R A L y t ht
  have hy_pos : ∀ s : ℝ, 0 < y s := fun s ↦ by dsimp [y]; positivity
  have hqC := ratioQ_continuousOn (R := R) (A := A) (continuousOn_const : ContinuousOn L (Ici 0))
    (by fun_prop : Continuous y).continuousOn (fun s _ ↦ hy_pos s)
  have hq_lb : ∀ s ≥ (0 : ℝ), (1 : ℝ) ≤ ratioQ R A L y s := fun s _ ↦ by
    have hn : alleeGrowthRate A (L s) = 0 := by rw [alleeGrowthRate_apply]; norm_num [L, A]
    have h1 := one_div_pos.mpr (hy_pos s)
    change (1 : ℝ) ≤ R.δ + alleeGrowthRate A (L s) + 1 / y s
    rw [hn]; dsimp [R]; linarith
  simpa using ratioZ_le_inv_of_ratioQ_ge one_pos (by norm_num) hqC hq_lb ht

private theorem erratum3_z_tendsto_one :
    let R : RamseyParams := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩
    let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
    let L : ℝ → ℝ := fun _ ↦ 2
    let y : ℝ → ℝ := fun t ↦ (1 + 5 * Real.exp (3 * t)) / 3
    Tendsto (ratioZ R A L y 1) atTop (𝓝 1) := by
  intro R A L y
  have hy_pos : ∀ t : ℝ, 0 < y t := fun t ↦ by dsimp [y]; positivity
  have hyC : Continuous y := by fun_prop
  have hqC := ratioQ_continuousOn (R := R) (A := A) (continuousOn_const : ContinuousOn L (Ici 0))
    hyC.continuousOn (fun t _ ↦ hy_pos t)
  have hz_d := ratioZ_hasDerivAt hqC 1
  have hz_pos : ∀ t ≥ (0 : ℝ), 0 < ratioZ R A L y 1 t := fun t ht ↦ ratioZ_pos one_pos ht
  have hz_le1 : ∀ t ≥ (0 : ℝ), ratioZ R A L y 1 t ≤ 1 := erratum3_z_le_one
  have hz_lb : ∀ t ≥ (0 : ℝ), 1 - (3 / 10 : ℝ) * Real.exp (-t / 2) ≤ ratioZ R A L y 1 t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦
      -(Real.exp (s / 2) * (1 - ratioZ R A L y 1 s) + (3 / 10 : ℝ) * Real.exp (-5 * s / 2))
    have hg_d : ∀ s : ℝ, HasDerivAt g
        ((3 / 4 : ℝ) * Real.exp (-5 * s / 2) -
          Real.exp (s / 2) * ((1 / 2) * (ratioQ R A L y (max s 0) - 1) * ratioZ R A L y 1 s))
        s := fun s ↦ by
      have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) ((1 / 2) * Real.exp (s / 2)) s := by
        have h := hasDerivAt_exp_mul (a := 1 / 2) s; convert h using 1 <;> ring_nf
      have he2 : HasDerivAt (fun r : ℝ ↦ (3 / 10 : ℝ) * Real.exp (-5 * r / 2))
          (-(3 / 4 : ℝ) * Real.exp (-5 * s / 2)) s :=
        ((hasDerivAt_exp_neg_div 5 2 s).const_mul (3 / 10)).congr_deriv (by ring)
      refine ((he1.mul ((hz_d s).const_sub 1)).add he2).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hgle := le_of_hasDerivAt_nonneg ht (fun s _ ↦ hg_d s) fun s hs ↦ by
      have hs0 := hs.1.le; rw [max_eq_left hs0]
      have hn : alleeGrowthRate A (L s) = 0 := by rw [alleeGrowthRate_apply]; norm_num [L, A]
      have hqs_sub : ratioQ R A L y s - 1 = 3 / (1 + 5 * Real.exp (3 * s)) := by
        change R.δ + alleeGrowthRate A (L s) + 1 / y s - 1 = 3 / (1 + 5 * Real.exp (3 * s))
        rw [hn]; dsimp [R, y]; field_simp; ring
      have hq_le : ratioQ R A L y s - 1 ≤ (3 / 2 : ℝ) * Real.exp (-3 * s) := by
        rw [hqs_sub]
        calc (3 : ℝ) / (1 + 5 * Real.exp (3 * s)) ≤ 3 / (2 * Real.exp (3 * s)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (by linarith [Real.exp_pos (3 * s)])
          _ = (3 / 2 : ℝ) * Real.exp (-3 * s) := by
              rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show -(3 * s) = -3 * s by ring]; ring
      have hexp_mul : Real.exp (s / 2) * Real.exp (-3 * s) = Real.exp (-5 * s / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hterm1 : (1 / 2 : ℝ) * (ratioQ R A L y s - 1) * ratioZ R A L y 1 s ≤
          (3 / 4 : ℝ) * Real.exp (-3 * s) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) (hz_le1 s hs0)
          (hz_pos s hs0).le (by positivity)).trans_eq (by ring)
      have hterm2 := mul_le_mul_of_nonneg_left hterm1 (Real.exp_pos (s / 2)).le
      have heq : Real.exp (s / 2) * ((3 / 4 : ℝ) * Real.exp (-3 * s)) =
          (3 / 4 : ℝ) * Real.exp (-5 * s / 2) := by rw [← hexp_mul]; ring
      linarith
    have hg0 : g 0 = -(3 / 10 : ℝ) := by
      dsimp only [g]; rw [show ratioZ R A L y 1 0 = 1 by simp]; norm_num
    rw [hg0] at hgle
    have hmul_le : Real.exp (t / 2) * (1 - ratioZ R A L y 1 t) ≤ 3 / 10 := by
      dsimp only [g] at hgle; linarith [Real.exp_pos (-5 * t / 2)]
    have h1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (Real.exp_pos (t / 2)).le)
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (t / 2)).ne', one_mul,
      show (Real.exp (t / 2))⁻¹ = Real.exp (-t / 2) by rw [← Real.exp_neg, neg_div]] at h1
    linarith
  have hdom : Tendsto (fun t : ℝ ↦ 1 - (3 / 10 : ℝ) * Real.exp (-t / 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_exp_neg_div_atTop (a := 1) (b := 2) (by norm_num) (by norm_num)).const_mul (3 / 10))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hdom tendsto_const_nhds
    ((eventually_ge_atTop (0 : ℝ)).mono hz_lb) ((eventually_ge_atTop (0 : ℝ)).mono hz_le1)

/-- Counterexample to Theorem 3.3 when transversality is omitted:
an explicit `IsRamseyAlleeSolOn` trajectory on Inada technology `sqrtProd` with `δ > r`, `k₀ > 0`,
`c₀ = 1 / 2 ∈ (0, f(k₀))`, and `0 < c(t) < f(k(t))` for all `t ≥ 0` converging to the Solow
boundary equilibrium `(k*_0, 0)` instead of Case (II). -/
theorem erratum_convergence_without_transversality :
    ∃ (R : RamseyParams) (A : AlleeParams) (k c L : ℝ → ℝ),
      HasInadaConditions sqrtProd ∧
      R.ρ = 1 ∧ R.δ = 1 ∧ R.σ = 2 ∧ A.r = 1 / 4 ∧ A.N = 1 ∧ A.M = 2 ∧ A.r < R.δ ∧
      L = (fun _ ↦ 2) ∧ IsRamseyAlleeSolOn sqrtProd R A k c L 0 ∧ 0 < k 0 ∧
      c 0 = 1 / 2 ∧ 0 < c 0 ∧ c 0 < perCapitaOutput sqrtProd (k 0) ∧
      Tendsto k atTop (𝓝 (solowSteadyState sqrtProd 1 0)) ∧
      Tendsto c atTop (𝓝 0) ∧
      solowSteadyState sqrtProd 1 0 ≠ ramseySteadyState sqrtProd 1 1 0 ∧
      ¬ SatisfiesTransversality R k c ∧
      (∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t)) := by
  let R : RamseyParams := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let A : AlleeParams := ⟨1 / 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  let L : ℝ → ℝ := fun _ ↦ 2
  let y : ℝ → ℝ := fun t ↦ (1 + 5 * Real.exp (3 * t)) / 3
  have hL_isSol : IsAlleePopulationOn A L 0 := by
    refine isAlleePopulationOn_of_hasDerivAt 0 (fun t ↦ ?_) fun _ _ ↦ by norm_num [L]
    rw [show L t * alleeGrowthRate A (L t) = 0 by rw [alleeGrowthRate_apply]; norm_num [L, A]]
    exact hasDerivAt_const t 2
  have hy_pos : ∀ t : ℝ, 0 < y t := fun t ↦ by dsimp [y]; positivity
  have hy_d : ∀ t : ℝ, HasDerivAt y ((R.δ + 2 * R.ρ + alleeGrowthRate A (L t)) * y t - 1) t :=
    fun t ↦ by
      have hd : HasDerivAt y (5 * Real.exp (3 * t)) t :=
        (((hasDerivAt_exp_mul (a := 3) t).const_mul 5).const_add 1).div_const 3
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [y])
          |>.congr_deriv (by ring)
      have hn : alleeGrowthRate A (L t) = 0 := by rw [alleeGrowthRate_apply]; norm_num [L, A]
      refine hd.congr_deriv ?_; rw [hn]; norm_num [R, y]; ring
  have hyC : Continuous y := by fun_prop
  obtain ⟨hsol, hz_pos, hk_pos, hc_pos, hk0, hc0⟩ := ramseyAllee_of_ratio_ode (R := R) rfl (A := A)
    (L := L) (y := y) (z₀ := 1) one_pos hL_isSol hyC.continuousOn (fun t _ ↦ hy_pos t)
    (fun t _ ↦ hy_d t)
  set z := ratioZ R A L y 1
  let k : ℝ → ℝ := fun t ↦ z t ^ 2
  let c : ℝ → ℝ := fun t ↦ k t / y t
  have hz_lim : Tendsto z atTop (𝓝 1) := erratum3_z_tendsto_one
  have hk_lim : Tendsto k atTop (𝓝 (solowSteadyState sqrtProd 1 0)) := by
    rw [solowSteadyState_sqrtProd (by norm_num)]; simpa [k] using hz_lim.pow 2
  have hy_lim : Tendsto y atTop atTop :=
    (tendsto_const_nhds.add_atTop ((Real.tendsto_exp_atTop.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop (by norm_num))).const_mul_atTop
        (by norm_num))).atTop_div_const (by norm_num)
  have hc_lim : Tendsto c atTop (𝓝 0) :=
    (by simpa using hz_lim.pow 2 : Tendsto k atTop (𝓝 1)).div_atTop hy_lim
  have hnot_trans : ¬ SatisfiesTransversality R k c := by
    rw [satisfiesTransversality_iff]
    intro htrans
    have hev_z : ∀ᶠ t in atTop, (1 / 2 : ℝ) ≤ z t :=
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp hz_lim (1 / 2) (by norm_num))).mono
        fun t ht ↦ by rw [Real.dist_eq, abs_lt] at ht; linarith
    have hev_lb : ∀ᶠ t in atTop, Real.sqrt (2 / 3) * (1 / 2) ≤
        Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t := by
      refine (hev_z.and (eventually_ge_atTop (0 : ℝ))).mono fun t ⟨hzt, ht0⟩ ↦ ?_
      have hct := hc_pos t ht0; have hzt_pos : 0 < z t := lt_of_lt_of_le (by norm_num) hzt
      have hyt_gt : (2 / 3 : ℝ) * Real.exp (3 * t) < y t := by
        dsimp [y]; linarith [Real.exp_pos (3 * t)]
      have hsqrt_y : Real.sqrt (2 / 3) * Real.exp (3 * t / 2) < Real.sqrt (y t) := by
        have h1 := Real.sqrt_lt_sqrt (by positivity) hyt_gt
        have h2 : Real.sqrt ((2 / 3 : ℝ) * Real.exp (3 * t)) =
            Real.sqrt (2 / 3) * Real.exp (3 * t / 2) := by
          rw [Real.sqrt_mul (by norm_num)]
          conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.exp_mul, show 3 * t * (1 / 2 : ℝ) =
            3 * t / 2 by ring]
        rwa [h2] at h1
      have hpow : (c t) ^ (-1 / R.σ) = Real.sqrt (y t) / z t := by
        rw [show (-1 / R.σ : ℝ) = -(1 / 2) by norm_num [R], rpow_neg hct.le, ← Real.sqrt_eq_rpow,
          Real.sqrt_div (sq_nonneg (z t)), Real.sqrt_sq hzt_pos.le, inv_div]
      have hterm : Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t =
          z t * Real.sqrt (y t) * Real.exp (-t) := by
        change Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * (z t ^ 2) = _
        rw [hpow, show -R.ρ * t = -t by norm_num [R]]; field_simp [hzt_pos.ne']
      rw [hterm]
      have hexp_half : Real.exp (3 * t / 2) * Real.exp (-t) = Real.exp (t / 2) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.sqrt (2 / 3) * (1 / 2)
          ≤ Real.sqrt (2 / 3) * z t := mul_le_mul_of_nonneg_left hzt (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (2 / 3) * z t * Real.exp (t / 2) := le_mul_of_one_le_right
          (mul_nonneg (Real.sqrt_nonneg _) hzt_pos.le) (Real.one_le_exp (by linarith : 0 ≤ t / 2))
        _ = z t * (Real.sqrt (2 / 3) * Real.exp (3 * t / 2)) * Real.exp (-t) := by
          rw [← hexp_half]; ring
        _ ≤ z t * Real.sqrt (y t) * Real.exp (-t) := by gcongr
    have hle0 := ge_of_tendsto htrans hev_lb
    have hpos_const : 0 < Real.sqrt (2 / 3) * (1 / 2) := by positivity
    linarith
  have hk_ne : solowSteadyState sqrtProd 1 0 ≠ ramseySteadyState sqrtProd 1 1 0 := by
    rw [solowSteadyState_sqrtProd (by norm_num), ramseySteadyState_sqrtProd (by norm_num)]; norm_num
  have hc0_eq : c 0 = 1 / 2 := by change z 0 ^ 2 / y 0 = 1 / 2; rw [hc0]; norm_num [y]
  have hc_savings : ∀ t ≥ (0 : ℝ), 0 < c t ∧ c t < perCapitaOutput sqrtProd (k t) := fun t ht ↦ by
    have hzt_pos : 0 < z t := hz_pos t ht
    have hzt_le1 : z t ≤ 1 := erratum3_z_le_one t ht
    have hyt_ge2 : (2 : ℝ) ≤ y t := by
      have hexp : (1 : ℝ) ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
      dsimp [y]; linarith
    have hfk : perCapitaOutput sqrtProd (k t) = z t := by
      rw [perCapitaOutput_sqrtProd (hk_pos t ht).le, Real.sqrt_sq hzt_pos.le]
    refine ⟨hc_pos t ht, ?_⟩
    rw [hfk]; dsimp only [c, k]
    have hdiv : z t ^ 2 / y t ≤ z t ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hyt_ge2
    have hsq : z t ^ 2 ≤ z t := by nlinarith
    linarith
  exact ⟨R, A, k, c, L, hasInadaConditions_sqrtProd, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num [A, R], rfl, hsol, hk_pos 0 self_mem_Ici, hc0_eq, hc_pos 0 self_mem_Ici,
    (hc_savings 0 le_rfl).2, hk_lim, hc_lim, hk_ne, hnot_trans, hc_savings⟩

end Papers.arxiv_2509_14876

end
