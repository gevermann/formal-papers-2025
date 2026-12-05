module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2505_14392.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Canonical Gamma-Kernel WZ Engine and Asymptotic Bounds

This module establishes the reusable four-parameter Gamma-kernel WZ engine in Lean with standard
axioms for `Papers.arxiv_2505_14392`:

* `gammaKernelTerm`, `gammaKernelSum`, and their exact relation to `shiftedPochhammer` quotients
  (`shiftedPochhammer_quot_eq_gammaKernelTerm`).
* Asymptotic equivalence and unconditional summability (`gammaKernelTerm_isEquivalent`,
  `summable_gammaKernelTerm` whenever `1 < l₁ + l₂ - u₁ - u₂`).
* The five elementary contiguous Gamma-kernel WZ atoms (`gammaKernelSum_step_l1`,
  `gammaKernelSum_step_l2`, `gammaKernelSum_step_u1`, `gammaKernelSum_step_u2`,
  `gammaKernelSum_step_u1_sub`) together with exact one-step composite relations
  (`gammaKernelSum_step_rem2`, `gammaKernelSum_step_thm4`, `gammaKernelSum_step_sec52`,
  `gammaKernelSum_step_unary2`, `gammaKernelSum_step_sec53`, `gammaKernelSum_step_ternary`,
  `gammaKernelSum_step_sec54`).
* Uniform tail bounds on `|gammaKernelSum|` along linear parameter trajectories
  (`prod_range_add_div_le`, `prod_range_div_add_le`, and uniform `|gammaKernelSum|` bounds).

## Source correspondence

* Section 3–5 (`IterativeV227.tex`, lines 745–2508): internal hypergeometric WZ engine powering
  all fifteen acceleration families.
-/

public section

open Filter Topology

namespace Papers.arxiv_2505_14392

/-! ### Gamma-kernel series and elementary step identities -/

/-- Canonical four-parameter hypergeometric Gamma-kernel term
`Γ(u₁ + k) Γ(u₂ + k) (Γ(l₁ + k))⁻¹ (Γ(l₂ + k))⁻¹`. -/
noncomputable def gammaKernelTerm (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) * (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹

/-- Unfolding identity for `gammaKernelTerm`. -/
theorem gammaKernelTerm_def (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    gammaKernelTerm u₁ u₂ l₁ l₂ k =
      Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
        (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹ := by rfl

/-- Infinite sum `∑' k : ℕ, gammaKernelTerm u₁ u₂ l₁ l₂ k` of the canonical Gamma kernel. -/
noncomputable def gammaKernelSum (u₁ u₂ l₁ l₂ : ℝ) : ℝ :=
  ∑' k : ℕ, gammaKernelTerm u₁ u₂ l₁ l₂ k

/-- Unfolding identity for `gammaKernelSum`. -/
theorem gammaKernelSum_def (u₁ u₂ l₁ l₂ : ℝ) :
    gammaKernelSum u₁ u₂ l₁ l₂ = ∑' k : ℕ, gammaKernelTerm u₁ u₂ l₁ l₂ k := by rfl

/-- Swap symmetry of the upper parameters in `gammaKernelTerm`. -/
theorem gammaKernelTerm_swap_upper (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    gammaKernelTerm u₁ u₂ l₁ l₂ k = gammaKernelTerm u₂ u₁ l₁ l₂ k := by
  simp only [gammaKernelTerm]; ring

/-- Swap symmetry of the lower parameters in `gammaKernelTerm`. -/
theorem gammaKernelTerm_swap_lower (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    gammaKernelTerm u₁ u₂ l₁ l₂ k = gammaKernelTerm u₁ u₂ l₂ l₁ k := by
  simp only [gammaKernelTerm]; ring

/-- Swap symmetry of the upper parameters in `gammaKernelSum`. -/
theorem gammaKernelSum_swap_upper (u₁ u₂ l₁ l₂ : ℝ) :
    gammaKernelSum u₁ u₂ l₁ l₂ = gammaKernelSum u₂ u₁ l₁ l₂ := by
  simp only [gammaKernelSum, gammaKernelTerm_swap_upper]

/-- Swap symmetry of the lower parameters in `gammaKernelSum`. -/
theorem gammaKernelSum_swap_lower (u₁ u₂ l₁ l₂ : ℝ) :
    gammaKernelSum u₁ u₂ l₁ l₂ = gammaKernelSum u₁ u₂ l₂ l₁ := by
  simp only [gammaKernelSum, gammaKernelTerm_swap_lower]

/-- Unconditional first-lower-shift identity
`(l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k = gammaKernelTerm u₁ u₂ l₁ l₂ k`. -/
theorem mul_gammaKernelTerm_add_l1 (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    (l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k = gammaKernelTerm u₁ u₂ l₁ l₂ k := by
  simp only [gammaKernelTerm]
  have h : l₁ + 1 + k = l₁ + k + 1 := by ring
  have hs : (Real.Gamma (l₁ + k + 1))⁻¹ * (l₁ + k) = (Real.Gamma (l₁ + k))⁻¹ :=
    inv_Gamma_add_one_mul (l₁ + k)
  calc (l₁ + k) * (Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
        (Real.Gamma (l₁ + 1 + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹)
      = Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          ((Real.Gamma (l₁ + k + 1))⁻¹ * (l₁ + k)) * (Real.Gamma (l₂ + k))⁻¹ := by
        rw [h]; ring
    _ = Real.Gamma (u₁ + k) * Real.Gamma (u₂ + k) *
          (Real.Gamma (l₁ + k))⁻¹ * (Real.Gamma (l₂ + k))⁻¹ := by rw [hs]

/-- Unconditional second-lower-shift identity
`(l₂ + k) * gammaKernelTerm u₁ u₂ l₁ (l₂ + 1) k = gammaKernelTerm u₁ u₂ l₁ l₂ k`. -/
theorem mul_gammaKernelTerm_add_l2 (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    (l₂ + k) * gammaKernelTerm u₁ u₂ l₁ (l₂ + 1) k = gammaKernelTerm u₁ u₂ l₁ l₂ k := by
  rw [gammaKernelTerm_swap_lower, gammaKernelTerm_swap_lower u₁ u₂ l₁ l₂]
  exact mul_gammaKernelTerm_add_l1 u₁ u₂ l₂ l₁ k

/-- First-upper-shift identity `gammaKernelTerm (u₁ + 1) u₂ l₁ l₂ k = (u₁ + k) * ...` when
`u₁ + k ≠ 0`. -/
theorem gammaKernelTerm_add_u1 {u₁ u₂ l₁ l₂ : ℝ} {k : ℕ} (hu₁ : u₁ + k ≠ 0) :
    gammaKernelTerm (u₁ + 1) u₂ l₁ l₂ k = (u₁ + k) * gammaKernelTerm u₁ u₂ l₁ l₂ k := by
  simp only [gammaKernelTerm]
  have h : u₁ + 1 + k = u₁ + k + 1 := by ring
  rw [h, Real.Gamma_add_one hu₁]
  ring

/-- Second-upper-shift identity `gammaKernelTerm u₁ (u₂ + 1) l₁ l₂ k = (u₂ + k) * ...` when
`u₂ + k ≠ 0`. -/
theorem gammaKernelTerm_add_u2 {u₁ u₂ l₁ l₂ : ℝ} {k : ℕ} (hu₂ : u₂ + k ≠ 0) :
    gammaKernelTerm u₁ (u₂ + 1) l₁ l₂ k = (u₂ + k) * gammaKernelTerm u₁ u₂ l₁ l₂ k := by
  rw [gammaKernelTerm_swap_upper, gammaKernelTerm_swap_upper u₁ u₂ l₁ l₂]
  exact gammaKernelTerm_add_u1 hu₂

/-- Forward index step `gammaKernelTerm u₁ u₂ l₁ l₂ (k + 1) = (u₁ + k) * (u₂ + k) *
gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k` when `u₁ + k ≠ 0` and `u₂ + k ≠ 0`. -/
theorem gammaKernelTerm_succ {u₁ u₂ l₁ l₂ : ℝ} {k : ℕ} (hu₁ : u₁ + k ≠ 0) (hu₂ : u₂ + k ≠ 0) :
    gammaKernelTerm u₁ u₂ l₁ l₂ (k + 1) =
      (u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k := by
  simp only [gammaKernelTerm, Nat.cast_succ]
  have h1 : u₁ + (k + 1 : ℝ) = u₁ + k + 1 := by ring
  have h2 : u₂ + (k + 1 : ℝ) = u₂ + k + 1 := by ring
  have h3 : l₁ + (k + 1 : ℝ) = l₁ + 1 + k := by ring
  have h4 : l₂ + (k + 1 : ℝ) = l₂ + 1 + k := by ring
  rw [h1, h2, h3, h4, Real.Gamma_add_one hu₁, Real.Gamma_add_one hu₂]
  ring

/-- Exact unconditional equivalence between a four-factor `shiftedPochhammer` quotient and a scaled
`gammaKernelTerm`, holding even when lower arguments hit nonpositive integer poles. -/
theorem shiftedPochhammer_quot_eq_gammaKernelTerm
    {x₁ x₂ z₁ z₂ : ℝ} (y₁ y₂ w₁ w₂ : ℝ)
    (hx₁ : ∀ k : ℕ, x₁ ≠ -k) (hx₂ : ∀ k : ℕ, x₂ ≠ -k)
    (hz₁ : ∀ k : ℕ, z₁ ≠ -k) (hz₂ : ∀ k : ℕ, z₂ ≠ -k) (k : ℕ) :
    shiftedPochhammer x₁ (k + y₁) * shiftedPochhammer x₂ (k + y₂) /
        (shiftedPochhammer z₁ (k + w₁) * shiftedPochhammer z₂ (k + w₂)) =
      (Real.Gamma z₁ * Real.Gamma z₂ / (Real.Gamma x₁ * Real.Gamma x₂)) *
        gammaKernelTerm (x₁ + y₁) (x₂ + y₂) (z₁ + w₁) (z₂ + w₂) k := by
  have gx₁ : Real.Gamma x₁ ≠ 0 := Real.Gamma_ne_zero hx₁
  have gx₂ : Real.Gamma x₂ ≠ 0 := Real.Gamma_ne_zero hx₂
  have gz₁ : Real.Gamma z₁ ≠ 0 := Real.Gamma_ne_zero hz₁
  have gz₂ : Real.Gamma z₂ ≠ 0 := Real.Gamma_ne_zero hz₂
  simp only [shiftedPochhammer_def, gammaKernelTerm]
  have ha1 : x₁ + (k + y₁) = x₁ + y₁ + k := by ring
  have ha2 : x₂ + (k + y₂) = x₂ + y₂ + k := by ring
  have ha3 : z₁ + (k + w₁) = z₁ + w₁ + k := by ring
  have ha4 : z₂ + (k + w₂) = z₂ + w₂ + k := by ring
  rw [ha1, ha2, ha3, ha4]
  by_cases hc : Real.Gamma (z₁ + w₁ + k) = 0
  · simp [hc]
  · by_cases hd : Real.Gamma (z₂ + w₂ + k) = 0
    · simp [hd]
    · field_simp

/-! ### Asymptotics and summability of `gammaKernelTerm` -/

/-- Exact Euler asymptotic equivalence `Γ(a + k) / Γ(b + k) ~[atTop] k ^ (a - b)`. -/
theorem gamma_add_div_gamma_add_isEquivalent (a b : ℝ) :
    Asymptotics.IsEquivalent atTop
      (fun k : ℕ ↦ Real.Gamma (a + k) / Real.Gamma (b + k))
      (fun k : ℕ ↦ (k : ℝ) ^ (a - b)) := by
  have heq := (Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
    (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))
  refine (heq.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    simp only [Pi.div_apply]
    rw [show (k : ℝ) + 1 + (a - 1) = a + k by ring,
      show (k : ℝ) + 1 + (b - 1) = b + k by ring]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    have hexp : (a - 1) - (b - 1) = a - b := by ring
    rw [← hexp, Real.rpow_sub hk']
    have hk_ne : (k : ℝ) ≠ 0 := hk'.ne'
    have hpow_ne : (k : ℝ) ^ (b - 1) ≠ 0 := by positivity
    field_simp
    rw [← Real.rpow_add hk', ← Real.rpow_add hk']
    congr 1
    ring

/-- Asymptotic equivalence `gammaKernelTerm u₁ u₂ l₁ l₂ k ~[atTop] k ^ (-(l₁ + l₂ - u₁ - u₂))`. -/
theorem gammaKernelTerm_isEquivalent (u₁ u₂ l₁ l₂ : ℝ) :
    Asymptotics.IsEquivalent atTop (gammaKernelTerm u₁ u₂ l₁ l₂)
      (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂))) := by
  have hmul := (gamma_add_div_gamma_add_isEquivalent u₁ l₁).mul
    (gamma_add_div_gamma_add_isEquivalent u₂ l₂)
  refine (hmul.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    simp only [Pi.mul_apply, gammaKernelTerm, div_eq_mul_inv]
    ring
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    simp only [Pi.mul_apply]
    rw [← Real.rpow_add hk']
    congr 1
    ring

/-- Polynomial-weighted limit `p(k) * gammaKernelTerm u₁ u₂ l₁ l₂ k → 0` as `k → ∞` whenever
`1 < l₁ + l₂ - u₁ - u₂` and `|p(k)|` grows at most linearly in `k`. -/
theorem tendsto_linear_mul_gammaKernelTerm {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (c₀ c₁ : ℝ) :
    Tendsto (fun k : ℕ ↦ (c₁ * k + c₀) * gammaKernelTerm u₁ u₂ l₁ l₂ k) atTop (𝓝 0) := by
  have heq := gammaKernelTerm_isEquivalent u₁ u₂ l₁ l₂
  have hO : gammaKernelTerm u₁ u₂ l₁ l₂ =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂))) := heq.isBigO
  have hlin : (fun k : ℕ ↦ c₁ * k + c₀) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|c₁| + |c₀|) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (zero_le_one.trans hk1)]
    calc |c₁ * k + c₀| ≤ |c₁ * k| + |c₀| := abs_add_le _ _
      _ = |c₁| * k + |c₀| := by rw [abs_mul, abs_of_nonneg (zero_le_one.trans hk1)]
      _ ≤ |c₁| * k + |c₀| * k := by gcongr; exact le_mul_of_one_le_right (abs_nonneg _) hk1
      _ = (|c₁| + |c₀|) * k := by ring
  have hprod := hlin.mul hO
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂ - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.succ_le_iff.mp hk
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  exact hprod.trans_tendsto hpow

/-- Polynomial-weighted limit `(c₂ k² + c₁ k + c₀) * gammaKernelTerm u₁ u₂ l₁ l₂ k → 0` as
`k → ∞` whenever `2 < l₁ + l₂ - u₁ - u₂`. -/
theorem tendsto_quad_mul_gammaKernelTerm {u₁ u₂ l₁ l₂ : ℝ} (hs : 2 < l₁ + l₂ - u₁ - u₂)
    (c₀ c₁ c₂ : ℝ) :
    Tendsto (fun k : ℕ ↦ (c₂ * (k : ℝ) ^ 2 + c₁ * k + c₀) * gammaKernelTerm u₁ u₂ l₁ l₂ k)
      atTop (𝓝 0) := by
  have heq := gammaKernelTerm_isEquivalent u₁ u₂ l₁ l₂
  have hO : gammaKernelTerm u₁ u₂ l₁ l₂ =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂))) := heq.isBigO
  have hquad : (fun k : ℕ ↦ c₂ * (k : ℝ) ^ 2 + c₁ * k + c₀) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|c₂| + |c₁| + |c₀|) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := zero_le_one.trans hk1
    have h1k2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (k : ℝ))]
    calc |c₂ * (k : ℝ) ^ 2 + c₁ * k + c₀|
        ≤ |c₂ * (k : ℝ) ^ 2| + |c₁ * k| + |c₀| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |c₂| * (k : ℝ) ^ 2 + |c₁| * k + |c₀| := by
          rw [abs_mul c₂ ((k : ℝ) ^ 2), abs_mul c₁ (k : ℝ),
            abs_of_nonneg (sq_nonneg (k : ℝ)), abs_of_nonneg hk0]
      _ ≤ |c₂| * (k : ℝ) ^ 2 + |c₁| * (k : ℝ) ^ 2 + |c₀| * (k : ℝ) ^ 2 := by
          gcongr
          · nlinarith
          · exact le_mul_of_one_le_right (abs_nonneg _) h1k2
      _ = (|c₂| + |c₁| + |c₀|) * (k : ℝ) ^ 2 := by ring
  have hprod := hquad.mul hO
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂ - 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.succ_le_iff.mp hk
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  exact hprod.trans_tendsto hpow

/-- Summability of `gammaKernelTerm u₁ u₂ l₁ l₂` whenever `1 < l₁ + l₂ - u₁ - u₂`. -/
theorem summable_gammaKernelTerm {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂) :
    Summable (gammaKernelTerm u₁ u₂ l₁ l₂) := by
  have heq := gammaKernelTerm_isEquivalent u₁ u₂ l₁ l₂
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(l₁ + l₂ - u₁ - u₂))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (Asymptotics.IsEquivalent.summable_iff_nat heq).mpr hsum

/-! ### Contiguous Gamma-kernel WZ step atoms -/

/-- First-lower-shift WZ atom (`l₁ ↦ l₁ + 1`):
`gammaKernelSum u₁ u₂ l₁ l₂ = ((l₂ - 1) / (s - 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
((l₁ - u₁) * (l₁ - u₂) / (s - 1)) * gammaKernelSum u₁ u₂ (l₁ + 1) l₂`. -/
theorem gammaKernelSum_step_l1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₂ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        ((l₁ - u₁) * (l₁ - u₂) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelSum u₁ u₂ (l₁ + 1) l₂ := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs0 : s - 1 ≠ 0 := by dsimp [s]; linarith
  let G : ℕ → ℝ := fun k ↦ (l₂ + k - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k
  have hdiff : ∀ k : ℕ,
      (1 - s) * gammaKernelTerm u₁ u₂ l₁ l₂ k +
          (l₁ - u₁) * (l₁ - u₂) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k =
        G (k + 1) - G k := by
    intro k
    have hGk1 : G (k + 1) = (u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k := by
      dsimp [G]
      rw [Nat.cast_succ, show l₂ + (k + 1 : ℝ) - 1 = l₂ + k by ring,
        gammaKernelTerm_succ (hu₁ k) (hu₂ k),
        ← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) l₂ k]
      ring
    have hGk : G k = (l₂ + k - 1) * (l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k := by
      dsimp [G]
      rw [← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ l₂ k]
      ring
    rw [hGk1, hGk, ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ l₂ k]
    dsimp [s]
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hG : G = fun k : ℕ ↦ (1 * k + (l₂ - 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ k := by
      ext k; dsimp [G]; ring
    rw [hG]
    exact tendsto_linear_mul_gammaKernelTerm hs (l₂ - 1) 1
  have hsum1 := summable_gammaKernelTerm hs
  have hsum2 := summable_gammaKernelTerm (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂)
    (by linarith)
  have htel := wz_tsum_telescope hsum1 hsum2 hdiff hlim
  have hG0 : G 0 = (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 := by
    dsimp [G]; simp only [Nat.cast_zero, add_zero]
  rw [hG0] at htel
  change (1 - s) * gammaKernelSum u₁ u₂ l₁ l₂ +
      (l₁ - u₁) * (l₁ - u₂) * gammaKernelSum u₁ u₂ (l₁ + 1) l₂ =
    -((l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0) at htel
  have hs_eq : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  rw [hs_eq]
  field_simp
  linarith

/-- Second-lower-shift WZ atom (`l₂ ↦ l₂ + 1`),
obtained by symmetry from `gammaKernelSum_step_l1`. -/
theorem gammaKernelSum_step_l2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        ((l₂ - u₁) * (l₂ - u₂) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelSum u₁ u₂ l₁ (l₂ + 1) := by
  rw [gammaKernelSum_swap_lower u₁ u₂ l₁ l₂, gammaKernelTerm_swap_lower u₁ u₂ l₁ l₂ 0,
    gammaKernelSum_swap_lower u₁ u₂ l₁ (l₂ + 1)]
  have h := gammaKernelSum_step_l1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₂) (l₂ := l₁)
    (by linarith) hu₁ hu₂
  simpa [show l₂ + l₁ - u₁ - u₂ - 1 = l₁ + l₂ - u₁ - u₂ - 1 by ring] using h

/-- First-upper-shift WZ atom (`u₁ ↦ u₁ + 1`):
`(l₁ - u₁ - 1) * (l₂ - u₁ - 1) * gammaKernelSum u₁ u₂ l₁ l₂ =
(l₁ - 1) * (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
(2 - s) * gammaKernelSum (u₁ + 1) u₂ l₁ l₂`.
Proved without division by `(l₁ - u₁ - 1) * (l₂ - u₁ - 1)`. -/
theorem gammaKernelSum_step_u1_mul {u₁ u₂ l₁ l₂ : ℝ} (hs : 2 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    (l₁ - u₁ - 1) * (l₂ - u₁ - 1) * gammaKernelSum u₁ u₂ l₁ l₂ =
      (l₁ - 1) * (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        (2 - (l₁ + l₂ - u₁ - u₂)) * gammaKernelSum (u₁ + 1) u₂ l₁ l₂ := by
  let s := l₁ + l₂ - u₁ - u₂
  let G : ℕ → ℝ := fun k ↦ (l₁ + k - 1) * (l₂ + k - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k
  have hdiff : ∀ k : ℕ,
      (2 - s) * gammaKernelTerm (u₁ + 1) u₂ l₁ l₂ k -
          (l₁ - u₁ - 1) * (l₂ - u₁ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k =
        G (k + 1) - G k := by
    intro k
    have hGk1 : G (k + 1) = (u₂ + k) * (u₁ + k) * gammaKernelTerm u₁ u₂ l₁ l₂ k := by
      dsimp [G]
      rw [Nat.cast_succ, show l₁ + (k + 1 : ℝ) - 1 = l₁ + k by ring,
        show l₂ + (k + 1 : ℝ) - 1 = l₂ + k by ring,
        gammaKernelTerm_succ (hu₁ k) (hu₂ k),
        ← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ k,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) k]
      ring
    rw [hGk1, gammaKernelTerm_add_u1 (hu₁ k)]
    dsimp [G, s]
    ring
  have hdiff' : ∀ k : ℕ,
      (2 - s) * gammaKernelTerm (u₁ + 1) u₂ l₁ l₂ k +
          (-((l₁ - u₁ - 1) * (l₂ - u₁ - 1))) * gammaKernelTerm u₁ u₂ l₁ l₂ k =
        G (k + 1) - G k := fun k ↦ by simpa [sub_eq_add_neg] using hdiff k
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hG : G = fun k : ℕ ↦
        (1 * (k : ℝ) ^ 2 + ((l₁ - 1) + (l₂ - 1)) * k + (l₁ - 1) * (l₂ - 1)) *
          gammaKernelTerm u₁ u₂ l₁ l₂ k := by
      ext k; dsimp [G]; ring
    rw [hG]
    exact tendsto_quad_mul_gammaKernelTerm hs ((l₁ - 1) * (l₂ - 1)) ((l₁ - 1) + (l₂ - 1)) 1
  have hsum1 := summable_gammaKernelTerm (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by linarith)
  have hsum2 := summable_gammaKernelTerm (by linarith : 1 < l₁ + l₂ - u₁ - u₂)
  have htel := wz_tsum_telescope hsum1 hsum2 hdiff' hlim
  have hG0 : G 0 = (l₁ - 1) * (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 := by
    dsimp [G]; simp only [Nat.cast_zero, add_zero]
  rw [hG0] at htel
  change (2 - s) * gammaKernelSum (u₁ + 1) u₂ l₁ l₂ +
      (-((l₁ - u₁ - 1) * (l₂ - u₁ - 1))) * gammaKernelSum u₁ u₂ l₁ l₂ =
    -((l₁ - 1) * (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0) at htel
  linarith

/-- Divided first-upper-shift WZ atom (`u₁ ↦ u₁ + 1`). -/
theorem gammaKernelSum_step_u1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 2 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hd1 : l₁ - u₁ - 1 ≠ 0) (hd2 : l₂ - u₁ - 1 ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ - 1) * (l₂ - 1) / ((l₁ - u₁ - 1) * (l₂ - u₁ - 1))) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        ((2 - (l₁ + l₂ - u₁ - u₂)) / ((l₁ - u₁ - 1) * (l₂ - u₁ - 1))) *
          gammaKernelSum (u₁ + 1) u₂ l₁ l₂ := by
  have hmul := gammaKernelSum_step_u1_mul hs hu₁ hu₂
  have hden : (l₁ - u₁ - 1) * (l₂ - u₁ - 1) ≠ 0 := mul_ne_zero hd1 hd2
  field_simp
  linarith

/-- Divided second-upper-shift WZ atom (`u₂ ↦ u₂ + 1`). -/
theorem gammaKernelSum_step_u2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 2 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hd1 : l₁ - u₂ - 1 ≠ 0) (hd2 : l₂ - u₂ - 1 ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ - 1) * (l₂ - 1) / ((l₁ - u₂ - 1) * (l₂ - u₂ - 1))) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        ((2 - (l₁ + l₂ - u₁ - u₂)) / ((l₁ - u₂ - 1) * (l₂ - u₂ - 1))) *
          gammaKernelSum u₁ (u₂ + 1) l₁ l₂ := by
  rw [gammaKernelSum_swap_upper u₁ u₂ l₁ l₂, gammaKernelTerm_swap_upper u₁ u₂ l₁ l₂ 0,
    gammaKernelSum_swap_upper u₁ (u₂ + 1) l₁ l₂]
  have h := gammaKernelSum_step_u1 (u₁ := u₂) (u₂ := u₁) (l₁ := l₁) (l₂ := l₂)
    (by linarith) hu₂ hu₁ hd1 hd2
  simpa [show l₁ + l₂ - u₂ - u₁ = l₁ + l₂ - u₁ - u₂ by ring] using h

/-- First-upper-decrement WZ atom (`u₁ ↦ u₁ - 1`) for `1 < s`, requiring no `(l - u)`
non-vanishing conditions. -/
theorem gammaKernelSum_step_u1_sub {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ - 1 + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ - 1) * (l₂ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) * gammaKernelTerm (u₁ - 1) u₂ l₁ l₂ 0 -
        ((l₁ - u₁) * (l₂ - u₁) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelSum (u₁ - 1) u₂ l₁ l₂ := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs0 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have h := gammaKernelSum_step_u1_mul (u₁ := u₁ - 1) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by linarith) hu₁ hu₂
  have h' : (l₁ - u₁) * (l₂ - u₁) * gammaKernelSum (u₁ - 1) u₂ l₁ l₂ =
      (l₁ - 1) * (l₂ - 1) * gammaKernelTerm (u₁ - 1) u₂ l₁ l₂ 0 -
        (s - 1) * gammaKernelSum u₁ u₂ l₁ l₂ := by
    rw [show (l₁ - (u₁ - 1) - 1) = l₁ - u₁ by ring,
      show (l₂ - (u₁ - 1) - 1) = l₂ - u₁ by ring,
      show 2 - (l₁ + l₂ - (u₁ - 1) - u₂) = -(s - 1) by dsimp [s]; ring,
      show u₁ - 1 + 1 = u₁ by ring] at h
    linarith
  have hs_eq : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  rw [hs_eq]
  field_simp
  linarith

/-! ### Composite one-step WZ identities for the 4-parameter kernel -/

/-- Direct degree-1 WZ composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ + 1, u₂, l₁ + 1, l₂ + 1)`:
`gammaKernelSum u₁ u₂ l₁ l₂ = (l₁ * l₂ * (l₁ + l₂ - u₂ - 1) / (s - 1)) *
gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 - ((l₁ - u₂) * (l₂ - u₂) / (s - 1)) *
gammaKernelSum (u₁ + 1) u₂ (l₁ + 1) (l₂ + 1)` with **zero** `(l - u)` denominators. -/
theorem gammaKernelSum_step_rem2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      (l₁ * l₂ * (l₁ + l₂ - u₂ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 -
        ((l₁ - u₂) * (l₂ - u₂) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelSum (u₁ + 1) u₂ (l₁ + 1) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs0 : s - 1 ≠ 0 := by dsimp [s]; linarith
  let G : ℕ → ℝ := fun k ↦ -(l₁ + l₂ - u₂ - 1 + k) * gammaKernelTerm u₁ u₂ l₁ l₂ k
  have hdiff : ∀ k : ℕ,
      (s - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k +
          (l₁ - u₂) * (l₂ - u₂) * gammaKernelTerm (u₁ + 1) u₂ (l₁ + 1) (l₂ + 1) k =
        G (k + 1) - G k := by
    intro k
    have hGk1 : G (k + 1) = -(l₁ + l₂ - u₂ + k) * (u₁ + k) * (u₂ + k) *
        gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k := by
      dsimp [G]
      rw [Nat.cast_succ, gammaKernelTerm_succ (hu₁ k) (hu₂ k)]
      ring
    have h0 : gammaKernelTerm u₁ u₂ l₁ l₂ k = (l₁ + k) * (l₂ + k) *
        gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k := by
      rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ k,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) k]
      ring
    have hGk : G k = -(l₁ + l₂ - u₂ - 1 + k) * (l₁ + k) * (l₂ + k) *
        gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k := by
      dsimp [G]; rw [h0]; ring
    rw [hGk1, hGk, h0, gammaKernelTerm_add_u1 (hu₁ k)]
    dsimp [s]
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hG : G = fun k : ℕ ↦
        (-1 * k + -(l₁ + l₂ - u₂ - 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ k := by
      ext k; dsimp [G]; ring
    rw [hG]
    exact tendsto_linear_mul_gammaKernelTerm hs (-(l₁ + l₂ - u₂ - 1)) (-1)
  have hsum1 := summable_gammaKernelTerm hs
  have hsum2 := summable_gammaKernelTerm (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1)
    (by linarith)
  have htel := wz_tsum_telescope hsum1 hsum2 hdiff hlim
  have hG0 : G 0 = -(l₁ + l₂ - u₂ - 1) *
      (l₁ * l₂ * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0) := by
    dsimp [G]
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) 0]
    rw [Nat.cast_zero]
    ring
  rw [hG0] at htel
  change (s - 1) * gammaKernelSum u₁ u₂ l₁ l₂ +
      (l₁ - u₂) * (l₂ - u₂) * gammaKernelSum (u₁ + 1) u₂ (l₁ + 1) (l₂ + 1) =
    -(-(l₁ + l₂ - u₂ - 1) * (l₁ * l₂ * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0)) at htel
  have hs_eq : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  rw [hs_eq]
  field_simp
  linarith

/-- Symmetric `u₂`-shift version of `gammaKernelSum_step_rem2`:
`(u₁, u₂, l₁, l₂) ↦ (u₁, u₂ + 1, l₁ + 1, l₂ + 1)`. -/
theorem gammaKernelSum_step_rem2_u2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      (l₁ * l₂ * (l₁ + l₂ - u₁ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 -
        ((l₁ - u₁) * (l₂ - u₁) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          gammaKernelSum u₁ (u₂ + 1) (l₁ + 1) (l₂ + 1) := by
  rw [gammaKernelSum_swap_upper u₁ u₂ l₁ l₂,
    gammaKernelTerm_swap_upper u₁ u₂ (l₁ + 1) (l₂ + 1) 0,
    gammaKernelSum_swap_upper u₁ (u₂ + 1) (l₁ + 1) (l₂ + 1)]
  have h := gammaKernelSum_step_rem2 (u₁ := u₂) (u₂ := u₁) (l₁ := l₁) (l₂ := l₂)
    (by linarith) hu₂ hu₁
  simpa [show l₁ + l₂ - u₂ - u₁ - 1 = l₁ + l₂ - u₁ - u₂ - 1 by ring] using h

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁, u₂, l₁ + 1, l₂ + 1)` (`thm4` step). -/
theorem gammaKernelSum_step_thm4 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      (l₁ * l₂ * ((l₂ - 1) * (l₁ + l₂ - u₁ - u₂) + (l₁ - u₁) * (l₁ - u₂)) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 +
        ((l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          gammaKernelSum u₁ u₂ (l₁ + 1) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have h1 := gammaKernelSum_step_l1 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_l2 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂)
    (by linarith) hu₁ hu₂
  have h00 : gammaKernelTerm u₁ u₂ l₁ l₂ 0 =
      l₁ * l₂ * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) 0]
    simp only [Nat.cast_zero, add_zero]
    ring
  have h01 : gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ 0 =
      l₂ * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) l₂ 0]
    simp only [Nat.cast_zero, add_zero]
  rw [h1, h2, h00, h01]
  have hs' : l₁ + 1 + l₂ - u₁ - u₂ - 1 = s := by dsimp [s]; ring
  have hs'' : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hs''' : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hs', hs'', hs''']
  field_simp
  ring

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁, u₂, l₁ + 2, l₂ + 1)` (`sec5_2` / `sec5_5` step). -/
theorem gammaKernelSum_step_sec52 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      (l₂ * (l₁ + 1) * (l₁ * (l₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1) +
          (l₁ - u₁) * (l₁ - u₂) * ((l₂ - 1) * (l₁ + l₂ - u₁ - u₂ + 1) +
            (l₁ + 1 - u₁) * (l₁ + 1 - u₂))) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 +
        ((l₁ - u₁) * (l₁ - u₂) * (l₁ + 1 - u₁) * (l₁ + 1 - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelSum u₁ u₂ (l₁ + 2) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 ≠ 0 := by dsimp [s]; linarith
  have h1 := gammaKernelSum_step_l1 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_thm4 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂)
    (by linarith) hu₁ hu₂
  have h01 : gammaKernelTerm u₁ u₂ (l₁ + 1 + 1) (l₂ + 1) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 := by ring_nf
  have h00 : gammaKernelTerm u₁ u₂ l₁ l₂ 0 =
      l₁ * (l₁ + 1) * l₂ * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1) (l₂ + 1) 0, h01]
    simp only [Nat.cast_zero, add_zero]
    ring
  rw [h1, h2, h00, h01, show l₁ + 1 + 1 = l₁ + 2 by ring]
  have hsB : l₁ + 1 + l₂ - u₁ - u₂ = s + 1 := by dsimp [s]; ring
  have hsC : l₁ + 1 + l₂ - u₁ - u₂ - 1 = s := by dsimp [s]; ring
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hsD : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hsC, hsB, hsA, hsD]
  field_simp
  ring

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ - 1, u₂, l₁ + 1, l₂ + 1)` (`unary2` step). -/
theorem gammaKernelSum_step_unary2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ - 1 + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ * l₂ * ((l₂ - 1) * (l₁ + l₂ - u₁ - u₂) + (l₁ - u₁) * (l₁ - u₂)) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) * (u₁ - 1) +
        ((l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          (l₁ * l₂ / (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelTerm (u₁ - 1) u₂ (l₁ + 1) (l₂ + 1) 0 -
        ((l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) * (l₁ + 1 - u₁) * (l₂ + 1 - u₁) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelSum (u₁ - 1) u₂ (l₁ + 1) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 ≠ 0 := by dsimp [s]; linarith
  have hu₁' : ∀ k : ℕ, u₁ + k ≠ 0 := fun k ↦ by
    have h := hu₁ (k + 1)
    rwa [Nat.cast_succ, show u₁ - 1 + (k + 1 : ℝ) = u₁ + k by ring] at h
  have h1 := gammaKernelSum_step_thm4 hs hu₁' hu₂
  have h2 := gammaKernelSum_step_u1_sub (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1)
    (by linarith) hu₁ hu₂
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 =
      (u₁ - 1) * gammaKernelTerm (u₁ - 1) u₂ (l₁ + 1) (l₂ + 1) 0 := by
    have hu10 : u₁ - 1 + ((0 : ℕ) : ℝ) ≠ 0 := hu₁ 0
    have := gammaKernelTerm_add_u1 (u₁ := u₁ - 1) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1) hu10
    simpa only [sub_add_cancel, Nat.cast_zero, add_zero] using this
  rw [h1, h2, h00]
  have hsB : l₁ + 1 + (l₂ + 1) - u₁ - u₂ - 1 = s + 1 := by dsimp [s]; ring
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hsC : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hsB, hsA, hsC]
  field_simp
  ring

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ - 1, u₂, l₁ + 2, l₂ + 1)` (`sec5_3` step). -/
theorem gammaKernelSum_step_sec53 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ - 1 + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₂ * (l₁ + 1) * (l₁ * (l₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1) +
            (l₁ - u₁) * (l₁ - u₂) * ((l₂ - 1) * (l₁ + l₂ - u₁ - u₂ + 1) +
              (l₁ + 1 - u₁) * (l₁ + 1 - u₂))) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          (u₁ - 1) +
        ((l₁ - u₁) * (l₁ - u₂) * (l₁ + 1 - u₁) * (l₁ + 1 - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          ((l₁ + 1) * l₂ / (l₁ + l₂ - u₁ - u₂ + 2))) *
          gammaKernelTerm (u₁ - 1) u₂ (l₁ + 2) (l₂ + 1) 0 -
        ((l₁ - u₁) * (l₁ - u₂) * (l₁ + 1 - u₁) * (l₁ + 1 - u₂) * (l₂ - u₁) * (l₂ - u₂) *
            (l₁ + 2 - u₁) * (l₂ + 1 - u₁) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1) *
            (l₁ + l₂ - u₁ - u₂ + 2))) *
          gammaKernelSum (u₁ - 1) u₂ (l₁ + 2) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 ≠ 0 := by dsimp [s]; linarith
  have hs3 : s + 2 ≠ 0 := by dsimp [s]; linarith
  have hu₁' : ∀ k : ℕ, u₁ + k ≠ 0 := fun k ↦ by
    have h := hu₁ (k + 1)
    rwa [Nat.cast_succ, show u₁ - 1 + (k + 1 : ℝ) = u₁ + k by ring] at h
  have h1 := gammaKernelSum_step_sec52 hs hu₁' hu₂
  have h2 := gammaKernelSum_step_u1_sub (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 2) (l₂ := l₂ + 1)
    (by linarith) hu₁ hu₂
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 =
      (u₁ - 1) * gammaKernelTerm (u₁ - 1) u₂ (l₁ + 2) (l₂ + 1) 0 := by
    have hu10 : u₁ - 1 + ((0 : ℕ) : ℝ) ≠ 0 := hu₁ 0
    have := gammaKernelTerm_add_u1 (u₁ := u₁ - 1) (u₂ := u₂) (l₁ := l₁ + 2) (l₂ := l₂ + 1) hu10
    simpa only [sub_add_cancel, Nat.cast_zero, add_zero] using this
  rw [h1, h2, h00]
  have hsC : l₁ + 2 + (l₂ + 1) - u₁ - u₂ - 1 = s + 2 := by dsimp [s]; ring
  have hsB : l₁ + l₂ - u₁ - u₂ + 1 = s + 1 := rfl
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hsD : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hsC, hsB, hsA, hsD]
  field_simp
  ring

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ + 1, u₂ + 1, l₁ + 2, l₂ + 2)` (`ternary` step),
obtained by composing `gammaKernelSum_step_rem2` and `gammaKernelSum_step_rem2_u2` with **zero**
`(l - u)` denominators. -/
theorem gammaKernelSum_step_ternary {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ * l₂ * (l₁ + l₂ - u₂ - 1) / (l₁ + l₂ - u₁ - u₂ - 1)) * (l₁ + 1) * (l₂ + 1) -
        ((l₁ - u₂) * (l₂ - u₂) / (l₁ + l₂ - u₁ - u₂ - 1)) *
          ((l₁ + 1) * (l₂ + 1) * (l₁ + l₂ - u₁) / (l₁ + l₂ - u₁ - u₂)) * u₁) *
          gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 2) 0 +
        ((l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          gammaKernelSum (u₁ + 1) (u₂ + 1) (l₁ + 2) (l₂ + 2) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hu₁' : ∀ k : ℕ, u₁ + 1 + k ≠ 0 := fun k ↦ by
    have h := hu₁ (k + 1)
    rwa [Nat.cast_succ, show u₁ + (k + 1 : ℝ) = u₁ + 1 + k by ring] at h
  have h1 := gammaKernelSum_step_rem2 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_rem2_u2 (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1)
    (by linarith) hu₁' hu₂
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 =
      (l₁ + 1) * (l₂ + 1) * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 2) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) (l₂ + 1) 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1) (l₂ + 1 + 1) 0,
      show l₁ + 1 + 1 = l₁ + 2 by ring, show l₂ + 1 + 1 = l₂ + 2 by ring]
    simp only [Nat.cast_zero, add_zero]
    ring
  have h01 : gammaKernelTerm (u₁ + 1) u₂ (l₁ + 1 + 1) (l₂ + 1 + 1) 0 =
      u₁ * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 2) 0 := by
    have := gammaKernelTerm_add_u1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 2) (l₂ := l₂ + 2)
      (k := 0) (by simpa using hu₁ 0)
    simpa [show l₁ + 1 + 1 = l₁ + 2 by ring, show l₂ + 1 + 1 = l₂ + 2 by ring] using this
  rw [h1, h2, h00, h01]
  have hsB : l₁ + 1 + (l₂ + 1) - (u₁ + 1) - u₂ - 1 = s := by dsimp [s]; ring
  have hsC : l₁ + 1 + (l₂ + 1) - (u₁ + 1) - 1 = l₁ + l₂ - u₁ := by ring
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  rw [hsB, hsC, hsA, show l₁ + 1 + 1 = l₁ + 2 by ring, show l₂ + 1 + 1 = l₂ + 2 by ring]
  field_simp
  ring

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ + 1, u₂, l₁ + 2, l₂ + 2)` (`sec5_4` step),
obtained by composing `gammaKernelSum_step_thm4` and `gammaKernelSum_step_rem2` with **zero**
`(l - u)` denominators. -/
theorem gammaKernelSum_step_sec54 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ * l₂ * ((l₂ - 1) * (l₁ + l₂ - u₁ - u₂) + (l₁ - u₁) * (l₁ - u₂)) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) * (l₁ + 1) * (l₂ + 1) +
        ((l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          ((l₁ + 1) * (l₂ + 1) * (l₁ + l₂ + 1 - u₂) / (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 2) 0 -
        ((l₁ - u₁) * (l₁ - u₂) * (l₁ + 1 - u₂) * (l₂ - u₁) * (l₂ - u₂) * (l₂ + 1 - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1))) *
          gammaKernelSum (u₁ + 1) u₂ (l₁ + 2) (l₂ + 2) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 ≠ 0 := by dsimp [s]; linarith
  have h1 := gammaKernelSum_step_thm4 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_rem2 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1)
    (by linarith) hu₁ hu₂
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 =
      (l₁ + 1) * (l₂ + 1) * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 2) 0 := by
    rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) (l₂ + 1) 0,
      ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1) (l₂ + 1 + 1) 0,
      show l₁ + 1 + 1 = l₁ + 2 by ring, show l₂ + 1 + 1 = l₂ + 2 by ring]
    simp only [Nat.cast_zero, add_zero]
    ring
  rw [h1, h2, h00]
  have hsB : l₁ + 1 + (l₂ + 1) - u₁ - u₂ - 1 = s + 1 := by dsimp [s]; ring
  have hsC : l₁ + 1 + (l₂ + 1) - u₂ - 1 = l₁ + l₂ + 1 - u₂ := by ring
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hsD : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hsB, hsC, hsA, hsD, show l₁ + 1 + 1 = l₁ + 2 by ring, show l₂ + 1 + 1 = l₂ + 2 by ring]
  field_simp
  ring

/-! ### Uniform tail bounds on `gammaKernelSum` and remainder convergence helpers -/

/-- Exact telescoping identity `∏ i < k, (x + N + i) / (x + i) = ∏ j < N, (x + k + j) / (x + j)`
for `0 < x` and `N : ℕ`. -/
theorem prod_range_add_div_eq {x : ℝ} (hx : 0 < x) (N k : ℕ) :
    (∏ i ∈ Finset.range k, (x + N + i) / (x + i)) =
      ∏ j ∈ Finset.range N, (x + k + j) / (x + j) := by
  induction N generalizing k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    have hprod : (∏ i ∈ Finset.range k, (x + i) / (x + i)) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : x + i ≠ 0 := by positivity
      exact div_self hi
    simpa using hprod
  | succ N ih =>
    have hstep : ∀ i : ℕ, (x + ((N + 1 : ℕ) : ℝ) + i) / (x + i) =
        ((x + N + i) / (x + i)) * ((x + N + 1 + i) / (x + N + i)) := by
      intro i
      have hne : x + N + i ≠ 0 := by positivity
      have hne0 : x + i ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    simp_rw [hstep, Finset.prod_mul_distrib, ih k]
    have htel : (∏ i ∈ Finset.range k, (x + N + 1 + i) / (x + N + i)) =
        (x + N + k) / (x + N) := by
      clear ih hstep
      induction k with
      | zero =>
        have hne : x + N ≠ 0 := by positivity
        simp [hne]
      | succ k ihk =>
        rw [Finset.prod_range_succ, ihk]
        have h1 : x + N + 1 + k = x + N + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have h2 : x + N + (k : ℝ) ≠ 0 := by positivity
        have h3 : x + N ≠ 0 := by positivity
        rw [h1]
        field_simp
    rw [htel, Finset.prod_range_succ]
    have hneN : (∏ j ∈ Finset.range N, (x + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    have hneX : x + N ≠ 0 := by positivity
    field_simp
    ring

/-- Polynomial growth bound on the `N`-shifted Pochhammer ratio for `0 < x`:
`∏ i < k, (x + N + i) / (x + i) ≤ (1 + k / x) ^ N`. -/
theorem prod_range_add_div_le {x : ℝ} (hx : 0 < x) (N k : ℕ) :
    (∏ i ∈ Finset.range k, (x + N + i) / (x + i)) ≤ (1 + (k : ℝ) / x) ^ N := by
  rw [prod_range_add_div_eq hx N k]
  calc ∏ j ∈ Finset.range N, (x + k + j) / (x + j)
      ≤ ∏ _ ∈ Finset.range N, (1 + (k : ℝ) / x) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ ?_)
        have hj : 0 < x + j := by positivity
        rw [show x + k + j = (x + j) + k by ring, add_div, div_self hj.ne']
        have : (k : ℝ) / (x + j) ≤ (k : ℝ) / x := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
    _ = (1 + (k : ℝ) / x) ^ N := by simp

/-- Reverse telescoping bound for `0 < A` and `D ≤ M`:
`∏ i < k, (A + i) / (A + M + i) ≤ ((A + D) / (A + k)) ^ D`. -/
theorem prod_range_div_add_le {A : ℝ} (hA : 0 < A) {D M : ℕ} (hDM : D ≤ M) (k : ℕ) :
    (∏ i ∈ Finset.range k, (A + i) / (A + M + i)) ≤ ((A + D) / (A + k)) ^ D := by
  have h1 : (∏ i ∈ Finset.range k, (A + i) / (A + M + i)) =
      (∏ i ∈ Finset.range k, (A + M + i) / (A + i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    congr 1; ext i; rw [inv_div]
  rw [h1, prod_range_add_div_eq hA M k]
  have h2 : (∏ j ∈ Finset.range M, (A + k + j) / (A + j))⁻¹ =
      ∏ j ∈ Finset.range M, (A + j) / (A + k + j) := by
    rw [← Finset.prod_inv_distrib]
    congr 1; ext j; rw [inv_div]
  rw [h2]
  have hsplit : (∏ j ∈ Finset.range M, (A + j) / (A + k + j)) ≤
      ∏ j ∈ Finset.range D, (A + j) / (A + k + j) := by
    have hsub := Finset.prod_sdiff (s₁ := Finset.range D) (s₂ := Finset.range M)
      (f := fun j ↦ (A + j) / (A + k + j)) (Finset.range_subset_range.mpr hDM)
    rw [← hsub]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
    calc ∏ j ∈ Finset.range M \ Finset.range D, (A + j) / (A + k + j)
        ≤ ∏ _ ∈ Finset.range M \ Finset.range D, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ ?_)
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = 1 := by simp
  refine hsplit.trans ?_
  calc ∏ j ∈ Finset.range D, (A + j) / (A + k + j)
      ≤ ∏ _ ∈ Finset.range D, (A + D) / (A + k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j hj ↦ ?_)
        have hj' : (j : ℝ) ≤ D := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    _ = ((A + D) / (A + k)) ^ D := by simp [div_pow]

/-- Composite step for `(u₁, u₂, l₁, l₂) ↦ (u₁ + 1, u₂, l₁ + 2, l₂ + 1)` (`thm1` / `thm2` / `thm3` /
`unary1` step), obtained from `gammaKernelSum_step_rem2` and `gammaKernelSum_step_l1` with **zero**
`(l - u)` denominators. -/
theorem gammaKernelSum_step_thm1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      ((l₁ + 1) * l₂ * (l₁ * (l₁ + l₂ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) -
          (l₁ - u₂) * (l₂ - u₂) * u₁) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 -
        ((l₁ - u₂) * (l₂ - u₂) * (l₁ - u₁) * (l₁ + 1 - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂))) *
          gammaKernelSum (u₁ + 1) u₂ (l₁ + 2) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hu₁' : ∀ k : ℕ, u₁ + 1 + k ≠ 0 := fun k ↦ by
    have h := hu₁ (k + 1)
    rwa [Nat.cast_succ, show u₁ + (k + 1 : ℝ) = u₁ + 1 + k by ring] at h
  have h1 := gammaKernelSum_step_rem2 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_l1 (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂ + 1)
    (by linarith) hu₁' hu₂
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 =
      (l₁ + 1) * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1) (l₂ + 1) 0,
      show l₁ + 1 + 1 = l₁ + 2 by ring]
    simp only [Nat.cast_zero, add_zero]
  have h01 : gammaKernelTerm (u₁ + 1) u₂ (l₁ + 1) (l₂ + 1) 0 =
      u₁ * (l₁ + 1) * gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 := by
    have hu10 : u₁ + ((0 : ℕ) : ℝ) ≠ 0 := hu₁ 0
    rw [gammaKernelTerm_add_u1 hu10, h00]
    simp only [Nat.cast_zero, add_zero]
    ring
  rw [h1, h2, h00, h01, show l₁ + 1 + 1 = l₁ + 2 by ring]
  have hsB : l₁ + 1 + (l₂ + 1) - (u₁ + 1) - u₂ - 1 = s := by dsimp [s]; ring
  have hsA : l₁ + l₂ - u₁ - u₂ - 1 = s - 1 := rfl
  have hsD : l₁ + l₂ - u₁ - u₂ = s := rfl
  rw [hsB, hsA, hsD]
  field_simp
  ring

/-- Denominator-free step `(u₁, u₂, l₁, u₂ + 2) ↦ (u₁, u₂ + 1, l₁ + 1, u₂ + 2)` used for the
rational-denominator family `sec5Input1`. -/
theorem gammaKernelSum_step_u2_add_two {u₁ u₂ l₁ : ℝ} (hs : 1 < l₁ + 2 - u₁)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ (u₂ + 2) =
      (u₂ + 1) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) 0 -
        (l₁ - u₁) * gammaKernelSum u₁ (u₂ + 1) (l₁ + 1) (u₂ + 2) := by
  let G : ℕ → ℝ := fun k ↦ -(u₂ + k + 1) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) k
  have hdiff : ∀ k : ℕ,
      (1 : ℝ) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) k +
          (l₁ - u₁) * gammaKernelTerm u₁ (u₂ + 1) (l₁ + 1) (u₂ + 2) k =
        G (k + 1) - G k := by
    intro k
    have hGk1 : G (k + 1) = -(u₁ + k) * (u₂ + k) *
        gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2) k := by
      dsimp [G]
      rw [Nat.cast_succ, gammaKernelTerm_succ (hu₁ k) (hu₂ k)]
      have hsub := mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) (u₂ + 2) k
      calc -(u₂ + ((k : ℝ) + 1) + 1) *
            ((u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2 + 1) k)
          = -(u₁ + k) * (u₂ + k) *
              ((u₂ + 2 + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2 + 1) k) := by ring
        _ = -(u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2) k := by rw [hsub]
    have h0 : gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) k =
        (l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2) k :=
      (mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (u₂ + 2) k).symm
    have hGk : G k = -(u₂ + k + 1) * (l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (u₂ + 2) k := by
      dsimp [G]; rw [h0]; ring
    rw [hGk1, hGk, h0, gammaKernelTerm_add_u2 (hu₂ k)]
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hG : G = fun k : ℕ ↦
        (-1 * k + -(u₂ + 1)) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) k := by
      ext k; dsimp [G]; ring
    rw [hG]
    exact tendsto_linear_mul_gammaKernelTerm (by linarith) (-(u₂ + 1)) (-1)
  have hsum1 := summable_gammaKernelTerm (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := u₂ + 2)
    (by linarith)
  have hsum2 := summable_gammaKernelTerm (u₁ := u₁) (u₂ := u₂ + 1) (l₁ := l₁ + 1) (l₂ := u₂ + 2)
    (by linarith)
  have htel := wz_tsum_telescope hsum1 hsum2 hdiff hlim
  have hG0 : G 0 = -(u₂ + 1) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) 0 := by
    dsimp [G]; simp only [Nat.cast_zero, add_zero]
  rw [hG0] at htel
  change (1 : ℝ) * gammaKernelSum u₁ u₂ l₁ (u₂ + 2) +
      (l₁ - u₁) * gammaKernelSum u₁ (u₂ + 1) (l₁ + 1) (u₂ + 2) =
    -(-(u₂ + 1) * gammaKernelTerm u₁ u₂ l₁ (u₂ + 2) 0) at htel
  linarith

/-- Composite step `(u₁, u₂, l₁, u₂ + 1) ↦ (u₁ + 1, u₂ + 1, l₁ + 3, u₂ + 2)` (`sec5_1` step),
with **zero** `(l - u)` or `l₁` denominators (covering `l₁ = 0` in Example 95). -/
theorem gammaKernelSum_step_sec51 {u₁ u₂ l₁ : ℝ} (hs : 1 < l₁ + 1 - u₁)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ (u₂ + 1) =
      (((l₁ + 1) * (u₂ + 1) * (l₁ * l₁ * (l₁ + 1 - u₁) - (l₁ - u₂) * u₁) -
          (l₁ - u₂) * (l₁ - u₁) * (l₁ + 1 - u₂) * (u₂ + 1) * u₁) /
          ((l₁ - u₁) * (l₁ + 1 - u₁))) *
          gammaKernelTerm u₁ u₂ (l₁ + 2) (u₂ + 2) 0 +
        ((l₁ - u₂) * (l₁ - u₁) * (l₁ + 1 - u₂) * (l₁ + 1 - u₁) /
          ((l₁ - u₁) * (l₁ + 1 - u₁))) *
          gammaKernelSum (u₁ + 1) (u₂ + 1) (l₁ + 3) (u₂ + 2) := by
  let s := l₁ + 1 - u₁
  have hs1 : l₁ - u₁ ≠ 0 := by linarith
  have hs0 : l₁ + 1 - u₁ ≠ 0 := by linarith
  have hu₁' : ∀ k : ℕ, u₁ + 1 + k ≠ 0 := fun k ↦ by
    have h := hu₁ (k + 1)
    rwa [Nat.cast_succ, show u₁ + (k + 1 : ℝ) = u₁ + 1 + k by ring] at h
  have h1 := gammaKernelSum_step_thm1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := u₂ + 1)
    (by linarith) hu₁ hu₂
  have h2 := gammaKernelSum_step_u2_add_two (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 2)
    (by linarith) hu₁' hu₂
  have h01 : gammaKernelTerm (u₁ + 1) u₂ (l₁ + 2) (u₂ + 2) 0 =
      u₁ * gammaKernelTerm u₁ u₂ (l₁ + 2) (u₂ + 2) 0 := by
    simpa only [Nat.cast_zero, add_zero] using
      gammaKernelTerm_add_u1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 2) (l₂ := u₂ + 2) (hu₁ 0)
  rw [show u₂ + 1 + 1 = u₂ + 2 by ring] at h1
  rw [show l₁ + 2 + 1 = l₁ + 3 by ring] at h2
  rw [h1, h2, h01]
  have ha3 : l₁ + (u₂ + 1) - u₁ - u₂ - 1 = l₁ - u₁ := by ring
  have ha1 : l₁ + (u₂ + 1) - u₂ - 1 = l₁ := by ring
  have ha2 : l₁ + (u₂ + 1) - u₁ - u₂ = l₁ + 1 - u₁ := by ring
  have ha4 : u₂ + 1 - u₂ = 1 := by ring
  have ha5 : l₁ + 2 - (u₁ + 1) = l₁ + 1 - u₁ := by ring
  rw [ha3, ha1, ha2, ha4, ha5]
  field_simp
  ring

/-! ### Alternating squared-Gamma kernel for Section 5.6 -/

/-- Alternating squared-Gamma kernel term `(-1)^k (Γ(u + k) (Γ(l + k))⁻¹)^2 = (-1)^k *
gammaKernelTerm u u l l k`. -/
noncomputable def altKernelTerm (u l : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * gammaKernelTerm u u l l k

/-- Infinite sum `∑' k : ℕ, altKernelTerm u l k` of the alternating squared-Gamma kernel. -/
noncomputable def altKernelSum (u l : ℝ) : ℝ :=
  ∑' k : ℕ, altKernelTerm u l k

/-- Unfolding identity for `altKernelTerm`. -/
theorem altKernelTerm_def (u l : ℝ) (k : ℕ) :
    altKernelTerm u l k = (-1 : ℝ) ^ k * gammaKernelTerm u u l l k := by rfl

/-- Unfolding identity for `altKernelSum`. -/
theorem altKernelSum_def (u l : ℝ) :
    altKernelSum u l = ∑' k : ℕ, altKernelTerm u l k := by rfl

/-- Absolute value identity `|altKernelTerm u l k| = gammaKernelTerm u u l l k` for `0 < u, l` (or
general `|gammaKernelTerm u u l l k|`, noting `gammaKernelTerm u u l l k ≥ 0` always!). -/
theorem abs_altKernelTerm_eq (u l : ℝ) (k : ℕ) :
    |altKernelTerm u l k| = gammaKernelTerm u u l l k := by
  have hnn : 0 ≤ gammaKernelTerm u u l l k := by
    simp only [gammaKernelTerm]
    have : Real.Gamma (u + k) * Real.Gamma (u + k) *
        (Real.Gamma (l + k))⁻¹ * (Real.Gamma (l + k))⁻¹ =
      (Real.Gamma (u + k) * (Real.Gamma (l + k))⁻¹) ^ 2 := by ring
    rw [this]
    positivity
  rw [altKernelTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]

/-- Summability of `altKernelTerm u l` whenever `1 / 2 < l - u`. -/
theorem summable_altKernelTerm {u l : ℝ} (hs : 1 / 2 < l - u) :
    Summable (altKernelTerm u l) := by
  refine Summable.of_norm ?_
  have h := summable_gammaKernelTerm (u₁ := u) (u₂ := u) (l₁ := l) (l₂ := l) (by linarith)
  exact h.congr fun k ↦ by rw [Real.norm_eq_abs, abs_altKernelTerm_eq]

/-- Exact index-shift identity
`altKernelSum u l = altKernelTerm u l 0 - altKernelSum (u + 1) (l + 1)` when `1 / 2 < l - u` and
`u ∉ -ℕ`. -/
theorem altKernelSum_step_diag {u l : ℝ} (hs : 1 / 2 < l - u) (hu : ∀ k : ℕ, u + k ≠ 0) :
    altKernelSum u l = altKernelTerm u l 0 - altKernelSum (u + 1) (l + 1) := by
  have hsum := summable_altKernelTerm hs
  rw [altKernelSum, hsum.tsum_eq_zero_add]
  have hsucc : ∀ k : ℕ, altKernelTerm u l (k + 1) = -altKernelTerm (u + 1) (l + 1) k := by
    intro k
    simp only [altKernelTerm, pow_succ, mul_neg, mul_one, neg_mul]
    congr 2
    rw [gammaKernelTerm_succ (hu k) (hu k), mul_assoc, ← gammaKernelTerm_add_u2 (u₁ := u) (hu k),
      ← gammaKernelTerm_add_u1 (hu k)]
  simp_rw [hsucc, tsum_neg, altKernelSum, sub_eq_add_neg]

/-- Primary WZ step `(u, l) ↦ (u, l + 2)` for `altKernelSum`:
`4 * altKernelSum u l = (u^2 - u - 4*u*l + 5*l^2 + l) * (l + 1)^2 * altKernelTerm u (l + 2) 0 -
(l - u) * (l - u + 1)^3 * altKernelSum u (l + 2)`. -/
theorem altKernelSum_step_l_add_two {u l : ℝ} (hs : 1 / 2 < l - u) (hu : ∀ k : ℕ, u + k ≠ 0) :
    altKernelSum u l =
      ((u ^ 2 - u - 4 * u * l + 5 * l ^ 2 + l) * (l + 1) ^ 2 / 4) * altKernelTerm u (l + 2) 0 -
        ((l - u) * (l - u + 1) ^ 3 / 4) * altKernelSum u (l + 2) := by
  let P : ℕ → ℝ := fun k ↦
    -2 * (k : ℝ) ^ 2 + 2 * (u - 3 * l) * k + (-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l)
  let G : ℕ → ℝ := fun k ↦ P k * altKernelTerm u (l + 1) k
  have hdiff : ∀ k : ℕ,
      (4 : ℝ) * altKernelTerm u l k +
          ((l - u) * (l - u + 1) ^ 3) * altKernelTerm u (l + 2) k =
        G (k + 1) - G k := by
    intro k
    have hl0 : altKernelTerm u l k = (l + k) ^ 2 * (l + 1 + k) ^ 2 * altKernelTerm u (l + 2) k := by
      simp only [altKernelTerm]
      rw [← mul_gammaKernelTerm_add_l2 u u l l k, ← mul_gammaKernelTerm_add_l1 u u l (l + 1) k,
        ← mul_gammaKernelTerm_add_l2 u u (l + 1) (l + 1) k,
        ← mul_gammaKernelTerm_add_l1 u u (l + 1) (l + 1 + 1) k,
        show l + 1 + 1 = l + 2 by ring]
      ring
    have hl1 : altKernelTerm u (l + 1) k = (l + 1 + k) ^ 2 * altKernelTerm u (l + 2) k := by
      simp only [altKernelTerm]
      rw [← mul_gammaKernelTerm_add_l2 u u (l + 1) (l + 1) k,
        ← mul_gammaKernelTerm_add_l1 u u (l + 1) (l + 1 + 1) k,
        show l + 1 + 1 = l + 2 by ring]
      ring
    have hl1_succ : altKernelTerm u (l + 1) (k + 1) = -(u + k) ^ 2 * altKernelTerm u (l + 2) k := by
      simp only [altKernelTerm, pow_succ]
      rw [gammaKernelTerm_succ (hu k) (hu k), show l + 1 + 1 = l + 2 by ring]
      ring
    dsimp [G]
    rw [hl1_succ, hl1, hl0]
    dsimp [P]
    push_cast
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k : ℕ ↦
        (2 * (k : ℝ) ^ 2 + |2 * (u - 3 * l)| * k + |-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l|) *
          gammaKernelTerm u u (l + 1) (l + 1) k) atTop (𝓝 0) :=
      tendsto_quad_mul_gammaKernelTerm (by linarith) _ _ _
    refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hnorm
    rw [Real.norm_eq_abs]
    change |P k * altKernelTerm u (l + 1) k| ≤ _
    rw [abs_mul, abs_altKernelTerm_eq]
    have hnn : 0 ≤ gammaKernelTerm u u (l + 1) (l + 1) k := by
      rw [← abs_altKernelTerm_eq]; exact abs_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hnn
    dsimp [P]
    calc |-2 * (k : ℝ) ^ 2 + 2 * (u - 3 * l) * k + (-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l)|
        ≤ |-2 * (k : ℝ) ^ 2 + 2 * (u - 3 * l) * k| +
            |-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l| := abs_add_le _ _
      _ ≤ |-2 * (k : ℝ) ^ 2| + |2 * (u - 3 * l) * k| +
            |-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l| := by gcongr; exact abs_add_le _ _
      _ = 2 * (k : ℝ) ^ 2 + |2 * (u - 3 * l)| * k +
            |-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l| := by
          have hk_abs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
          have hk2_abs : |(k : ℝ) ^ 2| = (k : ℝ) ^ 2 := abs_of_nonneg (sq_nonneg (k : ℝ))
          rw [abs_mul (-2 : ℝ), abs_mul (2 * (u - 3 * l)), show |(-2 : ℝ)| = 2 by norm_num,
            hk2_abs, hk_abs]
  have hsum1 := summable_altKernelTerm hs
  have hsum2 := summable_altKernelTerm (u := u) (l := l + 2) (by linarith)
  have htel := wz_tsum_telescope hsum1 hsum2 hdiff hlim
  have hG0 : G 0 = (-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l) * (l + 1) ^ 2 *
      altKernelTerm u (l + 2) 0 := by
    dsimp [G, P, altKernelTerm]
    rw [← mul_gammaKernelTerm_add_l2 u u (l + 1) (l + 1) 0,
      ← mul_gammaKernelTerm_add_l1 u u (l + 1) (l + 1 + 1) 0,
      show l + 1 + 1 = l + 2 by ring]
    simp only [Nat.cast_zero, add_zero, pow_zero]
    ring
  rw [hG0] at htel
  change (4 : ℝ) * altKernelSum u l +
      ((l - u) * (l - u + 1) ^ 3) * altKernelSum u (l + 2) =
    -((-u ^ 2 + u + 4 * u * l - 5 * l ^ 2 - l) * (l + 1) ^ 2 * altKernelTerm u (l + 2) 0) at htel
  linarith

/-- Full Section 5.6 composite step `(u, l) ↦ (u + 1, l + 3)` for `altKernelSum`. -/
theorem altKernelSum_step_sec56 {u l : ℝ} (hs : 1 / 2 < l - u) (hu : ∀ k : ℕ, u + k ≠ 0) :
    altKernelSum u l =
      (((u ^ 2 - u - 4 * u * l + 5 * l ^ 2 + l) * (l + 1) ^ 2 - (l - u) * (l - u + 1) ^ 3) / 4) *
          altKernelTerm u (l + 2) 0 +
        ((l - u) * (l - u + 1) ^ 3 / 4) * altKernelSum (u + 1) (l + 3) := by
  have h1 := altKernelSum_step_l_add_two hs hu
  have h2 := altKernelSum_step_diag (u := u) (l := l + 2) (by linarith) hu
  rw [show l + 2 + 1 = l + 3 by ring] at h2
  rw [h1, h2]
  ring

end Papers.arxiv_2505_14392
