module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.ApproxQuadraticCore
public import Papers.arxiv_2501_01801.LazyJohnEllipsoidPrelims
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions and Joint Measurability for Algorithm 3 (`alg:john-ellipsoid`)

This module defines the concrete parameter schedule, static product probability spaces, stochastic
execution functions, operation counts, parameter bounds, and joint measurability theorems for
**Algorithm 3 (`alg:john-ellipsoid`, `main.tex:567-585`)** of Woodruff–Yasuda (`arXiv:2501.01801`),
isolating them from the probability-bound and correctness assembly in `LazyJohnEllipsoid.lean`.

## Main definitions

- `lazyθ`, `lazyθ₀`, `lazyθ₁`, `lazySubP`, `lazyBlowUpC`, `lazyThresh`, `lazyT`, `lazyB`,
  `lazyJLDim`, `lazyFallbackT`: concrete parameter schedule for Algorithm 3 (with unfolding lemmas
  `lazyθ_eq`, `lazyθ₀_eq`, `lazyθ₁_eq`).
- `LazyBlockSpace`, `lazyBlockMeasure`, `LazyJohnSpace`, `lazyJohnMeasure`: static product
  probability space for all `B` blocks of Algorithm 3 (`ApproxQuadratic` plus `T` Gaussian JL reset
  matrices per block).
- `lazyBlockWeights`, `lazyStartWeight`, `lazyMainOutput`, `lazyMainOps`, `lazyJohnOutput`,
  `lazyJohnOps`: concrete stochastic execution and operation counts of Algorithm 3.
-/

open scoped Matrix MatrixOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

attribute [local instance] coarseMeasurableSpace

public section

/-! ### Section 1: Concrete parameter schedule for Algorithm 3 (`alg:john-ellipsoid`) -/

/-- `χ²`-product blow-up exponent `θ = 1 / 40` used inside Algorithm 3's calls to Algorithm 2. -/
noncomputable def lazyθ : ℝ := 1 / 40

/-- Depth exponent `θ₀ = 1 / 60` for the coarse leverage-score recursion inside Algorithm 3. -/
noncomputable def lazyθ₀ : ℝ := 1 / 60

/-- Per-level JL exponent `θ₁ = 1 / 360` for coarse leverage scores (`2θ + θ₀ + 3θ₁ = 3 / 40`). -/
noncomputable def lazyθ₁ : ℝ := 1 / 360

/-- Elevated per-block failure exponent `p_sub = p + 3` passed to Algorithm 2. -/
noncomputable def lazySubP (p : ℝ) : ℝ := p + 3

/-- Blow-up constant `c = blowUpConst (1/40) (p + 7) ∈ (0, 1]` controlling block length `T`. -/
noncomputable def lazyBlowUpC (p : ℝ) : ℝ := blowUpConst lazyθ (lazySubP p + 4)

/-- Threshold dimension `N0(p)` below which Algorithm 3 runs the deterministic exact fallback. -/
noncomputable def lazyThresh (p : ℝ) : ℕ :=
  max 2 (max ⌈164 / lazyBlowUpC p⌉₊ ⌈Real.exp (2 / lazyBlowUpC p)⌉₊)

/-- Inner block length `T = max 1 ⌊(c / 2) * log (2 n / d)⌋₊ = Θ(c log (n / d))`. -/
noncomputable def lazyT (p : ℝ) (n d : ℕ) : ℕ :=
  max 1 ⌊(lazyBlowUpC p / 2) * Real.log (2 * (n : ℝ) / (d : ℝ))⌋₊

/-- Outer block count `B = max 1 ⌈(80 / c) * ε⁻¹⌉₊ = Θ(c⁻¹ ε⁻¹)`. -/
noncomputable def lazyB (p ε : ℝ) : ℕ :=
  max 1 ⌈(80 / lazyBlowUpC p) * ε⁻¹⌉₊

/-- Reset JL sketch dimension `m = max 1 ⌈8 * (ε / (80 T))⁻² * log (2 n / n^(-(p+4)))⌉₊`. -/
noncomputable def lazyJLDim (p ε : ℝ) (n d : ℕ) : ℕ :=
  max 1 ⌈8 * (ε / (80 * (lazyT p n d : ℝ))) ^ (-2 : ℤ) *
    Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)))⌉₊

/-- Deterministic fallback iteration count matching `streaming_john_ellipsoid`. -/
noncomputable def lazyFallbackT (ε : ℝ) (n d : ℕ) : ℕ :=
  max 1 ⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊

/-- Fallback regime predicate: bounded dimension `n < lazyThresh p` or ultra-small `ε ≤ 1 / n`. -/
def lazyIsFallback (p ε : ℝ) (n : ℕ) : Prop :=
  n < lazyThresh p ∨ (n : ℝ) ≤ ε⁻¹

theorem lazyθ_eq : lazyθ = 1 / 40 := by rfl

theorem lazyθ₀_eq : lazyθ₀ = 1 / 60 := by rfl

theorem lazyθ₁_eq : lazyθ₁ = 1 / 360 := by rfl

theorem lazySubP_eq (p : ℝ) : lazySubP p = p + 3 := by rfl

theorem lazyBlowUpC_eq (p : ℝ) : lazyBlowUpC p = blowUpConst lazyθ (lazySubP p + 4) := by rfl

theorem lazyFallbackT_eq (ε : ℝ) (n d : ℕ) :
    lazyFallbackT ε n d = max 1 ⌈5 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))⌉₊ := by rfl

theorem lazyIsFallback_iff (p ε : ℝ) (n : ℕ) :
    lazyIsFallback p ε n ↔ n < lazyThresh p ∨ (n : ℝ) ≤ ε⁻¹ := by rfl

theorem lazyBlowUpC_pos (p : ℝ) : 0 < lazyBlowUpC p := by
  unfold lazyBlowUpC
  exact blowUpConst_pos lazyθ (lazySubP p + 4)

theorem lazyBlowUpC_le_one (p : ℝ) : lazyBlowUpC p ≤ 1 := by
  unfold lazyBlowUpC
  exact blowUpConst_le_one lazyθ (lazySubP p + 4)

theorem one_le_lazyT (p : ℝ) (n d : ℕ) : 1 ≤ lazyT p n d := by
  unfold lazyT; exact le_max_left 1 _

theorem one_le_lazyB (p ε : ℝ) : 1 ≤ lazyB p ε := by
  unfold lazyB; exact le_max_left 1 _

theorem one_le_lazyJLDim (p ε : ℝ) (n d : ℕ) : 1 ≤ lazyJLDim p ε n d := by
  unfold lazyJLDim; exact le_max_left 1 _

theorem lazy_exp_bounds {p : ℝ} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hn_ge : lazyThresh p ≤ n) :
    let c := lazyBlowUpC p
    let T := lazyT p n d
    164 / c ≤ (n : ℝ) ∧
    2 / c ≤ Real.log (n : ℝ) ∧
    (T : ℝ) ≤ c * Real.log (n : ℝ) ∧
    (T : ℝ) ≤ (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ)) + 1 := by
  intro c T
  have hc0 : 0 < c := lazyBlowUpC_pos p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have h164 : 164 / c ≤ (n : ℝ) := by
    have hle : ⌈164 / c⌉₊ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right 2 _)) hn_ge
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  have hexp : Real.exp (2 / c) ≤ (n : ℝ) := by
    have hle : ⌈Real.exp (2 / c)⌉₊ ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right 2 _)) hn_ge
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  have hlog_ge : 2 / c ≤ Real.log (n : ℝ) := by
    calc 2 / c = Real.log (Real.exp (2 / c)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have h1_le_clog : 1 ≤ c * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at hmul
    linarith
  have hlog2nd_nn : 0 ≤ Real.log (2 * (n : ℝ) / (d : ℝ)) := by
    have h1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hdn_r
    have h2 : 2 * (n : ℝ) / (d : ℝ) = 2 * ((n : ℝ) / (d : ℝ)) := by ring
    exact Real.log_nonneg (by linarith)
  have hlog2nd_le : Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : 2 * (n : ℝ) / (d : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hd_pos]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    calc Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  set x : ℝ := (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ))
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) hlog2nd_nn
  have hx_le : x ≤ c * Real.log (n : ℝ) := by
    dsimp only [x]
    have hmul := mul_le_mul_of_nonneg_left hlog2nd_le (show 0 ≤ c / 2 by positivity)
    linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
  have hT_cast : (T : ℝ) = max (1 : ℝ) (⌊x⌋₊ : ℝ) := by
    dsimp only [T, lazyT, c, x]; exact_mod_cast rfl
  refine ⟨h164, hlog_ge, ?_, ?_⟩
  · rw [hT_cast]
    exact max_le h1_le_clog (le_trans hfl_le hx_le)
  · rw [hT_cast]
    exact max_le (by linarith) (by linarith)

theorem lazyB_and_prod_bounds {p ε : ℝ} (n d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let c := lazyBlowUpC p
    let B := lazyB p ε
    let T := lazyT p n d
    (B : ℝ) ≤ (82 / c) * ε⁻¹ ∧
    20 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ ((B * T : ℕ) : ℝ) := by
  intro c B T
  have hc0 : 0 < c := lazyBlowUpC_pos p
  have hc1 : c ≤ 1 := lazyBlowUpC_le_one p
  have hεinv : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hB_ge : (80 / c) * ε⁻¹ ≤ (B : ℝ) := by
    have h1 : (80 / c) * ε⁻¹ ≤ (⌈(80 / c) * ε⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(80 / c) * ε⁻¹⌉₊ : ℝ) ≤ (B : ℝ) := by
      dsimp only [B, lazyB, c]; exact_mod_cast le_max_right 1 _
    exact le_trans h1 h2
  have hB_le : (B : ℝ) ≤ (82 / c) * ε⁻¹ := by
    have h1c : 1 ≤ (1 / c) * ε⁻¹ := by
      have h1 : 1 ≤ 1 / c := (one_le_div hc0).mpr hc1
      nlinarith
    have hceil : (⌈(80 / c) * ε⁻¹⌉₊ : ℝ) ≤ (80 / c) * ε⁻¹ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hB_cast : (B : ℝ) = max (1 : ℝ) (⌈(80 / c) * ε⁻¹⌉₊ : ℝ) := by
      dsimp only [B, lazyB, c]; exact_mod_cast rfl
    rw [hB_cast]
    refine max_le ?_ ?_
    · have : (1 / c) * ε⁻¹ ≤ (82 / c) * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc0.le)
          (inv_nonneg.mpr hε0.le)
      linarith
    · have hadd : (80 / c) * ε⁻¹ + (1 / c) * ε⁻¹ = (81 / c) * ε⁻¹ := by ring
      have h81 : (81 / c) * ε⁻¹ ≤ (82 / c) * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc0.le)
          (inv_nonneg.mpr hε0.le)
      linarith
  refine ⟨hB_le, ?_⟩
  rw [Nat.cast_mul]
  set x : ℝ := (c / 2) * Real.log (2 * (n : ℝ) / (d : ℝ))
  by_cases hx1 : x < 1
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast one_le_lazyT p n d
    have hlog_lt : Real.log (2 * (n : ℝ) / (d : ℝ)) ≤ 2 / c := by
      have hmul := mul_le_mul_of_nonneg_left hx1.le (show 0 ≤ 2 / c by positivity)
      have hsimp : 2 / c * x = Real.log (2 * (n : ℝ) / (d : ℝ)) := by
        dsimp only [x]; field_simp [hc0.ne']
      linarith
    calc 20 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ))
        ≤ 20 * ε⁻¹ * (2 / c) := mul_le_mul_of_nonneg_left hlog_lt (by positivity)
      _ = (40 / c) * ε⁻¹ := by ring
      _ ≤ (80 / c) * ε⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc0.le)
            (inv_nonneg.mpr hε0.le)
      _ ≤ (B : ℝ) * 1 := by linarith
      _ ≤ (B : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left hT1 (Nat.cast_nonneg B)
  · push Not at hx1
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    have hfl_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      have h1r : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl1
      linarith
    have hT_ge : x / 2 ≤ (T : ℝ) := by
      have h2 : (⌊x⌋₊ : ℝ) ≤ (T : ℝ) := by
        dsimp only [T, lazyT, c, x]; exact_mod_cast le_max_right 1 _
      exact le_trans hfl_ge h2
    have hmul := mul_le_mul hB_ge hT_ge (by linarith) (by positivity)
    have hsimp : (80 / c) * ε⁻¹ * (x / 2) = 20 * ε⁻¹ * Real.log (2 * (n : ℝ) / (d : ℝ)) := by
      dsimp only [x]; field_simp [hc0.ne']; ring
    linarith

theorem lazyJLDim_bounds {p ε : ℝ} {n d : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hε0 : 0 < ε) :
    let T := lazyT p n d
    let m := lazyJLDim p ε n d
    8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
        Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) ≤ (m : ℝ) ∧
    (m : ℝ) ≤ 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) + 2 := by
  intro T m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have := one_le_lazyT p n d; exact_mod_cast (by omega : 0 < T)
  have hge : 8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
      Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil
      (8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) * Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))))
    have h2 : (⌈8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
        Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)))⌉₊ : ℝ) ≤ (m : ℝ) := by
      dsimp only [m, lazyJLDim, T]; exact_mod_cast le_max_right 1 _
    exact le_trans h1 h2
  refine ⟨hge, ?_⟩
  have hpow : (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) = (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 := by
    rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div, div_eq_mul_inv, inv_pow]
  have harg_le : 2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)) ≤ (n : ℝ) ^ (p + 6) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
    have h1 : 2 * (n : ℝ) * (n : ℝ) ^ (p + 4) ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (p + 4) := by
      have hmul := mul_le_mul_of_nonneg_right hn2
        (show 0 ≤ (n : ℝ) * (n : ℝ) ^ (p + 4) by positivity)
      linarith [
        show 2 * ((n : ℝ) * (n : ℝ) ^ (p + 4)) = 2 * (n : ℝ) * (n : ℝ) ^ (p + 4) by ring,
        show (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (p + 4)) =
          (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (p + 4) by ring]
    have h2 : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (p + 4) = (n : ℝ) ^ (p + 6) := by
      have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by norm_cast; ring
      rw [hsq, ← Real.rpow_add hn_pos]
      congr 1; ring
    linarith
  have hlog_le : Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) ≤ (p + 6) * Real.log (n : ℝ) := by
    have hpos : 0 < 2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)) := by positivity
    calc Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)))
        ≤ Real.log ((n : ℝ) ^ (p + 6)) := Real.log_le_log hpos harg_le
      _ = (p + 6) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have harg_ge1 : 1 ≤ 2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p + 4) := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) := Real.log_nonneg harg_ge1
  have hterm_le : 8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
      Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) ≤
      8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) := by
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (show 0 ≤ 8 * ((80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2) by positivity)
    linarith [show 8 * ((80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2) * ((p + 6) * Real.log (n : ℝ)) =
        8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) by ring]
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
      Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4))) by rw [hpow]; positivity)).le
  have hm_cast : (m : ℝ) = max (1 : ℝ)
      (⌈8 * (ε / (80 * (T : ℝ))) ^ (-2 : ℤ) *
        Real.log (2 * (n : ℝ) / (n : ℝ) ^ (-(p + 4)))⌉₊ : ℝ) := by
    dsimp only [m, lazyJLDim, T]; exact_mod_cast rfl
  have hR_nn : 0 ≤ 8 * (80 * (T : ℝ)) ^ 2 * ε⁻¹ ^ 2 * ((p + 6) * Real.log (n : ℝ)) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    positivity
  rw [hm_cast]
  exact max_le (by linarith) (by linarith)

/-! ### Section 2: Static product probability space and Algorithm 3 execution -/

/-- Randomness for one block `b ∈ {0, ..., B - 1}` of Algorithm 3: an `ApproxQuadSpace` run plus
`T` independent `m × d` Gaussian JL reset matrices `G^(0), ..., G^(T-1)`. -/
abbrev LazyBlockSpace (n d T m k r_c k_c L_c : ℕ) : Type :=
  ApproxQuadSpace n d T k r_c k_c L_c × (Fin T → Matrix (Fin m) (Fin d) ℝ)

/-- Static product probability measure for one block of Algorithm 3. -/
noncomputable def lazyBlockMeasure (n d T m k r_c k_c L_c : ℕ) :
    Measure (LazyBlockSpace n d T m k r_c k_c L_c) :=
  (approxQuadMeasure n d T k r_c k_c L_c).prod
    (Measure.pi fun _ : Fin T ↦ gaussianMatMeasure m d)

theorem lazyBlockMeasure_eq (n d T m k r_c k_c L_c : ℕ) :
    lazyBlockMeasure n d T m k r_c k_c L_c =
      (approxQuadMeasure n d T k r_c k_c L_c).prod
        (Measure.pi fun _ : Fin T ↦ gaussianMatMeasure m d) := by rfl

theorem isProbabilityMeasure_lazyBlockMeasure (n d T m k r_c k_c L_c : ℕ) :
    IsProbabilityMeasure (lazyBlockMeasure n d T m k r_c k_c L_c) := by
  have := isProbabilityMeasure_approxQuadMeasure n d T k r_c k_c L_c
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin T ↦ gaussianMatMeasure m d) :=
    Measure.pi.instIsProbabilityMeasure _
  unfold lazyBlockMeasure
  infer_instance

/-- Complete static product probability space for all `B = lazyB p ε` blocks of Algorithm 3. -/
abbrev LazyJohnSpace (p ε : ℝ) (n d : ℕ) : Type :=
  Fin (lazyB p ε) →
    LazyBlockSpace n d (lazyT p n d) (lazyJLDim p ε n d)
      (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4))
      (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
      (coarseDepth lazyθ₀)

/-- Static product probability measure on `LazyJohnSpace p ε n d`. -/
noncomputable def lazyJohnMeasure (p ε : ℝ) (n d : ℕ) : Measure (LazyJohnSpace p ε n d) :=
  Measure.pi fun _ : Fin (lazyB p ε) ↦
    lazyBlockMeasure n d (lazyT p n d) (lazyJLDim p ε n d)
      (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4))
      (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
      (coarseDepth lazyθ₀)

theorem lazyJohnMeasure_eq (p ε : ℝ) (n d : ℕ) :
    lazyJohnMeasure p ε n d =
      Measure.pi fun _ : Fin (lazyB p ε) ↦
        lazyBlockMeasure n d (lazyT p n d) (lazyJLDim p ε n d)
          (blowUpDof lazyθ (lazySubP p + 4))
          (coarseBranch lazyθ₁ (lazySubP p + 4))
          (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
          (coarseDepth lazyθ₀) := by rfl

theorem isProbabilityMeasure_lazyJohnMeasure (p ε : ℝ) (n d : ℕ) :
    IsProbabilityMeasure (lazyJohnMeasure p ε n d) := by
  have := isProbabilityMeasure_lazyBlockMeasure n d (lazyT p n d) (lazyJLDim p ε n d)
    (blowUpDof lazyθ (lazySubP p + 4))
    (coarseBranch lazyθ₁ (lazySubP p + 4))
    (blowUpDof lazyθ₁ (lazySubP p + 4 + 4))
    (coarseDepth lazyθ₀)
  unfold lazyJohnMeasure
  exact Measure.pi.instIsProbabilityMeasure _

/-- Repaired Line 578 weights within one block of Algorithm 3,
computed from a single batched fast rectangular matrix multiplication `alg` applied to
`A * stackResetMat Q G` and retaining the initial block weight factor `w_start i`. -/
noncomputable def lazyBlockWeights {n d T m : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (T * m)) (w_start : Fin n → ℝ)
    (blk : LazyBlockSpace n d T m (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4))
      (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)) :
    Fin (T + 1) → Fin n → ℝ := fun t i ↦
  let Q := approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_start blk.1
  let Y := decodeMat (alg.prog.eval (encodeMatPair A (stackResetMat (fun j ↦ Q j.castSucc) blk.2)))
  w_start i * ∏ j : Fin t.val,
    ((∑ r : Fin m, (Y i (finProdFinEquiv (⟨j.val, by omega⟩, r))) ^ 2) / (m : ℝ))

/-- Algebraic identity equating `lazyBlockWeights` with the direct Gaussian JL quadratic product
(using `alg.correct` via `mul_stackResetMat_row_norm_sq`). -/
theorem lazyBlockWeights_eq_jl_prod {n d T m : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (T * m)) (w_start : Fin n → ℝ)
    (blk : LazyBlockSpace n d T m (blowUpDof lazyθ (lazySubP p + 4))
      (coarseBranch lazyθ₁ (lazySubP p + 4))
      (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀))
    (t : Fin (T + 1)) (i : Fin n) :
    let Q := approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A w_start blk.1
    lazyBlockWeights p ε A alg w_start blk t i =
      w_start i * ∏ j : Fin t.val,
        (((blk.2 ⟨j.val, by omega⟩ *ᵥ
            (CFC.sqrt (Q ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
          (blk.2 ⟨j.val, by omega⟩ *ᵥ
            (CFC.sqrt (Q ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ)) := by
  intro Q
  unfold lazyBlockWeights
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_stackResetMat_row_norm_sq A (fun r : Fin T ↦ Q r.castSucc) blk.2 alg i
    ⟨j.val, by omega⟩]
  rfl

/-- Starting weight vector `w̃^(b, 0)` at the beginning of block `b ≤ B` of Algorithm 3. -/
noncomputable def lazyStartWeight {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) : (b : ℕ) → b ≤ lazyB p ε → Fin n → ℝ
  | 0, _ => fun _ ↦ (d : ℝ) / (n : ℝ)
  | b + 1, hb =>
      lazyBlockWeights p ε A alg
        (lazyStartWeight p ε A alg ω b (Nat.le_of_succ_le hb))
        (ω ⟨b, hb⟩)
        (Fin.last (lazyT p n d))

theorem lazyStartWeight_zero {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (h0 : 0 ≤ lazyB p ε) :
    lazyStartWeight p ε A alg ω 0 h0 = fun _ ↦ (d : ℝ) / (n : ℝ) := by rfl

theorem lazyStartWeight_succ {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (b : ℕ) (hb : b + 1 ≤ lazyB p ε) :
    lazyStartWeight p ε A alg ω (b + 1) hb =
      lazyBlockWeights p ε A alg
        (lazyStartWeight p ε A alg ω b (Nat.le_of_succ_le hb))
        (ω ⟨b, hb⟩)
        (Fin.last (lazyT p n d)) := by rfl

/-- Adaptivity: `lazyStartWeight` at block `b` depends only on blocks `r < b`. -/
theorem lazyStartWeight_congr {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    {ω₁ ω₂ : LazyJohnSpace p ε n d} :
    ∀ (b : ℕ) (hb : b ≤ lazyB p ε),
      (∀ (r : ℕ) (hr : r < b), ω₁ ⟨r, by omega⟩ = ω₂ ⟨r, by omega⟩) →
      lazyStartWeight p ε A alg ω₁ b hb = lazyStartWeight p ε A alg ω₂ b hb
  | 0, _, _ => rfl
  | b + 1, hb, h => by
      have hih := lazyStartWeight_congr p ε A alg b (Nat.le_of_succ_le hb)
        (fun r hr ↦ h r (Nat.lt_succ_of_lt hr))
      have hb_eq := h b (Nat.lt_succ_self b)
      unfold lazyStartWeight
      rw [hih, hb_eq]

/-- Main-regime output matrix of Algorithm 3: the `(1 + ε/30)⁻¹ (1 + ε/20)⁻¹`-normalized average
of the `B * T` approximate quadratics `Q̃^(b, t)` (`0 ≤ b < B`, `0 ≤ t < T`), computed in
`O(B T d^2)` arithmetic operations without forming `Aᵀ W̃ A`. -/
noncomputable def lazyMainOutput {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 + ε / 30)⁻¹ * ((1 + ε / 20)⁻¹ / ((lazyB p ε * lazyT p n d : ℕ) : ℝ))) •
    ∑ b : Fin (lazyB p ε), ∑ t : Fin (lazyT p n d),
      approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
        (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t.castSucc

/-- Main-regime total arithmetic operation count of Algorithm 3 across all `B` blocks. -/
noncomputable def lazyMainOps {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) : ℕ :=
  let B := lazyB p ε
  let T := lazyT p n d
  let m := lazyJLDim p ε n d
  (∑ b : Fin B,
    approxQuadTotalOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
      (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1) +
  B * alg.prog.numOps +
  B * (T * (2 * d * d * d + 2 * d * d * m) + 2 * n * T * m + n * T) +
  B * T * (d * d) + d * d

/-- Complete output matrix of Algorithm 3 (`alg:john-ellipsoid`), dispatching to deterministic exact
`streamingOutput` in the bounded/ultra-high-accuracy fallback regime `lazyIsFallback p ε n`. -/
noncomputable def lazyJohnOutput {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) : Matrix (Fin d) (Fin d) ℝ :=
  let _ : Decidable (lazyIsFallback p ε n) := Classical.propDecidable _
  if lazyIsFallback p ε n then
    streamingOutput (List.ofFn fun i : Fin n ↦ A i) (lazyFallbackT ε n d)
  else
    lazyMainOutput p ε A alg ω

/-- Complete arithmetic operation count of Algorithm 3 (`alg:john-ellipsoid`). -/
noncomputable def lazyJohnOps {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) : ℕ :=
  let _ : Decidable (lazyIsFallback p ε n) := Classical.propDecidable _
  if lazyIsFallback p ε n then
    let T_s := lazyFallbackT ε n d
    T_s * (n * ((2 * T_s + 3) * (d * d) + 2 * T_s * d + T_s + 2) + 2 * d * d * d) + d * d
  else
    lazyMainOps p ε A alg ω

theorem lazyMainOutput_eq {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) :
    lazyMainOutput p ε A alg ω =
      ((1 + ε / 30)⁻¹ * ((1 + ε / 20)⁻¹ / ((lazyB p ε * lazyT p n d : ℕ) : ℝ))) •
        ∑ b : Fin (lazyB p ε), ∑ t : Fin (lazyT p n d),
          approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
            (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1 t.castSucc := by rfl

theorem lazyMainOps_eq {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) :
    let B := lazyB p ε
    let T := lazyT p n d
    let m := lazyJLDim p ε n d
    lazyMainOps p ε A alg ω =
      (∑ b : Fin B,
        approxQuadTotalOps lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A
          (lazyStartWeight p ε A alg ω b.val (Nat.le_of_lt b.isLt)) (ω b).1) +
      B * alg.prog.numOps +
      B * (T * (2 * d * d * d + 2 * d * d * m) + 2 * n * T * m + n * T) +
      B * T * (d * d) + d * d := by rfl

theorem lazyJohnOutput_of_fallback {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (hfb : lazyIsFallback p ε n) :
    lazyJohnOutput p ε A alg ω =
      streamingOutput (List.ofFn fun i : Fin n ↦ A i) (lazyFallbackT ε n d) := by
  unfold lazyJohnOutput; exact ite_eq_left hfb

theorem lazyJohnOutput_of_not_fallback {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (hfb : ¬ lazyIsFallback p ε n) :
    lazyJohnOutput p ε A alg ω = lazyMainOutput p ε A alg ω := by
  unfold lazyJohnOutput; exact ite_eq_right hfb

theorem lazyJohnOps_of_fallback {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (hfb : lazyIsFallback p ε n) :
    let T_s := lazyFallbackT ε n d
    lazyJohnOps p ε A alg ω =
      T_s * (n * ((2 * T_s + 3) * (d * d) + 2 * T_s * d + T_s + 2) + 2 * d * d * d) + d * d := by
  unfold lazyJohnOps; exact ite_eq_left hfb

theorem lazyJohnOps_of_not_fallback {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d))
    (ω : LazyJohnSpace p ε n d) (hfb : ¬ lazyIsFallback p ε n) :
    lazyJohnOps p ε A alg ω = lazyMainOps p ε A alg ω := by
  unfold lazyJohnOps; exact ite_eq_right hfb

/-! ### Section 3: Joint measurability of `lazyBlockWeights` and `lazyStartWeight` -/

/-- Helper: measurability of `w ↦ weightedGram A w`. -/
theorem measurable_weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun w : Fin n → ℝ ↦ weightedGram A w) := by
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
  have hrew : (fun w : Fin n → ℝ ↦ weightedGram A w r c) =
      fun w ↦ ∑ i : Fin n, w i * (A i r * A i c) := by
    funext w
    rw [weightedGram_eq, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    ring
  rw [hrew]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const

/-- Joint measurability of `lazyBlockWeights` in `(w_start, blk)`. -/
theorem measurable_lazyBlockWeights {n d T m : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (T * m)) (t : Fin (T + 1)) :
    Measurable (fun x : (Fin n → ℝ) × LazyBlockSpace n d T m
        (blowUpDof lazyθ (lazySubP p + 4))
        (coarseBranch lazyθ₁ (lazySubP p + 4))
        (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀) ↦
      lazyBlockWeights p ε A alg x.1 x.2 t) := by
  let Dom := (Fin n → ℝ) × LazyBlockSpace n d T m
    (blowUpDof lazyθ (lazySubP p + 4))
    (coarseBranch lazyθ₁ (lazySubP p + 4))
    (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀)
  refine Measurable.of_eval fun i ↦ ?_
  have hrew : (fun x : Dom ↦ lazyBlockWeights p ε A alg x.1 x.2 t i) =
      fun x ↦ x.1 i * ∏ j : Fin t.val,
        (((x.2.2 ⟨j.val, by omega⟩ *ᵥ
            (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A x.1 x.2.1
              ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
          (x.2.2 ⟨j.val, by omega⟩ *ᵥ
            (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A x.1 x.2.1
              ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i))) / (m : ℝ)) := by
    funext x
    exact lazyBlockWeights_eq_jl_prod p ε A alg x.1 x.2 t i
  rw [hrew]
  refine ((measurable_pi_apply i).comp measurable_fst).mul ?_
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  have hm_Q : Measurable (fun x : Dom ↦
      approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A x.1 x.2.1 ⟨j.val, by omega⟩) :=
    (measurable_approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A ⟨j.val, by omega⟩).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_sqrt : Measurable (fun x : Dom ↦
      CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A x.1 x.2.1
        ⟨j.val, by omega⟩).covariancePseudoInverse) :=
    (measurable_sqrt_covariancePseudoInverse d).comp hm_Q
  have hm_G : Measurable (fun x : Dom ↦ x.2.2 ⟨j.val, by omega⟩) :=
    (measurable_pi_apply (⟨j.val, by omega⟩ : Fin T)).comp (measurable_snd.comp measurable_snd)
  have hm_coord : ∀ r : Fin m, Measurable (fun x : Dom ↦
      (x.2.2 ⟨j.val, by omega⟩ *ᵥ
        (CFC.sqrt (approxQuadQ lazyθ lazyθ₀ lazyθ₁ (lazySubP p) (ε / 80) A x.1 x.2.1
          ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ A i)) r) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact ((measurable_matrix_entry r k).comp hm_G).mul
      (Finset.measurable_sum _ fun c _ ↦
        ((measurable_matrix_entry k c).comp hm_sqrt).mul measurable_const)
  exact (Finset.measurable_sum _ fun r _ ↦ (hm_coord r).mul (hm_coord r)).div_const (m : ℝ)

/-- Measurability of `lazyStartWeight` on `LazyJohnSpace` for every block `b ≤ B`. -/
theorem measurable_lazyStartWeight {n d : ℕ} (p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (alg : MatMulAlgorithm n d (lazyT p n d * lazyJLDim p ε n d)) :
    ∀ (b : ℕ) (hb : b ≤ lazyB p ε),
      Measurable (fun ω : LazyJohnSpace p ε n d ↦ lazyStartWeight p ε A alg ω b hb)
  | 0, _ => measurable_const
  | b + 1, hb => by
      let fstep : LazyJohnSpace p ε n d →
          (Fin n → ℝ) × LazyBlockSpace n d (lazyT p n d) (lazyJLDim p ε n d)
            (blowUpDof lazyθ (lazySubP p + 4))
            (coarseBranch lazyθ₁ (lazySubP p + 4))
            (blowUpDof lazyθ₁ (lazySubP p + 4 + 4)) (coarseDepth lazyθ₀) :=
        fun ω ↦ (lazyStartWeight p ε A alg ω b (Nat.le_of_succ_le hb), ω ⟨b, hb⟩)
      have hfstep : Measurable fstep :=
        (measurable_lazyStartWeight p ε A alg b (Nat.le_of_succ_le hb)).prodMk
          (measurable_pi_apply (⟨b, hb⟩ : Fin (lazyB p ε)))
      have hrew : (fun ω : LazyJohnSpace p ε n d ↦ lazyStartWeight p ε A alg ω (b + 1) hb) =
          (fun y ↦ lazyBlockWeights p ε A alg y.1 y.2 (Fin.last (lazyT p n d))) ∘ fstep := rfl
      rw [hrew]
      exact (measurable_lazyBlockWeights p ε A alg (Fin.last (lazyT p n d))).comp hfstep


end

end Papers.arxiv_2501_01801
