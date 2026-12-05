module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Arul
   Joseph Gnanaprakasam, "Stability of quadratic functional equation in modular spaces",
   arXiv:2505.07822, https://arxiv.org/abs/2505.07822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.Quadratic
public import PaperLib.Analysis.ModularSpace.Basic
public import Papers.arxiv_2505_07822.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Stability of the Three-Variable Quadratic Equation in Δ₂ Modular Spaces

This module formalizes the core direct-method stability theory in Section 3 of Abderrahman Baza,
Mohamed Rossafi, and Arul Joseph Gnanaprakasam, "Stability of quadratic functional equation in
modular spaces" (`arXiv:2505.07822`), proved under standard Lean axioms on canonical
`FunctionModular` carriers via the dyadic sequence `n ↦ 4 ^ n • φ (2⁻ⁿ • x)`.

## Main declarations

- `Papers.arxiv_2505_07822.modularSeriesDelta2`, `modularSeriesDelta2_def`,
  `modularSeriesDelta2_apply`, `modularSeriesDelta2_nonneg`: dyadic $\Delta_2$ control series
  $\sum_{j=1}^{\infty} (\tau^3 / 2)^j \alpha(2^{-j} x, 2^{-j} y, 2^{-j} z)$.
- `Papers.arxiv_2505_07822.norm_inv_two_pow_smul_rpow`, `tau_cube_div_two_lt_two_rpow`,
  `tau_cube_lt_two_rpow_add_one`, `summable_modularSeriesDelta2_rpow`,
  `modularSeriesDelta2_rpow_apply`, `modularSeriesDelta2_rpow`,
  `modularSeriesDelta2_rpow_self_self_zero`: closed-form evaluations for $r$-homogeneous norm
  majorants when $r > \log_2(\tau^3 / 2)$.
- `Papers.arxiv_2505_07822.isQuadraticMap_eq_of_delta2_bound`: uniqueness of quadratic
  approximations under a decaying $\Delta_2$ modular error bound.
- `Papers.arxiv_2505_07822.theorem3_1_general`, `theorem3_1_even`, `theorem3_1_real_general`:
  existence, uniqueness, modular error bound, and $\rho$-limit formula on `FunctionModular` and
  on finite real-valued convex modulars (`IsRealConvexModular`).

## Source correspondence

- `main.tex` (Section 3, lines 295–403):
  - `\eqref{Eq-12}` (`lines 301–303`): `modularSeriesDelta2`, `modularSeriesDelta2_def`,
    `modularSeriesDelta2_apply`, `modularSeriesDelta2_nonneg`,
    `summable_modularSeriesDelta2_rpow`, `modularSeriesDelta2_rpow_apply`,
    `modularSeriesDelta2_rpow`, `modularSeriesDelta2_rpow_self_self_zero`.
  - Theorem 3.1 (`\label{Theorem3.1}`, `lines 296–403`): `isQuadraticMap_eq_of_delta2_bound`,
    `theorem3_1_general`, `theorem3_1_even`, `theorem3_1_real_general`.

## Formalization Notes

1. **Evaluation triple in Theorem 3.1 (`main.tex:316, 322–323`)**: Setting `x = y` and `z = 0` in
   `\eqref{Eq-14}` yields `φ (2 • x) - 3 • φ x - φ (-x)`, equaling `φ (2 • x) - 4 • φ x` only when
   `φ` is even, and replacing `x` by `x / 2` gives `(x / 2, x / 2, 0)` rather than `(x / 2, x / 2,
   x / 2)`. Evaluating unconditionally at `(x, 0, x)` yields `(1 / (2 * τ)) * modularSeriesDelta2
   𝕜X τ α x 0 x` (`theorem3_1_general`), while evenness gives `(x, x, 0)` (`theorem3_1_even`).
2. **Dyadic exponent in `\eqref{Eq-13}` (`main.tex:306`)**: The third argument prints `z / 2 ^ 2`
   instead of `z / 2 ^ n` (used at `main.tex:365`); repaired to `((2⁻¹ : 𝕜X) ^ n) • z`.
-/

public section

namespace Papers.arxiv_2505_07822

open Filter FunctionalEquation FunctionModular
open scoped ENNReal Topology

/-! ### Dyadic Series Majorant under the Δ₂-Condition -/

section SeriesMajorant

/-- Dyadic $\Delta_2$-weighted control series
$\sum_{j=0}^{\infty} (\tau^3 / 2)^{j+1} \alpha(2^{-(j+1)} x, 2^{-(j+1)} y, 2^{-(j+1)} z)$. -/
noncomputable def modularSeriesDelta2 (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X] [AddCommGroup X]
    [Module 𝕜X X] (τ : ℝ) (α : X → X → X → ℝ) (x y z : X) : ℝ :=
  ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
    α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y) (((2⁻¹ : 𝕜X) ^ (j + 1)) • z)
/-- Function-level definitional equality for `Papers.arxiv_2505_07822.modularSeriesDelta2`. -/
theorem modularSeriesDelta2_def (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X] [AddCommGroup X]
    [Module 𝕜X X] (τ : ℝ) (α : X → X → X → ℝ) :
    modularSeriesDelta2 𝕜X τ α = fun x y z ↦ ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y)
        (((2⁻¹ : 𝕜X) ^ (j + 1)) • z) := by rfl
/-- Pointwise evaluation formula for `Papers.arxiv_2505_07822.modularSeriesDelta2`. -/
@[simp, grind =] theorem modularSeriesDelta2_apply (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X]
    [AddCommGroup X] [Module 𝕜X X] (τ : ℝ) (α : X → X → X → ℝ) (x y z : X) :
    modularSeriesDelta2 𝕜X τ α x y z = ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y)
        (((2⁻¹ : 𝕜X) ^ (j + 1)) • z) := by rfl
/-- Nonnegativity of `modularSeriesDelta2` when `0 ≤ τ` and `α` is pointwise nonnegative. -/
theorem modularSeriesDelta2_nonneg (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X] [AddCommGroup X]
    [Module 𝕜X X] {τ : ℝ} (hτ : 0 ≤ τ) {α : X → X → X → ℝ}
    (hα : ∀ a b c : X, 0 ≤ α a b c) (x y z : X) :
    0 ≤ modularSeriesDelta2 𝕜X τ α x y z :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hα _ _ _)
/-- Exponential reformulation `τ ^ 3 / 2 < 2 ^ r` of `Real.logb 2 (τ ^ 3 / 2) < r` for `0 < τ`. -/
theorem tau_cube_div_two_lt_two_rpow {τ r : ℝ} (hτ : 0 < τ)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) : τ ^ 3 / 2 < (2 : ℝ) ^ r :=
  (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr)
/-- Exponential reformulation `τ ^ 3 < 2 ^ (r + 1)` of `Real.logb 2 (τ ^ 3 / 2) < r` for
`0 < τ`. -/
theorem tau_cube_lt_two_rpow_add_one {τ r : ℝ} (hτ : 0 < τ)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) : τ ^ 3 < (2 : ℝ) ^ (r + 1) := by
  have hlt := tau_cube_div_two_lt_two_rpow hτ hr
  rw [Real.rpow_add two_pos, Real.rpow_one]; linarith

section RpowSeries
variable (𝕜X : Type*) {X : Type*} [RCLike 𝕜X] [SeminormedAddCommGroup X] [NormedSpace 𝕜X X]

/-- Dyadic inverse-power norm scaling identity
`‖((2⁻¹ : 𝕜X) ^ j) • x‖ ^ r = ((2 : ℝ) ^ r)⁻¹ ^ j * ‖x‖ ^ r`. -/
theorem norm_inv_two_pow_smul_rpow (j : ℕ) (x : X) (r : ℝ) :
    ‖((2⁻¹ : 𝕜X) ^ j) • x‖ ^ r = ((2 : ℝ) ^ r)⁻¹ ^ j * ‖x‖ ^ r := by
  have hnorm2 : ‖(2⁻¹ : 𝕜X)‖ = (2 : ℝ)⁻¹ := by
    rw [← RCLike.ofReal_ofNat, ← RCLike.ofReal_inv, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num)]
  rw [norm_smul, norm_pow, hnorm2, Real.mul_rpow (by positivity) (norm_nonneg x),
    ← Real.rpow_natCast (2⁻¹ : ℝ) j, ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) r,
    Real.rpow_mul (by positivity), Real.rpow_natCast, Real.inv_rpow (by norm_num)]

private lemma delta2_rpow_series_term_eq (τ θ r : ℝ) (x y z : X) :
    (fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * (θ * (‖((2⁻¹ : 𝕜X) ^ (j + 1)) • x‖ ^ r +
        ‖((2⁻¹ : 𝕜X) ^ (j + 1)) • y‖ ^ r + ‖((2⁻¹ : 𝕜X) ^ (j + 1)) • z‖ ^ r))) =
      (fun j : ℕ ↦ (τ ^ 3 / (2 : ℝ) ^ (r + 1)) ^ j *
        (τ ^ 3 / (2 : ℝ) ^ (r + 1) * (θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r)))) := by
  ext j
  have h2r : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have h2ne : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
  rw [norm_inv_two_pow_smul_rpow 𝕜X (j + 1) x r, norm_inv_two_pow_smul_rpow 𝕜X (j + 1) y r,
    norm_inv_two_pow_smul_rpow 𝕜X (j + 1) z r, h2r, div_pow (τ ^ 3) 2 (j + 1),
    div_pow (τ ^ 3) (2 * (2 : ℝ) ^ r) j, mul_pow 2 ((2 : ℝ) ^ r) j, inv_pow ((2 : ℝ) ^ r) (j + 1)]
  field_simp [h2ne]; ring

/-- Summability of the `r`-homogeneous norm majorant series whenever `0 < τ` and
`Real.logb 2 (τ ^ 3 / 2) < r`. -/
theorem summable_modularSeriesDelta2_rpow {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) {r : ℝ}
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) (x y z : X) :
    Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) *
      (θ * (‖((2⁻¹ : 𝕜X) ^ (j + 1)) • x‖ ^ r + ‖((2⁻¹ : 𝕜X) ^ (j + 1)) • y‖ ^ r +
        ‖((2⁻¹ : 𝕜X) ^ (j + 1)) • z‖ ^ r)) := by
  rw [delta2_rpow_series_term_eq 𝕜X τ θ r x y z]
  exact (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (Real.rpow_pos_of_pos two_pos (r + 1))).mpr
      (tau_cube_lt_two_rpow_add_one hτ hr))).mul_right _
/-- Closed-form evaluation of `modularSeriesDelta2` for `θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)` at an
arbitrary triple `(x, y, z)` when `0 < τ` and `Real.logb 2 (τ ^ 3 / 2) < r`. -/
theorem modularSeriesDelta2_rpow_apply {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) {r : ℝ}
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) (x y z : X) :
    modularSeriesDelta2 𝕜X τ (fun a b c : X ↦ θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)) x y z =
      θ * τ ^ 3 * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r) / ((2 : ℝ) ^ (r + 1) - τ ^ 3) := by
  have hlt := tau_cube_lt_two_rpow_add_one hτ hr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := Real.rpow_pos_of_pos two_pos (r + 1)
  rw [modularSeriesDelta2_apply, delta2_rpow_series_term_eq 𝕜X τ θ r x y z, tsum_mul_right,
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one h2pos).mpr hlt)]
  field_simp [h2pos.ne', sub_ne_zero.mpr hlt.ne']
/-- Closed-form evaluation of `modularSeriesDelta2` for `θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)` at
`(x, 0, x)` when `0 < τ`, `0 < r`, and `Real.logb 2 (τ ^ 3 / 2) < r`. -/
theorem modularSeriesDelta2_rpow {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) (x : X) :
    modularSeriesDelta2 𝕜X τ (fun a b c : X ↦ θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)) x 0 x =
      2 * θ * τ ^ 3 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3) := by
  rw [modularSeriesDelta2_rpow_apply 𝕜X hτ θ hr x 0 x, norm_zero, Real.zero_rpow hr0.ne']; ring
/-- Closed-form evaluation of `modularSeriesDelta2` for `θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)` at
`(x, x, 0)` when `0 < τ`, `0 < r`, and `Real.logb 2 (τ ^ 3 / 2) < r`. -/
theorem modularSeriesDelta2_rpow_self_self_zero {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr : Real.logb 2 (τ ^ 3 / 2) < r) (x : X) :
    modularSeriesDelta2 𝕜X τ (fun a b c : X ↦ θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)) x x 0 =
      2 * θ * τ ^ 3 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3) := by
  rw [modularSeriesDelta2_rpow_apply 𝕜X hτ θ hr x x 0, norm_zero, Real.zero_rpow hr0.ne']; ring

end RpowSeries
end SeriesMajorant

/-! ### Direct-Method Helpers under the Δ₂-Condition -/

section DirectMethodHelpers

private lemma sum_inv_two_pow_le_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', show (∑ j ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (j + 2)) =
      (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (j + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']]
    linarith
private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun m : ℕ ↦ ∑' j : ℕ, f (j + m)) atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ ∑' j : ℕ, f (j + m)) =
      fun m : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range m, f j := by
    ext m; linarith [hf.sum_add_tsum_nat_add m]
  rw [heq]; simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub hf.hasSum.tendsto_sum_nat
private lemma half_smul_two_smul {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    (v : Y) : (RCLike.ofReal (1 / 2) : 𝕜) • ((2 : 𝕜) • v) = v := by
  rw [smul_smul, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat,
    one_div_mul_cancel (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
private lemma two_smul_inv_two_smul (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X] [CharZero 𝕜X]
    [AddCommGroup X] [Module 𝕜X X] (x : X) : 2 • ((2⁻¹ : 𝕜X) • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜X 2 ((2⁻¹ : 𝕜X) • x), Nat.cast_ofNat, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : 𝕜X) ≠ 0), one_smul]
private lemma two_pow_smul_inv_two_pow_smul (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X]
    [CharZero 𝕜X] [AddCommGroup X] [Module 𝕜X X] (n : ℕ) (x : X) :
    2 ^ n • (((2⁻¹ : 𝕜X) ^ n) • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜X (2 ^ n), Nat.cast_pow, Nat.cast_ofNat, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : 𝕜X) ≠ 0)), one_smul]
private lemma inv_two_pow_smul_mul {𝕜X X : Type*} [DivisionRing 𝕜X] [AddCommGroup X]
    [Module 𝕜X X] (j k : ℕ) (x : X) :
    ((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ k) • x) = ((2⁻¹ : 𝕜X) ^ (j + k)) • x := by
  rw [smul_smul, ← pow_add]
private lemma four_pow_smul_quadratic (𝕜X 𝕜 : Type*) {X Y : Type*} [DivisionRing 𝕜X]
    [CharZero 𝕜X] [AddCommGroup X] [Module 𝕜X X] [DivisionRing 𝕜] [CharZero 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {f : X → Y} (hf : IsQuadraticMap f) (n : ℕ) (x : X) :
    (4 : 𝕜) ^ n • f (((2⁻¹ : 𝕜X) ^ n) • x) = f x := by
  have h1 := hf.map_two_pow_smul_of_module 𝕜 n (((2⁻¹ : 𝕜X) ^ n) • x)
  rwa [two_pow_smul_inv_two_pow_smul 𝕜X n x, ← Nat.cast_smul_eq_nsmul 𝕜 (4 ^ n), Nat.cast_pow,
    Nat.cast_ofNat, eq_comm] at h1
private lemma hasDelta2_four_pow_smul_le {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (hΔ : ρ.HasDelta2 τ) (m : ℕ) {u : Y} (hu : u ∈ ρ.space) :
    ρ ((4 : 𝕜) ^ m • u) ≤ ENNReal.ofReal (τ ^ (2 * m)) * ρ u := by
  rw [show (4 : 𝕜) ^ m = (2 : 𝕜) ^ (2 * m) by rw [pow_mul]; norm_num,
    ENNReal.ofReal_pow hΔ.pos.le]
  exact hasDelta2_pow_two_smul_le hΔ (2 * m) hu

private lemma tendsto_tau_pow_mul_tsum_shift (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X]
    [AddCommGroup X] [Module 𝕜X X] {τ : ℝ} (hτ : 0 < τ) (hτ2 : 2 ≤ τ) {β : X → ℝ}
    (hβ_nn : ∀ t : X, 0 ≤ β t)
    (hβ_sum : ∀ t : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • t))
    (x : X) :
    Filter.Tendsto (fun m : ℕ ↦ τ ^ (2 * m) * ∑' j : ℕ,
      (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ m) • x))) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun j ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)
  have hnn : ∀ m : ℕ, 0 ≤ τ ^ (2 * m) * ∑' j : ℕ,
      (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ m) • x)) := fun m ↦
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hβ_nn _))
  have hle : ∀ m : ℕ, τ ^ (2 * m) * ∑' j : ℕ,
      (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ m) • x)) ≤
      ∑' j : ℕ, f (j + m) := fun m ↦ by
    have heq : τ ^ (2 * m) * (∑' j : ℕ,
        (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ m) • x))) =
        (2 / τ) ^ m * ∑' j : ℕ, f (j + m) := by
      rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
      dsimp only [f]; rw [inv_two_pow_smul_mul j m x, ← mul_assoc, ← mul_assoc]; congr 1
      rw [show j + m + 1 = (j + 1) + m by omega, pow_add (τ ^ 3 / 2) (j + 1) m,
        mul_left_comm ((2 / τ) ^ m) ((τ ^ 3 / 2) ^ (j + 1)), ← mul_pow, pow_mul,
        show 2 / τ * (τ ^ 3 / 2) = τ ^ 2 by field_simp [hτ.ne'], mul_comm]
    have h2tau : (2 / τ) ^ m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hτ).mpr hτ2)
    rw [heq]; simpa only [one_mul] using mul_le_mul_of_nonneg_right h2tau
      (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hβ_nn _))
  exact squeeze_zero hnn hle (tendsto_tsum_tail_zero (hβ_sum x))

section StepHelpers

variable (𝕜X : Type*) {X 𝕜 Y : Type*} [DivisionRing 𝕜X] [AddCommGroup X]
  [Module 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

private lemma dyadic_delta2_step_bound {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {φ : X → Y} (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hφ_step : ∀ x : X, ρ (4 • φ ((2⁻¹ : 𝕜X) • x) - φ x) ≤ ENNReal.ofReal (β x))
    (n : ℕ) (x : X) :
    ρ ((4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x) - φ x) ≤ ENNReal.ofReal
      ((1 / τ ^ 2) * ∑ j ∈ Finset.range n, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)) := by
  have htau : 0 < τ := hΔ.pos
  let w : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1)
  let d : ℕ → Y := fun j ↦ 4 • φ (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) - φ (((2⁻¹ : 𝕜X) ^ j) • x)
  let u : ℕ → Y := fun j ↦ (2 : 𝕜) ^ (3 * j + 1) • d j
  have htele : (∑ j ∈ Finset.range n, (RCLike.ofReal (w j) : 𝕜) • u j) =
      (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x) - φ x := by
    have hterm : ∀ j : ℕ, (RCLike.ofReal (w j) : 𝕜) • u j =
        (4 : 𝕜) ^ (j + 1) • φ (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) -
          (4 : 𝕜) ^ j • φ (((2⁻¹ : 𝕜X) ^ j) • x) := fun j ↦ by
      have hw : (RCLike.ofReal (w j) : 𝕜) = ((2 : 𝕜)⁻¹) ^ (j + 1) := by
        dsimp only [w]; rw [RCLike.ofReal_pow, RCLike.ofReal_inv, RCLike.ofReal_ofNat]
      have h4j : ((2 : 𝕜)⁻¹) ^ (j + 1) * (2 : 𝕜) ^ (3 * j + 1) = (4 : 𝕜) ^ j := by
        rw [show 3 * j + 1 = (j + 1) + 2 * j by omega, pow_add (2 : 𝕜) (j + 1) (2 * j),
          ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (j + 1) (by norm_num : (2 : 𝕜) ≠ 0)),
          one_mul, pow_mul]; norm_num
      dsimp only [u, d]
      rw [hw, smul_smul, h4j, smul_sub, ← Nat.cast_smul_eq_nsmul 𝕜 4, Nat.cast_ofNat, smul_smul,
        ← pow_succ (4 : 𝕜) j]
    simp_rw [hterm]
    simpa only [pow_zero, one_smul] using
      Finset.sum_range_sub (fun j ↦ (4 : 𝕜) ^ j • φ (((2⁻¹ : 𝕜X) ^ j) • x)) n
  have hconv := ρ.map_sum_smul_le (Finset.range n) (fun _ _ ↦ by positivity)
    (sum_inv_two_pow_le_one n) u
  rw [htele] at hconv; refine hconv.trans ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun j _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hβ_nn _)))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hstep : ρ (d j) ≤ ENNReal.ofReal (β (((2⁻¹ : 𝕜X) ^ j) • x)) := by
    dsimp only [d]; rw [pow_succ', mul_smul]; exact hφ_step (((2⁻¹ : 𝕜X) ^ j) • x)
  have hd_mem : d j ∈ ρ.space := ρ.mem_space_of_ne_top (hstep.trans_lt ENNReal.ofReal_lt_top).ne
  have hpow_le := hasDelta2_pow_two_smul_le hΔ (3 * j + 1) hd_mem
  have hcoeff : w j * (τ ^ (3 * j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)) =
      (1 / τ ^ 2) * ((τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)) := by
    dsimp only [w]
    have hpow : τ ^ (3 * j + 1) * τ ^ 2 = (τ ^ 3) ^ (j + 1) := by
      rw [← pow_add, ← pow_mul, show 3 * (j + 1) = 3 * j + 1 + 2 by omega]
    rw [div_pow, inv_pow]; field_simp [htau.ne']; rw [mul_right_comm, hpow, mul_comm]
  calc ENNReal.ofReal (w j) * ρ (u j)
      ≤ ENNReal.ofReal (w j) *
          (ENNReal.ofReal (τ ^ (3 * j + 1)) * ENNReal.ofReal (β (((2⁻¹ : 𝕜X) ^ j) • x))) := by
        rw [ENNReal.ofReal_pow htau.le]; gcongr; exact hpow_le.trans (mul_le_mul_right hstep _)
    _ = ENNReal.ofReal ((1 / τ ^ 2) * ((τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x))) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg htau.le _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ w j), hcoeff]

private lemma isCauchySeq_delta2 {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) (hτ2 : 2 ≤ τ) {φ : X → Y} (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hβ_sum : ∀ x : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x))
    (hφ_step : ∀ x : X, ρ (4 • φ ((2⁻¹ : 𝕜X) • x) - φ x) ≤ ENNReal.ofReal (β x)) (x : X) :
    ρ.IsCauchySeq (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) := by
  have htau : 0 < τ := hΔ.pos
  rw [ρ.isCauchySeq_iff]; intro ε hε
  let g : ℕ → ℝ := fun m ↦ (1 / τ ^ 2) * (τ ^ (2 * m) * ∑' j : ℕ,
    (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ m) • x)))
  have htail : ∀ m n : ℕ, m ≤ n →
      ρ ((4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x) - (4 : 𝕜) ^ m • φ (((2⁻¹ : 𝕜X) ^ m) • x)) ≤
        ENNReal.ofReal (g m) := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    let y : X := ((2⁻¹ : 𝕜X) ^ m) • x
    let v : Y := (4 : 𝕜) ^ d • φ (((2⁻¹ : 𝕜X) ^ d) • y) - φ y
    have hfact : (4 : 𝕜) ^ (m + d) • φ (((2⁻¹ : 𝕜X) ^ (m + d)) • x) -
          (4 : 𝕜) ^ m • φ y = (4 : 𝕜) ^ m • v := by
      dsimp only [v, y]; rw [smul_sub, smul_smul, ← pow_add, add_comm m d, inv_two_pow_smul_mul]
    have h2 := dyadic_delta2_step_bound 𝕜X hΔ β hβ_nn hφ_step d y
    have h1 := hasDelta2_four_pow_smul_le hΔ m
      (ρ.mem_space_of_ne_top (h2.trans_lt ENNReal.ofReal_lt_top).ne)
    have hsum_le : (∑ j ∈ Finset.range d, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • y)) ≤
        ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • y) :=
      (hβ_sum y).sum_le_tsum (Finset.range d) fun _ _ ↦ mul_nonneg (by positivity) (hβ_nn _)
    have hreal_le : τ ^ (2 * m) * ((1 / τ ^ 2) *
        ∑ j ∈ Finset.range d, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • y)) ≤ g m := by
      dsimp only [g, y]; rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    rw [hfact]
    exact (h1.trans (mul_le_mul_right h2 _)).trans
      ((ENNReal.ofReal_mul (pow_nonneg htau.le _)).symm ▸ ENNReal.ofReal_le_ofReal hreal_le)
  have hlim_real : Filter.Tendsto g atTop (𝓝 0) := by
    simpa only [g, mul_zero] using (tendsto_const_nhds (x := 1 / τ ^ 2)).mul
      (tendsto_tau_pow_mul_tsum_shift 𝕜X htau hτ2 hβ_nn hβ_sum x)
  have hlim_enn : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (g m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_enn.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (htail m n hmn).trans_lt (hN m hm)
  · rw [ρ.map_sub_rev]; exact (htail n m hnm).trans_lt (hN n hn)

private lemma dist_limit_le_delta2_series {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {φ h : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hh_mem : ∀ x : X, h x ∈ ρ.space) (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hβ_sum : ∀ x : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x))
    (hφ_step : ∀ x : X, ρ (4 • φ ((2⁻¹ : 𝕜X) • x) - φ x) ≤ ENNReal.ofReal (β x))
    (htend : ∀ x : X,
      ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (h x)) (x : X) :
    ρ (φ x - h x) ≤ ENNReal.ofReal
      ((1 / (2 * τ)) * ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)) := by
  have htau : 0 < τ := hΔ.pos
  let u : ℕ → Y := fun n ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)
  have hu_mem : ∀ n : ℕ, u n ∈ ρ.space := fun n ↦ ρ.space.smul_mem _ (hφ_mem _)
  have hbound : ∀ n : ℕ, ρ (φ x - h x) ≤ ENNReal.ofReal
        ((1 / (2 * τ)) * ∑ j ∈ Finset.range n, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)) +
        ENNReal.ofReal (τ / 2) * ρ (u n - h x) := fun n ↦ by
    let S : ℝ := ∑ j ∈ Finset.range n, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • x)
    have hsplit : φ x - h x = (RCLike.ofReal (1 / 2) : 𝕜) • ((2 : 𝕜) • (φ x - u n)) +
        (RCLike.ofReal (1 / 2) : 𝕜) • ((2 : 𝕜) • (u n - h x)) := by
      rw [half_smul_two_smul, half_smul_two_smul]; abel
    have h1 : ρ ((2 : 𝕜) • (φ x - u n)) ≤ ENNReal.ofReal τ * ρ (u n - φ x) :=
      (hΔ.two_smul_le (ρ.space.sub_mem (hφ_mem x) (hu_mem n))).trans_eq (by rw [ρ.map_sub_rev])
    have h2 : ρ ((2 : 𝕜) • (u n - h x)) ≤ ENNReal.ofReal τ * ρ (u n - h x) :=
      hΔ.two_smul_le (ρ.space.sub_mem (hu_mem n) (hh_mem x))
    have hstep : ρ (u n - φ x) ≤ ENNReal.ofReal ((1 / τ ^ 2) * S) :=
      dyadic_delta2_step_bound 𝕜X hΔ β hβ_nn hφ_step n x
    have halg : (1 / 2 : ℝ) * (τ * ((1 / τ ^ 2) * S)) = (1 / (2 * τ)) * S := by
      field_simp [htau.ne']
    rw [hsplit]
    calc ρ _ ≤ ENNReal.ofReal (1 / 2) * ρ ((2 : 𝕜) • (φ x - u n)) +
            ENNReal.ofReal (1 / 2) * ρ ((2 : 𝕜) • (u n - h x)) :=
          ρ.map_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ * ENNReal.ofReal ((1 / τ ^ 2) * S)) +
            ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ * ρ (u n - h x)) := by
          gcongr; exact h1.trans (mul_le_mul_right hstep _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul htau.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            halg, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            show (1 / 2 : ℝ) * τ = τ / 2 by ring]
  have hsum_tend := (ENNReal.continuous_ofReal.tendsto _).comp
    ((tendsto_const_nhds (x := (1 / (2 * τ)))).mul (hβ_sum x).hasSum.tendsto_sum_nat)
  have hrem_tend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (τ / 2) * ρ (u n - h x)) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ρ.tendsto_iff.1 (htend x)) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [Function.comp_def, add_zero] using hsum_tend.add hrem_tend) hbound

private lemma limit_isQuadraticMap_delta2 {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {α : X → X → X → ℝ}
    (hα_lim : ∀ x y z : X, Filter.Tendsto (fun n : ℕ ↦
      τ ^ (2 * n) * α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z))
      atTop (𝓝 0)) {φ h : X → Y}
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z))
    (htend : ∀ x : X,
      ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (h x)) :
    IsQuadraticMap h := by
  have htau : 0 < τ := hΔ.pos
  refine (isThreeVarQuadratic_iff_isQuadraticMap_of_module 𝕜 h).mp
    ((isThreeVarQuadratic_iff_residual_eq_zero h).mpr fun x y z ↦ ?_)
  let u : ℕ → X → Y := fun j t ↦ (4 : 𝕜) ^ j • φ (((2⁻¹ : 𝕜X) ^ j) • t)
  have hres_le : ∀ j : ℕ, ρ (threeVarQuadraticResidual (u j) x y z) ≤
      ENNReal.ofReal (τ ^ (2 * j) * α (((2⁻¹ : 𝕜X) ^ j) • x) (((2⁻¹ : 𝕜X) ^ j) • y)
        (((2⁻¹ : 𝕜X) ^ j) • z)) := fun j ↦ by
    have hres_u : threeVarQuadraticResidual (u j) x y z =
        (4 : 𝕜) ^ j • threeVarQuadraticResidual φ (((2⁻¹ : 𝕜X) ^ j) • x)
          (((2⁻¹ : 𝕜X) ^ j) • y) (((2⁻¹ : 𝕜X) ^ j) • z) := by
      change threeVarQuadraticResidual
        ((4 : 𝕜) ^ j • (fun t ↦ φ (((2⁻¹ : 𝕜X) ^ j) • t))) x y z = _
      rw [threeVarQuadraticResidual_smul, threeVarQuadraticResidual_def,
        threeVarQuadraticResidual_def]; simp only [smul_add, smul_sub]
    have hineq_j := hφ_ineq (((2⁻¹ : 𝕜X) ^ j) • x) (((2⁻¹ : 𝕜X) ^ j) • y) (((2⁻¹ : 𝕜X) ^ j) • z)
    have hmem_j := ρ.mem_space_of_ne_top (hineq_j.trans_lt ENNReal.ofReal_lt_top).ne
    rw [hres_u, ENNReal.ofReal_mul (pow_nonneg htau.le _)]
    exact (hasDelta2_four_pow_smul_le hΔ j hmem_j).trans (mul_le_mul_right hineq_j _)
  have hu_tend : Filter.Tendsto (fun j : ℕ ↦ ρ (threeVarQuadraticResidual (u j) x y z))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (hα_lim x y z)) (fun _ ↦ bot_le) hres_le
  let err : ℕ → ℝ≥0∞ := fun j ↦ ρ (u j (x + y - z) - h (x + y - z)) +
    ρ (u j (x + z - y) - h (x + z - y)) + ρ (u j (y + z - x) - h (y + z - x)) +
    ρ (u j (x - y) - h (x - y)) + ρ (u j (x - z) - h (x - z)) + ρ (u j (z - y) - h (z - y)) +
    ρ (u j x - h x) + ρ (u j y - h y) + ρ (u j z - h z) +
    ρ (threeVarQuadraticResidual (u j) x y z)
  have hbound12 : ∀ j : ℕ, ρ ((RCLike.ofReal (1 / 12) : 𝕜) • threeVarQuadraticResidual h x y z) ≤
      ENNReal.ofReal (1 / 12) * err j := fun j ↦ by
    let vec : Fin 10 → Y :=
      ![h (x + y - z) - u j (x + y - z), h (x + z - y) - u j (x + z - y),
        h (y + z - x) - u j (y + z - x), u j (x - y) - h (x - y), u j (x - z) - h (x - z),
        u j (z - y) - h (z - y), u j x - h x, u j y - h y, u j z - h z,
        threeVarQuadraticResidual (u j) x y z]
    have hsum_vec : (∑ i : Fin 10, (RCLike.ofReal (1 / 12) : 𝕜) • vec i) =
        (RCLike.ofReal (1 / 12) : 𝕜) • threeVarQuadraticResidual h x y z := by
      rw [← Finset.smul_sum]; congr 1
      simp only [Fin.sum_univ_succ, Fin.isValue, vec, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        threeVarQuadraticResidual_def]; abel
    have hconv := ρ.map_sum_smul_le Finset.univ (fun _ _ ↦ by norm_num)
      (by norm_num : ∑ _ : Fin 10, (1 / 12 : ℝ) ≤ 1) vec
    rw [hsum_vec, ← Finset.mul_sum] at hconv; refine hconv.trans_eq ?_; congr 1
    simp only [Fin.sum_univ_succ, Fin.isValue, vec, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [ρ.map_sub_rev (h (x + y - z)), ρ.map_sub_rev (h (x + z - y)),
      ρ.map_sub_rev (h (y + z - x))]; dsimp only [err]; ac_rfl
  have ht : ∀ t : X, Filter.Tendsto (fun j : ℕ ↦ ρ (u j t - h t)) atTop (𝓝 0) :=
    fun t ↦ ρ.tendsto_iff.1 (htend t)
  have herr_tend : Filter.Tendsto err atTop (𝓝 0) := by
    simpa only [add_zero] using (((((((((ht (x + y - z)).add (ht (x + z - y))).add
      (ht (y + z - x))).add (ht (x - y))).add (ht (x - z))).add (ht (z - y))).add (ht x)).add
      (ht y)).add (ht z)).add hu_tend
  have hrhs_tend : Filter.Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / 12) * err j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul herr_tend (Or.inr ENNReal.ofReal_ne_top)
  have hsmul0 : (RCLike.ofReal (1 / 12) : 𝕜) • threeVarQuadraticResidual h x y z = 0 :=
    (ρ.map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hrhs_tend hbound12))
  calc threeVarQuadraticResidual h x y z
      = ((12 : 𝕜) * (RCLike.ofReal (1 / 12) : 𝕜)) • threeVarQuadraticResidual h x y z := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat,
          mul_one_div_cancel (by norm_num : (12 : 𝕜) ≠ 0), one_smul]
    _ = 0 := by rw [mul_smul, hsmul0, smul_zero]

end StepHelpers

/-- Uniqueness of quadratic approximations on a convex modular space satisfying `HasDelta2 τ`:
if two quadratic maps `h₁, h₂ : X → Y` approximate `φ : X → Y` within `ENNReal.ofReal (M x)` where
`τ ^ (2 * n + 1) * M (2⁻ⁿ • x) → 0`, then `h₁ = h₂`. -/
theorem isQuadraticMap_eq_of_delta2_bound (𝕜X : Type*) {X 𝕜 Y : Type*} [DivisionRing 𝕜X]
    [CharZero 𝕜X] [AddCommGroup X] [Module 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {τ : ℝ} (hΔ : ρ.HasDelta2 τ) {φ : X → Y} (M : X → ℝ)
    (hM_tend : ∀ x : X,
      Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n + 1) * M (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (𝓝 0))
    {h₁ h₂ : X → Y} (hq₁ : IsQuadraticMap h₁) (hq₂ : IsQuadraticMap h₂)
    (hb₁ : ∀ x : X, ρ (φ x - h₁ x) ≤ ENNReal.ofReal (M x))
    (hb₂ : ∀ x : X, ρ (φ x - h₂ x) ≤ ENNReal.ofReal (M x)) : h₁ = h₂ := by
  have htau : 0 < τ := hΔ.pos; funext x
  have hbound : ∀ n : ℕ,
      ρ (h₁ x - h₂ x) ≤ ENNReal.ofReal (τ ^ (2 * n + 1) * M (((2⁻¹ : 𝕜X) ^ n) • x)) := fun n ↦ by
    let y : X := ((2⁻¹ : 𝕜X) ^ n) • x
    let v₁ : Y := h₁ y - φ y; let v₂ : Y := φ y - h₂ y
    have hstep_v : ∀ v : Y, ρ v ≤ ENNReal.ofReal (M y) →
        ρ ((2 : 𝕜) • ((4 : 𝕜) ^ n • v)) ≤ ENNReal.ofReal (τ ^ (2 * n + 1) * M y) := fun v hv ↦ by
      have hv_mem : v ∈ ρ.space := ρ.mem_space_of_ne_top (hv.trans_lt ENNReal.ofReal_lt_top).ne
      calc ρ ((2 : 𝕜) • ((4 : 𝕜) ^ n • v))
          ≤ ENNReal.ofReal τ * (ENNReal.ofReal (τ ^ (2 * n)) * ENNReal.ofReal (M y)) :=
            (hΔ.two_smul_le (ρ.space.smul_mem _ hv_mem)).trans
              (mul_le_mul_right ((hasDelta2_four_pow_smul_le hΔ n hv_mem).trans
                (mul_le_mul_right hv _)) _)
        _ = ENNReal.ofReal (τ ^ (2 * n + 1) * M y) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul htau.le, ← pow_succ',
              ← ENNReal.ofReal_mul (pow_nonneg htau.le _)]
    have hdecomp : h₁ x - h₂ x = (RCLike.ofReal (1 / 2) : 𝕜) • ((2 : 𝕜) • ((4 : 𝕜) ^ n • v₁)) +
        (RCLike.ofReal (1 / 2) : 𝕜) • ((2 : 𝕜) • ((4 : 𝕜) ^ n • v₂)) := by
      dsimp only [v₁, v₂, y]; rw [half_smul_two_smul, half_smul_two_smul, smul_sub, smul_sub,
        four_pow_smul_quadratic 𝕜X 𝕜 hq₁ n x, four_pow_smul_quadratic 𝕜X 𝕜 hq₂ n x]; abel
    have h1 := hstep_v v₁ (by dsimp only [v₁]; rw [ρ.map_sub_rev]; exact hb₁ y)
    have h2 := hstep_v v₂ (hb₂ y)
    rw [hdecomp]
    calc ρ _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ ^ (2 * n + 1) * M y) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ ^ (2 * n + 1) * M y) :=
          (ρ.map_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _).trans
            (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _))
      _ = ENNReal.ofReal (τ ^ (2 * n + 1) * M y) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  have htend_enn : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (τ ^ (2 * n + 1) * M (((2⁻¹ : 𝕜X) ^ n) • x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (hM_tend x)
  exact sub_eq_zero.mp
    ((ρ.map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' htend_enn hbound)))
private lemma tendsto_ray_series_shift (𝕜X : Type*) {X : Type*} [DivisionRing 𝕜X]
    [AddCommGroup X] [Module 𝕜X X] {τ : ℝ} (hτ : 0 < τ) (hτ2 : 2 ≤ τ) {β : X → ℝ}
    (hβ_nn : ∀ t : X, 0 ≤ β t)
    (hβ_sum : ∀ t : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • t))
    (x : X) : Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n + 1) * ((1 / (2 * τ)) *
      ∑' j : ℕ, (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ n) • x))))
      atTop (𝓝 0) := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (τ ^ (2 * n) * ∑' j : ℕ,
      (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • (((2⁻¹ : 𝕜X) ^ n) • x)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_tau_pow_mul_tsum_shift 𝕜X hτ hτ2 hβ_nn hβ_sum x)
  refine ht.congr fun n ↦ ?_
  rw [← mul_assoc, ← mul_assoc]; congr 1; field_simp [hτ.ne']; rw [pow_succ]
end DirectMethodHelpers

/-! ### Stability of the Three-Variable Quadratic Functional Equation under Δ₂ -/

section MainStability
variable (𝕜X : Type*) {X 𝕜 Y : Type*} [DivisionRing 𝕜X] [CharZero 𝕜X]
  [AddCommGroup X] [Module 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Direct-method Hyers–Ulam–Găvruța stability of the three-variable quadratic functional equation
in a `ρ`-complete convex modular space satisfying `HasDelta2 τ` (without requiring `φ 0 = 0`,
`α 0 0 0 = 0`, or evenness of `φ`), evaluating the series majorant at `(x, 0, x)`. -/
theorem theorem3_1_general {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace)
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) {α : X → X → X → ℝ} (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y) (((2⁻¹ : 𝕜X) ^ (j + 1)) • z))
    (hα_lim : ∀ x y z : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n) *
      α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z)) atTop (𝓝 0))
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
        (∀ x : X, ρ (φ x - h x) ≤
          ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x)) ∧
        ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ (φ x - h' x) ≤
          ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x)) → h' = h := by
  have htau : 0 < τ := hΔ.pos
  rcases subsingleton_or_nontrivial ρ.space with hsub | hnt
  · have hφ0 : ∀ t : X, φ t = 0 := fun t ↦
      congrArg Subtype.val (Subsingleton.elim (⟨φ t, hφ_mem t⟩ : ρ.space) 0)
    refine ⟨0, ⟨(isQuadraticMap_iff _).2 fun _ _ ↦ by simp, fun _ ↦ ρ.space.zero_mem,
        fun x ↦ by simp [hφ0 x], fun x ↦ ?_⟩, fun h' _ hb' ↦ funext fun x ↦ ?_⟩
    · simpa only [hφ0, smul_zero, Pi.zero_apply] using ρ.tendsto_const atTop (0 : Y)
    · have hm := ρ.mem_space_of_ne_top ((hb' x).trans_lt ENNReal.ofReal_lt_top).ne
      have hs : φ x - h' x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨_, hm⟩ : ρ.space) 0)
      rw [hφ0 x, zero_sub, neg_eq_zero] at hs; exact hs
  · have hτ2 : 2 ≤ τ := @hasDelta2_two_le_of_nontrivial _ _ _ _ _ ρ _ hnt τ hΔ
    let β : X → ℝ := fun t ↦ α ((2⁻¹ : 𝕜X) • t) 0 ((2⁻¹ : 𝕜X) • t)
    have hsum_step : ∀ t : X,
        Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • t) :=
      fun t ↦ by simpa only [β, smul_zero, smul_smul, ← pow_succ'] using hα_sum t 0 t
    have hφ_step : ∀ x : X, ρ (4 • φ ((2⁻¹ : 𝕜X) • x) - φ x) ≤ ENNReal.ofReal (β x) := fun x ↦ by
      have hres := threeVarQuadraticResidual_two_smul_self φ ((2⁻¹ : 𝕜X) • x)
      rw [two_smul_inv_two_smul] at hres
      rw [ρ.map_sub_rev, ← hres]; exact hφ_ineq ((2⁻¹ : 𝕜X) • x) 0 ((2⁻¹ : 𝕜X) • x)
    have hlim : ∀ x : X, ∃ l ∈ (ρ.space : Set Y),
        ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop l := fun x ↦
      hcomp _ (fun _ ↦ ρ.space.smul_mem _ (hφ_mem _))
        (isCauchySeq_delta2 𝕜X hΔ hτ2 β (fun _ ↦ hα_nn _ _ _) hsum_step hφ_step x)
    let h : X → Y := fun x ↦ Classical.choose (hlim x)
    have hh_mem : ∀ x : X, h x ∈ ρ.space := fun x ↦ (Classical.choose_spec (hlim x)).1
    have hh_tend : ∀ x : X,
        ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (h x) :=
      fun x ↦ (Classical.choose_spec (hlim x)).2
    have hh_quad : IsQuadraticMap h := limit_isQuadraticMap_delta2 𝕜X hΔ hα_lim hφ_ineq hh_tend
    have hh_bound : ∀ x : X, ρ (φ x - h x) ≤
        ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x) := fun x ↦ by
      rw [modularSeriesDelta2_apply]
      simpa only [β, smul_zero, smul_smul, ← pow_succ'] using
        dist_limit_le_delta2_series 𝕜X hΔ hφ_mem hh_mem β (fun _ ↦ hα_nn _ _ _) hsum_step
          hφ_step hh_tend x
    refine ⟨h, ⟨hh_quad, hh_mem, hh_bound, hh_tend⟩, fun h' hq' hb' ↦ ?_⟩
    have hshift : ∀ t : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n + 1) *
        ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α (((2⁻¹ : 𝕜X) ^ n) • t) 0
          (((2⁻¹ : 𝕜X) ^ n) • t))) atTop (𝓝 0) := fun t ↦
      (tendsto_ray_series_shift 𝕜X htau hτ2 (fun _ ↦ hα_nn _ _ _) hsum_step t).congr fun n ↦ by
        rw [modularSeriesDelta2_apply]; simp only [smul_zero, smul_smul, ← mul_assoc, ← pow_succ']
    exact isQuadraticMap_eq_of_delta2_bound 𝕜X hΔ
      (fun t ↦ (1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α t 0 t) hshift hq' hh_quad hb' hh_bound

/-- Direct-method Hyers–Ulam–Găvruța stability of the three-variable quadratic functional equation
for an even map `φ` (`∀ x, φ (-x) = φ x`) in a `ρ`-complete convex modular space satisfying
`HasDelta2 τ`, evaluating the series majorant at `(x, x, 0)`. -/
theorem theorem3_1_even {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace)
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) {α : X → X → X → ℝ} (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y) (((2⁻¹ : 𝕜X) ^ (j + 1)) • z))
    (hα_lim : ∀ x y z : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n) *
      α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z)) atTop (𝓝 0))
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space) (heven : ∀ x : X, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
        (∀ x : X, ρ (φ x - h x) ≤
          ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x x 0)) ∧
        ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x)) atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ (φ x - h' x) ≤
          ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x x 0)) → h' = h := by
  have htau : 0 < τ := hΔ.pos
  obtain ⟨h, ⟨hq, hmem, _, htend⟩, _⟩ :=
    theorem3_1_general 𝕜X hcomp hΔ hα_nn hα_sum hα_lim hφ_mem hφ_ineq
  let β : X → ℝ := fun t ↦ α ((2⁻¹ : 𝕜X) • t) ((2⁻¹ : 𝕜X) • t) 0
  have hsum_step : ∀ t : X,
      Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) * β (((2⁻¹ : 𝕜X) ^ j) • t) :=
    fun t ↦ by simpa only [β, smul_zero, smul_smul, ← pow_succ'] using hα_sum t t 0
  have hφ_step : ∀ x : X, ρ (4 • φ ((2⁻¹ : 𝕜X) • x) - φ x) ≤ ENNReal.ofReal (β x) := fun x ↦ by
    have hres : threeVarQuadraticResidual φ ((2⁻¹ : 𝕜X) • x) ((2⁻¹ : 𝕜X) • x) 0 =
        φ x - 4 • φ ((2⁻¹ : 𝕜X) • x) := by
      rw [threeVarQuadraticResidual_self_self_zero, two_smul_inv_two_smul, heven, sub_sub,
        show 3 • φ ((2⁻¹ : 𝕜X) • x) + φ ((2⁻¹ : 𝕜X) • x) = 4 • φ ((2⁻¹ : 𝕜X) • x) from by
          rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]]
    rw [ρ.map_sub_rev, ← hres]; exact hφ_ineq ((2⁻¹ : 𝕜X) • x) ((2⁻¹ : 𝕜X) • x) 0
  have hh_bound : ∀ x : X, ρ (φ x - h x) ≤
      ENNReal.ofReal ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x x 0) := fun x ↦ by
    rw [modularSeriesDelta2_apply]
    simpa only [β, smul_zero, smul_smul, ← pow_succ'] using
      dist_limit_le_delta2_series 𝕜X hΔ hφ_mem hmem β (fun _ ↦ hα_nn _ _ _) hsum_step
        hφ_step htend x
  refine ⟨h, ⟨hq, hmem, hh_bound, htend⟩, fun h' hq' hb' ↦ ?_⟩
  rcases subsingleton_or_nontrivial ρ.space with hsub | hnt
  · funext x
    have hm1 := ρ.mem_space_of_ne_top ((hb' x).trans_lt ENNReal.ofReal_lt_top).ne
    have hm2 := ρ.mem_space_of_ne_top ((hh_bound x).trans_lt ENNReal.ofReal_lt_top).ne
    have hs1 : φ x - h' x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨_, hm1⟩ : ρ.space) 0)
    have hs2 : φ x - h x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨_, hm2⟩ : ρ.space) 0)
    exact (sub_eq_zero.1 hs1).symm.trans (sub_eq_zero.1 hs2)
  · have hτ2 : 2 ≤ τ := @hasDelta2_two_le_of_nontrivial _ _ _ _ _ ρ _ hnt τ hΔ
    have hshift : ∀ t : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n + 1) *
        ((1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α (((2⁻¹ : 𝕜X) ^ n) • t)
          (((2⁻¹ : 𝕜X) ^ n) • t) 0)) atTop (𝓝 0) := fun t ↦
      (tendsto_ray_series_shift 𝕜X htau hτ2 (fun _ ↦ hα_nn _ _ _) hsum_step t).congr fun n ↦ by
        rw [modularSeriesDelta2_apply]; simp only [smul_zero, smul_smul, ← mul_assoc, ← pow_succ']
    exact isQuadraticMap_eq_of_delta2_bound 𝕜X hΔ
      (fun t ↦ (1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α t t 0) hshift hq' hq hb' hh_bound

/-- Finite real-valued specialization of the general three-variable quadratic stability theorem
for an `IsRealConvexModular 𝕜 ρ₀` satisfying the $\Delta_2$-inequality
`ρ₀ ((2 : 𝕜) • u) ≤ τ * ρ₀ u`. -/
theorem theorem3_1_real_general {ρ₀ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ₀)
    (hcomp : hρ.toFunctionModular.IsCompleteSpace) {τ : ℝ} (hτ : 0 < τ)
    (hΔ : ∀ u : Y, ρ₀ ((2 : 𝕜) • u) ≤ τ * ρ₀ u) {α : X → X → X → ℝ}
    (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X, Summable fun j : ℕ ↦ (τ ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : 𝕜X) ^ (j + 1)) • x) (((2⁻¹ : 𝕜X) ^ (j + 1)) • y) (((2⁻¹ : 𝕜X) ^ (j + 1)) • z))
    (hα_lim : ∀ x y z : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n) *
      α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z)) atTop (𝓝 0))
    {φ : X → Y} (hφ_ineq : ∀ x y z : X, ρ₀ (threeVarQuadraticResidual φ x y z) ≤ α x y z) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧
        (∀ x : X, ρ₀ (φ x - h x) ≤ (1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x) ∧
        ∀ x : X, Filter.Tendsto
          (fun n : ℕ ↦ ρ₀ ((4 : 𝕜) ^ n • φ (((2⁻¹ : 𝕜X) ^ n) • x) - h x)) atTop (𝓝 0)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ₀ (φ x - h' x) ≤ (1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x) →
        h' = h := by
  have hΔ' : hρ.toFunctionModular.HasDelta2 τ := hρ.hasDelta2_toFunctionModular_iff.2 ⟨hτ, hΔ⟩
  have hser_nn : ∀ x : X, 0 ≤ (1 / (2 * τ)) * modularSeriesDelta2 𝕜X τ α x 0 x := fun x ↦
    mul_nonneg (by positivity) (modularSeriesDelta2_nonneg 𝕜X hτ.le hα_nn x 0 x)
  obtain ⟨h, ⟨hq, _, hb, htend⟩, huniq⟩ := theorem3_1_general 𝕜X hcomp hΔ' hα_nn hα_sum hα_lim
    (fun _ ↦ by simp) (fun x y z ↦ (hρ.toFunctionModular_le_ofReal_iff (hα_nn x y z)).2
      (hφ_ineq x y z))
  refine ⟨h, ⟨hq, fun x ↦ (hρ.toFunctionModular_le_ofReal_iff (hser_nn x)).1 (hb x),
      fun x ↦ hρ.tendsto_toFunctionModular_iff.1 (htend x)⟩, fun h' hq' hb' ↦ huniq h' hq'
      fun x ↦ (hρ.toFunctionModular_le_ofReal_iff (hser_nn x)).2 (hb' x)⟩

end MainStability

end Papers.arxiv_2505_07822
