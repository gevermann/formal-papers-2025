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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Direct-Method Stability of the Three-Variable Quadratic Equation Without Δ₂

This module formalizes the algebraic characterization and main Hyers–Ulam–Găvruta direct-method
stability theorem of Abderrahman Baza, Mohamed Rossafi, and Arul Joseph Gnanaprakasam,
"Stability of quadratic functional equation in modular spaces" (`arXiv:2505.07822`, Section 2),
proved under standard Lean axioms on canonical `FunctionModular` carriers without assuming the
$\Delta_2$-condition.

## Main declarations

- `lemma2_1_quadratic_of_module`, `lemma2_1_quadratic`, `lemma2_1_biadditive_of_module`,
  `lemma2_1_biadditive`: equivalence of `IsThreeVarQuadratic` with `IsQuadraticMap` and
  representation as the diagonal `x ↦ A x x` of a symmetric biadditive map.
- `modularSeriesNonDelta2`, `modularSeriesNonDelta2_def`, `modularSeriesNonDelta2_apply`,
  `modularSeriesNonDelta2_nonneg`, `modularSeriesNonDelta2_const`,
  `summable_modularSeriesNonDelta2_rpow`, `modularSeriesNonDelta2_rpow_apply`,
  `modularSeriesNonDelta2_rpow`, `modularSeriesNonDelta2_rpow_self_self_zero`:
  the dyadic majorant series $\sum_{j=0}^{\infty} 4^{-(j+1)} \alpha(2^j x, 2^j y, 2^j z)$ and its
  closed-form evaluations for constant and $p$-homogeneous norm bounds.
- `unique_of_tendsto_bound`: general uniqueness criterion for quadratic approximations in convex
  modular spaces under an error bound `M` with `4⁻ᵏ M (2ᵏ • x) → 0`.
- `theorem2_1_general`, `theorem2_1_even`, `theorem2_1_real_general`, `theorem2_1_real_even`:
  direct-method existence, uniqueness, modular error bound, and sequential $\rho$-limit formula
  for the approximating quadratic map in $\rho$-complete convex modular spaces without $\Delta_2$,
  both unconditionally at `(x, 0, x)` and under evenness `∀ x, φ (-x) = φ x` at `(x, x, 0)`,
  together with finite real-valued specializations via `IsRealConvexModular`.

## Source correspondence

- `main.tex` (Section 2, lines 125–268):
  - Lemma 2.1 (`\label{Lemma2.1}`, lines 126–129): `lemma2_1_quadratic_of_module`,
    `lemma2_1_quadratic`, `lemma2_1_biadditive_of_module`, `lemma2_1_biadditive`.
  - Majorant series `\eqref{Eq-2}` (lines 136–138): `modularSeriesNonDelta2` and evaluation API.
  - Theorem 2.1 (`\label{Theorem2.1}`, lines 131–268): `theorem2_1_general`, `theorem2_1_even`,
    `theorem2_1_real_general`, `theorem2_1_real_even`.

## Formalization Notes

1. **Diagonal specialization without evenness (`main.tex:154`)**: substituting `(x, x, 0)` into
   the three-variable quadratic residual produces `φ (2 • x) - 3 • φ x - φ (-x)`, which equals
   `φ (2 • x) - 4 • φ x` only when `φ` is even (witnessed by `counterexample_theorem2_1_noneven`
   in `ModularCorollaries.lean`). Evaluating at `(x, 0, x)` yields `φ (2 • x) - 4 • φ x`
   unconditionally (`theorem2_1_general`), while `(x, x, 0)` holds under evenness
   `∀ x, φ (-x) = φ x` (`theorem2_1_even`).
-/

public section

namespace Papers.arxiv_2505_07822

open Filter Topology FunctionalEquation FunctionModular
open scoped ENNReal NNReal

/-! ### Algebraic Characterization of Three-Variable Quadratic Maps -/

section Lemma2_1

/-- Any solution of the three-variable quadratic functional equation taking values in a module
over a characteristic-zero division ring `𝕜` satisfies Cauchy's quadratic functional equation. -/
theorem lemma2_1_quadratic_of_module (𝕜 : Type*) {X Y : Type*}
    [DivisionRing 𝕜] [CharZero 𝕜] [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) : IsQuadraticMap f :=
  (isThreeVarQuadratic_iff_isQuadraticMap_of_module 𝕜 f).mp hf
/-- Any solution of the three-variable quadratic functional equation taking values in a `ℚ`-vector
space satisfies Cauchy's quadratic functional equation. -/
theorem lemma2_1_quadratic {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) : IsQuadraticMap f :=
  (isThreeVarQuadratic_iff_isQuadraticMap f).mp hf
/-- Any solution of the three-variable quadratic functional equation taking values in a module
over a characteristic-zero division ring `𝕜` is quadratic and equals the diagonal `x ↦ A x x` of
a symmetric biadditive map `A : X →+ X →+ Y`. -/
theorem lemma2_1_biadditive_of_module (𝕜 : Type*) {X Y : Type*}
    [DivisionRing 𝕜] [CharZero 𝕜] [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) :
    IsQuadraticMap f ∧ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  ⟨lemma2_1_quadratic_of_module 𝕜 hf, hf.exists_symmetric_biadditive_of_module 𝕜⟩
/-- Any solution of the three-variable quadratic functional equation taking values in a `ℚ`-vector
space is quadratic and equals the diagonal `x ↦ A x x` of a symmetric biadditive map
`A : X →+ X →+ Y`. -/
theorem lemma2_1_biadditive {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) :
    IsQuadraticMap f ∧ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  ⟨lemma2_1_quadratic hf, hf.exists_symmetric_biadditive⟩

end Lemma2_1

/-! ### Dyadic Majorant Series Without Δ₂ -/

section SeriesMajorant

/-- The dyadic majorant series
`∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)` controlling the
direct-method quadratic approximation error without the $\Delta_2$-condition. -/
noncomputable def modularSeriesNonDelta2 {X : Type*} [AddCommGroup X]
    (α : X → X → X → ℝ) (x y z : X) : ℝ :=
  ∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)
/-- Definitional equality for `modularSeriesNonDelta2`. -/
theorem modularSeriesNonDelta2_def {X : Type*} [AddCommGroup X]
    (α : X → X → X → ℝ) (x y z : X) :
    modularSeriesNonDelta2 α x y z =
      ∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := by rfl
/-- Pointwise evaluation formula for `modularSeriesNonDelta2`. -/
@[simp, grind =] theorem modularSeriesNonDelta2_apply {X : Type*} [AddCommGroup X]
    (α : X → X → X → ℝ) (x y z : X) :
    modularSeriesNonDelta2 α x y z =
      ∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := by rfl
/-- Nonnegativity of `modularSeriesNonDelta2` when `α` takes nonnegative values. -/
theorem modularSeriesNonDelta2_nonneg {X : Type*} [AddCommGroup X]
    {α : X → X → X → ℝ} (hα : ∀ a b c : X, 0 ≤ α a b c) (x y z : X) :
    0 ≤ modularSeriesNonDelta2 α x y z := by
  rw [modularSeriesNonDelta2_def]; exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (hα _ _ _)
/-- Closed-form evaluation of `modularSeriesNonDelta2` on a constant function `fun _ _ _ ↦ ε`. -/
theorem modularSeriesNonDelta2_const {X : Type*} [AddCommGroup X] (ε : ℝ) (x y z : X) :
    modularSeriesNonDelta2 (fun _ _ _ ↦ ε) x y z = ε / 3 := by
  rw [modularSeriesNonDelta2_def]
  have hterm : (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * ε) =
      (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * ((4 : ℝ)⁻¹ * ε)) := by ext j; rw [pow_succ']; ring
  rw [hterm, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- Dyadic `p`-power norm scaling `‖2 ^ j • x‖ ^ p = (2 ^ p) ^ j * ‖x‖ ^ p` in any normed space
over an `RCLike` scalar field `𝕜X`. -/
theorem norm_two_pow_nsmul_rpow (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] (j : ℕ) (x : X) (p : ℝ) :
    ‖2 ^ j • x‖ ^ p = ((2 : ℝ) ^ p) ^ j * ‖x‖ ^ p := by
  have hsmul : 2 ^ j • x = ((2 : 𝕜X) ^ j) • x := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜X (2 ^ j) x]; norm_cast
  have hnorm : ‖((2 : 𝕜X) ^ j) • x‖ = (2 : ℝ) ^ j * ‖x‖ := by
    rw [norm_smul, norm_pow, ← RCLike.ofReal_ofNat, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num)]
  rw [hsmul, hnorm, Real.mul_rpow (by positivity) (norm_nonneg x),
    ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) p,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
/-- Strict bound `2 ^ p < 4` for every real exponent `p < 2`. -/
theorem rpow_two_lt_four {p : ℝ} (hp2 : p < 2) : (2 : ℝ) ^ p < 4 := by
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  simpa only [h4] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp2

private lemma rpow_series_term_eq (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] (θ p : ℝ) (x y z : X) :
    (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) *
        (θ * (‖2 ^ j • x‖ ^ p + ‖2 ^ j • y‖ ^ p + ‖2 ^ j • z‖ ^ p))) =
      (fun j : ℕ ↦ ((2 : ℝ) ^ p / 4) ^ j *
        ((4 : ℝ)⁻¹ * (θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)))) := by
  ext j
  rw [norm_two_pow_nsmul_rpow 𝕜X j x p, norm_two_pow_nsmul_rpow 𝕜X j y p,
    norm_two_pow_nsmul_rpow 𝕜X j z p, pow_succ', div_pow, inv_pow]; ring

/-- Summability of the `p`-homogeneous norm majorant series whenever `p < 2`. -/
theorem summable_modularSeriesNonDelta2_rpow (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] (θ : ℝ) {p : ℝ} (hp2 : p < 2) (x y z : X) :
    Summable fun j : ℕ ↦
      (4 : ℝ)⁻¹ ^ (j + 1) * (θ * (‖2 ^ j • x‖ ^ p + ‖2 ^ j • y‖ ^ p + ‖2 ^ j • z‖ ^ p)) := by
  rw [rpow_series_term_eq 𝕜X θ p x y z]
  exact (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (by norm_num)).mpr (rpow_two_lt_four hp2))).mul_right _
/-- Closed-form evaluation of `modularSeriesNonDelta2` for the `p`-homogeneous norm majorant
`fun a b c ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)` at `(x, y, z)` when `p < 2`. -/
theorem modularSeriesNonDelta2_rpow_apply (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] (θ : ℝ) {p : ℝ} (hp2 : p < 2) (x y z : X) :
    modularSeriesNonDelta2 (fun a b c : X ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)) x y z =
      θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p) / (4 - 2 ^ p) := by
  rw [modularSeriesNonDelta2_def, rpow_series_term_eq 𝕜X θ p x y z, tsum_mul_right,
    tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by norm_num)).mpr (rpow_two_lt_four hp2))]
  have hne : 4 - (2 : ℝ) ^ p ≠ 0 := sub_ne_zero.mpr (rpow_two_lt_four hp2).ne'
  field_simp [hne]
/-- Closed-form evaluation of `modularSeriesNonDelta2` for
`fun a b c ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)` at `(x, 0, x)` when `0 < p < 2`. -/
theorem modularSeriesNonDelta2_rpow (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X]
    (θ : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (x : X) :
    modularSeriesNonDelta2 (fun a b c : X ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)) x 0 x =
      2 * θ * ‖x‖ ^ p / (4 - 2 ^ p) := by
  rw [modularSeriesNonDelta2_rpow_apply 𝕜X θ hp2 x 0 x, norm_zero, Real.zero_rpow hp.ne']; ring
/-- Closed-form evaluation of `modularSeriesNonDelta2` for
`fun a b c ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)` at `(x, x, 0)` when `0 < p < 2`. -/
theorem modularSeriesNonDelta2_rpow_self_self_zero (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X]
    (θ : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (x : X) :
    modularSeriesNonDelta2 (fun a b c : X ↦ θ * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p)) x x 0 =
      2 * θ * ‖x‖ ^ p / (4 - 2 ^ p) := by
  rw [modularSeriesNonDelta2_rpow_apply 𝕜X θ hp2 x x 0, norm_zero, Real.zero_rpow hp.ne']; ring

end SeriesMajorant

/-! ### Direct-Method Estimates on FunctionModular -/

section DirectMethodHelpers

private lemma norm_inv_four_pow {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    ‖(4⁻¹ : 𝕜) ^ k‖ = (4 : ℝ)⁻¹ ^ k := by
  rw [norm_pow, norm_inv, ← RCLike.ofReal_ofNat, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
private lemma norm_inv_four_pow_le_one {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) : ‖(4⁻¹ : 𝕜) ^ k‖ ≤ 1 := by
  rw [norm_inv_four_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
private lemma inv_four_smul_four_nsmul {𝕜 Y : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] (u : Y) : (4⁻¹ : 𝕜) • (4 • u) = u := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜 4 u, Nat.cast_ofNat, smul_smul,
    inv_mul_cancel₀ (by norm_num : (4 : 𝕜) ≠ 0), one_smul]
private lemma inv_four_geom_sum_le_third (n : ℕ) :
    ∑ k ∈ Finset.range n, (4 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hmul : (∑ k ∈ Finset.range n, (4 : ℝ)⁻¹ ^ (k + 2)) =
        (4 : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (4 : ℝ)⁻¹ ^ (k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hmul]; linarith
private lemma two_pow_nsmul_mul {X : Type*} [AddCommGroup X] (j k : ℕ) (x : X) :
    2 ^ j • (2 ^ k • x) = 2 ^ (j + k) • x := by rw [smul_smul, ← pow_add]
private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun m : ℕ ↦ ∑' j : ℕ, f (j + m)) Filter.atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ ∑' j : ℕ, f (j + m)) =
      (fun m : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range m, f j) := by
    ext m; linarith [hf.sum_add_tsum_nat_add m]
  rw [heq]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub hf.hasSum.tendsto_sum_nat

variable {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

private lemma dyadic_step_bound (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex]
    {φ : X → Y} (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hφ_step : ∀ x : X, ρ (φ (2 • x) - 4 • φ x) ≤ ENNReal.ofReal (β x)) (k : ℕ) (x : X) :
    ρ ((4⁻¹ : 𝕜) ^ k • φ (2 ^ k • x) - φ x) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hcast : (RCLike.ofReal (4⁻¹ : ℝ) : 𝕜) = (4⁻¹ : 𝕜) := by push_cast; rfl
    have hsplit : (4⁻¹ : 𝕜) ^ (k + 1) • φ (2 ^ (k + 1) • x) - φ x =
        (RCLike.ofReal (4⁻¹ : ℝ) : 𝕜) • ((4⁻¹ : 𝕜) ^ k • φ (2 ^ k • (2 • x)) - φ (2 • x)) +
          (RCLike.ofReal (4⁻¹ : ℝ) : 𝕜) • (φ (2 • x) - 4 • φ x) := by
      rw [hcast, smul_smul (2 ^ k) 2 x, ← pow_succ, smul_sub, smul_sub, smul_smul,
        ← pow_succ' (4⁻¹ : 𝕜) k, inv_four_smul_four_nsmul]; abel
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • (2 • x)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hβ_nn _)
    have hsum_eq :
        4⁻¹ * (∑ j ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • (2 • x))) + 4⁻¹ * β x =
          ∑ j ∈ Finset.range (k + 1), (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_smul, ← pow_succ, pow_succ' (4 : ℝ)⁻¹ (j + 1)]; ring
      · simp
    rw [hsplit]
    calc ρ _ ≤ ENNReal.ofReal 4⁻¹ * ρ ((4⁻¹ : 𝕜) ^ k • φ (2 ^ k • (2 • x)) - φ (2 • x)) +
            ENNReal.ofReal 4⁻¹ * ρ (φ (2 • x) - 4 • φ x) :=
          ρ.smul_add_le_convex_of_add_le_one (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ENNReal.ofReal 4⁻¹ *
            ENNReal.ofReal (∑ j ∈ Finset.range k, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • (2 • x))) +
            ENNReal.ofReal 4⁻¹ * ENNReal.ofReal (β x) := by
          gcongr <;> [exact ih (2 • x); exact hφ_step x]
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hsum_nn)
              (mul_nonneg (by norm_num) (hβ_nn x)), hsum_eq]

private lemma isCauchySeq_dyadic (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex]
    {φ : X → Y} (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hβ_sum : ∀ x : X, Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x))
    (hφ_step : ∀ x : X, ρ (φ (2 • x) - 4 • φ x) ≤ ENNReal.ofReal (β x)) (x : X) :
    ρ.IsCauchySeq (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) := by
  rw [ρ.isCauchySeq_iff]; intro ε hε
  let f : ℕ → ℝ := fun j ↦ (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x)
  have hf_sum : Summable f := hβ_sum x
  have htail : ∀ m n : ℕ, m ≤ n →
      ρ ((4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x) - (4⁻¹ : 𝕜) ^ m • φ (2 ^ m • x)) ≤
        ENNReal.ofReal (∑' j : ℕ, f (j + m)) := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hfact : (4⁻¹ : 𝕜) ^ (m + d) • φ (2 ^ (m + d) • x) - (4⁻¹ : 𝕜) ^ m • φ (2 ^ m • x) =
        (4⁻¹ : 𝕜) ^ m • ((4⁻¹ : 𝕜) ^ d • φ (2 ^ d • (2 ^ m • x)) - φ (2 ^ m • x)) := by
      rw [smul_sub, smul_smul, ← pow_add, add_comm m d, two_pow_nsmul_mul d m x]
    have h1 := ρ.map_smul_le_of_norm_le_one (norm_inv_four_pow_le_one m)
      ((4⁻¹ : 𝕜) ^ d • φ (2 ^ d • (2 ^ m • x)) - φ (2 ^ m • x))
    rw [norm_inv_four_pow] at h1
    have hsum_shift :
        (4 : ℝ)⁻¹ ^ m * ∑ j ∈ Finset.range d, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • (2 ^ m • x)) =
          ∑ j ∈ Finset.range d, f (j + m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]; rw [two_pow_nsmul_mul j m x, ← mul_assoc, ← pow_add]; congr 2; ring
    have h3 : (∑ j ∈ Finset.range d, f (j + m)) ≤ ∑' j : ℕ, f (j + m) :=
      (hf_sum.comp_injective (add_left_injective m)).sum_le_tsum (Finset.range d)
        fun j _ ↦ mul_nonneg (by positivity) (hβ_nn _)
    rw [hfact]
    calc ρ _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
            ρ ((4⁻¹ : 𝕜) ^ d • φ (2 ^ d • (2 ^ m • x)) - φ (2 ^ m • x)) := h1
      _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) * ENNReal.ofReal
            (∑ j ∈ Finset.range d, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • (2 ^ m • x))) := by
          gcongr; exact dyadic_step_bound ρ β hβ_nn hφ_step d (2 ^ m • x)
      _ = ENNReal.ofReal (∑ j ∈ Finset.range d, f (j + m)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hsum_shift]
      _ ≤ ENNReal.ofReal (∑' j : ℕ, f (j + m)) := ENNReal.ofReal_le_ofReal h3
  have htend_tail : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (∑' j : ℕ, f (j + m)))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_tsum_tail_zero hf_sum)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_tail.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (htail m n hmn).trans_lt (hN m hm)
  · rw [ρ.map_sub_rev]; exact (htail n m hnm).trans_lt (hN n hn)

private lemma limit_two_smul (ρ : FunctionModular 𝕜 Y) {φ h : X → Y}
    (htend : ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x))
    (x : X) : h (2 • x) = (4 : 𝕜) • h x := by
  have h1 : ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ (n + 1) • φ (2 ^ (n + 1) • x))
      Filter.atTop (h x) :=
    ρ.tendsto_iff.mpr ((ρ.tendsto_iff.mp (htend x)).comp (tendsto_add_atTop_nat 1))
  have h2 : ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) • ((4⁻¹ : 𝕜) ^ n • φ (2 ^ n • (2 • x))))
      Filter.atTop ((4⁻¹ : 𝕜) • h (2 • x)) :=
    ρ.tendsto_smul_of_norm_le_one
      (by simpa only [pow_one] using norm_inv_four_pow_le_one (𝕜 := 𝕜) 1) (htend (2 • x))
  have hseq : (fun n : ℕ ↦ (4⁻¹ : 𝕜) • ((4⁻¹ : 𝕜) ^ n • φ (2 ^ n • (2 • x)))) =
      (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ (n + 1) • φ (2 ^ (n + 1) • x)) := by
    ext n; rw [smul_smul, ← pow_succ', smul_smul, ← pow_succ]
  rw [hseq] at h2
  calc h (2 • x) = ((4 : 𝕜) * (4⁻¹ : 𝕜)) • h (2 • x) := by
        rw [mul_inv_cancel₀ (by norm_num), one_smul]
    _ = (4 : 𝕜) • h x := by rw [mul_smul, ρ.tendsto_unique h2 h1]

private lemma dist_limit_le_series (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex]
    {φ h : X → Y} (β : X → ℝ) (hβ_nn : ∀ x : X, 0 ≤ β x)
    (hβ_sum : ∀ x : X, Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x))
    (hφ_step : ∀ x : X, ρ (φ (2 • x) - 4 • φ x) ≤ ENNReal.ofReal (β x))
    (htend : ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x))
    (x : X) : ρ (φ x - h x) ≤ ENNReal.ofReal (∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1) * β (2 ^ j • x)) := by
  have hinv_h : (4⁻¹ : 𝕜) • h (2 • x) = h x := by
    rw [limit_two_smul ρ htend x, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hbound : ∀ m : ℕ, ρ (h x - φ x) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), (4 : ℝ)⁻¹ ^ (k + 1) * β (2 ^ k • x)) +
        ENNReal.ofReal 4⁻¹ * ρ ((4⁻¹ : 𝕜) ^ m • φ (2 ^ m • (2 • x)) - h (2 • x)) := fun m ↦ by
    let u : ℕ → Y := fun k ↦ φ (2 ^ (k + 1) • x) - 4 • φ (2 ^ k • x)
    let w : ℕ → ℝ := fun k ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1)
    let rem : Y := h (2 • x) - (4⁻¹ : 𝕜) ^ m • φ (2 ^ m • (2 • x))
    have htele : (∑ k ∈ Finset.range (m + 1), (4⁻¹ : 𝕜) ^ (k + 1) • u k) =
        (4⁻¹ : 𝕜) ^ (m + 1) • φ (2 ^ (m + 1) • x) - φ x := by
      have hterm : ∀ k : ℕ, (4⁻¹ : 𝕜) ^ (k + 1) • u k =
          (4⁻¹ : 𝕜) ^ (k + 1) • φ (2 ^ (k + 1) • x) - (4⁻¹ : 𝕜) ^ k • φ (2 ^ k • x) := fun k ↦ by
        dsimp only [u]; rw [smul_sub, pow_succ (4⁻¹ : 𝕜) k, mul_smul, mul_smul,
          inv_four_smul_four_nsmul, ← mul_smul, ← pow_succ]
      simp_rw [hterm]
      have hsub := Finset.sum_range_sub (fun k ↦ (4⁻¹ : 𝕜) ^ k • φ (2 ^ k • x)) (m + 1)
      rw [pow_zero, one_smul, pow_zero, one_smul] at hsub; exact hsub
    have hS : (RCLike.ofReal (1 / 2) : 𝕜) •
        (∑ k ∈ Finset.range (m + 1), (RCLike.ofReal (w k) : 𝕜) • u k) =
        (4⁻¹ : 𝕜) ^ (m + 1) • φ (2 ^ (m + 1) • x) - φ x := by
      rw [Finset.smul_sum, ← htele]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, ← RCLike.ofReal_mul, show (1 / 2 : ℝ) * w k = (4 : ℝ)⁻¹ ^ (k + 1) by
        dsimp only [w]; ring, RCLike.ofReal_pow, RCLike.ofReal_inv, RCLike.ofReal_ofNat]
    have hR : (RCLike.ofReal (4⁻¹ : ℝ) : 𝕜) • rem =
        h x - (4⁻¹ : 𝕜) ^ (m + 1) • φ (2 ^ (m + 1) • x) := by
      rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat, smul_sub, hinv_h, smul_smul, ← pow_succ',
        smul_smul (2 ^ m) 2 x, ← pow_succ]
    have hsplit : h x - φ x = (RCLike.ofReal (1 / 2) : 𝕜) •
        (∑ k ∈ Finset.range (m + 1), (RCLike.ofReal (w k) : 𝕜) • u k) +
        (RCLike.ofReal (4⁻¹ : ℝ) : 𝕜) • rem := by rw [hS, hR]; abel
    have hw_sum : ∑ k ∈ Finset.range (m + 1), w k ≤ 1 := by
      dsimp only [w]; rw [← Finset.mul_sum]; linarith [inv_four_geom_sum_le_third (m + 1)]
    have hconv_sum := ρ.map_sum_smul_le (Finset.range (m + 1))
      (fun _ _ ↦ by dsimp only [w]; positivity) hw_sum u
    have hsum_u : ENNReal.ofReal (1 / 2) *
          (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (w k) * ρ (u k)) ≤
        ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), (4 : ℝ)⁻¹ ^ (k + 1) * β (2 ^ k • x)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun k _ ↦ mul_nonneg (by positivity) (hβ_nn _))]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have huk : ρ (u k) ≤ ENNReal.ofReal (β (2 ^ k • x)) := by
        simpa only [u, show 2 ^ (k + 1) • x = 2 • (2 ^ k • x) by rw [smul_smul, ← pow_succ']]
          using hφ_step (2 ^ k • x)
      calc ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (w k) * ρ (u k))
          ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (w k) * ENNReal.ofReal (β (2 ^ k • x))) := by
              gcongr
        _ = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + 1) * β (2 ^ k • x)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by dsimp only [w]; positivity)]
              congr 1; dsimp only [w]; ring
    rw [hsplit]
    calc ρ _ ≤ ENNReal.ofReal (1 / 2) *
            ρ (∑ k ∈ Finset.range (m + 1), (RCLike.ofReal (w k) : 𝕜) • u k) +
            ENNReal.ofReal 4⁻¹ * ρ rem :=
          ρ.smul_add_le_convex_of_add_le_one (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ENNReal.ofReal (1 / 2) *
            (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (w k) * ρ (u k)) +
            ENNReal.ofReal 4⁻¹ * ρ rem := by gcongr
      _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), (4 : ℝ)⁻¹ ^ (k + 1) * β (2 ^ k • x)) +
            ENNReal.ofReal 4⁻¹ * ρ ((4⁻¹ : 𝕜) ^ m • φ (2 ^ m • (2 • x)) - h (2 • x)) := by
          rw [ρ.map_sub_rev (h (2 • x))]; gcongr
  have hsum_tend := (ENNReal.continuous_ofReal.tendsto _).comp
    ((hβ_sum x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hrem_tend : Filter.Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal 4⁻¹ * ρ ((4⁻¹ : 𝕜) ^ m • φ (2 ^ m • (2 • x)) - h (2 • x)))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ρ.tendsto_iff.mp (htend (2 • x))) (Or.inr ENNReal.ofReal_ne_top)
  rw [ρ.map_sub_rev]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [add_zero, Function.comp_def] using hsum_tend.add hrem_tend) hbound

private lemma limit_isQuadraticMap (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {α : X → X → X → ℝ}
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ h : X → Y}
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z))
    (htend : ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) :
    IsQuadraticMap h := by
  refine lemma2_1_quadratic_of_module 𝕜 ((isThreeVarQuadratic_iff_residual_eq_zero h).mpr ?_)
  intro x y z
  let u : ℕ → X → Y := fun j t ↦ (4⁻¹ : 𝕜) ^ j • φ (2 ^ j • t)
  have hres_u : ∀ j : ℕ, threeVarQuadraticResidual (u j) x y z =
      (4⁻¹ : 𝕜) ^ j • threeVarQuadraticResidual φ (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) :=
    fun j ↦ by
      change threeVarQuadraticResidual ((4⁻¹ : 𝕜) ^ j • (fun t ↦ φ (2 ^ j • t))) x y z = _
      rw [threeVarQuadraticResidual_smul, threeVarQuadraticResidual_def,
        threeVarQuadraticResidual_def]; simp only [smul_add, smul_sub]
  have hres_le : ∀ j : ℕ, ρ (threeVarQuadraticResidual (u j) x y z) ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)) := fun j ↦ by
    rw [hres_u j]
    have h1 := ρ.map_smul_le_of_norm_le_one (norm_inv_four_pow_le_one j)
      (threeVarQuadraticResidual φ (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    rw [norm_inv_four_pow] at h1
    refine h1.trans ?_; rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (hφ_ineq _ _ _) zero_le
  have hα_tend : Filter.Tendsto
      (fun j : ℕ ↦ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)))
      Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto
        (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
        Filter.atTop (𝓝 0) := by
      rw [show (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)) =
          (fun j : ℕ ↦ 4 * ((4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))) by
        ext j; rw [pow_succ']; ring]
      simpa only [mul_zero] using tendsto_const_nhds.mul (hα_sum x y z).tendsto_atTop_zero
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hu_tend :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hα_tend (fun _ ↦ zero_le) hres_le
  let err : ℕ → ℝ≥0∞ := fun j ↦ ρ (u j (x + y - z) - h (x + y - z)) +
    ρ (u j (x + z - y) - h (x + z - y)) + ρ (u j (y + z - x) - h (y + z - x)) +
    ρ (u j (x - y) - h (x - y)) + ρ (u j (x - z) - h (x - z)) +
    ρ (u j (z - y) - h (z - y)) + ρ (u j x - h x) + ρ (u j y - h y) +
    ρ (u j z - h z) + ρ (threeVarQuadraticResidual (u j) x y z)
  have hbound12 : ∀ j : ℕ,
      ρ ((RCLike.ofReal (1 / 12) : 𝕜) • threeVarQuadraticResidual h x y z) ≤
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
    rw [hsum_vec, ← Finset.mul_sum] at hconv
    simp only [Fin.sum_univ_succ, Fin.isValue, vec, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hconv
    rw [ρ.map_sub_rev (h (x + y - z)), ρ.map_sub_rev (h (x + z - y)),
      ρ.map_sub_rev (h (y + z - x))] at hconv
    simpa only [err, add_assoc] using hconv
  have ht : ∀ t : X, Filter.Tendsto (fun j : ℕ ↦ ρ (u j t - h t)) Filter.atTop (𝓝 0) :=
    fun t ↦ ρ.tendsto_iff.mp (htend t)
  have hrhs_tend : Filter.Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / 12) * err j)
      Filter.atTop (𝓝 0) := by
    have hs : Filter.Tendsto err Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using
        (((((((((ht (x + y - z)).add (ht (x + z - y))).add (ht (y + z - x))).add
          (ht (x - y))).add (ht (x - z))).add (ht (z - y))).add (ht x)).add (ht y)).add
          (ht z)).add hu_tend
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hs (Or.inr ENNReal.ofReal_ne_top)
  have hsmul0 : (RCLike.ofReal (1 / 12) : 𝕜) • threeVarQuadraticResidual h x y z = 0 :=
    (ρ.map_eq_zero_iff _).mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend hbound12) zero_le)
  calc threeVarQuadraticResidual h x y z
      = ((12 : 𝕜) * (RCLike.ofReal (1 / 12) : 𝕜)) • threeVarQuadraticResidual h x y z := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat,
          mul_one_div_cancel (by norm_num : (12 : 𝕜) ≠ 0), one_smul]
    _ = 0 := by rw [mul_smul, hsmul0, smul_zero]

private lemma inv_four_pow_smul_quadratic {f : X → Y} (hf : IsQuadraticMap f) (k : ℕ) (x : X) :
    (4⁻¹ : 𝕜) ^ k • f (2 ^ k • x) = f x := by
  rw [hf.map_two_pow_smul_of_module 𝕜 k x, ← Nat.cast_smul_eq_nsmul 𝕜 (4 ^ k), Nat.cast_pow,
    Nat.cast_ofNat, smul_smul, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_smul]

/-- Uniqueness of a quadratic approximation in a convex modular space under an error bound
`M : X → ℝ` satisfying `(4 : ℝ)⁻¹ ^ k * M (2 ^ k • x) → 0` as `k → ∞`. -/
theorem unique_of_tendsto_bound (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {φ : X → Y} (M : X → ℝ)
    (hM_tend : ∀ x : X,
      Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k * M (2 ^ k • x)) Filter.atTop (𝓝 0))
    {h₁ h₂ : X → Y} (hq₁ : IsQuadraticMap h₁) (hq₂ : IsQuadraticMap h₂)
    (hb₁ : ∀ x : X, ρ (φ x - h₁ x) ≤ ENNReal.ofReal (M x))
    (hb₂ : ∀ x : X, ρ (φ x - h₂ x) ≤ ENNReal.ofReal (M x)) : h₁ = h₂ := by
  funext x
  have hbound : ∀ k : ℕ, ρ ((RCLike.ofReal (1 / 2) : 𝕜) • (h₁ x - h₂ x)) ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k * M (2 ^ k • x)) := fun k ↦ by
    have hdecomp : (RCLike.ofReal (1 / 2) : 𝕜) • (h₁ x - h₂ x) =
        (RCLike.ofReal (1 / 2) : 𝕜) • ((4⁻¹ : 𝕜) ^ k • (h₁ (2 ^ k • x) - φ (2 ^ k • x))) +
          (RCLike.ofReal (1 / 2) : 𝕜) • ((4⁻¹ : 𝕜) ^ k • (φ (2 ^ k • x) - h₂ (2 ^ k • x))) := by
      simp only [smul_sub, inv_four_pow_smul_quadratic hq₁, inv_four_pow_smul_quadratic hq₂]
      abel_nf
    have h1 := ρ.map_smul_add_le_convex (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      ((4⁻¹ : 𝕜) ^ k • (h₁ (2 ^ k • x) - φ (2 ^ k • x)))
      ((4⁻¹ : 𝕜) ^ k • (φ (2 ^ k • x) - h₂ (2 ^ k • x)))
    have h2 := ρ.map_smul_le_of_norm_le_one (norm_inv_four_pow_le_one k)
      (h₁ (2 ^ k • x) - φ (2 ^ k • x))
    have h3 := ρ.map_smul_le_of_norm_le_one (norm_inv_four_pow_le_one k)
      (φ (2 ^ k • x) - h₂ (2 ^ k • x))
    rw [norm_inv_four_pow, ρ.map_sub_rev (h₁ (2 ^ k • x))] at h2; rw [norm_inv_four_pow] at h3
    have hhalf_sum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hdecomp]
    calc ρ _ ≤ ENNReal.ofReal (1 / 2) * ρ ((4⁻¹ : 𝕜) ^ k • (h₁ (2 ^ k • x) - φ (2 ^ k • x))) +
            ENNReal.ofReal (1 / 2) * ρ ((4⁻¹ : 𝕜) ^ k • (φ (2 ^ k • x) - h₂ (2 ^ k • x))) := h1
      _ ≤ ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) * ENNReal.ofReal (M (2 ^ k • x))) +
            ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) * ENNReal.ofReal (M (2 ^ k • x))) := by
          gcongr <;> [exact h2.trans (mul_le_mul_of_nonneg_left (hb₁ _) zero_le);
            exact h3.trans (mul_le_mul_of_nonneg_left (hb₂ _) zero_le)]
      _ = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k * M (2 ^ k • x)) := by
          rw [← add_mul, hhalf_sum, one_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hrhs_tend : Filter.Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k * M (2 ^ k • x))) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (hM_tend x)
  have hhalf : (RCLike.ofReal (1 / 2) : 𝕜) • (h₁ x - h₂ x) = 0 := (ρ.map_eq_zero_iff _).mp
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend hbound) zero_le)
  refine sub_eq_zero.mp ?_
  calc h₁ x - h₂ x = ((2 : 𝕜) * (RCLike.ofReal (1 / 2) : 𝕜)) • (h₁ x - h₂ x) := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat,
          mul_one_div_cancel (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
    _ = 0 := by rw [mul_smul, hhalf, smul_zero]
private lemma tendsto_series_shift {α : X → X → X → ℝ}
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    (x y z : X) : Filter.Tendsto
      (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k * modularSeriesNonDelta2 α (2 ^ k • x) (2 ^ k • y) (2 ^ k • z))
      Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun j ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)
  have heq : (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k *
      modularSeriesNonDelta2 α (2 ^ k • x) (2 ^ k • y) (2 ^ k • z)) =
      (fun k : ℕ ↦ ∑' j : ℕ, f (j + k)) := by
    ext k; rw [modularSeriesNonDelta2_def, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    dsimp only [f]; rw [two_pow_nsmul_mul j k x, two_pow_nsmul_mul j k y,
      two_pow_nsmul_mul j k z, ← mul_assoc, ← pow_add]; congr 2; ring
  rw [heq]; exact tendsto_tsum_tail_zero (hα_sum x y z)
end DirectMethodHelpers

/-! ### Direct-Method Stability in Complete Convex Modular Spaces Without Δ₂ -/

section Theorem2_1

/-- Direct-method Hyers–Ulam–Găvruta stability of the three-variable quadratic functional equation
in a $\rho$-complete convex modular space without assuming the $\Delta_2$-condition (and without
requiring `φ 0 = 0`), evaluating the majorant series at `(x, 0, x)` unconditionally. -/
theorem theorem2_1_general {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex]
    (hcomp : ρ.IsCompleteSpace) {α : X → X → X → ℝ} (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
        (∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x 0 x)) ∧
        ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ (φ x - h' x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x 0 x)) → h' = h := by
  have hcomp' := (ρ.isCompleteSpace_def ▸ hcomp : ρ.IsComplete (ρ.space : Set Y))
  rw [ρ.isComplete_iff] at hcomp'
  have hsum0 : ∀ t : X, Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • t) 0 (2 ^ j • t) :=
    fun t ↦ by simpa only [smul_zero] using hα_sum t 0 t
  have hφ_step : ∀ x : X, ρ (φ (2 • x) - 4 • φ x) ≤ ENNReal.ofReal (α x 0 x) := fun x ↦ by
    rw [← threeVarQuadraticResidual_two_smul_self φ x]; exact hφ_ineq x 0 x
  have hlim : ∀ x : X, ∃ l ∈ (ρ.space : Set Y),
      ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop l := fun x ↦
    hcomp' (fun n ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) (fun n ↦ Submodule.smul_mem _ _ (hφ_mem _))
      (isCauchySeq_dyadic ρ (fun t ↦ α t 0 t) (fun t ↦ hα_nn t 0 t) hsum0 hφ_step x)
  choose h hh_mem hh_tend using hlim
  have hh_quad : IsQuadraticMap h := limit_isQuadraticMap ρ hα_sum hφ_ineq hh_tend
  have hh_bound : ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x 0 x) :=
    fun x ↦ by
      rw [modularSeriesNonDelta2_def]
      simpa only [smul_zero] using
        dist_limit_le_series ρ (fun t ↦ α t 0 t) (fun t ↦ hα_nn t 0 t) hsum0 hφ_step hh_tend x
  refine ⟨h, ⟨hh_quad, hh_mem, hh_bound, hh_tend⟩, fun h' hq' hb' ↦ ?_⟩
  exact unique_of_tendsto_bound ρ (fun t ↦ modularSeriesNonDelta2 α t 0 t)
    (fun t ↦ by simpa only [smul_zero] using tendsto_series_shift hα_sum t 0 t)
    hq' hh_quad hb' hh_bound

/-- Even-function variant of direct-method Hyers–Ulam–Găvruta stability in a $\rho$-complete
convex modular space without $\Delta_2$: assuming `∀ x, φ (-x) = φ x` (without requiring
`φ 0 = 0`), the error majorant evaluates at `(x, x, 0)`. -/
theorem theorem2_1_even {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex]
    (hcomp : ρ.IsCompleteSpace) {α : X → X → X → ℝ} (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space) (heven : ∀ x : X, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
        (∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x x 0)) ∧
        ∀ x : X, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ (φ x - h' x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x x 0)) → h' = h := by
  obtain ⟨h, ⟨hq, hmem, _, htend⟩, _⟩ := theorem2_1_general hcomp hα_nn hα_sum hφ_mem hφ_ineq
  have hsum0 : ∀ t : X, Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • t) (2 ^ j • t) 0 :=
    fun t ↦ by simpa only [smul_zero] using hα_sum t t 0
  have hφ_step : ∀ x : X, ρ (φ (2 • x) - 4 • φ x) ≤ ENNReal.ofReal (α x x 0) := fun x ↦ by
    have hres : threeVarQuadraticResidual φ x x 0 = φ (2 • x) - 4 • φ x := by
      rw [threeVarQuadraticResidual_self_self_zero, heven x, sub_sub,
        show 3 • φ x + φ x = 4 • φ x from by
          rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]]
    rw [← hres]; exact hφ_ineq x x 0
  have hh_bound : ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α x x 0) :=
    fun x ↦ by
      rw [modularSeriesNonDelta2_def]
      simpa only [smul_zero] using
        dist_limit_le_series ρ (fun t ↦ α t t 0) (fun t ↦ hα_nn t t 0) hsum0 hφ_step htend x
  refine ⟨h, ⟨hq, hmem, hh_bound, htend⟩, fun h' hq' hb' ↦ ?_⟩
  exact unique_of_tendsto_bound ρ (fun t ↦ modularSeriesNonDelta2 α t t 0)
    (fun t ↦ by simpa only [smul_zero] using tendsto_series_shift hα_sum t t 0)
    hq' hq hb' hh_bound

/-- Finite real-valued modular specialization of unconditional direct-method stability without
$\Delta_2$, derived from `theorem2_1_general` via `IsRealConvexModular.toFunctionModular`. -/
theorem theorem2_1_real_general {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ₀ : Y → ℝ} (hρ₀ : IsRealConvexModular 𝕜 ρ₀)
    (hcomp : hρ₀.toFunctionModular.IsCompleteSpace) {α : X → X → X → ℝ}
    (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_ineq : ∀ x y z : X, ρ₀ (threeVarQuadraticResidual φ x y z) ≤ α x y z) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x : X, ρ₀ (φ x - h x) ≤ modularSeriesNonDelta2 α x 0 x) ∧
        ∀ x : X, hρ₀.toFunctionModular.Tendsto
          (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ₀ (φ x - h' x) ≤ modularSeriesNonDelta2 α x 0 x) → h' = h := by
  obtain ⟨h, ⟨hq, _, hb, htend⟩, huniq⟩ := theorem2_1_general hcomp hα_nn hα_sum
    (fun _ ↦ by simp) fun x y z ↦ (hρ₀.toFunctionModular_le_ofReal_iff (hα_nn x y z)).2
      (hφ_ineq x y z)
  refine ⟨h, ⟨hq, fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff
    (modularSeriesNonDelta2_nonneg hα_nn x 0 x)).1 (hb x), htend⟩, fun h' hq' hb' ↦
    huniq h' hq' fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff
      (modularSeriesNonDelta2_nonneg hα_nn x 0 x)).2 (hb' x)⟩

/-- Finite real-valued modular specialization of even-function direct-method stability without
$\Delta_2$, derived from `theorem2_1_even` via `IsRealConvexModular.toFunctionModular`. -/
theorem theorem2_1_real_even {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ₀ : Y → ℝ} (hρ₀ : IsRealConvexModular 𝕜 ρ₀)
    (hcomp : hρ₀.toFunctionModular.IsCompleteSpace) {α : X → X → X → ℝ}
    (hα_nn : ∀ x y z : X, 0 ≤ α x y z)
    (hα_sum : ∀ x y z : X,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (heven : ∀ x : X, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z : X, ρ₀ (threeVarQuadraticResidual φ x y z) ≤ α x y z) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x : X, ρ₀ (φ x - h x) ≤ modularSeriesNonDelta2 α x x 0) ∧
        ∀ x : X, hρ₀.toFunctionModular.Tendsto
          (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x : X, ρ₀ (φ x - h' x) ≤ modularSeriesNonDelta2 α x x 0) → h' = h := by
  obtain ⟨h, ⟨hq, _, hb, htend⟩, huniq⟩ := theorem2_1_even hcomp hα_nn hα_sum
    (fun _ ↦ by simp) heven fun x y z ↦ (hρ₀.toFunctionModular_le_ofReal_iff (hα_nn x y z)).2
      (hφ_ineq x y z)
  refine ⟨h, ⟨hq, fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff
    (modularSeriesNonDelta2_nonneg hα_nn x x 0)).1 (hb x), htend⟩, fun h' hq' hb' ↦
    huniq h' hq' fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff
      (modularSeriesNonDelta2_nonneg hα_nn x x 0)).2 (hb' x)⟩

end Theorem2_1

end Papers.arxiv_2505_07822
