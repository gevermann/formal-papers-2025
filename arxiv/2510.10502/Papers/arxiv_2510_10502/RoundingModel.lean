module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.Extraction
public import Papers.arxiv_2510_10502.CompoundPerturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Rounding Tape, Relative Minor Bounds, and Positive Scaling

This module formalizes the rounding-tape carrier `RoundEnv`, rounded scalar floating-point
operations (`flMulUnit`, `flDiv`, `flSqrt`, extending `FloatingPoint.flAdd` and
`FloatingPoint.flMul`), `N`-step relative error bounds (`stepRelBound`), relative approximation
predicates (`RelApprox`, `PosScale`), and compound-minor perturbation lemmas for Rong Huang and
Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.RoundEnv`, `Papers.arxiv_2510_10502.RoundEnv.zero`,
  `Papers.arxiv_2510_10502.RoundEnv.BoundedBy`, `Papers.arxiv_2510_10502.RoundEnv.sub`:
  rounding perturbation streams with unit-roundoff bounds and Cantor-paired sub-streams.
* `Papers.arxiv_2510_10502.flMulUnit`, `Papers.arxiv_2510_10502.flDiv`,
  `Papers.arxiv_2510_10502.flSqrt`: rounded scalar arithmetic extending `FloatingPoint.flAdd`,
  `FloatingPoint.flMul`, and `FloatingPoint.IsFloatRound`.
* `Papers.arxiv_2510_10502.stepRelBound`, `Papers.arxiv_2510_10502.RelApprox`,
  `Papers.arxiv_2510_10502.PosScale`: step-count relative error bounds, relative approximation,
  and positive scaling invariance.
* `Papers.arxiv_2510_10502.HasRelMinorPerturb.trans_stepRelBound`,
  `Papers.arxiv_2510_10502.HasRelMinorPerturb.mul_stepRelBound`,
  `Papers.arxiv_2510_10502.HasRelMinorPerturb.eq_of_zero`: step-additive compound-minor
  perturbation composition.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.3
  (lines 853, 861–908).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def isFloatRound_flAdd isFloatRound_flMul)

noncomputable section

/-! ### 1. Rounding environment, scalar floating-point ops, and `stepRelBound` -/

section RoundEnvAndRelBound

/-- Stream of relative rounding perturbations $\delta_k$ indexed by natural tape positions. -/
structure RoundEnv where
  /-- Relative rounding error $\delta_k$ at slot `k`. -/
  pert : ℕ → ℝ

/-- Zero rounding perturbation stream (exact arithmetic). -/
def RoundEnv.zero : RoundEnv := ⟨fun _ ↦ 0⟩

@[simp, grind =] theorem RoundEnv.zero_pert (k : ℕ) : RoundEnv.zero.pert k = 0 := by rfl

/-- Predicate stating that every perturbation in `ρ` has magnitude at most `μ`. -/
def RoundEnv.BoundedBy (ρ : RoundEnv) (μ : ℝ) : Prop := ∀ k, |ρ.pert k| ≤ μ

/-- Definitional expansion of `RoundEnv.BoundedBy`. -/
theorem RoundEnv.boundedBy_def (ρ : RoundEnv) (μ : ℝ) :
    ρ.BoundedBy μ = (∀ k, |ρ.pert k| ≤ μ) := by rfl

@[simp, grind =] theorem RoundEnv.boundedBy_iff (ρ : RoundEnv) (μ : ℝ) :
    ρ.BoundedBy μ ↔ ∀ k, |ρ.pert k| ≤ μ := by rfl

/-- Pointwise bound extracted from `RoundEnv.BoundedBy`. -/
theorem RoundEnv.BoundedBy.apply {ρ : RoundEnv} {μ : ℝ} (h : ρ.BoundedBy μ) (k : ℕ) :
    |ρ.pert k| ≤ μ := h k

/-- The zero perturbation stream satisfies `RoundEnv.BoundedBy μ` whenever `0 ≤ μ`. -/
theorem RoundEnv.boundedBy_zero {μ : ℝ} (hμ : 0 ≤ μ) : RoundEnv.zero.BoundedBy μ :=
  fun _ ↦ by simpa using hμ

/-- Disjoint sub-stream indexed via Cantor pairing `Nat.pair tag k`. -/
def RoundEnv.sub (tag : ℕ) (ρ : RoundEnv) : RoundEnv := ⟨fun k ↦ ρ.pert (Nat.pair tag k)⟩

@[simp, grind =] theorem RoundEnv.sub_pert (tag : ℕ) (ρ : RoundEnv) (k : ℕ) :
    (ρ.sub tag).pert k = ρ.pert (Nat.pair tag k) := by rfl

@[simp] theorem RoundEnv.sub_zero (tag : ℕ) : RoundEnv.zero.sub tag = RoundEnv.zero := by rfl

/-- `RoundEnv.BoundedBy μ` is inherited by every sub-stream `ρ.sub tag`. -/
theorem RoundEnv.BoundedBy.sub {ρ : RoundEnv} {μ : ℝ} (h : ρ.BoundedBy μ) (tag : ℕ) :
    (ρ.sub tag).BoundedBy μ := fun k ↦ h (Nat.pair tag k)

/-- Unit-aware floating-point multiplication exact at `0` and `1` operands. -/
def flMulUnit (x y δ : ℝ) : ℝ :=
  if x = 0 ∨ y = 0 then 0 else if x = 1 then y else if y = 1 then x else flMul x y δ

/-- Floating-point division $(x / y)(1 + \delta)$. -/
def flDiv (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

/-- Floating-point square root $\sqrt{x}(1 + \delta)$. -/
def flSqrt (x δ : ℝ) : ℝ := Real.sqrt x * (1 + δ)

/-- Definitional expansion of `flMulUnit`. -/
theorem flMulUnit_def (x y δ : ℝ) : flMulUnit x y δ =
    if x = 0 ∨ y = 0 then 0 else if x = 1 then y else if y = 1 then x else flMul x y δ := by rfl

/-- Definitional expansion of `flDiv`. -/
theorem flDiv_def (x y δ : ℝ) : flDiv x y δ = (x / y) * (1 + δ) := by rfl

/-- Definitional expansion of `flSqrt`. -/
theorem flSqrt_def (x δ : ℝ) : flSqrt x δ = Real.sqrt x * (1 + δ) := by rfl

theorem flAdd_zero_pert (x y : ℝ) : flAdd x y 0 = x + y := by simp [flAdd_def]
theorem flMul_zero_pert (x y : ℝ) : flMul x y 0 = x * y := by simp [flMul_def]

@[simp] theorem flMulUnit_zero_pert (x y : ℝ) : flMulUnit x y 0 = x * y := by
  classical rw [flMulUnit_def]; split_ifs with h0 hx1 hy1
  · rcases h0 with rfl | rfl <;> simp
  · subst hx1; ring
  · subst hy1; ring
  · simp

@[simp] theorem flDiv_zero_pert (x y : ℝ) : flDiv x y 0 = x / y := by simp [flDiv_def]
@[simp] theorem flSqrt_zero_pert (x : ℝ) : flSqrt x 0 = Real.sqrt x := by simp [flSqrt_def]

@[simp] theorem flMulUnit_zero_left (y δ : ℝ) : flMulUnit 0 y δ = 0 := by simp [flMulUnit_def]
@[simp] theorem flMulUnit_zero_right (x δ : ℝ) : flMulUnit x 0 δ = 0 := by simp [flMulUnit_def]
@[simp] theorem flMulUnit_one_left (y δ : ℝ) : flMulUnit 1 y δ = y := by
  classical simp only [flMulUnit_def, one_ne_zero, false_or, ↓reduceIte]
  split_ifs with hy <;> simp [hy]
@[simp] theorem flMulUnit_one_right (x δ : ℝ) : flMulUnit x 1 δ = x := by
  classical simp only [flMulUnit_def, one_ne_zero, or_false, ↓reduceIte]
  split_ifs <;> simp_all

/-- Bridge from `flMulUnit` to `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flMulUnit {μ x y δ : ℝ} (hμ : 0 ≤ μ) (hδ : |δ| ≤ μ) :
    FloatingPoint.IsFloatRound μ (x * y) (flMulUnit x y δ) := by
  classical rw [FloatingPoint.isFloatRound_iff, flMulUnit_def]; split_ifs with h0 hx1 hy1
  · exact ⟨0, by simpa using hμ, by rcases h0 with rfl | rfl <;> simp⟩
  · exact ⟨0, by simpa using hμ, by subst hx1; ring⟩
  · exact ⟨0, by simpa using hμ, by subst hy1; ring⟩
  · exact ⟨δ, hδ, flMul_def x y δ⟩

/-- Bridge from `flDiv` to `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flDiv {μ x y δ : ℝ} (hδ : |δ| ≤ μ) :
    FloatingPoint.IsFloatRound μ (x / y) (flDiv x y δ) :=
  (FloatingPoint.isFloatRound_iff _ _ _).mpr ⟨δ, hδ, flDiv_def x y δ⟩

/-- Bridge from `flSqrt` to `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_flSqrt {μ x δ : ℝ} (hδ : |δ| ≤ μ) :
    FloatingPoint.IsFloatRound μ (Real.sqrt x) (flSqrt x δ) :=
  (FloatingPoint.isFloatRound_iff _ _ _).mpr ⟨δ, hδ, flSqrt_def x δ⟩

private lemma one_add_pos_of_abs_le {δ μ : ℝ} (hδ : |δ| ≤ μ) (hμ1 : μ < 1) : 0 < 1 + δ := by
  linarith [neg_le_abs δ]

/-- Exact zero-preservation equivalence for `flAdd` on nonnegative operands. -/
theorem flAdd_eq_zero_iff {x y δ μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    flAdd x y δ = 0 ↔ x = 0 ∧ y = 0 := by
  rw [flAdd_def, mul_eq_zero, or_iff_left (one_add_pos_of_abs_le hδ hμ1).ne']
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- Nonnegativity preservation of `flAdd`. -/
theorem flAdd_nonneg {x y δ μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 ≤ flAdd x y δ := by
  rw [flAdd_def]; exact mul_nonneg (add_nonneg hx hy) (one_add_pos_of_abs_le hδ hμ1).le

/-- Strict positivity preservation of `flAdd`. -/
theorem flAdd_pos {x y δ μ : ℝ} (hxy : 0 < x + y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 < flAdd x y δ := by
  rw [flAdd_def]; exact mul_pos hxy (one_add_pos_of_abs_le hδ hμ1)

/-- Exact zero-preservation equivalence for `flMul`. -/
theorem flMul_eq_zero_iff {x y δ μ : ℝ} (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    flMul x y δ = 0 ↔ x = 0 ∨ y = 0 := by
  rw [flMul_def, mul_eq_zero, or_iff_left (one_add_pos_of_abs_le hδ hμ1).ne', mul_eq_zero]

/-- Nonnegativity preservation of `flMul`. -/
theorem flMul_nonneg {x y δ μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 ≤ flMul x y δ := by
  rw [flMul_def]; exact mul_nonneg (mul_nonneg hx hy) (one_add_pos_of_abs_le hδ hμ1).le

/-- Strict positivity preservation of `flMul`. -/
theorem flMul_pos {x y δ μ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 < flMul x y δ := by
  rw [flMul_def]; exact mul_pos (mul_pos hx hy) (one_add_pos_of_abs_le hδ hμ1)

/-- Exactness of `flMulUnit` when both arguments are in `{0, 1}`. -/
theorem flMulUnit_of_unit {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (δ : ℝ) :
    flMulUnit x y δ = x * y := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Exact zero-preservation equivalence for `flMulUnit`. -/
theorem flMulUnit_eq_zero_iff {x y δ μ : ℝ} (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    flMulUnit x y δ = 0 ↔ x = 0 ∨ y = 0 := by
  classical rw [flMulUnit_def]; split_ifs with h0
  · simp [h0]
  · push Not at h0; simp [h0.1, h0.2]
  · push Not at h0; simp [h0.1, h0.2]
  · exact flMul_eq_zero_iff hδ hμ1

/-- Nonnegativity preservation of `flMulUnit`. -/
theorem flMulUnit_nonneg {x y δ μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 ≤ flMulUnit x y δ := by
  classical rw [flMulUnit_def]; split_ifs; exacts [le_rfl, hy, hx, flMul_nonneg hx hy hδ hμ1]

/-- Exact zero-preservation equivalence for `flDiv`. -/
theorem flDiv_eq_zero_iff {x y δ μ : ℝ} (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    flDiv x y δ = 0 ↔ x = 0 ∨ y = 0 := by
  rw [flDiv_def, mul_eq_zero, or_iff_left (one_add_pos_of_abs_le hδ hμ1).ne', div_eq_zero_iff]

/-- Nonnegativity preservation of `flDiv`. -/
theorem flDiv_nonneg {x y δ μ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 ≤ flDiv x y δ := mul_nonneg (div_nonneg hx hy) (one_add_pos_of_abs_le hδ hμ1).le

/-- Strict positivity preservation of `flDiv`. -/
theorem flDiv_pos {x y δ μ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    0 < flDiv x y δ := mul_pos (div_pos hx hy) (one_add_pos_of_abs_le hδ hμ1)

/-- Exact zero-preservation equivalence for `flSqrt`. -/
theorem flSqrt_eq_zero_iff {x δ μ : ℝ} (hx : 0 ≤ x) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    flSqrt x δ = 0 ↔ x = 0 := by
  rw [flSqrt_def, mul_eq_zero, or_iff_left (one_add_pos_of_abs_le hδ hμ1).ne', Real.sqrt_eq_zero hx]

/-- Nonnegativity preservation of `flSqrt`. -/
theorem flSqrt_nonneg {x δ μ : ℝ} (hδ : |δ| ≤ μ) (hμ1 : μ < 1) : 0 ≤ flSqrt x δ :=
  mul_nonneg (Real.sqrt_nonneg x) (one_add_pos_of_abs_le hδ hμ1).le

/-- Strict positivity preservation of `flSqrt`. -/
theorem flSqrt_pos {x δ μ : ℝ} (hx : 0 < x) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) : 0 < flSqrt x δ :=
  mul_pos (Real.sqrt_pos.mpr hx) (one_add_pos_of_abs_le hδ hμ1)

/-- Exact `N`-step relative error bound $(1 - \mu)^{-N} - 1$. -/
def stepRelBound (N : ℕ) (μ : ℝ) : ℝ := (1 - μ)⁻¹ ^ N - 1

/-- Definitional expansion of `stepRelBound`. -/
theorem stepRelBound_def (N : ℕ) (μ : ℝ) : stepRelBound N μ = (1 - μ)⁻¹ ^ N - 1 := by rfl

@[simp] theorem stepRelBound_zero_left (μ : ℝ) : stepRelBound 0 μ = 0 := by simp [stepRelBound_def]
@[simp] theorem stepRelBound_zero_right (N : ℕ) : stepRelBound N 0 = 0 := by simp [stepRelBound_def]

/-- Nonnegativity of `stepRelBound N μ` for `0 ≤ μ < 1`. -/
theorem stepRelBound_nonneg (N : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    0 ≤ stepRelBound N μ := by
  rw [stepRelBound_def, sub_nonneg]
  exact one_le_pow₀ ((one_le_inv₀ (by linarith)).mpr (by linarith))

/-- Monotonicity of `stepRelBound` in the step count `N`. -/
theorem stepRelBound_mono_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    stepRelBound N₁ μ ≤ stepRelBound N₂ μ := by
  rw [stepRelBound_def, stepRelBound_def]
  have h1 : 1 ≤ (1 - μ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  linarith [pow_le_pow_right₀ h1 hN]

/-- Multiplicative composition identity for `1 + stepRelBound`. -/
theorem stepRelBound_comp (N₁ N₂ : ℕ) (μ : ℝ) :
    (1 + stepRelBound N₁ μ) * (1 + stepRelBound N₂ μ) - 1 = stepRelBound (N₁ + N₂) μ := by
  rw [stepRelBound_def, stepRelBound_def, stepRelBound_def, pow_add]; ring

/-- Linearized fraction upper bound $(1 - \mu)^{-N} - 1 \le N\mu / (1 - N\mu)$ when $N\mu < 1$. -/
theorem stepRelBound_le_div {N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hNμ : (N : ℝ) * μ < 1) :
    stepRelBound N μ ≤ (N : ℝ) * μ / (1 - (N : ℝ) * μ) := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
  · simp
  · have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hμ1 : μ < 1 := lt_of_le_of_lt (by nlinarith) hNμ
    have hbern : ∀ k : ℕ, 1 - (k : ℝ) * μ ≤ (1 - μ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]; nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg μ)]
    have hden : 0 < 1 - (N : ℝ) * μ := by linarith
    have hinv : ((1 - μ) ^ N)⁻¹ ≤ (1 - (N : ℝ) * μ)⁻¹ := inv_anti₀ hden (hbern N)
    rw [stepRelBound_def, inv_pow]
    have heq : (1 - (N : ℝ) * μ)⁻¹ - 1 = (N : ℝ) * μ / (1 - (N : ℝ) * μ) := by
      field_simp [hden.ne']; ring
    linarith

/-- Koev's singular-value bound composition: if $2 N \mu < 1$, then `stepRelBound N μ < 1` and
$2 \eta / (1 - \eta) \le 2 N \mu / (1 - 2 N \mu)$ for $\eta = \mathrm{stepRelBound}(N, \mu)$. -/
theorem two_mul_stepRelBound_div_le {N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (h2Nμ : 2 * (N : ℝ) * μ < 1) :
    stepRelBound N μ < 1 ∧
      2 * stepRelBound N μ / (1 - stepRelBound N μ) ≤
        2 * (N : ℝ) * μ / (1 - 2 * (N : ℝ) * μ) := by
  have hx0 : 0 ≤ (N : ℝ) * μ := mul_nonneg (Nat.cast_nonneg N) hμ0
  have h1x : 0 < 1 - (N : ℝ) * μ := by linarith
  have h12x : 0 < 1 - 2 * (N : ℝ) * μ := by linarith
  have hle : stepRelBound N μ ≤ (N : ℝ) * μ / (1 - (N : ℝ) * μ) :=
    stepRelBound_le_div hμ0 (by linarith)
  have hη1 : stepRelBound N μ < 1 := lt_of_le_of_lt hle ((div_lt_one h1x).mpr (by linarith))
  refine ⟨hη1, (div_le_div_iff₀ (by linarith) h12x).mpr ?_⟩
  nlinarith [(le_div_iff₀ h1x).mp hle]

/-- Relative `k`-step scalar approximation predicate: `xHat = α * x` for some scaling factor
`α ∈ [(1 - μ)^k, (1 - μ)⁻¹^k]`. -/
def RelApprox (k : ℕ) (μ x xHat : ℝ) : Prop :=
  ∃ α : ℝ, (1 - μ) ^ k ≤ α ∧ α ≤ (1 - μ)⁻¹ ^ k ∧ xHat = α * x

/-- Definitional expansion of `RelApprox`. -/
theorem relApprox_def (k : ℕ) (μ x xHat : ℝ) :
    RelApprox k μ x xHat ↔
      ∃ α : ℝ, (1 - μ) ^ k ≤ α ∧ α ≤ (1 - μ)⁻¹ ^ k ∧ xHat = α * x := Iff.rfl

lemma relApprox_refl (μ x : ℝ) : RelApprox 0 μ x x := ⟨1, by simp, by simp, by ring⟩

lemma relApprox_symm {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1) (h : RelApprox k μ x xHat) :
    RelApprox k μ xHat x := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h
  have hpos : 0 < (1 - μ) ^ k := pow_pos (by linarith) k
  have hα : 0 < α := lt_of_lt_of_le hpos hlo
  refine ⟨α⁻¹, ?_, ?_, by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]⟩
  · rw [← inv_inv ((1 - μ) ^ k), ← inv_pow]; exact inv_anti₀ hα hhi
  · rw [inv_pow]; exact inv_anti₀ hpos hlo

lemma relApprox_mul {k₁ k₂ : ℕ} {μ x₁ xHat₁ x₂ xHat₂ : ℝ} (hμ1 : μ < 1)
    (h₁ : RelApprox k₁ μ x₁ xHat₁) (h₂ : RelApprox k₂ μ x₂ xHat₂) :
    RelApprox (k₁ + k₂) μ (x₁ * x₂) (xHat₁ * xHat₂) := by
  obtain ⟨α₁, hlo₁, hhi₁, rfl⟩ := h₁; obtain ⟨α₂, hlo₂, hhi₂, rfl⟩ := h₂
  have hp₁ : 0 ≤ (1 - μ) ^ k₁ := pow_nonneg (by linarith) k₁
  have hp₂ : 0 ≤ (1 - μ) ^ k₂ := pow_nonneg (by linarith) k₂
  refine ⟨α₁ * α₂, ?_, ?_, by ring⟩
  · rw [pow_add]; exact mul_le_mul hlo₁ hlo₂ hp₂ (le_trans hp₁ hlo₁)
  · rw [pow_add]
    exact mul_le_mul hhi₁ hhi₂ (le_trans hp₂ hlo₂) (pow_nonneg (inv_nonneg.mpr (by linarith)) k₁)

lemma relApprox_trans {k₁ k₂ : ℕ} {μ x y z : ℝ} (hμ1 : μ < 1)
    (h₁ : RelApprox k₁ μ x y) (h₂ : RelApprox k₂ μ y z) : RelApprox (k₁ + k₂) μ x z := by
  obtain ⟨α₁, l₁, u₁, rfl⟩ := h₁; obtain ⟨α₂, l₂, u₂, rfl⟩ := h₂
  obtain ⟨β, hb1, hb2, hbeq⟩ := relApprox_mul (x₁ := 1) (x₂ := 1) hμ1
    ⟨α₁, l₁, u₁, by ring⟩ ⟨α₂, l₂, u₂, by ring⟩
  exact ⟨β, hb1, hb2, by linear_combination x * hbeq⟩

lemma relApprox_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {μ x xHat : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (h : RelApprox k₁ μ x xHat) : RelApprox k₂ μ x xHat := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h
  exact ⟨α, le_trans (pow_le_pow_of_le_one (by linarith) (by linarith) hk) hlo,
    le_trans hhi (pow_le_pow_right₀ ((one_le_inv₀ (by linarith)).mpr (by linarith)) hk), rfl⟩

lemma relApprox_eq_zero_iff {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1)
    (h : RelApprox k μ x xHat) : xHat = 0 ↔ x = 0 := by
  obtain ⟨α, hlo, _, rfl⟩ := h
  rw [mul_eq_zero, or_iff_right (lt_of_lt_of_le (pow_pos (by linarith) k) hlo).ne']

lemma relApprox_nonneg {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1) (hx : 0 ≤ x)
    (h : RelApprox k μ x xHat) : 0 ≤ xHat := by
  obtain ⟨α, hlo, _, rfl⟩ := h; exact mul_nonneg (le_trans (pow_nonneg (by linarith) k) hlo) hx

lemma relApprox_one_round {μ x δ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hδ : |δ| ≤ μ) :
    RelApprox 1 μ x (x * (1 + δ)) := by
  have habs := abs_le.mp hδ; have h1sub : 0 < 1 - μ := by linarith
  refine ⟨1 + δ, by simp; linarith, ?_, by ring⟩
  rw [pow_one, ← one_div, le_div_iff₀ h1sub]; nlinarith [sq_nonneg μ]

lemma relApprox_flMulUnit {μ x y δ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hδ : |δ| ≤ μ) :
    RelApprox 1 μ (x * y) (flMulUnit x y δ) := by
  classical rw [flMulUnit_def]; split_ifs with h0 hx1 hy1
  · exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1
      (by rcases h0 with rfl | rfl <;> simpa using relApprox_refl μ 0)
  · subst hx1; exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (by simpa using relApprox_refl μ y)
  · subst hy1; exact relApprox_mono (Nat.zero_le 1) hμ0 hμ1 (by simpa using relApprox_refl μ x)
  · rw [flMul_def]; exact relApprox_one_round hμ0 hμ1 hδ

lemma relApprox_inv {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1)
    (h : RelApprox k μ x xHat) : RelApprox k μ x⁻¹ xHat⁻¹ := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h
  have hpos : 0 < (1 - μ) ^ k := pow_pos (by linarith) k
  have hα : 0 < α := lt_of_lt_of_le hpos hlo
  refine ⟨α⁻¹, ?_, ?_, mul_inv α x⟩
  · rw [← inv_inv ((1 - μ) ^ k), ← inv_pow]; exact inv_anti₀ hα hhi
  · rw [inv_pow]; exact inv_anti₀ hpos hlo

lemma relApprox_div {k₁ k₂ : ℕ} {μ x₁ xHat₁ x₂ xHat₂ : ℝ} (hμ1 : μ < 1)
    (h₁ : RelApprox k₁ μ x₁ xHat₁) (h₂ : RelApprox k₂ μ x₂ xHat₂) :
    RelApprox (k₁ + k₂) μ (x₁ / x₂) (xHat₁ / xHat₂) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact relApprox_mul hμ1 h₁ (relApprox_inv hμ1 h₂)

lemma relApprox_add {k : ℕ} {μ x y xHat yHat : ℝ} (_hμ1 : μ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : RelApprox k μ x xHat) (h₂ : RelApprox k μ y yHat) :
    RelApprox k μ (x + y) (xHat + yHat) := by
  obtain ⟨α₁, l₁, u₁, rfl⟩ := h₁; obtain ⟨α₂, l₂, u₂, rfl⟩ := h₂
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0, mul_zero, mul_zero, add_zero]
    exact ⟨α₁, l₁, u₁, (mul_zero α₁).symm⟩
  · refine ⟨(α₁ * x + α₂ * y) / (x + y), ?_, ?_, (div_mul_cancel₀ _ hpos.ne').symm⟩
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith

lemma relApprox_sqrt {k : ℕ} {μ x xHat : ℝ} (_hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (h : RelApprox k μ x xHat) : RelApprox k μ (Real.sqrt x) (Real.sqrt xHat) := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h
  have h1sub : 0 < 1 - μ := by linarith
  have hpow_le : (1 - μ) ^ k ≤ 1 := pow_le_one₀ h1sub.le (by linarith)
  have hinv_ge : 1 ≤ (1 - μ)⁻¹ ^ k := one_le_pow₀ ((one_le_inv₀ h1sub).mpr (by linarith))
  have hα : 0 ≤ α := le_trans (pow_nonneg h1sub.le k) hlo
  refine ⟨Real.sqrt α, ?_, ?_, Real.sqrt_mul hα x⟩
  · have h1 : (1 - μ) ^ k ≤ Real.sqrt ((1 - μ) ^ k) := by
      calc (1 - μ) ^ k = Real.sqrt (((1 - μ) ^ k) ^ 2) :=
            (Real.sqrt_sq (pow_nonneg h1sub.le k)).symm
        _ ≤ Real.sqrt ((1 - μ) ^ k) := by
            apply Real.sqrt_le_sqrt; rw [sq]
            exact mul_le_of_le_one_left (pow_nonneg h1sub.le k) hpow_le
    exact h1.trans (Real.sqrt_le_sqrt hlo)
  · have h2 : Real.sqrt ((1 - μ)⁻¹ ^ k) ≤ (1 - μ)⁻¹ ^ k := by
      calc Real.sqrt ((1 - μ)⁻¹ ^ k) ≤ Real.sqrt (((1 - μ)⁻¹ ^ k) ^ 2) := by
            apply Real.sqrt_le_sqrt; rw [sq]
            exact le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr h1sub.le) k) hinv_ge
        _ = (1 - μ)⁻¹ ^ k := Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr h1sub.le) k)
    exact (Real.sqrt_le_sqrt hhi).trans h2

lemma relApprox_ite {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : Q ↔ P)
    {k : ℕ} {μ a₁ a₂ b₁ b₂ : ℝ} (ha : RelApprox k μ a₁ a₂) (hb : RelApprox k μ b₁ b₂) :
    RelApprox k μ (if P then a₁ else b₁) (if Q then a₂ else b₂) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mpr h)]; exact ha
  · rw [ite_eq_right h, ite_eq_right (mt hPQ.mp h)]; exact hb

lemma ite2_eq_of_iff {P₁ P₂ Q₁ Q₂ : Prop} [Decidable P₁] [Decidable P₂]
    [Decidable Q₁] [Decidable Q₂] (hP : P₁ ↔ P₂) (hQ : Q₁ ↔ Q₂) (a b c : ℝ) :
    (if P₁ then a else if Q₁ then b else c) = (if P₂ then a else if Q₂ then b else c) := by
  by_cases hp : P₂
  · rw [ite_eq_left (hP.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (mt hP.mp hp), ite_eq_right hp]
    by_cases hq : Q₂ <;> [rw [ite_eq_left (hQ.mpr hq), ite_eq_left hq];
      rw [ite_eq_right (mt hQ.mp hq), ite_eq_right hq]]

lemma relApprox_to_rel_pert {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1)
    (h : RelApprox k μ x xHat) : ∃ δ : ℝ, |δ| ≤ stepRelBound k μ ∧ xHat = (1 + δ) * x := by
  obtain ⟨α, hlo, hhi, rfl⟩ := h
  refine ⟨α - 1, abs_le.mpr ⟨?_, by rw [stepRelBound_def]; linarith⟩, by ring⟩
  set t : ℝ := (1 - μ) ^ k; have ht : 0 < t := pow_pos (by linarith) k
  have hsq : 0 ≤ (1 - t) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have hid : t⁻¹ - 1 - (1 - t) = (1 - t) ^ 2 / t := by field_simp [ht.ne']
  rw [stepRelBound_def, inv_pow]; linarith

/-- Transitivity of `HasRelMinorPerturb` adding step counts in `stepRelBound`. -/
theorem HasRelMinorPerturb.trans_stepRelBound {m n : ℕ} {N₁ N₂ : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {A B C : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : HasRelMinorPerturb (stepRelBound N₁ μ) A B)
    (h₂ : HasRelMinorPerturb (stepRelBound N₂ μ) B C) :
    HasRelMinorPerturb (stepRelBound (N₁ + N₂) μ) A C := by
  have h := h₁.trans (stepRelBound_nonneg N₁ hμ0 hμ1) h₂; rwa [stepRelBound_comp] at h

/-- Multiplicative composition of `HasRelMinorPerturb` adding step counts in `stepRelBound`. -/
theorem HasRelMinorPerturb.mul_stepRelBound {l m n : ℕ} {N₁ N₂ : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {A AHat : Matrix (Fin l) (Fin m) ℝ} {B BHat : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) (hB : B.IsTotallyNonnegRect)
    (h₁ : HasRelMinorPerturb (stepRelBound N₁ μ) A AHat)
    (h₂ : HasRelMinorPerturb (stepRelBound N₂ μ) B BHat) :
    HasRelMinorPerturb (stepRelBound (N₁ + N₂) μ) (A * B) (AHat * BHat) := by
  have h := HasRelMinorPerturb.mul hA hB (stepRelBound_nonneg N₁ hμ0 hμ1)
    (stepRelBound_nonneg N₂ hμ0 hμ1) h₁ h₂
  rwa [stepRelBound_comp] at h

/-- Zero-error `HasRelMinorPerturb 0 A AHat` implies exact matrix equality `AHat = A`. -/
theorem HasRelMinorPerturb.eq_of_zero {m n : ℕ} {A AHat : Matrix (Fin m) (Fin n) ℝ}
    (h : HasRelMinorPerturb 0 A AHat) : AHat = A := by
  ext i j
  obtain ⟨δ, hδ, heq⟩ := hasRelMinorPerturb_iff_forall_orderEmb.mp h 1
    (singleOrderEmb i) (singleOrderEmb j)
  change (AHat.submatrix (fun _ ↦ i) (fun _ ↦ j)).det =
    (1 + δ) * (A.submatrix (fun _ ↦ i) (fun _ ↦ j)).det at heq
  simpa [abs_nonpos_iff.mp hδ, Matrix.det_fin_one] using heq

lemma refl_step {m n : ℕ} (μ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    HasRelMinorPerturb (stepRelBound 0 μ) A A := by
  rw [stepRelBound_zero_left]; exact HasRelMinorPerturb.refl le_rfl A

lemma hasRelMinorPerturb_of_eq {m n : ℕ} {N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {A B : Matrix (Fin m) (Fin n) ℝ} (h : B = A) :
    HasRelMinorPerturb (stepRelBound N μ) A B := by
  rw [h]; exact HasRelMinorPerturb.refl (stepRelBound_nonneg N hμ0 hμ1) A

lemma hasRelMinorPerturb_rangeProdDesc_sum {n a b : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (w : ℕ → ℕ) {F FHat : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ k, a ≤ k → k < b → (F k).IsTotallyNonnegRect)
    (hp : ∀ k, a ≤ k → k < b → HasRelMinorPerturb (stepRelBound (w k) μ) (F k) (FHat k)) :
    HasRelMinorPerturb (stepRelBound (∑ k ∈ Finset.Ico a b, w k) μ)
      (rangeProdDesc a b F) (rangeProdDesc a b FHat) := by
  induction b with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, stepRelBound_zero_left,
      rangeProdDesc_of_le (Nat.zero_le a), rangeProdDesc_of_le (Nat.zero_le a)]
    exact HasRelMinorPerturb.refl le_rfl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, add_comm (∑ k ∈ Finset.Ico a b, w k),
        rangeProdDesc_succ_right hab, rangeProdDesc_succ_right hab]
      exact HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hF b hab (Nat.lt_succ_self b))
        (isTotallyNonnegRect_rangeProdDesc fun k hk1 hk2 ↦ hF k hk1 (Nat.lt_succ_of_lt hk2))
        (hp b hab (Nat.lt_succ_self b))
        (ih (fun k hk1 hk2 ↦ hF k hk1 (Nat.lt_succ_of_lt hk2))
          (fun k hk1 hk2 ↦ hp k hk1 (Nat.lt_succ_of_lt hk2)))
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, stepRelBound_zero_left,
        rangeProdDesc_of_le (by omega), rangeProdDesc_of_le (by omega)]
      exact HasRelMinorPerturb.refl le_rfl _

lemma hasRelMinorPerturb_elemLow_rel (n p : ℕ) {k : ℕ} {μ u v uHat vHat : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hu : RelApprox k μ u uHat) (hv : RelApprox k μ v vHat) :
    HasRelMinorPerturb (stepRelBound k μ) (elemLow n p u v) (elemLow n p uHat vHat) :=
  hasRelMinorPerturb_elemLow n p (stepRelBound_nonneg k hμ0 hμ1)
    (relApprox_to_rel_pert hμ1 hu) (relApprox_to_rel_pert hμ1 hv)

lemma hasRelMinorPerturb_elemUpp_rel (n p : ℕ) {k : ℕ} {μ u v uHat vHat : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hu : RelApprox k μ u uHat) (hv : RelApprox k μ v vHat) :
    HasRelMinorPerturb (stepRelBound k μ) (elemUpp n p u v) (elemUpp n p uHat vHat) :=
  hasRelMinorPerturb_elemUpp n p (stepRelBound_nonneg k hμ0 hμ1)
    (relApprox_to_rel_pert hμ1 hu) (relApprox_to_rel_pert hμ1 hv)

lemma hasRelMinorPerturb_bilow_window (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    {k : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (xBar x xBarHat xHat : ℕ → ℝ)
    (hxBar_nn : ∀ q < n, 0 ≤ xBar q) (hx_nn : ∀ q < n, 0 ≤ x q)
    (hbar_eq : ∀ q < n, (q < a ∨ b ≤ q) → xBarHat q = xBar q)
    (hoff_eq : ∀ q, q + 1 < n → (q < a ∨ b ≤ q) → xHat q = x q)
    (hbar_rel : ∀ q, a ≤ q → q < b → RelApprox k μ (xBar q) (xBarHat q))
    (hoff_rel : ∀ q, a ≤ q → q < b → RelApprox k μ (x q) (xHat q)) :
    HasRelMinorPerturb (stepRelBound (k * (b - a)) μ)
      (bilow n 0 n xBar x) (bilow n 0 n xBarHat xHat) := by
  rw [← bilow_mul_bilow n (Nat.zero_le a) (le_trans hab hbn),
      ← bilow_mul_bilow n (Nat.zero_le a) (le_trans hab hbn),
      ← bilow_mul_bilow n hab hbn, ← bilow_mul_bilow n hab hbn]
  have hpre : bilow n 0 a xBarHat xHat = bilow n 0 a xBar x :=
    bilow_congr_active (fun q hq ↦ by split_ifs with hr; exacts [hbar_eq q hq (Or.inl hr.2), rfl])
      (fun q hq1 ↦ by split_ifs with hr; exacts [hoff_eq q hq1 (Or.inl hr.2), rfl])
  have hsuf : bilow n b n xBarHat xHat = bilow n b n xBar x :=
    bilow_congr_active (fun q hq ↦ by split_ifs with hr; exacts [hbar_eq q hq (Or.inr hr.1), rfl])
      (fun q hq1 ↦ by split_ifs with hr; exacts [hoff_eq q hq1 (Or.inr hr.1), rfl])
  rw [hpre, hsuf]
  have hmid := hasRelMinorPerturb_bilow n a b (stepRelBound_nonneg k hμ0 hμ1)
    (xBar := xBar) (x := x) (xBar' := xBarHat) (x' := xHat)
    (fun q _ hqb ↦ hxBar_nn q (lt_of_lt_of_le hqb hbn))
    (fun q _ hqb ↦ hx_nn q (lt_of_lt_of_le hqb hbn))
    (fun q h1 h2 ↦ relApprox_to_rel_pert hμ1 (hbar_rel q h1 h2))
    (fun q h1 h2 ↦ relApprox_to_rel_pert hμ1 (hoff_rel q h1 h2))
  have hexp : (1 + stepRelBound k μ) ^ (min b n - a) - 1 = stepRelBound (k * (b - a)) μ := by
    rw [min_eq_left hbn, stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]
  rw [hexp] at hmid
  have hcn : ∀ c d, d ≤ n → (bilow n c d xBar x).IsTotallyNonnegRect := fun c d hdn ↦
    isTotallyNonnegRect_bilow n c d (fun q _ hqd ↦ hxBar_nn q (lt_of_lt_of_le hqd hdn))
      (fun q _ hqd ↦ hx_nn q (lt_of_lt_of_le hqd hdn))
  simpa using HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcn 0 a (le_trans hab hbn))
    ((hcn a b hbn).mul (hcn b n le_rfl)) (refl_step μ _)
    (HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 (hcn a b hbn) (hcn b n le_rfl)
      hmid (refl_step μ _))

lemma hasRelMinorPerturb_biupp_window (m a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m)
    {k : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (yBar y yBarHat yHat : ℕ → ℝ)
    (hyBar_nn : ∀ q < m, 0 ≤ yBar q) (hy_nn : ∀ q < m, 0 ≤ y q)
    (hbar_eq : ∀ q < m, (q < a ∨ b ≤ q) → yBarHat q = yBar q)
    (hoff_eq : ∀ q, q + 1 < m → (q < a ∨ b ≤ q) → yHat q = y q)
    (hbar_rel : ∀ q, a ≤ q → q < b → RelApprox k μ (yBar q) (yBarHat q))
    (hoff_rel : ∀ q, a ≤ q → q < b → RelApprox k μ (y q) (yHat q)) :
    HasRelMinorPerturb (stepRelBound (k * (b - a)) μ)
      (biupp m 0 m yBar y) (biupp m 0 m yBarHat yHat) := by
  rw [← hasRelMinorPerturb_transpose_iff, transpose_biupp, transpose_biupp]
  exact hasRelMinorPerturb_bilow_window m a b hab hbm hμ0 hμ1 yBar y yBarHat yHat
    hyBar_nn hy_nn hbar_eq hoff_eq hbar_rel hoff_rel

lemma hasRelMinorPerturb_elemUpp2 (n p : ℕ) {k : ℕ} {μ u₀ v₀ u₁ uHat₀ vHat₀ uHat₁ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hru₀ : RelApprox k μ u₀ uHat₀) (hrv₀ : RelApprox k μ v₀ vHat₀)
    (hru₁ : RelApprox k μ u₁ uHat₁) :
    HasRelMinorPerturb (stepRelBound (2 * k) μ)
      (elemUpp2 n p u₀ v₀ u₁) (elemUpp2 n p uHat₀ vHat₀ uHat₁) := by
  rw [elemUpp2_def, elemUpp2_def]
  have h := hasRelMinorPerturb_biupp n p (p + 2) (stepRelBound_nonneg k hμ0 hμ1)
    (yBar := fun q ↦ if q = p then u₀ else u₁) (y := fun q ↦ if q = p then v₀ else 0)
    (yBar' := fun q ↦ if q = p then uHat₀ else uHat₁)
    (y' := fun q ↦ if q = p then vHat₀ else 0)
    (fun _ _ _ ↦ by split_ifs; exacts [hu₀, hu₁]) (fun _ _ _ ↦ by split_ifs; exacts [hv₀, le_rfl])
    (fun _ _ _ ↦ by
      split_ifs; exacts [relApprox_to_rel_pert hμ1 hru₀, relApprox_to_rel_pert hμ1 hru₁])
    (fun _ _ _ ↦ by
      split_ifs; exacts [relApprox_to_rel_pert hμ1 hrv₀,
        relApprox_to_rel_pert hμ1 (relApprox_mono (Nat.zero_le k) hμ0 hμ1 (relApprox_refl μ 0))])
  have hexp : (1 + stepRelBound k μ) ^ (min (p + 2) n - p) - 1 =
      stepRelBound (k * (min (p + 2) n - p)) μ := by
    rw [stepRelBound_def, stepRelBound_def, add_sub_cancel, ← pow_mul]
  rw [hexp] at h
  exact h.mono (stepRelBound_mono_left
    (by rw [Nat.mul_comm 2 k]; exact Nat.mul_le_mul_left k (by omega)) hμ0 hμ1)

/-- Positive scaling relation `xHat = α * x` with `0 < α`, preserving zero and sign patterns. -/
def PosScale (x xHat : ℝ) : Prop := ∃ α : ℝ, 0 < α ∧ xHat = α * x

/-- Definitional expansion of `PosScale`. -/
theorem posScale_def (x xHat : ℝ) : PosScale x xHat ↔ ∃ α : ℝ, 0 < α ∧ xHat = α * x := Iff.rfl

lemma PosScale.refl (x : ℝ) : PosScale x x := ⟨1, zero_lt_one, (one_mul x).symm⟩

lemma PosScale.trans {x y z : ℝ} (h₁ : PosScale x y) (h₂ : PosScale y z) :
    PosScale x z := by
  obtain ⟨α₁, hα₁, rfl⟩ := h₁; obtain ⟨α₂, hα₂, rfl⟩ := h₂
  exact ⟨α₂ * α₁, mul_pos hα₂ hα₁, (mul_assoc α₂ α₁ x).symm⟩

lemma PosScale.eq_zero_iff {x xHat : ℝ} (h : PosScale x xHat) : xHat = 0 ↔ x = 0 := by
  obtain ⟨α, hα, rfl⟩ := h; exact mul_eq_zero.trans (or_iff_right hα.ne')

lemma PosScale.ne_zero_iff {x xHat : ℝ} (h : PosScale x xHat) : xHat ≠ 0 ↔ x ≠ 0 :=
  not_congr h.eq_zero_iff

lemma PosScale.nonneg {x xHat : ℝ} (hx : 0 ≤ x) (h : PosScale x xHat) : 0 ≤ xHat := by
  obtain ⟨α, hα, rfl⟩ := h; exact mul_nonneg hα.le hx

lemma PosScale.pos {x xHat : ℝ} (hx : 0 < x) (h : PosScale x xHat) : 0 < xHat := by
  obtain ⟨α, hα, rfl⟩ := h; exact mul_pos hα hx

lemma PosScale.mul {x₁ x₂ y₁ y₂ : ℝ} (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) :
    PosScale (x₁ * y₁) (x₂ * y₂) := by
  obtain ⟨α₁, hα₁, rfl⟩ := h₁; obtain ⟨α₂, hα₂, rfl⟩ := h₂
  exact ⟨α₁ * α₂, mul_pos hα₁ hα₂, by ring⟩

lemma PosScale.div {x₁ x₂ y₁ y₂ : ℝ} (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) :
    PosScale (x₁ / y₁) (x₂ / y₂) := by
  obtain ⟨α₁, hα₁, rfl⟩ := h₁; obtain ⟨α₂, hα₂, rfl⟩ := h₂
  exact ⟨α₁ / α₂, div_pos hα₁ hα₂, mul_div_mul_comm α₁ x₁ α₂ y₁⟩

lemma PosScale.add {x₁ x₂ y₁ y₂ : ℝ} (hx : 0 ≤ x₁) (hy : 0 ≤ y₁)
    (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) : PosScale (x₁ + y₁) (x₂ + y₂) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x₁ = 0 := by linarith
    have hy0 : y₁ = 0 := by linarith
    rw [hx0, hy0, h₁.eq_zero_iff.mpr hx0, h₂.eq_zero_iff.mpr hy0, add_zero]; exact .refl 0
  · have hpos₂ : 0 < x₂ + y₂ := by
      rcases lt_or_eq_of_le hx with hx' | rfl
      · obtain ⟨α, hα, rfl⟩ := h₁; linarith [mul_pos hα hx', h₂.nonneg hy]
      · obtain ⟨α, hα, rfl⟩ := h₂; linarith [mul_pos hα (show 0 < y₁ by linarith), h₁.nonneg le_rfl]
    exact ⟨(x₂ + y₂) / (x₁ + y₁), div_pos hpos₂ hpos, (div_mul_cancel₀ _ hpos.ne').symm⟩

lemma PosScale.ite {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : Q ↔ P)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : PosScale a₁ a₂) (hb : PosScale b₁ b₂) :
    PosScale (if P then a₁ else b₁) (if Q then a₂ else b₂) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mpr h)]; exact ha
  · rw [ite_eq_right h, ite_eq_right (mt hPQ.mp h)]; exact hb

lemma PosScale.of_relApprox {k : ℕ} {μ x xHat : ℝ} (hμ1 : μ < 1)
    (h : RelApprox k μ x xHat) : PosScale x xHat := by
  obtain ⟨α, hlo, _, rfl⟩ := h; exact ⟨α, lt_of_lt_of_le (pow_pos (by linarith) k) hlo, rfl⟩

lemma PosScale.flAdd {x₁ x₂ y₁ y₂ δ μ : ℝ} (hx : 0 ≤ x₁) (hy : 0 ≤ y₁)
    (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    PosScale (x₁ + y₁) (FloatingPoint.flAdd x₂ y₂ δ) :=
  (h₁.add hx hy h₂).trans ⟨1 + δ, one_add_pos_of_abs_le hδ hμ1, by rw [flAdd_def]; ring⟩

lemma PosScale.flMul {x₁ x₂ y₁ y₂ δ μ : ℝ}
    (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    PosScale (x₁ * y₁) (FloatingPoint.flMul x₂ y₂ δ) :=
  (h₁.mul h₂).trans ⟨1 + δ, one_add_pos_of_abs_le hδ hμ1, by rw [flMul_def]; ring⟩

lemma PosScale.flMulUnit {x₁ x₂ y₁ y₂ δ μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) (hδ : |δ| ≤ μ) :
    PosScale (x₁ * y₁) (Papers.arxiv_2510_10502.flMulUnit x₂ y₂ δ) :=
  (h₁.mul h₂).trans (.of_relApprox hμ1 (relApprox_flMulUnit hμ0 hμ1 hδ))

lemma PosScale.flDiv {x₁ x₂ y₁ y₂ δ μ : ℝ}
    (h₁ : PosScale x₁ x₂) (h₂ : PosScale y₁ y₂) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    PosScale (x₁ / y₁) (Papers.arxiv_2510_10502.flDiv x₂ y₂ δ) :=
  (h₁.div h₂).trans ⟨1 + δ, one_add_pos_of_abs_le hδ hμ1, by rw [flDiv_def]; ring⟩

lemma PosScale.flSqrt {x₁ x₂ δ μ : ℝ} (h : PosScale x₁ x₂) (hδ : |δ| ≤ μ) (hμ1 : μ < 1) :
    PosScale (Real.sqrt x₁) (Papers.arxiv_2510_10502.flSqrt x₂ δ) := by
  obtain ⟨α, hα, rfl⟩ := h
  exact ⟨Real.sqrt α * (1 + δ), mul_pos (Real.sqrt_pos.mpr hα) (one_add_pos_of_abs_le hδ hμ1),
    by rw [flSqrt_def, Real.sqrt_mul hα.le]; ring⟩

end RoundEnvAndRelBound

end
end Papers.arxiv_2510_10502
