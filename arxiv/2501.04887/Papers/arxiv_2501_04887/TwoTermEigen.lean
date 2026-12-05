module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.DiscreteFourier
public import Papers.arxiv_2501_04887.RothSpreadingOut

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Directional Eigenfunctions, `U²` Inverse Theorem, Two-Term Progressions, and Base Case

Formalizes Section 5 (`\label{sec: degree}`) ingredients of Zi Li Lim (`arXiv:2501.04887v1`):
Definition 5.1 (`expPhase`, `IsFirstCoordEigenfunction`, `IsSecondCoordEigenfunction`),
Proposition 5.2 (`prop_inverse_first`, `prop_inverse_second`), Proposition 5.3 (`twoTermHorizOp`,
`twoTermVertOp`, `prop_two_terms_first`, `prop_two_terms_second`, `cornerOp_indep_snd_approx`,
`cornerOp_indep_fst_approx`), and Theorem 5.4(1) (`thm_degree_one`).

## Source correspondence
Section 5 (`\label{sec: degree}`) of `arXiv:2501.04887v1`: Definition 5.1, Proposition 5.2
(`\label{prop: inverse}`), Proposition 5.3 (`\label{prop: 2 terms}`), and Theorem 5.4(1)
(`\label{thm: degree}`), plus the de-meaning and two-term reductions in Theorem 5.4(2)–(3).

## Formalization notes
Proposition 5.3 (`\label{prop: 2 terms}`) in `arXiv:2501.04887v1` omits the tacit non-constancy
hypothesis `¬ ∃ c : ℚ, P = RatFunc.C c` (present in Hong–Lim Proposition 5.1 and satisfied whenever
`P, Q, 1` are `ℚ`-linearly independent); for `P = 0` the error is `1`
(`counterexample_prop_two_terms_const`).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators Polynomial

/-! ### 1. Directional eigenfunctions (Definition 5.1) -/

/-- Complex unit-circle phase `e(t) = exp(2π i t)`. -/
noncomputable def expPhase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Definitional expansion of `expPhase`. -/
theorem expPhase_def (t : ℝ) : expPhase t = Complex.exp (2 * Real.pi * Complex.I * t) := rfl

/-- `expPhase 0 = 1`. -/
@[simp] theorem expPhase_zero : expPhase 0 = 1 := by simp [expPhase]

/-- Every `expPhase t` lies on the complex unit circle. -/
@[simp] theorem norm_expPhase (t : ℝ) : ‖expPhase t‖ = 1 := by
  rw [expPhase_def, show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma norm_mul_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z * w‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg w]

private lemma norm_expect_le_of_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) : ‖𝔼 x : α, f x‖ ≤ B := by
  rw [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, norm_mul,
    norm_inv, Complex.norm_natCast]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hf x))
    (inv_nonneg.mpr hcard.le)).trans_eq (by simp [mul_comm])

/-- First-coordinate eigenfunction on `(ZMod p)²`. -/
def IsFirstCoordEigenfunction {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) : Prop :=
  ∃ (E : Set (ZMod p)) (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ), ∀ x₁ x₂ : ZMod p,
    χ (x₁, x₂) = E.indicator 1 x₂ * (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) * expPhase (ψ x₂)

/-- Second-coordinate eigenfunction on `(ZMod p)²`. -/
def IsSecondCoordEigenfunction {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) : Prop :=
  ∃ (E : Set (ZMod p)) (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ), ∀ x₁ x₂ : ZMod p,
    χ (x₁, x₂) = E.indicator 1 x₁ * (ZMod.stdAddChar (φ x₁ * x₂) : ℂ) * expPhase (ψ x₁)

/-- Definitional characterization of `IsFirstCoordEigenfunction`. -/
@[grind =] theorem isFirstCoordEigenfunction_iff {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) :
    IsFirstCoordEigenfunction χ ↔ ∃ (E : Set (ZMod p)) (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ),
      ∀ x₁ x₂, χ (x₁, x₂) = E.indicator 1 x₂ * (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) * expPhase (ψ x₂)
    := Iff.rfl

/-- Definitional characterization of `IsSecondCoordEigenfunction`. -/
@[grind =] theorem isSecondCoordEigenfunction_iff {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) :
    IsSecondCoordEigenfunction χ ↔ ∃ (E : Set (ZMod p)) (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ),
      ∀ x₁ x₂, χ (x₁, x₂) = E.indicator 1 x₁ * (ZMod.stdAddChar (φ x₁ * x₂) : ℂ) * expPhase (ψ x₁)
    := Iff.rfl

/-- Swapping coordinates exchanges first-coordinate and second-coordinate eigenfunctions. -/
theorem isFirstCoordEigenfunction_swap_iff {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) :
    IsFirstCoordEigenfunction (fun x ↦ χ (x.2, x.1)) ↔ IsSecondCoordEigenfunction χ :=
  ⟨fun ⟨E, φ, ψ, h⟩ ↦ ⟨E, φ, ψ, fun x₁ x₂ ↦ h x₂ x₁⟩,
   fun ⟨E, φ, ψ, h⟩ ↦ ⟨E, φ, ψ, fun x₁ x₂ ↦ h x₂ x₁⟩⟩

/-- Swapping coordinates exchanges second-coordinate and first-coordinate eigenfunctions. -/
theorem isSecondCoordEigenfunction_swap_iff {p : ℕ} [NeZero p] (χ : ZMod p × ZMod p → ℂ) :
    IsSecondCoordEigenfunction (fun x ↦ χ (x.2, x.1)) ↔ IsFirstCoordEigenfunction χ :=
  ⟨fun ⟨E, φ, ψ, h⟩ ↦ ⟨E, φ, ψ, fun x₁ x₂ ↦ h x₂ x₁⟩,
   fun ⟨E, φ, ψ, h⟩ ↦ ⟨E, φ, ψ, fun x₁ x₂ ↦ h x₂ x₁⟩⟩

/-- Every first-coordinate eigenfunction is pointwise `1`-bounded. -/
theorem IsFirstCoordEigenfunction.isOneBounded {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsFirstCoordEigenfunction χ) : IsOneBounded χ := by
  rcases hχ with ⟨E, φ, ψ, h⟩; rintro ⟨x₁, x₂⟩
  rw [h, norm_mul, norm_mul, norm_stdAddChar, norm_expPhase, mul_one, mul_one]
  by_cases hx : x₂ ∈ E <;> simp [hx]

/-- Every second-coordinate eigenfunction is pointwise `1`-bounded. -/
theorem IsSecondCoordEigenfunction.isOneBounded {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsSecondCoordEigenfunction χ) : IsOneBounded χ :=
  fun x ↦ ((isFirstCoordEigenfunction_swap_iff χ).mpr hχ).isOneBounded (x.2, x.1)

/-- Closure of `IsFirstCoordEigenfunction` under multiplying by a second-coordinate indicator. -/
theorem IsFirstCoordEigenfunction.mul_indicator_snd {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsFirstCoordEigenfunction χ) (U : Set (ZMod p)) :
    IsFirstCoordEigenfunction (fun x ↦ χ x * (U.indicator (1 : ZMod p → ℂ) x.2)) := by
  rcases hχ with ⟨E, φ, ψ, h⟩; refine ⟨E ∩ U, φ, ψ, fun x₁ x₂ ↦ ?_⟩; dsimp only; rw [h x₁ x₂]
  by_cases hxU : x₂ ∈ U <;> by_cases hxE : x₂ ∈ E <;> simp [hxU, hxE]

/-- Closure of `IsSecondCoordEigenfunction` under multiplying by a first-coordinate indicator. -/
theorem IsSecondCoordEigenfunction.mul_indicator_fst {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsSecondCoordEigenfunction χ) (U : Set (ZMod p)) :
    IsSecondCoordEigenfunction (fun x ↦ χ x * (U.indicator (1 : ZMod p → ℂ) x.1)) :=
  (isFirstCoordEigenfunction_swap_iff _).mp
    (((isFirstCoordEigenfunction_swap_iff χ).mpr hχ).mul_indicator_snd U)

/-- Directional average of a first-coordinate eigenfunction term along `x₁`. -/
theorem expect_firstCoordEigen_term {p : ℕ} [NeZero p] (E : Set (ZMod p))
    (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ) (x₂ : ZMod p) :
    (𝔼 x₁ : ZMod p, E.indicator (1 : ZMod p → ℂ) x₂ * (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) *
        expPhase (ψ x₂)) =
      if φ x₂ = 0 then E.indicator (1 : ZMod p → ℂ) x₂ * expPhase (ψ x₂) else 0 := by
  have hfac : (𝔼 x₁ : ZMod p, E.indicator (1 : ZMod p → ℂ) x₂ *
        (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) * expPhase (ψ x₂)) =
      E.indicator (1 : ZMod p → ℂ) x₂ * expPhase (ψ x₂) *
        𝔼 x₁ : ZMod p, (ZMod.stdAddChar (φ x₂ * x₁) : ℂ) := by
    rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun _ _ ↦ by ring
  rw [hfac, Finset.expect_univ, Fintype.card_eq_nat_card, Nat.card_zmod, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast, ZMod.sum_stdAddChar_mul]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  (split_ifs <;> field_simp); ring

/-- Directional average of a second-coordinate eigenfunction term along `x₂`. -/
theorem expect_secondCoordEigen_term {p : ℕ} [NeZero p] (E : Set (ZMod p))
    (φ : ZMod p → ZMod p) (ψ : ZMod p → ℝ) (x₁ : ZMod p) :
    (𝔼 x₂ : ZMod p, E.indicator (1 : ZMod p → ℂ) x₁ * (ZMod.stdAddChar (φ x₁ * x₂) : ℂ) *
        expPhase (ψ x₁)) =
      if φ x₁ = 0 then E.indicator (1 : ZMod p → ℂ) x₁ * expPhase (ψ x₁) else 0 :=
  expect_firstCoordEigen_term E φ ψ x₁

/-- De-meaning a first-coordinate eigenfunction along the first coordinate yields a
first-coordinate eigenfunction. -/
theorem IsFirstCoordEigenfunction.sub_expect_fst {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsFirstCoordEigenfunction χ) :
    IsFirstCoordEigenfunction (fun x ↦ χ x - 𝔼 a : ZMod p, χ (a, x.2)) := by
  rcases hχ with ⟨E, φ, ψ, h⟩; refine ⟨E ∩ {x₂ | φ x₂ ≠ 0}, φ, ψ, fun x₁ x₂ ↦ ?_⟩
  simp_rw [h]; rw [expect_firstCoordEigen_term]
  by_cases hφ : φ x₂ = 0 <;> by_cases hxE : x₂ ∈ E <;> simp [hφ, hxE, AddChar.map_zero_eq_one]

/-- De-meaning a first-coordinate eigenfunction preserves `IsOneBounded`. -/
theorem IsFirstCoordEigenfunction.isOneBounded_sub_expect_fst {p : ℕ} [NeZero p]
    {χ : ZMod p × ZMod p → ℂ} (hχ : IsFirstCoordEigenfunction χ) :
    IsOneBounded (fun x ↦ χ x - 𝔼 a : ZMod p, χ (a, x.2)) := hχ.sub_expect_fst.isOneBounded

/-- De-meaning a second-coordinate eigenfunction along the second coordinate yields a
second-coordinate eigenfunction. -/
theorem IsSecondCoordEigenfunction.sub_expect_snd {p : ℕ} [NeZero p] {χ : ZMod p × ZMod p → ℂ}
    (hχ : IsSecondCoordEigenfunction χ) :
    IsSecondCoordEigenfunction (fun x ↦ χ x - 𝔼 b : ZMod p, χ (x.1, b)) :=
  (isFirstCoordEigenfunction_swap_iff _).mp
    (((isFirstCoordEigenfunction_swap_iff χ).mpr hχ).sub_expect_fst)

/-- De-meaning a second-coordinate eigenfunction preserves `IsOneBounded`. -/
theorem IsSecondCoordEigenfunction.isOneBounded_sub_expect_snd {p : ℕ} [NeZero p]
    {χ : ZMod p × ZMod p → ℂ} (hχ : IsSecondCoordEigenfunction χ) :
    IsOneBounded (fun x ↦ χ x - 𝔼 b : ZMod p, χ (x.1, b)) := hχ.sub_expect_snd.isOneBounded

/-- First-coordinate expectation of a first-coordinate de-meaned function vanishes. -/
@[simp] theorem expect_fst_sub_expect_fst {p : ℕ} [NeZero p] (g : ZMod p × ZMod p → ℂ)
    (x₂ : ZMod p) : (𝔼 x₁ : ZMod p, (g (x₁, x₂) - 𝔼 a : ZMod p, g (a, x₂))) = 0 := by
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, sub_self]

/-- Second-coordinate expectation of a second-coordinate de-meaned function vanishes. -/
@[simp] theorem expect_snd_sub_expect_snd {p : ℕ} [NeZero p] (g : ZMod p × ZMod p → ℂ)
    (x₁ : ZMod p) : (𝔼 x₂ : ZMod p, (g (x₁, x₂) - 𝔼 b : ZMod p, g (x₁, b))) = 0 := by
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, sub_self]

/-! ### 2. Inverse theorem for `U²(𝔽_p × 0)` and `U²(0 × 𝔽_p)` (Proposition 5.2) -/

private lemma mul_expPhase_neg_arg_div_two_pi (z : ℂ) :
    z * expPhase (-Complex.arg z / (2 * Real.pi)) = (‖z‖ : ℂ) := by
  have hexp : expPhase (-Complex.arg z / (2 * Real.pi)) = Complex.exp (-(z.arg * Complex.I)) := by
    rw [expPhase_def]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  calc z * expPhase (-Complex.arg z / (2 * Real.pi))
      = (‖z‖ * Complex.exp (z.arg * Complex.I)) * Complex.exp (-(z.arg * Complex.I)) := by
        rw [hexp]; exact congrArg (· * _) (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = (‖z‖ : ℂ) := by rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private lemma gowersNorm_two_pow_four_eq_sum_fourier1 {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    AddCommGroup.gowersNorm 2 g ^ 4 = ∑ ξ : ZMod p, ‖fourier1 g ξ‖ ^ 4 := by
  let h : ZMod p → ℂ := fun t ↦ 𝔼 x : ZMod p, AddCommGroup.mulDeriv t g x
  have hfour (ξ : ZMod p) : fourier1 h ξ = ((‖fourier1 g ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [fourier1_def]; simp_rw [h, AddCommGroup.mulDeriv_apply, Finset.expect_mul]
    rw [Finset.expect_comm]
    have hshift (x : ZMod p) :
        (𝔼 t : ZMod p, g (x + t) * starRingEnd ℂ (g x) * (ZMod.stdAddChar (-(ξ * t)) : ℂ)) =
          (starRingEnd ℂ (g x) * (ZMod.stdAddChar (ξ * x) : ℂ)) * fourier1 g ξ := by
      rw [fourier1_def, Finset.mul_expect]
      refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun t ↦ ?_
      change g (x + t) * starRingEnd ℂ (g x) * (ZMod.stdAddChar (-(ξ * t)) : ℂ) =
        starRingEnd ℂ (g x) * (ZMod.stdAddChar (ξ * x) : ℂ) *
          (g (x + t) * (ZMod.stdAddChar (-(ξ * (x + t))) : ℂ))
      rw [show -(ξ * t) = ξ * x + -(ξ * (x + t)) by ring, stdAddChar_add_mul]; ring
    simp_rw [hshift, ← Finset.expect_mul]
    have hconj : (𝔼 x : ZMod p, starRingEnd ℂ (g x) * (ZMod.stdAddChar (ξ * x) : ℂ)) =
        starRingEnd ℂ (fourier1 g ξ) := by
      rw [fourier1_def, map_expect]; exact Finset.expect_congr rfl fun x _ ↦ by
        rw [RingHom.map_mul, ← stdAddChar_neg_eq_conj, neg_neg]
    rw [hconj, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [AddCommGroup.gowersNorm_two_pow_four_eq_expect, ← fourier1_parseval h]
  exact Finset.sum_congr rfl fun ξ _ ↦ by
    rw [hfour ξ, Complex.norm_of_nonneg (sq_nonneg _), ← pow_mul]

/-- Inverse theorem for the vertical directional Gowers norm `U²(0 × 𝔽_p)`. -/
theorem prop_inverse_second {p : ℕ} [Fact p.Prime] {f : ZMod p × ZMod p → ℂ} (hf : IsOneBounded f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ u2Vert p f) :
    ∃ χ : ZMod p × ZMod p → ℂ, IsSecondCoordEigenfunction χ ∧
      δ ^ 4 ≤ (𝔼 x : ZMod p × ZMod p, f x * χ x).re ∧
      (𝔼 x : ZMod p × ZMod p, f x * χ x).im = 0 ∧ ∀ x₁ : ZMod p,
        0 ≤ (𝔼 x₂ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)).re ∧
        (𝔼 x₂ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)).im = 0 := by
  classical
  let g : ZMod p → ZMod p → ℂ := fun x₁ x₂ ↦ f (x₁, x₂)
  choose ξ₀ _ hξ₀ using fun x₁ : ZMod p ↦
    Finset.exists_max_image Finset.univ (fun ξ ↦ ‖fourier1 (g x₁) ξ‖) Finset.univ_nonempty
  have hrow_le (x₁ : ZMod p) :
      AddCommGroup.gowersNorm 2 (g x₁) ^ (4 : ℕ) ≤ ‖fourier1 (g x₁) (ξ₀ x₁)‖ := by
    let M : ℝ := ‖fourier1 (g x₁) (ξ₀ x₁)‖
    have hM1 : M ≤ 1 := norm_expect_le_of_le _ fun x₂ ↦ by
      rw [norm_mul, norm_stdAddChar, mul_one]; exact hf (x₁, x₂)
    have hparse := (fourier1_parseval (g x₁)).trans_le
      (Finset.expect_le Finset.univ_nonempty fun x₂ _ ↦ pow_le_one₀ (norm_nonneg _) (hf (x₁, x₂)))
    calc AddCommGroup.gowersNorm 2 (g x₁) ^ (4 : ℕ)
        = ∑ ξ : ZMod p, ‖fourier1 (g x₁) ξ‖ ^ 4 := gowersNorm_two_pow_four_eq_sum_fourier1 (g x₁)
      _ ≤ ∑ ξ : ZMod p, M ^ 2 * ‖fourier1 (g x₁) ξ‖ ^ 2 := Finset.sum_le_sum fun ξ hξ ↦ by
          rw [show ‖fourier1 (g x₁) ξ‖ ^ 4 =
              ‖fourier1 (g x₁) ξ‖ ^ 2 * ‖fourier1 (g x₁) ξ‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hξ₀ x₁ ξ hξ) 2) (sq_nonneg _)
      _ ≤ M := ((Finset.mul_sum _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left hparse (sq_nonneg M))).trans
          (by nlinarith [norm_nonneg (fourier1 (g x₁) (ξ₀ x₁))])
  let ψ : ZMod p → ℝ := fun x₁ ↦ -Complex.arg (fourier1 (g x₁) (ξ₀ x₁)) / (2 * Real.pi)
  let χ : ZMod p × ZMod p → ℂ := fun x ↦
    (Set.univ : Set (ZMod p)).indicator 1 x.1 *
      (ZMod.stdAddChar (-ξ₀ x.1 * x.2) : ℂ) * expPhase (ψ x.1)
  have hrow_eq (x₁ : ZMod p) :
      (𝔼 x₂ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)) = (‖fourier1 (g x₁) (ξ₀ x₁)‖ : ℂ) := by
    rw [show (𝔼 x₂ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)) =
        fourier1 (g x₁) (ξ₀ x₁) * expPhase (ψ x₁) by
      rw [fourier1_def, Finset.expect_mul]; exact Finset.expect_congr rfl fun x₂ _ ↦ by
        simp only [χ, g, Set.indicator_univ, Pi.one_apply, one_mul, neg_mul]; ring]
    exact mul_expPhase_neg_arg_div_two_pi _
  have htot_eq : (𝔼 x : ZMod p × ZMod p, f x * χ x) =
      ((𝔼 x₁ : ZMod p, ‖fourier1 (g x₁) (ξ₀ x₁)‖ : ℝ) : ℂ) := by
    have hprod : (𝔼 x : ZMod p × ZMod p, f x * χ x) =
        𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f (x₁, x₂) * χ (x₁, x₂) := by
      simp only [Finset.expect_univ, Fintype.sum_prod_type, Fintype.card_prod,
        NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hprod, Complex.ofReal_expect]; exact Finset.expect_congr rfl fun x₁ _ ↦ hrow_eq x₁
  have hδ4 := ((pow_le_pow_left₀ hδ0 hδ 4).trans_eq
    (AddCommGroup.subgroupBoxNorm_prod_bot_top_pow (d := 2) (by decide) f)).trans
    (Finset.expect_le_expect fun x₁ _ ↦ hrow_le x₁)
  exact ⟨χ, ⟨Set.univ, fun x₁ ↦ -ξ₀ x₁, ψ, fun _ _ ↦ rfl⟩, by simpa [htot_eq] using hδ4,
    by simp [htot_eq], fun x₁ ↦ by simp [hrow_eq x₁]⟩

/-- Inverse theorem for the horizontal directional Gowers norm `U²(𝔽_p × 0)`. -/
theorem prop_inverse_first {p : ℕ} [Fact p.Prime] {f : ZMod p × ZMod p → ℂ} (hf : IsOneBounded f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ u2Horiz p f) :
    ∃ χ : ZMod p × ZMod p → ℂ, IsFirstCoordEigenfunction χ ∧
      δ ^ 4 ≤ (𝔼 x : ZMod p × ZMod p, f x * χ x).re ∧
      (𝔼 x : ZMod p × ZMod p, f x * χ x).im = 0 ∧ ∀ x₂ : ZMod p,
        0 ≤ (𝔼 x₁ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)).re ∧
        (𝔼 x₁ : ZMod p, f (x₁, x₂) * χ (x₁, x₂)).im = 0 := by
  let f' : ZMod p × ZMod p → ℂ := fun x ↦ f (x.2, x.1)
  obtain ⟨χ', hχ', hre, him, hrow⟩ :=
    prop_inverse_second (f := f') (fun x ↦ hf (x.2, x.1)) hδ0 (by rwa [u2Vert_swap])
  have heq : (𝔼 x : ZMod p × ZMod p, f x * χ' (x.2, x.1)) = 𝔼 x : ZMod p × ZMod p, f' x * χ' x :=
    Fintype.expect_equiv (Equiv.prodComm (ZMod p) (ZMod p)) _ _ fun _ ↦ rfl
  exact ⟨fun x ↦ χ' (x.2, x.1), (isFirstCoordEigenfunction_swap_iff χ').mpr hχ',
    heq.symm ▸ hre, heq.symm ▸ him, hrow⟩

/-! ### 3. Two-term rational progressions and non-pole comparison (Proposition 5.3) -/

/-- Horizontal two-term rational progression operator. -/
noncomputable def twoTermHorizOp (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ : ZMod p × ZMod p → ℂ) : ℂ := ((p : ℂ) ^ 3)⁻¹ *
  ∑ x₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y ∈ Finset.univ.filter (ratNonPole P p),
    f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂)

/-- Definitional expansion of `twoTermHorizOp`. -/
theorem twoTermHorizOp_def (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ) :
    twoTermHorizOp P p f₀ f₁ = ((p : ℂ) ^ 3)⁻¹ * ∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
      ∑ y ∈ Finset.univ.filter (ratNonPole P p), f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) := rfl

/-- Vertical two-term rational progression operator. -/
noncomputable def twoTermVertOp (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ : ZMod p × ZMod p → ℂ) : ℂ := ((p : ℂ) ^ 3)⁻¹ *
  ∑ x₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y ∈ Finset.univ.filter (ratNonPole P p),
    f₀ (x₁, x₂) * f₁ (x₁, x₂ + ratEval P p y)

/-- Definitional expansion of `twoTermVertOp`. -/
theorem twoTermVertOp_def (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ) :
    twoTermVertOp P p f₀ f₁ = ((p : ℂ) ^ 3)⁻¹ * ∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
      ∑ y ∈ Finset.univ.filter (ratNonPole P p), f₀ (x₁, x₂) * f₁ (x₁, x₂ + ratEval P p y) := rfl

/-- Swapping coordinates exchanges `twoTermHorizOp` and `twoTermVertOp`. -/
theorem twoTermHorizOp_swap (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ) :
    twoTermHorizOp P p (fun x ↦ f₀ (x.2, x.1)) (fun x ↦ f₁ (x.2, x.1)) =
      twoTermVertOp P p f₀ f₁ := by rw [twoTermHorizOp_def, twoTermVertOp_def, Finset.sum_comm]

private lemma inv_le_rpow_neg_half {p : ℕ} (hp : 1 ≤ p) : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) :=
  (Real.rpow_neg_one (p : ℝ)).symm ▸
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num)

private lemma norm_sub_le_max_of_dvd {M p : ℕ} {u v : ℂ} {C_good : ℝ} (hM : 0 < M) (hp : 1 ≤ p)
    (hdvd : p ∣ M) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u - v‖ ≤ max C_good (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc (1 : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hpR]; norm_num
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpR.le (Nat.cast_le.mpr (Nat.le_of_dvd hM hdvd))
            (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)) (by positivity)
  exact ((norm_sub_le u v).trans (by linarith : _ ≤ (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) *
    (p : ℝ) ^ (-(1 : ℝ) / 2))).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exists_pos_map_ne_zero_zmod (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, ¬ p ∣ M → f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  refine ⟨f.leadingCoeff.natAbs, Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf),
    fun p hp hmap ↦ hp (Int.natCast_dvd.mp ?_)⟩
  have hc : (f.map (Int.castRingHom (ZMod p))).coeff f.natDegree = 0 := by simp [hmap]
  rwa [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_natDegree,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hc

private lemma norm_inv_mul_sum_le {p : ℕ} (T : Finset (ZMod p)) (f : ZMod p → ℂ)
    (hf : ∀ y ∈ T, ‖f y‖ ≤ 1) : ‖(p : ℂ)⁻¹ * ∑ y ∈ T, f y‖ ≤ (T.card : ℝ) * (p : ℝ)⁻¹ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans_eq (by simp))) (by positivity)

private lemma norm_inv_mul_sum_le_one {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p))
    (f : ZMod p → ℂ) (hf : ∀ y ∈ T, ‖f y‖ ≤ 1) : ‖(p : ℂ)⁻¹ * ∑ y ∈ T, f y‖ ≤ 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcard : (T.card : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (T.card_le_univ.trans_eq (by simp))
  exact (norm_inv_mul_sum_le T f hf).trans
    ((mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hpR.le)).trans_eq (mul_inv_cancel₀ hpR.ne'))

private lemma norm_inv_mul_card_sub_one_le {p d : ℕ} [Fact p.Prime] (Pred : ZMod p → Prop)
    [DecidablePred Pred] (hbad : (Finset.univ.filter fun y : ZMod p ↦ ¬ Pred y).card ≤ d) :
    ‖(p : ℂ)⁻¹ * ((Finset.univ.filter Pred).card : ℂ) - 1‖ ≤
      (d : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out; have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let bad := Finset.univ.filter fun y : ZMod p ↦ ¬ Pred y
  have hcast : ((Finset.univ.filter Pred).card : ℂ) + (bad.card : ℂ) = (p : ℂ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not Pred).trans (by simp)
  rw [show (p : ℂ)⁻¹ * ((Finset.univ.filter Pred).card : ℂ) - 1 = -((bad.card : ℂ) / (p : ℂ)) by
    field_simp [hpC]; linear_combination hcast, norm_neg, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, div_eq_mul_inv]
  exact mul_le_mul (Nat.cast_le.mpr hbad) (inv_le_rpow_neg_half hp.pos)
    (by positivity) (Nat.cast_nonneg _)

private lemma norm_inv_mul_polyDiv_sum_le {p : ℕ} [Fact p.Prime] {A B : (ZMod p)[X]} {dA dB : ℕ}
    (hB : B ≠ 0) (hlin : LinearIndependent (ZMod p) ![A, B]) (hdA : A.natDegree ≤ dA)
    (hdB : B.natDegree ≤ dB) :
    ‖(p : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ B.eval y ≠ 0),
        (ZMod.stdAddChar (A.eval y / B.eval y) : ℂ)‖ ≤
      (2 * (max dA (dB + 1) : ℝ) ^ 2 + (dB : ℝ)) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hdeg : 2 * (max A.natDegree (B.natDegree + 1) : ℝ) ^ 2 + (B.natDegree : ℝ) ≤
      2 * (max dA (dB + 1) : ℝ) ^ 2 + (dB : ℝ) := by
    have hmax : (max A.natDegree (B.natDegree + 1) : ℝ) ≤ (max dA (dB + 1) : ℝ) := by
      exact_mod_cast max_le_max hdA (Nat.add_le_add_right hdB 1)
    linarith [pow_le_pow_left₀ (by positivity) hmax 2, Nat.cast_le (α := ℝ).mpr hdB]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((ZMod.norm_sum_stdAddChar_polyDiv_le hB hlin).trans
    (mul_le_mul_of_nonneg_right hdeg (Real.sqrt_nonneg p))) (inv_nonneg.mpr hpR.le)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hpR]; norm_num

private lemma twoTermHorizOp_eq_expect (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ : ZMod p × ZMod p → ℂ) :
    twoTermHorizOp P p f₀ f₁ = 𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p,
      f₀ (x₁, x₂) * ((p : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter (ratNonPole P p),
        f₁ (x₁ + ratEval P p y, x₂)) := by
  rw [twoTermHorizOp_def]; simp only [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Fintype.card_eq_nat_card, Nat.card_zmod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `cornerOp` has norm at most `1` on `1`-bounded functions. -/
theorem norm_cornerOp_le_one (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    {f₀ f₁ f₂ : ZMod p × ZMod p → ℂ} (hf₀ : IsOneBounded f₀) (hf₁ : IsOneBounded f₁)
    (hf₂ : IsOneBounded f₂) : ‖cornerOp P Q p f₀ f₁ f₂‖ ≤ 1 := by
  rw [cornerOp_eq_expect]; exact norm_expect_le_of_le _ fun _ ↦ norm_expect_le_of_le _ fun _ ↦
    norm_inv_mul_sum_le_one _ _ fun _ _ ↦ norm_mul_le_one (norm_mul_le_one (hf₀ _) (hf₁ _)) (hf₂ _)

/-- `cornerMainTerm` has norm at most `1` on `1`-bounded functions. -/
theorem norm_cornerMainTerm_le_one {p : ℕ} [NeZero p] {f₀ f₁ f₂ : ZMod p × ZMod p → ℂ}
    (hf₀ : IsOneBounded f₀) (hf₁ : IsOneBounded f₁) (hf₂ : IsOneBounded f₂) :
    ‖cornerMainTerm f₀ f₁ f₂‖ ≤ 1 := by
  rw [cornerMainTerm_def]; exact norm_expect_le_of_le _ fun x₁ ↦ norm_expect_le_of_le _ fun x₂ ↦
    norm_mul_le_one (norm_mul_le_one (hf₀ _) (norm_expect_le_of_le _ fun a ↦ hf₁ (a, x₂)))
      (norm_expect_le_of_le _ fun b ↦ hf₂ (x₁, b))

private lemma oneDim_twoTerm_bound {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p]) {g₀ g₁ : ZMod p → ℂ}
    (hg₀ : ∀ x, ‖g₀ x‖ ≤ 1) (hg₁ : ∀ x, ‖g₁ x‖ ≤ 1) :
    ‖(𝔼 x₁ : ZMod p, g₀ x₁ *
        ((p : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter (ratNonPole P p), g₁ (x₁ + ratEval P p y))) -
      𝔼 x₁ : ZMod p, g₀ x₁ * (𝔼 a : ZMod p, g₁ a)‖ ≤
      (((ratDen P).natDegree : ℝ) + (2 * (max (ratNum P).natDegree ((ratDen P).natDegree + 1) : ℝ)
        ^ 2 + ((ratDen P).natDegree : ℝ))) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  have hB : ratModDen P p ≠ 0 := hlin.ne_zero 1
  let S : Finset (ZMod p) := Finset.univ.filter (ratNonPole P p)
  let W : ZMod p → ℂ := fun ξ ↦ (p : ℂ)⁻¹ * ∑ y ∈ S, (ZMod.stdAddChar (ξ * ratEval P p y) : ℂ)
  have hop_eq : (𝔼 x₁ : ZMod p, g₀ x₁ * ((p : ℂ)⁻¹ * ∑ y ∈ S, g₁ (x₁ + ratEval P p y))) =
      ∑ ξ : ZMod p, fourier1 g₀ (-ξ) * fourier1 g₁ ξ * W ξ := by
    have h1 (x₁ : ZMod p) : g₀ x₁ * ((p : ℂ)⁻¹ * ∑ y ∈ S, g₁ (x₁ + ratEval P p y)) =
        ∑ ξ : ZMod p, (g₀ x₁ * (ZMod.stdAddChar (-((-ξ) * x₁)) : ℂ)) * (fourier1 g₁ ξ * W ξ) := by
      simp_rw [← fourier1_inversion g₁ (_ + _), Finset.mul_sum, Finset.sum_comm (s := S)]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_; simp only [W, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [mul_add, stdAddChar_add_mul, neg_mul, neg_neg]; ring
    simp_rw [h1, Finset.expect_sum_comm, ← Finset.expect_mul, ← fourier1_def]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hmain_eq : (𝔼 x₁ : ZMod p, g₀ x₁ * (𝔼 a : ZMod p, g₁ a)) = fourier1 g₀ 0 * fourier1 g₁ 0 :=
    by rw [← Finset.expect_mul, fourier1_def, fourier1_def]; simp [AddChar.map_zero_eq_one]
  let C_B : ℝ :=
    2 * (max (ratNum P).natDegree ((ratDen P).natDegree + 1) : ℝ) ^ 2 + ((ratDen P).natDegree : ℝ)
  have hW0 : ‖W 0 - 1‖ ≤ ((ratDen P).natDegree : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [show W 0 = (p : ℂ)⁻¹ * (S.card : ℂ) by simp [W, AddChar.map_zero_eq_one]]
    exact norm_inv_mul_card_sub_one_le (ratNonPole P p) (card_filter_not_ratNonPole_le hB)
  have hW_ne {ξ : ZMod p} (hξ : ξ ≠ 0) : ‖W ξ‖ ≤ C_B * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    let A : (ZMod p)[X] := Polynomial.C ξ * ratModNum P p
    have hlinAB : LinearIndependent (ZMod p) ![A, ratModDen P p] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul] at hc
      have h01 := Fintype.linearIndependent_iff.mp hlin ![c 0 * ξ, c 1] (by
        rw [Fin.sum_univ_two]; simpa [Polynomial.smul_eq_C_mul] using hc)
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (h01 0)).resolve_right hξ
      · exact h01 1
    rw [show W ξ = (p : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter
        (fun y : ZMod p ↦ (ratModDen P p).eval y ≠ 0),
        (ZMod.stdAddChar (A.eval y / (ratModDen P p).eval y) : ℂ) by
      simp [W, S, A, ratNonPole_iff, ratEval_def, mul_div_assoc]]
    exact norm_inv_mul_polyDiv_sum_le hB hlinAB
      ((Polynomial.natDegree_C_mul_le ξ _).trans Polynomial.natDegree_map_le)
      Polynomial.natDegree_map_le
  have hcs : ∑ ξ : ZMod p, ‖fourier1 g₀ (-ξ)‖ * ‖fourier1 g₁ ξ‖ ≤ 1 := by
    have hneg : ∑ ξ : ZMod p, ‖fourier1 g₀ (-ξ)‖ ^ 2 = ∑ ξ : ZMod p, ‖fourier1 g₀ ξ‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ ↦ rfl
    have hp0 := (fourier1_parseval g₀).trans_le
      (Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hg₀ x))
    have hp1 := (fourier1_parseval g₁).trans_le
      (Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hg₁ x))
    calc ∑ ξ : ZMod p, ‖fourier1 g₀ (-ξ)‖ * ‖fourier1 g₁ ξ‖
        ≤ ∑ ξ : ZMod p, (‖fourier1 g₀ (-ξ)‖ ^ 2 + ‖fourier1 g₁ ξ‖ ^ 2) / 2 := Finset.sum_le_sum
          fun ξ _ ↦ by nlinarith [sq_nonneg (‖fourier1 g₀ (-ξ)‖ - ‖fourier1 g₁ ξ‖)]
      _ ≤ 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hneg]; linarith
  have hsum_ne : ‖∑ ξ ∈ Finset.univ.erase 0, fourier1 g₀ (-ξ) * fourier1 g₁ ξ * W ξ‖ ≤
      C_B * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc ‖∑ ξ ∈ Finset.univ.erase 0, fourier1 g₀ (-ξ) * fourier1 g₁ ξ * W ξ‖
        ≤ ∑ ξ ∈ Finset.univ.erase 0, (‖fourier1 g₀ (-ξ)‖ * ‖fourier1 g₁ ξ‖) *
            (C_B * (p : ℝ) ^ (-(1 : ℝ) / 2)) := (norm_sum_le _ _).trans (Finset.sum_le_sum
          fun ξ hξ ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hW_ne (Finset.ne_of_mem_erase hξ)) (by positivity))
      _ ≤ C_B * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Finset.sum_mul]
          refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
          exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans hcs
  have h0_term : ‖fourier1 g₀ 0 * fourier1 g₁ 0 * (W 0 - 1)‖ ≤
      ((ratDen P).natDegree : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h0_le : ‖fourier1 g₀ 0 * fourier1 g₁ 0‖ ≤ 1 := norm_mul_le_one
      (norm_expect_le_of_le _ fun x ↦ by simpa [AddChar.map_zero_eq_one] using hg₀ x)
      (norm_expect_le_of_le _ fun x ↦ by simpa [AddChar.map_zero_eq_one] using hg₁ x)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h0_le (norm_nonneg _)).trans (by simpa using hW0)
  rw [hop_eq, hmain_eq, show (∑ ξ : ZMod p, fourier1 g₀ (-ξ) * fourier1 g₁ ξ * W ξ) -
      fourier1 g₀ 0 * fourier1 g₁ 0 = fourier1 g₀ 0 * fourier1 g₁ 0 * (W 0 - 1) +
        ∑ ξ ∈ Finset.univ.erase 0, fourier1 g₀ (-ξ) * fourier1 g₁ ξ * W ξ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), neg_zero]; ring]
  exact (norm_add_le _ _).trans (by linarith)

/-- Horizontal two-term rational progression asymptotic for non-constant `P : RatFunc ℚ`. -/
theorem prop_two_terms_first {P : RatFunc ℚ} (hP : ¬ ∃ c : ℚ, P = RatFunc.C c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → ‖twoTermHorizOp P p f₀ f₁ -
        𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂))‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨M, hM, hlinP⟩ :=
    Polynomial.exists_pos_linearIndependent_zmod_of_linearIndependent_rat ![ratNum P, ratDen P]
      (by have h := ratNum_ratDen_linearIndependent P hP; convert h using 2 with i
          fin_cases i <;> rfl)
  let C_good : ℝ := ((ratDen P).natDegree : ℝ) + (2 * (max (ratNum P).natDegree
    ((ratDen P).natDegree + 1) : ℝ) ^ 2 + ((ratDen P).natDegree : ℝ))
  refine ⟨max C_good (2 * (M : ℝ) ^ ((1 : ℝ) / 2)), by positivity, fun p _ f₀ f₁ hf₀ hf₁ ↦ ?_⟩
  by_cases hdvd : p ∣ M
  · exact norm_sub_le_max_of_dvd hM (Fact.out : p.Prime).pos hdvd
      (by rw [twoTermHorizOp_eq_expect]; exact norm_expect_le_of_le _ fun _ ↦
        norm_expect_le_of_le _ fun _ ↦
          norm_mul_le_one (hf₀ _) (norm_inv_mul_sum_le_one _ _ fun _ _ ↦ hf₁ _))
      (norm_expect_le_of_le _ fun _ ↦ norm_expect_le_of_le _ fun _ ↦
        norm_mul_le_one (hf₀ _) (norm_expect_le_of_le _ fun _ ↦ hf₁ _))
  · have hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p] := by
      have h := hlinP p hdvd; convert h using 2 with i; fin_cases i <;> rfl
    rw [twoTermHorizOp_eq_expect, Finset.expect_comm,
      Finset.expect_comm (f := fun x₁ x₂ ↦ f₀ (x₁, x₂) * 𝔼 a : ZMod p, f₁ (a, x₂)),
      ← Finset.expect_sub_distrib]
    exact (norm_expect_le_of_le _ fun x₂ ↦
      oneDim_twoTerm_bound hlin (fun x₁ ↦ hf₀ (x₁, x₂)) (fun x₁ ↦ hf₁ (x₁, x₂))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg p) _))

/-- Vertical two-term rational progression asymptotic for non-constant `P : RatFunc ℚ`. -/
theorem prop_two_terms_second {P : RatFunc ℚ} (hP : ¬ ∃ c : ℚ, P = RatFunc.C c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → ‖twoTermVertOp P p f₀ f₁ -
        𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (x₁, a))‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := prop_two_terms_first hP; refine ⟨C, hC0, fun p _ f₀ f₁ hf₀ hf₁ ↦ ?_⟩
  have h := hC p (fun x ↦ f₀ (x.2, x.1)) (fun x ↦ f₁ (x.2, x.1))
    (fun x ↦ hf₀ (x.2, x.1)) (fun x ↦ hf₁ (x.2, x.1))
  rwa [twoTermHorizOp_swap, Finset.expect_comm] at h

/-- When `f₂` is independent of its second coordinate and `P` is non-constant, `cornerOp P Q p`
agrees with `cornerMainTerm` up to `O_{P, Q}(p⁻¹/²)`. -/
theorem cornerOp_indep_snd_approx {P : RatFunc ℚ} (Q : RatFunc ℚ)
    (hP : ¬ ∃ c : ℚ, P = RatFunc.C c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      (∀ x₁ b₁ b₂ : ZMod p, f₂ (x₁, b₁) = f₂ (x₁, b₂)) →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤ C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁, htwo⟩ := prop_two_terms_first hP
  obtain ⟨M, hM, hdenQ⟩ := exists_pos_map_ne_zero_zmod (ratDen Q) (ratDen_ne_zero Q)
  refine ⟨max (C₁ + (ratDen Q).natDegree) (2 * (M : ℝ) ^ ((1 : ℝ) / 2)), by positivity,
    fun p _ f₀ f₁ f₂ hf₀ hf₁ hf₂ hind ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  by_cases hdvd : p ∣ M
  · exact norm_sub_le_max_of_dvd hM hp_prime.pos hdvd
      (norm_cornerOp_le_one P Q p hf₀ hf₁ hf₂) (norm_cornerMainTerm_le_one hf₀ hf₁ hf₂)
  · let g₀ : ZMod p × ZMod p → ℂ := fun x ↦ f₀ x * f₂ x
    have hg₀ : IsOneBounded g₀ := fun x ↦ norm_mul_le_one (hf₀ x) (hf₂ x)
    have hmain_eq : (𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, g₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂))) =
        cornerMainTerm f₀ f₁ f₂ := by
      rw [cornerMainTerm_def]; refine Finset.expect_congr rfl fun x₁ _ ↦
        Finset.expect_congr rfl fun x₂ _ ↦ ?_
      rw [(Finset.expect_congr rfl fun b _ ↦ hind x₁ b x₂).trans
        (Finset.expect_const Finset.univ_nonempty _)]; dsimp only [g₀]; ring
    let D : Finset (ZMod p) := (Finset.univ.filter (ratNonPole P p)) \ nonPoleFinset P Q p
    have hD_card : (D.card : ℝ) ≤ ((ratDen Q).natDegree : ℝ) := by
      have hsdiff : D ⊆ Finset.univ.filter (fun y : ZMod p ↦ ¬ ratNonPole Q p y) := fun y hy ↦ by
        simp only [D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_nonPoleFinset_iff, not_and] at hy ⊢; exact hy.2 hy.1
      exact Nat.cast_le.mpr ((Finset.card_le_card hsdiff).trans
        (card_filter_not_ratNonPole_le (hdenQ p hdvd)))
    have hdiff_poles : ‖cornerOp P Q p f₀ f₁ f₂ - twoTermHorizOp P p g₀ f₁‖ ≤
        ((ratDen Q).natDegree : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hsub : nonPoleFinset P Q p ⊆ Finset.univ.filter (ratNonPole P p) := fun y hy ↦ by
        simp only [mem_nonPoleFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.1
      rw [cornerOp_eq_expect, twoTermHorizOp_eq_expect, ← Finset.expect_sub_distrib]
      refine norm_expect_le_of_le _ fun x₁ ↦ ?_
      rw [← Finset.expect_sub_distrib]; refine norm_expect_le_of_le _ fun x₂ ↦ ?_
      have hsum_eq : (∑ y ∈ nonPoleFinset P Q p,
            f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y)) =
          ∑ y ∈ nonPoleFinset P Q p, g₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [hind x₁ (x₂ + ratEval Q p y) x₂]; dsimp only [g₀]; ring
      rw [hsum_eq, mul_left_comm (g₀ (x₁, x₂)), Finset.mul_sum (a := g₀ (x₁, x₂)), ← mul_sub,
        ← Finset.sum_sdiff hsub, sub_add_cancel_right, mul_neg, norm_neg]
      exact (norm_inv_mul_sum_le D _ fun _ _ ↦ norm_mul_le_one (hg₀ _) (hf₁ _)).trans
        (mul_le_mul hD_card (inv_le_rpow_neg_half hp_prime.pos) (by positivity) (Nat.cast_nonneg _))
    have htwo_le : ‖twoTermHorizOp P p g₀ f₁ - cornerMainTerm f₀ f₁ f₂‖ ≤
        C₁ * (p : ℝ) ^ (-(1 : ℝ) / 2) := hmain_eq ▸ htwo p g₀ f₁ hg₀ hf₁
    exact ((norm_sub_le_norm_sub_add_norm_sub (cornerOp P Q p f₀ f₁ f₂)
      (twoTermHorizOp P p g₀ f₁) (cornerMainTerm f₀ f₁ f₂)).trans
      (by linarith : _ ≤ (C₁ + (ratDen Q).natDegree) * (p : ℝ) ^ (-(1 : ℝ) / 2))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg p) _))

/-- When `f₁` is independent of its first coordinate and `Q` is non-constant, `cornerOp P Q p`
agrees with `cornerMainTerm` up to `O_{P, Q}(p⁻¹/²)`. -/
theorem cornerOp_indep_fst_approx (P : RatFunc ℚ) {Q : RatFunc ℚ}
    (hQ : ¬ ∃ c : ℚ, Q = RatFunc.C c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      (∀ a₁ a₂ x₂ : ZMod p, f₁ (a₁, x₂) = f₁ (a₂, x₂)) →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤ C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := cornerOp_indep_snd_approx P hQ
  refine ⟨C, hC0, fun p _ f₀ f₁ f₂ hf₀ hf₁ hf₂ hind ↦ ?_⟩
  let s : ZMod p × ZMod p → ZMod p × ZMod p := fun x ↦ (x.2, x.1)
  have hswap_op : cornerOp Q P p (f₀ ∘ s) (f₂ ∘ s) (f₁ ∘ s) = cornerOp P Q p f₀ f₁ f₂ := by
    rw [cornerOp_def, cornerOp_def, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [show nonPoleFinset Q P p = nonPoleFinset P Q p by ext y; simp [and_comm]]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [Function.comp_apply, s]; ring
  have hswap_main : cornerMainTerm (f₀ ∘ s) (f₂ ∘ s) (f₁ ∘ s) = cornerMainTerm f₀ f₁ f₂ := by
    rw [cornerMainTerm_def, cornerMainTerm_def, Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by
      dsimp only [Function.comp_apply, s]; ring
  have h := hC p (f₀ ∘ s) (f₂ ∘ s) (f₁ ∘ s) (fun x ↦ hf₀ (s x)) (fun x ↦ hf₂ (s x))
    (fun x ↦ hf₁ (s x)) (fun x₂ b₁ b₂ ↦ hind b₁ b₂ x₂)
  rwa [hswap_op, hswap_main] at h

/-- Counterexample for constant `P = 0`: without a non-constancy hypothesis on `P`,
`twoTermHorizOp 0 p` fails to satisfy an `O(p⁻¹/²)` asymptotic. -/
theorem counterexample_prop_two_terms_const :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → ‖twoTermHorizOp 0 p f₀ f₁ -
        𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂))‖ ≤
          C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  have hnum0 : ratNum 0 = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [map_ratNum_eq])
  have hden0 : ratDen 0 = Polynomial.C (ratClearDenom 0 : ℤ) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [map_ratDen_eq])
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max (ratClearDenom 0) (Nat.ceil (max C 1 ^ 2)) + 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hnonpole (y : ZMod p) : ratNonPole 0 p y := by
    rw [ratNonPole_iff, ratModDen_def, hden0, Polynomial.map_C, Polynomial.eval_C]
    simp only [Int.coe_castRingHom, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ absurd (Nat.le_of_dvd (ratClearDenom_pos 0) hdvd) (by omega)
  let f₀ : ZMod p × ZMod p → ℂ := fun x ↦ (ZMod.stdAddChar (-x.1) : ℂ)
  let f₁ : ZMod p × ZMod p → ℂ := fun x ↦ (ZMod.stdAddChar x.1 : ℂ)
  have hop : twoTermHorizOp 0 p f₀ f₁ = 1 := by
    rw [twoTermHorizOp_def, Finset.filter_true_of_mem fun y _ ↦ hnonpole y]
    have hprod (x₁ x₂ y : ZMod p) : f₀ (x₁, x₂) * f₁ (x₁ + ratEval 0 p y, x₂) = 1 := by
      simp [f₀, f₁, ratEval_def, ratModNum_def, hnum0, ← stdAddChar_add_mul,
        AddChar.map_zero_eq_one]
    simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.card_zmod, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero (R := ℂ).mpr hp_prime.ne_zero]
  have hmain : (𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂))) = 0 := by
    have ha (x₂ : ZMod p) : (𝔼 a : ZMod p, f₁ (a, x₂)) = 0 := by
      rw [Finset.expect_univ, show ∑ a : ZMod p, f₁ (a, x₂) = 0 by
        simpa [f₁] using ZMod.sum_stdAddChar_mul (1 : ZMod p), smul_zero]
    simp [ha]
  have hbound := hC p f₀ f₁ (fun _ ↦ (norm_stdAddChar _).le) (fun _ ↦ (norm_stdAddChar _).le)
  rw [hop, hmain, sub_zero, norm_one] at hbound
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hpR.le ((1 : ℝ) / 2))
  rw [one_mul, mul_assoc, ← Real.rpow_add hpR, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, mul_one] at hmul
  have hp_le : (p : ℝ) ≤ max C 1 ^ 2 := by
    rw [show (p : ℝ) = ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]; norm_num]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hpR.le _) (hmul.trans (le_max_left C 1)) 2
  linarith [(Nat.le_ceil (max C 1 ^ 2)).trans_lt (Nat.cast_lt.mpr (by omega) : _ < (p : ℝ))]

/-! ### 4. Degree lowering base case: Theorem 5.4(1) (`\label{thm: degree}`) -/

/-- Two-eigenfunction base case of degree lowering for `cornerOp P Q p`. -/
theorem thm_degree_one {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ),
      IsOneBounded f₀ → IsOneBounded f₁ → IsOneBounded f₂ →
      IsFirstCoordEigenfunction f₁ → IsSecondCoordEigenfunction f₂ →
        ‖cornerOp P Q p f₀ f₁ f₂ - cornerMainTerm f₀ f₁ f₂‖ ≤ C * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  obtain ⟨M, hM, hgood⟩ := exists_goodPrime_modulus P Q hPQ
  let dA : ℕ := max ((ratNum P).natDegree + (ratDen Q).natDegree)
    ((ratNum Q).natDegree + (ratDen P).natDegree)
  let dB : ℕ := (ratDen P).natDegree + (ratDen Q).natDegree
  let C_good : ℝ := 2 * (max dA (dB + 1) : ℝ) ^ 2 + (dB : ℝ)
  refine ⟨max C_good (2 * (M : ℝ) ^ ((1 : ℝ) / 2)), by positivity,
    fun p _ f₀ f₁ f₂ hf₀ hf₁ hf₂ hEigen₁ hEigen₂ ↦ ?_⟩
  have hp_nonneg : 0 ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  by_cases hdvd : p ∣ M
  · exact norm_sub_le_max_of_dvd hM (Fact.out : p.Prime).pos hdvd
      (norm_cornerOp_le_one P Q p hf₀ hf₁ hf₂) (norm_cornerMainTerm_le_one hf₀ hf₁ hf₂)
  · rcases hgood p hdvd with ⟨hdenP, hdenQ, _, _, hlin3, _⟩
    rcases hEigen₁ with ⟨E, φ, ψ, hf₁_eq⟩; rcases hEigen₂ with ⟨F, α, β, hf₂_eq⟩
    rw [cornerOp_eq_expect, cornerMainTerm_def, ← Finset.expect_sub_distrib]
    have hpoint (x₁ x₂ : ZMod p) :
        ‖((p : ℂ)⁻¹ * ∑ y ∈ nonPoleFinset P Q p,
            f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y)) -
          f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂)) * (𝔼 b : ZMod p, f₂ (x₁, b))‖ ≤
          C_good * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      let u : ℂ := f₀ (x₁, x₂) * f₁ (x₁, x₂) * f₂ (x₁, x₂)
      have hu_le : ‖u‖ ≤ 1 := norm_mul_le_one (norm_mul_le_one (hf₀ _) (hf₁ _)) (hf₂ _)
      have hsum_u : (p : ℂ)⁻¹ * (∑ y ∈ nonPoleFinset P Q p,
            f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y)) =
          u * ((p : ℂ)⁻¹ * ∑ y ∈ nonPoleFinset P Q p,
            (ZMod.stdAddChar (φ x₂ * ratEval P p y + α x₁ * ratEval Q p y) : ℂ)) := by
        have hterm (y : ZMod p) :
            f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y) =
              u * (ZMod.stdAddChar (φ x₂ * ratEval P p y + α x₁ * ratEval Q p y) : ℂ) := by
          simp only [u, hf₁_eq, hf₂_eq, mul_add, stdAddChar_add_mul]; ring
        simp_rw [hterm, ← Finset.mul_sum]; ring
      have he₁ : (𝔼 a : ZMod p, f₁ (a, x₂)) =
          if φ x₂ = 0 then E.indicator 1 x₂ * expPhase (ψ x₂) else 0 := by
        simp_rw [hf₁_eq]; exact expect_firstCoordEigen_term E φ ψ x₂
      have he₂ : (𝔼 b : ZMod p, f₂ (x₁, b)) =
          if α x₁ = 0 then F.indicator 1 x₁ * expPhase (β x₁) else 0 := by
        simp_rw [hf₂_eq]; exact expect_secondCoordEigen_term F α β x₁
      rw [hsum_u, he₁, he₂]; by_cases hzero : φ x₂ = 0 ∧ α x₁ = 0
      · rcases hzero with ⟨hφ, hα⟩
        have hu_zero : f₀ (x₁, x₂) * (E.indicator 1 x₂ * expPhase (ψ x₂)) *
            (F.indicator 1 x₁ * expPhase (β x₁)) = u := by
          simp [u, hf₁_eq, hf₂_eq, hφ, hα, AddChar.map_zero_eq_one]
        simp only [hφ, hα, ite_true, zero_mul, add_zero, AddChar.map_zero_eq_one,
          Finset.sum_const, nsmul_eq_mul, mul_one, hu_zero]
        rw [show u * ((p : ℂ)⁻¹ * ((nonPoleFinset P Q p).card : ℂ)) - u =
            u * ((p : ℂ)⁻¹ * ((nonPoleFinset P Q p).card : ℂ) - 1) by ring, norm_mul]
        have hsub : (Finset.univ.filter fun y : ZMod p ↦ ¬ (ratNonPole P p y ∧ ratNonPole Q p y)) ⊆
            (Finset.univ.filter fun y : ZMod p ↦ ¬ ratNonPole P p y) ∪
              (Finset.univ.filter fun y : ZMod p ↦ ¬ ratNonPole Q p y) := fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            not_and_or] at hy ⊢; exact hy
        have hcard_err := norm_inv_mul_card_sub_one_le _ ((Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add
            (card_filter_not_ratNonPole_le hdenP) (card_filter_not_ratNonPole_le hdenQ))))
        have hdB_le : (dB : ℝ) ≤ C_good := by
          dsimp only [C_good]; linarith [sq_nonneg (max (dA : ℝ) ((dB : ℝ) + 1))]
        exact ((mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)).trans
          ((one_mul _).trans_le hcard_err)).trans (mul_le_mul_of_nonneg_right hdB_le hp_nonneg)
      · have hmain0 : f₀ (x₁, x₂) * (if φ x₂ = 0 then E.indicator 1 x₂ * expPhase (ψ x₂) else 0) *
            (if α x₁ = 0 then F.indicator 1 x₁ * expPhase (β x₁) else 0) = 0 := by
          by_cases hφ : φ x₂ = 0
          · simp [show α x₁ ≠ 0 from fun hα ↦ hzero ⟨hφ, hα⟩]
          · simp [hφ]
        rw [hmain0, sub_zero, norm_mul u]
        let A : (ZMod p)[X] := Polynomial.C (φ x₂) * (ratModNum P p * ratModDen Q p) +
          Polynomial.C (α x₁) * (ratModNum Q p * ratModDen P p)
        let B : (ZMod p)[X] := ratModDen P p * ratModDen Q p
        have hlinAB : LinearIndependent (ZMod p) ![A, B] := by
          rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
          simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Polynomial.smul_eq_C_mul] at hc
          have hc3 : ∑ i : Fin 3, (![c 0 * φ x₂, c 0 * α x₁, c 1] : Fin 3 → ZMod p) i •
              ![ratModNum P p * ratModDen Q p, ratModNum Q p * ratModDen P p,
                ratModDen P p * ratModDen Q p] i = 0 := by
            rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Polynomial.smul_eq_C_mul, Polynomial.C_mul]; linear_combination hc
          have h012 := Fintype.linearIndependent_iff.mp hlin3 ![c 0 * φ x₂, c 0 * α x₁, c 1] hc3
          intro i; fin_cases i
          · by_cases hφ : φ x₂ = 0
            · exact (mul_eq_zero.mp (h012 1)).resolve_right fun hα ↦ hzero ⟨hφ, hα⟩
            · exact (mul_eq_zero.mp (h012 0)).resolve_right hφ
          · exact h012 2
        have heval_eq : (∑ y ∈ nonPoleFinset P Q p,
              (ZMod.stdAddChar (φ x₂ * ratEval P p y + α x₁ * ratEval Q p y) : ℂ)) =
            ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ B.eval y ≠ 0),
              (ZMod.stdAddChar (A.eval y / B.eval y) : ℂ) := by
          refine Finset.sum_congr (by ext y; simp [B, ratNonPole_iff]) fun y hy ↦ ?_
          have hprod_ne : (ratModDen P p).eval y * (ratModDen Q p).eval y ≠ 0 := by
            simpa [B] using (Finset.mem_filter.mp hy).2
          congr 2; simp only [A, B, ratEval_def, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C]
          field_simp [left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne]
        have hterm_deg (c : ZMod p) (R S : RatFunc ℚ) :
            (Polynomial.C c * (ratModNum R p * ratModDen S p)).natDegree ≤
              (ratNum R).natDegree + (ratDen S).natDegree :=
          (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add Polynomial.natDegree_map_le Polynomial.natDegree_map_le))
        have hdegA : A.natDegree ≤ dA := (Polynomial.natDegree_add_le _ _).trans
          (max_le ((hterm_deg _ _ _).trans (le_max_left _ _))
            ((hterm_deg _ _ _).trans (le_max_right _ _)))
        have hdegB : B.natDegree ≤ dB := Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add Polynomial.natDegree_map_le Polynomial.natDegree_map_le)
        rw [heval_eq]; exact (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)).trans
          ((one_mul _).trans_le
            (norm_inv_mul_polyDiv_sum_le (mul_ne_zero hdenP hdenQ) hlinAB hdegA hdegB))
    exact (norm_expect_le_of_le _ fun x₁ ↦ by
      rw [← Finset.expect_sub_distrib]; exact norm_expect_le_of_le _ fun x₂ ↦ hpoint x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_nonneg)

end Papers.arxiv_2501_04887
