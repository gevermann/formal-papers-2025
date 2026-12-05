module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2503_11099.ErrorFunctionApprox
public import Papers.arxiv_2503_11099.SpectralAndKLBounds

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Reduction to Product Gaussians via Approximate Diagonalization

Formalization of Appendix B (`sec:algor-with-appr`, lines 1415–1451 and 1513–1752) of
`arXiv:2503.11099v1` (*Approximating the Total Variation Distance between Gaussians* by Arnab
Bhattacharyya, Weiming Feng, and Piyush Srivastava): polynomial-precision reduction from general
rational positive-definite multivariate Gaussian TV estimation to diagonal product Gaussians using
`O(n^3)` arithmetic operations and two approximate diagonalizations, plus the exponential-inverse
TV lower bound for distinct bit-bounded rational Gaussians.

## Main declarations

* `IsIntBitBounded`, `IsRatBitBounded`, `isRatBitBounded_of_ratBitLen_le`,
  `ratBitLen_le_of_isRatBitBounded`: bit-length predicates `ℤ⟪a⟫`, `ℚ⟪a⟫` and `ratBitLen` bridge.
* `approxWhiteningMatrix`, `approxTransformedCov`, `approxDiagReduce`, `approxDiagDelta`,
  `approxDiagDelta_pos`, `approxDiagStage1Prog`, `approxDiagStage2Prog`,
  `approxDiagStage1Prog_correct_and_cost`, `approxDiagStage2Prog_correct_and_cost`,
  `ratBitLen_approxTransformedCov_le`, `ratBitLen_approxDiagReduce_le`: rational two-stage
  reduction, `O(n^3)` `RealRAMProg` implementation, and polynomial `ratBitLen` bounds.
* `probTVDist_whitened_self_le`, `approxTransformedCov_condNumber_le`,
  `probTVDist_transpose_mul_self_std_le`, `probTVDist_approxDiag_stage2_le`,
  `approxDiagReduce_error_bound`: `4 * κ^2` whitened condition bound and `\label{thm:error}`.
* `probTVDist_multivariateGaussian_rat_lower`,
  `probTVDist_multivariateGaussian_rat_posDef_lower`: `1 / 200 * 2 ^ -(3 * a + 4)` TV lower bound
  for distinct bit-bounded rational Gaussians.

## Source correspondence & errata

* `\label{thm:error}`, `\label{eq-t1}`–`\label{eq-t4}` (`ms.tex:1415–1433, 1513–1702`):
  `approxWhiteningMatrix`–`approxDiagReduce_error_bound`; `\label{lem:TVlower}`
  (`ms.tex:1705–1742`): `IsIntBitBounded`, `IsRatBitBounded`,
  `probTVDist_multivariateGaussian_rat_lower`.
* Following the repaired KL–Pinsker bounds in `SpectralAndKLBounds` (erratum on `\label{fact:TV}`
  at `ms.tex:1464, 1466`), `-ln det` steps
  bound `-ln det(Ã Σ₂ Ãᵀ)` and `-ln det(Q₁ᵀ Q₁)` via `det_sq_ge_of_sv_bounds` and
  `det_le_pow_mul_det_of_norm_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_11099

open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Bit-Bounded Integers and Rationals (`ℤ⟪a⟫`, `ℚ⟪a⟫`) and `ratBitLen` Bridge -/

section BitBoundedRationals

/-- Integer bit-length predicate `ℤ⟪a⟫`: `z.natAbs < 2 ^ a`. -/
def IsIntBitBounded (a : ℕ) (z : ℤ) : Prop := z.natAbs < 2 ^ a

/-- Rational bit-length predicate `ℚ⟪a⟫`: `q = p / d` with `p ∈ ℤ⟪a⟫` and `0 < d < 2 ^ a`. -/
def IsRatBitBounded (a : ℕ) (q : ℚ) : Prop :=
  ∃ (p : ℤ) (d : ℕ), 0 < d ∧ IsIntBitBounded a p ∧ d < 2 ^ a ∧ q = (p : ℚ) / (d : ℚ)

/-- Definitional unfolding of `IsIntBitBounded`. -/
lemma isIntBitBounded_def (a : ℕ) (z : ℤ) : IsIntBitBounded a z = (z.natAbs < 2 ^ a) := (rfl)

/-- Equivalence characterization of `IsIntBitBounded`. -/
@[simp] lemma isIntBitBounded_iff (a : ℕ) (z : ℤ) :
    IsIntBitBounded a z ↔ z.natAbs < 2 ^ a := (Iff.rfl)

/-- Definitional unfolding of `IsRatBitBounded`. -/
lemma isRatBitBounded_def (a : ℕ) (q : ℚ) :
    IsRatBitBounded a q =
      ∃ (p : ℤ) (d : ℕ), 0 < d ∧ IsIntBitBounded a p ∧ d < 2 ^ a ∧ q = (p : ℚ) / (d : ℚ) := (rfl)

/-- Equivalence characterization of `IsRatBitBounded`. -/
lemma isRatBitBounded_iff (a : ℕ) (q : ℚ) :
    IsRatBitBounded a q ↔
      ∃ (p : ℤ) (d : ℕ), 0 < d ∧ IsIntBitBounded a p ∧ d < 2 ^ a ∧ q = (p : ℚ) / (d : ℚ) :=
  (Iff.rfl)

/-- Any rational with `ratBitLen q ≤ a` belongs to `ℚ⟪a⟫` (`IsRatBitBounded a q`). -/
theorem isRatBitBounded_of_ratBitLen_le {a : ℕ} {q : ℚ} (hq : ratBitLen q ≤ a) :
    IsRatBitBounded a q := by
  rw [ratBitLen_def] at hq
  have hlt (m : ℕ) : m < 2 ^ (Nat.log2 m + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two m
  exact ⟨q.num, q.den, q.den_pos, (hlt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (hlt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)), (Rat.num_div_den q).symm⟩

/-- Any rational in `ℚ⟪a⟫` (`IsRatBitBounded a q`) satisfies `ratBitLen q ≤ 2 * a + 2`. -/
theorem ratBitLen_le_of_isRatBitBounded {a : ℕ} {q : ℚ} (hq : IsRatBitBounded a q) :
    ratBitLen q ≤ 2 * a + 2 := by
  obtain ⟨p, d, hd_pos, hp, hd, rfl⟩ := hq
  have hlog (m : ℕ) (h : m ≤ 2 ^ a) : Nat.log2 m ≤ a := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two a)
  have := hlog p.natAbs hp.le; have := hlog d hd.le; have := ratBitLen_divInt_le p hd_pos; omega

private lemma isRatBitBounded_mono {a b : ℕ} (hab : a ≤ b) {q : ℚ} (hq : IsRatBitBounded a q) :
    IsRatBitBounded b q := by
  obtain ⟨p, d, hd_pos, hp, hd, rfl⟩ := hq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hab
  exact ⟨p, d, hd_pos, hp.trans_le hpow, hd.trans_le hpow, rfl⟩

private lemma isRatBitBounded_inv {a : ℕ} {q : ℚ} (hq : IsRatBitBounded a q) :
    IsRatBitBounded (a + 1) q⁻¹ := by
  obtain ⟨p, d, hd_pos, hp, hd, rfl⟩ := hq
  have hpow : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ a)
  rcases lt_trichotomy p 0 with hneg | rfl | hpos
  · refine ⟨-(d : ℤ), p.natAbs, Int.natAbs_pos.mpr hneg.ne, by simp [hd.trans_le hpow],
      hp.trans_le hpow, ?_⟩
    have hpe : (p : ℚ) = -(p.natAbs : ℚ) := by
      have hp' : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos hneg.le
      have hp'' : p = -(p.natAbs : ℤ) := by linarith
      exact_mod_cast hp''
    rw [inv_div, hpe, div_neg, ← neg_div]; push_cast; rfl
  · exact ⟨0, 1, Nat.one_pos, by simp, Nat.one_lt_pow (by omega) (by decide), by simp⟩
  · refine ⟨(d : ℤ), p.natAbs, Int.natAbs_pos.mpr hpos.ne', by simp [hd.trans_le hpow],
      hp.trans_le hpow, ?_⟩
    have hpe : (p : ℚ) = (p.natAbs : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
    rw [inv_div, hpe]; push_cast; rfl

private lemma isRatBitBounded_mul {a b : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRatBitBounded a q₁) (h₂ : IsRatBitBounded b q₂) :
    IsRatBitBounded (a + b) (q₁ * q₂) := by
  obtain ⟨p₁, d₁, hd₁_pos, hp₁, hd₁, rfl⟩ := h₁
  obtain ⟨p₂, d₂, hd₂_pos, hp₂, hd₂, rfl⟩ := h₂
  exact ⟨p₁ * p₂, d₁ * d₂, Nat.mul_pos hd₁_pos hd₂_pos,
    by rw [isIntBitBounded_iff, Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul'' hp₁ hp₂,
    by rw [pow_add]; exact Nat.mul_lt_mul'' hd₁ hd₂, by push_cast; exact div_mul_div_comm _ _ _ _⟩

private lemma isRatBitBounded_add {a b : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRatBitBounded a q₁) (h₂ : IsRatBitBounded b q₂) :
    IsRatBitBounded (a + b + 1) (q₁ + q₂) := by
  obtain ⟨p₁, d₁, hd₁_pos, hp₁, hd₁, rfl⟩ := h₁
  obtain ⟨p₂, d₂, hd₂_pos, hp₂, hd₂, rfl⟩ := h₂
  have htri := Int.natAbs_add_le (p₁ * (d₂ : ℤ)) (p₂ * (d₁ : ℤ))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
  have hm1 : p₁.natAbs * d₂ < 2 ^ (a + b) := by rw [pow_add]; exact Nat.mul_lt_mul'' hp₁ hd₂
  have hm2 : p₂.natAbs * d₁ < 2 ^ (a + b) := by
    rw [pow_add, Nat.mul_comm (2 ^ a)]; exact Nat.mul_lt_mul'' hp₂ hd₁
  have hdd : d₁ * d₂ < 2 ^ (a + b) := by rw [pow_add]; exact Nat.mul_lt_mul'' hd₁ hd₂
  refine ⟨p₁ * (d₂ : ℤ) + p₂ * (d₁ : ℤ), d₁ * d₂, Nat.mul_pos hd₁_pos hd₂_pos,
    by rw [isIntBitBounded_iff, pow_succ]; omega,
    hdd.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)), ?_⟩
  push_cast
  rw [div_add_div _ _ (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr hd₂_pos.ne'),
    mul_comm (d₁ : ℚ)]

private lemma isRatBitBounded_sum_fin {m a : ℕ} {f : Fin m → ℚ}
    (hf : ∀ i, IsRatBitBounded a (f i)) :
    IsRatBitBounded ((m + 1) * (a + 1)) (∑ i : Fin m, f i) := by
  induction m with
  | zero => exact ⟨0, 1, Nat.one_pos, by simp, Nat.one_lt_pow (by omega) (by decide), by simp⟩
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      exact isRatBitBounded_mono (le_of_eq (by ring))
        (isRatBitBounded_add (hf 0) (ih fun i ↦ hf i.succ))

private lemma abs_cast_lt_two_pow_of_isRatBitBounded {a : ℕ} {q : ℚ}
    (hq : IsRatBitBounded a q) : |(q : ℝ)| < (2 : ℝ) ^ a := by
  obtain ⟨p, d, hd_pos, hp, _, rfl⟩ := hq
  have hp_lt : |(p : ℝ)| < (2 : ℝ) ^ a := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hp
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
    abs_of_pos (by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ))]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hd_pos)).trans_lt hp_lt

private lemma two_zpow_le_abs_sub_of_isRatBitBounded_ne {a : ℕ} {q₁ q₂ : ℚ}
    (h₁ : IsRatBitBounded a q₁) (h₂ : IsRatBitBounded a q₂) (hne : q₁ ≠ q₂) :
    (2 : ℝ) ^ (-(2 * (a : ℤ))) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := by
  obtain ⟨p₁, d₁, hd₁_pos, _, hd₁, rfl⟩ := h₁; obtain ⟨p₂, d₂, hd₂_pos, _, hd₂, rfl⟩ := h₂
  have hnum_ne : p₁ * (d₂ : ℤ) - p₂ * (d₁ : ℤ) ≠ 0 := fun h0 ↦ hne <| by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr hd₂_pos.ne')]
    exact_mod_cast sub_eq_zero.mp h0
  have hnum_ge1 : (1 : ℝ) ≤ |((p₁ * (d₂ : ℤ) - p₂ * (d₁ : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr hnum_ne
  have hden_le : ((d₁ * d₂ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
    exact_mod_cast (show d₁ * d₂ ≤ 2 ^ (2 * a) by
      rw [show 2 * a = a + a by omega, pow_add]; exact (Nat.mul_lt_mul'' hd₁ hd₂).le)
  have hden_pos : (0 : ℝ) < ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd₁_pos hd₂_pos
  have hsub_eq : (((p₁ : ℚ) / (d₁ : ℚ) : ℚ) : ℝ) - (((p₂ : ℚ) / (d₂ : ℚ) : ℚ) : ℝ) =
      ((p₁ * (d₂ : ℤ) - p₂ * (d₁ : ℤ) : ℤ) : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) := by
    push_cast
    rw [div_sub_div _ _ (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr hd₂_pos.ne'),
      mul_comm (d₁ : ℝ)]
  rw [hsub_eq, abs_div, abs_of_pos hden_pos, zpow_neg,
    show (2 * (a : ℤ)) = ((2 * a : ℕ) : ℤ) by norm_cast, zpow_natCast, inv_eq_one_div]
  exact div_le_div₀ (by positivity) hnum_ge1 hden_pos hden_le

end BitBoundedRationals

/-! ### 2. Rational Reduction, `O(n^3)` `RealRAMProg` Stages, and `ratBitLen` Bounds -/

section ApproxDiagReduction

/-- Rational approximate whitening matrix `Q₂ * diag(s₂⁻¹) * Q₂ᵀ`. -/
def approxWhiteningMatrix {n : ℕ} (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Q₂ * Matrix.diagonal (fun i ↦ (s₂ i)⁻¹) * Q₂ᵀ

/-- Rational transformed first covariance matrix `Ã * S₁ * Ãᵀ` (`Ã = approxWhiteningMatrix`). -/
def approxTransformedCov {n : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℚ) (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  approxWhiteningMatrix s₂ Q₂ * S₁ * (approxWhiteningMatrix s₂ Q₂)ᵀ

/-- Rational reduction map producing `((Q₁ᵀ * Ã) *ᵥ (μ₁ - μ₂), diag(s₁^2))`. -/
def approxDiagReduce {n : ℕ} (μ₁ μ₂ : Fin n → ℚ) (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) (s₁ : Fin n → ℚ)
    (Q₁ : Matrix (Fin n) (Fin n) ℚ) : (Fin n → ℚ) × Matrix (Fin n) (Fin n) ℚ :=
  ((Q₁ᵀ * approxWhiteningMatrix s₂ Q₂) *ᵥ (μ₁ - μ₂), Matrix.diagonal (fun i ↦ (s₁ i) ^ 2))

/-- Polynomial relative accuracy `δ = (min ε 1 * Δ)^2 / (10^7 * n * κ^2)` for every `ε > 0`. -/
def approxDiagDelta (n : ℕ) (ε Δ κ : ℝ) : ℝ :=
  (min ε 1 * Δ) ^ 2 / (10000000 * (n : ℝ) * κ ^ 2)

/-- Definitional unfolding of `approxWhiteningMatrix`. -/
lemma approxWhiteningMatrix_def {n : ℕ} (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ) :
    approxWhiteningMatrix s₂ Q₂ = Q₂ * Matrix.diagonal (fun i ↦ (s₂ i)⁻¹) * Q₂ᵀ := (rfl)

/-- Definitional unfolding of `approxTransformedCov`. -/
lemma approxTransformedCov_def {n : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℚ) (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) :
    approxTransformedCov S₁ s₂ Q₂ =
      approxWhiteningMatrix s₂ Q₂ * S₁ * (approxWhiteningMatrix s₂ Q₂)ᵀ := (rfl)

/-- Definitional unfolding of `approxDiagReduce`. -/
lemma approxDiagReduce_def {n : ℕ} (μ₁ μ₂ : Fin n → ℚ) (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ) :
    approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁ =
      ((Q₁ᵀ * approxWhiteningMatrix s₂ Q₂) *ᵥ (μ₁ - μ₂),
        Matrix.diagonal (fun i ↦ (s₁ i) ^ 2)) := (rfl)

/-- Definitional unfolding of `approxDiagDelta`. -/
lemma approxDiagDelta_def (n : ℕ) (ε Δ κ : ℝ) :
    approxDiagDelta n ε Δ κ = (min ε 1 * Δ) ^ 2 / (10000000 * (n : ℝ) * κ ^ 2) := (rfl)

/-- Strict positivity of `approxDiagDelta n ε Δ κ` when `[NeZero n]`, `ε > 0`, `Δ > 0`, `κ > 0`. -/
theorem approxDiagDelta_pos {n : ℕ} [NeZero n] {ε Δ κ : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hκ : 0 < κ) : 0 < approxDiagDelta n ε Δ κ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  rw [approxDiagDelta_def]; positivity

/-- Sequential `RealRAMProg` construction of a `Fin m → α` vector from coordinate programs. -/
def vecBuildProg {α : Type*} : (m : ℕ) → (Fin m → RealRAMProg α) → RealRAMProg (Fin m → α)
  | 0, _ => .pure Fin.elim0
  | m + 1, f => (f 0).bind fun x₀ ↦
      (vecBuildProg m (fun i ↦ f i.succ)).bind fun xs ↦ .pure (Fin.cons x₀ xs)

/-- Sequential `RealRAMProg` evaluation of the dot product `∑ i : Fin m, u i * v i`. -/
def dotProdProg : (m : ℕ) → (Fin m → ℝ) → (Fin m → ℝ) → RealRAMProg ℝ
  | 0, _, _ => .pure 0
  | m + 1, u, v => .op2 .mul (u 0) (v 0) fun prod ↦
      (dotProdProg m (fun i ↦ u i.succ) (fun i ↦ v i.succ)).bind fun rest ↦
        .op2 .add prod rest .pure

/-- Sequential `O(n^3)` `RealRAMProg` evaluation of `A * B`. -/
def matMulProg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    RealRAMProg (Matrix (Fin n) (Fin n) ℝ) :=
  (vecBuildProg n fun i ↦ vecBuildProg n fun j ↦ dotProdProg n (A i) (fun k ↦ B k j)).map
    Matrix.of

/-- Sequential `O(n^2)` `RealRAMProg` evaluation of `A *ᵥ v`. -/
def mulVecProg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    RealRAMProg (Fin n → ℝ) :=
  vecBuildProg n fun i ↦ dotProdProg n (A i) v

/-- Deterministic `O(n^3)` `RealRAMProg` stage computing `Ã * S₁ * Ãᵀ` from `(S₁, s₂, Q₂)`. -/
def approxDiagStage1Prog {n : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℝ) (s₂ : Fin n → ℝ)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) : RealRAMProg (Matrix (Fin n) (Fin n) ℝ) :=
  ((vecBuildProg n fun i ↦ .op1 .inv (s₂ i) .pure).map Matrix.diagonal).bind fun Dinv ↦
    (matMulProg Q₂ Dinv).bind fun QD ↦ (matMulProg QD Q₂ᵀ).bind fun W ↦
      (matMulProg W S₁).bind fun WS ↦ matMulProg WS Wᵀ

/-- Deterministic `O(n^3)` `RealRAMProg` stage computing `((Q₁ᵀ * Ã) *ᵥ (μ₁ - μ₂), diag(s₁^2))`. -/
def approxDiagStage2Prog {n : ℕ} (μ₁ μ₂ s₂ : Fin n → ℝ) (Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (s₁ : Fin n → ℝ) (Q₁ : Matrix (Fin n) (Fin n) ℝ) :
    RealRAMProg ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  ((vecBuildProg n fun i ↦ .op1 .inv (s₂ i) .pure).map Matrix.diagonal).bind fun Dinv ↦
    (matMulProg Q₂ Dinv).bind fun QD ↦ (matMulProg QD Q₂ᵀ).bind fun W ↦
      (matMulProg Q₁ᵀ W).bind fun QW ↦
        (vecBuildProg n fun i ↦ .op2 .sub (μ₁ i) (μ₂ i) .pure).bind fun diff ↦
          (mulVecProg QW diff).bind fun μ_out ↦
            (vecBuildProg n fun i ↦ .op2 .mul (s₁ i) (s₁ i) .pure).bind fun d_out ↦
              .pure (μ_out, Matrix.diagonal d_out)

private lemma arithCost_bind_le {α β : Type*} (p : RealRAMProg α) (f : α → RealRAMProg β)
    {C₁ C₂ : ℕ} (hp : p.arithCost ≤ C₁) (hf : ∀ a, (f a).arithCost ≤ C₂) :
    (p.bind f).arithCost ≤ C₁ + C₂ :=
  (RealRAMProg.arithCost_bind_const p f C₂ hf).trans (Nat.add_le_add_right hp C₂)

private lemma map_props {α β : Type*} {p : RealRAMProg α} (f : α → β)
    (hdet : p.IsDeterministic) :
    (p.map f).IsDeterministic ∧ (p.map f).runDet = f p.runDet ∧
      (p.map f).arithCost ≤ p.arithCost :=
  ⟨RealRAMProg.isDeterministic_bind hdet fun _ ↦ trivial,
    by change (p.bind fun a ↦ .pure (f a)).runDet = f p.runDet
       rw [RealRAMProg.runDet_bind hdet]; rfl,
    by change (p.bind fun a ↦ .pure (f a)).arithCost ≤ p.arithCost
       exact (RealRAMProg.arithCost_bind_const p _ 0 fun _ ↦ by simp).trans_eq (Nat.add_zero _)⟩

private lemma vecBuildProg_props {α : Type*} (m : ℕ) (f : Fin m → RealRAMProg α) (C : ℕ)
    (hdet : ∀ i, (f i).IsDeterministic) (hcost : ∀ i, (f i).arithCost ≤ C) :
    (vecBuildProg m f).IsDeterministic ∧ (vecBuildProg m f).runDet = (fun i ↦ (f i).runDet) ∧
      (vecBuildProg m f).arithCost ≤ m * C := by
  induction m with
  | zero => exact ⟨trivial, funext fun i ↦ Fin.elim0 i, by simp [vecBuildProg]⟩
  | succ m ih =>
      obtain ⟨hd, hr, hc⟩ := ih (fun i ↦ f i.succ) (fun i ↦ hdet i.succ) (fun i ↦ hcost i.succ)
      refine ⟨RealRAMProg.isDeterministic_bind (hdet 0) fun _ ↦
        RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial, ?_, ?_⟩
      · dsimp only [vecBuildProg]
        rw [RealRAMProg.runDet_bind (hdet 0), RealRAMProg.runDet_bind hd, hr]
        funext j; refine Fin.cases ?_ ?_ j <;> simp
      · dsimp only [vecBuildProg]
        exact (arithCost_bind_le (f 0) _ (hcost 0) fun _ ↦
          (RealRAMProg.arithCost_bind_const _ _ 0 fun _ ↦ by simp).trans
            (by simpa using hc)).trans_eq (by ring)

private lemma dotProdProg_props (m : ℕ) (u v : Fin m → ℝ) :
    (dotProdProg m u v).IsDeterministic ∧ (dotProdProg m u v).runDet = ∑ i : Fin m, u i * v i ∧
      (dotProdProg m u v).arithCost ≤ 2 * m := by
  induction m with
  | zero => simp [dotProdProg]
  | succ m ih =>
      obtain ⟨hd, hr, hc⟩ := ih (fun i ↦ u i.succ) (fun i ↦ v i.succ)
      refine ⟨RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial, ?_, ?_⟩
      · change ((dotProdProg m _ _).bind fun rest ↦ .op2 .add (u 0 * v 0) rest .pure).runDet = _
        rw [RealRAMProg.runDet_bind hd, hr, Fin.sum_univ_succ]; rfl
      · change 1 + ((dotProdProg m _ _).bind fun rest ↦
            .op2 .add (u 0 * v 0) rest .pure).arithCost ≤ 2 * (m + 1)
        have hb := RealRAMProg.arithCost_bind_const (dotProdProg m (fun i ↦ u i.succ)
          (fun i ↦ v i.succ)) (fun rest ↦ .op2 .add (u 0 * v 0) rest .pure) 1 fun _ ↦ le_rfl
        omega

private lemma matMulProg_props {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matMulProg A B).IsDeterministic ∧ (matMulProg A B).runDet = A * B ∧
      (matMulProg A B).arithCost ≤ 2 * n ^ 3 := by
  have hrow (i : Fin n) := vecBuildProg_props n (fun j ↦ dotProdProg n (A i) (fun k ↦ B k j))
    (2 * n) (fun j ↦ (dotProdProg_props n _ _).1) (fun j ↦ (dotProdProg_props n _ _).2.2)
  obtain ⟨hd, hr, hc⟩ := vecBuildProg_props n _ (n * (2 * n))
    (fun i ↦ (hrow i).1) (fun i ↦ (hrow i).2.2)
  obtain ⟨hd', hr', hc'⟩ := map_props Matrix.of hd
  exact ⟨hd', by rw [matMulProg, hr', hr]; ext i j; simp [(hrow i).2.1,
    (dotProdProg_props n (A i) _).2.1, Matrix.mul_apply], hc'.trans (hc.trans_eq (by ring))⟩

private lemma mulVecProg_props {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (mulVecProg A v).IsDeterministic ∧ (mulVecProg A v).runDet = A *ᵥ v ∧
      (mulVecProg A v).arithCost ≤ 2 * n ^ 2 := by
  obtain ⟨hd, hr, hc⟩ := vecBuildProg_props n (fun i ↦ dotProdProg n (A i) v) (2 * n)
    (fun i ↦ (dotProdProg_props n (A i) v).1) (fun i ↦ (dotProdProg_props n (A i) v).2.2)
  exact ⟨hd, by dsimp only [mulVecProg]; rw [hr]; ext i; simp [(dotProdProg_props n (A i) v).2.1,
    Matrix.mulVec, dotProduct], hc.trans_eq (by ring)⟩

private lemma map_mul_ratCast {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℚ) :
    (X * Y).map (Rat.cast : ℚ → ℝ) = X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
  Matrix.map_mul (L := X) (M := Y) (f := Rat.castHom ℝ)

private lemma cast_approxWhiteningMatrix {n : ℕ} (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ) :
    Q₂.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ ((s₂ i : ℝ))⁻¹) *
        (Q₂.map (Rat.cast : ℚ → ℝ))ᵀ =
      (approxWhiteningMatrix s₂ Q₂).map (Rat.cast : ℚ → ℝ) := by
  have hdiag : Matrix.diagonal (fun i ↦ ((s₂ i : ℝ))⁻¹) =
      (Matrix.diagonal fun i ↦ (s₂ i)⁻¹).map (Rat.cast : ℚ → ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [approxWhiteningMatrix_def, map_mul_ratCast, map_mul_ratCast, hdiag]; rfl

private lemma approxWhiteningProg_props {n : ℕ} {α : Type*} (s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (k : Matrix (Fin n) (Fin n) ℝ → RealRAMProg α) (C : ℕ)
    (hdet : ∀ W, (k W).IsDeterministic) (hcost : ∀ W, (k W).arithCost ≤ C) :
    let p := ((vecBuildProg n fun i ↦ .op1 .inv (s₂ i : ℝ) .pure).map Matrix.diagonal).bind
      fun Dinv ↦ (matMulProg (Q₂.map (Rat.cast : ℚ → ℝ)) Dinv).bind fun QD ↦
        (matMulProg QD (Q₂.map (Rat.cast : ℚ → ℝ))ᵀ).bind k
    p.IsDeterministic ∧
      p.runDet = (k ((approxWhiteningMatrix s₂ Q₂).map (Rat.cast : ℚ → ℝ))).runDet ∧
      p.arithCost ≤ n + 4 * n ^ 3 + C := by
  obtain ⟨hd0, hr0, hc0⟩ := vecBuildProg_props n (fun i ↦ .op1 .inv (s₂ i : ℝ) .pure) 1
    (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  obtain ⟨hdD, hrD, hcD⟩ := map_props Matrix.diagonal hd0
  have hD : ((vecBuildProg n fun i ↦ .op1 .inv (s₂ i : ℝ) .pure).map Matrix.diagonal).runDet =
      Matrix.diagonal (fun i ↦ ((s₂ i : ℝ))⁻¹) := by
    rw [hrD, hr0]; ext i j; by_cases hij : i = j
    · subst hij; rfl
    · simp [hij]
  have hm := @matMulProg_props n
  refine ⟨RealRAMProg.isDeterministic_bind hdD fun Dinv ↦
      RealRAMProg.isDeterministic_bind (hm _ Dinv).1 fun QD ↦
        RealRAMProg.isDeterministic_bind (hm QD _).1 hdet, ?_, ?_⟩
  · rw [RealRAMProg.runDet_bind hdD, hD, RealRAMProg.runDet_bind (hm _ _).1, (hm _ _).2.1,
      RealRAMProg.runDet_bind (hm _ _).1, (hm _ _).2.1, cast_approxWhiteningMatrix]
  · refine (arithCost_bind_le _ _ (hcD.trans (by omega)) fun Dinv ↦
      arithCost_bind_le _ _ (hm _ Dinv).2.2 fun QD ↦
        arithCost_bind_le _ k (hm QD _).2.2 hcost).trans ?_
    omega

/-- Stage 1 (`approxDiagStage1Prog`) is deterministic, computes `(approxTransformedCov S₁ s₂ Q₂)`
over `ℝ`, and uses at most `9 * n ^ 3` arithmetic operations. -/
theorem approxDiagStage1Prog_correct_and_cost {n : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℚ)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ) :
    let p := approxDiagStage1Prog (S₁.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (s₂ i : ℝ))
      (Q₂.map (Rat.cast : ℚ → ℝ))
    p.IsDeterministic ∧
      p.runDet = (approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ) ∧
      p.arithCost ≤ 9 * n ^ 3 := by
  have hm := @matMulProg_props n
  obtain ⟨hd, hr, hc⟩ := approxWhiteningProg_props s₂ Q₂
    (fun W ↦ (matMulProg W (S₁.map (Rat.cast : ℚ → ℝ))).bind fun WS ↦ matMulProg WS Wᵀ)
    (4 * n ^ 3)
    (fun W ↦ RealRAMProg.isDeterministic_bind (hm W _).1 fun WS ↦ (hm WS Wᵀ).1)
    (fun W ↦ (arithCost_bind_le _ _ (hm W _).2.2 fun WS ↦ (hm WS Wᵀ).2.2).trans_eq (by ring))
  refine ⟨hd, ?_, ?_⟩
  · dsimp only [approxDiagStage1Prog]; rw [hr, RealRAMProg.runDet_bind (hm _ _).1, (hm _ _).2.1,
      (hm _ _).2.1, approxTransformedCov_def, map_mul_ratCast, map_mul_ratCast]; rfl
  · refine hc.trans ?_; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · nlinarith [Nat.pow_le_pow_left hn 2]

/-- Stage 2 (`approxDiagStage2Prog`) is deterministic, computes
`(approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁)` over `ℝ`, and uses at most `11 * n ^ 3` arithmetic
operations. -/
theorem approxDiagStage2Prog_correct_and_cost {n : ℕ} (μ₁ μ₂ s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ) :
    let p := approxDiagStage2Prog (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
      (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (s₁ i : ℝ))
      (Q₁.map (Rat.cast : ℚ → ℝ))
    let out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
    p.IsDeterministic ∧
      p.runDet = ((fun i ↦ (out.1 i : ℝ)), out.2.map (Rat.cast : ℚ → ℝ)) ∧
      p.arithCost ≤ 11 * n ^ 3 := by
  obtain ⟨hd_diff, hr_diff, hc_diff⟩ := vecBuildProg_props n
    (fun i ↦ .op2 .sub (μ₁ i : ℝ) (μ₂ i : ℝ) .pure) 1 (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  obtain ⟨hd_sq, hr_sq, hc_sq⟩ := vecBuildProg_props n
    (fun i ↦ .op2 .mul (s₁ i : ℝ) (s₁ i : ℝ) .pure) 1 (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  have hm := @matMulProg_props n; have hmv := @mulVecProg_props n
  obtain ⟨hd, hr, hc⟩ := approxWhiteningProg_props s₂ Q₂
    (fun W ↦ (matMulProg (Q₁.map (Rat.cast : ℚ → ℝ))ᵀ W).bind fun QW ↦
      (vecBuildProg n fun i ↦ .op2 .sub (μ₁ i : ℝ) (μ₂ i : ℝ) .pure).bind fun diff ↦
        (mulVecProg QW diff).bind fun μ_out ↦
          (vecBuildProg n fun i ↦ .op2 .mul (s₁ i : ℝ) (s₁ i : ℝ) .pure).bind fun d_out ↦
            .pure (μ_out, Matrix.diagonal d_out))
    (2 * n ^ 3 + 2 * n ^ 2 + 2 * n)
    (fun W ↦ RealRAMProg.isDeterministic_bind (hm _ W).1 fun QW ↦
      RealRAMProg.isDeterministic_bind hd_diff fun diff ↦
        RealRAMProg.isDeterministic_bind (hmv QW diff).1 fun _ ↦
          RealRAMProg.isDeterministic_bind hd_sq fun _ ↦ trivial)
    (fun W ↦ (arithCost_bind_le _ _ (hm _ W).2.2 fun QW ↦
      arithCost_bind_le _ _ hc_diff fun diff ↦ arithCost_bind_le _ _ (hmv QW diff).2.2 fun _ ↦
        (arithCost_bind_le _ _ hc_sq fun _ ↦ (RealRAMProg.arithCost_pure _).le).trans_eq
          (Nat.add_zero _)).trans (by simp only [Nat.mul_one]; omega))
  refine ⟨hd, ?_, ?_⟩
  · dsimp only [approxDiagStage2Prog]
    rw [hr, RealRAMProg.runDet_bind (hm _ _).1, (hm _ _).2.1, RealRAMProg.runDet_bind hd_diff,
      hr_diff, RealRAMProg.runDet_bind (hmv _ _).1, (hmv _ _).2.1, RealRAMProg.runDet_bind hd_sq,
      hr_sq, RealRAMProg.runDet_pure]
    have hQ1t : (Q₁.map (Rat.cast : ℚ → ℝ))ᵀ = Q₁ᵀ.map (Rat.cast : ℚ → ℝ) := rfl
    ext i
    · dsimp only [approxDiagReduce]; rw [hQ1t, ← map_mul_ratCast]
      change ∑ j, ((Q₁ᵀ * approxWhiteningMatrix s₂ Q₂) i j : ℝ) * ((μ₁ j : ℝ) - (μ₂ j : ℝ)) = _
      simp [Matrix.mulVec, dotProduct]
    · rename_i j; dsimp only [approxDiagReduce]; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.map_apply, Rat.cast_pow]
        change (s₁ i : ℝ) * (s₁ i : ℝ) = (s₁ i : ℝ) ^ 2; ring
      · simp [hij]
  · refine hc.trans ?_; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · nlinarith [Nat.pow_le_pow_left hn 2]

private lemma diagSizes_bind_eq_nil {α β : Type*} {p : RealRAMProg α}
    (hp : p.IsDeterministic) (hp_dg : p.diagSizes = [])
    {f : α → RealRAMProg β} (hf : (f p.runDet).diagSizes = []) :
    (p.bind f).diagSizes = [] := by
  induction p with
  | pure _ => exact hf
  | op1 _ _ _ ih => exact ih _ hp hp_dg hf
  | op2 _ _ _ _ ih => exact ih _ hp hp_dg hf
  | diag _ _ _ _ => exact absurd hp_dg (List.cons_ne_nil _ _)
  | bernoulli _ _ _ => exact False.elim hp

private lemma vecBuildProg_diagSizes {α : Type*} (m : ℕ) (f : Fin m → RealRAMProg α)
    (hdet : ∀ i, (f i).IsDeterministic) (hdg : ∀ i, (f i).diagSizes = []) :
    (vecBuildProg m f).diagSizes = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hdm : (vecBuildProg m fun i : Fin m ↦ f i.succ).IsDeterministic :=
        (vecBuildProg_props m (fun i : Fin m ↦ f i.succ) (∑ i : Fin m, (f i.succ).arithCost)
          (fun i ↦ hdet i.succ) fun i ↦ Finset.single_le_sum
            (fun (j : Fin m) _ ↦ Nat.zero_le ((f j.succ).arithCost)) (Finset.mem_univ i)).1
      exact diagSizes_bind_eq_nil (hdet 0) (hdg 0) <|
        diagSizes_bind_eq_nil hdm (ih (fun i ↦ f i.succ) (fun i ↦ hdet i.succ)
          (fun i ↦ hdg i.succ)) rfl

private lemma dotProdProg_diagSizes (m : ℕ) (u v : Fin m → ℝ) :
    (dotProdProg m u v).diagSizes = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
      exact diagSizes_bind_eq_nil (dotProdProg_props m _ _).1
        (ih (fun i ↦ u i.succ) (fun i ↦ v i.succ)) rfl

private lemma matMulProg_diagSizes {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matMulProg A B).diagSizes = [] := by
  have hrow (i : Fin n) : (vecBuildProg n fun j ↦ dotProdProg n (A i) (fun k ↦ B k j)).diagSizes =
      [] :=
    vecBuildProg_diagSizes n _ (fun j ↦ (dotProdProg_props n _ _).1)
      (fun j ↦ dotProdProg_diagSizes n _ _)
  have hrow_det (i : Fin n) :
      (vecBuildProg n fun j ↦ dotProdProg n (A i) (fun k ↦ B k j)).IsDeterministic :=
    (vecBuildProg_props n _ (2 * n) (fun j ↦ (dotProdProg_props n _ _).1)
      (fun j ↦ (dotProdProg_props n _ _).2.2)).1
  have hmat := vecBuildProg_diagSizes n _ hrow_det hrow
  have hmat_det := (vecBuildProg_props n _ (n * (2 * n)) hrow_det fun i ↦
    (vecBuildProg_props n _ (2 * n) (fun j ↦ (dotProdProg_props n _ _).1)
      (fun j ↦ (dotProdProg_props n _ _).2.2)).2.2).1
  exact diagSizes_bind_eq_nil hmat_det hmat rfl

private lemma mulVecProg_diagSizes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (mulVecProg A v).diagSizes = [] :=
  vecBuildProg_diagSizes n _ (fun i ↦ (dotProdProg_props n (A i) v).1)
    (fun i ↦ dotProdProg_diagSizes n (A i) v)

private lemma approxWhiteningStage_diagSizes {n : ℕ} {α : Type*} (s₂ : Fin n → ℝ)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (k : Matrix (Fin n) (Fin n) ℝ → RealRAMProg α)
    (hk : ∀ W, (k W).diagSizes = []) :
    (((vecBuildProg n fun i ↦ .op1 .inv (s₂ i) .pure).map Matrix.diagonal).bind fun Dinv ↦
      (matMulProg Q₂ Dinv).bind fun QD ↦ (matMulProg QD Q₂ᵀ).bind k).diagSizes = [] := by
  obtain ⟨hd0, _, _⟩ := vecBuildProg_props n (fun i ↦ .op1 .inv (s₂ i) .pure) 1
    (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  have hdg0 : (vecBuildProg n fun i ↦ .op1 .inv (s₂ i) .pure).diagSizes = [] :=
    vecBuildProg_diagSizes n _ (fun _ ↦ trivial) (fun _ ↦ rfl)
  have hdgD : ((vecBuildProg n fun i ↦ .op1 .inv (s₂ i) .pure).map Matrix.diagonal).diagSizes =
      [] := diagSizes_bind_eq_nil hd0 hdg0 rfl
  have hdD : ((vecBuildProg n fun i ↦
      .op1 .inv (s₂ i) .pure).map Matrix.diagonal).IsDeterministic :=
    (map_props Matrix.diagonal hd0).1
  exact diagSizes_bind_eq_nil hdD hdgD <|
    diagSizes_bind_eq_nil (matMulProg_props Q₂ _).1 (matMulProg_diagSizes Q₂ _) <|
      diagSizes_bind_eq_nil (matMulProg_props _ Q₂ᵀ).1 (matMulProg_diagSizes _ Q₂ᵀ) (hk _)

/-- `approxDiagStage1Prog` performs zero exact matrix diagonalizations (`diagSizes = []`). -/
theorem approxDiagStage1Prog_diagSizes {n : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℝ)
    (s₂ : Fin n → ℝ) (Q₂ : Matrix (Fin n) (Fin n) ℝ) :
    (approxDiagStage1Prog S₁ s₂ Q₂).diagSizes = [] :=
  approxWhiteningStage_diagSizes s₂ Q₂
    (fun W ↦ (matMulProg W S₁).bind fun WS ↦ matMulProg WS Wᵀ) fun W ↦
      diagSizes_bind_eq_nil (matMulProg_props W S₁).1 (matMulProg_diagSizes W S₁)
        (matMulProg_diagSizes _ Wᵀ)

/-- `approxDiagStage2Prog` performs zero exact matrix diagonalizations (`diagSizes = []`). -/
theorem approxDiagStage2Prog_diagSizes {n : ℕ} (μ₁ μ₂ s₂ : Fin n → ℝ)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (s₁ : Fin n → ℝ) (Q₁ : Matrix (Fin n) (Fin n) ℝ) :
    (approxDiagStage2Prog μ₁ μ₂ s₂ Q₂ s₁ Q₁).diagSizes = [] := by
  obtain ⟨hd_diff, _, _⟩ := vecBuildProg_props n
    (fun i ↦ .op2 .sub (μ₁ i) (μ₂ i) .pure) 1 (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  obtain ⟨hd_sq, _, _⟩ := vecBuildProg_props n
    (fun i ↦ .op2 .mul (s₁ i) (s₁ i) .pure) 1 (fun _ ↦ trivial) (fun _ ↦ le_rfl)
  have hdg_diff : (vecBuildProg n fun i ↦ .op2 .sub (μ₁ i) (μ₂ i) .pure).diagSizes = [] :=
    vecBuildProg_diagSizes n _ (fun _ ↦ trivial) (fun _ ↦ rfl)
  have hdg_sq : (vecBuildProg n fun i ↦ .op2 .mul (s₁ i) (s₁ i) .pure).diagSizes = [] :=
    vecBuildProg_diagSizes n _ (fun _ ↦ trivial) (fun _ ↦ rfl)
  exact approxWhiteningStage_diagSizes s₂ Q₂ _ fun W ↦
    diagSizes_bind_eq_nil (matMulProg_props Q₁ᵀ W).1 (matMulProg_diagSizes Q₁ᵀ W) <|
      diagSizes_bind_eq_nil hd_diff hdg_diff <|
        diagSizes_bind_eq_nil (mulVecProg_props _ _).1 (mulVecProg_diagSizes _ _) <|
          diagSizes_bind_eq_nil hd_sq hdg_sq rfl

private lemma isRatBitBounded_approxWhiteningMatrix {n L : ℕ} (hL : 2 ≤ L)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (hs₂ : ∀ i, ratBitLen (s₂ i) ≤ L) (hQ₂ : ∀ i j, ratBitLen (Q₂ i j) ≤ L) (i j : Fin n) :
    IsRatBitBounded (4 * (n + 1) * L) ((approxWhiteningMatrix s₂ Q₂) i j) := by
  rw [approxWhiteningMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact isRatBitBounded_mono
    ((Nat.mul_le_mul_left (n + 1) (by omega : 3 * L + 1 + 1 ≤ 4 * L)).trans_eq (by ring))
    (isRatBitBounded_sum_fin fun k ↦ isRatBitBounded_mono (by omega)
      (isRatBitBounded_mul (isRatBitBounded_mul (isRatBitBounded_of_ratBitLen_le (hQ₂ i k))
        (isRatBitBounded_inv (isRatBitBounded_of_ratBitLen_le (hs₂ k))))
        (isRatBitBounded_of_ratBitLen_le (hQ₂ j k))))

private lemma isRatBitBounded_matMul_pow {n k L c₁ c₂ c_out : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : ∀ i j, IsRatBitBounded (c₁ * (n + 1) ^ k * L) (A i j))
    (hB : ∀ i j, IsRatBitBounded (c₂ * (n + 1) ^ k * L) (B i j))
    (hL : 1 ≤ L) (hc : c₁ + c₂ + 1 ≤ c_out) (i j : Fin n) :
    IsRatBitBounded (c_out * (n + 1) ^ (k + 1) * L) ((A * B) i j) := by
  have h1 : 1 ≤ (n + 1) ^ k * L := Nat.mul_pos (Nat.one_le_pow k (n + 1) (Nat.succ_pos n)) hL
  rw [Matrix.mul_apply]
  exact isRatBitBounded_mono ((Nat.mul_le_mul_left (n + 1) (by nlinarith :
    c₁ * (n + 1) ^ k * L + c₂ * (n + 1) ^ k * L + 1 ≤ c_out * (n + 1) ^ k * L)).trans_eq
    (by ring)) (isRatBitBounded_sum_fin fun m ↦ isRatBitBounded_mul (hA i m) (hB m j))

/-- Polynomial representation bit-length bound for `approxTransformedCov S₁ s₂ Q₂`. -/
theorem ratBitLen_approxTransformedCov_le {n L : ℕ} (S₁ : Matrix (Fin n) (Fin n) ℚ)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : ∀ i j, ratBitLen (S₁ i j) ≤ L) (hs₂ : ∀ i, ratBitLen (s₂ i) ≤ L)
    (hQ₂ : ∀ i j, ratBitLen (Q₂ i j) ≤ L) (i j : Fin n) :
    ratBitLen ((approxTransformedCov S₁ s₂ Q₂) i j) ≤ 24 * (n + 1) ^ 3 * L := by
  have hL : 2 ≤ L := (two_le_ratBitLen (s₂ i)).trans (hs₂ i)
  let W := approxWhiteningMatrix s₂ Q₂
  have hW1 : ∀ x y, IsRatBitBounded (4 * (n + 1) ^ 1 * L) (W x y) := by
    simpa using isRatBitBounded_approxWhiteningMatrix hL s₂ Q₂ hs₂ hQ₂
  have hW2t : ∀ x y, IsRatBitBounded (4 * (n + 1) ^ 2 * L) (Wᵀ x y) := fun x y ↦
    isRatBitBounded_mono (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4
      (by nlinarith : (n + 1) ^ 1 ≤ (n + 1) ^ 2))) (hW1 y x)
  have hS1' : ∀ x y, IsRatBitBounded (1 * (n + 1) ^ 1 * L) (S₁ x y) := fun x y ↦
    isRatBitBounded_mono (Nat.le_mul_of_pos_left L (by positivity))
      (isRatBitBounded_of_ratBitLen_le (hS₁ x y))
  have hWS := isRatBitBounded_matMul_pow hW1 hS1' (by omega) (by decide : 4 + 1 + 1 ≤ 6)
  have hlen := ratBitLen_le_of_isRatBitBounded
    (isRatBitBounded_matMul_pow hWS hW2t (by omega) (by decide : 6 + 4 + 1 ≤ 11) i j)
  have hcube : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
  rw [approxTransformedCov_def]; dsimp only [W] at hlen; ring_nf at hlen ⊢; nlinarith

/-- Polynomial representation bit-length bound for `approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁`. -/
theorem ratBitLen_approxDiagReduce_le {n L : ℕ} (μ₁ μ₂ s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ)
    (hμ₁ : ∀ i, ratBitLen (μ₁ i) ≤ L) (hμ₂ : ∀ i, ratBitLen (μ₂ i) ≤ L)
    (hs₂ : ∀ i, ratBitLen (s₂ i) ≤ L) (hQ₂ : ∀ i j, ratBitLen (Q₂ i j) ≤ L)
    (hs₁ : ∀ i, ratBitLen (s₁ i) ≤ L) (hQ₁ : ∀ i j, ratBitLen (Q₁ i j) ≤ L) :
    let out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
    (∀ i, ratBitLen (out.1 i) ≤ 24 * (n + 1) ^ 3 * L) ∧
      (∀ i j, ratBitLen (out.2 i j) ≤ 24 * (n + 1) ^ 3 * L) := by
  dsimp only; have hcube : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hL : 2 ≤ L := (two_le_ratBitLen (s₂ i)).trans (hs₂ i)
    have hW1 : ∀ x y, IsRatBitBounded (4 * (n + 1) ^ 1 * L) (approxWhiteningMatrix s₂ Q₂ x y) := by
      simpa using isRatBitBounded_approxWhiteningMatrix hL s₂ Q₂ hs₂ hQ₂
    have hQW := isRatBitBounded_matMul_pow (fun x y ↦ isRatBitBounded_mono
      (Nat.le_mul_of_pos_left L (by positivity)) (isRatBitBounded_of_ratBitLen_le (hQ₁ y x)))
      hW1 (by omega) (by decide : 1 + 4 + 1 ≤ 6)
    have hdiff (k : Fin n) : IsRatBitBounded (2 * L + 1) ((μ₁ - μ₂) k) := by
      obtain ⟨p, d, hd_pos, hp, hd, hq⟩ := isRatBitBounded_of_ratBitLen_le (hμ₂ k)
      rw [Pi.sub_apply, sub_eq_add_neg, show 2 * L + 1 = L + L + 1 by omega]
      exact isRatBitBounded_add (isRatBitBounded_of_ratBitLen_le (hμ₁ k))
        ⟨-p, d, hd_pos, by simpa using hp, hd, by rw [hq]; push_cast; ring⟩
    have hmono : (n + 1) * (6 * (n + 1) ^ 2 * L + (2 * L + 1) + 1) ≤ 11 * (n + 1) ^ 3 * L := by
      have hL2 : L ≤ (n + 1) ^ 2 * L := Nat.le_mul_of_pos_left L hsq
      have h1 : 1 ≤ (n + 1) ^ 2 * L := Nat.mul_pos hsq (by omega)
      nlinarith
    have hlen := ratBitLen_le_of_isRatBitBounded (isRatBitBounded_mono hmono
      (isRatBitBounded_sum_fin fun k ↦ isRatBitBounded_mul (hQW i k) (hdiff k)))
    rw [approxDiagReduce_def]
    change ratBitLen (∑ k, (Q₁ᵀ * approxWhiteningMatrix s₂ Q₂) i k * (μ₁ - μ₂) k) ≤ _
    change ratBitLen (∑ k, ((Matrix.of fun x y ↦ Q₁ y x) *
      approxWhiteningMatrix s₂ Q₂) i k * (μ₁ - μ₂) k) ≤ _ at hlen
    exact hlen.trans (by nlinarith)
  · have hL : 2 ≤ L := (two_le_ratBitLen (s₁ i)).trans (hs₁ i)
    rw [approxDiagReduce_def]; dsimp only; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, sq]
      have hlen := ratBitLen_le_of_isRatBitBounded (isRatBitBounded_mul
        (isRatBitBounded_of_ratBitLen_le (hs₁ i)) (isRatBitBounded_of_ratBitLen_le (hs₁ i)))
      nlinarith
    · rw [Matrix.diagonal_apply_ne _ hij, ratBitLen_zero]; nlinarith

end ApproxDiagReduction

/-! ### 3. Spectral Conditioning, Stage-Wise Perturbation Bounds, and Theorem B.1 (`thm:error`) -/

section ApproxDiagErrorProof

private lemma norm_transpose_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma norm_mul_three_le {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (norm_mul_le (X * Y) Z).trans (mul_le_mul_of_nonneg_right (norm_mul_le X Y) (norm_nonneg Z))

private lemma norm_conj_le_sq_mul {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ) :
    ‖U * M * Uᵀ‖ ≤ ‖U‖ ^ 2 * ‖M‖ :=
  (norm_mul_three_le U M Uᵀ).trans_eq (by rw [norm_transpose_real]; ring)

private lemma ofLp_toEuclideanLin_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by simp)

private lemma diag_inv_mul_diag_eq_one {n : ℕ} (f g : Fin n → ℝ) (hfg : ∀ i, f i * g i = 1) :
    Matrix.diagonal f * Matrix.diagonal g = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp [hfg i]
  · simp [hij]

private lemma inv_one_sub_div_three_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ / 3)⁻¹ ≤ Real.exp (δ / 2) := by
  have h1 : (1 - δ / 3)⁻¹ ≤ 1 + δ / 2 := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (δ / 2)])

private lemma probTVDist_multivariateGaussian_invertible_affine {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin n)) :
    probTVDist (multivariateGaussian (M.toEuclideanLin μ₁ + b) (M * S₁ * Mᵀ))
      (multivariateGaussian (M.toEuclideanLin μ₂ + b) (M * S₂ * Mᵀ)) =
      probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ M.toEuclideanLin x + b
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ M⁻¹.toEuclideanLin (y - b)
  have hf_m : Measurable f :=
    (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hg_m : Measurable g :=
    (M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)).measurable
  have hgf : g ∘ f = id := funext fun x ↦ by
    dsimp only [Function.comp_apply, f, g, id_eq]
    rw [add_sub_cancel_right, toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), toEuclideanLin_one_apply]
  rw [← multivariateGaussian_affine_map μ₁ hS₁ M b, ← multivariateGaussian_affine_map μ₂ hS₂ M b]
  have hPf : IsProbabilityMeasure ((multivariateGaussian μ₁ S₁).map f) :=
    ⟨by rw [Measure.map_apply hf_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQf : IsProbabilityMeasure ((multivariateGaussian μ₂ S₂).map f) :=
    ⟨by rw [Measure.map_apply hf_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine le_antisymm (probTVDist_map_le _ _ hf_m) ?_
  have hback := probTVDist_map_le ((multivariateGaussian μ₁ S₁).map f)
    ((multivariateGaussian μ₂ S₂).map f) hg_m
  rwa [Measure.map_map hg_m hf_m, Measure.map_map hg_m hf_m, hgf,
    Measure.map_id, Measure.map_id] at hback

private lemma isUnit_diagonal_inv {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    IsUnit (Matrix.diagonal fun i ↦ (s i)⁻¹) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hs i).ne')

private lemma isUnit_transpose_of_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) :
    IsUnit Qᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det Q).mp hQ

private lemma norm_diagonal_inv_sq_eq {n : ℕ} [NeZero n] {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    ‖Matrix.diagonal (fun i ↦ (s i)⁻¹)‖ ^ 2 =
      (minEigenvalue (Matrix.diagonal fun i ↦ (s i) ^ 2)
        (Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs i)))⁻¹ := by
  have hsq_inv : (fun i ↦ ((s i)⁻¹) ^ 2) = fun i ↦ ((s i) ^ 2)⁻¹ := by funext i; ring
  rw [norm_diagonal_sq_eq (fun i ↦ inv_pos.mpr (hs i)), hsq_inv,
    ← diagonal_inv_eq (fun i ↦ (sq_pos_of_pos (hs i)).ne'), norm_inv_eq_inv_minEigenvalue]

private lemma diagonal_inv_sq_mul_diagonal_sq {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal (fun i ↦ (s i) ^ 2) *
      Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
  simp only [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; field_simp [(hs i).ne']
  · simp [hij]

private lemma norm_whitening_sq_le {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hs : ∀ i, 0 < s i)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧ ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    ‖Q * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Qᵀ‖ ^ 2 ≤
      (1 + δ / 3) ^ 4 * (minEigenvalue (Matrix.diagonal fun i ↦ (s i) ^ 2)
        (Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs i)))⁻¹ :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_conj_le_sq_mul Q _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg Q) (norm_le_of_sv_bounds hδ0 hQ) 2)
      (norm_nonneg _))) 2).trans_eq (by rw [mul_pow, ← pow_mul, norm_diagonal_inv_sq_eq hs])

private lemma inv_det_sq_le_exp {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧ ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    (Q.det ^ 2)⁻¹ ≤ Real.exp ((n : ℝ) * δ) := by
  have h1 : (Q.det ^ 2)⁻¹ ≤ ((1 - δ / 3)⁻¹) ^ (2 * n) := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos (by linarith) _) (det_sq_ge_of_sv_bounds (by linarith) hQ)
  exact h1.trans <| (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
    (inv_one_sub_div_three_le_exp hδ0 hδ1) (2 * n)).trans_eq
    (by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring)

private lemma c_sqrt_le_of_sq_le {c x r : ℝ} (hr : 0 ≤ r) (hsq : c ^ 2 * x ≤ r ^ 2) :
    c * Real.sqrt x ≤ r := by
  by_cases hx : 0 ≤ x
  · nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx), mul_zero]; exact hr

private lemma whitened_self_trace_sub_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_κ : δ * condNumber A hA ≤ 1 / 10)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let W := Q * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Qᵀ
    (W * A * Wᵀ).trace - (n : ℝ) ≤ 9 * (n : ℝ) * δ * condNumber A hA := by
  dsimp only; obtain ⟨hs_pos, hQ_sv, hres⟩ := isApproxDiag_iff A δ s Q |>.mp happrox
  have hκA_ge : 1 ≤ condNumber A hA := one_le_condNumber A hA
  have hδ_le : δ ≤ 1 / 10 := by nlinarith
  let D := Matrix.diagonal s; let Dinv := Matrix.diagonal (fun i ↦ (s i)⁻¹)
  let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2); let W := Q * Dinv * Qᵀ; let B := Q * Λ * Qᵀ
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs_pos i)
  obtain ⟨hcondΛ_le, hminΛ_inv0⟩ := condNumber_diag_le_two_mul hA hδ_pos hδ_κ happrox
  have hDinv_sq : ‖Dinv‖ ^ 2 = (minEigenvalue Λ hΛ)⁻¹ := norm_diagonal_inv_sq_eq hs_pos
  have hDDinv_norm : ‖D‖ * ‖Dinv‖ ≤ 2 * condNumber A hA := by
    have hsq : (‖D‖ * ‖Dinv‖) ^ 2 = condNumber Λ hΛ := by
      rw [mul_pow, norm_diagonal_sq_eq hs_pos, ← maxEigenvalue_eq_norm, hDinv_sq,
        condNumber_def, div_eq_mul_inv]
    exact (by nlinarith [one_le_condNumber Λ hΛ, norm_nonneg D, norm_nonneg Dinv] :
      ‖D‖ * ‖Dinv‖ ≤ condNumber Λ hΛ).trans hcondΛ_le
  have hnorm_err : ‖W * (A - B) * Wᵀ‖ ≤ 3 * δ * condNumber A hA := by
    have hA_min_pos : 0 < minEigenvalue A hA := minEigenvalue_pos A hA
    have hnormA : ‖A‖ = condNumber A hA * minEigenvalue A hA := by
      rw [← maxEigenvalue_eq_norm A hA, condNumber_def, div_mul_cancel₀ _ hA_min_pos.ne']
    have hW_le : ‖W‖ ^ 2 ≤ (31 / 30 : ℝ) ^ 4 * (2 / minEigenvalue A hA) :=
      ((norm_whitening_sq_le hδ_pos.le hs_pos hQ_sv).trans_eq (by rw [hDinv_sq])).trans <|
        mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 4)
          (hDinv_sq.trans_le hminΛ_inv0) (sq_nonneg _) (by positivity)
    have hprod : ‖W‖ ^ 2 * ‖A - B‖ ≤ 2 * (31 / 30 : ℝ) ^ 4 * δ * condNumber A hA := by
      refine (mul_le_mul hW_le hres (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hnormA]; field_simp [hA_min_pos.ne']
    have hδκ_pos : 0 < δ * condNumber A hA := mul_pos hδ_pos (condNumber_pos A hA)
    exact (norm_conj_le_sq_mul W _).trans (by linarith)
  have htr_err : |(W * (A - B) * Wᵀ).trace| ≤ 3 * (n : ℝ) * δ * condNumber A hA :=
    (abs_trace_le_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left hnorm_err (Nat.cast_nonneg n)).trans_eq (by ring))
  let R := Qᵀ * Q - 1; let U := Dinv * R * D; let V := D * R * Dinv
  have hnormR : ‖R‖ ≤ δ := norm_transpose_mul_self_sub_one_le hδ_pos (by linarith) hQ_sv
  have hnormU : ‖U‖ ≤ 2 * δ * condNumber A hA := ((norm_mul_three_le Dinv R D).trans_eq
    (by ring)).trans ((mul_le_mul hnormR hDDinv_norm (by positivity) hδ_pos.le).trans_eq (by ring))
  have hnormV : ‖V‖ ≤ 2 * δ * condNumber A hA := ((norm_mul_three_le D R Dinv).trans_eq
    (by ring)).trans ((mul_le_mul hnormR hDDinv_norm (by positivity) hδ_pos.le).trans_eq (by ring))
  have hWBW_eq : (W * B * Wᵀ).trace = ((1 + R) * (1 + U) * (1 + V)).trace := by
    have hΛ_eq : Λ = D * D := by rw [Matrix.diagonal_mul_diagonal]; simp [Λ, sq]
    have hd_t : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
    have hWt : Wᵀ = Q * Dinv * Qᵀ := by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hd_t, Matrix.mul_assoc]
    have hmid1 : Dinv * (1 + R) * D = 1 + U := by
      rw [mul_add, mul_one, add_mul,
        diag_inv_mul_diag_eq_one _ _ fun i ↦ inv_mul_cancel₀ (hs_pos i).ne']
    have hmid2 : D * (1 + R) * Dinv = 1 + V := by
      rw [mul_add, mul_one, add_mul,
        diag_inv_mul_diag_eq_one _ _ fun i ↦ mul_inv_cancel₀ (hs_pos i).ne']
    rw [show W * B * Wᵀ = Q * ((Dinv * (Qᵀ * Q) * D) * (D * (Qᵀ * Q) * Dinv)) * Qᵀ by
      rw [hWt]; simp only [W, B, hΛ_eq, Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc Qᵀ Q, show Qᵀ * Q = 1 + R by simp [R],
      hmid1, hmid2, Matrix.mul_assoc]
  have hnorm_tot : ‖(1 + R) * (1 + U) * (1 + V) - 1‖ ≤ 6 * δ * condNumber A hA := by
    have h3 : ‖R + U + V + R * U + R * V + U * V + R * U * V‖ ≤
        ‖R‖ + ‖U‖ + ‖V‖ + ‖R‖ * ‖U‖ + ‖R‖ * ‖V‖ + ‖U‖ * ‖V‖ + ‖R‖ * ‖U‖ * ‖V‖ := by
      have hsub : ‖R + U + V + R * U + R * V + U * V‖ ≤
          ‖R‖ + ‖U‖ + ‖V‖ + ‖R‖ * ‖U‖ + ‖R‖ * ‖V‖ + ‖U‖ * ‖V‖ := by
        linarith [norm_add_le R U, norm_add_le (R + U) V, norm_add_le (R + U + V) (R * U),
          norm_add_le (R + U + V + R * U) (R * V),
          norm_add_le (R + U + V + R * U + R * V) (U * V),
          norm_mul_le R U, norm_mul_le R V, norm_mul_le U V]
      linarith [norm_add_le (R + U + V + R * U + R * V + U * V) (R * U * V),
        norm_mul_three_le R U V]
    have hR_le : ‖R‖ ≤ 1 / 10 := hnormR.trans hδ_le
    have hU_le : ‖U‖ ≤ 1 / 5 := hnormU.trans (by linarith)
    have hru : ‖R‖ * ‖U‖ ≤ (1 / 5) * δ * condNumber A hA :=
      (mul_le_mul hR_le hnormU (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hrv : ‖R‖ * ‖V‖ ≤ (1 / 5) * δ * condNumber A hA :=
      (mul_le_mul hR_le hnormV (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have huv : ‖U‖ * ‖V‖ ≤ (2 / 5) * δ * condNumber A hA :=
      (mul_le_mul hU_le hnormV (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hruv : ‖R‖ * ‖U‖ * ‖V‖ ≤ (1 / 25) * δ * condNumber A hA := by
      rw [mul_assoc]; exact (mul_le_mul hR_le huv (by positivity) (by norm_num)).trans_eq (by ring)
    have hRκ : ‖R‖ ≤ δ * condNumber A hA := hnormR.trans (le_mul_of_one_le_right hδ_pos.le hκA_ge)
    have hδκ_pos : 0 < δ * condNumber A hA := mul_pos hδ_pos (condNumber_pos A hA)
    rw [show (1 + R) * (1 + U) * (1 + V) - 1 = R + U + V + R * U + R * V + U * V + R * U * V by
      simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_assoc]; abel]
    linarith
  have hWBW_tr : (W * B * Wᵀ).trace - (n : ℝ) ≤ 6 * (n : ℝ) * δ * condNumber A hA := by
    rw [hWBW_eq, show ((1 + R) * (1 + U) * (1 + V)).trace - (n : ℝ) =
        ((1 + R) * (1 + U) * (1 + V) - 1).trace by simp [Matrix.trace_sub]]
    exact (le_abs_self _).trans ((abs_trace_le_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left hnorm_tot (Nat.cast_nonneg n)).trans_eq (by ring)))
  rw [show W * A * Wᵀ = W * B * Wᵀ + W * (A - B) * Wᵀ by
    simp only [← mul_add, ← add_mul, add_sub_cancel], Matrix.trace_add]
  linarith [(abs_le.mp htr_err).2]

/-- **Stage-1 whitening perturbation bound (`eq:34`–`eq-t2`)**: if `(s, Q)` is a `δ`-approximate
diagonalization of positive-definite `A` with `0 < δ` and `δ * condNumber A hA ≤ 1 / 10`, then
`W = Q * diag(s⁻¹) * Qᵀ` is invertible, `W * A * Wᵀ` is positive definite, and
`probTVDist (N(0, W * A * Wᵀ)) (N(0, I_n)) ≤ (1 / 2) * √(13 * n * δ * condNumber A hA)`. -/
theorem probTVDist_whitened_self_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_κ : δ * condNumber A hA ≤ 1 / 10)
    {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (happrox : IsApproxDiag A δ s Q) :
    let W := Q * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Qᵀ
    IsUnit W ∧ (W * A * Wᵀ).PosDef ∧
      probTVDist (multivariateGaussian 0 (W * A * Wᵀ)) (multivariateGaussian 0 1) ≤
        (1 / 2 : ℝ) * Real.sqrt (13 * (n : ℝ) * δ * condNumber A hA) := by
  dsimp only; obtain ⟨hs_pos, hQ_sv, hres⟩ := isApproxDiag_iff A δ s Q |>.mp happrox
  have hκA_ge : 1 ≤ condNumber A hA := one_le_condNumber A hA
  have hδ_le : δ ≤ 1 / 10 := by nlinarith
  obtain ⟨hunitQ, _⟩ := isUnit_and_norm_inv_le_of_sv_bounds (by linarith) hQ_sv
  let Dinv := Matrix.diagonal (fun i ↦ (s i)⁻¹)
  let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2); let W := Q * Dinv * Qᵀ; let B := Q * Λ * Qᵀ
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs_pos i)
  have hunitW : IsUnit W :=
    (hunitQ.mul (isUnit_diagonal_inv hs_pos)).mul (isUnit_transpose_of_isUnit hunitQ)
  have hM_pd : (W * A * Wᵀ).PosDef := posDef_conj_of_isUnit hunitW hA
  refine ⟨hunitW, hM_pd, ?_⟩; change ‖A - B‖ ≤ δ * ‖A‖ at hres
  have hB_pd : B.PosDef := posDef_conj_of_isUnit hunitQ hΛ
  have hWAW_tr := whitened_self_trace_sub_le hA hδ_pos hδ_κ happrox
  have hlog_det : -Real.log (W * A * Wᵀ).det ≤ 4 * (n : ℝ) * δ * condNumber A hA := by
    have hQ2_ge := det_sq_ge_of_sv_bounds (by linarith) hQ_sv
    have hQ_ne : Q.det ≠ 0 := fun h ↦ by
      have hp := lt_of_lt_of_le (pow_pos (by linarith : 0 < 1 - δ / 3) (2 * n)) hQ2_ge
      simp [h] at hp
    have hDinv_Λ : Dinv.det ^ 2 * Λ.det = 1 := by
      have h1 := congrArg Matrix.det (diagonal_inv_sq_mul_diagonal_sq hs_pos)
      simp only [Matrix.det_mul, Matrix.det_one] at h1
      change Dinv.det * Λ.det * Dinv.det = 1 at h1; linarith
    have hDdet : Dinv.det ≠ 0 := fun h0 ↦ by rw [h0] at hDinv_Λ; norm_num at hDinv_Λ
    have hinv_eq : ((W * A * Wᵀ).det)⁻¹ = ((Q.det ^ 2) ^ 3)⁻¹ * (B.det / A.det) := by
      have hW_det : (W * A * Wᵀ).det = Q.det ^ 4 * Dinv.det ^ 2 * A.det := by
        simp only [W, Matrix.det_mul, Matrix.det_transpose]; ring
      have hB_det : B.det = Q.det ^ 2 * Λ.det := by
        simp only [B, Matrix.det_mul, Matrix.det_transpose]; ring
      rw [hW_det, hB_det]; field_simp [hQ_ne, hA.det_pos.ne', hDdet]; linear_combination -hDinv_Λ
    have hQ6_le : ((Q.det ^ 2) ^ 3)⁻¹ ≤ Real.exp (3 * (n : ℝ) * δ * condNumber A hA) := by
      rw [← inv_pow]
      refine (pow_le_pow_left₀ (by positivity) (inv_det_sq_le_exp hδ_pos.le (by linarith) hQ_sv)
        3).trans ?_
      rw [← Real.exp_nat_mul]; push_cast
      refine Real.exp_le_exp.mpr ((le_mul_of_one_le_right ?_ hκA_ge).trans_eq' (by ring))
      positivity
    have h1exp : 1 + δ * condNumber A hA ≤ Real.exp (δ * condNumber A hA) := by
      linarith [Real.add_one_le_exp (δ * condNumber A hA)]
    have hBA_le : B.det / A.det ≤ Real.exp ((n : ℝ) * δ * condNumber A hA) :=
      ((div_le_iff₀ hA.det_pos).mpr
        (det_le_pow_mul_det_of_norm_sub_le hA hB_pd hδ_pos.le hres)).trans
        ((pow_le_pow_left₀ (by positivity) h1exp n).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring))
    rw [← Real.log_inv, Real.log_le_iff_le_exp (inv_pos.mpr hM_pd.det_pos), hinv_eq]
    exact (mul_le_mul hQ6_le hBA_le (div_nonneg hB_pd.det_pos.le hA.det_pos.le)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  exact (probTVDist_multivariateGaussian_std_le_kl_bound hM_pd).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))

/-- **Condition-number bound on the whitened covariance (`ms.tex`, lines 1635–1652)**: if
`condNumber S₁ ≤ κ`, `condNumber S₂ ≤ κ`, `0 < δ`, `δ * κ ≤ 1 / 10`, and `(s₂, Q₂)` is a
`δ`-approximate diagonalization of `S₂`, then `W * S₁ * Wᵀ` (`W = Q₂ * diag(s₂⁻¹) * Q₂ᵀ`) is
positive definite with `condNumber ≤ 4 * κ ^ 2`. -/
theorem approxTransformedCov_condNumber_le {n : ℕ} [NeZero n]
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hκ₁ : condNumber S₁ hS₁ ≤ κ) (hκ₂ : condNumber S₂ hS₂ ≤ κ)
    (hδ_κ : δ * κ ≤ 1 / 10) {s₂ : Fin n → ℝ} {Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (happrox₂ : IsApproxDiag S₂ δ s₂ Q₂) :
    let W := Q₂ * Matrix.diagonal (fun i ↦ (s₂ i)⁻¹) * Q₂ᵀ
    ∃ hS1_bar : (W * S₁ * Wᵀ).PosDef, condNumber (W * S₁ * Wᵀ) hS1_bar ≤ 4 * κ ^ 2 := by
  dsimp only; obtain ⟨hs₂_pos, hQ₂_sv, _⟩ := isApproxDiag_iff S₂ δ s₂ Q₂ |>.mp happrox₂
  have hκ_ge : 1 ≤ κ := (one_le_condNumber S₁ hS₁).trans hκ₁
  have hδ_le : δ ≤ 1 / 10 := by nlinarith
  have hδ_κ₂ : δ * condNumber S₂ hS₂ ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left hκ₂ hδ_pos.le).trans hδ_κ
  obtain ⟨hunitQ₂, hQ₂_inv_le⟩ := isUnit_and_norm_inv_le_of_sv_bounds (by linarith) hQ₂_sv
  let D₂ := Matrix.diagonal s₂; let Dinv₂ := Matrix.diagonal (fun i ↦ (s₂ i)⁻¹)
  let Λ₂ := Matrix.diagonal (fun i ↦ (s₂ i) ^ 2); let W := Q₂ * Dinv₂ * Q₂ᵀ
  have hΛ₂ : Λ₂.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs₂_pos i)
  have hS1_bar : (W * S₁ * Wᵀ).PosDef := posDef_conj_of_isUnit
    ((hunitQ₂.mul (isUnit_diagonal_inv hs₂_pos)).mul (isUnit_transpose_of_isUnit hunitQ₂)) hS₁
  refine ⟨hS1_bar, ?_⟩
  have hmax_le : maxEigenvalue (W * S₁ * Wᵀ) hS1_bar ≤
      (1 + δ / 3) ^ 4 * (minEigenvalue Λ₂ hΛ₂)⁻¹ * maxEigenvalue S₁ hS₁ := by
    rw [maxEigenvalue_eq_norm, maxEigenvalue_eq_norm]
    exact (norm_conj_le_sq_mul W S₁).trans
      (mul_le_mul_of_nonneg_right (norm_whitening_sq_le hδ_pos.le hs₂_pos hQ₂_sv) (norm_nonneg S₁))
  let Winv := (Q₂⁻¹)ᵀ * D₂ * Q₂⁻¹
  have hdetQ₂ : IsUnit Q₂.det := (Matrix.isUnit_iff_isUnit_det Q₂).mp hunitQ₂
  have hW_Winv : W * Winv = 1 := by
    have hQt_inv : Q₂ᵀ * (Q₂⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q₂ hdetQ₂, Matrix.transpose_one]
    calc (Q₂ * Dinv₂ * Q₂ᵀ) * ((Q₂⁻¹)ᵀ * D₂ * Q₂⁻¹)
        = Q₂ * (Dinv₂ * (Q₂ᵀ * (Q₂⁻¹)ᵀ) * D₂) * Q₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQt_inv, mul_one, diag_inv_mul_diag_eq_one _ _ fun i ↦ inv_mul_cancel₀
          (hs₂_pos i).ne', mul_one, Matrix.mul_nonsing_inv Q₂ hdetQ₂]
  have hS1_inv_eq : (W * S₁ * Wᵀ)⁻¹ = Winv * S₁⁻¹ * Winv := Matrix.inv_eq_right_inv <| by
    have hWt : Wᵀ = W := by
      have hd_t : Dinv₂ᵀ = Dinv₂ := Matrix.diagonal_transpose _
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hd_t, Matrix.mul_assoc]
    calc (W * S₁ * Wᵀ) * (Winv * S₁⁻¹ * Winv)
        = W * (S₁ * (W * Winv) * S₁⁻¹) * Winv := by rw [hWt]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_Winv, mul_one, Matrix.mul_nonsing_inv S₁
          (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'), mul_one, hW_Winv]
  have hWinv_norm_sq : ‖Winv‖ ^ 2 ≤ ((1 - δ / 3)⁻¹) ^ 4 * maxEigenvalue Λ₂ hΛ₂ := by
    have hconj := norm_conj_le_sq_mul (Q₂⁻¹)ᵀ D₂
    rw [Matrix.transpose_transpose, norm_transpose_real] at hconj
    exact (pow_le_pow_left₀ (norm_nonneg Winv) (hconj.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hQ₂_inv_le 2) (norm_nonneg _))) 2).trans_eq
      (by rw [mul_pow, maxEigenvalue_eq_norm, norm_diagonal_sq_eq hs₂_pos]; ring)
  have hmin_inv_le : (minEigenvalue (W * S₁ * Wᵀ) hS1_bar)⁻¹ ≤
      ((1 - δ / 3)⁻¹) ^ 4 * maxEigenvalue Λ₂ hΛ₂ * (minEigenvalue S₁ hS₁)⁻¹ := by
    rw [← norm_inv_eq_inv_minEigenvalue, hS1_inv_eq, ← norm_inv_eq_inv_minEigenvalue]
    exact ((norm_mul_three_le Winv S₁⁻¹ Winv).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hWinv_norm_sq (norm_nonneg _))
  obtain ⟨hcondΛ₂, _⟩ := condNumber_diag_le_two_mul hS₂ hδ_pos hδ_κ₂ happrox₂
  have hratio_le : (1 + δ / 3) * (1 - δ / 3)⁻¹ ≤ 31 / 29 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hratio4 : ((1 + δ / 3) * (1 - δ / 3)⁻¹) ^ 4 ≤ 2 :=
    (pow_le_pow_left₀ (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))) hratio_le 4).trans
      (by norm_num)
  rw [condNumber_def, div_eq_mul_inv]
  have hprod := mul_le_mul hmax_le hmin_inv_le (inv_nonneg.mpr (minEigenvalue_pos _ _).le)
    (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (minEigenvalue_pos _ _).le))
      (maxEigenvalue_pos S₁ hS₁).le)
  have heq : ((1 + δ / 3) ^ 4 * (minEigenvalue Λ₂ hΛ₂)⁻¹ * maxEigenvalue S₁ hS₁) *
      (((1 - δ / 3)⁻¹) ^ 4 * maxEigenvalue Λ₂ hΛ₂ * (minEigenvalue S₁ hS₁)⁻¹) =
      ((1 + δ / 3) * (1 - δ / 3)⁻¹) ^ 4 * condNumber Λ₂ hΛ₂ * condNumber S₁ hS₁ := by
    rw [condNumber_def, condNumber_def]; ring
  have hbound : ((1 + δ / 3) * (1 - δ / 3)⁻¹) ^ 4 * condNumber Λ₂ hΛ₂ * condNumber S₁ hS₁ ≤
      2 * (2 * κ) * κ := mul_le_mul (mul_le_mul hratio4 (hcondΛ₂.trans (by linarith))
    (condNumber_pos Λ₂ hΛ₂).le (by norm_num)) hκ₁ (condNumber_pos S₁ hS₁).le (by positivity)
  linarith [hprod, heq, hbound]

/-- **Standard-normal near-orthogonal perturbation bound (`eq:32`)**: if `0 < δ ≤ 1` and every
singular value of `Q` lies in `[1 - δ / 3, 1 + δ / 3]`, then `Qᵀ * Q` is positive definite and
`probTVDist (N(0, Qᵀ * Q)) (N(0, I_n)) ≤ √(n * δ)`. -/
theorem probTVDist_transpose_mul_self_std_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hQ : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 - δ / 3) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ ∧ ‖Q.toEuclideanLin v‖ ≤ (1 + δ / 3) * ‖v‖) :
    (Qᵀ * Q).PosDef ∧
      probTVDist (multivariateGaussian 0 (Qᵀ * Q)) (multivariateGaussian 0 1) ≤
        Real.sqrt ((n : ℝ) * δ) := by
  have hQQ := posDef_transpose_mul_self_of_sv_bounds (by linarith) hQ
  refine ⟨hQQ, ?_⟩
  have htr : (Qᵀ * Q).trace - (n : ℝ) ≤ (n : ℝ) * δ := by
    rw [show (Qᵀ * Q).trace - (n : ℝ) = (Qᵀ * Q - 1).trace by simp [Matrix.trace_sub]]
    exact (le_abs_self _).trans ((abs_trace_le_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left (norm_transpose_mul_self_sub_one_le hδ_pos (by linarith) hQ)
        (Nat.cast_nonneg n)).trans_eq (by ring)))
  have hlog : -Real.log (Qᵀ * Q).det ≤ (n : ℝ) * δ := by
    rw [← Real.log_inv, Real.log_le_iff_le_exp (inv_pos.mpr hQQ.det_pos),
      show (Qᵀ * Q).det = Q.det ^ 2 by rw [Matrix.det_mul, Matrix.det_transpose, sq]]
    exact inv_det_sq_le_exp hδ_pos.le hδ_le hQ
  have hkl : (Qᵀ * Q).trace - (n : ℝ) - Real.log (Qᵀ * Q).det ≤ 2 * ((n : ℝ) * δ) := by linarith
  refine ((probTVDist_multivariateGaussian_std_le_kl_bound hQQ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkl) (by norm_num))).trans
    (c_sqrt_le_of_sq_le (Real.sqrt_nonneg _) ?_)
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le)]
  ring_nf; linarith [mul_nonneg (Nat.cast_nonneg n) hδ_pos.le]

/-- **Stage-2 diagonal replacement bound (`eq:29`–`eq-t4`)**: if `(s, Q)` is a `δ`-approximate
diagonalization of positive-definite `A` with `0 < δ` and `δ * condNumber A hA ≤ 1 / 10`, then
`Qᵀ` is invertible, `Qᵀ * A * Q` is positive definite, and
`probTVDist (N(μ, Qᵀ * A * Q)) (N(μ, diag(s^2))) ≤ 3 * √(n * δ * condNumber A hA)`. -/
theorem probTVDist_approxDiag_stage2_le {n : ℕ} [NeZero n] (μ : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_κ : δ * condNumber A hA ≤ 1 / 10) {s : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (happrox : IsApproxDiag A δ s Q) :
    let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
    IsUnit Qᵀ ∧ (Qᵀ * A * Q).PosDef ∧
      probTVDist (multivariateGaussian μ (Qᵀ * A * Q)) (multivariateGaussian μ Λ) ≤
        3 * Real.sqrt ((n : ℝ) * δ * condNumber A hA) := by
  dsimp only; obtain ⟨hs_pos, hQ_sv, _⟩ := isApproxDiag_iff A δ s Q |>.mp happrox
  have hκA_ge : 1 ≤ condNumber A hA := one_le_condNumber A hA
  have hδ_le : δ ≤ 1 / 10 := by nlinarith
  obtain ⟨hunitQ, _⟩ := isUnit_and_norm_inv_le_of_sv_bounds (by linarith) hQ_sv
  have hunitQt : IsUnit Qᵀ := isUnit_transpose_of_isUnit hunitQ
  have hQAQ : (Qᵀ * A * Q).PosDef := by
    simpa [Matrix.transpose_transpose] using posDef_conj_of_isUnit hunitQt hA
  refine ⟨hunitQt, hQAQ, ?_⟩
  let Dinv := Matrix.diagonal (fun i ↦ (s i)⁻¹); let Λ := Matrix.diagonal (fun i ↦ (s i) ^ 2)
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs_pos i)
  have hd_t : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
  have haff := probTVDist_multivariateGaussian_invertible_affine μ μ hQAQ.posSemidef hΛ.posSemidef
    (hunitQ.mul (isUnit_diagonal_inv hs_pos)) (-(Q * Dinv).toEuclideanLin μ)
  have hM_QAQ : (Q * Dinv) * (Qᵀ * A * Q) * (Q * Dinv)ᵀ =
      (Q * Dinv * Qᵀ) * A * (Q * Dinv * Qᵀ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hd_t, Matrix.mul_assoc]
  have hM_Λ : (Q * Dinv) * Λ * (Q * Dinv)ᵀ = (Qᵀ)ᵀ * Qᵀ := by
    calc (Q * Dinv) * Λ * (Q * Dinv)ᵀ = Q * (Dinv * Λ * Dinv) * Qᵀ := by
          simp only [Matrix.transpose_mul, hd_t, Matrix.mul_assoc]
      _ = (Qᵀ)ᵀ * Qᵀ := by
          rw [diagonal_inv_sq_mul_diagonal_sq hs_pos, mul_one, Matrix.transpose_transpose]
  rw [add_neg_cancel] at haff; rw [← haff, hM_QAQ, hM_Λ]
  obtain ⟨_, _, h1⟩ := probTVDist_whitened_self_le hA hδ_pos hδ_κ happrox
  obtain ⟨_, h2⟩ := probTVDist_transpose_mul_self_std_le hδ_pos (by linarith)
    (sv_bounds_transpose hδ_pos.le (by linarith) hQ_sv)
  have htri := probTVDist_triangle (multivariateGaussian 0 ((Q * Dinv * Qᵀ) * A * (Q * Dinv * Qᵀ)ᵀ))
    (multivariateGaussian 0 1) (multivariateGaussian 0 ((Qᵀ)ᵀ * Qᵀ))
  rw [probTVDist_comm (multivariateGaussian 0 1)] at htri
  have hnn : 0 ≤ (n : ℝ) * δ * condNumber A hA :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) (condNumber_pos A hA).le
  have h16 : (1 / 2 : ℝ) * Real.sqrt (13 * (n : ℝ) * δ * condNumber A hA) ≤
      2 * Real.sqrt ((n : ℝ) * δ * condNumber A hA) :=
    c_sqrt_le_of_sq_le (by positivity) <| by rw [mul_pow, Real.sq_sqrt hnn]; nlinarith
  have h2_le := Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) hκA_ge)
  linarith [htri, h1, h2, h16, h2_le]

/-- **Theorem B.1 (`thm:error`, reduction to diagonal product Gaussians via two approximate
diagonalizations)**: Given `ε > 0`, rational Gaussian parameters `(μ₁, S₁)` and `(μ₂, S₂)` with
positive-definite `S₁, S₂`, a lower bound `0 < Δ ≤ D` on `D = probTVDist (N(μ₁, S₁)) (N(μ₂, S₂))`,
and an upper bound `κ` on `condNumber S₁` and `condNumber S₂`, if `(s₂, Q₂)` is a `δ`-approximate
diagonalization of `S₂` and `(s₁, Q₁)` is a `δ`-approximate diagonalization of
`approxTransformedCov S₁ s₂ Q₂` at polynomial precision `δ = approxDiagDelta n ε Δ κ`, then
`out = approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁` produces a diagonal positive-definite covariance matrix
satisfying `|D - probTVDist (N(out.1, out.2)) (N(0, I_n))| ≤ (ε / 100) * D`. -/
theorem approxDiagReduce_error_bound {n : ℕ} [NeZero n] {ε Δ κ : ℝ} (hε : 0 < ε)
    (μ₁ μ₂ : Fin n → ℚ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hΔ_pos : 0 < Δ)
    (hΔ_le : Δ ≤ probTVDist
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ))))
    (hκ₁ : condNumber (S₁.map (Rat.cast : ℚ → ℝ)) hS₁ ≤ κ)
    (hκ₂ : condNumber (S₂.map (Rat.cast : ℚ → ℝ)) hS₂ ≤ κ)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (happrox₂ : IsApproxDiag (S₂.map (Rat.cast : ℚ → ℝ)) (approxDiagDelta n ε Δ κ)
      (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)))
    (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ)
    (happrox₁ : IsApproxDiag
      ((approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ)) (approxDiagDelta n ε Δ κ)
      (fun i ↦ (s₁ i : ℝ)) (Q₁.map (Rat.cast : ℚ → ℝ))) :
    let out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
    let μ_out : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (out.1 i : ℝ))
    let S_out : Matrix (Fin n) (Fin n) ℝ := out.2.map (Rat.cast : ℚ → ℝ)
    let D := probTVDist
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ)))
    0 < approxDiagDelta n ε Δ κ ∧
      ((approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ)).PosDef ∧
      out.2.IsDiag ∧ S_out.IsDiag ∧ S_out.PosDef ∧
      |D - probTVDist (multivariateGaussian μ_out S_out) (multivariateGaussian 0 1)| ≤
        (ε / 100) * D := by
  dsimp only
  let μ₁R : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))
  let μ₂R : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))
  let S₁R := S₁.map (Rat.cast : ℚ → ℝ); let S₂R := S₂.map (Rat.cast : ℚ → ℝ)
  let δ := approxDiagDelta n ε Δ κ
  let D := probTVDist (multivariateGaussian μ₁R S₁R) (multivariateGaussian μ₂R S₂R)
  have hκ_ge1 : 1 ≤ κ := (one_le_condNumber S₁R hS₁).trans hκ₁
  have hδ_pos : 0 < δ := approxDiagDelta_pos hε hΔ_pos (zero_lt_one.trans_le hκ_ge1)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hnδκ2_eq : (n : ℝ) * δ * κ ^ 2 = (min ε 1 * Δ) ^ 2 / 10000000 := by
    dsimp only [δ]; rw [approxDiagDelta_def]
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : κ ≠ 0)]
  have hnδκ2_le : (n : ℝ) * δ * κ ^ 2 ≤ 1 / 10000000 := by
    rw [hnδκ2_eq, div_le_div_iff_of_pos_right (by norm_num)]
    have hprod_le1 : min ε 1 * Δ ≤ 1 := (mul_le_of_le_one_left hΔ_pos.le
      (min_le_right ε 1)).trans (hΔ_le.trans (probTVDist_le_one _ _))
    nlinarith [mul_pos (lt_min hε zero_lt_one) hΔ_pos]
  have hδκ_le : δ * κ ≤ 1 / 10000000 :=
    ((mul_le_mul_of_nonneg_left (by nlinarith : κ ≤ κ ^ 2) hδ_pos.le).trans
      (le_mul_of_one_le_left (by positivity) hn_ge1)).trans (by linarith [hnδκ2_le])
  have hsix_sqrt : 6 * Real.sqrt ((n : ℝ) * δ * κ ^ 2) ≤ (ε / 300) * D := by
    have h1 : 6 * Real.sqrt ((n : ℝ) * δ * κ ^ 2) ≤ (min ε 1 * Δ) / 300 :=
      c_sqrt_le_of_sq_le (by positivity) <| by
        have hmin_nn : 0 ≤ min ε 1 * Δ := by positivity
        rw [hnδκ2_eq]; nlinarith [sq_nonneg (min ε 1 * Δ)]
    have h2 : min ε 1 * Δ ≤ ε * D := mul_le_mul (min_le_left ε 1) hΔ_le hΔ_pos.le hε.le
    linarith
  let W := Q₂.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ ((s₂ i : ℝ))⁻¹) *
    (Q₂.map (Rat.cast : ℚ → ℝ))ᵀ
  have hW_cast : W = (approxWhiteningMatrix s₂ Q₂).map (Rat.cast : ℚ → ℝ) :=
    cast_approxWhiteningMatrix s₂ Q₂
  have hS1bar_eq : (approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ) = W * S₁R * Wᵀ := by
    have hWt_cast : (approxWhiteningMatrix s₂ Q₂)ᵀ.map (Rat.cast : ℚ → ℝ) = Wᵀ := by
      rw [hW_cast]; ext i j; rfl
    rw [approxTransformedCov_def, map_mul_ratCast, map_mul_ratCast, ← hW_cast, hWt_cast]
  obtain ⟨hunitW, _, htv_stage1⟩ := probTVDist_whitened_self_le hS₂ hδ_pos
    ((mul_le_mul_of_nonneg_left hκ₂ hδ_pos.le).trans (hδκ_le.trans (by norm_num))) happrox₂
  obtain ⟨hS1_bar, hcond_bar⟩ := approxTransformedCov_condNumber_le hS₁ hS₂ hδ_pos hκ₁ hκ₂
    (hδκ_le.trans (by norm_num)) happrox₂
  let out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
  let μ_out : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (out.1 i : ℝ))
  let S_out : Matrix (Fin n) (Fin n) ℝ := out.2.map (Rat.cast : ℚ → ℝ)
  have hS_eq : out.2.map (Rat.cast : ℚ → ℝ) = Matrix.diagonal (fun i ↦ (s₁ i : ℝ) ^ 2) := by
    ext i j; dsimp only [out, approxDiagReduce]; by_cases hij : i = j <;> simp [hij]
  refine ⟨hδ_pos, hS1bar_eq ▸ hS1_bar, Matrix.isDiag_diagonal _, hS_eq ▸ Matrix.isDiag_diagonal _,
    hS_eq ▸ Matrix.PosDef.diagonal (fun i ↦ sq_pos_of_pos (happrox₁.s_pos i)), ?_⟩
  have hδ_bar : δ * condNumber (W * S₁R * Wᵀ) hS1_bar ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left hcond_bar hδ_pos.le).trans (by nlinarith)
  obtain ⟨hunitQ₁t, _, htv_stage2⟩ := probTVDist_approxDiag_stage2_le μ_out hS1_bar hδ_pos hδ_bar
    (hS1bar_eq ▸ happrox₁)
  obtain ⟨_, htv_orth⟩ := probTVDist_transpose_mul_self_std_le hδ_pos
    (by nlinarith : δ ≤ 1) (isApproxDiag_iff _ _ _ _ |>.mp happrox₁).2.1
  let μ_bar := W.toEuclideanLin (μ₁R - μ₂R); let Q₁R := Q₁.map (Rat.cast : ℚ → ℝ)
  have hμ_out_eq : Q₁Rᵀ.toEuclideanLin μ_bar + 0 = μ_out := by
    apply WithLp.ofLp_injective 2
    rw [add_zero, toEuclideanLin_mul_apply, ofLp_toEuclideanLin_apply, hW_cast]
    have hQ1t : Q₁Rᵀ = Q₁ᵀ.map (Rat.cast : ℚ → ℝ) := rfl
    ext i; dsimp only [μ_out, out, approxDiagReduce, μ₁R, μ₂R]
    rw [hQ1t, ← map_mul_ratCast]; simp [Matrix.mulVec, dotProduct]
  have heq_t1 : D = probTVDist (multivariateGaussian μ_bar (W * S₁R * Wᵀ))
      (multivariateGaussian 0 (W * S₂R * Wᵀ)) := by
    have h := probTVDist_multivariateGaussian_invertible_affine μ₁R μ₂R hS₁.posSemidef
      hS₂.posSemidef hunitW (-W.toEuclideanLin μ₂R)
    rw [show W.toEuclideanLin μ₁R + -W.toEuclideanLin μ₂R = μ_bar by
      dsimp only [μ_bar]; rw [map_sub, sub_eq_add_neg], add_neg_cancel] at h; exact h.symm
  have heq_t3 : probTVDist (multivariateGaussian μ_out (Q₁Rᵀ * (W * S₁R * Wᵀ) * Q₁R))
      (multivariateGaussian 0 (Q₁Rᵀ * Q₁R)) =
      probTVDist (multivariateGaussian μ_bar (W * S₁R * Wᵀ)) (multivariateGaussian 0 1) := by
    have haff := probTVDist_multivariateGaussian_invertible_affine μ_bar 0 hS1_bar.posSemidef
      Matrix.PosDef.one.posSemidef hunitQ₁t 0
    simpa only [Q₁R, W, S₁R, hμ_out_eq, map_zero, add_zero, Matrix.mul_one,
      Matrix.transpose_transpose] using haff
  have herr1 : probTVDist (multivariateGaussian 0 (W * S₂R * Wᵀ)) (multivariateGaussian 0 1) ≤
      (ε / 300) * D := htv_stage1.trans <| (c_sqrt_le_of_sq_le (by positivity) <| by
    have hm := mul_le_mul_of_nonneg_left (hκ₂.trans (by nlinarith) :
      condNumber S₂R hS₂ ≤ κ ^ 2) (by positivity : 0 ≤ 13 * (n : ℝ) * δ)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith).trans hsix_sqrt
  have herr2 : probTVDist (multivariateGaussian 0 (Q₁Rᵀ * Q₁R)) (multivariateGaussian 0 1) ≤
      (ε / 300) * D := htv_orth.trans <| (Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ κ ^ 2))).trans
    (by linarith [Real.sqrt_nonneg ((n : ℝ) * δ * κ ^ 2)])
  have herr3 : probTVDist (multivariateGaussian μ_out (Q₁Rᵀ * (W * S₁R * Wᵀ) * Q₁R))
      (multivariateGaussian μ_out S_out) ≤ (ε / 300) * D := by
    change probTVDist _ (multivariateGaussian μ_out (out.2.map (Rat.cast : ℚ → ℝ))) ≤ _
    rw [hS_eq]; exact htv_stage2.trans <| (c_sqrt_le_of_sq_le (by positivity) <| by
      have hm := mul_le_mul_of_nonneg_left hcond_bar (by positivity : 0 ≤ (n : ℝ) * δ)
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith).trans hsix_sqrt
  set P_bar := multivariateGaussian μ_bar (W * S₁R * Wᵀ)
  set Q_bar' := multivariateGaussian 0 (W * S₂R * Wᵀ)
  set Q_std := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  set P_hat' := multivariateGaussian μ_out (Q₁Rᵀ * (W * S₁R * Wᵀ) * Q₁R)
  set Q_hat' := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Q₁Rᵀ * Q₁R)
  set P_hat := multivariateGaussian μ_out S_out
  rw [abs_le]; constructor
  · have ht1 := probTVDist_triangle P_hat P_hat' Q_std
    have ht2 := probTVDist_triangle P_hat' Q_hat' Q_std
    have ht3 := probTVDist_triangle P_bar Q_bar' Q_std
    rw [probTVDist_comm P_hat P_hat'] at ht1; linarith [heq_t1, heq_t3, herr1, herr2, herr3]
  · have ht1 := probTVDist_triangle P_bar Q_std Q_bar'
    have ht2 := probTVDist_triangle P_hat' P_hat Q_hat'
    have ht3 := probTVDist_triangle P_hat Q_std Q_hat'
    rw [probTVDist_comm Q_std Q_bar'] at ht1; rw [probTVDist_comm Q_std Q_hat'] at ht3
    linarith [heq_t1, heq_t3, herr1, herr2, herr3]

end ApproxDiagErrorProof

/-! ### 4. Exponential-Inverse TV Lower Bound for Rational Gaussians (`lem:TVlower`) -/

section RationalGaussianTVLower

private lemma multivariateGaussian_dotProduct_map {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : Fin n → ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ w ⬝ᵥ x.ofLp) =
      gaussianReal (w ⬝ᵥ μ.ofLp) (Real.toNNReal (w ⬝ᵥ (S *ᵥ w))) := by
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ k ↦ w k; let σ : ℝ := w ⬝ᵥ (S *ᵥ w)
  have hσ_nn : 0 ≤ σ := by
    simpa only [RCLike.re_to_real, star_trivial] using hS.re_dotProduct_nonneg w
  have hcov : A * S * Aᵀ = Matrix.diagonal (fun _ : Fin 1 ↦ σ) := by
    rw [Matrix.mul_assoc]; ext i j; fin_cases i; fin_cases j
    simp [A, σ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hmean : (A.toEuclideanLin μ + 0).ofLp 0 = w ⬝ᵥ μ.ofLp := by
    rw [add_zero, ofLp_toEuclideanLin_apply]; simp [A, Matrix.mulVec, dotProduct]
  have haff := multivariateGaussian_affine_map μ hS A 0
  rw [hcov, multivariateGaussian_diagonal_eq_map_pi _ (fun _ ↦ hσ_nn)] at haff
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y.ofLp 0
  have hproj_m : Measurable proj :=
    (measurable_pi_apply (0 : Fin 1)).comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurable
  have hmap_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + 0) :=
    (A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hlhs : ((multivariateGaussian μ S).map (fun x ↦ A.toEuclideanLin x + 0)).map proj =
      (multivariateGaussian μ S).map (fun x ↦ w ⬝ᵥ x.ofLp) := by
    rw [Measure.map_map hproj_m hmap_m]; congr 1; funext x
    dsimp only [Function.comp_apply, proj]
    rw [add_zero, ofLp_toEuclideanLin_apply]; simp [A, Matrix.mulVec, dotProduct]
  have hrhs : ((Measure.pi fun _ : Fin 1 ↦
      gaussianReal ((A.toEuclideanLin μ + 0).ofLp 0) (Real.toNNReal σ)).map
        (WithLp.toLp 2)).map proj = gaussianReal (w ⬝ᵥ μ.ofLp) (Real.toNNReal σ) := by
    change ((Measure.pi _).map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))).map proj = _
    rw [Measure.map_map hproj_m (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable, hmean]
    exact (MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin 1 ↦ gaussianReal (w ⬝ᵥ μ.ofLp) (Real.toNNReal σ)) (0 : Fin 1)).map_eq
  exact hlhs.symm.trans ((congrArg (fun ν ↦ ν.map proj) haff).trans hrhs)

private lemma probTVDist_bddAbove_events (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun A : {A : Set ℝ // MeasurableSet A} ↦ |P.real A.1 - Q.real A.1|) :=
  ⟨2, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_le.mpr
    ⟨by linarith [measureReal_nonneg (μ := P) (s := A.1), show Q.real A.1 ≤ 1 by simp],
     by linarith [measureReal_nonneg (μ := Q) (s := A.1), show P.real A.1 ≤ 1 by simp]⟩⟩

private lemma probTVDist_gaussianReal_pos_lower (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (1 / 200 : ℝ) * min 1 (max (|σ₂ - σ₁| / σ₂) (40 * |m₁ - m₂| / √σ₂)) ≤
      probTVDist (gaussianReal m₁ σ₁.toNNReal) (gaussianReal m₂ σ₂.toNNReal) := by
  set v₁ : ℝ≥0 := σ₁.toNNReal; set v₂ : ℝ≥0 := σ₂.toNNReal
  have hv₁ : v₁ ≠ 0 := by simp [v₁, Real.toNNReal_eq_zero, not_le.mpr hσ₁]
  have hv₂ : v₂ ≠ 0 := by simp [v₂, Real.toNNReal_eq_zero, not_le.mpr hσ₂]
  have hmap1 : probTVDist (gaussianReal (m₁ - m₂) v₁) (gaussianReal 0 v₂) ≤
      probTVDist (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) := by
    have h := probTVDist_map_le (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
      (measurable_id.sub_const m₂)
    simpa only [id_eq, gaussianReal_map_sub_const, sub_self] using h
  have hsq_eq : NNReal.mk (√σ₂ ^ 2) (sq_nonneg _) = v₂ := by
    ext; simp [v₂, Real.sq_sqrt hσ₂.le, Real.coe_toNNReal σ₂ hσ₂.le]
  have hmap2 : probTVDist (gaussianReal ((m₁ - m₂) / √σ₂) (v₁ / v₂)) (gaussianReal 0 1) ≤
      probTVDist (gaussianReal (m₁ - m₂) v₁) (gaussianReal 0 v₂) := by
    have h := probTVDist_map_le (gaussianReal (m₁ - m₂) v₁) (gaussianReal 0 v₂)
      (measurable_id.div_const √σ₂)
    simpa only [id_eq, gaussianReal_map_div_const, zero_div, hsq_eq, div_self hv₂] using h
  have hlow := probTVDist_gaussianReal_std_lower ((m₁ - m₂) / √σ₂) (div_ne_zero hv₁ hv₂)
  rw [show ((v₁ / v₂ : ℝ≥0) : ℝ) = σ₁ / σ₂ by
      simp [v₁, v₂, Real.coe_toNNReal σ₁ hσ₁.le, Real.coe_toNNReal σ₂ hσ₂.le],
    show |1 - σ₁ / σ₂| = |σ₂ - σ₁| / σ₂ by
      rw [show 1 - σ₁ / σ₂ = (σ₂ - σ₁) / σ₂ by field_simp [hσ₂.ne'], abs_div, abs_of_pos hσ₂],
    show 40 * |(m₁ - m₂) / √σ₂| = 40 * |m₁ - m₂| / √σ₂ by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hσ₂), mul_div_assoc]] at hlow
  exact hlow.trans (hmap2.trans hmap1)

private lemma probTVDist_gaussianReal_lower_branch {m₁ m₂ σ₁ σ₂ bnd : ℝ}
    (hbnd_bound : bnd ≤ 1) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hne : m₁ ≠ m₂ ∨ σ₁ ≠ σ₂)
    (hpos_case : 0 < σ₁ → 0 < σ₂ →
      bnd ≤ probTVDist (gaussianReal m₁ σ₁.toNNReal) (gaussianReal m₂ σ₂.toNNReal)) :
    bnd ≤ probTVDist (gaussianReal m₁ σ₁.toNNReal) (gaussianReal m₂ σ₂.toNNReal) := by
  have h1_dirac (x m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
      1 ≤ probTVDist (Measure.dirac x) (gaussianReal m v) := by
    rw [probTVDist_eq_iSup_abs]
    refine le_trans ?_ (le_ciSup (probTVDist_bddAbove_events _ _) ⟨Set.Icc x x, measurableSet_Icc⟩)
    rw [gaussianReal_Icc_eq_erf m hv le_rfl]; simp [Measure.real]
  rcases eq_or_lt_of_le hσ₁ with h10 | h1_pos
  · rw [← h10, Real.toNNReal_zero, gaussianReal_zero_var]
    rcases eq_or_lt_of_le hσ₂ with h20 | h2_pos
    · rw [← h20, Real.toNNReal_zero, gaussianReal_zero_var, probTVDist_eq_iSup_abs]
      have hm_ne : m₁ ≠ m₂ := hne.elim id fun h ↦ False.elim (h (h10.symm.trans h20))
      refine hbnd_bound.trans (le_trans ?_ (le_ciSup (probTVDist_bddAbove_events _ _)
        ⟨{m₁}, measurableSet_singleton m₁⟩))
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton m₁), Ne.symm hm_ne]
    · exact hbnd_bound.trans (h1_dirac _ _ (by simp [Real.toNNReal_eq_zero, not_le.mpr h2_pos]))
  · rcases eq_or_lt_of_le hσ₂ with h20 | h2_pos
    · rw [← h20, Real.toNNReal_zero, gaussianReal_zero_var, probTVDist_comm]
      exact hbnd_bound.trans (h1_dirac _ _ (by simp [Real.toNNReal_eq_zero, not_le.mpr h1_pos]))
    · exact hpos_case h1_pos h2_pos

/-- **Lemma B.2 (`lem:TVlower`, total variation lower bound for distinct bit-bounded rational
Gaussians)**: If `μ₁, μ₂ : Fin n → ℚ` and positive-semidefinite `S₁, S₂ : Matrix (Fin n) (Fin n) ℚ`
have entries in `ℚ⟪a⟫` (`IsRatBitBounded a`) and `μ₁ ≠ μ₂ ∨ S₁ ≠ S₂`, then
`(1 / 200) * 2 ^ -(3 * (a : ℤ) + 4) ≤ probTVDist (N(μ₁, S₁)) (N(μ₂, S₂))`. -/
theorem probTVDist_multivariateGaussian_rat_lower {n a : ℕ}
    (μ₁ μ₂ : Fin n → ℚ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (hμ₁ : ∀ i, IsRatBitBounded a (μ₁ i))
    (hμ₂ : ∀ i, IsRatBitBounded a (μ₂ i))
    (hS₁_bits : ∀ i j, IsRatBitBounded a (S₁ i j))
    (hS₂_bits : ∀ i j, IsRatBitBounded a (S₂ i j))
    (hne : μ₁ ≠ μ₂ ∨ S₁ ≠ S₂) :
    (1 / 200 : ℝ) * (2 : ℝ) ^ (-(3 * (a : ℤ) + 4)) ≤
      probTVDist
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ)))
          (S₁.map (Rat.cast : ℚ → ℝ)))
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ)))
          (S₂.map (Rat.cast : ℚ → ℝ))) := by
  let μ₁R : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))
  let μ₂R : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))
  let S₁R := S₁.map (Rat.cast : ℚ → ℝ); let S₂R := S₂.map (Rat.cast : ℚ → ℝ)
  set bnd : ℝ := (2 : ℝ) ^ (-(3 * (a : ℤ) + 4))
  have hbnd_le1 : bnd ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hproj_tv (w : Fin n → ℝ) :
      probTVDist (gaussianReal (w ⬝ᵥ μ₁R.ofLp) (Real.toNNReal (w ⬝ᵥ (S₁R *ᵥ w))))
        (gaussianReal (w ⬝ᵥ μ₂R.ofLp) (Real.toNNReal (w ⬝ᵥ (S₂R *ᵥ w)))) ≤
        probTVDist (multivariateGaussian μ₁R S₁R) (multivariateGaussian μ₂R S₂R) := by
    rw [← multivariateGaussian_dotProduct_map μ₁R hS₁ w,
      ← multivariateGaussian_dotProduct_map μ₂R hS₂ w]
    exact probTVDist_map_le _ _ <| Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable)
  have hzpow_div : (2 : ℝ) ^ (-(2 * (a : ℤ))) / (2 : ℝ) ^ a = (2 : ℝ) ^ (-(3 * (a : ℤ))) := by
    rw [← zpow_natCast (2 : ℝ) a, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  have hnn_quad : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosSemidef → ∀ w : Fin n → ℝ,
      0 ≤ w ⬝ᵥ (M *ᵥ w) := fun hM w ↦ by
    simpa [RCLike.re_to_real, star_trivial] using hM.re_dotProduct_nonneg w
  by_cases hcase1 : ∃ i : Fin n, μ₁ i ≠ μ₂ i ∨ S₁ i i ≠ S₂ i i
  · obtain ⟨i, hi_ne⟩ := hcase1; let w : Fin n → ℝ := Pi.single i 1
    refine le_trans ?_ (hproj_tv w)
    have hv1 : w ⬝ᵥ (S₁R *ᵥ w) = (S₁ i i : ℝ) := by simp [w, S₁R, Matrix.mulVec_single]
    have hv2 : w ⬝ᵥ (S₂R *ᵥ w) = (S₂ i i : ℝ) := by simp [w, S₂R, Matrix.mulVec_single]
    rw [show w ⬝ᵥ μ₁R.ofLp = (μ₁ i : ℝ) by simp [w, μ₁R],
      show w ⬝ᵥ μ₂R.ofLp = (μ₂ i : ℝ) by simp [w, μ₂R], hv1, hv2]
    refine probTVDist_gaussianReal_lower_branch (by linarith)
      (hv1 ▸ hnn_quad hS₁ w) (hv2 ▸ hnn_quad hS₂ w)
      (hi_ne.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h))
      fun h1_pos h2_pos ↦ (probTVDist_gaussianReal_pos_lower _ _ h1_pos h2_pos).trans' <|
        mul_le_mul_of_nonneg_left (le_min hbnd_le1 ?_) (by norm_num)
    have hσ2_lt : (S₂ i i : ℝ) < (2 : ℝ) ^ a := by
      simpa [abs_of_pos h2_pos] using abs_cast_lt_two_pow_of_isRatBitBounded (hS₂_bits i i)
    have hbnd_le3a : bnd ≤ (2 : ℝ) ^ (-(3 * (a : ℤ))) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rcases hi_ne with hμi | hSi
    · refine le_max_of_le_right (hbnd_le3a.trans ?_)
      have hdiff := two_zpow_le_abs_sub_of_isRatBitBounded_ne (hμ₁ i) (hμ₂ i) hμi
      have hsqrt_le : √(S₂ i i : ℝ) ≤ (2 : ℝ) ^ a := (Real.sqrt_le_iff).mpr
        ⟨by positivity, hσ2_lt.le.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
      rw [← hzpow_div]; exact div_le_div₀ (by positivity)
        (by linarith [abs_nonneg ((μ₁ i : ℝ) - (μ₂ i : ℝ))]) (Real.sqrt_pos.mpr h2_pos) hsqrt_le
    · refine le_max_of_le_left (hbnd_le3a.trans ?_)
      rw [← hzpow_div]; exact div_le_div₀ (by positivity) (two_zpow_le_abs_sub_of_isRatBitBounded_ne
        (hS₂_bits i i) (hS₁_bits i i) (Ne.symm hSi)) h2_pos hσ2_lt.le
  · push Not at hcase1
    have hS_ne : S₁ ≠ S₂ := hne.resolve_left (not_not.mpr (funext fun i ↦ (hcase1 i).1))
    obtain ⟨i, j, hij_ne⟩ : ∃ i j : Fin n, S₁ i j ≠ S₂ i j := by
      by_contra! hall; exact hS_ne (Matrix.ext hall)
    let w : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
    refine le_trans ?_ (hproj_tv w)
    have hquad_eq (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
        w ⬝ᵥ (M *ᵥ w) = M i i + M j j + 2 * M i j := by
      have hsym : M j i = M i j := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrFun (congrFun hM i) j
      simp only [w, add_dotProduct, single_dotProduct, one_mul, Matrix.mulVec, dotProduct_add,
        dotProduct_single, mul_one]; rw [hsym]; ring
    have hv1 := hquad_eq S₁R hS₁.isHermitian; have hv2 := hquad_eq S₂R hS₂.isHermitian
    simp only [S₁R, S₂R, Matrix.map_apply] at hv1 hv2
    set σ₁ := w ⬝ᵥ (S₁R *ᵥ w); set σ₂ := w ⬝ᵥ (S₂R *ᵥ w)
    have hσ_diff : σ₂ - σ₁ = 2 * ((S₂ i j : ℝ) - (S₁ i j : ℝ)) := by
      rw [hv1, hv2, (hcase1 i).2, (hcase1 j).2]; ring
    have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦ hij_ne <| by
      exact_mod_cast (sub_eq_zero.mp (by linarith [hσ_diff] : (S₂ i j : ℝ) - (S₁ i j : ℝ) = 0)).symm
    refine probTVDist_gaussianReal_lower_branch (by linarith)
      (hnn_quad hS₁ w) (hnn_quad hS₂ w) (Or.inr hσ_ne)
      fun h1_pos h2_pos ↦ (probTVDist_gaussianReal_pos_lower _ _ h1_pos h2_pos).trans' <|
        mul_le_mul_of_nonneg_left (le_min hbnd_le1 (le_max_of_le_left ?_)) (by norm_num)
    have hdiff_ge : 2 * (2 : ℝ) ^ (-(2 * (a : ℤ))) ≤ |σ₂ - σ₁| := by
      rw [hσ_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (two_zpow_le_abs_sub_of_isRatBitBounded_ne
        (hS₂_bits i j) (hS₁_bits i j) (Ne.symm hij_ne)) (by norm_num)
    have hσ2_le : σ₂ ≤ 4 * (2 : ℝ) ^ a := by
      have hb1 := (le_abs_self _).trans (abs_cast_lt_two_pow_of_isRatBitBounded (hS₂_bits i i)).le
      have hb2 := (le_abs_self _).trans (abs_cast_lt_two_pow_of_isRatBitBounded (hS₂_bits j j)).le
      have hb3 := (le_abs_self _).trans (abs_cast_lt_two_pow_of_isRatBitBounded (hS₂_bits i j)).le
      linarith [hv2]
    have hdiv_id : (2 * (2 : ℝ) ^ (-(2 * (a : ℤ)))) / (4 * (2 : ℝ) ^ a) =
        (2 : ℝ) ^ (-(3 * (a : ℤ) + 1)) := by
      rw [show (4 : ℝ) * (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a + 1) by rw [pow_succ']; ring,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (2 : ℝ) (a + 1),
        ← zpow_sub₀ (by norm_num)]; congr 1; push_cast; omega
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega) :
      bnd ≤ (2 : ℝ) ^ (-(3 * (a : ℤ) + 1))).trans
      (hdiv_id ▸ div_le_div₀ (by positivity) hdiff_ge h2_pos hσ2_le)

/-- Positive-definite specialization of `probTVDist_multivariateGaussian_rat_lower`. -/
theorem probTVDist_multivariateGaussian_rat_posDef_lower {n a : ℕ}
    (μ₁ μ₂ : Fin n → ℚ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hμ₁ : ∀ i, IsRatBitBounded a (μ₁ i))
    (hμ₂ : ∀ i, IsRatBitBounded a (μ₂ i))
    (hS₁_bits : ∀ i j, IsRatBitBounded a (S₁ i j))
    (hS₂_bits : ∀ i j, IsRatBitBounded a (S₂ i j))
    (hne : μ₁ ≠ μ₂ ∨ S₁ ≠ S₂) :
    (1 / 200 : ℝ) * (2 : ℝ) ^ (-(3 * (a : ℤ) + 4)) ≤
      probTVDist
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ))) :=
  probTVDist_multivariateGaussian_rat_lower μ₁ μ₂ S₁ S₂ hS₁.posSemidef hS₂.posSemidef
    hμ₁ hμ₂ hS₁_bits hS₂_bits hne

end RationalGaussianTVLower

end Papers.arxiv_2503_11099
