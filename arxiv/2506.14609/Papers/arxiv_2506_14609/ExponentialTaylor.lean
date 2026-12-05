module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, "Predicting the response of
   structurally altered and asymmetrical networks", arXiv:2506.14609 (v1),
   https://arxiv.org/abs/2506.14609, DOI: https://doi.org/10.1103/3s3d-qr4l. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2506_14609.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Banach-Algebra Exponential Taylor Bounds and Third-Order BCH Matching

This module proves explicit non-asymptotic remainder bounds for the Taylor polynomial of
`NormedSpace.exp` in any complete normed `ℝ`-algebra (`norm_exp_sub_expTaylorPoly_le`),
establishes the exact associative-ring algebraic identities matching the product
`exp(t • X) * exp(t • Y)` with the third-order Baker–Campbell–Hausdorff (BCH) exponential
`exp(t • M₁ + (t² / 2) • M₂ + (t³ / 12) • M₃)` through order `t³` (`bch_coeff₂_eq`,
`bch_coeff₃_eq`), and proves that their traces match through order `t⁴` (`trace_bch_coeff₄_eq`,
Footnote [26] of `arXiv:2506.14609v1`).
-/

open scoped Matrix

public section

noncomputable section

namespace Papers.arxiv_2506_14609

section BanachExpTaylor

/-- Degree-`(N - 1)` Taylor polynomial `∑_{k < N} (k!)⁻¹ • Z ^ k` of `NormedSpace.exp Z`. -/
def expTaylorPoly {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (N : ℕ) (Z : 𝔸) : 𝔸 :=
  ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • Z ^ k

theorem expTaylorPoly_def {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (N : ℕ) (Z : 𝔸) :
    expTaylorPoly N Z = ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • Z ^ k := by
  unfold expTaylorPoly; rfl

theorem expTaylorPoly_four {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (Z : 𝔸) :
    expTaylorPoly 4 Z =
      1 + Z + (1 / 2 : ℝ) • Z ^ 2 + (1 / 6 : ℝ) • Z ^ 3 := by
  rw [expTaylorPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, zero_add]
  norm_num

theorem expTaylorPoly_five {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (Z : 𝔸) :
    expTaylorPoly 5 Z =
      1 + Z + (1 / 2 : ℝ) • Z ^ 2 + (1 / 6 : ℝ) • Z ^ 3 + (1 / 24 : ℝ) • Z ^ 4 := by
  rw [expTaylorPoly_def, Finset.sum_range_succ, ← expTaylorPoly_def, expTaylorPoly_four]
  norm_num [Nat.factorial]

/-- Explicit norm remainder bound `‖exp Z - ∑_{k < N} (k!)⁻¹ • Z ^ k‖ ≤ ‖Z‖ ^ N / N! * exp ‖Z‖`
valid for every `Z` in a complete normed `ℝ`-algebra and every `N ≥ 1`. -/
theorem norm_exp_sub_expTaylorPoly_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (N : ℕ) (hN : 1 ≤ N) (Z : 𝔸) :
    ‖NormedSpace.exp Z - expTaylorPoly N Z‖ ≤
      ‖Z‖ ^ N / (N.factorial : ℝ) * Real.exp ‖Z‖ := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • Z ^ n) (NormedSpace.exp Z) :=
    NormedSpace.exp_series_hasSum_exp' Z
  have hsplit := (hsum.summable.sum_add_tsum_nat_add N).trans hsum.tsum_eq
  have hdiff : NormedSpace.exp Z - expTaylorPoly N Z =
      ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ • Z ^ (k + N) := by
    rw [expTaylorPoly_def, ← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hbound_term : ∀ k : ℕ,
      ‖((k + N).factorial : ℝ)⁻¹ • Z ^ (k + N)‖ ≤
        (‖Z‖ ^ N / (N.factorial : ℝ)) * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k) := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : ‖Z ^ (k + N)‖ ≤ ‖Z‖ ^ N * ‖Z‖ ^ k := by
      calc ‖Z ^ (k + N)‖ ≤ ‖Z‖ ^ (k + N) := norm_pow_le' Z (by omega)
        _ = ‖Z‖ ^ N * ‖Z‖ ^ k := by rw [pow_add, mul_comm]
    have hchoose : 1 ≤ (k + N).choose N := Nat.choose_pos (Nat.le_add_left N k)
    have hfac_nat : N.factorial * k.factorial ≤ (k + N).factorial := by
      calc N.factorial * k.factorial
          = 1 * N.factorial * k.factorial := by ring
        _ ≤ (k + N).choose N * N.factorial * k.factorial := by gcongr
        _ = (k + N).factorial := by
            simpa [Nat.add_sub_cancel] using
              Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N k)
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) * (k.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hinv : ((k + N).factorial : ℝ)⁻¹ ≤ (N.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ hfac_pos (by exact_mod_cast hfac_nat)
    calc ((k + N).factorial : ℝ)⁻¹ * ‖Z ^ (k + N)‖
        ≤ ((N.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * (‖Z‖ ^ N * ‖Z‖ ^ k) :=
          mul_le_mul hinv hpow (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      _ = (‖Z‖ ^ N / (N.factorial : ℝ)) * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k) := by
          rw [div_eq_mul_inv]
          ring
  have hreal_summable : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k) := by
    simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖
  have hmaj_summable :
      Summable (fun k : ℕ => (‖Z‖ ^ N / (N.factorial : ℝ)) * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k)) :=
    hreal_summable.mul_left _
  have hnorm_summable : Summable (fun k : ℕ => ‖((k + N).factorial : ℝ)⁻¹ • Z ^ (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_term hmaj_summable
  calc ‖∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ • Z ^ (k + N)‖
      ≤ ∑' k : ℕ, ‖((k + N).factorial : ℝ)⁻¹ • Z ^ (k + N)‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' k : ℕ, (‖Z‖ ^ N / (N.factorial : ℝ)) * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k) :=
        Summable.tsum_le_tsum hbound_term hnorm_summable hmaj_summable
    _ = (‖Z‖ ^ N / (N.factorial : ℝ)) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k :=
        tsum_mul_left
    _ = ‖Z‖ ^ N / (N.factorial : ℝ) * Real.exp ‖Z‖ := by
        rw [Real.exp_eq_exp_ℝ]
        have hexp : ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k = NormedSpace.exp ‖Z‖ := by
          simpa [smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖Z‖).tsum_eq
        rw [hexp]

/-- Uniform `O(|t| ^ N)` bound on `‖exp (t • Z) - expTaylorPoly N (t • Z)‖` for `|t| ≤ 1`
and `N ≥ 1`. -/
theorem norm_exp_smul_sub_expTaylorPoly_le_of_abs_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (N : ℕ) (hN : 1 ≤ N) (Z : 𝔸) {t : ℝ} (ht : |t| ≤ 1) :
    ‖NormedSpace.exp (t • Z) - expTaylorPoly N (t • Z)‖ ≤
      (‖Z‖ ^ N / (N.factorial : ℝ) * Real.exp ‖Z‖) * |t| ^ N := by
  have hnorm_smul : ‖t • Z‖ = |t| * ‖Z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hle_norm : ‖t • Z‖ ≤ ‖Z‖ := by
    rw [hnorm_smul]
    calc |t| * ‖Z‖ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg Z)
      _ = ‖Z‖ := one_mul _
  have hexp_le : Real.exp (|t| * ‖Z‖) ≤ Real.exp ‖Z‖ := by
    rw [← hnorm_smul]
    exact Real.exp_le_exp.mpr hle_norm
  calc ‖NormedSpace.exp (t • Z) - expTaylorPoly N (t • Z)‖
      ≤ ‖t • Z‖ ^ N / (N.factorial : ℝ) * Real.exp ‖t • Z‖ :=
        norm_exp_sub_expTaylorPoly_le N hN (t • Z)
    _ ≤ (|t| ^ N * ‖Z‖ ^ N) / (N.factorial : ℝ) * Real.exp ‖Z‖ := by
        rw [hnorm_smul, mul_pow]
        gcongr
    _ = (‖Z‖ ^ N / (N.factorial : ℝ) * Real.exp ‖Z‖) * |t| ^ N := by
        ring

end BanachExpTaylor

section BCHAlgebraicIdentities

/-- First Taylor coefficient `C₁ = X + Y` of `exp(t X) exp(t Y)`. -/
def prodCoeff₁ {R : Type*} [Ring R] (X Y : R) : R :=
  X + Y

theorem prodCoeff₁_def {R : Type*} [Ring R] (X Y : R) :
    prodCoeff₁ X Y = X + Y := by
  unfold prodCoeff₁; rfl

/-- Second Taylor coefficient `C₂ = X² + 2 X Y + Y²` of `exp(t X) exp(t Y)`. -/
def prodCoeff₂ {R : Type*} [Ring R] [Module ℝ R] (X Y : R) : R :=
  X ^ 2 + (2 : ℝ) • (X * Y) + Y ^ 2

theorem prodCoeff₂_def {R : Type*} [Ring R] [Module ℝ R] (X Y : R) :
    prodCoeff₂ X Y = X ^ 2 + (2 : ℝ) • (X * Y) + Y ^ 2 := by
  unfold prodCoeff₂; rfl

/-- Third Taylor coefficient `C₃ = X³ + 3 X² Y + 3 X Y² + Y³` of `exp(t X) exp(t Y)`. -/
def prodCoeff₃ {R : Type*} [Ring R] [Module ℝ R] (X Y : R) : R :=
  X ^ 3 + (3 : ℝ) • (X ^ 2 * Y) + (3 : ℝ) • (X * Y ^ 2) + Y ^ 3

theorem prodCoeff₃_def {R : Type*} [Ring R] [Module ℝ R] (X Y : R) :
    prodCoeff₃ X Y = X ^ 3 + (3 : ℝ) • (X ^ 2 * Y) + (3 : ℝ) • (X * Y ^ 2) + Y ^ 3 := by
  unfold prodCoeff₃; rfl

/-- Fourth Taylor coefficient `C₄ = X⁴ + 4 X³ Y + 6 X² Y² + 4 X Y³ + Y⁴` of `exp(t X) exp(t Y)`. -/
def prodCoeff₄ {R : Type*} [Ring R] [Module ℝ R] (X Y : R) : R :=
  X ^ 4 + (4 : ℝ) • (X ^ 3 * Y) + (6 : ℝ) • (X ^ 2 * Y ^ 2) + (4 : ℝ) • (X * Y ^ 3) + Y ^ 4

theorem prodCoeff₄_def {R : Type*} [Ring R] [Module ℝ R] (X Y : R) :
    prodCoeff₄ X Y =
      X ^ 4 + (4 : ℝ) • (X ^ 3 * Y) + (6 : ℝ) • (X ^ 2 * Y ^ 2) + (4 : ℝ) • (X * Y ^ 3) +
        Y ^ 4 := by
  unfold prodCoeff₄; rfl

/-- Exact associative-ring identity `M₁² + M₂ = X² + 2 X Y + Y²` for `M₁ = X + Y`,
`M₂ = [X, Y]`. -/
theorem bch_coeff₂_eq {R : Type*} [Ring R] [Module ℝ R] (X Y : R) :
    (X + Y) ^ 2 + commutator X Y = prodCoeff₂ X Y := by
  rw [prodCoeff₂, commutator_apply, sq, two_smul]
  noncomm_ring

/-- Exact associative-ring identity
`M₁³ + (3/2)(M₁ M₂ + M₂ M₁) + (1/2) M₃ = X³ + 3 X² Y + 3 X Y² + Y³`
for `M₁ = X + Y`, `M₂ = [X, Y]`, `M₃ = [X - Y, [X, Y]]`. -/
theorem bch_coeff₃_eq {R : Type*} [Ring R] [Module ℝ R] (X Y : R) :
    (X + Y) ^ 3 + (3 / 2 : ℝ) • ((X + Y) * commutator X Y + commutator X Y * (X + Y)) +
      (1 / 2 : ℝ) • commutator (X - Y) (commutator X Y) =
      prodCoeff₃ X Y := by
  rw [prodCoeff₃]
  simp only [commutator_apply, pow_succ, pow_zero, one_mul]
  have h1 : (X + Y) * (X + Y) * (X + Y) =
      X * X * X + X * X * Y + X * Y * X + X * (Y * Y) +
      Y * X * X + Y * X * Y + Y * Y * X + Y * Y * Y := by
    noncomm_ring
  have h2 : (X + Y) * (X * Y - Y * X) + (X * Y - Y * X) * (X + Y) =
      X * X * Y + X * (Y * Y) - Y * X * X - Y * Y * X := by
    noncomm_ring
  have h3 : (X - Y) * (X * Y - Y * X) - (X * Y - Y * X) * (X - Y) =
      X * X * Y - (2 : ℝ) • (X * Y * X) + X * (Y * Y) +
      Y * X * X - (2 : ℝ) • (Y * X * Y) + Y * Y * X := by
    rw [two_smul, two_smul]
    noncomm_ring
  rw [h1, h2, h3]
  simp only [smul_add, smul_sub, smul_smul]
  norm_num
  module

/-- Exact fourth-order trace identity (Footnote [26] and Eq. (10) of `arXiv:2506.14609v1`):
`Tr(M₁⁴) + 2 Tr(M₁ M₃) + 3 Tr(M₂²) = Tr(X⁴ + 4 X³ Y + 6 X² Y² + 4 X Y³ + Y⁴)`. -/
theorem trace_bch_coeff₄_eq {V : Type*} [Fintype V] [DecidableEq V] (X Y : Matrix V V ℝ) :
    Matrix.trace ((X + Y) ^ 4) +
      2 * Matrix.trace ((X + Y) * commutator (X - Y) (commutator X Y)) +
      3 * Matrix.trace (commutator X Y ^ 2) =
      Matrix.trace (prodCoeff₄ X Y) := by
  set M₁ : Matrix V V ℝ := X + Y
  set M₂ : Matrix V V ℝ := commutator X Y
  set M₃ : Matrix V V ℝ := commutator (X - Y) (commutator X Y)
  have hM₁4 :
      M₁ ^ 4 =
        X ^ 4 +
        X * (X * (X * Y)) + X * (X * (Y * X)) + X * (Y * (X * X)) + Y * (X * (X * X)) +
        X * (X * (Y * Y)) + X * (Y * (X * Y)) + X * (Y * (Y * X)) +
        Y * (X * (X * Y)) + Y * (X * (Y * X)) + Y * (Y * (X * X)) +
        X * (Y * (Y * Y)) + Y * (X * (Y * Y)) + Y * (Y * (X * Y)) + Y * (Y * (Y * X)) +
        Y ^ 4 := by
    simp only [M₁, pow_succ, pow_zero, one_mul]
    noncomm_ring
  have hM₂2 :
      M₂ ^ 2 =
        X * (Y * (X * Y)) - X * (Y * (Y * X)) - Y * (X * (X * Y)) + Y * (X * (Y * X)) := by
    simp only [M₂, commutator_apply, sq]
    noncomm_ring
  have hM₁M₃ :
      M₁ * M₃ =
        X * (X * (X * Y)) - X * (X * (Y * X)) - X * (X * (Y * X)) + X * (X * (Y * Y)) +
        X * (Y * (X * X)) - X * (Y * (X * Y)) - X * (Y * (X * Y)) + X * (Y * (Y * X)) +
        Y * (X * (X * Y)) - Y * (X * (Y * X)) - Y * (X * (Y * X)) + Y * (X * (Y * Y)) +
        Y * (Y * (X * X)) - Y * (Y * (X * Y)) - Y * (Y * (X * Y)) + Y * (Y * (Y * X)) := by
    simp only [M₁, M₃, commutator_apply]
    noncomm_ring
  have hprod4 :
      prodCoeff₄ X Y =
        X ^ 4 + (4 : ℝ) • (X * (X * (X * Y))) + (6 : ℝ) • (X * (X * (Y * Y))) +
        (4 : ℝ) • (X * (Y * (Y * Y))) + Y ^ 4 := by
    simp only [prodCoeff₄, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hM₁4, hM₂2, hM₁M₃, hprod4]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have t_xxyx : Matrix.trace (X * (X * (Y * X))) = Matrix.trace (X * (X * (X * Y))) := by
    calc Matrix.trace (X * (X * (Y * X)))
        = Matrix.trace ((X * X) * Y * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (X * X)) * Y) := Matrix.trace_mul_cycle (X * X) Y X
      _ = Matrix.trace (X * (X * (X * Y))) := by simp only [mul_assoc]
  have t_xyxx : Matrix.trace (X * (Y * (X * X))) = Matrix.trace (X * (X * (X * Y))) := by
    calc Matrix.trace (X * (Y * (X * X)))
        = Matrix.trace ((X * Y * X) * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (X * Y)) * X) := Matrix.trace_mul_cycle (X * Y) X X
      _ = Matrix.trace ((X * X) * Y * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (X * X)) * Y) := Matrix.trace_mul_cycle (X * X) Y X
      _ = Matrix.trace (X * (X * (X * Y))) := by simp only [mul_assoc]
  have t_yxxx : Matrix.trace (Y * (X * (X * X))) = Matrix.trace (X * (X * (X * Y))) := by
    calc Matrix.trace (Y * (X * (X * X)))
        = Matrix.trace (Y * (X * X) * X) := by simp only [mul_assoc]
      _ = Matrix.trace (X * Y * (X * X)) := Matrix.trace_mul_cycle Y (X * X) X
      _ = Matrix.trace ((X * Y * X) * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (X * Y)) * X) := Matrix.trace_mul_cycle (X * Y) X X
      _ = Matrix.trace ((X * X) * Y * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (X * X)) * Y) := Matrix.trace_mul_cycle (X * X) Y X
      _ = Matrix.trace (X * (X * (X * Y))) := by simp only [mul_assoc]
  have t_xyyx : Matrix.trace (X * (Y * (Y * X))) = Matrix.trace (X * (X * (Y * Y))) := by
    calc Matrix.trace (X * (Y * (Y * X)))
        = Matrix.trace (X * (Y * Y) * X) := by simp only [mul_assoc]
      _ = Matrix.trace (X * X * (Y * Y)) := Matrix.trace_mul_cycle X (Y * Y) X
      _ = Matrix.trace (X * (X * (Y * Y))) := by simp only [mul_assoc]
  have t_yxxy : Matrix.trace (Y * (X * (X * Y))) = Matrix.trace (X * (X * (Y * Y))) := by
    calc Matrix.trace (Y * (X * (X * Y)))
        = Matrix.trace (Y * (X * X) * Y) := by simp only [mul_assoc]
      _ = Matrix.trace (Y * Y * (X * X)) := Matrix.trace_mul_cycle Y (X * X) Y
      _ = Matrix.trace ((X * X) * (Y * Y)) := Matrix.trace_mul_comm (Y * Y) (X * X)
      _ = Matrix.trace (X * (X * (Y * Y))) := by simp only [mul_assoc]
  have t_yyxx : Matrix.trace (Y * (Y * (X * X))) = Matrix.trace (X * (X * (Y * Y))) := by
    calc Matrix.trace (Y * (Y * (X * X)))
        = Matrix.trace ((Y * Y) * (X * X)) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * X) * (Y * Y)) := Matrix.trace_mul_comm (Y * Y) (X * X)
      _ = Matrix.trace (X * (X * (Y * Y))) := by simp only [mul_assoc]
  have t_yxyx : Matrix.trace (Y * (X * (Y * X))) = Matrix.trace (X * (Y * (X * Y))) := by
    calc Matrix.trace (Y * (X * (Y * X)))
        = Matrix.trace (((Y * X) * Y) * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (Y * X)) * Y) := Matrix.trace_mul_cycle (Y * X) Y X
      _ = Matrix.trace (X * (Y * (X * Y))) := by simp only [mul_assoc]
  have t_yxyy : Matrix.trace (Y * (X * (Y * Y))) = Matrix.trace (X * (Y * (Y * Y))) := by
    calc Matrix.trace (Y * (X * (Y * Y)))
        = Matrix.trace (Y * (X * Y) * Y) := by simp only [mul_assoc]
      _ = Matrix.trace (Y * Y * (X * Y)) := Matrix.trace_mul_cycle Y (X * Y) Y
      _ = Matrix.trace ((Y * Y * X) * Y) := by simp only [mul_assoc]
      _ = Matrix.trace (Y * (Y * Y) * X) := Matrix.trace_mul_cycle (Y * Y) X Y
      _ = Matrix.trace (X * (Y * (Y * Y))) := Matrix.trace_mul_comm (Y * (Y * Y)) X
  have t_yyxy : Matrix.trace (Y * (Y * (X * Y))) = Matrix.trace (X * (Y * (Y * Y))) := by
    calc Matrix.trace (Y * (Y * (X * Y)))
        = Matrix.trace ((Y * Y) * X * Y) := by simp only [mul_assoc]
      _ = Matrix.trace (Y * (Y * Y) * X) := Matrix.trace_mul_cycle (Y * Y) X Y
      _ = Matrix.trace (X * (Y * (Y * Y))) := Matrix.trace_mul_comm (Y * (Y * Y)) X
  have t_yyyx : Matrix.trace (Y * (Y * (Y * X))) = Matrix.trace (X * (Y * (Y * Y))) := by
    calc Matrix.trace (Y * (Y * (Y * X)))
        = Matrix.trace ((Y * (Y * Y)) * X) := by simp only [mul_assoc]
      _ = Matrix.trace (X * (Y * (Y * Y))) := Matrix.trace_mul_comm (Y * (Y * Y)) X
  rw [t_xxyx, t_xyxx, t_yxxx, t_xyyx, t_yxxy, t_yyxx, t_yxyx, t_yxyy, t_yyxy, t_yyyx]
  ring

end BCHAlgebraicIdentities

section ProductAndBCHTaylorBounds

/-- Order-4 Taylor polynomial of `exp(t • X) * exp(t • Y)`. -/
def prodTaylor₄ {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (X Y : 𝔸) (t : ℝ) : 𝔸 :=
  1 + t • prodCoeff₁ X Y + (t ^ 2 / 2) • prodCoeff₂ X Y +
    (t ^ 3 / 6) • prodCoeff₃ X Y + (t ^ 4 / 24) • prodCoeff₄ X Y

theorem prodTaylor₄_def {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (X Y : 𝔸) (t : ℝ) :
    prodTaylor₄ X Y t =
      1 + t • prodCoeff₁ X Y + (t ^ 2 / 2) • prodCoeff₂ X Y +
        (t ^ 3 / 6) • prodCoeff₃ X Y + (t ^ 4 / 24) • prodCoeff₄ X Y := by
  unfold prodTaylor₄; rfl

/-- Order-4 Taylor polynomial of `exp(t • M₁ + (t² / 2) • M₂ + (t³ / 12) • M₃)`. -/
def bchTaylor₄ {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (M₁ M₂ M₃ : 𝔸) (t : ℝ) : 𝔸 :=
  1 + t • M₁ + (t ^ 2 / 2) • (M₁ ^ 2 + M₂) +
    (t ^ 3 / 6) • (M₁ ^ 3 + (3 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁) + (1 / 2 : ℝ) • M₃) +
    (t ^ 4 / 24) • (M₁ ^ 4 + (M₁ * M₃ + M₃ * M₁) + (3 : ℝ) • M₂ ^ 2 +
      (2 : ℝ) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2))

theorem bchTaylor₄_def {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (M₁ M₂ M₃ : 𝔸) (t : ℝ) :
    bchTaylor₄ M₁ M₂ M₃ t =
      1 + t • M₁ + (t ^ 2 / 2) • (M₁ ^ 2 + M₂) +
        (t ^ 3 / 6) • (M₁ ^ 3 + (3 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁) + (1 / 2 : ℝ) • M₃) +
        (t ^ 4 / 24) • (M₁ ^ 4 + (M₁ * M₃ + M₃ * M₁) + (3 : ℝ) • M₂ ^ 2 +
          (2 : ℝ) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2)) := by
  unfold bchTaylor₄; rfl

private lemma abs_pow_le_abs_pow_of_le_one {t : ℝ} (ht : |t| ≤ 1) {m n : ℕ} (hmn : n ≤ m) :
    |t| ^ m ≤ |t| ^ n :=
  pow_le_pow_of_le_one (abs_nonneg t) ht hmn

private lemma norm_smul_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {c : ℝ} {Z : 𝔸} {t : ℝ} (ht : |t| ≤ 1) {m n : ℕ} (hmn : n ≤ m) :
    ‖(c * t ^ m) • Z‖ ≤ |c| * ‖Z‖ * |t| ^ n := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c| * |t| ^ m * ‖Z‖ = |c| * ‖Z‖ * |t| ^ m := by ring
    _ ≤ |c| * ‖Z‖ * |t| ^ n :=
        mul_le_mul_of_nonneg_left (abs_pow_le_abs_pow_of_le_one ht hmn)
          (mul_nonneg (abs_nonneg c) (norm_nonneg Z))

private lemma norm_sum_six_le {𝔸 : Type*} [SeminormedAddCommGroup 𝔸]
    (a₁ a₂ a₃ a₄ a₅ a₆ : 𝔸) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by
  calc ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖
      ≤ ‖a₁ + a₂ + a₃ + a₄ + a₅‖ + ‖a₆‖ := norm_add_le _ _
    _ ≤ ‖a₁ + a₂ + a₃ + a₄‖ + ‖a₅‖ + ‖a₆‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖a₁ + a₂ + a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by linarith [norm_add_le (a₁ + a₂ + a₃) a₄]
    _ ≤ ‖a₁ + a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by linarith [norm_add_le (a₁ + a₂) a₃]
    _ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by linarith [norm_add_le a₁ a₂]

/-- `expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y)` differs from `prodTaylor₄ X Y t` by
at most `K * |t| ^ 5` for `|t| ≤ 1`. -/
theorem exists_norm_expTaylorPoly_mul_sub_prodTaylor₄_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] (X Y : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t‖ ≤ K * |t| ^ 5 := by
  let poly5 (Z : 𝔸) (t : ℝ) : 𝔸 :=
    1 + t • Z + (t ^ 2 / 2) • Z ^ 2 + (t ^ 3 / 6) • Z ^ 3 + (t ^ 4 / 24) • Z ^ 4
  have hpoly_eq : ∀ (Z : 𝔸) (t : ℝ), expTaylorPoly 5 (t • Z) = poly5 Z t := by
    intro Z t
    rw [expTaylorPoly_five]
    simp only [poly5, smul_pow, smul_smul]
    have e2 : (1 / 2 : ℝ) * t ^ 2 = t ^ 2 / 2 := by ring
    have e3 : (1 / 6 : ℝ) * t ^ 3 = t ^ 3 / 6 := by ring
    have e4 : (1 / 24 : ℝ) * t ^ 4 = t ^ 4 / 24 := by ring
    rw [e2, e3, e4]
  let rem5 : ℝ → 𝔸 := fun t =>
    (t ^ 5 / 24) • (X * Y ^ 4 + X ^ 4 * Y) +
    (t ^ 5 / 12) • (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2) +
    (t ^ 6 / 48) • (X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2) +
    (t ^ 6 / 36) • (X ^ 3 * Y ^ 3) +
    (t ^ 7 / 144) • (X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3) +
    (t ^ 8 / 576) • (X ^ 4 * Y ^ 4)
  have hdiff : ∀ t : ℝ, expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t =
      rem5 t := by
    intro t
    rw [hpoly_eq X t, hpoly_eq Y t]
    simp only [poly5, prodTaylor₄, prodCoeff₁, prodCoeff₂, prodCoeff₃, prodCoeff₄, rem5]
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_add, smul_smul]
    have s11 : t * t = t ^ 2 := by ring
    simp only [s11, div_eq_inv_mul]
    norm_num
    module
  refine ⟨(1 / 24 : ℝ) * ‖X * Y ^ 4 + X ^ 4 * Y‖ +
      (1 / 12 : ℝ) * ‖X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2‖ +
      (1 / 48 : ℝ) * ‖X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2‖ +
      (1 / 36 : ℝ) * ‖X ^ 3 * Y ^ 3‖ +
      (1 / 144 : ℝ) * ‖X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3‖ +
      (1 / 576 : ℝ) * ‖X ^ 4 * Y ^ 4‖, by positivity, fun t ht => ?_⟩
  rw [hdiff t]
  have b1 := norm_smul_pow_le (c := 1 / 24) (Z := X * Y ^ 4 + X ^ 4 * Y) ht (by omega : 5 ≤ 5)
  have b2 := norm_smul_pow_le (c := 1 / 12) (Z := X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2)
    ht (by omega : 5 ≤ 5)
  have b3 := norm_smul_pow_le (c := 1 / 48) (Z := X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2)
    ht (by omega : 5 ≤ 6)
  have b4 := norm_smul_pow_le (c := 1 / 36) (Z := X ^ 3 * Y ^ 3) ht (by omega : 5 ≤ 6)
  have b5 := norm_smul_pow_le (c := 1 / 144) (Z := X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3)
    ht (by omega : 5 ≤ 7)
  have b6 := norm_smul_pow_le (c := 1 / 576) (Z := X ^ 4 * Y ^ 4) ht (by omega : 5 ≤ 8)
  have e1 : (1 / 24 * t ^ 5) • (X * Y ^ 4 + X ^ 4 * Y) =
      (t ^ 5 / 24) • (X * Y ^ 4 + X ^ 4 * Y) := by congr 1; ring
  have e2 : (1 / 12 * t ^ 5) • (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2) =
      (t ^ 5 / 12) • (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2) := by congr 1; ring
  have e3 : (1 / 48 * t ^ 6) • (X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2) =
      (t ^ 6 / 48) • (X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2) := by congr 1; ring
  have e4 : (1 / 36 * t ^ 6) • (X ^ 3 * Y ^ 3) =
      (t ^ 6 / 36) • (X ^ 3 * Y ^ 3) := by congr 1; ring
  have e5 : (1 / 144 * t ^ 7) • (X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3) =
      (t ^ 7 / 144) • (X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3) := by congr 1; ring
  have e6 : (1 / 576 * t ^ 8) • (X ^ 4 * Y ^ 4) =
      (t ^ 8 / 576) • (X ^ 4 * Y ^ 4) := by congr 1; ring
  rw [e1] at b1; rw [e2] at b2; rw [e3] at b3; rw [e4] at b4; rw [e5] at b5; rw [e6] at b6
  norm_num at b1 b2 b3 b4 b5 b6
  simp only [← smul_add] at b1 b2 b3 b5
  have hsum := norm_sum_six_le
    ((t ^ 5 / 24) • (X * Y ^ 4 + X ^ 4 * Y))
    ((t ^ 5 / 12) • (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2))
    ((t ^ 6 / 48) • (X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2))
    ((t ^ 6 / 36) • (X ^ 3 * Y ^ 3))
    ((t ^ 7 / 144) • (X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3))
    ((t ^ 8 / 576) • (X ^ 4 * Y ^ 4))
  change ‖(t ^ 5 / 24) • (X * Y ^ 4 + X ^ 4 * Y) +
      (t ^ 5 / 12) • (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2) +
      (t ^ 6 / 48) • (X ^ 2 * Y ^ 4 + X ^ 4 * Y ^ 2) +
      (t ^ 6 / 36) • (X ^ 3 * Y ^ 3) +
      (t ^ 7 / 144) • (X ^ 3 * Y ^ 4 + X ^ 4 * Y ^ 3) +
      (t ^ 8 / 576) • (X ^ 4 * Y ^ 4)‖ ≤ _
  linarith

/-- Explicit `O(|t| ^ 5)` norm bound comparing `exp(t • X) * exp(t • Y)` with `prodTaylor₄ X Y t`
for `|t| ≤ 1`. -/
theorem exists_norm_exp_mul_exp_sub_prodTaylor₄_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t‖ ≤ K * |t| ^ 5 := by
  rcases exists_norm_expTaylorPoly_mul_sub_prodTaylor₄_le X Y with ⟨K₀, hK₀, hpoly⟩
  let CX : ℝ := ‖X‖ ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp ‖X‖
  let CY : ℝ := ‖Y‖ ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp ‖Y‖
  let EY : ℝ := ‖(1 : 𝔸)‖ + ‖Y‖ * Real.exp ‖Y‖
  let PX : ℝ :=
    ‖(1 : 𝔸)‖ + ∑ k ∈ Finset.range 4, ((k + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 1)
  have hCX : 0 ≤ CX := by dsimp [CX]; positivity
  have hCY : 0 ≤ CY := by dsimp [CY]; positivity
  have hEY_nonneg : 0 ≤ EY := by dsimp [EY]; positivity
  have hPX : 0 ≤ PX :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => by positivity)
  refine ⟨CX * EY + PX * CY + K₀, by positivity, fun t ht => ?_⟩
  have hEX : ‖NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)‖ ≤ CX * |t| ^ 5 :=
    norm_exp_smul_sub_expTaylorPoly_le_of_abs_le_one 5 (by omega) X ht
  have hEY : ‖NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y)‖ ≤ CY * |t| ^ 5 :=
    norm_exp_smul_sub_expTaylorPoly_le_of_abs_le_one 5 (by omega) Y ht
  have hnorm_expY : ‖NormedSpace.exp (t • Y)‖ ≤ EY := by
    have h1 := norm_exp_smul_sub_expTaylorPoly_le_of_abs_le_one 1 (by omega) Y ht
    have hpoly1 : expTaylorPoly 1 (t • Y) = 1 := by
      simp [expTaylorPoly_def]
    have hle1 : ‖NormedSpace.exp (t • Y) - 1‖ ≤ ‖Y‖ * Real.exp ‖Y‖ := by
      rw [hpoly1] at h1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
      calc ‖NormedSpace.exp (t • Y) - 1‖ ≤ (‖Y‖ * Real.exp ‖Y‖) * |t| := h1
        _ ≤ (‖Y‖ * Real.exp ‖Y‖) * 1 :=
            mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        _ = ‖Y‖ * Real.exp ‖Y‖ := mul_one _
    calc ‖NormedSpace.exp (t • Y)‖
        = ‖(NormedSpace.exp (t • Y) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖NormedSpace.exp (t • Y) - 1‖ + ‖(1 : 𝔸)‖ := norm_add_le _ _
      _ ≤ EY := by dsimp [EY]; linarith
  have hnorm_polyX : ‖expTaylorPoly 5 (t • X)‖ ≤ PX := by
    rw [expTaylorPoly_def, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    calc ‖(∑ k ∈ Finset.range 4, ((k + 1).factorial : ℝ)⁻¹ • (t • X) ^ (k + 1)) + (1 : 𝔸)‖
        ≤ ‖∑ k ∈ Finset.range 4, ((k + 1).factorial : ℝ)⁻¹ • (t • X) ^ (k + 1)‖ + ‖(1 : 𝔸)‖ :=
          norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range 4, ‖((k + 1).factorial : ℝ)⁻¹ • (t • X) ^ (k + 1)‖) + ‖(1 : 𝔸)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (∑ k ∈ Finset.range 4, ((k + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 1)) + ‖(1 : 𝔸)‖ := by
          gcongr with k _
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hleX : |t| * ‖X‖ ≤ ‖X‖ := by
            calc |t| * ‖X‖ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg X)
              _ = ‖X‖ := one_mul _
          calc ‖(t • X) ^ (k + 1)‖ ≤ ‖t • X‖ ^ (k + 1) := norm_pow_le' (t • X) (by omega)
            _ ≤ ‖X‖ ^ (k + 1) := by
                rw [norm_smul, Real.norm_eq_abs]
                gcongr
      _ = PX := by dsimp [PX]; ring
  have hdecomp :
      NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t =
        (NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)) * NormedSpace.exp (t • Y) +
        expTaylorPoly 5 (t • X) * (NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y)) +
        (expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t) := by
    noncomm_ring
  rw [hdecomp]
  have t1 : ‖(NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)) * NormedSpace.exp (t • Y)‖ ≤
      (CX * EY) * |t| ^ 5 := by
    calc _ ≤ ‖NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)‖ * ‖NormedSpace.exp (t • Y)‖ :=
          norm_mul_le _ _
      _ ≤ (CX * |t| ^ 5) * EY :=
          mul_le_mul hEX hnorm_expY (norm_nonneg _) (by positivity)
      _ = (CX * EY) * |t| ^ 5 := by ring
  have t2 : ‖expTaylorPoly 5 (t • X) * (NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y))‖ ≤
      (PX * CY) * |t| ^ 5 := by
    calc _ ≤ ‖expTaylorPoly 5 (t • X)‖ * ‖NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y)‖ :=
          norm_mul_le _ _
      _ ≤ PX * (CY * |t| ^ 5) :=
          mul_le_mul hnorm_polyX hEY (norm_nonneg _) (by positivity)
      _ = (PX * CY) * |t| ^ 5 := by ring
  have t3 := hpoly t ht
  calc ‖(NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)) * NormedSpace.exp (t • Y) +
        expTaylorPoly 5 (t • X) * (NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y)) +
        (expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t)‖
      ≤ ‖(NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)) * NormedSpace.exp (t • Y) +
          expTaylorPoly 5 (t • X) * (NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y))‖ +
        ‖expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t‖ :=
        norm_add_le _ _
    _ ≤ ‖(NormedSpace.exp (t • X) - expTaylorPoly 5 (t • X)) * NormedSpace.exp (t • Y)‖ +
        ‖expTaylorPoly 5 (t • X) * (NormedSpace.exp (t • Y) - expTaylorPoly 5 (t • Y))‖ +
        ‖expTaylorPoly 5 (t • X) * expTaylorPoly 5 (t • Y) - prodTaylor₄ X Y t‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ (CX * EY + PX * CY + K₀) * |t| ^ 5 := by linarith

/-- Explicit `O(|t| ^ 5)` norm bound comparing `exp(t • M₁ + (t² / 2) • M₂ + (t³ / 12) • M₃)`
with `bchTaylor₄ M₁ M₂ M₃ t` for `|t| ≤ 1`. -/
theorem exists_norm_exp_bch_sub_bchTaylor₄_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (M₁ M₂ M₃ : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
        bchTaylor₄ M₁ M₂ M₃ t‖ ≤ K * |t| ^ 5 := by
  let U : ℝ → 𝔸 := fun t => t • M₁
  let Q : ℝ → 𝔸 := fun t => (1 / 2 : ℝ) • M₂ + (t / 12) • M₃
  let V : ℝ → 𝔸 := fun t => t ^ 2 • Q t
  let B : ℝ → 𝔸 := fun t => U t + V t
  have hB_eq : ∀ t : ℝ, t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃ = B t := by
    intro t
    simp only [B, U, V, Q, smul_add, smul_smul, add_assoc]
    congr 2 <;> congr 1 <;> ring
  let C_Q : ℝ := ‖M₂‖ / 2 + ‖M₃‖ / 12
  let C_B : ℝ := ‖M₁‖ + C_Q
  have hQ_norm : ∀ t : ℝ, |t| ≤ 1 → ‖Q t‖ ≤ C_Q := by
    intro t ht
    have h1 : ‖(1 / 2 : ℝ) • M₂‖ = ‖M₂‖ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have h2 : ‖(t / 12) • M₃‖ ≤ ‖M₃‖ / 12 := by
      have h := norm_smul_pow_le (c := 1 / 12) (Z := M₃) ht (by omega : 0 ≤ 1)
      have e : (1 / 12 * t ^ 1) • M₃ = (t / 12) • M₃ := by congr 1; ring
      rw [e] at h
      norm_num at h
      linarith
    calc ‖Q t‖ ≤ ‖(1 / 2 : ℝ) • M₂‖ + ‖(t / 12) • M₃‖ := norm_add_le _ _
      _ ≤ C_Q := by dsimp [C_Q]; linarith
  have hU_norm : ∀ t : ℝ, ‖U t‖ ≤ ‖M₁‖ * |t| := by
    intro t; rw [norm_smul, Real.norm_eq_abs]; ring_nf; exact le_rfl
  have hV_norm : ∀ t : ℝ, |t| ≤ 1 → ‖V t‖ ≤ C_Q * |t| ^ 2 := by
    intro t ht
    calc ‖V t‖ = |t| ^ 2 * ‖Q t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ |t| ^ 2 * C_Q := mul_le_mul_of_nonneg_left (hQ_norm t ht) (by positivity)
      _ = C_Q * |t| ^ 2 := by ring
  have hB_norm : ∀ t : ℝ, |t| ≤ 1 → ‖B t‖ ≤ C_B * |t| := by
    intro t ht
    have hV1 : ‖V t‖ ≤ C_Q * |t| := by
      calc ‖V t‖ ≤ C_Q * |t| ^ 2 := hV_norm t ht
        _ ≤ C_Q * |t| ^ 1 := mul_le_mul_of_nonneg_left
            (abs_pow_le_abs_pow_of_le_one ht (by omega : 1 ≤ 2)) (by positivity)
        _ = C_Q * |t| := by ring
    calc ‖B t‖ ≤ ‖U t‖ + ‖V t‖ := norm_add_le _ _
      _ ≤ C_B * |t| := by dsimp [C_B]; linarith [hU_norm t]
  have htail : ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp (B t) - expTaylorPoly 5 (B t)‖ ≤
        (C_B ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp C_B) * |t| ^ 5 := by
    intro t ht
    have hB_le : ‖B t‖ ≤ C_B := by
      calc ‖B t‖ ≤ C_B * |t| := hB_norm t ht
        _ ≤ C_B * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = C_B := mul_one _
    have hexp_le : Real.exp ‖B t‖ ≤ Real.exp C_B := Real.exp_le_exp.mpr hB_le
    calc ‖NormedSpace.exp (B t) - expTaylorPoly 5 (B t)‖
        ≤ ‖B t‖ ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp ‖B t‖ :=
          norm_exp_sub_expTaylorPoly_le 5 (by omega) (B t)
      _ ≤ (C_B * |t|) ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp C_B := by
          have h1 := hB_norm t ht
          gcongr
      _ = (C_B ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp C_B) * |t| ^ 5 := by
          rw [mul_pow]; ring
  let K₂ : ℝ := (1 / 48 : ℝ) * ‖M₂ * M₃ + M₃ * M₂‖ + (1 / 288 : ℝ) * ‖M₃ ^ 2‖
  let K₃ : ℝ := (1 / 72 : ℝ) * ‖M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2‖ +
    (1 / 2 : ℝ) * ‖M₁‖ * C_Q ^ 2 + (1 / 6 : ℝ) * C_Q ^ 3
  let K₄ : ℝ := (1 / 24 : ℝ) * (C_B ^ 3 * C_Q + C_B ^ 2 * C_Q * ‖M₁‖ +
    C_B * C_Q * ‖M₁‖ ^ 2 + C_Q * ‖M₁‖ ^ 3)
  refine ⟨C_B ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp C_B + K₂ + K₃ + K₄,
    by positivity, fun t ht => ?_⟩
  rw [hB_eq t]
  have h_deg2 :
      ‖(1 / 2 : ℝ) • B t ^ 2 -
        ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
          (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2))‖ ≤ K₂ * |t| ^ 5 := by
    have h_id :
        (1 / 2 : ℝ) • B t ^ 2 -
          ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
            (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2)) =
          (t ^ 5 / 48) • (M₂ * M₃ + M₃ * M₂) + (t ^ 6 / 288) • M₃ ^ 2 := by
      simp only [B, U, V, Q, sq, add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_add, smul_smul]
      have s11 : t * t = t ^ 2 := by ring
      simp only [s11, div_eq_inv_mul]
      norm_num
      module
    rw [h_id]
    have b1 := norm_smul_pow_le (c := 1 / 48) (Z := M₂ * M₃ + M₃ * M₂) ht (by omega : 5 ≤ 5)
    have b2 := norm_smul_pow_le (c := 1 / 288) (Z := M₃ ^ 2) ht (by omega : 5 ≤ 6)
    have e1 : (1 / 48 * t ^ 5) • (M₂ * M₃ + M₃ * M₂) = (t ^ 5 / 48) • (M₂ * M₃ + M₃ * M₂) := by
      congr 1; ring
    have e2 : (1 / 288 * t ^ 6) • M₃ ^ 2 = (t ^ 6 / 288) • M₃ ^ 2 := by congr 1; ring
    rw [e1] at b1; rw [e2] at b2
    norm_num at b1 b2
    simp only [← smul_add] at b1
    calc ‖(t ^ 5 / 48) • (M₂ * M₃ + M₃ * M₂) + (t ^ 6 / 288) • M₃ ^ 2‖
        ≤ ‖(t ^ 5 / 48) • (M₂ * M₃ + M₃ * M₂)‖ + ‖(t ^ 6 / 288) • M₃ ^ 2‖ := norm_add_le _ _
      _ ≤ K₂ * |t| ^ 5 := by dsimp [K₂]; linarith
  have h_deg3 :
      ‖(1 / 6 : ℝ) • B t ^ 3 -
        ((t ^ 3 / 6) • M₁ ^ 3 + (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2))‖ ≤
        K₃ * |t| ^ 5 := by
    have h_id :
        (1 / 6 : ℝ) • B t ^ 3 -
          ((t ^ 3 / 6) • M₁ ^ 3 + (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2)) =
          (t ^ 5 / 72) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) +
          (1 / 6 : ℝ) • (U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t) +
          (1 / 6 : ℝ) • V t ^ 3 := by
      have hB3 : B t ^ 3 =
          U t ^ 3 + (U t ^ 2 * V t + U t * V t * U t + V t * U t ^ 2) +
          (U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t) + V t ^ 3 := by
        simp only [B, pow_succ, pow_zero, one_mul]
        noncomm_ring
      have hUV : U t ^ 2 * V t + U t * V t * U t + V t * U t ^ 2 =
          (t ^ 4 / 2) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2) +
          (t ^ 5 / 12) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) := by
        simp only [U, V, Q, sq, add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          smul_add, smul_smul]
        simp only [div_eq_inv_mul]
        norm_num
        module
      have hU3 : U t ^ 3 = t ^ 3 • M₁ ^ 3 := by
        simp only [U, smul_pow]
      rw [hB3, hU3, hUV]
      simp only [smul_add, smul_smul]
      norm_num
      module
    rw [h_id]
    have b1 := norm_smul_pow_le (c := 1 / 72)
      (Z := M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) ht (by omega : 5 ≤ 5)
    have e1 : (1 / 72 * t ^ 5) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) =
        (t ^ 5 / 72) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) := by congr 1; ring
    rw [e1] at b1
    norm_num at b1
    simp only [← smul_add] at b1
    have hU := hU_norm t
    have hV := hV_norm t ht
    have b2 : ‖(1 / 6 : ℝ) • (U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t)‖ ≤
        ((1 / 2 : ℝ) * ‖M₁‖ * C_Q ^ 2) * |t| ^ 5 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have n1 : ‖U t * V t ^ 2‖ ≤ ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by
        calc ‖U t * V t ^ 2‖ ≤ ‖U t‖ * ‖V t ^ 2‖ := norm_mul_le _ _
          _ ≤ ‖U t‖ * ‖V t‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (norm_nonneg _)
          _ ≤ (‖M₁‖ * |t|) * (C_Q * |t| ^ 2) ^ 2 := by gcongr
          _ = ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by ring
      have n2 : ‖V t * U t * V t‖ ≤ ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by
        calc ‖V t * U t * V t‖ ≤ ‖V t * U t‖ * ‖V t‖ := norm_mul_le _ _
          _ ≤ (‖V t‖ * ‖U t‖) * ‖V t‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((C_Q * |t| ^ 2) * (‖M₁‖ * |t|)) * (C_Q * |t| ^ 2) := by gcongr
          _ = ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by ring
      have n3 : ‖V t ^ 2 * U t‖ ≤ ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by
        calc ‖V t ^ 2 * U t‖ ≤ ‖V t ^ 2‖ * ‖U t‖ := norm_mul_le _ _
          _ ≤ ‖V t‖ ^ 2 * ‖U t‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le' _ (by omega)) (norm_nonneg _)
          _ ≤ (C_Q * |t| ^ 2) ^ 2 * (‖M₁‖ * |t|) := by gcongr
          _ = ‖M₁‖ * C_Q ^ 2 * |t| ^ 5 := by ring
      have nsum : ‖U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t‖ ≤
          ‖U t * V t ^ 2‖ + ‖V t * U t * V t‖ + ‖V t ^ 2 * U t‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      linarith
    have b3 : ‖(1 / 6 : ℝ) • V t ^ 3‖ ≤ ((1 / 6 : ℝ) * C_Q ^ 3) * |t| ^ 5 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have ht65 : |t| ^ 6 ≤ |t| ^ 5 := abs_pow_le_abs_pow_of_le_one ht (by omega : 5 ≤ 6)
      calc (1 / 6 : ℝ) * ‖V t ^ 3‖ ≤ (1 / 6 : ℝ) * ‖V t‖ ^ 3 :=
            mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by norm_num)
        _ ≤ (1 / 6 : ℝ) * (C_Q * |t| ^ 2) ^ 3 := by gcongr
        _ = ((1 / 6 : ℝ) * C_Q ^ 3) * |t| ^ 6 := by ring
        _ ≤ ((1 / 6 : ℝ) * C_Q ^ 3) * |t| ^ 5 := mul_le_mul_of_nonneg_left ht65 (by positivity)
    calc ‖(t ^ 5 / 72) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2) +
          (1 / 6 : ℝ) • (U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t) +
          (1 / 6 : ℝ) • V t ^ 3‖
        ≤ ‖(t ^ 5 / 72) • (M₁ ^ 2 * M₃ + M₁ * M₃ * M₁ + M₃ * M₁ ^ 2)‖ +
          ‖(1 / 6 : ℝ) • (U t * V t ^ 2 + V t * U t * V t + V t ^ 2 * U t)‖ +
          ‖(1 / 6 : ℝ) • V t ^ 3‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ K₃ * |t| ^ 5 := by dsimp [K₃]; linarith
  have h_deg4 :
      ‖(1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4‖ ≤ K₄ * |t| ^ 5 := by
    have h_id :
        (1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4 =
          (1 / 24 : ℝ) • (B t ^ 3 * V t + B t ^ 2 * V t * U t +
            B t * V t * U t ^ 2 + V t * U t ^ 3) := by
      have hU4 : (t ^ 4 / 24) • M₁ ^ 4 = (1 / 24 : ℝ) • U t ^ 4 := by
        simp only [U, smul_pow, smul_smul]; congr 1; ring
      have hdiff4 : B t ^ 4 - U t ^ 4 =
          B t ^ 3 * V t + B t ^ 2 * V t * U t + B t * V t * U t ^ 2 + V t * U t ^ 3 := by
        simp only [B, pow_succ, pow_zero, one_mul]
        noncomm_ring
      rw [hU4, ← smul_sub, hdiff4]
    rw [h_id, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hB := hB_norm t ht
    have hU := hU_norm t
    have hV := hV_norm t ht
    have n1 : ‖B t ^ 3 * V t‖ ≤ (C_B ^ 3 * C_Q) * |t| ^ 5 := by
      calc ‖B t ^ 3 * V t‖ ≤ ‖B t ^ 3‖ * ‖V t‖ := norm_mul_le _ _
        _ ≤ ‖B t‖ ^ 3 * ‖V t‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' _ (by omega)) (norm_nonneg _)
        _ ≤ (C_B * |t|) ^ 3 * (C_Q * |t| ^ 2) := by gcongr
        _ = (C_B ^ 3 * C_Q) * |t| ^ 5 := by ring
    have n2 : ‖B t ^ 2 * V t * U t‖ ≤ (C_B ^ 2 * C_Q * ‖M₁‖) * |t| ^ 5 := by
      calc ‖B t ^ 2 * V t * U t‖ ≤ ‖B t ^ 2 * V t‖ * ‖U t‖ := norm_mul_le _ _
        _ ≤ (‖B t ^ 2‖ * ‖V t‖) * ‖U t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖B t‖ ^ 2 * ‖V t‖) * ‖U t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_pow_le' _ (by omega)) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ ((C_B * |t|) ^ 2 * (C_Q * |t| ^ 2)) * (‖M₁‖ * |t|) := by gcongr
        _ = (C_B ^ 2 * C_Q * ‖M₁‖) * |t| ^ 5 := by ring
    have n3 : ‖B t * V t * U t ^ 2‖ ≤ (C_B * C_Q * ‖M₁‖ ^ 2) * |t| ^ 5 := by
      calc ‖B t * V t * U t ^ 2‖ ≤ ‖B t * V t‖ * ‖U t ^ 2‖ := norm_mul_le _ _
        _ ≤ (‖B t‖ * ‖V t‖) * ‖U t‖ ^ 2 :=
            mul_le_mul (norm_mul_le _ _) (norm_pow_le' _ (by omega)) (norm_nonneg _) (by positivity)
        _ ≤ ((C_B * |t|) * (C_Q * |t| ^ 2)) * (‖M₁‖ * |t|) ^ 2 := by gcongr
        _ = (C_B * C_Q * ‖M₁‖ ^ 2) * |t| ^ 5 := by ring
    have n4 : ‖V t * U t ^ 3‖ ≤ (C_Q * ‖M₁‖ ^ 3) * |t| ^ 5 := by
      calc ‖V t * U t ^ 3‖ ≤ ‖V t‖ * ‖U t ^ 3‖ := norm_mul_le _ _
        _ ≤ ‖V t‖ * ‖U t‖ ^ 3 :=
            mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (norm_nonneg _)
        _ ≤ (C_Q * |t| ^ 2) * (‖M₁‖ * |t|) ^ 3 := by gcongr
        _ = (C_Q * ‖M₁‖ ^ 3) * |t| ^ 5 := by ring
    have nsum : ‖B t ^ 3 * V t + B t ^ 2 * V t * U t + B t * V t * U t ^ 2 + V t * U t ^ 3‖ ≤
        ‖B t ^ 3 * V t‖ + ‖B t ^ 2 * V t * U t‖ + ‖B t * V t * U t ^ 2‖ + ‖V t * U t ^ 3‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) _)
    dsimp [K₄]
    linarith
  have hpoly_split :
      expTaylorPoly 5 (B t) - bchTaylor₄ M₁ M₂ M₃ t =
        ((1 / 2 : ℝ) • B t ^ 2 -
          ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
            (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2))) +
        ((1 / 6 : ℝ) • B t ^ 3 -
          ((t ^ 3 / 6) • M₁ ^ 3 + (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2))) +
        ((1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4) := by
    rw [expTaylorPoly_five]
    have hV_expand : V t = (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃ := by
      simp only [V, Q, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
    have hB_expand : B t = t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃ := by
      simp only [B, U, hV_expand, add_assoc]
    rw [hB_expand]
    simp only [bchTaylor₄, smul_add, smul_smul]
    norm_num
    module
  have hsum3 : ‖expTaylorPoly 5 (B t) - bchTaylor₄ M₁ M₂ M₃ t‖ ≤
      (K₂ + K₃ + K₄) * |t| ^ 5 := by
    rw [hpoly_split]
    calc ‖((1 / 2 : ℝ) • B t ^ 2 -
            ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
              (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2))) +
          ((1 / 6 : ℝ) • B t ^ 3 -
            ((t ^ 3 / 6) • M₁ ^ 3 +
              (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2))) +
          ((1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4)‖
        ≤ ‖((1 / 2 : ℝ) • B t ^ 2 -
              ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
                (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2))) +
            ((1 / 6 : ℝ) • B t ^ 3 -
              ((t ^ 3 / 6) • M₁ ^ 3 +
                (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2)))‖ +
          ‖(1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4‖ := norm_add_le _ _
      _ ≤ ‖(1 / 2 : ℝ) • B t ^ 2 -
              ((t ^ 2 / 2) • M₁ ^ 2 + (t ^ 3 / 4) • (M₁ * M₂ + M₂ * M₁) +
                (t ^ 4 / 24) • (M₁ * M₃ + M₃ * M₁ + (3 : ℝ) • M₂ ^ 2))‖ +
            ‖(1 / 6 : ℝ) • B t ^ 3 -
              ((t ^ 3 / 6) • M₁ ^ 3 +
                (t ^ 4 / 12) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2))‖ +
            ‖(1 / 24 : ℝ) • B t ^ 4 - (t ^ 4 / 24) • M₁ ^ 4‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (K₂ + K₃ + K₄) * |t| ^ 5 := by linarith
  have hsplit : NormedSpace.exp (B t) - bchTaylor₄ M₁ M₂ M₃ t =
      (NormedSpace.exp (B t) - expTaylorPoly 5 (B t)) +
        (expTaylorPoly 5 (B t) - bchTaylor₄ M₁ M₂ M₃ t) := by
    abel
  calc ‖NormedSpace.exp (B t) - bchTaylor₄ M₁ M₂ M₃ t‖
      ≤ ‖NormedSpace.exp (B t) - expTaylorPoly 5 (B t)‖ +
        ‖expTaylorPoly 5 (B t) - bchTaylor₄ M₁ M₂ M₃ t‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (C_B ^ 5 / (Nat.factorial 5 : ℝ) * Real.exp C_B + K₂ + K₃ + K₄) * |t| ^ 5 := by
        have ht1 := htail t ht
        linarith

/-- Third-order Baker–Campbell–Hausdorff approximation error bound:
`‖exp(t • X) * exp(t • Y) - exp(t • M₁ + (t² / 2) • M₂ + (t³ / 12) • M₃)‖ ≤ K * |t| ^ 4`
for `|t| ≤ 1` in any complete normed `ℝ`-algebra. -/
theorem exists_norm_exp_mul_exp_sub_bch_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
        NormedSpace.exp (t • (X + Y) + (t ^ 2 / 2) • commutator X Y +
          (t ^ 3 / 12) • commutator (X - Y) (commutator X Y))‖ ≤ K * |t| ^ 4 := by
  set M₁ : 𝔸 := X + Y
  set M₂ : 𝔸 := commutator X Y
  set M₃ : 𝔸 := commutator (X - Y) (commutator X Y)
  rcases exists_norm_exp_mul_exp_sub_prodTaylor₄_le X Y with ⟨K₁, hK₁, hP⟩
  rcases exists_norm_exp_bch_sub_bchTaylor₄_le M₁ M₂ M₃ with ⟨K₂, hK₂, hB⟩
  let D₄ : 𝔸 :=
    M₁ ^ 4 + (M₁ * M₃ + M₃ * M₁) + (3 : ℝ) • M₂ ^ 2 +
      (2 : ℝ) • (M₁ ^ 2 * M₂ + M₁ * M₂ * M₁ + M₂ * M₁ ^ 2)
  have hpoly_diff : ∀ t : ℝ,
      prodTaylor₄ X Y t - bchTaylor₄ M₁ M₂ M₃ t = (t ^ 4 / 24) • (prodCoeff₄ X Y - D₄) := by
    intro t
    simp only [prodTaylor₄, bchTaylor₄, D₄]
    have hc1 : prodCoeff₁ X Y = M₁ := rfl
    have hc2 : prodCoeff₂ X Y = M₁ ^ 2 + M₂ := (bch_coeff₂_eq X Y).symm
    have hc3 : prodCoeff₃ X Y =
        M₁ ^ 3 + (3 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁) + (1 / 2 : ℝ) • M₃ :=
      (bch_coeff₃_eq X Y).symm
    rw [hc1, hc2, hc3]
    simp only [smul_sub]
    abel
  refine ⟨K₁ + K₂ + (1 / 24 : ℝ) * ‖prodCoeff₄ X Y - D₄‖, by positivity, fun t ht => ?_⟩
  have hsplit :
      NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
        NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) =
      (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t) +
      (prodTaylor₄ X Y t - bchTaylor₄ M₁ M₂ M₃ t) -
      (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
        bchTaylor₄ M₁ M₂ M₃ t) := by
    abel
  have hp5 := hP t ht
  have hb5 := hB t ht
  have ht54 : |t| ^ 5 ≤ |t| ^ 4 := abs_pow_le_abs_pow_of_le_one ht (by omega : 4 ≤ 5)
  have hp4 : ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t‖ ≤
      K₁ * |t| ^ 4 :=
    hp5.trans (mul_le_mul_of_nonneg_left ht54 hK₁)
  have hb4 : ‖NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
      bchTaylor₄ M₁ M₂ M₃ t‖ ≤ K₂ * |t| ^ 4 :=
    hb5.trans (mul_le_mul_of_nonneg_left ht54 hK₂)
  have h4 := norm_smul_pow_le (c := 1 / 24) (Z := prodCoeff₄ X Y - D₄) ht (by omega : 4 ≤ 4)
  have e4 : (1 / 24 * t ^ 4) • (prodCoeff₄ X Y - D₄) = (t ^ 4 / 24) • (prodCoeff₄ X Y - D₄) := by
    congr 1; ring
  rw [e4] at h4
  norm_num at h4
  calc ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
        NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃)‖
      ≤ ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t +
          (prodTaylor₄ X Y t - bchTaylor₄ M₁ M₂ M₃ t)‖ +
        ‖NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
          bchTaylor₄ M₁ M₂ M₃ t‖ := by
        rw [hsplit]
        exact norm_sub_le _ _
    _ ≤ ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t‖ +
        ‖prodTaylor₄ X Y t - bchTaylor₄ M₁ M₂ M₃ t‖ +
        ‖NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
          bchTaylor₄ M₁ M₂ M₃ t‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ (K₁ + K₂ + (1 / 24 : ℝ) * ‖prodCoeff₄ X Y - D₄‖) * |t| ^ 4 := by
        rw [hpoly_diff t]
        linarith

/-- Fourth-order trace cancellation theorem (Footnote [26] of `arXiv:2506.14609v1`):
for real square matrices `X, Y : Matrix V V ℝ`, the traces of `exp(t • X) * exp(t • Y)`
and `exp(t • M₁ + (t² / 2) • M₂ + (t³ / 12) • M₃)` agree through order `t⁴`
(error `≤ K * |t| ^ 5`). -/
theorem exists_abs_trace_exp_mul_exp_sub_bch_le {V : Type*} [Fintype V] [DecidableEq V]
    (X Y : Matrix V V ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      |Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) -
        Matrix.trace (NormedSpace.exp (t • (X + Y) + (t ^ 2 / 2) • commutator X Y +
          (t ^ 3 / 12) • commutator (X - Y) (commutator X Y)))| ≤ K * |t| ^ 5 := by
  open scoped Matrix.Norms.Operator in
  set M₁ : Matrix V V ℝ := X + Y
  set M₂ : Matrix V V ℝ := commutator X Y
  set M₃ : Matrix V V ℝ := commutator (X - Y) (commutator X Y)
  rcases exists_norm_exp_mul_exp_sub_prodTaylor₄_le X Y with ⟨K₁, hK₁, hP⟩
  rcases exists_norm_exp_bch_sub_bchTaylor₄_le M₁ M₂ M₃ with ⟨K₂, hK₂, hB⟩
  have htrace_poly : ∀ t : ℝ,
      Matrix.trace (prodTaylor₄ X Y t) = Matrix.trace (bchTaylor₄ M₁ M₂ M₃ t) := by
    intro t
    have hc1 : prodCoeff₁ X Y = M₁ := rfl
    have hc2 : prodCoeff₂ X Y = M₁ ^ 2 + M₂ := (bch_coeff₂_eq X Y).symm
    have hc3 : prodCoeff₃ X Y =
        M₁ ^ 3 + (3 / 2 : ℝ) • (M₁ * M₂ + M₂ * M₁) + (1 / 2 : ℝ) • M₃ :=
      (bch_coeff₃_eq X Y).symm
    simp only [prodTaylor₄, bchTaylor₄, hc1, hc2, hc3, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    congr 1
    have htr4 :
        Matrix.trace (prodCoeff₄ X Y) =
          Matrix.trace (M₁ ^ 4) +
            (Matrix.trace (M₁ * M₃) + Matrix.trace (M₃ * M₁)) +
            3 * Matrix.trace (M₂ ^ 2) +
            2 * (Matrix.trace (M₁ ^ 2 * M₂) + Matrix.trace (M₁ * M₂ * M₁) +
              Matrix.trace (M₂ * M₁ ^ 2)) := by
      have hM₁M₃ : Matrix.trace (M₃ * M₁) = Matrix.trace (M₁ * M₃) :=
        Matrix.trace_mul_comm M₃ M₁
      have h1 : Matrix.trace (M₁ * M₂ * M₁) = Matrix.trace (M₁ ^ 2 * M₂) := by
        calc Matrix.trace (M₁ * M₂ * M₁)
            = Matrix.trace ((M₁ * M₁) * M₂) := Matrix.trace_mul_cycle M₁ M₂ M₁
          _ = Matrix.trace (M₁ ^ 2 * M₂) := by rw [sq]
      have h2 : Matrix.trace (M₂ * M₁ ^ 2) = Matrix.trace (M₁ ^ 2 * M₂) :=
        Matrix.trace_mul_comm M₂ (M₁ ^ 2)
      have hzero : Matrix.trace (M₁ ^ 2 * M₂) = 0 := by
        have hexp : (X + Y) ^ 2 * commutator X Y =
            X * (X * (X * Y)) - X * (X * (Y * X)) + X * (Y * (X * Y)) - X * (Y * (Y * X)) +
            Y * (X * (X * Y)) - Y * (X * (Y * X)) + Y * (Y * (X * Y)) - Y * (Y * (Y * X)) := by
          simp only [commutator_apply, sq]
          noncomm_ring
        change Matrix.trace ((X + Y) ^ 2 * commutator X Y) = 0
        rw [hexp]
        simp only [Matrix.trace_sub, Matrix.trace_add]
        have c1 : Matrix.trace (X * (X * (Y * X))) = Matrix.trace (X * (X * (X * Y))) := by
          calc Matrix.trace (X * (X * (Y * X)))
              = Matrix.trace ((X * X) * Y * X) := by simp only [mul_assoc]
            _ = Matrix.trace ((X * (X * X)) * Y) := Matrix.trace_mul_cycle (X * X) Y X
            _ = Matrix.trace (X * (X * (X * Y))) := by simp only [mul_assoc]
        have c2 : Matrix.trace (X * (Y * (Y * X))) = Matrix.trace (Y * (Y * (X * X))) := by
          calc Matrix.trace (X * (Y * (Y * X)))
              = Matrix.trace (X * (Y * Y) * X) := by simp only [mul_assoc]
            _ = Matrix.trace (X * X * (Y * Y)) := Matrix.trace_mul_cycle X (Y * Y) X
            _ = Matrix.trace ((Y * Y) * (X * X)) := Matrix.trace_mul_comm (X * X) (Y * Y)
            _ = Matrix.trace (Y * (Y * (X * X))) := by simp only [mul_assoc]
        have c3 : Matrix.trace (Y * (X * (X * Y))) = Matrix.trace (Y * (Y * (X * X))) := by
          calc Matrix.trace (Y * (X * (X * Y)))
              = Matrix.trace (Y * (X * X) * Y) := by simp only [mul_assoc]
            _ = Matrix.trace (Y * Y * (X * X)) := Matrix.trace_mul_cycle Y (X * X) Y
            _ = Matrix.trace (Y * (Y * (X * X))) := by simp only [mul_assoc]
        have c4 : Matrix.trace (Y * (X * (Y * X))) = Matrix.trace (X * (Y * (X * Y))) := by
          calc Matrix.trace (Y * (X * (Y * X)))
              = Matrix.trace (((Y * X) * Y) * X) := by simp only [mul_assoc]
            _ = Matrix.trace ((X * (Y * X)) * Y) := Matrix.trace_mul_cycle (Y * X) Y X
            _ = Matrix.trace (X * (Y * (X * Y))) := by simp only [mul_assoc]
        have c5 : Matrix.trace (Y * (Y * (X * Y))) = Matrix.trace (Y * (Y * (Y * X))) := by
          calc Matrix.trace (Y * (Y * (X * Y)))
              = Matrix.trace ((Y * Y) * X * Y) := by simp only [mul_assoc]
            _ = Matrix.trace (Y * (Y * Y) * X) := Matrix.trace_mul_cycle (Y * Y) X Y
            _ = Matrix.trace (Y * (Y * (Y * X))) := by simp only [mul_assoc]
        linarith
      rw [hM₁M₃, h1, h2, hzero]
      dsimp [M₁, M₂, M₃]
      ring_nf
      linarith [trace_bch_coeff₄_eq X Y]
    rw [htr4]
  have htrace_norm : ∀ Z : Matrix V V ℝ, |Matrix.trace Z| ≤ (Fintype.card V : ℝ) * ‖Z‖ := by
    intro Z
    rw [Matrix.trace]
    calc |∑ j : V, Z j j| ≤ ∑ j : V, |Z j j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : V, ‖Z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Real.norm_eq_abs]
          exact Matrix.norm_apply_le_linfty_opNorm Z j j
      _ = (Fintype.card V : ℝ) * ‖Z‖ := by simp
  refine ⟨(Fintype.card V : ℝ) * (K₁ + K₂), by positivity, fun t ht => ?_⟩
  have hsplit :
      Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) -
        Matrix.trace (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃)) =
      Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t) -
        Matrix.trace (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
          bchTaylor₄ M₁ M₂ M₃ t) := by
    simp only [Matrix.trace_sub, htrace_poly t]
    ring
  rw [hsplit]
  have b1 := htrace_norm (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t)
  have b2 := htrace_norm (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
    bchTaylor₄ M₁ M₂ M₃ t)
  have hp := hP t ht
  have hb := hB t ht
  have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have b1' : |Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
      prodTaylor₄ X Y t)| ≤ (Fintype.card V : ℝ) * (K₁ * |t| ^ 5) :=
    b1.trans (mul_le_mul_of_nonneg_left hp hV_nonneg)
  have b2' : |Matrix.trace (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
      bchTaylor₄ M₁ M₂ M₃ t)| ≤ (Fintype.card V : ℝ) * (K₂ * |t| ^ 5) :=
    b2.trans (mul_le_mul_of_nonneg_left hb hV_nonneg)
  calc |Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t) -
        Matrix.trace (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
          bchTaylor₄ M₁ M₂ M₃ t)|
      ≤ |Matrix.trace (NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - prodTaylor₄ X Y t)| +
        |Matrix.trace (NormedSpace.exp (t • M₁ + (t ^ 2 / 2) • M₂ + (t ^ 3 / 12) • M₃) -
          bchTaylor₄ M₁ M₂ M₃ t)| := abs_sub _ _
    _ ≤ (Fintype.card V : ℝ) * (K₁ + K₂) * |t| ^ 5 := by linarith

end ProductAndBCHTaylorBounds

end Papers.arxiv_2506_14609

end
