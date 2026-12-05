module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Staggered Finite Differences and Cyclic Pentadiagonal Jacobian Schur Complement

This module formalizes Appendix A (`sec:computational_cost`, equation `(A.1)` `\label{eqn:jacobian}`
and `fig:jacobian_sparsity`, lines 443–459) of Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes,
*Non-linear estimators for the observation and stabilisation of falling liquid films*
(`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `staggeredForwardDiff`, `staggeredBackwardDiff`, `periodicCentralDiff1`,
  `periodicCentralDiff2`: uniform periodic grid (`ZMod n`) and half-grid staggered
  finite-difference matrices (`Matrix.circulant`), proving `periodicCentralDiff2 =
  staggeredBackwardDiff * staggeredForwardDiff` and transpose skew-symmetry/symmetry.
- `schurComplement`, `blockJacobianInvCandidate`, `fromBlocks_one₁₁_mul_inv_formula`,
  `isUnit_fromBlocks_one₁₁_iff`: Crank–Nicolson implicit Newton Jacobian
  `J = Matrix.fromBlocks 1 J_zw J_wz J_ww` (`eqn:jacobian`) with `J_zz = 1`, explicit blockwise
  inverse formula, and equivalence of invertibility with the Schur complement
  `S = J_ww - J_wz * J_zw`.
- `IsCirculantZMod`, `HasCyclicBandwidth`, `isCirculantZMod_schurComplement`,
  `hasCyclicBandwidth_schurComplement`: proof that when `J_zw` and `J_wz` have cyclic bandwidth
  `≤ 1` and `J_ww` has cyclic bandwidth `≤ 2`, the Schur complement `S = J_ww - J_wz * J_zw` is
  **cyclic, circulant, and pentadiagonal**, enabling `O(n)` inversion.

## Source correspondence (`article-arxiv.tex`, Appendix A, lines 443–459)

- `sec:computational_cost` (equation `(A.1)`): `staggeredForwardDiff`, `staggeredBackwardDiff`,
  `periodicCentralDiff1`, `periodicCentralDiff2`, `schurComplement`,
  `fromBlocks_one₁₁_mul_inv_formula`, `isUnit_fromBlocks_one₁₁_iff`,
  `isCirculantZMod_schurComplement`, `hasCyclicBandwidth_schurComplement`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. Periodic and Staggered Half-Grid Finite Differences on `ZMod n` -/

section StaggeredFiniteDifferences

/-- Staggered forward difference matrix `(δ⁺ v)_i = (v_{i+1} - v_i) / Δx` on `ZMod n` mapping
cell-centered heights `z_i` to half-grid locations `x_{i+1/2}`. -/
def staggeredForwardDiff (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    if k = 0 then -1 / Δx else if k = -1 then 1 / Δx else 0

theorem staggeredForwardDiff_def (n : ℕ) (Δx : ℝ) :
    staggeredForwardDiff n Δx = Matrix.circulant fun k : ZMod n ↦
      if k = 0 then -1 / Δx else if k = -1 then 1 / Δx else 0 := by rfl

/-- Staggered backward difference matrix `(δ⁻ w)_i = (w_i - w_{i-1}) / Δx` on `ZMod n` mapping
half-grid fluxes `w_{i+1/2}` back to cell centers `x_i`. -/
def staggeredBackwardDiff (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    if k = 0 then 1 / Δx else if k = 1 then -1 / Δx else 0

theorem staggeredBackwardDiff_def (n : ℕ) (Δx : ℝ) :
    staggeredBackwardDiff n Δx = Matrix.circulant fun k : ZMod n ↦
      if k = 0 then 1 / Δx else if k = 1 then -1 / Δx else 0 := by rfl

/-- Second-order periodic central first derivative `(D₁ v)_i = (v_{i+1} - v_{i-1}) / (2 Δx)`. -/
def periodicCentralDiff1 (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    (if k = -1 then 1 / (2 * Δx) else 0) - (if k = 1 then 1 / (2 * Δx) else 0)

theorem periodicCentralDiff1_def (n : ℕ) (Δx : ℝ) :
    periodicCentralDiff1 n Δx = Matrix.circulant fun k : ZMod n ↦
      (if k = -1 then 1 / (2 * Δx) else 0) - (if k = 1 then 1 / (2 * Δx) else 0) := by rfl

/-- Second-order periodic central second derivative
`(D₂ v)_i = (v_{i+1} - 2 v_i + v_{i-1}) / Δx^2`. -/
def periodicCentralDiff2 (n : ℕ) (Δx : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.circulant fun k : ZMod n ↦
    (if k = 0 then -2 / Δx ^ 2 else 0) +
      (if k = 1 then 1 / Δx ^ 2 else 0) +
      (if k = -1 then 1 / Δx ^ 2 else 0)

theorem periodicCentralDiff2_def (n : ℕ) (Δx : ℝ) :
    periodicCentralDiff2 n Δx = Matrix.circulant fun k : ZMod n ↦
      (if k = 0 then -2 / Δx ^ 2 else 0) +
        (if k = 1 then 1 / Δx ^ 2 else 0) +
        (if k = -1 then 1 / Δx ^ 2 else 0) := by rfl

private lemma zmod_one_ne_zero {n : ℕ} (hn : 1 < n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  let : Fact (1 < n) := ⟨hn⟩
  rw [ZMod.val_one, ZMod.val_zero] at hval
  exact one_ne_zero hval

/-- Action of `staggeredForwardDiff` on a periodic grid vector `v : ZMod n → ℝ`. -/
theorem staggeredForwardDiff_mulVec {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) (v : ZMod n → ℝ)
    (i : ZMod n) :
    (staggeredForwardDiff n Δx).mulVec v i = (v (i + 1) - v i) / Δx := by
  have h10 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hm10 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h10
  have hne : i ≠ i + 1 := by
    intro h
    apply h10
    have := congrArg (· - i) h
    simpa using this.symm
  simp only [staggeredForwardDiff, Matrix.circulant, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub1 : (i - (i + 1) : ZMod n) = -1 := by ring
  rw [Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_univ i) (Finset.mem_univ (i + 1)) hne]
  · simp [sub_self, hsub1, hm10]
    ring
  · rintro j _ ⟨hji, hj1⟩
    have hsub0 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
    have hsubm1 : i - j ≠ -1 := by
      intro heq
      apply hj1
      calc j = i - (i - j) := (sub_sub_cancel i j).symm
        _ = i - (-1) := by rw [heq]
        _ = i + 1 := sub_neg_eq_add i 1
    simp [hsub0, hsubm1]

/-- Action of `staggeredBackwardDiff` on a staggered grid vector `w : ZMod n → ℝ`. -/
theorem staggeredBackwardDiff_mulVec {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) (w : ZMod n → ℝ)
    (i : ZMod n) :
    (staggeredBackwardDiff n Δx).mulVec w i = (w i - w (i - 1)) / Δx := by
  have h10 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero hn
  have hne : i ≠ i - 1 := by
    intro h
    apply h10
    have := congrArg (i - ·) h
    simpa using this.symm
  simp only [staggeredBackwardDiff, Matrix.circulant, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub1 : (i - (i - 1) : ZMod n) = 1 := by ring
  rw [Finset.sum_eq_add_of_mem i (i - 1) (Finset.mem_univ i) (Finset.mem_univ (i - 1)) hne]
  · simp [sub_self, hsub1, h10]
    ring
  · rintro j _ ⟨hji, hj1⟩
    have hsub0 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
    have hsub1' : i - j ≠ 1 := by
      intro heq
      apply hj1
      calc j = i - (i - j) := (sub_sub_cancel i j).symm
        _ = i - 1 := by rw [heq]
    simp [hsub0, hsub1']

/-- **Staggered factorization of the periodic second derivative (`sec:computational_cost`):**
applying `staggeredForwardDiff` followed by `staggeredBackwardDiff` recovers
`periodicCentralDiff2` on `ZMod n` (`1 < n`). -/
theorem staggeredBackwardDiff_mul_staggeredForwardDiff {n : ℕ} [NeZero n] (hn : 1 < n) (Δx : ℝ) :
    staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx = periodicCentralDiff2 n Δx := by
  ext i j
  have hmul : (staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx) i j =
      ((staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx).mulVec (Pi.single j (1 : ℝ))) i :=
    (congrFun (Matrix.mulVec_single_one (staggeredBackwardDiff n Δx * staggeredForwardDiff n Δx) j)
      i).symm
  rw [hmul, ← Matrix.mulVec_mulVec,
    staggeredBackwardDiff_mulVec hn,
    staggeredForwardDiff_mulVec hn,
    staggeredForwardDiff_mulVec hn]
  simp only [periodicCentralDiff2, Matrix.circulant, Matrix.of_apply, Pi.single_apply]
  have h_eq1 : (i + 1 = j) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination h
  have h_eqm1 : (i - 1 = j) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination h
  have h_eq0 : (i = j) ↔ (i - j = 0) := sub_eq_zero.symm
  have h_eq2 : (i - 1 + 1 = j) ↔ (i - j = 0) := by
    rw [sub_add_cancel]; exact h_eq0
  simp_rw [h_eq2, h_eq1, h_eqm1, h_eq0]
  split_ifs <;> ring

/-- Skew-symmetry of `periodicCentralDiff1`: `(D₁)ᵀ = -D₁`. -/
theorem periodicCentralDiff1_transpose (n : ℕ) (Δx : ℝ) :
    (periodicCentralDiff1 n Δx)ᵀ = -periodicCentralDiff1 n Δx := by
  ext i j
  simp only [periodicCentralDiff1, Matrix.transpose_apply, Matrix.neg_apply, Matrix.circulant,
    Matrix.of_apply]
  have h1 : (j - i = -1) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination -h
  have hm1 : (j - i = 1) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [h1, hm1]
  ring

/-- Symmetry of `periodicCentralDiff2`: `(D₂)ᵀ = D₂`. -/
theorem isSymm_periodicCentralDiff2 (n : ℕ) (Δx : ℝ) :
    (periodicCentralDiff2 n Δx).IsSymm := by
  ext i j
  simp only [periodicCentralDiff2, Matrix.transpose_apply, Matrix.circulant, Matrix.of_apply]
  have h0 : (j - i = 0) ↔ (i - j = 0) := by
    constructor <;> intro h <;> linear_combination -h
  have h1 : (j - i = 1) ↔ (i - j = -1) := by
    constructor <;> intro h <;> linear_combination -h
  have hm1 : (j - i = -1) ↔ (i - j = 1) := by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [h0, h1, hm1]
  ring

end StaggeredFiniteDifferences

/-! ### 2. Appendix A Block Jacobian, Schur Complement & Cyclic Pentadiagonal Sparsity -/

section AppendixASchurComplement

variable {n : Type*}

/-- Schur complement `S = J_ww - J_wz * J_zw` of the 2×2 Crank–Nicolson Newton Jacobian
`J = Matrix.fromBlocks 1 J_zw J_wz J_ww` (`eqn:jacobian`, line 458) where `J_zz = 1`. -/
def schurComplement [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) : Matrix n n ℝ :=
  J_ww - J_wz * J_zw

theorem schurComplement_def [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) :
    schurComplement J_zw J_wz J_ww = J_ww - J_wz * J_zw := by
  rfl

@[simp, grind =]
theorem schurComplement_apply [Fintype n] (J_zw J_wz J_ww : Matrix n n ℝ) (i j : n) :
    schurComplement J_zw J_wz J_ww i j = (J_ww - J_wz * J_zw) i j := by
  rfl

/-- Explicit 2×2 block inverse candidate for `J = Matrix.fromBlocks 1 J_zw J_wz J_ww` in terms of
`S_inv` (inverse of `S = schurComplement J_zw J_wz J_ww`):
`[[1 + J_zw * S_inv * J_wz, -J_zw * S_inv], [-S_inv * J_wz, S_inv]]`. -/
def blockJacobianInvCandidate [Fintype n] [DecidableEq n]
    (J_zw J_wz S_inv : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (1 + J_zw * S_inv * J_wz) (-(J_zw * S_inv)) (-(S_inv * J_wz)) S_inv

/-- **Exact blockwise inverse identities (`eqn:jacobian`, line 458).** If `S * S_inv = 1` and
`S_inv * S = 1` where `S = schurComplement J_zw J_wz J_ww`, then `blockJacobianInvCandidate` is
both a right and left inverse of `Matrix.fromBlocks 1 J_zw J_wz J_ww`. -/
theorem fromBlocks_one₁₁_mul_inv_formula [Fintype n] [DecidableEq n]
    (J_zw J_wz J_ww S_inv : Matrix n n ℝ)
    (hR : schurComplement J_zw J_wz J_ww * S_inv = 1)
    (hL : S_inv * schurComplement J_zw J_wz J_ww = 1) :
    Matrix.fromBlocks 1 J_zw J_wz J_ww * blockJacobianInvCandidate J_zw J_wz S_inv = 1 ∧
      blockJacobianInvCandidate J_zw J_wz S_inv * Matrix.fromBlocks 1 J_zw J_wz J_ww = 1 := by
  have hSR : J_ww * S_inv - J_wz * (J_zw * S_inv) = 1 := by
    have h := hR
    rw [schurComplement_def, Matrix.sub_mul, Matrix.mul_assoc] at h
    exact h
  have hSL : S_inv * J_ww - (S_inv * J_wz) * J_zw = 1 := by
    have h := hL
    rw [schurComplement_def, Matrix.mul_sub, ← Matrix.mul_assoc] at h
    exact h
  refine ⟨?_, ?_⟩
  · dsimp only [blockJacobianInvCandidate]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel_right]
    · simp only [Matrix.one_mul, Matrix.mul_neg, neg_add_cancel]
    · have h1 : J_wz * (1 + J_zw * S_inv * J_wz) + J_ww * -(S_inv * J_wz) =
          J_wz - (J_ww * S_inv - J_wz * (J_zw * S_inv)) * J_wz := by
        noncomm_ring
      rw [h1, hSR, Matrix.one_mul, sub_self]
    · rw [Matrix.mul_neg, neg_add_eq_sub, hSR]
  · dsimp only [blockJacobianInvCandidate]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel_right]
    · have h1 : (1 + J_zw * S_inv * J_wz) * J_zw + -(J_zw * S_inv) * J_ww =
          J_zw - J_zw * (S_inv * J_ww - (S_inv * J_wz) * J_zw) := by
        noncomm_ring
      rw [h1, hSL, Matrix.mul_one, sub_self]
    · simp only [Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul, neg_add_eq_sub, hSL]

/-- **Invertibility equivalence via the Schur complement (`eqn:jacobian`).** The `2n × 2n`
Crank–Nicolson Jacobian `Matrix.fromBlocks 1 J_zw J_wz J_ww` is a unit if and only if its Schur
complement `schurComplement J_zw J_wz J_ww` is a unit. -/
theorem isUnit_fromBlocks_one₁₁_iff [Fintype n] [DecidableEq n]
    (J_zw J_wz J_ww : Matrix n n ℝ) :
    IsUnit (Matrix.fromBlocks 1 J_zw J_wz J_ww) ↔ IsUnit (schurComplement J_zw J_wz J_ww) := by
  constructor
  · rintro ⟨uJ, huJ⟩
    let U₁₁ : Matrix n n ℝ := uJ.inv.toBlocks₁₁
    let U₁₂ : Matrix n n ℝ := uJ.inv.toBlocks₁₂
    let U₂₁ : Matrix n n ℝ := uJ.inv.toBlocks₂₁
    let U₂₂ : Matrix n n ℝ := uJ.inv.toBlocks₂₂
    have hJU : Matrix.fromBlocks 1 J_zw J_wz J_ww *
        Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = 1 := by
      have hdecomp := Matrix.fromBlocks_toBlocks uJ.inv
      rw [hdecomp, ← huJ, uJ.val_inv]
    have hUJ : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
        Matrix.fromBlocks 1 J_zw J_wz J_ww = 1 := by
      have hdecomp := Matrix.fromBlocks_toBlocks uJ.inv
      rw [hdecomp, ← huJ, uJ.inv_val]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hJU hUJ
    have hJU₁₂ : 1 * U₁₂ + J_zw * U₂₂ = 0 := congrArg Matrix.toBlocks₁₂ hJU
    have hJU₂₂ : J_wz * U₁₂ + J_ww * U₂₂ = 1 := congrArg Matrix.toBlocks₂₂ hJU
    have hUJ₂₁ : U₂₁ * 1 + U₂₂ * J_wz = 0 := congrArg Matrix.toBlocks₂₁ hUJ
    have hUJ₂₂ : U₂₁ * J_zw + U₂₂ * J_ww = 1 := congrArg Matrix.toBlocks₂₂ hUJ
    rw [Matrix.one_mul] at hJU₁₂
    rw [Matrix.mul_one] at hUJ₂₁
    have hU₁₂ : U₁₂ = -(J_zw * U₂₂) := eq_neg_of_add_eq_zero_left hJU₁₂
    have hU₂₁ : U₂₁ = -(U₂₂ * J_wz) := eq_neg_of_add_eq_zero_left hUJ₂₁
    have hSR : schurComplement J_zw J_wz J_ww * U₂₂ = 1 := by
      rw [schurComplement_def, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hU₁₂] at hJU₂₂
      calc J_ww * U₂₂ - J_wz * (J_zw * U₂₂)
          = J_wz * -(J_zw * U₂₂) + J_ww * U₂₂ := by rw [Matrix.mul_neg]; abel
        _ = 1 := hJU₂₂
    have hSL : U₂₂ * schurComplement J_zw J_wz J_ww = 1 := by
      rw [schurComplement_def, Matrix.mul_sub, ← Matrix.mul_assoc]
      rw [hU₂₁] at hUJ₂₂
      calc U₂₂ * J_ww - U₂₂ * J_wz * J_zw
          = -(U₂₂ * J_wz) * J_zw + U₂₂ * J_ww := by rw [Matrix.neg_mul]; abel
        _ = 1 := hUJ₂₂
    exact ⟨⟨schurComplement J_zw J_wz J_ww, U₂₂, hSR, hSL⟩, rfl⟩
  · rintro ⟨uS, huS⟩
    obtain ⟨hR, hL⟩ := fromBlocks_one₁₁_mul_inv_formula J_zw J_wz J_ww uS.inv
      (by rw [← huS]; exact uS.val_inv) (by rw [← huS]; exact uS.inv_val)
    exact ⟨⟨Matrix.fromBlocks 1 J_zw J_wz J_ww,
      blockJacobianInvCandidate J_zw J_wz uS.inv, hR, hL⟩, rfl⟩

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` is **circulant** if there exists a first-column
generator `v : ZMod N → ℝ` with `M = Matrix.circulant v`. -/
def IsCirculantZMod {N : ℕ} (M : Matrix (ZMod N) (ZMod N) ℝ) : Prop :=
  ∃ v : ZMod N → ℝ, M = Matrix.circulant v

@[simp, grind =]
theorem isCirculantZMod_iff {N : ℕ} {M : Matrix (ZMod N) (ZMod N) ℝ} :
    IsCirculantZMod M ↔ ∃ v : ZMod N → ℝ, M = Matrix.circulant v := by
  rfl

/-- **Circulant preservation under Schur complement (`sec:computational_cost`, line 458):**
if `J_zw`, `J_wz`, and `J_ww` are circulant matrices on `ZMod N`, then the Schur complement
`S = schurComplement J_zw J_wz J_ww` is also circulant. -/
theorem isCirculantZMod_schurComplement {N : ℕ} [NeZero N]
    {J_zw J_wz J_ww : Matrix (ZMod N) (ZMod N) ℝ}
    (hzw : IsCirculantZMod J_zw) (hwz : IsCirculantZMod J_wz) (hww : IsCirculantZMod J_ww) :
    IsCirculantZMod (schurComplement J_zw J_wz J_ww) := by
  obtain ⟨vzw, rfl⟩ := hzw
  obtain ⟨vwz, rfl⟩ := hwz
  obtain ⟨vww, rfl⟩ := hww
  refine ⟨vww - Matrix.circulant vwz *ᵥ vzw, ?_⟩
  rw [schurComplement_def, Matrix.circulant_mul, Matrix.circulant_sub]

/-- Cyclic Lee distance `min ((i - j).val) ((j - i).val)` on `ZMod N`. -/
def cyclicDist {N : ℕ} (i j : ZMod N) : ℕ :=
  min (ZMod.val (i - j)) (ZMod.val (j - i))

/-- Triangle inequality for `cyclicDist` on `ZMod N` (`[NeZero N]`). -/
theorem cyclicDist_triangle {N : ℕ} [NeZero N] (i k j : ZMod N) :
    cyclicDist i j ≤ cyclicDist i k + cyclicDist k j := by
  have hval_add : ∀ a b : ZMod N, ZMod.val (a + b) ≤ ZMod.val a + ZMod.val b := fun a b ↦ by
    rw [ZMod.val_add]
    exact Nat.mod_le _ _
  have hval_sub_nat : ∀ a b : ZMod N, ZMod.val a ≤ ZMod.val b →
      ZMod.val (b - a) = ZMod.val b - ZMod.val a := fun a b hab ↦ by
    have hbN : ZMod.val b < N := ZMod.val_lt b
    have hcast : b - a = ((ZMod.val b - ZMod.val a : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdiff_sub : ∀ x y z : ZMod N,
      cyclicDist x y ≤ ZMod.val (x - z) + ZMod.val (y - z) := fun x y z ↦ by
    rcases le_total (ZMod.val (y - z)) (ZMod.val (x - z)) with hle | hle
    · have hsub : x - y = (x - z) - (y - z) := by ring
      have hv := hval_sub_nat (y - z) (x - z) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (x - y) := min_le_left _ _
      omega
    · have hsub : y - x = (y - z) - (x - z) := by ring
      have hv := hval_sub_nat (x - z) (y - z) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (y - x) := min_le_right _ _
      omega
  have hdiff_sub_left : ∀ x y z : ZMod N,
      cyclicDist x y ≤ ZMod.val (z - x) + ZMod.val (z - y) := fun x y z ↦ by
    rcases le_total (ZMod.val (z - y)) (ZMod.val (z - x)) with hle | hle
    · have hsub : y - x = (z - x) - (z - y) := by ring
      have hv := hval_sub_nat (z - y) (z - x) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (y - x) := min_le_right _ _
      omega
    · have hsub : x - y = (z - y) - (z - x) := by ring
      have hv := hval_sub_nat (z - x) (z - y) hle
      rw [← hsub] at hv
      have hmin : cyclicDist x y ≤ ZMod.val (x - y) := min_le_left _ _
      omega
  have hik_l : cyclicDist i k = min (ZMod.val (i - k)) (ZMod.val (k - i)) := rfl
  have hkj_r : cyclicDist k j = min (ZMod.val (k - j)) (ZMod.val (j - k)) := rfl
  rw [hik_l, hkj_r]
  rcases le_total (ZMod.val (i - k)) (ZMod.val (k - i)) with hik | hik <;>
    rcases le_total (ZMod.val (k - j)) (ZMod.val (j - k)) with hkj | hkj
  · rw [min_eq_left hik, min_eq_left hkj]
    have h1 : ZMod.val (i - j) ≤ ZMod.val (i - k) + ZMod.val (k - j) := by
      have : i - j = (i - k) + (k - j) := by ring
      rw [this]
      exact hval_add _ _
    exact (min_le_left _ _).trans h1
  · rw [min_eq_left hik, min_eq_right hkj]
    exact hdiff_sub i j k
  · rw [min_eq_right hik, min_eq_left hkj]
    exact hdiff_sub_left i j k
  · rw [min_eq_right hik, min_eq_right hkj]
    have h2 : ZMod.val (j - i) ≤ ZMod.val (j - k) + ZMod.val (k - i) := by
      have : j - i = (j - k) + (k - i) := by ring
      rw [this]
      exact hval_add _ _
    have hmin : cyclicDist i j ≤ ZMod.val (j - i) := min_le_right _ _
    omega

/-- A matrix `M : Matrix (ZMod N) (ZMod N) ℝ` has **cyclic bandwidth `≤ b`** if `M i j = 0`
whenever `b < cyclicDist i j` (so `b = 1` is cyclic tridiagonal and `b = 2` is cyclic
pentadiagonal). -/
def HasCyclicBandwidth {N : ℕ} (M : Matrix (ZMod N) (ZMod N) ℝ) (b : ℕ) : Prop :=
  ∀ i j : ZMod N, b < cyclicDist i j → M i j = 0

@[simp, grind =]
theorem hasCyclicBandwidth_iff {N : ℕ} {M : Matrix (ZMod N) (ZMod N) ℝ} {b : ℕ} :
    HasCyclicBandwidth M b ↔ ∀ i j : ZMod N, b < cyclicDist i j → M i j = 0 := by
  rfl

/-- **Cyclic pentadiagonal sparsity of the Schur complement (`sec:computational_cost`, line 458):**
if `J_wz` has cyclic bandwidth `≤ b₁`, `J_zw` has cyclic bandwidth `≤ b₂`, and `J_ww` has cyclic
bandwidth `≤ b₁ + b₂`, then `schurComplement J_zw J_wz J_ww` has cyclic bandwidth `≤ b₁ + b₂`.
Specializing to `b₁ = 1, b₂ = 1` yields cyclic pentadiagonal bandwidth `2` (`5` nonzero cyclic
diagonals), enabling the `O(n)` cyclic pentadiagonal solver. -/
theorem hasCyclicBandwidth_schurComplement {N : ℕ} [NeZero N]
    {J_zw J_wz J_ww : Matrix (ZMod N) (ZMod N) ℝ} {b₁ b₂ : ℕ}
    (hwz : HasCyclicBandwidth J_wz b₁) (hzw : HasCyclicBandwidth J_zw b₂)
    (hww : HasCyclicBandwidth J_ww (b₁ + b₂)) :
    HasCyclicBandwidth (schurComplement J_zw J_wz J_ww) (b₁ + b₂) := by
  intro i j hij
  rw [schurComplement_apply, Matrix.sub_apply, Matrix.mul_apply, hww i j hij, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have htri := cyclicDist_triangle i k j
  by_cases hk1 : b₁ < cyclicDist i k
  · rw [hwz i k hk1, zero_mul]
  · have hk2 : b₂ < cyclicDist k j := by omega
    rw [hzw k j hk2, mul_zero]

end AppendixASchurComplement

end Papers.arxiv_2506_16987
