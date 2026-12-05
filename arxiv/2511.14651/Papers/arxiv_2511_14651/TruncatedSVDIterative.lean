module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14651.TruncatedSVDSquare

/-!
# Truncated Singular Value Decomposition: Iterative Case

Formalization of Section 2.5 of Jan Naumann, *Derivative of the truncated singular value and eigen
decomposition* (`arXiv:2511.14651`).

## Main declarations

- **Orthogonal-complement blocks and splits**: `svdUTilde2Iter`, `svdVTilde2Iter`,
  `svdIter_dU_split`, `svdIter_dV_split`, `svdIter_dA_split_four_blocks`,
  `svdIter_dA_expanded_orth`, `svdIter_dA_expanded`, and four projected equations.
- **Coupled and Sylvester systems**: `svdIter_discarded_eq`,
  `svdIter_one_sub_v_mul_dA_conjTranspose_mul_u`,
  `svdIter_one_sub_u_mul_dA_mul_v_coupled`, `svdIter_sylvester_u`,
  `svdIter_vTilde2_from_uTilde2`, `svdIter_sylvester_v`,
  `svdIter_uTilde2_from_vTilde2` (plus `_of_isTruncatedSVD` curve forms).
- **Constrained Sylvester uniqueness**: `existsUnique_svdIter_sylvester_u` (`_of_orth`,
  `_ext_of_orth`, `_of_ext`) and `existsUnique_svdIter_sylvester_v` (`_of_orth`,
  `_ext_of_orth`, `_of_ext`), plus kernel and $U_{\top}, V_{\top}$ orthogonality lemmas.
- **Summary formulas and `dA` reconstruction**: `svdIterU1Asymm`, `svdIterV1Asymm`,
  `svdIterDU`, `svdIterDV`, `svdIter_asymm_gauge_sum`, and
  `svdIter_reconstructs_dA` (`_of_sylvester_u`, `_of_sylvester_v`, `_of_isTruncatedSVD`).

## Source correspondence (`main.tex`, Section 2.5, lines 446–550)

- Lines 453, 460–463: `svdIter_dA_split_left`, `svdIter_dA_split_right`, `svdIter_dU_split`,
  `svdIter_dV_split`.
- Lines 468–497: `svdIter_dA_split_four_blocks`, `svdIter_dA_expanded_orth`, `svdIter_dA_expanded`,
  and four projected equations without square completeness.
- Lines 501–502, 506, 510–511, 515–516: `svdUTilde2Iter`, `svdVTilde2Iter`, `svdIter_discarded_eq`,
  and coupled equations.
- Lines 520, 524, 530–549: Sylvester equations, recovery, constrained uniqueness, asymmetric-gauge
  summary formulas, and full `dA` reconstruction.

## Formalization Notes

- Section 2.5 (line 470): `+ U U^\dagger \dd A V_\perp (\mathbb{1}_m - V V^\dagger)` has a stray
  `V_\perp` factor; the intended cross block is `U U^\dagger \dd A (\mathbb{1}_m - V V^\dagger)`
  (`svdIter_dA_split_four_blocks`).
- Section 2.5 (line 504): `U_\perp U_\perp^\dagger = \mathbb{1}_n - U U^\dagger` and
  `V_\perp V_\perp^\dagger = \mathbb{1}_m - V V^\dagger` fail for non-square matrices, requiring
  orthogonal extensions `U_\top, V_\top` (with `S_j \neq 0`); line 506 holds unconditionally, and
  constrained Sylvester uniqueness holds under both full-rank and extended completeness.
- Section 2.5 (line 506): `A (\mathbb{1}_n - V V^\dagger)` uses subscript `n` instead of `m`; the
  right projector is `\mathbb{1}_m - V V^\dagger` (`svdIter_A_mul_one_sub_v`).
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix

open scoped Matrix
open Filter Topology
section Section25SplitsAndProjections
section CompactNotation
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]

/-- Orthogonal-complement differential block `(1 - U₀ * U₀ᴴ) * dU` (line 501). -/
def svdUTilde2Iter [DecidableEq n] (U₀ dU : Matrix n ι₁ ℂ) : Matrix n ι₁ ℂ := (1 - U₀ * U₀ᴴ) * dU
/-- Defining formula for `svdUTilde2Iter`. -/
theorem svdUTilde2Iter_def [DecidableEq n] (U₀ dU : Matrix n ι₁ ℂ) :
    svdUTilde2Iter U₀ dU = (1 - U₀ * U₀ᴴ) * dU := rfl
@[simp, grind =] theorem svdUTilde2Iter_apply [DecidableEq n] (U₀ dU : Matrix n ι₁ ℂ) (i : n)
    (j : ι₁) : svdUTilde2Iter U₀ dU i j = (((1 : Matrix n n ℂ) - U₀ * U₀ᴴ) * dU) i j := rfl

/-- Orthogonal-complement differential block `(1 - V₀ * V₀ᴴ) * dV` (line 502). -/
def svdVTilde2Iter [DecidableEq m] (V₀ dV : Matrix m ι₁ ℂ) : Matrix m ι₁ ℂ := (1 - V₀ * V₀ᴴ) * dV
/-- Defining formula for `svdVTilde2Iter`. -/
theorem svdVTilde2Iter_def [DecidableEq m] (V₀ dV : Matrix m ι₁ ℂ) :
    svdVTilde2Iter V₀ dV = (1 - V₀ * V₀ᴴ) * dV := rfl
@[simp, grind =] theorem svdVTilde2Iter_apply [DecidableEq m] (V₀ dV : Matrix m ι₁ ℂ) (i : m)
    (j : ι₁) : svdVTilde2Iter V₀ dV i j = (((1 : Matrix m m ℂ) - V₀ * V₀ᴴ) * dV) i j := rfl

/-- Orthogonality `U₀ᴴ * svdUTilde2Iter U₀ dU = 0` when `U₀ᴴ * U₀ = 1`. -/
theorem u_conjTranspose_mul_svdUTilde2Iter [DecidableEq n] [DecidableEq ι₁]
    {U₀ dU : Matrix n ι₁ ℂ} (hU : U₀ᴴ * U₀ = 1) : U₀ᴴ * svdUTilde2Iter U₀ dU = 0 := by
  rw [svdUTilde2Iter_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    hU, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Orthogonality `V₀ᴴ * svdVTilde2Iter V₀ dV = 0` when `V₀ᴴ * V₀ = 1`. -/
theorem v_conjTranspose_mul_svdVTilde2Iter [DecidableEq m] [DecidableEq ι₁]
    {V₀ dV : Matrix m ι₁ ℂ} (hV : V₀ᴴ * V₀ = 1) : V₀ᴴ * svdVTilde2Iter V₀ dV = 0 := by
  rw [svdVTilde2Iter_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    hV, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Compatibility with `svdU2` under `U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1`. -/
theorem svdUTilde2Iter_eq_uPerp_mul_svdU2 [Fintype ι₂] [DecidableEq n]
    {U₀ dU : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) :
    svdUTilde2Iter U₀ dU = U_perp₀ * svdU2 U_perp₀ dU := by
  rw [svdUTilde2Iter_def, svdU2_def, ← eq_sub_of_add_eq' hU_comp, Matrix.mul_assoc]

/-- Compatibility with `svdV2` under `V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1`. -/
theorem svdVTilde2Iter_eq_vPerp_mul_svdV2 [Fintype ι₂] [DecidableEq m]
    {V₀ dV : Matrix m ι₁ ℂ} {V_perp₀ : Matrix m ι₂ ℂ}
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) :
    svdVTilde2Iter V₀ dV = V_perp₀ * svdV2 V_perp₀ dV := by
  rw [svdVTilde2Iter_def, svdV2_def, ← eq_sub_of_add_eq' hV_comp, Matrix.mul_assoc]

/-- Unconditional tangent split `dU = U₀ * svdU1 U₀ dU + svdUTilde2Iter U₀ dU` (line 462). -/
theorem svdIter_dU_split [DecidableEq n] (U₀ dU : Matrix n ι₁ ℂ) :
    dU = U₀ * svdU1 U₀ dU + svdUTilde2Iter U₀ dU := by
  rw [svdU1_def, svdUTilde2Iter_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel

/-- Unconditional tangent split `dV = V₀ * svdV1 V₀ dV + svdVTilde2Iter V₀ dV` (line 463). -/
theorem svdIter_dV_split [DecidableEq m] (V₀ dV : Matrix m ι₁ ℂ) :
    dV = V₀ * svdV1 V₀ dV + svdVTilde2Iter V₀ dV := by
  rw [svdV1_def, svdVTilde2Iter_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
end CompactNotation
/-- Unconditional left projection split `dA = U₀ * U₀ᴴ * dA + (1 - U₀ * U₀ᴴ) * dA` (line 460). -/
theorem svdIter_dA_split_left {n m ι₁ α : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    [Ring α] [Star α] (dA : Matrix n m α) (U₀ : Matrix n ι₁ α) :
    dA = U₀ * U₀ᴴ * dA + (1 - U₀ * U₀ᴴ) * dA := by rw [Matrix.sub_mul, Matrix.one_mul]; abel

/-- Unconditional right projection split `dA = dA * V₀ * V₀ᴴ + dA * (1 - V₀ * V₀ᴴ)` (line 461). -/
theorem svdIter_dA_split_right {n m ι₁ α : Type*} [Fintype m] [Fintype ι₁] [DecidableEq m]
    [Ring α] [Star α] (dA : Matrix n m α) (V₀ : Matrix m ι₁ α) :
    dA = dA * V₀ * V₀ᴴ + dA * (1 - V₀ * V₀ᴴ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Unconditional four-block projection decomposition of `dA` (repaired lines 468–472). -/
theorem svdIter_dA_split_four_blocks {n m ι₁ α : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq n] [DecidableEq m] [Ring α] [Star α]
    (dA : Matrix n m α) (U₀ : Matrix n ι₁ α) (V₀ : Matrix m ι₁ α) :
    dA = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) +
      U₀ * U₀ᴴ * dA * (1 - V₀ * V₀ᴴ) + (1 - U₀ * U₀ᴴ) * dA * V₀ * V₀ᴴ := by
  calc dA = (U₀ * U₀ᴴ * dA + (1 - U₀ * U₀ᴴ) * dA) * (V₀ * V₀ᴴ + (1 - V₀ * V₀ᴴ)) := by
        rw [← svdIter_dA_split_left dA U₀, add_sub_cancel, Matrix.mul_one]
    _ = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) +
          U₀ * U₀ᴴ * dA * (1 - V₀ * V₀ᴴ) + (1 - U₀ * U₀ᴴ) * dA * V₀ * V₀ᴴ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
private lemma one_sub_conjTranspose {k ι α : Type*} [Fintype ι] [DecidableEq k] [Ring α]
    [StarRing α] (W : Matrix k ι α) : (1 - W * Wᴴ)ᴴ = 1 - W * Wᴴ := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
private lemma svdIter_dA_four_blocks_mul {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq n] [DecidableEq m] (dA : Matrix n m ℂ) (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ) :
    dA = U₀ * (U₀ᴴ * dA * V₀) * V₀ᴴ + (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) +
      U₀ * (U₀ᴴ * dA * (1 - V₀ * V₀ᴴ)) + ((1 - U₀ * U₀ᴴ) * dA * V₀) * V₀ᴴ := by
  simpa only [Matrix.mul_assoc] using svdIter_dA_split_four_blocks dA U₀ V₀
section ProjectedAndCoupled
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
  {A₀ dA : Matrix n m ℂ} {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
  {V₀ dV : Matrix m ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
  {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}
private lemma one_sub_u_mul_u [DecidableEq n]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : (1 - U₀ * U₀ᴴ) * U₀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.u_conjTranspose_mul, Matrix.mul_one,
    sub_self]
private lemma one_sub_u_mul_uPerp [DecidableEq n]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    (1 - U₀ * U₀ᴴ) * U_perp₀ = U_perp₀ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.u_conjTranspose_mul_uPerp,
    Matrix.mul_zero, sub_zero]
private lemma v_conjTranspose_mul_one_sub_v [DecidableEq m]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : V₀ᴴ * (1 - V₀ * V₀ᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.v_conjTranspose_mul, Matrix.one_mul,
    sub_self]
private lemma vPerp_conjTranspose_mul_one_sub_v [DecidableEq m]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    V_perp₀ᴴ * (1 - V₀ * V₀ᴴ) = V_perp₀ᴴ := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.vPerp_conjTranspose_mul_v,
    Matrix.zero_mul, sub_zero]
private lemma one_sub_v_mul_v [DecidableEq m]
    (h : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) : (1 - V₀ * V₀ᴴ) * V₀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.v_conjTranspose_mul, Matrix.mul_one,
    sub_self]

/-- Kept-space projected equation (line 494), via `svd_u_conjTranspose_mul_dA_mul_v`. -/
theorem svdIter_u_conjTranspose_mul_dA_mul_v
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + U₀ᴴ * dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * dVᴴ * V₀ := by
  have h := svd_u_conjTranspose_mul_dA_mul_v h_svd h_dA
  rw [svdU1_def, svdV1_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  simpa only [Matrix.mul_assoc] using h

/-- Discarded-space projected equation (line 495), without square completeness assumptions. -/
theorem svdIter_one_sub_u_mul_dA_mul_one_sub_v [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    (1 - U₀ * U₀ᴴ) * dA * (1 - V₀ * V₀ᴴ) = U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ) := by
  rw [h_dA]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U₀, one_sub_u_mul_u h_svd, Matrix.zero_mul,
    ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U_perp₀, one_sub_u_mul_uPerp h_svd,
    v_conjTranspose_mul_one_sub_v h_svd, Matrix.mul_zero, vPerp_conjTranspose_mul_one_sub_v h_svd,
    zero_add, add_zero]; simp only [← Matrix.mul_assoc]; abel
private lemma svdIter_u_conjTranspose_mul_dA_mul_one_sub_v_orth [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U₀ᴴ * dA * (1 - V₀ * V₀ᴴ) = S₀.map Complex.ofReal * dVᴴ * (1 - V₀ * V₀ᴴ) +
      U₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ := by
  rw [h_dA]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc U₀ᴴ U_perp₀, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul,
    v_conjTranspose_mul_one_sub_v h_svd, Matrix.mul_zero, vPerp_conjTranspose_mul_one_sub_v h_svd,
    zero_add, add_zero]

/-- Cross projected equation `U₀ᴴ * dA * (1 - V₀ * V₀ᴴ)` (line 496). -/
theorem svdIter_u_conjTranspose_mul_dA_mul_one_sub_v [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) :
    U₀ᴴ * dA * (1 - V₀ * V₀ᴴ) = S₀.map Complex.ofReal * dVᴴ * (1 - V₀ * V₀ᴴ) -
      dUᴴ * U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ := by
  rw [svdIter_u_conjTranspose_mul_dA_mul_one_sub_v_orth h_svd h_dA,
    eq_neg_of_add_eq_zero_right h_orthU, Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg]
private lemma svdIter_one_sub_u_mul_dA_mul_v_orth [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    (1 - U₀ * U₀ᴴ) * dA * V₀ = (1 - U₀ * U₀ᴴ) * dU * S₀.map Complex.ofReal +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V₀ := by
  rw [h_dA]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U₀, one_sub_u_mul_u h_svd, Matrix.zero_mul,
    ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U_perp₀, one_sub_u_mul_uPerp h_svd,
    h_svd.v_conjTranspose_mul, Matrix.mul_one, h_svd.vPerp_conjTranspose_mul_v, Matrix.mul_zero,
    add_zero]

/-- Cross projected equation `(1 - U₀ * U₀ᴴ) * dA * V₀` (line 497). -/
theorem svdIter_one_sub_u_mul_dA_mul_v [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    (1 - U₀ * U₀ᴴ) * dA * V₀ = (1 - U₀ * U₀ᴴ) * dU * S₀.map Complex.ofReal -
      U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dV := by
  rw [svdIter_one_sub_u_mul_dA_mul_v_orth h_svd h_dA,
    Matrix.mul_assoc (U_perp₀ * S_perp₀.map Complex.ofReal) dV_perpᴴ V₀,
    eq_neg_of_add_eq_zero_left h_orthV, Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg]

/-- Ten-term expanded decomposition of `dA` after orthogonality (lines 477–481). -/
theorem svdIter_dA_expanded_orth [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * U₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V₀ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ) +
      U₀ * S₀.map Complex.ofReal * dVᴴ * (1 - V₀ * V₀ᴴ) +
      U₀ * U₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      (1 - U₀ * U₀ᴴ) * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V₀ * V₀ᴴ := by
  conv_lhs => rw [svdIter_dA_four_blocks_mul dA U₀ V₀]
  rw [svdIter_u_conjTranspose_mul_dA_mul_v h_svd h_dA,
    svdIter_one_sub_u_mul_dA_mul_one_sub_v h_svd h_dA,
    svdIter_u_conjTranspose_mul_dA_mul_one_sub_v_orth h_svd h_dA,
    svdIter_one_sub_u_mul_dA_mul_v_orth h_svd h_dA]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- Ten-term expanded decomposition of `dA` after differential orthogonality (lines 486–490). -/
theorem svdIter_dA_expanded [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * U₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V₀ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      (1 - U₀ * U₀ᴴ) * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * (1 - V₀ * V₀ᴴ) +
      U₀ * S₀.map Complex.ofReal * dVᴴ * (1 - V₀ * V₀ᴴ) -
      U₀ * dUᴴ * U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      (1 - U₀ * U₀ᴴ) * dU * S₀.map Complex.ofReal * V₀ᴴ -
      U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dV * V₀ᴴ := by
  conv_lhs => rw [svdIter_dA_four_blocks_mul dA U₀ V₀]
  rw [svdIter_u_conjTranspose_mul_dA_mul_v h_svd h_dA,
    svdIter_one_sub_u_mul_dA_mul_one_sub_v h_svd h_dA,
    svdIter_u_conjTranspose_mul_dA_mul_one_sub_v h_svd h_dA h_orthU,
    svdIter_one_sub_u_mul_dA_mul_v h_svd h_dA h_orthV]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Unconditional discarded-space identity `U_perp₀ * S_perp₀_ℂ * V_perp₀ᴴ = (1 - U₀ * U₀ᴴ) * A₀`
(line 506), valid without assuming `U_perp₀ * U_perp₀ᴴ = 1 - U₀ * U₀ᴴ`. -/
theorem svdIter_one_sub_u_mul_A [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ = (1 - U₀ * U₀ᴴ) * A₀ := by
  rw [h_svd.eq_add, Matrix.mul_add, ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) (U₀ * _),
    ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U₀, one_sub_u_mul_u h_svd, Matrix.zero_mul, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) (U_perp₀ * _),
    ← Matrix.mul_assoc (1 - U₀ * U₀ᴴ) U_perp₀, one_sub_u_mul_uPerp h_svd]

/-- Unconditional discarded-space identity `U_perp₀ * S_perp₀_ℂ * V_perp₀ᴴ = A₀ * (1 - V₀ * V₀ᴴ)`
(repaired line 506, correcting `1_n` to `1_m`). -/
theorem svdIter_A_mul_one_sub_v [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ = A₀ * (1 - V₀ * V₀ᴴ) := by
  rw [h_svd.eq_add, Matrix.add_mul, Matrix.mul_assoc (U₀ * _), v_conjTranspose_mul_one_sub_v h_svd,
    Matrix.mul_zero, zero_add, Matrix.mul_assoc (U_perp₀ * _),
    vPerp_conjTranspose_mul_one_sub_v h_svd]

/-- Combined unconditional discarded-space identity (repaired line 506). -/
theorem svdIter_discarded_eq [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ = (1 - U₀ * U₀ᴴ) * A₀ ∧
      U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ = A₀ * (1 - V₀ * V₀ᴴ) :=
  ⟨svdIter_one_sub_u_mul_A h_svd, svdIter_A_mul_one_sub_v h_svd⟩
private lemma conjTranspose_discarded_eq_mul_one_sub_u [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    V_perp₀ * S_perp₀.map Complex.ofReal * U_perp₀ᴴ = A₀ᴴ * (1 - U₀ * U₀ᴴ) := by
  have h := congrArg conjTranspose (svdIter_one_sub_u_mul_A h_svd)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_map_ofReal_of_isDiag h_svd.sPerp_isDiag, one_sub_conjTranspose,
    Matrix.mul_assoc] at h; simpa only [← Matrix.mul_assoc] using h

/-- Coupled iterative equation
`(1 - V₀ * V₀ᴴ) * dAᴴ * U₀ = svdVTilde2Iter V₀ dV * S₀_ℂ - A₀ᴴ * svdUTilde2Iter U₀ dU`
(line 510). -/
theorem svdIter_one_sub_v_mul_dA_conjTranspose_mul_u [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) : (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ =
      svdVTilde2Iter V₀ dV * S₀.map Complex.ofReal - A₀ᴴ * svdUTilde2Iter U₀ dU := by
  have h496 := congrArg conjTranspose
    (svdIter_u_conjTranspose_mul_dA_mul_one_sub_v h_svd h_dA h_orthU)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
    conjTranspose_map_ofReal_of_isDiag h_svd.sPerp_isDiag, Matrix.mul_assoc] at h496
  rw [← Matrix.mul_assoc (1 - V₀ * V₀ᴴ) dAᴴ U₀, ← Matrix.mul_assoc (1 - V₀ * V₀ᴴ) dV,
    ← svdVTilde2Iter_def, ← Matrix.mul_assoc V_perp₀ _ (U_perp₀ᴴ * dU),
    ← Matrix.mul_assoc (V_perp₀ * _) U_perp₀ᴴ dU, conjTranspose_discarded_eq_mul_one_sub_u h_svd,
    Matrix.mul_assoc A₀ᴴ, ← svdUTilde2Iter_def] at h496; exact h496

/-- Coupled iterative equation
`(1 - U₀ * U₀ᴴ) * dA * V₀ = svdUTilde2Iter U₀ dU * S₀_ℂ - A₀ * svdVTilde2Iter V₀ dV` (line 511). -/
theorem svdIter_one_sub_u_mul_dA_mul_v_coupled [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) : (1 - U₀ * U₀ᴴ) * dA * V₀ =
      svdUTilde2Iter U₀ dU * S₀.map Complex.ofReal - A₀ * svdVTilde2Iter V₀ dV := by
  rw [svdIter_one_sub_u_mul_dA_mul_v h_svd h_dA h_orthV, ← svdUTilde2Iter_def,
    svdIter_A_mul_one_sub_v h_svd, Matrix.mul_assoc, ← svdVTilde2Iter_def]

/-- Solved coupled form
`svdVTilde2Iter V₀ dV * S₀_ℂ = (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ + A₀ᴴ * svdUTilde2Iter U₀ dU`
(line 515). -/
theorem svdIter_vTilde2_mul_s_eq [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) : svdVTilde2Iter V₀ dV * S₀.map Complex.ofReal =
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ + A₀ᴴ * svdUTilde2Iter U₀ dU :=
  eq_add_of_sub_eq (svdIter_one_sub_v_mul_dA_conjTranspose_mul_u h_svd h_dA h_orthU).symm

/-- Solved coupled form
`svdUTilde2Iter U₀ dU * S₀_ℂ = (1 - U₀ * U₀ᴴ) * dA * V₀ + A₀ * svdVTilde2Iter V₀ dV` (line 516). -/
theorem svdIter_uTilde2_mul_s_eq [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) : svdUTilde2Iter U₀ dU * S₀.map Complex.ofReal =
      (1 - U₀ * U₀ᴴ) * dA * V₀ + A₀ * svdVTilde2Iter V₀ dV :=
  eq_add_of_sub_eq (svdIter_one_sub_u_mul_dA_mul_v_coupled h_svd h_dA h_orthV).symm
section CurveCoupled
variable {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {t₀ : ℝ}

/-- Curve version of `svdIter_one_sub_v_mul_dA_conjTranspose_mul_u` (line 510). -/
theorem svdIter_one_sub_v_mul_dA_conjTranspose_mul_u_of_isTruncatedSVD
    [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (1 - V t₀ * (V t₀)ᴴ) * dAᴴ * U t₀ =
      svdVTilde2Iter (V t₀) dV * (S t₀).map Complex.ofReal - (A t₀)ᴴ * svdUTilde2Iter (U t₀) dU :=
  svdIter_one_sub_v_mul_dA_conjTranspose_mul_u h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)

/-- Curve version of `svdIter_one_sub_u_mul_dA_mul_v_coupled` (line 511). -/
theorem svdIter_one_sub_u_mul_dA_mul_v_coupled_of_isTruncatedSVD [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (1 - U t₀ * (U t₀)ᴴ) * dA * V t₀ =
      svdUTilde2Iter (U t₀) dU * (S t₀).map Complex.ofReal - A t₀ * svdVTilde2Iter (V t₀) dV :=
  svdIter_one_sub_u_mul_dA_mul_v_coupled h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp)
end CurveCoupled
end ProjectedAndCoupled
end Section25SplitsAndProjections
section Section25Sylvester
private lemma map_ofReal_mul_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    S.map Complex.ofReal * (S.map Complex.ofReal)⁻¹ = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact mul_diagonal_ofReal_inv hS_ne
private lemma inv_mul_map_ofReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    (S.map Complex.ofReal)⁻¹ * S.map Complex.ofReal = 1 := by
  rw [inv_map_ofReal_of_isDiag hS hS_ne, map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  exact diagonal_ofReal_inv_mul hS_ne
private lemma sq_map_ofReal_mul_diag_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    (S.map Complex.ofReal) ^ 2 * (diagonal fun i ↦ ((S i i ^ 2 : ℝ) : ℂ)⁻¹) = 1 := by
  rw [sq_map_ofReal_eq_diagonal_of_isDiag hS, ← map_ofReal_diagonal]
  simpa only [Complex.ofReal_inv] using mul_diagonal_ofReal_inv fun i ↦ pow_ne_zero 2 (hS_ne i)
private lemma mul_conjTranspose_eq_zero_imp {ι₁ ι₂ : Type*} [Fintype ι₂]
    {X : Matrix ι₁ ι₂ ℂ} (hX : X * Xᴴ = 0) : X = 0 := by
  ext i j
  have hdiag : ((X * Xᴴ) i i).re = 0 := by rw [hX, Matrix.zero_apply, Complex.zero_re]
  rw [Matrix.mul_apply, Complex.re_sum] at hdiag
  have hnonneg : ∀ k ∈ (Finset.univ : Finset ι₂), 0 ≤ (X i k * (Xᴴ) k i).re := fun k _ ↦ by
    rw [conjTranspose_apply]; simp only [Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag j (Finset.mem_univ j)
  rw [conjTranspose_apply] at hk
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add] at hk
  have hre : (X i j).re = 0 := by nlinarith
  have him : (X i j).im = 0 := by nlinarith
  exact Complex.ext hre him
private lemma isTruncatedSVD_conjTranspose {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    IsTruncatedSVD A₀ᴴ V₀ S₀ U₀ V_perp₀ S_perp₀ U_perp₀ := by
  refine IsTruncatedSVD.mk_of_leftOrth ?_ h_svd.s_isDiag h_svd.sPerp_isDiag h_svd.s_nonneg
    h_svd.sPerp_nonneg h_svd.v_conjTranspose_mul h_svd.u_conjTranspose_mul
    h_svd.vPerp_conjTranspose_mul h_svd.uPerp_conjTranspose_mul
    h_svd.vPerp_conjTranspose_mul_v h_svd.uPerp_conjTranspose_mul_u
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
    conjTranspose_map_ofReal_of_isDiag h_svd.sPerp_isDiag, Matrix.mul_assoc] using
    congrArg conjTranspose h_svd.eq_add
section SylvesterAndRecovery
variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
  {A₀ dA : Matrix n m ℂ} {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
  {V₀ dV : Matrix m ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
  {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}

/-- Sylvester equation for `svdUTilde2Iter U₀ dU` (lines 520, 542). -/
theorem svdIter_sylvester_u [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    svdUTilde2Iter U₀ dU * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * svdUTilde2Iter U₀ dU =
      (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ := by
  have h515 := svdIter_vTilde2_mul_s_eq h_svd h_dA h_orthU
  have hmul := congrArg (fun M ↦ M * S₀.map Complex.ofReal)
    (svdIter_uTilde2_mul_s_eq h_svd h_dA h_orthV)
  rw [Matrix.mul_assoc (svdUTilde2Iter U₀ dU), ← sq, Matrix.add_mul, Matrix.mul_assoc A₀, h515,
    Matrix.mul_add] at hmul; rw [hmul]; simp only [Matrix.mul_assoc]; abel

/-- Recovery of `svdVTilde2Iter V₀ dV` from `svdUTilde2Iter U₀ dU` (lines 524, 543). -/
theorem svdIter_vTilde2_from_uTilde2 [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    svdVTilde2Iter V₀ dV = (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ᴴ * svdUTilde2Iter U₀ dU * (S₀.map Complex.ofReal)⁻¹ := by
  have h515 := congrArg (fun M ↦ M * (S₀.map Complex.ofReal)⁻¹)
    (svdIter_vTilde2_mul_s_eq h_svd h_dA h_orthU)
  rw [Matrix.mul_assoc, map_ofReal_mul_inv_eq_one h_svd.s_isDiag hS₀_ne, Matrix.mul_one,
    Matrix.add_mul] at h515; exact h515

/-- Dual Sylvester equation for `svdVTilde2Iter V₀ dV` (line 547). -/
theorem svdIter_sylvester_v [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    svdVTilde2Iter V₀ dV * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * svdVTilde2Iter V₀ dV =
      (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal + A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀ := by
  have h516 := svdIter_uTilde2_mul_s_eq h_svd h_dA h_orthV
  have hmul := congrArg (fun M ↦ M * S₀.map Complex.ofReal)
    (svdIter_vTilde2_mul_s_eq h_svd h_dA h_orthU)
  rw [Matrix.mul_assoc (svdVTilde2Iter V₀ dV), ← sq, Matrix.add_mul, Matrix.mul_assoc A₀ᴴ, h516,
    Matrix.mul_add] at hmul; rw [hmul]; simp only [Matrix.mul_assoc]; abel

/-- Dual recovery of `svdUTilde2Iter U₀ dU` from `svdVTilde2Iter V₀ dV` (line 548). -/
theorem svdIter_uTilde2_from_vTilde2 [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    svdUTilde2Iter U₀ dU = (1 - U₀ * U₀ᴴ) * dA * V₀ * (S₀.map Complex.ofReal)⁻¹ +
      A₀ * svdVTilde2Iter V₀ dV * (S₀.map Complex.ofReal)⁻¹ := by
  have h516 := congrArg (fun M ↦ M * (S₀.map Complex.ofReal)⁻¹)
    (svdIter_uTilde2_mul_s_eq h_svd h_dA h_orthV)
  rw [Matrix.mul_assoc, map_ofReal_mul_inv_eq_one h_svd.s_isDiag hS₀_ne, Matrix.mul_one,
    Matrix.add_mul] at h516; exact h516
section CurveSylvester
variable {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
  {V_perp : ℝ → Matrix m ι₂ ℂ} {t₀ : ℝ}

/-- Curve version of `svdIter_sylvester_u` (lines 520, 542). -/
theorem svdIter_sylvester_u_of_isTruncatedSVD [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    svdUTilde2Iter (U t₀) dU * ((S t₀).map Complex.ofReal) ^ 2 -
        A t₀ * (A t₀)ᴴ * svdUTilde2Iter (U t₀) dU =
      (1 - U t₀ * (U t₀)ᴴ) * dA * V t₀ * (S t₀).map Complex.ofReal +
        A t₀ * (1 - V t₀ * (V t₀)ᴴ) * dAᴴ * U t₀ := svdIter_sylvester_u h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)
    (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp)

/-- Curve version of `svdIter_vTilde2_from_uTilde2` (lines 524, 543). -/
theorem svdIter_vTilde2_from_uTilde2_of_isTruncatedSVD [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) :
    svdVTilde2Iter (V t₀) dV = (1 - V t₀ * (V t₀)ᴴ) * dAᴴ * U t₀ * ((S t₀).map Complex.ofReal)⁻¹ +
      (A t₀)ᴴ * svdUTilde2Iter (U t₀) dU * ((S t₀).map Complex.ofReal)⁻¹ :=
  svdIter_vTilde2_from_uTilde2 h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp) hS₀_ne

/-- Curve version of `svdIter_sylvester_v` (line 547). -/
theorem svdIter_sylvester_v_of_isTruncatedSVD [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    svdVTilde2Iter (V t₀) dV * ((S t₀).map Complex.ofReal) ^ 2 -
        (A t₀)ᴴ * A t₀ * svdVTilde2Iter (V t₀) dV =
      (1 - V t₀ * (V t₀)ᴴ) * dAᴴ * U t₀ * (S t₀).map Complex.ofReal +
        (A t₀)ᴴ * (1 - U t₀ * (U t₀)ᴴ) * dA * V t₀ := svdIter_sylvester_v h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp)
    (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp)

/-- Curve version of `svdIter_uTilde2_from_vTilde2` (line 548). -/
theorem svdIter_uTilde2_from_vTilde2_of_isTruncatedSVD [DecidableEq n] [DecidableEq m]
    (h_svd : ∀ᶠ t in 𝓝 t₀, IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) :
    svdUTilde2Iter (U t₀) dU = (1 - U t₀ * (U t₀)ᴴ) * dA * V t₀ * ((S t₀).map Complex.ofReal)⁻¹ +
      A t₀ * svdVTilde2Iter (V t₀) dV * ((S t₀).map Complex.ofReal)⁻¹ :=
  svdIter_uTilde2_from_vTilde2 h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp) hS₀_ne
end CurveSylvester
private lemma a_mul_aConj_mul_u (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    A₀ * A₀ᴴ * U₀ = U₀ * (S₀.map Complex.ofReal) ^ 2 := by
  have h1 : A₀ᴴ * U₀ = V₀ * S₀.map Complex.ofReal := by
    rw [h_svd.eq_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, conjTranspose_map_ofReal_of_isDiag h_svd.s_isDiag,
      conjTranspose_map_ofReal_of_isDiag h_svd.sPerp_isDiag, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [h_svd.u_conjTranspose_mul, h_svd.uPerp_conjTranspose_mul_u, Matrix.mul_zero,
      Matrix.mul_zero, add_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc A₀, h1, h_svd.eq_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V₀ᴴ V₀, h_svd.v_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc V_perp₀ᴴ V₀, h_svd.vPerp_conjTranspose_mul_v, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, sq]
private lemma a_mul_aConj_mul_uPerp (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    A₀ * A₀ᴴ * U_perp₀ = U_perp₀ * (S_perp₀.map Complex.ofReal) ^ 2 := by
  have hswap : IsTruncatedSVD A₀ U_perp₀ S_perp₀ V_perp₀ U₀ S₀ V₀ :=
    ⟨by rw [add_comm]; exact h_svd.eq_add, h_svd.sPerp_isDiag, h_svd.s_isDiag, h_svd.sPerp_nonneg,
      h_svd.s_nonneg, h_svd.uPerp_conjTranspose_mul, h_svd.vPerp_conjTranspose_mul,
      h_svd.u_conjTranspose_mul, h_svd.v_conjTranspose_mul, h_svd.u_conjTranspose_mul_uPerp,
      h_svd.uPerp_conjTranspose_mul_u, h_svd.v_conjTranspose_mul_vPerp,
      h_svd.vPerp_conjTranspose_mul_v⟩; exact a_mul_aConj_mul_u hswap
private lemma uPerp_conjTranspose_mul_a_mul_aConj
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    U_perp₀ᴴ * (A₀ * A₀ᴴ) = (S_perp₀.map Complex.ofReal) ^ 2 * U_perp₀ᴴ := by
  have hS : ((S_perp₀.map Complex.ofReal) ^ 2)ᴴ = (S_perp₀.map Complex.ofReal) ^ 2 := by
    rw [sq, Matrix.conjTranspose_mul, conjTranspose_map_ofReal_of_isDiag h_svd.sPerp_isDiag]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS,
    Matrix.mul_assoc] using congrArg conjTranspose (a_mul_aConj_mul_uPerp h_svd)

/-- The right-hand side of the `u`-Sylvester equation (line 542) is orthogonal to `U₀`. -/
theorem svdIter_u_conjTranspose_mul_sylvester_u_rhs [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    U₀ᴴ * ((1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal +
      A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀) = 0 := by
  have h1 : U₀ᴴ * (1 - U₀ * U₀ᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h_svd.u_conjTranspose_mul,
      Matrix.one_mul, sub_self]
  have h2 : U₀ᴴ * (A₀ * (1 - V₀ * V₀ᴴ)) = 0 := by
    rw [← svdIter_A_mul_one_sub_v h_svd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_add, ← Matrix.mul_assoc U₀ᴴ, ← Matrix.mul_assoc U₀ᴴ, ← Matrix.mul_assoc U₀ᴴ, h1,
    Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc U₀ᴴ,
    ← Matrix.mul_assoc U₀ᴴ, h2, Matrix.zero_mul, Matrix.zero_mul]

/-- The right-hand side of the dual `v`-Sylvester equation (line 547) is orthogonal to `V₀`. -/
theorem svdIter_v_conjTranspose_mul_sylvester_v_rhs [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) :
    V₀ᴴ * ((1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal +
      A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀) = 0 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    svdIter_u_conjTranspose_mul_sylvester_u_rhs (dA := dAᴴ) (isTruncatedSVD_conjTranspose h_svd)

/-- Every matrix `U₀ * D` with `D` diagonal lies in the kernel of the `u`-Sylvester operator
`W ↦ W * S₀_ℂ^2 - A₀ * A₀ᴴ * W`, showing why `U₀ᴴ * W = 0` is needed for uniqueness. -/
theorem u_mul_diag_mem_ker_svdIter_sylvester_u
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    {D : Matrix ι₁ ι₁ ℂ} (hD : D.IsDiag) :
    (U₀ * D) * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * (U₀ * D) = 0 := by
  calc (U₀ * D) * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * (U₀ * D)
      = U₀ * (D * (S₀.map Complex.ofReal) ^ 2) - (A₀ * A₀ᴴ * U₀) * D := by
        simp only [Matrix.mul_assoc]
    _ = U₀ * (D * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * D) := by
        rw [a_mul_aConj_mul_u h_svd, Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by
      have hcomm : D * (S₀.map Complex.ofReal) ^ 2 = (S₀.map Complex.ofReal) ^ 2 * D := by
        rw [← hD.diagonal_diag, sq_map_ofReal_eq_diagonal_of_isDiag h_svd.s_isDiag,
          diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; ext i; ring
      rw [hcomm, sub_self, Matrix.mul_zero]

/-- Every matrix `V₀ * D` with `D` diagonal lies in the kernel of the dual `v`-Sylvester operator
`W ↦ W * S₀_ℂ^2 - A₀ᴴ * A₀ * W`, showing why `V₀ᴴ * W = 0` is needed for uniqueness. -/
theorem v_mul_diag_mem_ker_svdIter_sylvester_v
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    {D : Matrix ι₁ ι₁ ℂ} (hD : D.IsDiag) :
    (V₀ * D) * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * (V₀ * D) = 0 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    u_mul_diag_mem_ker_svdIter_sylvester_u (isTruncatedSVD_conjTranspose h_svd) hD

/-- Any orthogonal extension `U_top₀` satisfying
`U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1` is automatically orthogonal to both `U₀`
and `U_perp₀`, and hence satisfies `U_top₀ᴴ * A₀ = 0`. -/
theorem svdIter_uTop_conjTranspose_mul_A_eq_zero {ι₃ : Type*} [Fintype ι₃] [DecidableEq n]
    {U_top₀ : Matrix n ι₃ ℂ} (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1) :
    U₀ᴴ * U_top₀ = 0 ∧ U_perp₀ᴴ * U_top₀ = 0 ∧ U_top₀ᴴ * A₀ = 0 := by
  have h1 : (U₀ᴴ * U_top₀) * (U₀ᴴ * U_top₀)ᴴ = 0 := by
    have hmul := congrArg (fun M ↦ U₀ᴴ * M * U₀) hU_comp
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul, Matrix.one_mul,
      ← Matrix.mul_assoc U₀ᴴ U_perp₀, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul,
      add_zero 1, h_svd.u_conjTranspose_mul, ← Matrix.mul_assoc U₀ᴴ U_top₀] at hmul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact add_left_cancel (a := (1 : Matrix ι₁ ι₁ ℂ)) (by simpa only [add_zero] using hmul)
  have h2 : (U_perp₀ᴴ * U_top₀) * (U_perp₀ᴴ * U_top₀)ᴴ = 0 := by
    have hmul := congrArg (fun M ↦ U_perp₀ᴴ * M * U_perp₀) hU_comp
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc U_perp₀ᴴ U₀, h_svd.uPerp_conjTranspose_mul_u, Matrix.zero_mul,
      zero_add, ← Matrix.mul_assoc U_perp₀ᴴ U_perp₀, h_svd.uPerp_conjTranspose_mul,
      Matrix.one_mul, Matrix.one_mul, h_svd.uPerp_conjTranspose_mul,
      ← Matrix.mul_assoc U_perp₀ᴴ U_top₀] at hmul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact add_left_cancel (a := (1 : Matrix ι₂ ι₂ ℂ)) (by simpa only [add_zero] using hmul)
  have hUUt : U₀ᴴ * U_top₀ = 0 := mul_conjTranspose_eq_zero_imp h1
  have hUpUt : U_perp₀ᴴ * U_top₀ = 0 := mul_conjTranspose_eq_zero_imp h2
  refine ⟨hUUt, hUpUt, ?_⟩
  rw [h_svd.eq_add, Matrix.mul_add, ← Matrix.mul_assoc U_top₀ᴴ (U₀ * S₀.map Complex.ofReal),
    ← Matrix.mul_assoc U_top₀ᴴ U₀, (conjTranspose_mul_eq_zero_iff U₀ U_top₀).mpr hUUt,
    Matrix.zero_mul, Matrix.zero_mul, zero_add,
    ← Matrix.mul_assoc U_top₀ᴴ (U_perp₀ * S_perp₀.map Complex.ofReal),
    ← Matrix.mul_assoc U_top₀ᴴ U_perp₀, (conjTranspose_mul_eq_zero_iff U_perp₀ U_top₀).mpr hUpUt,
    Matrix.zero_mul, Matrix.zero_mul]

/-- Any right orthogonal extension `V_top₀` satisfying
`V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1` satisfies `V_top₀ᴴ * A₀ᴴ = 0`. -/
theorem svdIter_vTop_conjTranspose_mul_A_conjTranspose_eq_zero {ι₃ : Type*} [Fintype ι₃]
    [DecidableEq m] {V_top₀ : Matrix m ι₃ ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1) :
    V₀ᴴ * V_top₀ = 0 ∧ V_perp₀ᴴ * V_top₀ = 0 ∧ V_top₀ᴴ * A₀ᴴ = 0 :=
  svdIter_uTop_conjTranspose_mul_A_eq_zero (isTruncatedSVD_conjTranspose h_svd) hV_comp
private lemma uPerp_proj_sylv_eq
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) {W B : Matrix n ι₁ ℂ}
    (hW_sylv : W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = B) :
    (U_perp₀ᴴ * W) * diagonal (fun j ↦ ((S₀ j j ^ 2 : ℝ) : ℂ)) -
      diagonal (fun i ↦ ((S_perp₀ i i ^ 2 : ℝ) : ℂ)) * (U_perp₀ᴴ * W) = U_perp₀ᴴ * B := by
  have hmul := congrArg (fun M ↦ U_perp₀ᴴ * M) hW_sylv
  rw [Matrix.mul_sub, ← Matrix.mul_assoc U_perp₀ᴴ W, ← Matrix.mul_assoc U_perp₀ᴴ (A₀ * A₀ᴴ),
    uPerp_conjTranspose_mul_a_mul_aConj h_svd, Matrix.mul_assoc (S_perp₀.map Complex.ofReal ^ 2),
    sq_map_ofReal_eq_diagonal_of_isDiag h_svd.s_isDiag,
    sq_map_ofReal_eq_diagonal_of_isDiag h_svd.sPerp_isDiag] at hmul; exact hmul


/-- Existence and uniqueness of `W` solving `U₀ᴴ * W = 0` and
`W * S₀_ℂ^2 - A₀ * A₀ᴴ * W = B` (with `U₀ᴴ * B = 0`) under `U_perp₀ * U_perp₀ᴴ = 1 - U₀ * U₀ᴴ`. -/
theorem existsUnique_svdIter_sylvester_u_of_orth [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hU_comp : U_perp₀ * U_perp₀ᴴ = 1 - U₀ * U₀ᴴ)
    (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2) {B : Matrix n ι₁ ℂ} (hB : U₀ᴴ * B = 0) :
    ∃! W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = B := by
  obtain ⟨Z, hZ_eq, hZ_uniq⟩ := existsUnique_sylvester_diagonal
    (fun i j h ↦ h_sq_ne i j (Complex.ofReal_injective h)) (U_perp₀ᴴ * B)
  have hZ_eq' : Z * (S₀.map Complex.ofReal) ^ 2 - (S_perp₀.map Complex.ofReal) ^ 2 * Z =
      U_perp₀ᴴ * B := by
    rwa [sq_map_ofReal_eq_diagonal_of_isDiag h_svd.s_isDiag,
      sq_map_ofReal_eq_diagonal_of_isDiag h_svd.sPerp_isDiag]
  refine ⟨U_perp₀ * Z,
    ⟨by rw [← Matrix.mul_assoc, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul], ?_⟩, ?_⟩
  · calc (U_perp₀ * Z) * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * (U_perp₀ * Z)
        = U_perp₀ * (Z * (S₀.map Complex.ofReal) ^ 2 - (S_perp₀.map Complex.ofReal) ^ 2 * Z) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc (A₀ * A₀ᴴ) U_perp₀,
            a_mul_aConj_mul_uPerp h_svd]
      _ = B := by
          rw [hZ_eq', ← Matrix.mul_assoc, hU_comp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
            hB, Matrix.mul_zero, sub_zero]
  · intro W ⟨hW_orth, hW_sylv⟩
    have hW_repr : W = U_perp₀ * (U_perp₀ᴴ * W) := by
      conv_lhs => rw [← Matrix.one_mul W, ← sub_add_cancel 1 (U₀ * U₀ᴴ), ← hU_comp]
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hW_orth, Matrix.mul_zero, add_zero]
    rw [hW_repr, hZ_uniq (U_perp₀ᴴ * W) (uPerp_proj_sylv_eq h_svd hW_sylv)]

/-- Existence and uniqueness of `W` solving `U₀ᴴ * W = 0` and
`W * S₀_ℂ^2 - A₀ * A₀ᴴ * W = B` under an orthogonal extension `U_top₀` (covering tall, square,
and wide matrices). -/
theorem existsUnique_svdIter_sylvester_u_ext_of_orth {ι₃ : Type*} [Fintype ι₃] [DecidableEq n]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) {U_top₀ : Matrix n ι₃ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hS₀_ne : ∀ j, S₀ j j ≠ 0) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    {B : Matrix n ι₁ ℂ} (hB : U₀ᴴ * B = 0) :
    ∃! W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = B := by
  obtain ⟨hUUt, _, hUtA⟩ := svdIter_uTop_conjTranspose_mul_A_eq_zero h_svd hU_comp
  obtain ⟨Z_perp, hZ_eq, hZ_uniq⟩ := existsUnique_sylvester_diagonal
    (fun i j h ↦ h_sq_ne i j (Complex.ofReal_injective h)) (U_perp₀ᴴ * B)
  have hZ_eq' : Z_perp * (S₀.map Complex.ofReal) ^ 2 -
      (S_perp₀.map Complex.ofReal) ^ 2 * Z_perp = U_perp₀ᴴ * B := by
    rwa [sq_map_ofReal_eq_diagonal_of_isDiag h_svd.s_isDiag,
      sq_map_ofReal_eq_diagonal_of_isDiag h_svd.sPerp_isDiag]
  let Dinv : Matrix ι₁ ι₁ ℂ := diagonal fun j ↦ ((S₀ j j ^ 2 : ℝ) : ℂ)⁻¹
  let Z_top : Matrix ι₃ ι₁ ℂ := U_top₀ᴴ * B * Dinv
  have hZ_top_eq : Z_top * (S₀.map Complex.ofReal) ^ 2 = U_top₀ᴴ * B := by
    dsimp only [Z_top, Dinv]
    rw [Matrix.mul_assoc, sq_map_ofReal_eq_diagonal_of_isDiag h_svd.s_isDiag, ← map_ofReal_diagonal]
    have hinv : (diagonal fun j ↦ ((S₀ j j ^ 2 : ℝ) : ℂ)⁻¹) *
        (diagonal fun i ↦ S₀ i i ^ 2).map Complex.ofReal = 1 := by
      simpa only [Complex.ofReal_inv] using diagonal_ofReal_inv_mul fun j ↦ pow_ne_zero 2 (hS₀_ne j)
    rw [hinv, Matrix.mul_one]
  have hAA_Ut : A₀ * A₀ᴴ * U_top₀ = 0 := by
    have hAt : A₀ᴴ * U_top₀ = 0 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_zero] using congrArg conjTranspose hUtA
    rw [Matrix.mul_assoc, hAt, Matrix.mul_zero]
  refine ⟨U_perp₀ * Z_perp + U_top₀ * Z_top, ⟨by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul,
        zero_add, ← Matrix.mul_assoc, hUUt, Matrix.zero_mul], ?_⟩, ?_⟩
  · have h_perp : (U_perp₀ * Z_perp) * (S₀.map Complex.ofReal) ^ 2 -
        A₀ * A₀ᴴ * (U_perp₀ * Z_perp) = U_perp₀ * (U_perp₀ᴴ * B) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (A₀ * A₀ᴴ) U_perp₀,
        a_mul_aConj_mul_uPerp h_svd]; rw [← Matrix.mul_sub, hZ_eq']
    have h_top : (U_top₀ * Z_top) * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * (U_top₀ * Z_top) =
        U_top₀ * (U_top₀ᴴ * B) := by
      rw [Matrix.mul_assoc U_top₀, hZ_top_eq, ← Matrix.mul_assoc (A₀ * A₀ᴴ), hAA_Ut,
        Matrix.zero_mul, sub_zero]
    have hsub : U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1 - U₀ * U₀ᴴ := by rw [← hU_comp]; abel
    calc (U_perp₀ * Z_perp + U_top₀ * Z_top) * (S₀.map Complex.ofReal) ^ 2 -
          A₀ * A₀ᴴ * (U_perp₀ * Z_perp + U_top₀ * Z_top)
        = U_perp₀ * (U_perp₀ᴴ * B) + U_top₀ * (U_top₀ᴴ * B) := by
          rw [← h_perp, ← h_top, Matrix.add_mul, Matrix.mul_add]; abel
      _ = B := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hsub, Matrix.sub_mul,
            Matrix.one_mul, Matrix.mul_assoc, hB, Matrix.mul_zero, sub_zero]
  · intro W ⟨hW_orth, hW_sylv⟩
    have hZ_top_W : U_top₀ᴴ * W = Z_top := by
      have hmul := congrArg (fun M ↦ U_top₀ᴴ * M) hW_sylv
      rw [Matrix.mul_sub, ← Matrix.mul_assoc U_top₀ᴴ W, ← Matrix.mul_assoc U_top₀ᴴ (A₀ * A₀ᴴ) W,
        ← Matrix.mul_assoc U_top₀ᴴ A₀ A₀ᴴ, hUtA, Matrix.zero_mul, Matrix.zero_mul, sub_zero] at hmul
      have hmul' := congrArg (fun M ↦ M * Dinv) hmul; rwa [Matrix.mul_assoc (U_top₀ᴴ * W),
        sq_map_ofReal_mul_diag_inv_eq_one h_svd.s_isDiag hS₀_ne, Matrix.mul_one] at hmul'
    have hW_repr : W = U_perp₀ * (U_perp₀ᴴ * W) + U_top₀ * (U_top₀ᴴ * W) := by
      conv_lhs => rw [← Matrix.one_mul W, ← hU_comp]
      simp only [Matrix.add_mul, Matrix.mul_assoc, hW_orth, Matrix.mul_zero, zero_add]
    rw [hW_repr, hZ_uniq (U_perp₀ᴴ * W) (uPerp_proj_sylv_eq h_svd hW_sylv), hZ_top_W]

/-- Constrained existence and uniqueness for the iterative `u`-Sylvester equation (line 542) under
`U_perp₀ * U_perp₀ᴴ = 1 - U₀ * U₀ᴴ` and `S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2`. -/
theorem existsUnique_svdIter_sylvester_u [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hU_comp : U_perp₀ * U_perp₀ᴴ = 1 - U₀ * U₀ᴴ) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    let rhs := (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀
    (∃! W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = rhs) ∧
      ∀ W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 →
        W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = rhs → W = svdUTilde2Iter U₀ dU := by
  dsimp only; obtain ⟨_, _, huniq⟩ := existsUnique_svdIter_sylvester_u_of_orth h_svd hU_comp h_sq_ne
    (svdIter_u_conjTranspose_mul_sylvester_u_rhs (dA := dA) h_svd)
  have h1 := u_conjTranspose_mul_svdUTilde2Iter (dU := dU) h_svd.u_conjTranspose_mul
  have h2 := svdIter_sylvester_u h_svd h_dA h_orthU h_orthV
  have h_eq : ∀ W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 → W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W =
      (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ →
      W = svdUTilde2Iter U₀ dU := fun W hw1 hw2 ↦ (huniq W ⟨hw1, hw2⟩).trans (huniq _ ⟨h1, h2⟩).symm
  exact ⟨⟨svdUTilde2Iter U₀ dU, ⟨h1, h2⟩, fun W hw ↦ h_eq W hw.1 hw.2⟩, h_eq⟩

/-- Constrained existence and uniqueness for the iterative `u`-Sylvester equation (line 542) under
an orthogonal extension `U_top₀` (covering tall, square, and wide matrices). -/
theorem existsUnique_svdIter_sylvester_u_of_ext {ι₃ : Type*} [Fintype ι₃]
    [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) {U_top₀ : Matrix n ι₃ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ + U_top₀ * U_top₀ᴴ = 1)
    (hS₀_ne : ∀ j, S₀ j j ≠ 0) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    let rhs := (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀
    (∃! W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = rhs) ∧
      ∀ W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 →
        W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W = rhs → W = svdUTilde2Iter U₀ dU := by
  dsimp only
  obtain ⟨_, _, huniq⟩ := existsUnique_svdIter_sylvester_u_ext_of_orth h_svd hU_comp hS₀_ne h_sq_ne
    (svdIter_u_conjTranspose_mul_sylvester_u_rhs (dA := dA) h_svd)
  have h1 := u_conjTranspose_mul_svdUTilde2Iter (dU := dU) h_svd.u_conjTranspose_mul
  have h2 := svdIter_sylvester_u h_svd h_dA h_orthU h_orthV
  have h_eq : ∀ W : Matrix n ι₁ ℂ, U₀ᴴ * W = 0 → W * (S₀.map Complex.ofReal) ^ 2 - A₀ * A₀ᴴ * W =
      (1 - U₀ * U₀ᴴ) * dA * V₀ * S₀.map Complex.ofReal + A₀ * (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ →
      W = svdUTilde2Iter U₀ dU := fun W hw1 hw2 ↦ (huniq W ⟨hw1, hw2⟩).trans (huniq _ ⟨h1, h2⟩).symm
  exact ⟨⟨svdUTilde2Iter U₀ dU, ⟨h1, h2⟩, fun W hw ↦ h_eq W hw.1 hw.2⟩, h_eq⟩

/-- Existence and uniqueness of `W` solving `V₀ᴴ * W = 0` and `W * S₀_ℂ^2 - A₀ᴴ * A₀ * W = B`
under `V_perp₀ * V_perp₀ᴴ = 1 - V₀ * V₀ᴴ`. -/
theorem existsUnique_svdIter_sylvester_v_of_orth [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hV_comp : V_perp₀ * V_perp₀ᴴ = 1 - V₀ * V₀ᴴ)
    (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2) {B : Matrix m ι₁ ℂ} (hB : V₀ᴴ * B = 0) :
    ∃! W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = B := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    existsUnique_svdIter_sylvester_u_of_orth (isTruncatedSVD_conjTranspose h_svd) hV_comp h_sq_ne hB

/-- Existence and uniqueness of `W` solving `V₀ᴴ * W = 0` and `W * S₀_ℂ^2 - A₀ᴴ * A₀ * W = B`
under an orthogonal extension `V_top₀`. -/
theorem existsUnique_svdIter_sylvester_v_ext_of_orth {ι₃ : Type*} [Fintype ι₃] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) {V_top₀ : Matrix m ι₃ ℂ}
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1)
    (hS₀_ne : ∀ j, S₀ j j ≠ 0) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    {B : Matrix m ι₁ ℂ} (hB : V₀ᴴ * B = 0) :
    ∃! W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = B := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    existsUnique_svdIter_sylvester_u_ext_of_orth (isTruncatedSVD_conjTranspose h_svd) hV_comp
      hS₀_ne h_sq_ne hB

/-- Constrained existence and uniqueness for the dual `v`-Sylvester equation (line 547) under
`V_perp₀ * V_perp₀ᴴ = 1 - V₀ * V₀ᴴ` and `S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2`. -/
theorem existsUnique_svdIter_sylvester_v [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hV_comp : V_perp₀ * V_perp₀ᴴ = 1 - V₀ * V₀ᴴ) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    let rhs := (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal + A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀
    (∃! W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = rhs) ∧
      ∀ W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 →
        W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = rhs → W = svdVTilde2Iter V₀ dV := by
  dsimp only; obtain ⟨_, _, huniq⟩ := existsUnique_svdIter_sylvester_v_of_orth h_svd hV_comp h_sq_ne
    (svdIter_v_conjTranspose_mul_sylvester_v_rhs (dA := dA) h_svd)
  have h1 := v_conjTranspose_mul_svdVTilde2Iter (dV := dV) h_svd.v_conjTranspose_mul
  have h2 := svdIter_sylvester_v h_svd h_dA h_orthU h_orthV
  exact ⟨⟨svdVTilde2Iter V₀ dV, ⟨h1, h2⟩, fun W hw ↦ (huniq W hw).trans (huniq _ ⟨h1, h2⟩).symm⟩,
    fun W hw1 hw2 ↦ (huniq W ⟨hw1, hw2⟩).trans (huniq _ ⟨h1, h2⟩).symm⟩

/-- Constrained existence and uniqueness for the dual `v`-Sylvester equation (line 547) under an
orthogonal extension `V_top₀`. -/
theorem existsUnique_svdIter_sylvester_v_of_ext {ι₃ : Type*} [Fintype ι₃]
    [DecidableEq n] [DecidableEq m]
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀) {V_top₀ : Matrix m ι₃ ℂ}
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ + V_top₀ * V_top₀ᴴ = 1)
    (hS₀_ne : ∀ j, S₀ j j ≠ 0) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    let rhs := (1 - V₀ * V₀ᴴ) * dAᴴ * U₀ * S₀.map Complex.ofReal + A₀ᴴ * (1 - U₀ * U₀ᴴ) * dA * V₀
    (∃! W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 ∧ W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = rhs) ∧
      ∀ W : Matrix m ι₁ ℂ, V₀ᴴ * W = 0 →
        W * (S₀.map Complex.ofReal) ^ 2 - A₀ᴴ * A₀ * W = rhs → W = svdVTilde2Iter V₀ dV := by
  dsimp only
  obtain ⟨_, _, huniq⟩ := existsUnique_svdIter_sylvester_v_ext_of_orth h_svd hV_comp hS₀_ne h_sq_ne
    (svdIter_v_conjTranspose_mul_sylvester_v_rhs (dA := dA) h_svd)
  have h1 := v_conjTranspose_mul_svdVTilde2Iter (dV := dV) h_svd.v_conjTranspose_mul
  have h2 := svdIter_sylvester_v h_svd h_dA h_orthU h_orthV
  exact ⟨⟨svdVTilde2Iter V₀ dV, ⟨h1, h2⟩, fun W hw ↦ (huniq W hw).trans (huniq _ ⟨h1, h2⟩).symm⟩,
    fun W hw1 hw2 ↦ (huniq W ⟨hw1, hw2⟩).trans (huniq _ ⟨h1, h2⟩).symm⟩
end SylvesterAndRecovery
end Section25Sylvester
end Papers.arxiv_2511_14651
