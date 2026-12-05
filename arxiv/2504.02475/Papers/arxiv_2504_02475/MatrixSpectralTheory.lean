module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import PaperLib.NumericalAnalysis.NonlinearEquations.PiecewiseAffine
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Properties and Positivity of Leading Principal Minors for Tridiagonal Matrices

Formalization of Section 5.1 (`\section{Unique solvability}`, lines 544–603) of David Hötten,
Jenny Niebsch, Ronny Ramlau, and Walter Zulehner, *"Heat Conduction with Phase Change in Permafrost
Modules of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `tridiagSymmScalingAux`, `tridiagSymmScaling`, `tridiagSymmScaling_pos`,
  `tridiagSymmOffDiag`, `tridiagSymmOffDiag_neg`, `diagonal_inv_mul_tridiag_mul_diagonal`,
  `charpoly_tridiag_eq_symm`: positive diagonal similarity transformation
  `D⁻¹ * T * D = Matrix.tridiag n a s s` with `s k = -Real.sqrt (b k * c k)` for real
  tridiagonal matrices with negative off-diagonal entries (`b k < 0`, `c k < 0`).
- `charpoly_splits_of_tridiag_neg`, `im_eq_zero_of_root_charpoly_tridiag_neg`,
  `eq_of_tridiag_sub_smul_mulVec_eq_zero`, `ker_sub_smul_subsingleton_of_tridiag_neg`,
  `finrank_ker_sub_smul_le_one_of_tridiag_neg`, `separable_charpoly_of_tridiag_neg`,
  `rootMultiplicity_charpoly_eq_one_of_tridiag_neg`: Gantmacher–Krein spectral theorem
  establishing that every real tridiagonal matrix with strictly
  negative subdiagonal and superdiagonal entries has real and simple eigenvalues.
- `re_pos_of_hasEigenvalue_of_isStrictlyRowDiagDominant`,
  `re_pos_of_hasEigenvalue_of_isStrictlyColDiagDominant`: Gershgorin corollary proving strict
  positivity of real parts of all complex
  eigenvalues for strictly row or column diagonally dominant real matrices with positive
  diagonal.
- `IsColumnSignCoupledTridiag`, `det_tridiag_col_zero_split`,
  `charpoly_tridiag_col_zero_split`, `det_pos_of_specialTridiag`,
  `leadingPrincipalMinor_pos_of_specialTridiag`: column-decoupling splitting and strict
  positivity of all leading principal minors for strictly column
  diagonally dominant tridiagonal matrices with positive diagonal whose column off-diagonals
  either jointly vanish or are jointly negative.
- `fin_three_neg_tridiag_witness`, `fin_three_decoupled_specialTridiag_witness`: concrete `3 × 3`
  non-vacuity witnesses for both coupled negative off-diagonals and column-decoupled tridiagonal
  matrices.

## Source correspondence

- Real and simple spectrum of real tridiagonal matrices with negative off-diagonals
  (`\label{th:realTridiag2}`, citing Gantmacher & Krein 2002):
  `main.tex` (lines 558–564).
- Positive real part of eigenvalues under strict diagonal dominance:
  `main.tex` (lines 569–571).
- Strict positivity of leading principal minors for column-sign-coupled strictly diagonally
  dominant tridiagonal matrices:
  `main.tex` (lines 576–602).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_02475

/-! ### 1. Positive Diagonal Similarity Scaling for Tridiagonal Matrices -/

/-- Auxiliary `ℕ`-indexed recursion for the positive diagonal similarity scaling
`d 0 = 1`, `d (k + 1) = d k * Real.sqrt (b k / c k)` symmetrizing a real tridiagonal matrix
with negative subdiagonal and superdiagonal entries. -/
noncomputable def tridiagSymmScalingAux {n : ℕ} (b c : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < n - 1 then
      tridiagSymmScalingAux b c k * Real.sqrt (b ⟨k, hk⟩ / c ⟨k, hk⟩)
    else 0

@[simp]
theorem tridiagSymmScalingAux_zero {n : ℕ} (b c : Fin (n - 1) → ℝ) :
    tridiagSymmScalingAux b c 0 = 1 :=
  rfl

@[simp]
theorem tridiagSymmScalingAux_succ {n : ℕ} (b c : Fin (n - 1) → ℝ) {k : ℕ} (hk : k < n - 1) :
    tridiagSymmScalingAux b c (k + 1) =
      tridiagSymmScalingAux b c k * Real.sqrt (b ⟨k, hk⟩ / c ⟨k, hk⟩) := by
  simp [tridiagSymmScalingAux, hk]

/-- Positive diagonal similarity scaling vector `d : Fin n → ℝ` defined inductively by
`d 0 = 1` and `d (k + 1) = d k * Real.sqrt (b k / c k)`. -/
noncomputable def tridiagSymmScaling {n : ℕ} (b c : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  tridiagSymmScalingAux b c i.1

/-- Definitional unfolding of `tridiagSymmScaling`. -/
theorem tridiagSymmScaling_def {n : ℕ} (b c : Fin (n - 1) → ℝ) (i : Fin n) :
    tridiagSymmScaling b c i = tridiagSymmScalingAux b c i.1 :=
  rfl

@[simp]
theorem tridiagSymmScaling_zero {n : ℕ} [NeZero n] (b c : Fin (n - 1) → ℝ) :
    tridiagSymmScaling b c 0 = 1 :=
  rfl

@[simp]
theorem tridiagSymmScaling_succ {n : ℕ} (b c : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    tridiagSymmScaling b c ⟨k.1 + 1, by omega⟩ =
      tridiagSymmScaling b c ⟨k.1, by omega⟩ * Real.sqrt (b k / c k) := by
  simp [tridiagSymmScaling, k.isLt]

private lemma tridiagSymmScalingAux_pos {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    ∀ m : ℕ, m < n → 0 < tridiagSymmScalingAux b c m
  | 0, _ => by simp
  | m + 1, hm => by
    have hm1 : m < n - 1 := by omega
    rw [tridiagSymmScalingAux_succ b c hm1]
    exact mul_pos (tridiagSymmScalingAux_pos hb hc m (by omega))
      (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (hb ⟨m, hm1⟩) (hc ⟨m, hm1⟩)))

/-- When all subdiagonal and superdiagonal entries `b k` and `c k` are strictly negative,
every entry of `tridiagSymmScaling b c` is strictly positive. -/
theorem tridiagSymmScaling_pos {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) (i : Fin n) :
    0 < tridiagSymmScaling b c i :=
  tridiagSymmScalingAux_pos hb hc i.1 i.isLt

/-- Symmetrized off-diagonal vector `s k = -Real.sqrt (b k * c k)` for a real tridiagonal
matrix with strictly negative subdiagonal and superdiagonal entries. -/
noncomputable def tridiagSymmOffDiag {n : ℕ} (b c : Fin (n - 1) → ℝ) (k : Fin (n - 1)) : ℝ :=
  -Real.sqrt (b k * c k)

/-- Definitional unfolding of `tridiagSymmOffDiag`. -/
theorem tridiagSymmOffDiag_def {n : ℕ} (b c : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    tridiagSymmOffDiag b c k = -Real.sqrt (b k * c k) :=
  rfl

/-- Every symmetrized off-diagonal entry `tridiagSymmOffDiag b c k` is strictly negative when
`b k < 0` and `c k < 0`. -/
theorem tridiagSymmOffDiag_neg {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) (k : Fin (n - 1)) :
    tridiagSymmOffDiag b c k < 0 := by
  rw [tridiagSymmOffDiag_def, neg_lt_zero]
  exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (hb k) (hc k))

private lemma neg_mul_sqrt_div_of_neg {x y : ℝ} (hy : y < 0) :
    y * Real.sqrt (x / y) = -Real.sqrt (x * y) := by
  have hy_pos : 0 < -y := neg_pos.mpr hy
  have hprod : (-y) ^ 2 * (x / y) = x * y := by
    have hy_ne : y ≠ 0 := hy.ne
    field_simp [hy_ne]
  have hpos_eq : (-y) * Real.sqrt (x / y) = Real.sqrt (x * y) := by
    calc
      (-y) * Real.sqrt (x / y) = Real.sqrt ((-y) ^ 2) * Real.sqrt (x / y) := by
        rw [Real.sqrt_sq hy_pos.le]
      _ = Real.sqrt ((-y) ^ 2 * (x / y)) := (Real.sqrt_mul (sq_nonneg (-y)) _).symm
      _ = Real.sqrt (x * y) := by rw [hprod]
  linarith

private lemma inv_sqrt_div_mul_of_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    (Real.sqrt (x / y))⁻¹ * x = -Real.sqrt (x * y) := by
  have hdiv_pos : 0 < x / y := div_pos_of_neg_of_neg hx hy
  have hsqrt_ne : Real.sqrt (x / y) ≠ 0 := (Real.sqrt_pos.mpr hdiv_pos).ne'
  have hy_ne : y ≠ 0 := hy.ne
  have hx_eq : x = y * (Real.sqrt (x / y) * Real.sqrt (x / y)) := by
    rw [Real.mul_self_sqrt hdiv_pos.le]
    field_simp [hy_ne]
  calc
    (Real.sqrt (x / y))⁻¹ * x =
        (Real.sqrt (x / y))⁻¹ * (y * (Real.sqrt (x / y) * Real.sqrt (x / y))) := by
      congr 1
    _ = ((Real.sqrt (x / y))⁻¹ * Real.sqrt (x / y)) * (y * Real.sqrt (x / y)) := by ring
    _ = y * Real.sqrt (x / y) := by rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = -Real.sqrt (x * y) := neg_mul_sqrt_div_of_neg hy

private lemma tridiag_apply_superdiag_of_eq {n : ℕ} {R : Type*} [Zero R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) {i j : Fin n} (h : i.1 + 1 = j.1) :
    Matrix.tridiag n a b c i j = c ⟨i.1, by omega⟩ :=
  (congrArg (Matrix.tridiag n a b c i) (Fin.ext h.symm)).trans
    (Matrix.tridiag_superdiag a b c ⟨i.1, by omega⟩)

private lemma tridiag_apply_subdiag_of_eq {n : ℕ} {R : Type*} [Zero R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) {i j : Fin n} (h : j.1 + 1 = i.1) :
    Matrix.tridiag n a b c i j = b ⟨j.1, by omega⟩ :=
  (congrFun (congrArg (Matrix.tridiag n a b c) (Fin.ext h.symm)) j).trans
    (Matrix.tridiag_subdiag a b c ⟨j.1, by omega⟩)

private lemma diagonal_tridiagSymmScaling_mul_inv {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    Matrix.diagonal (tridiagSymmScaling b c) *
        Matrix.diagonal (fun i ↦ (tridiagSymmScaling b c i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(tridiagSymmScaling_pos hb hc i).ne']
  · simp [hij]

private lemma inv_diagonal_tridiagSymmScaling_mul {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    Matrix.diagonal (fun i ↦ (tridiagSymmScaling b c i)⁻¹) *
        Matrix.diagonal (tridiagSymmScaling b c) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(tridiagSymmScaling_pos hb hc i).ne']
  · simp [hij]

/-- **Positive diagonal similarity symmetrization**: for `T = Matrix.tridiag n a b c` over `ℝ`
with `b k < 0` and `c k < 0`, conjugating `T` by `Matrix.diagonal (tridiagSymmScaling b c)`
produces the real symmetric tridiagonal matrix `Matrix.tridiag n a s s` with
`s k = -Real.sqrt (b k * c k)`. -/
theorem diagonal_inv_mul_tridiag_mul_diagonal {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    (Matrix.diagonal (tridiagSymmScaling b c))⁻¹ * Matrix.tridiag n a b c *
        Matrix.diagonal (tridiagSymmScaling b c) =
      Matrix.tridiag n a (tridiagSymmOffDiag b c) (tridiagSymmOffDiag b c) := by
  have hinv : (Matrix.diagonal (tridiagSymmScaling b c))⁻¹ =
      Matrix.diagonal (fun i ↦ (tridiagSymmScaling b c i)⁻¹) :=
    Matrix.inv_eq_right_inv (diagonal_tridiagSymmScaling_mul_inv hb hc)
  rw [hinv]
  set d := tridiagSymmScaling b c
  set s := tridiagSymmOffDiag b c
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  by_cases hij : i = j
  · subst hij
    have hdi_ne : d i ≠ 0 := (tridiagSymmScaling_pos hb hc i).ne'
    simp only [Matrix.tridiag_apply_self]
    rw [mul_comm ((d i)⁻¹) (a i), mul_assoc, inv_mul_cancel₀ hdi_ne, mul_one]
  · by_cases h1 : i.1 + 1 = j.1
    · rw [tridiag_apply_superdiag_of_eq a b c h1, tridiag_apply_superdiag_of_eq a s s h1]
      let k : Fin (n - 1) := ⟨i.1, by omega⟩
      have hdk : d j = d i * Real.sqrt (b k / c k) := by
        have hstep := tridiagSymmScaling_succ b c k
        have hj_eq : (⟨k.1 + 1, by omega⟩ : Fin n) = j := Fin.ext h1
        simpa [hj_eq] using hstep
      have hdi_ne : d i ≠ 0 := (tridiagSymmScaling_pos hb hc i).ne'
      rw [hdk]
      calc
        (d i)⁻¹ * c k * (d i * Real.sqrt (b k / c k)) =
            ((d i)⁻¹ * d i) * (c k * Real.sqrt (b k / c k)) := by ring
        _ = c k * Real.sqrt (b k / c k) := by rw [inv_mul_cancel₀ hdi_ne, one_mul]
        _ = s k := neg_mul_sqrt_div_of_neg (hc k)
    · by_cases h2 : j.1 + 1 = i.1
      · rw [tridiag_apply_subdiag_of_eq a b c h2, tridiag_apply_subdiag_of_eq a s s h2]
        let k : Fin (n - 1) := ⟨j.1, by omega⟩
        have hdk : d i = d j * Real.sqrt (b k / c k) := by
          have hstep := tridiagSymmScaling_succ b c k
          have hi_eq : (⟨k.1 + 1, by omega⟩ : Fin n) = i := Fin.ext h2
          simpa [hi_eq] using hstep
        have hdj_ne : d j ≠ 0 := (tridiagSymmScaling_pos hb hc j).ne'
        rw [hdk, mul_inv]
        calc
          ((d j)⁻¹ * (Real.sqrt (b k / c k))⁻¹) * b k * d j =
              ((d j)⁻¹ * d j) * ((Real.sqrt (b k / c k))⁻¹ * b k) := by ring
          _ = (Real.sqrt (b k / c k))⁻¹ * b k := by rw [inv_mul_cancel₀ hdj_ne, one_mul]
          _ = s k := inv_sqrt_div_mul_of_neg (hb k) (hc k)
      · rw [Matrix.tridiag_apply_of_not_adj a b c hij h1 h2,
          Matrix.tridiag_apply_of_not_adj a s s hij h1 h2, mul_zero, zero_mul]

/-- **Characteristic polynomial equality under positive diagonal symmetrization**:
`Matrix.tridiag n a b c` and `Matrix.tridiag n a (tridiagSymmOffDiag b c) (tridiagSymmOffDiag b c)`
share the exact same characteristic polynomial over `ℝ`. -/
theorem charpoly_tridiag_eq_symm {n : ℕ} (a : Fin n → ℝ) {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    (Matrix.tridiag n a b c).charpoly =
      (Matrix.tridiag n a (tridiagSymmOffDiag b c) (tridiagSymmOffDiag b c)).charpoly := by
  let P : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨Matrix.diagonal (tridiagSymmScaling b c),
      Matrix.diagonal (fun i ↦ (tridiagSymmScaling b c i)⁻¹),
      diagonal_tridiagSymmScaling_mul_inv hb hc,
      inv_diagonal_tridiagSymmScaling_mul hb hc⟩
  have hPinv : (P.val)⁻¹ = P⁻¹.val :=
    Matrix.inv_eq_right_inv P.mul_inv
  have hconj : P⁻¹.val * Matrix.tridiag n a b c * P.val =
      Matrix.tridiag n a (tridiagSymmOffDiag b c) (tridiagSymmOffDiag b c) := by
    have hinv : (Matrix.diagonal (tridiagSymmScaling b c))⁻¹ = P⁻¹.val :=
      Matrix.inv_eq_right_inv (diagonal_tridiagSymmScaling_mul_inv hb hc)
    rw [← hinv]
    exact diagonal_inv_mul_tridiag_mul_diagonal a hb hc
  rw [← hconj, ← hPinv]
  exact (Matrix.charpoly_units_conj' P (Matrix.tridiag n a b c)).symm

/-! ### 2. Real and Simple Eigenvalues of Tridiagonal Matrices (Gantmacher–Krein) -/

/-- Every `n × n` real tridiagonal matrix `Matrix.tridiag n a b c` with strictly negative
subdiagonal and superdiagonal entries (`b k < 0` and `c k < 0`) has a characteristic polynomial
that splits over `ℝ`. -/
theorem charpoly_splits_of_tridiag_neg {n : ℕ} (a : Fin n → ℝ) {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    (Matrix.tridiag n a b c).charpoly.Splits := by
  rw [charpoly_tridiag_eq_symm a hb hc]
  exact (Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_tridiag_self a (tridiagSymmOffDiag b c))).splits_charpoly

/-- Every complex root `μ : ℂ` of the characteristic polynomial of a real tridiagonal matrix
with strictly negative subdiagonal and superdiagonal entries satisfies `μ.im = 0`. -/
theorem im_eq_zero_of_root_charpoly_tridiag_neg {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) {μ : ℂ}
    (hμ : ((Matrix.tridiag n a b c).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ) :
    μ.im = 0 := by
  rw [charpoly_tridiag_eq_symm a hb hc] at hμ
  have hS := Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_tridiag_self a (tridiagSymmOffDiag b c))
  rw [hS.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_finsetProd] at hμ
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hμ
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hi
  have hμ_eq : μ = (hS.eigenvalues i : ℂ) := sub_eq_zero.mp hi
  rw [hμ_eq, Complex.ofReal_im]

private lemma tridiag_sub_smul_mulVec_apply {n : ℕ} (a : Fin n → ℝ) (b c : Fin (n - 1) → ℝ)
    (μ : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    ((Matrix.tridiag n a b c - μ • 1) *ᵥ w) i =
      (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * w ⟨i.1 - 1, by omega⟩ else 0) +
        (a i - μ) * w i +
        (if h : i.1 + 1 < n then c ⟨i.1, by omega⟩ * w ⟨i.1 + 1, h⟩ else 0) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec_tridiag_apply]
  ring

private lemma eq_of_tridiag_sub_smul_mulVec_eq_zero_aux {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hc : ∀ k, c k < 0) (μ : ℝ) {u v : Fin n → ℝ}
    (hu : (Matrix.tridiag n a b c - μ • 1) *ᵥ u = 0)
    (hv : (Matrix.tridiag n a b c - μ • 1) *ᵥ v = 0)
    (h0 : ∀ h : 0 < n, u ⟨0, h⟩ = v ⟨0, h⟩) :
    ∀ k : ℕ, ∀ hk : k < n, u ⟨k, hk⟩ = v ⟨k, hk⟩
  | 0, hk => h0 hk
  | k + 1, hk1 => by
    have hk : k < n := by omega
    have hprev : u ⟨k, hk⟩ = v ⟨k, hk⟩ :=
      eq_of_tridiag_sub_smul_mulVec_eq_zero_aux a hc μ hu hv h0 k hk
    have hu_k := congrFun hu ⟨k, hk⟩
    have hv_k := congrFun hv ⟨k, hk⟩
    rw [tridiag_sub_smul_mulVec_apply] at hu_k hv_k
    simp only [Pi.zero_apply, hk1, ↓reduceDIte] at hu_k hv_k
    have hsub_eq :
        (if h : 0 < k then b ⟨k - 1, by omega⟩ * u ⟨k - 1, by omega⟩ else 0) =
          (if h : 0 < k then b ⟨k - 1, by omega⟩ * v ⟨k - 1, by omega⟩ else 0) := by
      split_ifs with hpos
      · rw [eq_of_tridiag_sub_smul_mulVec_eq_zero_aux a hc μ hu hv h0 (k - 1) (by omega)]
      · rfl
    simp only [hsub_eq, hprev] at hu_k
    have hck_ne : c ⟨k, by omega⟩ ≠ 0 := (hc ⟨k, by omega⟩).ne
    have hmul : c ⟨k, by omega⟩ * u ⟨k + 1, hk1⟩ = c ⟨k, by omega⟩ * v ⟨k + 1, hk1⟩ := by
      linarith [hu_k, hv_k]
    exact mul_left_cancel₀ hck_ne hmul

/-- **Initial-entry uniqueness for tridiagonal eigenvectors**: if `T = Matrix.tridiag n a b c` has
strictly negative superdiagonal entries (`c k < 0`), any two solutions `u, v : Fin n → ℝ` of
`(T - μ • 1) *ᵥ w = 0` that agree at index `0` (when `0 < n`) are identical. -/
theorem eq_of_tridiag_sub_smul_mulVec_eq_zero {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hc : ∀ k, c k < 0) (μ : ℝ) {u v : Fin n → ℝ}
    (hu : (Matrix.tridiag n a b c - μ • 1) *ᵥ u = 0)
    (hv : (Matrix.tridiag n a b c - μ • 1) *ᵥ v = 0)
    (h0 : ∀ h : 0 < n, u ⟨0, h⟩ = v ⟨0, h⟩) :
    u = v :=
  funext fun i ↦ eq_of_tridiag_sub_smul_mulVec_eq_zero_aux a hc μ hu hv h0 i.1 i.isLt

/-- Two elements `u, v` of `LinearMap.ker (Matrix.toLin' (Matrix.tridiag n a b c - μ • 1))`
with `c k < 0` for all `k` that agree at entry `0` are equal. -/
theorem ker_sub_smul_subsingleton_of_tridiag_neg {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hc : ∀ k, c k < 0) (μ : ℝ)
    {u v : LinearMap.ker (Matrix.toLin' (Matrix.tridiag n a b c - μ • 1))}
    (h0 : ∀ h : 0 < n, (u : Fin n → ℝ) ⟨0, h⟩ = (v : Fin n → ℝ) ⟨0, h⟩) :
    u = v := by
  apply Subtype.ext
  have hu : (Matrix.tridiag n a b c - μ • 1) *ᵥ (u : Fin n → ℝ) = 0 := by
    have h := LinearMap.mem_ker.mp u.2
    rwa [Matrix.toLin'_apply] at h
  have hv : (Matrix.tridiag n a b c - μ • 1) *ᵥ (v : Fin n → ℝ) = 0 := by
    have h := LinearMap.mem_ker.mp v.2
    rwa [Matrix.toLin'_apply] at h
  exact eq_of_tridiag_sub_smul_mulVec_eq_zero a hc μ hu hv h0

/-- **Geometric multiplicity at most one**: for any `μ : ℝ` and any real tridiagonal matrix
`T = Matrix.tridiag n a b c` with `c k < 0`, the eigenspace kernel
`LinearMap.ker (Matrix.toLin' (T - μ • 1))` has dimension at most `1`. -/
theorem finrank_ker_sub_smul_le_one_of_tridiag_neg {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hc : ∀ k, c k < 0) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Matrix.tridiag n a b c - μ • 1))) ≤ 1 := by
  let ev0 : LinearMap.ker (Matrix.toLin' (Matrix.tridiag n a b c - μ • 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ if h : 0 < n then (w : Fin n → ℝ) ⟨0, h⟩ else 0
      map_add' := fun u v ↦ by
        split_ifs with h <;> simp
      map_smul' := fun r u ↦ by
        split_ifs with h <;> simp }
  have hinj : Function.Injective ev0 := by
    intro u v huv
    refine ker_sub_smul_subsingleton_of_tridiag_neg a hc μ fun h ↦ ?_
    simpa [ev0, h] using huv
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)

private lemma injective_eigenvalues_tridiag_symm {n : ℕ} (a : Fin n → ℝ)
    {s : Fin (n - 1) → ℝ} (hs : ∀ k, s k < 0)
    (hS : (Matrix.tridiag n a s s).IsHermitian) :
    Function.Injective hS.eigenvalues := by
  intro i j heq
  by_contra hij
  have hn : 0 < n := i.pos
  let S := Matrix.tridiag n a s s
  let μ := hS.eigenvalues i
  let vi := hS.eigenvectorBasis i
  let vj := hS.eigenvectorBasis j
  have hvi_eig : (S - μ • 1) *ᵥ (vi : Fin n → ℝ) = 0 := by
    dsimp only [vi]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS.mulVec_eigenvectorBasis i,
      sub_self]
  have hvj_eig : (S - μ • 1) *ᵥ (vj : Fin n → ℝ) = 0 := by
    dsimp only [vj]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS.mulVec_eigenvectorBasis j]
    simp [μ, heq]
  have hvi_zero_eig : (S - μ • 1) *ᵥ (0 : Fin n → ℝ) = 0 := Matrix.mulVec_zero _
  have hvi0_ne : (vi : Fin n → ℝ) ⟨0, hn⟩ ≠ 0 := by
    intro h0
    have hvi_eq_zero : (vi : Fin n → ℝ) = 0 :=
      eq_of_tridiag_sub_smul_mulVec_eq_zero a hs μ hvi_eig hvi_zero_eig (fun _ ↦ h0)
    have hvi_lp_zero : vi = 0 := by
      ext k
      exact congrFun hvi_eq_zero k
    have hnorm : ‖vi‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    rw [hvi_lp_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let α : ℝ := (vj : Fin n → ℝ) ⟨0, hn⟩ / (vi : Fin n → ℝ) ⟨0, hn⟩
  let w : Fin n → ℝ := (vj : Fin n → ℝ) - α • (vi : Fin n → ℝ)
  have hw_eig : (S - μ • 1) *ᵥ w = 0 := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hvj_eig, hvi_eig, smul_zero, sub_zero]
  have hw0 : ∀ h : 0 < n, w ⟨0, h⟩ = (0 : Fin n → ℝ) ⟨0, h⟩ := fun _ ↦ by
    simp only [w, α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [div_mul_cancel₀ _ hvi0_ne, sub_self]
  have hw_zero : w = 0 :=
    eq_of_tridiag_sub_smul_mulVec_eq_zero a hs μ hw_eig hvi_zero_eig hw0
  have hvj_eq : vj = α • vi := by
    ext k
    have hk := congrFun hw_zero k
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hk
    simpa [WithLp.ofLp_smul] using hk
  have horth : inner ℝ vi vj = 0 := hS.eigenvectorBasis.orthonormal.2 hij
  have hnorm_i : inner ℝ vi vi = 1 := by
    rw [real_inner_self_eq_norm_sq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hα : α = 0 := by
    rw [hvj_eq, inner_smul_right, hnorm_i, mul_one] at horth
    exact horth
  have hvj_zero : vj = 0 := by rw [hvj_eq, hα, zero_smul]
  have hnorm_j : ‖vj‖ = 1 := hS.eigenvectorBasis.orthonormal.1 j
  rw [hvj_zero, norm_zero] at hnorm_j
  exact zero_ne_one hnorm_j

/-- **Simplicity of eigenvalues (Gantmacher–Krein)**: for every `n × n` real tridiagonal matrix
`T = Matrix.tridiag n a b c` with strictly negative off-diagonal entries (`b k < 0` and
`c k < 0`), `T.charpoly` is separable over `ℝ`, so all eigenvalues of `T` are real and simple. -/
theorem separable_charpoly_of_tridiag_neg {n : ℕ} (a : Fin n → ℝ) {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    (Matrix.tridiag n a b c).charpoly.Separable := by
  rw [charpoly_tridiag_eq_symm a hb hc]
  have hS := Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_tridiag_self a (tridiagSymmOffDiag b c))
  rw [hS.charpoly_eq, Polynomial.separable_prod_X_sub_C_iff]
  exact injective_eigenvalues_tridiag_symm a (fun k ↦ tridiagSymmOffDiag_neg hb hc k) hS

/-- Every real eigenvalue `μ : ℝ` of `Matrix.tridiag n a b c` with `b k < 0` and `c k < 0` has
algebraic multiplicity `1`. -/
theorem rootMultiplicity_charpoly_eq_one_of_tridiag_neg {n : ℕ} (a : Fin n → ℝ)
    {b c : Fin (n - 1) → ℝ} (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) {μ : ℝ}
    (hμ : (Matrix.tridiag n a b c).charpoly.IsRoot μ) :
    (Matrix.tridiag n a b c).charpoly.rootMultiplicity μ = 1 := by
  have hne : (Matrix.tridiag n a b c).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hge : 1 ≤ (Matrix.tridiag n a b c).charpoly.rootMultiplicity μ :=
    (Polynomial.le_rootMultiplicity_iff hne).mpr
      (by rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr hμ)
  have hle : (Matrix.tridiag n a b c).charpoly.rootMultiplicity μ ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable (separable_charpoly_of_tridiag_neg a hb hc) μ
  omega

/-! ### 3. Gershgorin Positivity of Eigenvalue Real Parts -/

/-- **Gershgorin positive real-part corollary (row dominance)**: if `A : Matrix ι ι ℝ` has
strictly positive diagonal entries and is strictly row diagonally dominant, then every complex
eigenvalue `μ : ℂ` of `A` satisfies `0 < μ.re`. -/
theorem re_pos_of_hasEigenvalue_of_isStrictlyRowDiagDominant {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i)
    (hdom : A.IsStrictlyRowDiagDominant) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ) :
    0 < μ.re := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Complex.dist_eq] at hk
  have hrad : (∑ j ∈ Finset.univ.erase k, ‖(A.map (algebraMap ℝ ℂ)) k j‖) = A.offDiagRowSum k := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.map_apply, Real.norm_eq_abs]
  rw [hrad] at hk
  have hre : A k k - μ.re ≤ ‖μ - (A.map (algebraMap ℝ ℂ)) k k‖ := by
    have hsub_re : ((A.map (algebraMap ℝ ℂ)) k k - μ).re = A k k - μ.re := by
      simp [Matrix.map_apply]
    calc
      A k k - μ.re = ((A.map (algebraMap ℝ ℂ)) k k - μ).re := hsub_re.symm
      _ ≤ |((A.map (algebraMap ℝ ℂ)) k k - μ).re| := le_abs_self _
      _ ≤ ‖(A.map (algebraMap ℝ ℂ)) k k - μ‖ := Complex.abs_re_le_norm _
      _ = ‖μ - (A.map (algebraMap ℝ ℂ)) k k‖ := norm_sub_rev _ _
  have hdom_k : A.offDiagRowSum k < A k k := by
    have hlt := hdom k
    rwa [Real.norm_eq_abs, abs_of_pos (hdiag k)] at hlt
  linarith

/-- **Gershgorin positive real-part corollary (column dominance)**: if `A : Matrix ι ι ℝ` has
strictly positive diagonal entries and is strictly column diagonally dominant, then every complex
eigenvalue `μ : ℂ` of `A` satisfies `0 < μ.re`. -/
theorem re_pos_of_hasEigenvalue_of_isStrictlyColDiagDominant {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i)
    (hdom : A.IsStrictlyColDiagDominant) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ) :
    0 < μ.re := by
  have hμT : Module.End.HasEigenvalue (Matrix.toLin' (Aᵀ.map (algebraMap ℝ ℂ))) μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hμ ⊢
    have hmap : Aᵀ.map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))ᵀ := by
      ext i j
      rfl
    rwa [hmap, Matrix.charpoly_transpose]
  exact re_pos_of_hasEigenvalue_of_isStrictlyRowDiagDominant
    (A := Aᵀ) (fun i ↦ hdiag i)
    ((Matrix.isStrictlyColDiagDominant_iff_transpose (A := A)).mp hdom) hμT

/-! ### 4. Positivity of Leading Principal Minors for Special Tridiagonal Matrices -/

/-- Column off-diagonal sign-coupling condition for an `n × n` tridiagonal matrix with
subdiagonal `b` and superdiagonal `c`: in every column `i : Fin n`, the off-diagonal entries
(`c (i - 1)` when `0 < i` and `b i` when `i + 1 < n`) either jointly vanish or are jointly
strictly negative. -/
def IsColumnSignCoupledTridiag {n : ℕ} (b c : Fin (n - 1) → ℝ) : Prop :=
  ∀ i : Fin n,
    ((∀ h : 0 < i.1, c ⟨i.1 - 1, by omega⟩ = 0) ∧
      (∀ h : i.1 + 1 < n, b ⟨i.1, by omega⟩ = 0)) ∨
    ((∀ h : 0 < i.1, c ⟨i.1 - 1, by omega⟩ < 0) ∧
      (∀ h : i.1 + 1 < n, b ⟨i.1, by omega⟩ < 0))

/-- Definitional unfolding of `IsColumnSignCoupledTridiag`. -/
theorem isColumnSignCoupledTridiag_def {n : ℕ} (b c : Fin (n - 1) → ℝ) :
    IsColumnSignCoupledTridiag b c ↔
      ∀ i : Fin n,
        ((∀ h : 0 < i.1, c ⟨i.1 - 1, by omega⟩ = 0) ∧
          (∀ h : i.1 + 1 < n, b ⟨i.1, by omega⟩ = 0)) ∨
        ((∀ h : 0 < i.1, c ⟨i.1 - 1, by omega⟩ < 0) ∧
          (∀ h : i.1 + 1 < n, b ⟨i.1, by omega⟩ < 0)) :=
  Iff.rfl

/-- Every tridiagonal matrix with strictly negative subdiagonal and superdiagonal entries
satisfies `IsColumnSignCoupledTridiag`. -/
theorem isColumnSignCoupledTridiag_of_neg {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hb : ∀ k, b k < 0) (hc : ∀ k, c k < 0) :
    IsColumnSignCoupledTridiag b c :=
  fun _ ↦ Or.inr ⟨fun _ ↦ hc _, fun _ ↦ hb _⟩

private def colSplitEquiv {n : ℕ} (p : Fin n) :
    (Fin p.1 ⊕ Fin 1) ⊕ Fin (n - p.1 - 1) ≃ Fin n where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
    | Sum.inl (Sum.inr _) => p
    | Sum.inr k => ⟨p.1 + 1 + k.1, by omega⟩
  invFun x :=
    if hx1 : x.1 < p.1 then Sum.inl (Sum.inl ⟨x.1, hx1⟩)
    else if hx2 : x.1 = p.1 then Sum.inl (Sum.inr 0)
    else Sum.inr ⟨x.1 - p.1 - 1, by omega⟩
  left_inv x := by
    rcases x with (i | j) | k
    · simp [i.isLt]
    · fin_cases j
      simp
    · simp only [show ¬ p.1 + 1 + k.1 < p.1 by omega, show p.1 + 1 + k.1 ≠ p.1 by omega,
        ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp
      omega
  right_inv x := by
    by_cases hx1 : x.1 < p.1
    · simp [hx1]
    · by_cases hx2 : x.1 = p.1
      · simp only [hx2, lt_irrefl, ↓reduceDIte]
        exact Fin.ext hx2.symm
      · simp only [hx1, hx2, ↓reduceDIte]
        ext
        dsimp
        omega

private lemma tridiag_submatrix_colSplitEquiv {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) (p : Fin n)
    (hc_prev : ∀ h : 0 < p.1, c ⟨p.1 - 1, by omega⟩ = 0)
    (hb_curr : ∀ h : p.1 + 1 < n, b ⟨p.1, by omega⟩ = 0) :
    (Matrix.tridiag n a b c).submatrix (colSplitEquiv p) (colSplitEquiv p) =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.tridiag p.1 (fun i ↦ a ⟨i.1, by omega⟩)
            (fun k ↦ b ⟨k.1, by omega⟩) (fun k ↦ c ⟨k.1, by omega⟩))
          0
          (Matrix.of fun (_ : Fin 1) (j : Fin p.1) ↦ Matrix.tridiag n a b c p ⟨j.1, by omega⟩)
          (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ a p))
        (Matrix.of fun (x : Fin p.1 ⊕ Fin 1) (k : Fin (n - p.1 - 1)) ↦
          Matrix.tridiag n a b c (colSplitEquiv p (Sum.inl x)) ⟨p.1 + 1 + k.1, by omega⟩)
        0
        (Matrix.tridiag (n - p.1 - 1) (fun k ↦ a ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ b ⟨p.1 + 1 + k.1, by omega⟩) (fun k ↦ c ⟨p.1 + 1 + k.1, by omega⟩)) := by
  ext ((i | u) | k₁) ((j | v) | k₂)
  · simp only [Matrix.submatrix_apply, colSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.tridiag_def, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hij_ne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [hij, hij_ne]
  · simp only [Matrix.submatrix_apply, colSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hip_ne : (⟨i.1, by omega⟩ : Fin n) ≠ p := Fin.ne_of_val_ne (by dsimp; omega)
    by_cases h1 : i.1 + 1 = p.1
    · have hp_pos : 0 < p.1 := by omega
      have hidx : (⟨i.1, by omega⟩ : Fin (n - 1)) = ⟨p.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [tridiag_apply_superdiag_of_eq a b c h1, hidx, hc_prev hp_pos]
    · exact Matrix.tridiag_apply_of_not_adj a b c hip_ne h1 (by dsimp; omega)
  · rfl
  · rfl
  · simp [colSplitEquiv]
  · rfl
  · simp only [Matrix.submatrix_apply, colSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Matrix.tridiag_apply_of_not_adj a b c
      (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega)
  · simp only [Matrix.submatrix_apply, colSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hkp_ne : (⟨p.1 + 1 + k₁.1, by omega⟩ : Fin n) ≠ p :=
      Fin.ne_of_val_ne (by dsimp; omega)
    by_cases hk0 : k₁.1 = 0
    · have hp1 : p.1 + 1 < n := by omega
      have hsub_eq : p.1 + 1 = (⟨p.1 + 1 + k₁.1, by omega⟩ : Fin n).1 := by dsimp; omega
      rw [tridiag_apply_subdiag_of_eq a b c hsub_eq, hb_curr hp1]
    · exact Matrix.tridiag_apply_of_not_adj a b c hkp_ne (by dsimp; omega) (by dsimp; omega)
  · simp only [Matrix.submatrix_apply, colSplitEquiv, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₂, Matrix.tridiag_def, Matrix.of_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      simp
    · have hk_ne : (⟨p.1 + 1 + k₁.1, by omega⟩ : Fin n) ≠ ⟨p.1 + 1 + k₂.1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h1_iff : (p.1 + 1 + k₁.1) + 1 = p.1 + 1 + k₂.1 ↔ k₁.1 + 1 = k₂.1 := by omega
      have h2_iff : (p.1 + 1 + k₂.1) + 1 = p.1 + 1 + k₁.1 ↔ k₂.1 + 1 = k₁.1 := by omega
      simp [hk, hk_ne, h1_iff, h2_iff]

/-- **Column-decoupling determinant splitting**: when column `p` of `Matrix.tridiag n a b c`
has vanishing off-diagonal entries, `det (tridiag n a b c)` splits as the product of the
leading `p × p` tridiagonal determinant, the diagonal pivot `a p`, and the trailing
`(n - p - 1) × (n - p - 1)` tridiagonal determinant. -/
theorem det_tridiag_col_zero_split {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) (p : Fin n)
    (hc_prev : ∀ h : 0 < p.1, c ⟨p.1 - 1, by omega⟩ = 0)
    (hb_curr : ∀ h : p.1 + 1 < n, b ⟨p.1, by omega⟩ = 0) :
    (Matrix.tridiag n a b c).det =
      (Matrix.tridiag p.1 (fun i ↦ a ⟨i.1, by omega⟩)
          (fun k ↦ b ⟨k.1, by omega⟩) (fun k ↦ c ⟨k.1, by omega⟩)).det *
        a p *
        (Matrix.tridiag (n - p.1 - 1) (fun k ↦ a ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ b ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ c ⟨p.1 + 1 + k.1, by omega⟩)).det := by
  rw [← Matrix.det_submatrix_equiv_self (colSplitEquiv p),
    tridiag_submatrix_colSplitEquiv a b c p hc_prev hb_curr,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
  rfl

private lemma charpoly_fin_one_of {R : Type*} [CommRing R] (x : R) :
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ x).charpoly = Polynomial.X - Polynomial.C x := by
  rw [Matrix.charpoly_of_isUpperTriangular _
      (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij),
    Fin.prod_univ_one]
  rfl

/-- **Column-decoupling characteristic-polynomial splitting**: when column `p` of
`Matrix.tridiag n a b c` has vanishing off-diagonal entries, its characteristic polynomial
factors into the product of the characteristic polynomials of the top-left `p × p` block, the
`1 × 1` diagonal block `(X - C (a p))`, and the bottom-right `(n - p - 1) × (n - p - 1)`
block. -/
theorem charpoly_tridiag_col_zero_split {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) (p : Fin n)
    (hc_prev : ∀ h : 0 < p.1, c ⟨p.1 - 1, by omega⟩ = 0)
    (hb_curr : ∀ h : p.1 + 1 < n, b ⟨p.1, by omega⟩ = 0) :
    (Matrix.tridiag n a b c).charpoly =
      (Matrix.tridiag p.1 (fun i ↦ a ⟨i.1, by omega⟩)
          (fun k ↦ b ⟨k.1, by omega⟩) (fun k ↦ c ⟨k.1, by omega⟩)).charpoly *
        (Polynomial.X - Polynomial.C (a p)) *
        (Matrix.tridiag (n - p.1 - 1) (fun k ↦ a ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ b ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ c ⟨p.1 + 1 + k.1, by omega⟩)).charpoly := by
  rw [← Matrix.charpoly_reindex (colSplitEquiv p).symm]
  have hsub :
      Matrix.reindex (colSplitEquiv p).symm (colSplitEquiv p).symm (Matrix.tridiag n a b c) =
        (Matrix.tridiag n a b c).submatrix (colSplitEquiv p) (colSplitEquiv p) :=
    rfl
  rw [hsub, tridiag_submatrix_colSplitEquiv a b c p hc_prev hb_curr,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_fin_one_of (a p)]

private lemma isStrictlyColDiagDominant_tridiag_sub {n : ℕ} (a : Fin n → ℝ)
    (b c : Fin (n - 1) → ℝ) (hdom : (Matrix.tridiag n a b c).IsStrictlyColDiagDominant)
    {m : ℕ} (off : ℕ) (hoff : off + m ≤ n) :
    (Matrix.tridiag m (fun i ↦ a ⟨off + i.1, by omega⟩)
      (fun k ↦ b ⟨off + k.1, by omega⟩)
      (fun k ↦ c ⟨off + k.1, by omega⟩)).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff_transpose, Matrix.tridiag_transpose,
    Matrix.isStrictlyRowDiagDominant_tridiag_iff] at hdom ⊢
  intro i
  have hi := hdom ⟨off + i.1, by omega⟩
  have h1 : (if h : 0 < i.1 then ‖c ⟨off + (i.1 - 1), by omega⟩‖ else 0) ≤
      (if h : 0 < off + i.1 then ‖c ⟨off + i.1 - 1, by omega⟩‖ else 0) := by
    split_ifs with h1 h2
    · have hidx : (⟨off + (i.1 - 1), by omega⟩ : Fin (n - 1)) =
          ⟨off + i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
    · omega
    · exact norm_nonneg _
    · exact le_rfl
  have h2 : (if h : i.1 + 1 < m then ‖b ⟨off + i.1, by omega⟩‖ else 0) ≤
      (if h : off + i.1 + 1 < n then ‖b ⟨off + i.1, by omega⟩‖ else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact norm_nonneg _
    · exact le_rfl
  linarith

private lemma isColumnSignCoupledTridiag_sub {n : ℕ} {b c : Fin (n - 1) → ℝ}
    (hcol : IsColumnSignCoupledTridiag b c) {m : ℕ} (off : ℕ) (hoff : off + m ≤ n) :
    IsColumnSignCoupledTridiag (fun k : Fin (m - 1) ↦ b ⟨off + k.1, by omega⟩)
      (fun k : Fin (m - 1) ↦ c ⟨off + k.1, by omega⟩) := by
  intro i
  have hi_lt : i.1 < m := i.isLt
  rcases hcol ⟨off + i.1, by omega⟩ with ⟨hc0, hb0⟩ | ⟨hcneg, hbneg⟩
  · left
    refine ⟨fun hi ↦ ?_, fun hi ↦ hb0 (by dsimp; omega)⟩
    have h0 : 0 < (⟨off + i.1, by omega⟩ : Fin n).1 := by dsimp; omega
    convert hc0 h0 using 2
    ext
    dsimp
    omega
  · right
    refine ⟨fun hi ↦ ?_, fun hi ↦ hbneg (by dsimp; omega)⟩
    have h0 : 0 < (⟨off + i.1, by omega⟩ : Fin n).1 := by dsimp; omega
    convert hcneg h0 using 2
    ext
    dsimp
    omega

/-- **Determinant positivity for special tridiagonal matrices**: if `T = Matrix.tridiag n a b c`
over `ℝ` has strictly positive diagonal entries (`0 < a i`), is strictly column diagonally
dominant, and satisfies `IsColumnSignCoupledTridiag b c`, then `0 < T.det`. -/
theorem det_pos_of_specialTridiag :
    ∀ {n : ℕ} (a : Fin n → ℝ) (b c : Fin (n - 1) → ℝ),
      (∀ i, 0 < a i) → (Matrix.tridiag n a b c).IsStrictlyColDiagDominant →
      IsColumnSignCoupledTridiag b c → 0 < (Matrix.tridiag n a b c).det
  | n, a, b, c, ha, hdom, hcol => by
    by_cases hzero : ∃ p : Fin n,
        (∀ h : 0 < p.1, c ⟨p.1 - 1, by omega⟩ = 0) ∧
        (∀ h : p.1 + 1 < n, b ⟨p.1, by omega⟩ = 0)
    · obtain ⟨p, hc_prev, hb_curr⟩ := hzero
      rw [det_tridiag_col_zero_split a b c p hc_prev hb_curr]
      have hdet1 : 0 < (Matrix.tridiag p.1 (fun i ↦ a ⟨i.1, by omega⟩)
          (fun k ↦ b ⟨k.1, by omega⟩) (fun k ↦ c ⟨k.1, by omega⟩)).det := by
        have hdom1 := isStrictlyColDiagDominant_tridiag_sub a b c hdom (m := p.1) 0 (by omega)
        have hcol1 := isColumnSignCoupledTridiag_sub hcol (m := p.1) 0 (by omega)
        simpa using det_pos_of_specialTridiag (fun i : Fin p.1 ↦ a ⟨i.1, by omega⟩)
          (fun k : Fin (p.1 - 1) ↦ b ⟨k.1, by omega⟩)
          (fun k : Fin (p.1 - 1) ↦ c ⟨k.1, by omega⟩)
          (fun i ↦ ha _) (by simpa using hdom1) (by simpa using hcol1)
      have hdet2 : 0 < (Matrix.tridiag (n - p.1 - 1) (fun k ↦ a ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ b ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ c ⟨p.1 + 1 + k.1, by omega⟩)).det :=
        det_pos_of_specialTridiag
          (fun k : Fin (n - p.1 - 1) ↦ a ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k : Fin (n - p.1 - 1 - 1) ↦ b ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k : Fin (n - p.1 - 1 - 1) ↦ c ⟨p.1 + 1 + k.1, by omega⟩)
          (fun k ↦ ha _)
          (isStrictlyColDiagDominant_tridiag_sub a b c hdom (p.1 + 1) (by omega))
          (isColumnSignCoupledTridiag_sub hcol (p.1 + 1) (by omega))
      exact mul_pos (mul_pos hdet1 (ha p)) hdet2
    · push Not at hzero
      have hb : ∀ k : Fin (n - 1), b k < 0 := by
        intro k
        have hk_lt : k.1 < n - 1 := k.isLt
        rcases hcol ⟨k.1, by omega⟩ with ⟨hc0, hb0⟩ | ⟨_, hbneg⟩
        · obtain ⟨h1, h2⟩ := hzero ⟨k.1, by omega⟩ hc0
          exact absurd (hb0 h1) h2
        · exact hbneg (by dsimp; omega)
      have hc : ∀ k : Fin (n - 1), c k < 0 := by
        intro k
        have hk_lt : k.1 < n - 1 := k.isLt
        rcases hcol ⟨k.1 + 1, by omega⟩ with ⟨hc0, hb0⟩ | ⟨hcneg, _⟩
        · obtain ⟨h1, h2⟩ := hzero ⟨k.1 + 1, by omega⟩ hc0
          exact absurd (hb0 h1) h2
        · have hlt := hcneg (by dsimp; omega)
          have hidx : (⟨k.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
          rwa [hidx] at hlt
      let s := tridiagSymmOffDiag b c
      let S := Matrix.tridiag n a s s
      have hS := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_tridiag_self a s)
      have hdet_eq : (Matrix.tridiag n a b c).det = S.det := by
        have hP := diagonal_inv_mul_tridiag_mul_diagonal a hb hc
        have hunit : IsUnit (Matrix.diagonal (tridiagSymmScaling b c)).det := by
          rw [Matrix.det_diagonal]
          exact isUnit_iff_ne_zero.mpr
            (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (tridiagSymmScaling_pos hb hc i).ne')
        have hdet_conj :
            ((Matrix.diagonal (tridiagSymmScaling b c))⁻¹ * Matrix.tridiag n a b c *
              Matrix.diagonal (tridiagSymmScaling b c)).det = (Matrix.tridiag n a b c).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
            mul_comm _ (Matrix.tridiag n a b c).det,
            mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
        rw [← hdet_conj, hP]
      rw [hdet_eq, hS.det_eq_prod_eigenvalues]
      refine Finset.prod_pos fun i _ ↦ ?_
      have hroot_S : (S.charpoly.map (algebraMap ℝ ℂ)).IsRoot (hS.eigenvalues i : ℂ) := by
        rw [hS.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_finsetProd]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hroot_T :
          ((Matrix.tridiag n a b c).charpoly.map (algebraMap ℝ ℂ)).IsRoot
            (hS.eigenvalues i : ℂ) := by
        rwa [charpoly_tridiag_eq_symm a hb hc]
      have heig_T :
          Module.End.HasEigenvalue
            (Matrix.toLin' ((Matrix.tridiag n a b c).map (algebraMap ℝ ℂ)))
            (hS.eigenvalues i : ℂ) := by
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
          Matrix.charpoly_map]
        exact hroot_T
      have hre := re_pos_of_hasEigenvalue_of_isStrictlyColDiagDominant
        (A := Matrix.tridiag n a b c) (fun i ↦ by simpa using ha i) hdom heig_T
      simpa using hre
termination_by n => n

/-- **Positivity of all leading principal minors**: let
`T = Matrix.tridiag n a b c` over `ℝ` satisfy `0 < a i` for all `i`, strict column diagonal
dominance, and `IsColumnSignCoupledTridiag b c`. Then for every `l ≤ n`, the order-`l`
leading principal minor `T.leadingPrincipalMinor l hl` is strictly positive. -/
theorem leadingPrincipalMinor_pos_of_specialTridiag {n : ℕ} (a : Fin n → ℝ)
    (b c : Fin (n - 1) → ℝ) (ha : ∀ i, 0 < a i)
    (hdom : (Matrix.tridiag n a b c).IsStrictlyColDiagDominant)
    (hcol : IsColumnSignCoupledTridiag b c) (l : ℕ) (hl : l ≤ n) :
    0 < (Matrix.tridiag n a b c).leadingPrincipalMinor hl := by
  have hsub : (Matrix.tridiag n a b c).leadingPrincipalSubmatrix hl =
      Matrix.tridiag l (fun i ↦ a ⟨i.1, by omega⟩) (fun k ↦ b ⟨k.1, by omega⟩)
        (fun k ↦ c ⟨k.1, by omega⟩) := by
    ext i j
    simp only [Matrix.leadingPrincipalSubmatrix_apply, Matrix.tridiag_def, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp
      rfl
    · have hij_ne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [hij]
  rw [Matrix.leadingPrincipalMinor_def, hsub]
  have hdom_l : (Matrix.tridiag l (fun i ↦ a ⟨i.1, by omega⟩) (fun k ↦ b ⟨k.1, by omega⟩)
      (fun k ↦ c ⟨k.1, by omega⟩)).IsStrictlyColDiagDominant := by
    simpa using isStrictlyColDiagDominant_tridiag_sub a b c hdom 0 (by omega)
  have hcol_l : IsColumnSignCoupledTridiag (fun k : Fin (l - 1) ↦ b ⟨k.1, by omega⟩)
      (fun k : Fin (l - 1) ↦ c ⟨k.1, by omega⟩) := by
    simpa using isColumnSignCoupledTridiag_sub hcol 0 (by omega)
  exact det_pos_of_specialTridiag _ _ _ (fun i ↦ ha _) hdom_l hcol_l

/-! ### 5. Non-Vacuity Witnesses -/

/-- Concrete `3 × 3` nonsymmetric tridiagonal witness with strictly positive diagonal
`a = ![4, 5, 4]` and strictly negative off-diagonals `b = ![-1, -2]`, `c = ![-2, -2]`,
verifying non-symmetry, strict column diagonal dominance, splitting and separability of `charpoly`,
and exact leading principal minors `4, 18, 56`. -/
theorem fin_three_neg_tridiag_witness :
    let a : Fin 3 → ℝ := ![4, 5, 4]
    let b : Fin 2 → ℝ := ![-1, -2]
    let c : Fin 2 → ℝ := ![-2, -2]
    let T := Matrix.tridiag 3 a b c
    T ≠ Tᵀ ∧ (∀ i, 0 < a i) ∧ (∀ k, b k < 0) ∧ (∀ k, c k < 0) ∧
      T.IsStrictlyColDiagDominant ∧ IsColumnSignCoupledTridiag (n := 3) b c ∧
      T.charpoly.Splits ∧ T.charpoly.Separable ∧
      T.leadingPrincipalMinor (p := 1) (by omega) = 4 ∧
      T.leadingPrincipalMinor (p := 2) (by omega) = 18 ∧
      T.leadingPrincipalMinor (p := 3) le_rfl = 56 ∧
      0 < T.leadingPrincipalMinor (p := 1) (by omega) ∧
      0 < T.leadingPrincipalMinor (p := 2) (by omega) ∧
      0 < T.leadingPrincipalMinor (p := 3) le_rfl := by
  dsimp only
  let a : Fin 3 → ℝ := ![4, 5, 4]
  let b : Fin 2 → ℝ := ![-1, -2]
  let c : Fin 2 → ℝ := ![-2, -2]
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ k : Fin 2, b k < 0 := fun k ↦ by fin_cases k <;> norm_num [b]
  have hc : ∀ k : Fin 2, c k < 0 := fun k ↦ by fin_cases k <;> norm_num [c]
  have hnonsym : Matrix.tridiag 3 a b c ≠ (Matrix.tridiag 3 a b c)ᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    have hL : Matrix.tridiag 3 a b c 0 1 = -2 := by
      simpa [c] using Matrix.tridiag_superdiag a b c 0
    have hR : (Matrix.tridiag 3 a b c)ᵀ 0 1 = -1 := by
      rw [Matrix.transpose_apply]
      simpa [b] using Matrix.tridiag_subdiag a b c 0
    linarith
  have hdom : (Matrix.tridiag 3 a b c).IsStrictlyColDiagDominant := by
    rw [Matrix.isStrictlyColDiagDominant_iff_transpose, Matrix.tridiag_transpose,
      Matrix.isStrictlyRowDiagDominant_tridiag_iff]
    intro i
    fin_cases i <;> simp [a, b, c] <;> norm_num
  have hcol : IsColumnSignCoupledTridiag (n := 3) b c := isColumnSignCoupledTridiag_of_neg hb hc
  have hm1 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 1) (by omega) = 4 := by
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [a]
  have hm2 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 2) (by omega) = 18 := by
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
    have h01 : Matrix.tridiag 3 a b c 0 1 = -2 := by
      simpa [c] using Matrix.tridiag_superdiag a b c 0
    have h10 : Matrix.tridiag 3 a b c 1 0 = -1 := by
      simpa [b] using Matrix.tridiag_subdiag a b c 0
    simp [Matrix.leadingPrincipalSubmatrix_apply, h01, h10, a]
    norm_num
  have hm3 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 3) le_rfl = 56 := by
    rw [Matrix.leadingPrincipalMinor_self, Matrix.det_fin_three]
    have h00 : Matrix.tridiag 3 a b c 0 0 = 4 := by simp [a]
    have h11 : Matrix.tridiag 3 a b c 1 1 = 5 := by simp [a]
    have h22 : Matrix.tridiag 3 a b c 2 2 = 4 := by simp [a]
    have h01 : Matrix.tridiag 3 a b c 0 1 = -2 := by
      simpa [c] using Matrix.tridiag_superdiag a b c 0
    have h10 : Matrix.tridiag 3 a b c 1 0 = -1 := by
      simpa [b] using Matrix.tridiag_subdiag a b c 0
    have h12 : Matrix.tridiag 3 a b c 1 2 = -2 := by
      simpa [c] using Matrix.tridiag_superdiag a b c 1
    have h21 : Matrix.tridiag 3 a b c 2 1 = -2 := by
      simpa [b] using Matrix.tridiag_subdiag a b c 1
    have h02 : Matrix.tridiag 3 a b c 0 2 = 0 :=
      Matrix.tridiag_apply_of_not_adj a b c (by decide) (by decide) (by decide)
    have h20 : Matrix.tridiag 3 a b c 2 0 = 0 :=
      Matrix.tridiag_apply_of_not_adj a b c (by decide) (by decide) (by decide)
    rw [h00, h11, h22, h01, h10, h12, h21, h02, h20]
    norm_num
  exact ⟨hnonsym, ha, hb, hc, hdom, hcol, charpoly_splits_of_tridiag_neg a hb hc,
    separable_charpoly_of_tridiag_neg a hb hc, hm1, hm2, hm3,
    leadingPrincipalMinor_pos_of_specialTridiag a b c ha hdom hcol 1 (by omega),
    leadingPrincipalMinor_pos_of_specialTridiag a b c ha hdom hcol 2 (by omega),
    leadingPrincipalMinor_pos_of_specialTridiag a b c ha hdom hcol 3 le_rfl⟩

/-- Concrete `3 × 3` column-decoupled special tridiagonal witness with `a = ![3, 4, 5]`,
`b = ![-1, 0]`, `c = ![0, -1]`, where column `1` has vanishing off-diagonal entries and the
leading principal minors evaluate to `3, 12, 60`. -/
theorem fin_three_decoupled_specialTridiag_witness :
    let a : Fin 3 → ℝ := ![3, 4, 5]
    let b : Fin 2 → ℝ := ![-1, 0]
    let c : Fin 2 → ℝ := ![0, -1]
    let T := Matrix.tridiag 3 a b c
    (∀ i, 0 < a i) ∧ T.IsStrictlyColDiagDominant ∧ IsColumnSignCoupledTridiag (n := 3) b c ∧
      T.leadingPrincipalMinor (p := 1) (by omega) = 3 ∧
      T.leadingPrincipalMinor (p := 2) (by omega) = 12 ∧
      T.leadingPrincipalMinor (p := 3) le_rfl = 60 := by
  dsimp only
  let a : Fin 3 → ℝ := ![3, 4, 5]
  let b : Fin 2 → ℝ := ![-1, 0]
  let c : Fin 2 → ℝ := ![0, -1]
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hdom : (Matrix.tridiag 3 a b c).IsStrictlyColDiagDominant := by
    rw [Matrix.isStrictlyColDiagDominant_iff_transpose, Matrix.tridiag_transpose,
      Matrix.isStrictlyRowDiagDominant_tridiag_iff]
    intro i
    fin_cases i <;> simp [a, b, c]
  have hcol : IsColumnSignCoupledTridiag (n := 3) b c := by
    intro i
    fin_cases i
    · right
      refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ by norm_num [b]⟩
    · left
      refine ⟨fun _ ↦ by norm_num [c], fun _ ↦ by norm_num [b]⟩
    · right
      refine ⟨fun _ ↦ by norm_num [c], fun h ↦ absurd h (by decide)⟩
  have hm1 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 1) (by omega) = 3 := by
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one]
    simp [a]
  have hm2 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 2) (by omega) = 12 := by
    rw [Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two]
    have h01 : Matrix.tridiag 3 a b c 0 1 = 0 := by
      simpa [c] using Matrix.tridiag_superdiag a b c 0
    have h10 : Matrix.tridiag 3 a b c 1 0 = -1 := by
      simpa [b] using Matrix.tridiag_subdiag a b c 0
    simp [Matrix.leadingPrincipalSubmatrix_apply, h01, h10, a]
    norm_num
  have hm3 : (Matrix.tridiag 3 a b c).leadingPrincipalMinor (p := 3) le_rfl = 60 := by
    rw [Matrix.leadingPrincipalMinor_self,
      det_tridiag_col_zero_split a b c 1 (fun _ ↦ by norm_num [c]) (fun _ ↦ by norm_num [b]),
      Matrix.det_fin_one, Matrix.det_fin_one]
    simp [a]
    norm_num
  exact ⟨ha, hdom, hcol, hm1, hm2, hm3⟩

end Papers.arxiv_2504_02475
