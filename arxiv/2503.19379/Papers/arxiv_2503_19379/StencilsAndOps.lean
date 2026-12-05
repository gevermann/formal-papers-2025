module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic

/-!
# 1D Mimetic Stencils, High-Order Differences, and 3D Operators (`arXiv:2503.19379v1`)

Formalization of Sections 4.1.2–4.1.3 (`\eqref{2kfdm}`, Table 1) and Sections 4.2.1–4.2.2
(`\label{circ_def}`–`\label{unified_mat}`) of Jin, Xia, and Xu
(`paper.tex`), using standard Lean axioms.

## Main declarations

- **1D stencils & Table 1**: `diffVec1D`, `avgVec1D`, `sum_diffVec1D`, `sum_avgVec1D`,
  `diffMat1D`, `avgMat1D`, `avgMat1D_mulVec`, `avgMat1D_mulVec_const`, `highOrderDiffVec`,
  `highOrderAvgVec`, `sum_highOrderDiffVec`, `sum_highOrderAvgVec`, `highOrderDiffMat`,
  `highOrderAvgMat`, `highOrderDiffMat_mulVec`, `highOrderDiffMat_rowSum_zero`,
  `highOrderAvgMat_mulVec`, `stencilDiffCoeff`, `stencilAvgCoeff`, `stencilDiffCoeff_moment`,
  `stencilAvgCoeff_moment`, `stencilDiffCoeff_poly_exact`, `stencilAvgCoeff_poly_exact`,
  `erratum_2kfdm_free_index_l`, `erratum_table1_k3_c1_disproof`.
- **Kronecker & 3D blocks**: `commute_kronecker_of_commute`, `commute_kronecker₃_of_commute`,
  `kronFamily`, `commute_kronFamily_of_commute`, `Grid3D`, `VecGrid3D`, `diagKron3`, `kOp`,
  `lOp`, `dOp`, `kHatOp`, `dHatOp`, and commutativity theorems (`kOp_mul_comm`..`dOp_mul_comm`,
  `lOp_rowCirculant_mul_kOp_comm`, `dHatOp_rowCirculant_mul_comm`, `dOp_rowCirculant_mul_comm`).

## Formalization Notes

- `\eqref{2kfdm}` has a free index `l` inside `∑_{s=1}^k` (`c_l`, `d_l`, `φ_{j-l}`); disproved
  at `k = 2` in `erratum_2kfdm_free_index_l`.
- Table 1 prints `c₁ = 25/64` at `k = 3` (moment `7/32 ≠ 1`), corrected to `75/64`
  (`erratum_table1_k3_c1_disproof`).
-/

public section

namespace Papers.arxiv_2503_19379

open scoped BigOperators Kronecker Matrix

/-! ### 1. 1D Stencils, `\eqref{2kfdm}`, and Table 1 Moment Conditions -/

section Stencils1D

private lemma fin_sub_eq_iff {N : ℕ} [NeZero N] (i a j : Fin N) : j - i = a ↔ j = i + a :=
  ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
private lemma fin_sub_left_eq_iff {N : ℕ} [NeZero N] (i a j : Fin N) : i - j = a ↔ j = i - a :=
  ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [h, sub_sub_cancel]⟩

/-- First row `(-1, 1, 0, ..., 0)` of the 2nd-order 1D finite-difference matrix on `Fin N`. -/
def diffVec1D (N : ℕ) : Fin N → ℝ :=
  fun j ↦ (if j.val = 1 % N then (1 : ℝ) else 0) - (if j.val = 0 then 1 else 0)
theorem diffVec1D_def (N : ℕ) : diffVec1D N =
    fun j ↦ (if j.val = 1 % N then (1 : ℝ) else 0) - (if j.val = 0 then 1 else 0) := by rfl
@[simp, grind =] theorem diffVec1D_apply (N : ℕ) (j : Fin N) : diffVec1D N j =
    (if j.val = 1 % N then (1 : ℝ) else 0) - (if j.val = 0 then 1 else 0) := by rfl
theorem diffVec1D_eq_single {N : ℕ} [NeZero N] :
    diffVec1D N = Pi.single (1 : Fin N) (1 : ℝ) - Pi.single (0 : Fin N) 1 := by
  ext j; simp only [diffVec1D_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_one',
    Fin.val_zero]
/-- The entries of `diffVec1D N` sum to `0` (`1 - 1 = 0` for `N ≥ 1`, empty sum for `N = 0`). -/
theorem sum_diffVec1D {N : ℕ} : ∑ j : Fin N, diffVec1D N j = 0 := by
  cases N with | zero => simp | succ _ => rw [diffVec1D_eq_single]; simp [Finset.sum_sub_distrib]
/-- First row `(1/2, 1/2, 0, ..., 0)` of the 2nd-order 1D averaging matrix on `Fin N`. -/
noncomputable def avgVec1D (N : ℕ) : Fin N → ℝ :=
  fun j ↦ (if j.val = 0 then (1 : ℝ) / 2 else 0) + (if j.val = 1 % N then (1 : ℝ) / 2 else 0)
theorem avgVec1D_def (N : ℕ) : avgVec1D N = fun j ↦
    (if j.val = 0 then (1 : ℝ) / 2 else 0) + (if j.val = 1 % N then (1 : ℝ) / 2 else 0) := by rfl
@[simp, grind =] theorem avgVec1D_apply (N : ℕ) (j : Fin N) : avgVec1D N j =
    (if j.val = 0 then (1 : ℝ) / 2 else 0) + (if j.val = 1 % N then (1 : ℝ) / 2 else 0) := by rfl
theorem avgVec1D_eq_single {N : ℕ} [NeZero N] : avgVec1D N =
    Pi.single (0 : Fin N) ((1 : ℝ) / 2) + Pi.single (1 : Fin N) ((1 : ℝ) / 2) := by
  ext j; simp only [avgVec1D_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero,
    Fin.val_one']
/-- The entries of `avgVec1D N` sum to `1` for every `N ≥ 1`. -/
theorem sum_avgVec1D {N : ℕ} [NeZero N] : ∑ j : Fin N, avgVec1D N j = 1 := by
  rw [avgVec1D_eq_single]; simp [Finset.sum_add_distrib]; norm_num

/-- 2nd-order 1D periodic finite-difference matrix `𝔻₁` on `Fin N`. -/
def diffMat1D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant (diffVec1D N)
theorem diffMat1D_def (N : ℕ) : diffMat1D N = Matrix.rowCirculant (diffVec1D N) := by rfl
@[simp, grind =] theorem diffMat1D_apply (N : ℕ) (i j : Fin N) :
    diffMat1D N i j = diffVec1D N (j - i) := by rfl
@[simp] theorem diffMat1D_one : diffMat1D 1 = 0 := by
  ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- 2nd-order 1D periodic averaging matrix `𝔻₀` on `Fin N`. -/
noncomputable def avgMat1D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant (avgVec1D N)
theorem avgMat1D_def (N : ℕ) : avgMat1D N = Matrix.rowCirculant (avgVec1D N) := by rfl
@[simp, grind =] theorem avgMat1D_apply (N : ℕ) (i j : Fin N) :
    avgMat1D N i j = avgVec1D N (j - i) := by rfl
@[simp] theorem avgMat1D_one : avgMat1D 1 = 1 := by
  ext i j; simp only [avgMat1D_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, sub_self,
    avgVec1D_apply, Fin.val_zero, Nat.mod_one, ↓reduceIte, Matrix.one_apply]; norm_num

/-- Matrix-vector action of `diffMat1D N`: `(diffMat1D N *ᵥ u) i = u (i + 1) - u i`. -/
theorem diffMat1D_mulVec (N : ℕ) [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    (diffMat1D N *ᵥ u) i = u (i + 1) - u i := by
  simp only [Matrix.mulVec, dotProduct, diffMat1D_apply, diffVec1D_eq_single, Pi.sub_apply,
    sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
    fin_sub_eq_iff, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Transpose action of `diffMat1D N`: `((diffMat1D N)ᵀ *ᵥ u) i = u (i - 1) - u i`. -/
theorem diffMat1D_transpose_mulVec (N : ℕ) [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    ((diffMat1D N)ᵀ *ᵥ u) i = u (i - 1) - u i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diffMat1D_apply,
    diffVec1D_eq_single, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul, fin_sub_left_eq_iff, show ∀ j : Fin N, (i - j = 0) ↔ (j = i) from
      fun _ ↦ sub_eq_zero.trans eq_comm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Matrix-vector action of `avgMat1D N`: `(avgMat1D N *ᵥ u) i = (u i + u (i + 1)) / 2`. -/
theorem avgMat1D_mulVec (N : ℕ) [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    (avgMat1D N *ᵥ u) i = (u i + u (i + 1)) / 2 := by
  simp only [Matrix.mulVec, dotProduct, avgMat1D_apply, avgVec1D_eq_single, Pi.add_apply,
    add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sub_eq_zero,
    fin_sub_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
/-- `avgMat1D N` fixes constant vectors for `N ≥ 1`. -/
theorem avgMat1D_mulVec_const (N : ℕ) [NeZero N] :
    avgMat1D N *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by ext i; rw [avgMat1D_mulVec]; norm_num

/-- Generating first row `\vec v₁^{(k)}` of the `2k`-th order finite-difference matrix. -/
def highOrderDiffVec {k : ℕ} (c : Fin k → ℝ) (N : ℕ) : Fin N → ℝ := fun j ↦ ∑ s : Fin k,
  c s * ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) -
    (if j.val = (N - s.val % N) % N then 1 else 0))
theorem highOrderDiffVec_def {k : ℕ} (c : Fin k → ℝ) (N : ℕ) : highOrderDiffVec c N = fun j ↦
    ∑ s : Fin k, c s * ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) -
      (if j.val = (N - s.val % N) % N then 1 else 0)) := by rfl
@[simp, grind =] theorem highOrderDiffVec_apply {k : ℕ} (c : Fin k → ℝ) (N : ℕ) (j : Fin N) :
    highOrderDiffVec c N j = ∑ s : Fin k, c s *
      ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) -
        (if j.val = (N - s.val % N) % N then 1 else 0)) := by rfl

/-- Generating first row `\vec v₀^{(k)}` of the `2k`-th order averaging matrix. -/
def highOrderAvgVec {k : ℕ} (d : Fin k → ℝ) (N : ℕ) : Fin N → ℝ := fun j ↦ ∑ s : Fin k,
  d s * ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) +
    (if j.val = (N - s.val % N) % N then 1 else 0))
theorem highOrderAvgVec_def {k : ℕ} (d : Fin k → ℝ) (N : ℕ) : highOrderAvgVec d N = fun j ↦
    ∑ s : Fin k, d s * ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) +
      (if j.val = (N - s.val % N) % N then 1 else 0)) := by rfl
@[simp, grind =] theorem highOrderAvgVec_apply {k : ℕ} (d : Fin k → ℝ) (N : ℕ) (j : Fin N) :
    highOrderAvgVec d N j = ∑ s : Fin k, d s * ((if j.val = (s.val + 1) % N then (1 : ℝ) else 0) +
      (if j.val = (N - s.val % N) % N then 1 else 0)) := by rfl

/-- `Pi.single` expression for `highOrderDiffVec` when `[NeZero N]`. -/
theorem highOrderDiffVec_eq_sum_single {k : ℕ} (c : Fin k → ℝ) (N : ℕ) [NeZero N] :
    highOrderDiffVec c N = ∑ s : Fin k, c s •
      (Pi.single (Fin.ofNat N (s.val + 1)) (1 : ℝ) - Pi.single (-Fin.ofNat N s.val) 1) := by
  ext j; simp only [highOrderDiffVec_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_ofNat, Fin.val_neg']
/-- `Pi.single` expression for `highOrderAvgVec` when `[NeZero N]`. -/
theorem highOrderAvgVec_eq_sum_single {k : ℕ} (d : Fin k → ℝ) (N : ℕ) [NeZero N] :
    highOrderAvgVec d N = ∑ s : Fin k, d s •
      (Pi.single (Fin.ofNat N (s.val + 1)) (1 : ℝ) + Pi.single (-Fin.ofNat N s.val) 1) := by
  ext j; simp only [highOrderAvgVec_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_ofNat, Fin.val_neg']
/-- The entries of `highOrderDiffVec c N` sum to `0`. -/
theorem sum_highOrderDiffVec {k : ℕ} (c : Fin k → ℝ) (N : ℕ) :
    ∑ j : Fin N, highOrderDiffVec c N j = 0 := by
  cases N with | zero => simp | succ _ =>
    rw [highOrderDiffVec_eq_sum_single]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [← Finset.mul_sum, Finset.sum_sub_distrib]
/-- The entries of `highOrderAvgVec d N` sum to `2 * ∑ s, d s` for `N ≥ 1`. -/
theorem sum_highOrderAvgVec {k : ℕ} (d : Fin k → ℝ) (N : ℕ) [NeZero N] :
    ∑ j : Fin N, highOrderAvgVec d N j = 2 * ∑ s : Fin k, d s := by
  rw [highOrderAvgVec_eq_sum_single]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte]; ring

/-- `2k`-th order 1D finite-difference circulant matrix `𝔻₁^{(k)}`. -/
def highOrderDiffMat {k : ℕ} (c : Fin k → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (highOrderDiffVec c N)
theorem highOrderDiffMat_def {k : ℕ} (c : Fin k → ℝ) (N : ℕ) :
    highOrderDiffMat c N = Matrix.rowCirculant (highOrderDiffVec c N) := by rfl
@[simp, grind =] theorem highOrderDiffMat_apply {k : ℕ} (c : Fin k → ℝ) (N : ℕ) (i j : Fin N) :
    highOrderDiffMat c N i j = highOrderDiffVec c N (j - i) := by rfl
/-- `2k`-th order 1D averaging circulant matrix `𝔻₀^{(k)}`. -/
def highOrderAvgMat {k : ℕ} (d : Fin k → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (highOrderAvgVec d N)
theorem highOrderAvgMat_def {k : ℕ} (d : Fin k → ℝ) (N : ℕ) :
    highOrderAvgMat d N = Matrix.rowCirculant (highOrderAvgVec d N) := by rfl
@[simp, grind =] theorem highOrderAvgMat_apply {k : ℕ} (d : Fin k → ℝ) (N : ℕ) (i j : Fin N) :
    highOrderAvgMat d N i j = highOrderAvgVec d N (j - i) := by rfl

/-- Matrix-vector action (`\eqref{2kfdm}`) of `highOrderDiffMat c N` for `N ≥ 1`. -/
theorem highOrderDiffMat_mulVec {k : ℕ} (c : Fin k → ℝ) (N : ℕ) [NeZero N]
    (u : Fin N → ℝ) (i : Fin N) :
    (highOrderDiffMat c N *ᵥ u) i =
      ∑ s : Fin k, c s * (u (i + Fin.ofNat N (s.val + 1)) - u (i - Fin.ofNat N s.val)) := by
  simp only [Matrix.mulVec, dotProduct, highOrderDiffMat_apply, highOrderDiffVec_eq_sum_single,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, fin_sub_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [sub_eq_add_neg]
/-- Every row of `highOrderDiffMat c N` sums to `0`. -/
theorem highOrderDiffMat_rowSum_zero {k : ℕ} (c : Fin k → ℝ) (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, highOrderDiffMat c N i j = 0 := by
  cases N with | zero => exact Fin.elim0 i | succ _ =>
    exact (Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl).trans
      (sum_highOrderDiffVec c _)
/-- `highOrderDiffMat c N` annihilates constant vectors. -/
theorem highOrderDiffMat_mulVec_const {k : ℕ} (c : Fin k → ℝ) (N : ℕ) :
    highOrderDiffMat c N *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using highOrderDiffMat_rowSum_zero c N i
/-- Matrix-vector action (`\eqref{2kfdm}`) of `highOrderAvgMat d N` for `N ≥ 1`. -/
theorem highOrderAvgMat_mulVec {k : ℕ} (d : Fin k → ℝ) (N : ℕ) [NeZero N]
    (u : Fin N → ℝ) (i : Fin N) :
    (highOrderAvgMat d N *ᵥ u) i =
      ∑ s : Fin k, d s * (u (i + Fin.ofNat N (s.val + 1)) + u (i - Fin.ofNat N s.val)) := by
  simp only [Matrix.mulVec, dotProduct, highOrderAvgMat_apply, highOrderAvgVec_eq_sum_single,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, fin_sub_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [sub_eq_add_neg]
/-- Table 1 derivative coefficients `(c₁, ..., c_k)` (`k = 1..4`, corrected `c₁ = 75/64` at
`k = 3`; totalized to `0` outside `1 ≤ k ≤ 4`). -/
noncomputable def stencilDiffCoeff : (k : ℕ) → Fin k → ℝ
  | 1 => ![1] | 2 => ![9 / 8, -1 / 24] | 3 => ![75 / 64, -25 / 384, 3 / 640]
  | 4 => ![1225 / 1024, -245 / 3072, 49 / 5120, -5 / 7168] | _ => 0
@[simp] theorem stencilDiffCoeff_zero : stencilDiffCoeff 0 = 0 := by rfl
@[simp] theorem stencilDiffCoeff_one : stencilDiffCoeff 1 = ![1] := by rfl
@[simp] theorem stencilDiffCoeff_two : stencilDiffCoeff 2 = ![9 / 8, -1 / 24] := by rfl
@[simp] theorem stencilDiffCoeff_three :
    stencilDiffCoeff 3 = ![75 / 64, -25 / 384, 3 / 640] := by rfl
@[simp] theorem stencilDiffCoeff_four :
    stencilDiffCoeff 4 = ![1225 / 1024, -245 / 3072, 49 / 5120, -5 / 7168] := by rfl
/-- Table 1 interpolation coefficients `(d₁, ..., d_k)` (`k = 1..4`; totalized to `0` outside
`1 ≤ k ≤ 4`). -/
noncomputable def stencilAvgCoeff : (k : ℕ) → Fin k → ℝ
  | 1 => ![1 / 2] | 2 => ![9 / 16, -1 / 16] | 3 => ![75 / 128, -25 / 256, 3 / 256]
  | 4 => ![1225 / 2048, -245 / 2048, 49 / 2048, -5 / 2048] | _ => 0
@[simp] theorem stencilAvgCoeff_zero : stencilAvgCoeff 0 = 0 := by rfl
@[simp] theorem stencilAvgCoeff_one : stencilAvgCoeff 1 = ![1 / 2] := by rfl
@[simp] theorem stencilAvgCoeff_two : stencilAvgCoeff 2 = ![9 / 16, -1 / 16] := by rfl
@[simp] theorem stencilAvgCoeff_three :
    stencilAvgCoeff 3 = ![75 / 128, -25 / 256, 3 / 256] := by rfl
@[simp] theorem stencilAvgCoeff_four :
    stencilAvgCoeff 4 = ![1225 / 2048, -245 / 2048, 49 / 2048, -5 / 2048] := by rfl

/-- For `k = 1`, `highOrderDiffMat (stencilDiffCoeff 1) N` coincides with `diffMat1D N`. -/
theorem highOrderDiffMat_one_eq_diffMat1D (N : ℕ) :
    highOrderDiffMat (stencilDiffCoeff 1) N = diffMat1D N := by
  cases N with | zero => ext i; exact Fin.elim0 i | succ _ => ext i j; simp
/-- For `k = 1`, `highOrderAvgMat (stencilAvgCoeff 1) N` coincides with `avgMat1D N`. -/
theorem highOrderAvgMat_one_eq_avgMat1D (N : ℕ) :
    highOrderAvgMat (stencilAvgCoeff 1) N = avgMat1D N := by
  cases N with | zero => ext i; exact Fin.elim0 i | succ _ =>
    ext i j; simp only [highOrderAvgMat_apply, avgMat1D_apply, highOrderAvgVec_apply,
      Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.zero_mod, tsub_zero, Nat.mod_self,
      avgVec1D_apply, stencilAvgCoeff_one, Matrix.cons_val_fin_one]; split_ifs <;> norm_num

/-- Exact order-`2k` derivative polynomial moment conditions for Table 1 (`1 ≤ k ≤ 4`). -/
theorem stencilDiffCoeff_moment {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {m : ℕ} (hm : m < k) :
    ∑ s : Fin k, stencilDiffCoeff k s * (2 * (s.val : ℝ) + 1) ^ (2 * m + 1) =
      if m = 0 then 1 else 0 := by
  interval_cases k <;> interval_cases m <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
/-- Exact order-`2k` interpolation polynomial moment conditions for Table 1 (`1 ≤ k ≤ 4`). -/
theorem stencilAvgCoeff_moment {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {m : ℕ} (hm : m < k) :
    2 * ∑ s : Fin k, stencilAvgCoeff k s * (2 * (s.val : ℝ) + 1) ^ (2 * m) =
      if m = 0 then 1 else 0 := by
  interval_cases k <;> interval_cases m <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]

private lemma sum_range_two_mul_of_even_zero (k : ℕ) (f : ℕ → ℝ) (he : ∀ j, f (2 * j) = 0) :
    ∑ n ∈ Finset.range (2 * k), f n = ∑ j : Fin k, f (2 * j.val + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, he k, add_zero,
      Fin.sum_univ_castSucc]; simp

private lemma sum_range_two_mul_of_odd_zero (k : ℕ) (f : ℕ → ℝ) (ho : ∀ j, f (2 * j + 1) = 0) :
    ∑ n ∈ Finset.range (2 * k), f n = ∑ j : Fin k, f (2 * j.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, ho k, add_zero,
      Fin.sum_univ_castSucc]; simp

/-- Exactness of the `2k`-th order derivative stencil (`\eqref{2kfdm}`, Table 1) on polynomials
of degree `< 2 * k` (`1 ≤ k ≤ 4`). -/
theorem stencilDiffCoeff_poly_exact {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {h : ℝ} (hh : h ≠ 0)
    (x : ℝ) {P : Polynomial ℝ} (hdeg : P.natDegree < 2 * k) :
    ∑ m : Fin k, stencilDiffCoeff k m *
        (P.eval (x + ((m : ℝ) + 1 / 2) * h) - P.eval (x - ((m : ℝ) + 1 / 2) * h)) / h =
      P.derivative.eval x := by
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C x)
  have hQdeg : Q.natDegree < 2 * k := lt_of_le_of_lt Polynomial.natDegree_comp_le
    (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdeg)
  have hQeval : ∀ δ : ℝ, P.eval (x + δ) = Q.eval δ := fun δ ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm]
  have hterm : ∀ m : Fin k,
      stencilDiffCoeff k m * (P.eval (x + ((m : ℝ) + 1 / 2) * h) -
        P.eval (x - ((m : ℝ) + 1 / 2) * h)) / h =
        ∑ j : Fin k, Q.coeff (2 * j.val + 1) * (h ^ (2 * j.val) / (2 : ℝ) ^ (2 * j.val)) *
          (stencilDiffCoeff k m * (2 * (m : ℝ) + 1) ^ (2 * j.val + 1)) := by
    intro m
    set δ : ℝ := ((m : ℝ) + 1 / 2) * h
    rw [show x - δ = x + -δ from sub_eq_add_neg x δ, hQeval δ, hQeval (-δ),
      Polynomial.eval_eq_sum_range' hQdeg δ, Polynomial.eval_eq_sum_range' hQdeg (-δ),
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [sum_range_two_mul_of_even_zero k _ fun j ↦ by
      rw [(even_two_mul j).neg_pow, sub_self, mul_zero], Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : δ ^ (2 * j.val + 1) - (-δ) ^ (2 * j.val + 1) = 2 * δ ^ (2 * j.val + 1) := by
      rw [pow_succ (-δ), (even_two_mul j.val).neg_pow]; ring
    have hδ : δ = (2 * (m : ℝ) + 1) * (h / 2) := by dsimp [δ]; ring
    rw [hpow, hδ, mul_pow, div_pow, pow_succ h, pow_succ (2 : ℝ), pow_succ (2 * (m : ℝ) + 1)]
    field_simp [hh]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hmom : ∀ j : Fin k, ∑ m : Fin k,
      Q.coeff (2 * j.val + 1) * (h ^ (2 * j.val) / (2 : ℝ) ^ (2 * j.val)) *
        (stencilDiffCoeff k m * (2 * (m : ℝ) + 1) ^ (2 * j.val + 1)) =
      Q.coeff (2 * j.val + 1) * (h ^ (2 * j.val) / (2 : ℝ) ^ (2 * j.val)) *
        (if j.val = 0 then 1 else 0) := fun j ↦ by
    rw [← Finset.mul_sum]; congr 1
    simpa using stencilDiffCoeff_moment hk1 hk4 j.isLt
  simp_rw [hmom]
  rw [Finset.sum_eq_single ⟨0, hk1⟩ (fun j _ hj ↦ by
    have hv : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    simp [hv]) (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  simp only [mul_zero, pow_zero, div_one, ↓reduceIte, mul_one]
  have hc : Q.coeff 1 = Q.derivative.coeff 0 := by
    simpa using (Polynomial.coeff_derivative Q 0).symm
  rw [hc, Polynomial.coeff_zero_eq_eval_zero]
  simp [Q, Polynomial.derivative_comp, add_comm]

/-- Exactness of the `2k`-th order averaging stencil (`\eqref{2kfdm}`, Table 1) on polynomials
of degree `< 2 * k` (`1 ≤ k ≤ 4`). -/
theorem stencilAvgCoeff_poly_exact {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (h x : ℝ)
    {P : Polynomial ℝ} (hdeg : P.natDegree < 2 * k) :
    ∑ m : Fin k, stencilAvgCoeff k m *
        (P.eval (x + ((m : ℝ) + 1 / 2) * h) + P.eval (x - ((m : ℝ) + 1 / 2) * h)) =
      P.eval x := by
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C x)
  have hQdeg : Q.natDegree < 2 * k := lt_of_le_of_lt Polynomial.natDegree_comp_le
    (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdeg)
  have hQeval : ∀ δ : ℝ, P.eval (x + δ) = Q.eval δ := fun δ ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm]
  have hterm : ∀ m : Fin k,
      stencilAvgCoeff k m * (P.eval (x + ((m : ℝ) + 1 / 2) * h) +
        P.eval (x - ((m : ℝ) + 1 / 2) * h)) =
        ∑ j : Fin k, Q.coeff (2 * j.val) * (h / 2) ^ (2 * j.val) *
          (2 * (stencilAvgCoeff k m * (2 * (m : ℝ) + 1) ^ (2 * j.val))) := by
    intro m
    set δ : ℝ := ((m : ℝ) + 1 / 2) * h
    rw [show x - δ = x + -δ from sub_eq_add_neg x δ, hQeval δ, hQeval (-δ),
      Polynomial.eval_eq_sum_range' hQdeg δ, Polynomial.eval_eq_sum_range' hQdeg (-δ),
      ← Finset.sum_add_distrib]
    simp_rw [← mul_add]
    rw [sum_range_two_mul_of_odd_zero k _ fun j ↦ by
      rw [pow_succ (-δ), (even_two_mul j).neg_pow, pow_succ δ]; ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : δ ^ (2 * j.val) + (-δ) ^ (2 * j.val) = 2 * δ ^ (2 * j.val) := by
      rw [(even_two_mul j.val).neg_pow]; ring
    have hδ : δ = (2 * (m : ℝ) + 1) * (h / 2) := by dsimp [δ]; ring
    rw [hpow, hδ, mul_pow]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hmom : ∀ j : Fin k, ∑ m : Fin k,
      Q.coeff (2 * j.val) * (h / 2) ^ (2 * j.val) *
        (2 * (stencilAvgCoeff k m * (2 * (m : ℝ) + 1) ^ (2 * j.val))) =
      Q.coeff (2 * j.val) * (h / 2) ^ (2 * j.val) * (if j.val = 0 then 1 else 0) := fun j ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
    simpa using stencilAvgCoeff_moment hk1 hk4 j.isLt
  simp_rw [hmom]
  rw [Finset.sum_eq_single ⟨0, hk1⟩ (fun j _ hj ↦ by
    have hv : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    simp [hv]) (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  simp only [mul_zero, pow_zero, ↓reduceIte, mul_one]
  rw [Polynomial.coeff_zero_eq_eval_zero, ← hQeval 0, add_zero]

/-- **Erratum (`paper.tex`, `\eqref{2kfdm}`)**: both sums range over `s = 1..k` while indexing
`c_l`, `d_l`, and `φ_{j-l}` by a free variable `l`. Fixing `l : Fin 2` at `k = 2` fails
exactness on `φ(x) = x` (derivative `1`) and `φ(x) = 1` (value `1`). -/
theorem erratum_2kfdm_free_index_l (l : Fin 2) {h : ℝ} (hh : h ≠ 0) (xMid : ℝ) :
    (h⁻¹ * ∑ s : Fin 2, stencilDiffCoeff 2 l *
      ((xMid + ((s.val : ℝ) + 1 / 2) * h) - (xMid - ((s.val : ℝ) + 1 / 2) * h)) ≠ 1) ∧
    (let φ₁ : ℝ → ℝ := fun _ ↦ 1
     ∑ s : Fin 2, stencilAvgCoeff 2 l *
       (φ₁ (xMid + ((s.val : ℝ) + 1 / 2) * h) + φ₁ (xMid - ((l.val : ℝ) + 1 / 2) * h)) ≠
       φ₁ xMid) := by
  fin_cases l <;>
    exact ⟨by simp; ring_nf; field_simp [hh]; norm_num, by dsimp only; simp; norm_num⟩
/-- **Erratum (`paper.tex`, Table 1)**: printed `k = 3` tuple `(25/64, -25/384, 3/640)` fails
the order-1 derivative moment condition (`7/32 ≠ 1`). -/
theorem erratum_table1_k3_c1_disproof :
    let cPaper : Fin 3 → ℝ := ![25 / 64, -25 / 384, 3 / 640]
    ∑ s : Fin 3, cPaper s * (2 * (s.val : ℝ) + 1) ^ 1 = 7 / 32 ∧
      ∑ s : Fin 3, cPaper s * (2 * (s.val : ℝ) + 1) ^ 1 ≠ 1 :=
  ⟨by norm_num [Fin.sum_univ_three], by norm_num [Fin.sum_univ_three]⟩

end Stencils1D

/-! ### 2. Kronecker Commutativity and 3D Discrete Operators -/

section KroneckerAnd3DOps

/-- **Lemma (`\label{abelian_kron}`, 2-factor)**: Kronecker products of commuting matrices
commute. -/
theorem commute_kronecker_of_commute {R ι₁ ι₂ : Type*} [CommSemiring R] [Fintype ι₁]
    [Fintype ι₂] {A₁ B₁ : Matrix ι₁ ι₁ R} {A₂ B₂ : Matrix ι₂ ι₂ R}
    (h₁ : Commute A₁ B₁) (h₂ : Commute A₂ B₂) : Commute (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁.eq, h₂.eq]
/-- **Lemma (`\label{abelian_kron}`, 3-factor)**: ternary Kronecker products of commuting matrices
commute. -/
theorem commute_kronecker₃_of_commute {R ι₁ ι₂ ι₃ : Type*} [CommSemiring R] [Fintype ι₁]
    [Fintype ι₂] [Fintype ι₃] {A₁ B₁ : Matrix ι₁ ι₁ R} {A₂ B₂ : Matrix ι₂ ι₂ R}
    {A₃ B₃ : Matrix ι₃ ι₃ R} (h₁ : Commute A₁ B₁) (h₂ : Commute A₂ B₂) (h₃ : Commute A₃ B₃) :
    Commute (A₁ ⊗ₖ (A₂ ⊗ₖ A₃)) (B₁ ⊗ₖ (B₂ ⊗ₖ B₃)) :=
  commute_kronecker_of_commute h₁ (commute_kronecker_of_commute h₂ h₃)

section
variable {R : Type*} {n : ℕ} {ι : Fin n → Type*}
/-- General `n`-fold Kronecker product `kronFamily A` indexed by `i : Fin n`. -/
def kronFamily [CommMonoid R] (A : ∀ i, Matrix (ι i) (ι i) R) :
    Matrix (∀ i, ι i) (∀ i, ι i) R := Matrix.of fun x y ↦ ∏ i : Fin n, A i (x i) (y i)
theorem kronFamily_def [CommMonoid R] (A : ∀ i, Matrix (ι i) (ι i) R) :
    kronFamily A = Matrix.of fun x y ↦ ∏ i : Fin n, A i (x i) (y i) := by rfl
@[simp, grind =] theorem kronFamily_apply [CommMonoid R] (A : ∀ i, Matrix (ι i) (ι i) R)
    (x y : ∀ i, ι i) : kronFamily A x y = ∏ i : Fin n, A i (x i) (y i) := by rfl
/-- Mixed-product property for `kronFamily`. -/
theorem kronFamily_mul_kronFamily [CommSemiring R] [∀ i, Fintype (ι i)]
    (A B : ∀ i, Matrix (ι i) (ι i) R) :
    kronFamily A * kronFamily B = kronFamily fun i ↦ A i * B i := by
  classical
  ext x y; simp only [Matrix.mul_apply, kronFamily_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i z ↦ A i (x i) z * B i z (y i)).symm
/-- **Lemma (`\label{abelian_kron}`, general `n`-factor)**: `kronFamily A` and `kronFamily B`
commute whenever `A i` and `B i` commute for all `i`. -/
theorem commute_kronFamily_of_commute [CommSemiring R] [∀ i, Fintype (ι i)]
    {A B : ∀ i, Matrix (ι i) (ι i) R} (h : ∀ i, Commute (A i) (B i)) :
    Commute (kronFamily A) (kronFamily B) := by
  rw [Commute, SemiconjBy, kronFamily_mul_kronFamily, kronFamily_mul_kronFamily]
  congr 1; funext i; exact (h i).eq
end

/-- 3D periodic grid index type `Fin N × Fin N × Fin N`. -/
abbrev Grid3D (N : ℕ) := Fin N × Fin N × Fin N
/-- 3D vector-field grid index type `Fin 3 × Grid3D N`. -/
abbrev VecGrid3D (N : ℕ) := Fin 3 × Grid3D N

section GridOps
variable {N : ℕ}
private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Three-factor tensor insertion `1 ⊗ 1 ⊗ F₀`, `1 ⊗ F₁ ⊗ 1`, `F₂ ⊗ 1 ⊗ 1` on `Grid3D N`. -/
def diagKron3 {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) : Fin 3 → Matrix (Grid3D N) (Grid3D N) R
  | 0 => (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ F 0)
  | 1 => (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (F 1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) R))
  | 2 => F 2 ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (1 : Matrix (Fin N) (Fin N) R))
theorem diagKron3_def {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) (i : Fin 3) : diagKron3 F i = match i with
      | 0 => (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ F 0)
      | 1 => (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (F 1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) R))
      | 2 => F 2 ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by
  fin_cases i <;> rfl
@[simp, grind =] theorem diagKron3_zero {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) : diagKron3 F 0 =
    (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ F 0) := by rfl
@[simp, grind =] theorem diagKron3_one {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) : diagKron3 F 1 =
    (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (F 1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by rfl
@[simp, grind =] theorem diagKron3_two {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) : diagKron3 F 2 =
    F 2 ⊗ₖ ((1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (1 : Matrix (Fin N) (Fin N) R)) := by rfl
theorem diagKron3_transpose {R : Type*} [MulZeroOneClass R] {N : ℕ}
    (F : Fin 3 → Matrix (Fin N) (Fin N) R) (j : Fin 3) :
    (diagKron3 F j)ᵀ = diagKron3 (fun c ↦ (F c)ᵀ) j := by
  have hk : ∀ {m n : Type} (A : Matrix m m R) (B : Matrix n n R), (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
    fun _ _ ↦ rfl
  rcases fin3_eq_cases j with rfl | rfl | rfl <;> simp [hk]
theorem diagKron3_comm {R : Type*} [CommSemiring R] {N : ℕ}
    (A B : Fin 3 → Matrix (Fin N) (Fin N) R) (h : ∀ a b, A a * B b = B b * A a) (i j : Fin 3) :
    diagKron3 A i * diagKron3 B j = diagKron3 B j * diagKron3 A i := by
  have h1 : ∀ M : Matrix (Fin N) (Fin N) R, 1 * M = M * 1 := fun M ↦ by simp
  rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases j with rfl | rfl | rfl <;>
    simp only [diagKron3_zero, diagKron3_one, diagKron3_two] <;>
    exact (commute_kronecker₃_of_commute
      (by first | exact h1 _ | exact (h1 _).symm | exact h _ _)
      (by first | exact h1 _ | exact (h1 _).symm | exact h _ _)
      (by first | exact h1 _ | exact (h1 _).symm | exact h _ _)).eq

/-- Simple-lattice 3D discrete derivative blocks `K₁, K₂, K₃`. -/
noncomputable def kOp (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    Fin 3 → Matrix (Grid3D N) (Grid3D N) ℝ
  | 0 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (h⁻¹ • D₁))
  | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((h⁻¹ • D₁) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
  | 2 => (h⁻¹ • D₁) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
theorem kOp_def (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (i : Fin 3) : kOp D₁ h i = match i with
  | 0 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (h⁻¹ • D₁))
  | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((h⁻¹ • D₁) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
  | 2 => (h⁻¹ • D₁) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  rfl
@[simp, grind =] theorem kOp_zero (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : kOp D₁ h 0 =
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (h⁻¹ • D₁)) := by rfl
@[simp, grind =] theorem kOp_one (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : kOp D₁ h 1 =
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((h⁻¹ • D₁) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl
@[simp, grind =] theorem kOp_two (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : kOp D₁ h 2 =
    (h⁻¹ • D₁) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl
theorem kOp_eq_diagKron3 (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (i : Fin 3) :
    kOp D₁ h i = diagKron3 (fun _ ↦ h⁻¹ • D₁) i := by fin_cases i <;> rfl
/-- Simple-lattice 3D discrete Bloch-shift blocks `L₁, L₂, L₃`. -/
def lOp (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) :
    Fin 3 → Matrix (Grid3D N) (Grid3D N) ℝ
  | 0 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (α 0 • D₀))
  | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((α 1 • D₀) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
  | 2 => (α 2 • D₀) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
theorem lOp_def (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    lOp D₀ α i = match i with
      | 0 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (α 0 • D₀))
      | 1 => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((α 1 • D₀) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
      | 2 =>
        (α 2 • D₀) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  rfl
@[simp, grind =] theorem lOp_zero (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) : lOp D₀ α 0 =
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (α 0 • D₀)) := by rfl
@[simp, grind =] theorem lOp_one (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) : lOp D₀ α 1 =
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((α 1 • D₀) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl
@[simp, grind =] theorem lOp_two (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) : lOp D₀ α 2 =
    (α 2 • D₀) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl
theorem lOp_eq_diagKron3 (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    lOp D₀ α i = diagKron3 (fun c ↦ α c • D₀) i := by fin_cases i <;> rfl
/-- Complexified simple-lattice blocks `𝒟_i = K_i + i L_i`. -/
noncomputable def dOp (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    Matrix (Grid3D N) (Grid3D N) ℂ :=
  (kOp D₁ h i).map Complex.ofReal + Complex.I • (lOp D₀ α i).map Complex.ofReal
theorem dOp_def (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    dOp D₁ D₀ h α i =
      (kOp D₁ h i).map Complex.ofReal + Complex.I • (lOp D₀ α i).map Complex.ofReal := by rfl
@[simp, grind =] theorem dOp_apply (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (i : Fin 3) (x y : Grid3D N) : dOp D₁ D₀ h α i x y =
    (kOp D₁ h i x y : ℂ) + Complex.I * (lOp D₀ α i x y : ℂ) := by rfl
/-- General-lattice derivative blocks `\hat K_i = ∑ j, Bmat j i • K_j`. -/
noncomputable def kHatOp (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Matrix (Grid3D N) (Grid3D N) ℝ :=
  ∑ j : Fin 3, Bmat j i • kOp D₁ h j
theorem kHatOp_def (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) : kHatOp D₁ h Bmat i = ∑ j : Fin 3, Bmat j i • kOp D₁ h j := by rfl
@[simp, grind =] theorem kHatOp_apply (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (x y : Grid3D N) :
    kHatOp D₁ h Bmat i x y = ∑ j : Fin 3, Bmat j i * kOp D₁ h j x y := by
  simp [kHatOp_def, Matrix.sum_apply]
@[simp] theorem kHatOp_one (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (i : Fin 3) :
    kHatOp D₁ h 1 i = kOp D₁ h i := by
  rw [kHatOp_def, Finset.sum_eq_single i] <;> simp +contextual
/-- General-lattice blocks `\hat 𝒟_i = \hat K_i + i L_i`. -/
noncomputable def dHatOp (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Matrix (Grid3D N) (Grid3D N) ℂ :=
  (kHatOp D₁ h Bmat i).map Complex.ofReal + Complex.I • (lOp D₀ α i).map Complex.ofReal
theorem dHatOp_def (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : dHatOp D₁ D₀ h α Bmat i =
    (kHatOp D₁ h Bmat i).map Complex.ofReal + Complex.I • (lOp D₀ α i).map Complex.ofReal := by
  rfl
@[simp, grind =] theorem dHatOp_apply (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (x y : Grid3D N) :
    dHatOp D₁ D₀ h α Bmat i x y =
      (kHatOp D₁ h Bmat i x y : ℂ) + Complex.I * (lOp D₀ α i x y : ℂ) := by rfl
@[simp] theorem dHatOp_one (D₁ D₀ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (i : Fin 3) : dHatOp D₁ D₀ h α 1 i = dOp D₁ D₀ h α i := by
  rw [dHatOp_def, kHatOp_one, dOp_def]

theorem map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
theorem map_ofReal_kronecker {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (A ⊗ₖ B).map Complex.ofReal = A.map Complex.ofReal ⊗ₖ B.map Complex.ofReal := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp
theorem map_ofReal_smul_mat {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A).map Complex.ofReal = (r : ℂ) • A.map Complex.ofReal := by ext _ _; simp
theorem map_ofReal_diagKron3 (F : Fin 3 → Matrix (Fin N) (Fin N) ℝ) (i : Fin 3) :
    (diagKron3 F i).map Complex.ofReal = diagKron3 (fun c ↦ (F c).map Complex.ofReal) i := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  rcases fin3_eq_cases i with rfl | rfl | rfl <;> simp [map_ofReal_kronecker, h1]

private lemma smul_mul_smul_comm {A B : Matrix (Fin N) (Fin N) ℝ} (h : A * B = B * A) (a b : ℝ) :
    (a • A) * (b • B) = (b • B) * (a • A) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_comm]

/-- **Proposition (`\label{commutativity_of_K}`, `K_i K_j = K_j K_i`)**. -/
theorem kOp_mul_comm (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (i j : Fin 3) :
    kOp D₁ h i * kOp D₁ h j = kOp D₁ h j * kOp D₁ h i := by
  rw [kOp_eq_diagKron3, kOp_eq_diagKron3]; exact diagKron3_comm _ _ (fun _ _ ↦ rfl) i j
/-- **Proposition (`\label{commutativity_of_K}`, `L_i L_j = L_j L_i`)**. -/
theorem lOp_mul_comm (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    lOp D₀ α i * lOp D₀ α j = lOp D₀ α j * lOp D₀ α i := by
  rw [lOp_eq_diagKron3, lOp_eq_diagKron3]
  exact diagKron3_comm _ _ (fun a b ↦ smul_mul_smul_comm rfl (α a) (α b)) i j
/-- **Proposition (`\label{commutativity_of_K}`, `L_i K_j = K_j L_i`)**. -/
theorem lOp_mul_kOp_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₁ * D₀ = D₀ * D₁)
    (h : ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    lOp D₀ α i * kOp D₁ h j = kOp D₁ h j * lOp D₀ α i := by
  rw [lOp_eq_diagKron3, kOp_eq_diagKron3]
  exact diagKron3_comm _ _ (fun a _ ↦ smul_mul_smul_comm hcomm.symm (α a) h⁻¹) i j
/-- General-lattice blocks `kHatOp` commute pairwise for any `D₁` and `Bmat`. -/
theorem kHatOp_mul_comm (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    kHatOp D₁ h Bmat i * kHatOp D₁ h Bmat j = kHatOp D₁ h Bmat j * kHatOp D₁ h Bmat i := by
  simp only [kHatOp_def, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [kOp_mul_comm D₁ h s r, smul_comm]
/-- Whenever `D₁ * D₀ = D₀ * D₁`, `lOp D₀ α i` commutes with `kHatOp D₁ h Bmat j`. -/
theorem lOp_mul_kHatOp_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₁ * D₀ = D₀ * D₁)
    (h : ℝ) (α : Fin 3 → ℝ) (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    lOp D₀ α i * kHatOp D₁ h Bmat j = kHatOp D₁ h Bmat j * lOp D₀ α i := by
  simp only [kHatOp_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [lOp_mul_kOp_comm hcomm h α i r]
/-- Complexified general-lattice blocks `dHatOp` commute pairwise when `D₁ * D₀ = D₀ * D₁`. -/
theorem dHatOp_mul_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₁ * D₀ = D₀ * D₁)
    (h : ℝ) (α : Fin 3 → ℝ) (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dHatOp D₁ D₀ h α Bmat i * dHatOp D₁ D₀ h α Bmat j =
      dHatOp D₁ D₀ h α Bmat j * dHatOp D₁ D₀ h α Bmat i := by
  simp only [dHatOp_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← map_ofReal_mul, kHatOp_mul_comm D₁ h Bmat i j, lOp_mul_comm D₀ α i j,
    lOp_mul_kHatOp_comm hcomm h α Bmat i j, lOp_mul_kHatOp_comm hcomm h α Bmat j i, smul_add]
  abel
/-- Complexified simple-lattice blocks `dOp` commute pairwise whenever `D₁ * D₀ = D₀ * D₁`. -/
theorem dOp_mul_comm {D₁ D₀ : Matrix (Fin N) (Fin N) ℝ} (hcomm : D₁ * D₀ = D₀ * D₁)
    (h : ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    dOp D₁ D₀ h α i * dOp D₁ D₀ h α j = dOp D₁ D₀ h α j * dOp D₁ D₀ h α i := by
  simpa only [dHatOp_one] using dHatOp_mul_comm hcomm h α 1 i j
/-- General-lattice blocks built from row-circulant matrices commute pairwise. -/
theorem dHatOp_rowCirculant_mul_comm (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat i *
        dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat j =
      dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat j *
        dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat i :=
  dHatOp_mul_comm (Matrix.rowCirculant_mul_comm v₁ v₀) h α Bmat i j
/-- Simple-lattice blocks built from row-circulant matrices commute pairwise. -/
theorem dOp_rowCirculant_mul_comm (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ) (i j : Fin 3) :
    dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α i *
        dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α j =
      dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α j *
        dOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α i :=
  dOp_mul_comm (Matrix.rowCirculant_mul_comm v₁ v₀) h α i j
/-- `lOp` and `kOp` built from row-circulant matrices commute unconditionally. -/
theorem lOp_rowCirculant_mul_kOp_comm (v₀ v₁ : Fin N → ℝ) (α : Fin 3 → ℝ) (h : ℝ)
    (i j : Fin 3) :
    lOp (Matrix.rowCirculant v₀) α j * kOp (Matrix.rowCirculant v₁) h i =
      kOp (Matrix.rowCirculant v₁) h i * lOp (Matrix.rowCirculant v₀) α j :=
  lOp_mul_kOp_comm (Matrix.rowCirculant_mul_comm v₁ v₀) h α j i

end GridOps
end KroneckerAnd3DOps
end Papers.arxiv_2503_19379
