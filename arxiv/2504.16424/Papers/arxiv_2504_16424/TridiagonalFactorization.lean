module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Tridiagonal and Block-Tridiagonal UFL Factorizations and Resolvents

Finite and infinite-dimensional UFL factorizations, explicit triangular inverses, resolvent and
top-left Green's-function identities, continued-fraction termination, and Graffi--Grecchi block
secular equations from Miloslav Znojil, *Complex tridiagonal quantum Hamiltonians and matrix
continued fractions*, `arXiv:2504.16424`.

## Main declarations

* `tridiagMat`, `exists_tridiagMat_iff`, `upperStepProd`, `lowerStepProd`
* `scalarCFSeq`, `scalarSchurDiag`, `scalarUpperFactor`, `scalarLowerFactor`, `scalarUpperInv`,
  `scalarLowerInv`, `tridiagMat_sub_smul_eq_ufl`, `tridiagMat_sub_smul_eq_ufl_inv`,
  `tridiagMat_sub_smul_inv_eq`, `tridiagMat_sub_smul_inv_zero_zero`, `scalarCFSeq_eq_of_termination`
* `blockCFSeq`, `blockSchurDiag`, `blockUpperFactor`, `blockLowerFactor`, `blockUpperInv`,
  `blockLowerInv`, `block_tridiagMat_eq_ufl`, `comp_block_tridiagMat_eq_ufl`,
  `comp_block_tridiagMat_inv_eq`, `comp_block_tridiagMat_inv_zero_block`,
  `blockCFSeq_eq_of_termination`, `det_comp_block_tridiagMat_eq_prod`,
  `det_comp_block_tridiagMat_eq_zero_iff`
* `infTridiagCLM`, `infUpperCLM`, `infDiagCLM`, `infLowerCLM`, `infUpperCLE`, `infDiagCLE`,
  `infLowerCLE`, `infTridiagCLM_sub_smul_eq_ufl`, `exists_infTridiagCLM_resolvent_equiv`

## Source correspondence

* `\label{ufinkit}`: `tridiagMat`, `exists_tridiagMat_iff`, `infTridiagCLM`.
* `\label{finkit}`, `\label{lowkit}`: `scalarCFSeq`, `scalarSchurDiag`,
  `scalarUpperFactor`, `scalarLowerFactor`, `tridiagMat_sub_smul_eq_ufl`,
  `tridiagMat_sub_smul_eq_ufl_inv`, `infTridiagCLM_sub_smul_eq_ufl`.
* `\label{[9h]}`, `\label{kuskusi}`: `upperStepProd`, `lowerStepProd`, `scalarUpperInv`,
  `scalarLowerInv`, `tridiagMat_sub_smul_inv_eq`, `tridiagMat_sub_smul_inv_zero_zero`,
  `scalarCFSeq_eq_of_termination`, `exists_infTridiagCLM_resolvent_equiv`.
* `\label{matrix}`, `\label{macf}`: `blockCFSeq`, `blockSchurDiag`,
  `blockUpperFactor`, `blockLowerFactor`, `blockUpperInv`, `blockLowerInv`,
  `block_tridiagMat_eq_ufl`, `comp_block_tridiagMat_eq_ufl`, `comp_block_tridiagMat_inv_eq`,
  `comp_block_tridiagMat_inv_zero_block`, `blockCFSeq_eq_of_termination`.
* `\label{effeq}`: `det_comp_block_tridiagMat_eq_prod`,
  `det_comp_block_tridiagMat_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ENNReal

namespace Papers.arxiv_2504_16424

section TridiagMat
variable {R : Type*} [Zero R]

/-- Finite `N × N` tridiagonal matrix (`0`-indexed) with main diagonal `a`, superdiagonal `b`
at `(i, i + 1)`, subdiagonal `c` at `(j + 1, j)`, and `0` elsewhere. -/
def tridiagMat (N : ℕ) (a b c : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j : Fin N ↦ if (i : ℕ) = (j : ℕ) then a i else if (i : ℕ) + 1 = (j : ℕ) then b i
    else if (j : ℕ) + 1 = (i : ℕ) then c j else 0
theorem tridiagMat_def (N : ℕ) (a b c : ℕ → R) : tridiagMat N a b c = of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then a i else if (i : ℕ) + 1 = (j : ℕ) then b i
    else if (j : ℕ) + 1 = (i : ℕ) then c j else 0 := by rfl
theorem tridiagMat_apply (N : ℕ) (a b c : ℕ → R) (i j : Fin N) : tridiagMat N a b c i j =
    if (i : ℕ) = (j : ℕ) then a i else if (i : ℕ) + 1 = (j : ℕ) then b i
    else if (j : ℕ) + 1 = (i : ℕ) then c j else 0 := by rfl
@[simp, grind =] theorem tridiagMat_apply_diag (N : ℕ) (a b c : ℕ → R) (i : Fin N) :
    tridiagMat N a b c i i = a i := by simp [tridiagMat_apply]
@[simp, grind =] theorem tridiagMat_apply_superdiag {N : ℕ} (a b c : ℕ → R) {i j : Fin N}
    (h : (i : ℕ) + 1 = (j : ℕ)) : tridiagMat N a b c i j = b i := by
  rw [tridiagMat_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem tridiagMat_apply_subdiag {N : ℕ} (a b c : ℕ → R) {i j : Fin N}
    (h : (j : ℕ) + 1 = (i : ℕ)) : tridiagMat N a b c i j = c j := by
  rw [tridiagMat_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem tridiagMat_apply_zero_of_lt_left {N : ℕ} (a b c : ℕ → R) {i j : Fin N}
    (h : (i : ℕ) + 1 < (j : ℕ)) : tridiagMat N a b c i j = 0 := by
  rw [tridiagMat_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem tridiagMat_apply_zero_of_lt_right {N : ℕ} (a b c : ℕ → R) {i j : Fin N}
    (h : (j : ℕ) + 1 < (i : ℕ)) : tridiagMat N a b c i j = 0 := by
  rw [tridiagMat_apply]; split_ifs <;> first | rfl | omega

/-- An `N × N` matrix vanishes outside the main, super-, and subdiagonals if and only if it is
of the form `tridiagMat N a b c` for some sequences `a`, `b`, `c`. -/
theorem exists_tridiagMat_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) R) :
    (∀ i j : Fin N, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → M i j = 0) ↔
      ∃ a b c : ℕ → R, M = tridiagMat N a b c := by
  refine ⟨fun h ↦ ⟨fun k ↦ if hk : k < N then M ⟨k, hk⟩ ⟨k, hk⟩ else 0,
      fun k ↦ if hk : k + 1 < N then M ⟨k, by omega⟩ ⟨k + 1, hk⟩ else 0,
      fun k ↦ if hk : k + 1 < N then M ⟨k + 1, hk⟩ ⟨k, by omega⟩ else 0, ?_⟩, ?_⟩
  · ext i j; rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h1 | h1
      · have h1' : (i : ℕ) + 1 = (j : ℕ) := h1; have hlt : (i : ℕ) + 1 < N := by omega
        rw [tridiagMat_apply_superdiag _ _ _ h1']; simp only [hlt, ↓reduceDIte]
        exact congrArg (M i) (Fin.ext h1'.symm)
      · rw [h i j (Or.inl h1), tridiagMat_apply_zero_of_lt_left _ _ _ h1]
    · obtain rfl : i = j := Fin.ext hij; simp [i.isLt]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h1 | h1
      · have h1' : (j : ℕ) + 1 = (i : ℕ) := h1; have hlt : (j : ℕ) + 1 < N := by omega
        rw [tridiagMat_apply_subdiag _ _ _ h1']; simp only [hlt, ↓reduceDIte]
        exact congrArg (fun r ↦ M r j) (Fin.ext h1'.symm)
      · rw [h i j (Or.inr h1), tridiagMat_apply_zero_of_lt_right _ _ _ h1]
  · rintro ⟨a, b, c, rfl⟩ i j (h | h)
    · exact tridiagMat_apply_zero_of_lt_left a b c h
    · exact tridiagMat_apply_zero_of_lt_right a b c h
end TridiagMat

section OrderedProducts
variable {R : Type*}

/-- Left-to-right ordered product `u i * u (i + 1) * ... * u (i + d - 1)` of length `d`. -/
def upperStepProd [One R] [Mul R] (u : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1 | d + 1 => upperStepProd u i d * u (i + d)
theorem upperStepProd_def [One R] [Mul R] (u : ℕ → R) (i d : ℕ) :
    upperStepProd u i d = match d with | 0 => 1 | d + 1 => upperStepProd u i d * u (i + d) := by
  cases d <;> rfl
@[simp, grind =] theorem upperStepProd_zero [One R] [Mul R] (u : ℕ → R) (i : ℕ) :
    upperStepProd u i 0 = 1 := by rfl
@[simp, grind =] theorem upperStepProd_succ [One R] [Mul R] (u : ℕ → R) (i d : ℕ) :
    upperStepProd u i (d + 1) = upperStepProd u i d * u (i + d) := by rfl
/-- Factoring the first factor on the left of `upperStepProd` in a monoid. -/
theorem upperStepProd_succ_left [Monoid R] (u : ℕ → R) (i d : ℕ) :
    u i * upperStepProd u (i + 1) d = upperStepProd u i (d + 1) := by
  induction d with
  | zero => simp [upperStepProd]
  | succ d ih =>
    rw [upperStepProd_succ, ← mul_assoc, ih, show i + 1 + d = i + (d + 1) by omega]; rfl
/-- Right-to-left ordered product `v (j + d - 1) * ... * v (j + 1) * v j` of length `d`. -/
def lowerStepProd [One R] [Mul R] (v : ℕ → R) (j : ℕ) : ℕ → R
  | 0 => 1 | d + 1 => v (j + d) * lowerStepProd v j d
theorem lowerStepProd_def [One R] [Mul R] (v : ℕ → R) (j d : ℕ) :
    lowerStepProd v j d = match d with | 0 => 1 | d + 1 => v (j + d) * lowerStepProd v j d := by
  cases d <;> rfl
@[simp, grind =] theorem lowerStepProd_zero [One R] [Mul R] (v : ℕ → R) (j : ℕ) :
    lowerStepProd v j 0 = 1 := by rfl
@[simp, grind =] theorem lowerStepProd_succ [One R] [Mul R] (v : ℕ → R) (j d : ℕ) :
    lowerStepProd v j (d + 1) = v (j + d) * lowerStepProd v j d := by rfl
/-- Factoring the rightmost factor of `lowerStepProd` in a monoid. -/
theorem lowerStepProd_succ_right [Monoid R] (v : ℕ → R) (j d : ℕ) :
    lowerStepProd v (j + 1) d * v j = lowerStepProd v j (d + 1) := by
  induction d with
  | zero => simp [lowerStepProd]
  | succ d ih =>
    rw [lowerStepProd_succ, mul_assoc, ih, show j + 1 + d = j + (d + 1) by omega]; rfl
end OrderedProducts

section BidiagRingEngine
variable {R : Type*} [Ring R]

private def unitUpperBidiag (N : ℕ) (u : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) + 1 = (j : ℕ) then u i else 0
private def unitLowerBidiag (N : ℕ) (l : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if (j : ℕ) + 1 = (i : ℕ) then l j else 0
private def unitUpperBidiagInv (N : ℕ) (u : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then upperStepProd (fun k ↦ -u k) i ((j : ℕ) - (i : ℕ)) else 0
private def unitLowerBidiagInv (N : ℕ) (l : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j ↦ if (j : ℕ) ≤ (i : ℕ) then lowerStepProd (fun k ↦ -l k) j ((i : ℕ) - (j : ℕ)) else 0

private lemma one_sub_mul_geom {A : Type*} [Ring A] (x : A) (n : ℕ) :
    (1 - x) * (∑ d ∈ Finset.range n, x ^ d) = 1 - x ^ n ∧
      (∑ d ∈ Finset.range n, x ^ d) * (1 - x) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, sub_mul, mul_sub, one_mul, mul_one,
      ← pow_succ', ← pow_succ, sub_add_sub_cancel]; exact ⟨rfl, rfl⟩
private def superShift (N : ℕ) (w : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then w i else 0
private lemma superShift_pow_apply (N : ℕ) (w : ℕ → R) (d : ℕ) (i j : Fin N) :
    (superShift N w ^ d) i j = if (i : ℕ) + d = (j : ℕ) then upperStepProd w i d else 0 := by
  induction d generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]; by_cases h : (i : ℕ) + (d + 1) = (j : ℕ)
    · have hlt : (i : ℕ) + d < N := by have := j.isLt; omega
      rw [Finset.sum_eq_single ⟨(i : ℕ) + d, hlt⟩]
      · rw [ih]; simp [superShift, h, show (i : ℕ) + d + 1 = (j : ℕ) by omega]
      · intro k _ hk; simp [ih, show (i : ℕ) + d ≠ (k : ℕ) from fun e ↦ hk (Fin.ext e.symm)]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (i : ℕ) + d = (k : ℕ)
      · rw [superShift]; simp [show (k : ℕ) + 1 ≠ (j : ℕ) by omega]
      · simp [ih, hk]
private lemma unitUpperBidiag_inv_pair (N : ℕ) (u : ℕ → R) :
    unitUpperBidiag N u * unitUpperBidiagInv N u = 1 ∧
      unitUpperBidiagInv N u * unitUpperBidiag N u = 1 := by
  let S := superShift N (fun k ↦ -u k)
  have hU : unitUpperBidiag N u = 1 - S := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [unitUpperBidiag, S, superShift]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun e ↦ hij (Fin.ext e)
      by_cases h1 : (i : ℕ) + 1 = (j : ℕ) <;>
        simp [unitUpperBidiag, S, superShift, Matrix.one_apply_ne hij, hne, h1]
  have hInv : unitUpperBidiagInv N u = ∑ d ∈ Finset.range N, S ^ d := by
    ext i j; rw [Matrix.sum_apply]; simp_rw [S, superShift_pow_apply]; dsimp [unitUpperBidiagInv]
    split_ifs with hle
    · rw [Finset.sum_eq_single ((j : ℕ) - (i : ℕ))]
      · simp [Nat.add_sub_of_le hle]
      · intro d _ hd; simp [show (i : ℕ) + d ≠ (j : ℕ) by omega]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by have := j.isLt; omega)))
    · refine (Finset.sum_eq_zero fun d _ ↦ ?_).symm; simp [show (i : ℕ) + d ≠ (j : ℕ) by omega]
  have hSN : S ^ N = 0 := by
    ext i j; rw [superShift_pow_apply, Matrix.zero_apply]
    simp [show (i : ℕ) + N ≠ (j : ℕ) by have := j.isLt; omega]
  rw [hU, hInv]; simpa [hSN] using one_sub_mul_geom S N
private def opTranspose {α : Type*} {N : ℕ} (M : Matrix (Fin N) (Fin N) α) :
    Matrix (Fin N) (Fin N) αᵐᵒᵖ := of fun i j ↦ MulOpposite.op (M j i)
private lemma op_lowerStepProd (v : ℕ → R) (j d : ℕ) :
    MulOpposite.op (lowerStepProd v j d) = upperStepProd (fun k ↦ MulOpposite.op (v k)) j d := by
  induction d with | zero => rfl | succ d ih => simp [lowerStepProd, upperStepProd, ih]
private lemma unitLowerBidiag_inv_pair (N : ℕ) (l : ℕ → R) :
    unitLowerBidiag N l * unitLowerBidiagInv N l = 1 ∧
      unitLowerBidiagInv N l * unitLowerBidiag N l = 1 := by
  have hinj : ∀ {A B : Matrix (Fin N) (Fin N) R}, opTranspose A = opTranspose B → A = B :=
    fun h ↦ by ext i j; exact MulOpposite.op_injective (congrFun (congrFun h j) i)
  have hm : ∀ A B : Matrix (Fin N) (Fin N) R, opTranspose (A * B) = opTranspose B * opTranspose A :=
    fun A B ↦ by ext i j; simp [opTranspose, Matrix.mul_apply]
  have hL : opTranspose (unitLowerBidiag N l) =
      unitUpperBidiag N (fun k ↦ MulOpposite.op (l k)) := by
    ext i j; dsimp [opTranspose, unitLowerBidiag, unitUpperBidiag]
    split_ifs <;> first | rfl | omega
  have hLI : opTranspose (unitLowerBidiagInv N l) =
      unitUpperBidiagInv N (fun k ↦ MulOpposite.op (l k)) := by
    ext i j; dsimp [opTranspose, unitLowerBidiagInv, unitUpperBidiagInv]
    split_ifs <;> simp [op_lowerStepProd]
  have h1 : opTranspose (1 : Matrix (Fin N) (Fin N) R) = 1 := by
    ext i j; by_cases h : i = j <;> simp [opTranspose, Matrix.one_apply, h, eq_comm]
  have hp := unitUpperBidiag_inv_pair N (fun k ↦ MulOpposite.op (l k))
  exact ⟨hinj (by rw [hm, h1, hL, hLI]; exact hp.2), hinj (by rw [hm, h1, hL, hLI]; exact hp.1)⟩
private lemma mul_unitLowerBidiag_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (l : ℕ → R)
    (i j : Fin N) : (M * unitLowerBidiag N l) i j =
      M i j + if h : (j : ℕ) + 1 < N then M i ⟨(j : ℕ) + 1, h⟩ * l j else 0 := by
  have hdecomp : unitLowerBidiag N l =
      1 + of fun r s : Fin N ↦ if (s : ℕ) + 1 = (r : ℕ) then l s else 0 := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp [unitLowerBidiag]
    · simp [unitLowerBidiag, Matrix.one_apply_ne hrs,
        show (r : ℕ) ≠ (s : ℕ) from fun e ↦ hrs (Fin.ext e)]
  rw [hdecomp, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]; congr 1
  by_cases h : (j : ℕ) + 1 < N
  · simp only [h, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩]
    · simp
    · intro k _ hk; simp [show (j : ℕ) + 1 ≠ (k : ℕ) from fun e ↦ hk (Fin.ext e.symm)]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · simp only [h, ↓reduceDIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show (j : ℕ) + 1 ≠ (k : ℕ) by have := k.isLt; omega]
private lemma tridiagMat_eq_ufl_of_ring {N : ℕ} (a' b c f d : ℕ → R) (hfN : f N = 0)
    (hd : ∀ k, k < N → d k = a' k - b k * f (k + 1) * c k)
    (hinv : ∀ k, 1 ≤ k → k < N → d k * f k = 1 ∧ f k * d k = 1) :
    tridiagMat N a' b c =
      unitUpperBidiag N (fun k ↦ b k * f (k + 1)) * diagonal (fun i : Fin N ↦ d i) *
      unitLowerBidiag N (fun k ↦ f (k + 1) * c k) := by
  have hud : ∀ i k : Fin N,
      (unitUpperBidiag N (fun m ↦ b m * f (m + 1)) * diagonal (fun m : Fin N ↦ d m)) i k =
        if (i : ℕ) = (k : ℕ) then d i else if (i : ℕ) + 1 = (k : ℕ) then b i else 0 := by
    intro i k; rw [mul_diagonal]; by_cases hik : (i : ℕ) = (k : ℕ)
    · obtain rfl : i = k := Fin.ext hik; simp [unitUpperBidiag]
    · by_cases hik1 : (i : ℕ) + 1 = (k : ℕ)
      · simp [unitUpperBidiag, hik, hik1, mul_assoc, (hinv k (by omega) k.isLt).2]
      · simp [unitUpperBidiag, hik, hik1]
  ext i j; rw [mul_unitLowerBidiag_apply, hud]
  by_cases h0 : (i : ℕ) = (j : ℕ)
  · obtain rfl : i = j := Fin.ext h0; rw [tridiagMat_apply_diag]
    by_cases hi1 : (i : ℕ) + 1 < N
    · simp only [hi1, ↓reduceDIte, hud, ↓reduceIte, show (i : ℕ) ≠ (i : ℕ) + 1 by omega,
        hd i i.isLt, ← mul_assoc (b i), sub_add_cancel]
    · rw [dite_eq_right_of_eq_false (eq_false hi1), add_zero]
      simp [hd i i.isLt, show (i : ℕ) + 1 = N by omega, hfN]
  · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
    · have hj1 : (j : ℕ) + 1 < N := h2 ▸ i.isLt
      have hdf : d ((j : ℕ) + 1) * f ((j : ℕ) + 1) = 1 := h2 ▸ (hinv i (by omega) i.isLt).1
      rw [tridiagMat_apply_subdiag _ _ _ h2]
      simp only [hj1, ↓reduceDIte, hud, h2.symm, show (j : ℕ) + 1 ≠ (j : ℕ) by omega,
        show (j : ℕ) + 1 + 1 ≠ (j : ℕ) by omega, ↓reduceIte, zero_add, ← mul_assoc, hdf, one_mul]
    · rw [tridiagMat_apply]; simp only [h0, h2, ↓reduceIte]
      by_cases hj1 : (j : ℕ) + 1 < N
      · by_cases h1 : (i : ℕ) + 1 = (j : ℕ) <;>
          simp [hj1, hud, h0, h1, show (i : ℕ) ≠ (j : ℕ) + 1 from fun e ↦ h2 e.symm]
      · simp [hj1]
private lemma ufl_mul_resolvent_of_ring {N : ℕ} (u l f d : ℕ → R)
    (hinv : ∀ k, k < N → d k * f k = 1) :
    (unitUpperBidiag N u * diagonal (fun i : Fin N ↦ d i) * unitLowerBidiag N l) *
      (unitLowerBidiagInv N l * diagonal (fun i : Fin N ↦ f i) * unitUpperBidiagInv N u) = 1 := by
  have hdiag : diagonal (fun i : Fin N ↦ d i) * diagonal (fun i : Fin N ↦ f i) = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one with i; exact hinv i i.isLt
  calc _ = unitUpperBidiag N u * (diagonal (fun i : Fin N ↦ d i) *
          ((unitLowerBidiag N l * unitLowerBidiagInv N l) *
            diagonal (fun i : Fin N ↦ f i))) * unitUpperBidiagInv N u := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [(unitLowerBidiag_inv_pair N l).1, Matrix.one_mul, hdiag, Matrix.mul_one,
      (unitUpperBidiag_inv_pair N u).1]

private lemma resolvent_apply_zero_zero_of_ring {N : ℕ} (hN : 0 < N) (u l f : ℕ → R) :
    (unitLowerBidiagInv N l * diagonal (fun i : Fin N ↦ f i) * unitUpperBidiagInv N u)
      ⟨0, hN⟩ ⟨0, hN⟩ = f 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hN⟩]
  · rw [mul_diagonal]; dsimp [unitLowerBidiagInv, unitUpperBidiagInv]; simp
  · intro k _ hk0
    have hkpos : ¬(k : ℕ) ≤ 0 := fun h ↦ hk0 (Fin.ext (Nat.eq_zero_of_le_zero h))
    have h0 : unitUpperBidiagInv N u k ⟨0, hN⟩ = 0 := by
      rw [unitUpperBidiagInv, of_apply]; split_ifs with hc; exacts [False.elim (hkpos hc), rfl]
    rw [h0, mul_zero]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private def ringCFSeq [Inv R] (N : ℕ) (a' b c : ℕ → R) (k : ℕ) : R :=
  if k < N then (a' k - b k * ringCFSeq N a' b c (k + 1) * c k)⁻¹ else 0
termination_by N - k
private lemma ringCFSeq_lt [Inv R] {N k : ℕ} (hk : k < N) (a' b c : ℕ → R) :
    ringCFSeq N a' b c k = (a' k - b k * ringCFSeq N a' b c (k + 1) * c k)⁻¹ := by
  rw [ringCFSeq]; simp [hk]
private lemma ringCFSeq_ge [Inv R] {N k : ℕ} (hk : N ≤ k) (a' b c : ℕ → R) :
    ringCFSeq N a' b c k = 0 := by rw [ringCFSeq]; simp [not_lt_of_ge hk]
private lemma ringCFSeq_congr_of_termination [Inv R] {N k₀ : ℕ} (hk₀ : k₀ < N)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ → R} (hbc : b₁ k₀ = 0 ∨ c₁ k₀ = 0)
    (ha : ∀ j ≤ k₀, a₁ j = a₂ j) (hb : ∀ j < k₀, b₁ j = b₂ j) (hc : ∀ j < k₀, c₁ j = c₂ j)
    {k : ℕ} (hk : k ≤ k₀) : ringCFSeq N a₁ b₁ c₁ k = ringCFSeq (k₀ + 1) a₂ b₂ c₂ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hk₀ hbc ha ⊢
    rw [ringCFSeq_lt hk₀, ringCFSeq_lt (Nat.lt_succ_self k), ringCFSeq_ge (le_refl _)]
    rcases hbc with h | h <;> simp [h, ha k (le_refl k)]
  | succ d ih =>
    have hklt : k < k + (d + 1) := by omega
    have hstep : ringCFSeq N a₁ b₁ c₁ (k + 1) = ringCFSeq (k + (d + 1) + 1) a₂ b₂ c₂ (k + 1) := by
      have heq : k + (d + 1) = (k + 1) + d := by omega
      rw [heq] at hk₀ hbc ha hb hc ⊢; exact ih hk₀ hbc ha hb hc (Nat.le_add_right _ _)
    rw [ringCFSeq_lt (by omega) a₁ b₁ c₁, ringCFSeq_lt (by omega) a₂ b₂ c₂,
      ha k (Nat.le_of_lt hklt), hb k hklt, hc k hklt, hstep]
end BidiagRingEngine

section ScalarFactorization
variable {K : Type*} [Field K]

section ScalarDefsAndAPI
variable (N : ℕ) (a b c : ℕ → K) (E : K)
/-- Backward scalar continued-fraction recurrence (`0`-indexed) for `tridiagMat N a b c - E • 1`. -/
noncomputable def scalarCFSeq (k : ℕ) : K := ringCFSeq N (fun j ↦ a j - E) b c k
/-- Scalar backward Schur-complement diagonal entry `a k - E - b k * f (k + 1) * c k`. -/
noncomputable def scalarSchurDiag (k : ℕ) : K := a k - E - b k * scalarCFSeq N a b c E (k + 1) * c k
theorem scalarSchurDiag_def (k : ℕ) :
    scalarSchurDiag N a b c E k = a k - E - b k * scalarCFSeq N a b c E (k + 1) * c k := by rfl
theorem scalarCFSeq_def (k : ℕ) :
    scalarCFSeq N a b c E k = if k < N then (scalarSchurDiag N a b c E k)⁻¹ else 0 := by
  rw [scalarCFSeq, ringCFSeq, scalarSchurDiag]; rfl
/-- Unit upper bidiagonal factor `𝒰` of `tridiagMat N a b c - E • 1`. -/
noncomputable def scalarUpperFactor : Matrix (Fin N) (Fin N) K :=
  unitUpperBidiag N (fun k ↦ b k * scalarCFSeq N a b c E (k + 1))
theorem scalarUpperFactor_def : scalarUpperFactor N a b c E = of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (i : ℕ) + 1 = (j : ℕ) then b i * scalarCFSeq N a b c E ((i : ℕ) + 1) else 0 := by rfl
@[simp, grind =] theorem scalarUpperFactor_apply (i j : Fin N) :
    scalarUpperFactor N a b c E i j = if (i : ℕ) = (j : ℕ) then 1
      else if (i : ℕ) + 1 = (j : ℕ) then b i * scalarCFSeq N a b c E ((i : ℕ) + 1) else 0 := by rfl
/-- Unit lower bidiagonal factor `ℒ` of `tridiagMat N a b c - E • 1`. -/
noncomputable def scalarLowerFactor : Matrix (Fin N) (Fin N) K :=
  unitLowerBidiag N (fun k ↦ scalarCFSeq N a b c E (k + 1) * c k)
theorem scalarLowerFactor_def : scalarLowerFactor N a b c E = of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (j : ℕ) + 1 = (i : ℕ) then scalarCFSeq N a b c E ((j : ℕ) + 1) * c j else 0 := by rfl
@[simp, grind =] theorem scalarLowerFactor_apply (i j : Fin N) :
    scalarLowerFactor N a b c E i j = if (i : ℕ) = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then scalarCFSeq N a b c E ((j : ℕ) + 1) * c j else 0 := by rfl
/-- Explicit upper-triangular inverse `𝒰⁻¹` with ordered-product entries `u_{i+1} ... u_j`. -/
noncomputable def scalarUpperInv : Matrix (Fin N) (Fin N) K :=
  unitUpperBidiagInv N (fun k ↦ b k * scalarCFSeq N a b c E (k + 1))
theorem scalarUpperInv_def : scalarUpperInv N a b c E = of fun i j : Fin N ↦ if (i : ℕ) ≤ (j : ℕ)
    then upperStepProd (fun k ↦ -(b k * scalarCFSeq N a b c E (k + 1))) i ((j : ℕ) - (i : ℕ))
    else 0 := by rfl
@[simp, grind =] theorem scalarUpperInv_apply (i j : Fin N) : scalarUpperInv N a b c E i j =
    if (i : ℕ) ≤ (j : ℕ) then
      upperStepProd (fun k ↦ -(b k * scalarCFSeq N a b c E (k + 1))) i ((j : ℕ) - (i : ℕ))
    else 0 := by rfl
/-- Explicit lower-triangular inverse `ℒ⁻¹` with ordered-product entries `v_i ... v_{j+1}`. -/
noncomputable def scalarLowerInv : Matrix (Fin N) (Fin N) K :=
  unitLowerBidiagInv N (fun k ↦ scalarCFSeq N a b c E (k + 1) * c k)
theorem scalarLowerInv_def : scalarLowerInv N a b c E = of fun i j : Fin N ↦ if (j : ℕ) ≤ (i : ℕ)
    then lowerStepProd (fun k ↦ -(scalarCFSeq N a b c E (k + 1) * c k)) j ((i : ℕ) - (j : ℕ))
    else 0 := by rfl
@[simp, grind =] theorem scalarLowerInv_apply (i j : Fin N) : scalarLowerInv N a b c E i j =
    if (j : ℕ) ≤ (i : ℕ) then
      lowerStepProd (fun k ↦ -(scalarCFSeq N a b c E (k + 1) * c k)) j ((i : ℕ) - (j : ℕ))
    else 0 := by rfl
@[simp] theorem scalarUpperFactor_mul_scalarUpperInv :
    scalarUpperFactor N a b c E * scalarUpperInv N a b c E = 1 := (unitUpperBidiag_inv_pair N _).1
@[simp] theorem scalarUpperInv_mul_scalarUpperFactor :
    scalarUpperInv N a b c E * scalarUpperFactor N a b c E = 1 := (unitUpperBidiag_inv_pair N _).2
@[simp] theorem scalarLowerFactor_mul_scalarLowerInv :
    scalarLowerFactor N a b c E * scalarLowerInv N a b c E = 1 := (unitLowerBidiag_inv_pair N _).1
@[simp] theorem scalarLowerInv_mul_scalarLowerFactor :
    scalarLowerInv N a b c E * scalarLowerFactor N a b c E = 1 := (unitLowerBidiag_inv_pair N _).2
/-- Subtracting `E • 1` from `tridiagMat N a b c` shifts the main diagonal by `-E`. -/
theorem tridiagMat_sub_smul_one : tridiagMat N a b c - E • (1 : Matrix (Fin N) (Fin N) K) =
    tridiagMat N (fun k ↦ a k - E) b c := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [Matrix.one_apply_ne hij, tridiagMat_apply, hne]
end ScalarDefsAndAPI

@[simp, grind =] theorem scalarCFSeq_of_ge {N : ℕ} (a b c : ℕ → K) (E : K) {k : ℕ} (hk : N ≤ k) :
    scalarCFSeq N a b c E k = 0 := ringCFSeq_ge hk _ b c
@[simp, grind =] theorem scalarCFSeq_of_lt {N : ℕ} (a b c : ℕ → K) (E : K) {k : ℕ} (hk : k < N) :
    scalarCFSeq N a b c E k = (scalarSchurDiag N a b c E k)⁻¹ := ringCFSeq_lt hk _ b c

section ScalarTheorems
variable {N : ℕ} {a b c : ℕ → K} {E : K}
/-- Right-inverse property of `scalarCFSeq` when `scalarSchurDiag N a b c E k ≠ 0` (`k < N`). -/
theorem scalarSchurDiag_mul_scalarCFSeq {k : ℕ} (hk : k < N) (h : scalarSchurDiag N a b c E k ≠ 0) :
    scalarSchurDiag N a b c E k * scalarCFSeq N a b c E k = 1 := by
  rw [scalarCFSeq_of_lt a b c E hk, mul_inv_cancel₀ h]
/-- Left-inverse property of `scalarCFSeq` when `scalarSchurDiag N a b c E k ≠ 0` (`k < N`). -/
theorem scalarCFSeq_mul_scalarSchurDiag {k : ℕ} (hk : k < N) (h : scalarSchurDiag N a b c E k ≠ 0) :
    scalarCFSeq N a b c E k * scalarSchurDiag N a b c E k = 1 := by
  rw [scalarCFSeq_of_lt a b c E hk, inv_mul_cancel₀ h]
/-- Under `k < N`, `(scalarCFSeq N a b c E k)⁻¹ = scalarSchurDiag N a b c E k`. -/
theorem inv_scalarCFSeq (a b c : ℕ → K) (E : K) {k : ℕ} (hk : k < N) :
    (scalarCFSeq N a b c E k)⁻¹ = scalarSchurDiag N a b c E k := by
  rw [scalarCFSeq_of_lt a b c E hk, inv_inv]
/-- Exact scalar UFL factorization `H - E • 1 = 𝒰 * diag(scalarSchurDiag) * ℒ`. -/
theorem tridiagMat_sub_smul_eq_ufl (hSchur : ∀ k, 1 ≤ k → k < N → scalarSchurDiag N a b c E k ≠ 0) :
    tridiagMat N a b c - E • (1 : Matrix (Fin N) (Fin N) K) =
      scalarUpperFactor N a b c E * diagonal (fun i : Fin N ↦ scalarSchurDiag N a b c E i) *
      scalarLowerFactor N a b c E := by
  rw [tridiagMat_sub_smul_one]
  exact tridiagMat_eq_ufl_of_ring (fun k ↦ a k - E) b c
    (scalarCFSeq N a b c E) (scalarSchurDiag N a b c E)
    (scalarCFSeq_of_ge a b c E (le_refl N)) (fun _ _ ↦ rfl)
    (fun k hk1 hkN ↦ ⟨scalarSchurDiag_mul_scalarCFSeq hkN (hSchur k hk1 hkN),
      scalarCFSeq_mul_scalarSchurDiag hkN (hSchur k hk1 hkN)⟩)
/-- Exact scalar UFL factorization with middle diagonal `(scalarCFSeq N a b c E i)⁻¹`. -/
theorem tridiagMat_sub_smul_eq_ufl_inv (hSchur : ∀ k, k < N → scalarSchurDiag N a b c E k ≠ 0) :
    tridiagMat N a b c - E • (1 : Matrix (Fin N) (Fin N) K) =
      scalarUpperFactor N a b c E * diagonal (fun i : Fin N ↦ (scalarCFSeq N a b c E i)⁻¹) *
      scalarLowerFactor N a b c E := by
  rw [tridiagMat_sub_smul_eq_ufl (fun k _ hkN ↦ hSchur k hkN)]; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq, diagonal_apply_eq, inv_scalarCFSeq a b c E i.2]
  · simp [diagonal_apply_ne _ hij]
/-- Exact scalar resolvent factorization `(H - E • 1)⁻¹ = ℒ⁻¹ * diag(scalarCFSeq) * 𝒰⁻¹`. -/
theorem tridiagMat_sub_smul_inv_eq (hSchur : ∀ k, k < N → scalarSchurDiag N a b c E k ≠ 0) :
    (tridiagMat N a b c - E • (1 : Matrix (Fin N) (Fin N) K))⁻¹ =
      scalarLowerInv N a b c E * diagonal (fun i : Fin N ↦ scalarCFSeq N a b c E i) *
      scalarUpperInv N a b c E := by
  refine inv_eq_right_inv ?_; rw [tridiagMat_sub_smul_eq_ufl (fun k _ hkN ↦ hSchur k hkN)]
  exact ufl_mul_resolvent_of_ring _ _ _ _ fun k hkN ↦
    scalarSchurDiag_mul_scalarCFSeq hkN (hSchur k hkN)
/-- Top-left `(0, 0)` Green's-function identity `((H - E • 1)⁻¹) 0 0 = scalarCFSeq N a b c E 0`. -/
theorem tridiagMat_sub_smul_inv_zero_zero (hN : 0 < N)
    (hSchur : ∀ k, k < N → scalarSchurDiag N a b c E k ≠ 0) :
    ((tridiagMat N a b c - E • (1 : Matrix (Fin N) (Fin N) K))⁻¹) ⟨0, hN⟩ ⟨0, hN⟩ =
      scalarCFSeq N a b c E 0 := by
  rw [tridiagMat_sub_smul_inv_eq hSchur]; exact resolvent_apply_zero_zero_of_ring hN _ _ _
/-- Continued-fraction termination and prefix invariance beyond `k₀` when `b k₀ = 0 ∨ c k₀ = 0`. -/
theorem scalarCFSeq_congr_of_termination {k₀ : ℕ} (hk₀ : k₀ < N) {a' b' c' : ℕ → K}
    (hbc : b k₀ = 0 ∨ c k₀ = 0) (ha : ∀ j ≤ k₀, a j = a' j) (hb : ∀ j < k₀, b j = b' j)
    (hc : ∀ j < k₀, c j = c' j) {k : ℕ} (hk : k ≤ k₀) :
    scalarCFSeq N a b c E k = scalarCFSeq (k₀ + 1) a' b' c' E k :=
  ringCFSeq_congr_of_termination hk₀ hbc (fun j hj ↦ by rw [ha j hj]) hb hc hk
/-- Continued-fraction termination: if `k₀ < N` and `b k₀ = 0 ∨ c k₀ = 0`, then for all `k ≤ k₀`,
`scalarCFSeq N a b c E k = scalarCFSeq (k₀ + 1) a b c E k`. -/
theorem scalarCFSeq_eq_of_termination {k₀ : ℕ} (hk₀ : k₀ < N) (hbc : b k₀ = 0 ∨ c k₀ = 0)
    {k : ℕ} (hk : k ≤ k₀) : scalarCFSeq N a b c E k = scalarCFSeq (k₀ + 1) a b c E k :=
  scalarCFSeq_congr_of_termination hk₀ hbc (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk
end ScalarTheorems
end ScalarFactorization

section BlockFactorization
variable {𝕜 : Type*} [Field 𝕜] {m : ℕ}

section BlockDefsAndAPI
variable (N : ℕ) (A B C : ℕ → Matrix (Fin m) (Fin m) 𝕜) (z : 𝕜)
/-- Backward `m × m` matrix continued-fraction recurrence (`0`-indexed) for `A, B, C, z`. -/
noncomputable def blockCFSeq (k : ℕ) : Matrix (Fin m) (Fin m) 𝕜 :=
  ringCFSeq N (fun j ↦ A j - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C k
/-- Block backward Schur-complement diagonal `A k - z • 1 - B k * F (k + 1) * C k`. -/
noncomputable def blockSchurDiag (k : ℕ) : Matrix (Fin m) (Fin m) 𝕜 :=
  A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜) - B k * blockCFSeq N A B C z (k + 1) * C k
theorem blockSchurDiag_def (k : ℕ) : blockSchurDiag N A B C z k =
    A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜) - B k * blockCFSeq N A B C z (k + 1) * C k := by rfl
theorem blockCFSeq_def (k : ℕ) :
    blockCFSeq N A B C z k = if k < N then (blockSchurDiag N A B C z k)⁻¹ else 0 := by
  rw [blockCFSeq, ringCFSeq, blockSchurDiag]; rfl
/-- Unit upper block-bidiagonal factor `𝒰` with superdiagonal blocks `B i * F (i + 1)`. -/
noncomputable def blockUpperFactor : Matrix (Fin N) (Fin N) (Matrix (Fin m) (Fin m) 𝕜) :=
  unitUpperBidiag N (fun k ↦ B k * blockCFSeq N A B C z (k + 1))
theorem blockUpperFactor_def : blockUpperFactor N A B C z = of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (i : ℕ) + 1 = (j : ℕ) then B i * blockCFSeq N A B C z ((i : ℕ) + 1) else 0 := by rfl
@[simp, grind =] theorem blockUpperFactor_apply (i j : Fin N) :
    blockUpperFactor N A B C z i j = if (i : ℕ) = (j : ℕ) then 1
      else if (i : ℕ) + 1 = (j : ℕ) then B i * blockCFSeq N A B C z ((i : ℕ) + 1) else 0 := by rfl
/-- Unit lower block-bidiagonal factor `ℒ` with subdiagonal blocks `F (j + 1) * C j`. -/
noncomputable def blockLowerFactor : Matrix (Fin N) (Fin N) (Matrix (Fin m) (Fin m) 𝕜) :=
  unitLowerBidiag N (fun k ↦ blockCFSeq N A B C z (k + 1) * C k)
theorem blockLowerFactor_def : blockLowerFactor N A B C z = of fun i j : Fin N ↦
    if (i : ℕ) = (j : ℕ) then 1
    else if (j : ℕ) + 1 = (i : ℕ) then blockCFSeq N A B C z ((j : ℕ) + 1) * C j else 0 := by rfl
@[simp, grind =] theorem blockLowerFactor_apply (i j : Fin N) :
    blockLowerFactor N A B C z i j = if (i : ℕ) = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then blockCFSeq N A B C z ((j : ℕ) + 1) * C j else 0 := by rfl
/-- Explicit block upper-triangular inverse `𝒰⁻¹` with ordered-product blocks. -/
noncomputable def blockUpperInv : Matrix (Fin N) (Fin N) (Matrix (Fin m) (Fin m) 𝕜) :=
  unitUpperBidiagInv N (fun k ↦ B k * blockCFSeq N A B C z (k + 1))
theorem blockUpperInv_def : blockUpperInv N A B C z = of fun i j : Fin N ↦ if (i : ℕ) ≤ (j : ℕ)
    then upperStepProd (fun k ↦ -(B k * blockCFSeq N A B C z (k + 1))) i ((j : ℕ) - (i : ℕ))
    else 0 := by rfl
@[simp, grind =] theorem blockUpperInv_apply (i j : Fin N) : blockUpperInv N A B C z i j =
    if (i : ℕ) ≤ (j : ℕ) then
      upperStepProd (fun k ↦ -(B k * blockCFSeq N A B C z (k + 1))) i ((j : ℕ) - (i : ℕ))
    else 0 := by rfl
/-- Explicit block lower-triangular inverse `ℒ⁻¹` with ordered-product blocks. -/
noncomputable def blockLowerInv : Matrix (Fin N) (Fin N) (Matrix (Fin m) (Fin m) 𝕜) :=
  unitLowerBidiagInv N (fun k ↦ blockCFSeq N A B C z (k + 1) * C k)
theorem blockLowerInv_def : blockLowerInv N A B C z = of fun i j : Fin N ↦ if (j : ℕ) ≤ (i : ℕ)
    then lowerStepProd (fun k ↦ -(blockCFSeq N A B C z (k + 1) * C k)) j ((i : ℕ) - (j : ℕ))
    else 0 := by rfl
@[simp, grind =] theorem blockLowerInv_apply (i j : Fin N) : blockLowerInv N A B C z i j =
    if (j : ℕ) ≤ (i : ℕ) then
      lowerStepProd (fun k ↦ -(blockCFSeq N A B C z (k + 1) * C k)) j ((i : ℕ) - (j : ℕ))
    else 0 := by rfl
@[simp] theorem blockUpperFactor_mul_blockUpperInv :
    blockUpperFactor N A B C z * blockUpperInv N A B C z = 1 := (unitUpperBidiag_inv_pair N _).1
@[simp] theorem blockUpperInv_mul_blockUpperFactor :
    blockUpperInv N A B C z * blockUpperFactor N A B C z = 1 := (unitUpperBidiag_inv_pair N _).2
@[simp] theorem blockLowerFactor_mul_blockLowerInv :
    blockLowerFactor N A B C z * blockLowerInv N A B C z = 1 := (unitLowerBidiag_inv_pair N _).1
@[simp] theorem blockLowerInv_mul_blockLowerFactor :
    blockLowerInv N A B C z * blockLowerFactor N A B C z = 1 := (unitLowerBidiag_inv_pair N _).2
/-- Subtracting `z • 1` on the flattened `(Fin N × Fin m)` matrix equals subtracting `z • 1` on
each diagonal `m × m` block `A k`. -/
theorem comp_tridiagMat_sub_smul :
    (tridiagMat N A B C).comp (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 -
        z • (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) 𝕜) =
      (tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 := by
  ext ⟨i, r⟩ ⟨j, s⟩; by_cases hij : i = j
  · subst hij; by_cases hrs : r = s <;> simp [hrs]
  · have hne : (i, r) ≠ (j, s) := fun h ↦ hij (congrArg Prod.fst h)
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [Matrix.one_apply_ne hne, tridiagMat_apply, hval]
end BlockDefsAndAPI

@[simp, grind =] theorem blockCFSeq_of_ge {N : ℕ} (A B C : ℕ → Matrix (Fin m) (Fin m) 𝕜) (z : 𝕜)
    {k : ℕ} (hk : N ≤ k) : blockCFSeq N A B C z k = 0 := ringCFSeq_ge hk _ B C
@[simp, grind =] theorem blockCFSeq_of_lt {N : ℕ} (A B C : ℕ → Matrix (Fin m) (Fin m) 𝕜) (z : 𝕜)
    {k : ℕ} (hk : k < N) : blockCFSeq N A B C z k = (blockSchurDiag N A B C z k)⁻¹ :=
  ringCFSeq_lt hk _ B C

private lemma det_comp_of_blockTriangular {N : ℕ}
    {X : Matrix (Fin N) (Fin N) (Matrix (Fin m) (Fin m) 𝕜)} (hX : X.BlockTriangular id) :
    (X.comp (Fin N) (Fin N) (Fin m) (Fin m) 𝕜).det = ∏ i : Fin N, (X i i).det := by
  rw [hX.comp.det_fintype]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : { p : Fin N × Fin m // id p.1 = i } ≃ Fin m :=
    ⟨fun p ↦ p.1.2, fun r ↦ ⟨(i, r), rfl⟩, fun ⟨⟨i', _⟩, h⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩
  rw [← det_reindex_self e]; congr 1

section BlockTheorems
variable {N : ℕ} {A B C : ℕ → Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜}
/-- Right-inverse property of `blockCFSeq` when `(blockSchurDiag N A B C z k).det ≠ 0` (`k < N`). -/
theorem blockSchurDiag_mul_blockCFSeq {k : ℕ} (hk : k < N)
    (hdet : (blockSchurDiag N A B C z k).det ≠ 0) :
    blockSchurDiag N A B C z k * blockCFSeq N A B C z k = 1 := by
  rw [blockCFSeq_of_lt A B C z hk]; exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
/-- Left-inverse property of `blockCFSeq` when `(blockSchurDiag N A B C z k).det ≠ 0` (`k < N`). -/
theorem blockCFSeq_mul_blockSchurDiag {k : ℕ} (hk : k < N)
    (hdet : (blockSchurDiag N A B C z k).det ≠ 0) :
    blockCFSeq N A B C z k * blockSchurDiag N A B C z k = 1 := by
  rw [blockCFSeq_of_lt A B C z hk]; exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
/-- Nonsingular double-inverse recovery for `blockCFSeq N A B C z k`. -/
theorem inv_blockCFSeq {k : ℕ} (hk : k < N) (hdet : (blockSchurDiag N A B C z k).det ≠ 0) :
    (blockCFSeq N A B C z k)⁻¹ = blockSchurDiag N A B C z k := by
  rw [blockCFSeq_of_lt A B C z hk]; exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
/-- Exact block-matrix UFL factorization over `N × N` matrices of `m × m` blocks. -/
theorem block_tridiagMat_eq_ufl
    (hSchur : ∀ k, 1 ≤ k → k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C =
      blockUpperFactor N A B C z * diagonal (fun i : Fin N ↦ blockSchurDiag N A B C z i) *
      blockLowerFactor N A B C z :=
  tridiagMat_eq_ufl_of_ring (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C
    (blockCFSeq N A B C z) (blockSchurDiag N A B C z)
    (blockCFSeq_of_ge A B C z (le_refl N)) (fun _ _ ↦ rfl)
    (fun k hk1 hkN ↦ ⟨blockSchurDiag_mul_blockCFSeq hkN (hSchur k hk1 hkN),
      blockCFSeq_mul_blockSchurDiag hkN (hSchur k hk1 hkN)⟩)
/-- Exact block-matrix UFL factorization with middle diagonal `(blockCFSeq N A B C z i)⁻¹`. -/
theorem block_tridiagMat_eq_ufl_inv (hSchur : ∀ k, k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C =
      blockUpperFactor N A B C z * diagonal (fun i : Fin N ↦ (blockCFSeq N A B C z i)⁻¹) *
      blockLowerFactor N A B C z := by
  rw [block_tridiagMat_eq_ufl (fun k _ hkN ↦ hSchur k hkN)]; congr 2; ext i j r s
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq, diagonal_apply_eq, inv_blockCFSeq i.2 (hSchur i i.2)]
  · simp [diagonal_apply_ne _ hij]
/-- Flattened `(Fin N × Fin m) × (Fin N × Fin m)` UFL factorization via `Matrix.compRingEquiv`. -/
theorem comp_block_tridiagMat_eq_ufl
    (hSchur : ∀ k, 1 ≤ k → k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    (tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 =
      (blockUpperFactor N A B C z).comp (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 *
      (diagonal (fun i : Fin N ↦ blockSchurDiag N A B C z i)).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 *
      (blockLowerFactor N A B C z).comp (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 := by
  have h := congrArg (compRingEquiv (Fin N) (Fin m) 𝕜) (block_tridiagMat_eq_ufl hSchur)
  simpa only [map_mul, compRingEquiv_apply] using h
/-- Exact flattened block-tridiagonal resolvent identity when all Schur blocks are nonsingular. -/
theorem comp_block_tridiagMat_inv_eq (hSchur : ∀ k, k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    ((tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜)⁻¹ =
      (blockLowerInv N A B C z * diagonal (fun i : Fin N ↦ blockCFSeq N A B C z i) *
        blockUpperInv N A B C z).comp (Fin N) (Fin N) (Fin m) (Fin m) 𝕜 := by
  refine inv_eq_right_inv ?_
  have hmul : tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C *
      (blockLowerInv N A B C z * diagonal (fun i : Fin N ↦ blockCFSeq N A B C z i) *
        blockUpperInv N A B C z) = 1 := by
    rw [block_tridiagMat_eq_ufl (fun k _ hkN ↦ hSchur k hkN)]
    exact ufl_mul_resolvent_of_ring _ _ _ _ fun k hkN ↦
      blockSchurDiag_mul_blockCFSeq hkN (hSchur k hkN)
  have h := congrArg (compRingEquiv (Fin N) (Fin m) 𝕜) hmul
  rw [map_mul, map_one, compRingEquiv_apply, compRingEquiv_apply] at h; exact h
/-- Top-left `(0, 0)` `m × m` block Green's-function identity for the flattened inverse. -/
theorem comp_block_tridiagMat_inv_zero_block (hN : 0 < N)
    (hSchur : ∀ k, k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    of (fun r s : Fin m ↦
      ((tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜)⁻¹ (⟨0, hN⟩, r) (⟨0, hN⟩, s)) =
      blockCFSeq N A B C z 0 := by
  rw [comp_block_tridiagMat_inv_eq hSchur]
  have h0 : (blockLowerInv N A B C z * diagonal (fun i : Fin N ↦ blockCFSeq N A B C z i) *
      blockUpperInv N A B C z) ⟨0, hN⟩ ⟨0, hN⟩ =
      blockCFSeq N A B C z 0 := resolvent_apply_zero_zero_of_ring hN _ _ _
  ext r s; rw [of_apply, comp_apply, h0]
/-- Matrix continued-fraction termination and prefix invariance beyond `k₀`. -/
theorem blockCFSeq_congr_of_termination {k₀ : ℕ} (hk₀ : k₀ < N)
    {A' B' C' : ℕ → Matrix (Fin m) (Fin m) 𝕜} (hBC : B k₀ = 0 ∨ C k₀ = 0)
    (hA : ∀ j ≤ k₀, A j = A' j) (hB : ∀ j < k₀, B j = B' j) (hC : ∀ j < k₀, C j = C' j)
    {k : ℕ} (hk : k ≤ k₀) : blockCFSeq N A B C z k = blockCFSeq (k₀ + 1) A' B' C' z k :=
  ringCFSeq_congr_of_termination hk₀ hBC (fun j hj ↦ by rw [hA j hj]) hB hC hk
/-- Matrix continued-fraction termination when `k₀ < N` and `B k₀ = 0 ∨ C k₀ = 0`. -/
theorem blockCFSeq_eq_of_termination {k₀ : ℕ} (hk₀ : k₀ < N) (hBC : B k₀ = 0 ∨ C k₀ = 0)
    {k : ℕ} (hk : k ≤ k₀) : blockCFSeq N A B C z k = blockCFSeq (k₀ + 1) A B C z k :=
  blockCFSeq_congr_of_termination hk₀ hBC (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk
/-- Determinant product identity for the flattened block-tridiagonal matrix when trailing Schur
blocks `1 ≤ k < N` are nonsingular. -/
theorem det_comp_block_tridiagMat_eq_prod
    (hSchur : ∀ k, 1 ≤ k → k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    ((tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜).det =
      ∏ i : Fin N, (blockSchurDiag N A B C z i).det := by
  have hU_bt : (blockUpperFactor N A B C z).BlockTriangular id := fun i j hij ↦ by
    change (j : ℕ) < (i : ℕ) at hij
    have n1 : (i : ℕ) ≠ (j : ℕ) := by omega
    have n2 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [blockUpperFactor_apply, n1, n2]
  have hD_bt : (diagonal (fun i : Fin N ↦ blockSchurDiag N A B C z i)).BlockTriangular id :=
    blockTriangular_diagonal _
  have hLT_bt : ((blockLowerFactor N A B C z).transpose.map transpose).BlockTriangular id :=
    fun i j hij ↦ by
      change (j : ℕ) < (i : ℕ) at hij
      have n1 : (j : ℕ) ≠ (i : ℕ) := by omega
      have n2 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      simp [blockLowerFactor_apply, n1, n2]
  rw [comp_block_tridiagMat_eq_ufl hSchur, det_mul, det_mul, det_comp_of_blockTriangular hU_bt,
    det_comp_of_blockTriangular hD_bt,
    ← det_transpose ((blockLowerFactor N A B C z).comp _ _ _ _ _),
    transpose_comp, det_comp_of_blockTriangular hLT_bt]
  simp
/-- Graffi--Grecchi block secular equation: for `0 < N` and nonsingular trailing Schur blocks
`1 ≤ k < N`, the flattened pencil is singular iff `(blockSchurDiag N A B C z 0).det = 0`. -/
theorem det_comp_block_tridiagMat_eq_zero_iff (hN : 0 < N)
    (hSchur : ∀ k, 1 ≤ k → k < N → (blockSchurDiag N A B C z k).det ≠ 0) :
    ((tridiagMat N (fun k ↦ A k - z • (1 : Matrix (Fin m) (Fin m) 𝕜)) B C).comp
        (Fin N) (Fin N) (Fin m) (Fin m) 𝕜).det = 0 ↔
      (blockSchurDiag N A B C z 0).det = 0 := by
  rw [det_comp_block_tridiagMat_eq_prod hSchur, Finset.prod_eq_zero_iff]
  refine ⟨?_, fun h0 ↦ ⟨⟨0, hN⟩, Finset.mem_univ _, h0⟩⟩
  rintro ⟨i, -, hi⟩; rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rwa [hi0] at hi
  · exact False.elim (hSchur i hipos i.isLt hi)
end BlockTheorems
end BlockFactorization

section InfiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma sum_range_opNorm_rpow_le (G : ℕ → E →L[ℂ] E) (M : ℝ) (hG : ∀ k, ‖G k‖ ≤ M)
    (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖G k (f k)‖ ^ (2 : ℝ≥0∞).toReal ≤
      (max M 0) ^ (2 : ℝ≥0∞).toReal * ∑ k ∈ Finset.range n, ‖f k‖ ^ (2 : ℝ≥0∞).toReal := by
  calc ∑ k ∈ Finset.range n, ‖G k (f k)‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ k ∈ Finset.range n, (max M 0 * ‖f k‖) ^ (2 : ℝ≥0∞).toReal := by
        gcongr with k; exact (G k).le_opNorm (f k) |>.trans
          (mul_le_mul_of_nonneg_right ((hG k).trans (le_max_left M 0)) (norm_nonneg _))
    _ = (max M 0) ^ (2 : ℝ≥0∞).toReal * ∑ k ∈ Finset.range n, ‖f k‖ ^ (2 : ℝ≥0∞).toReal := by
        simp_rw [Real.mul_rpow (le_max_right M 0) (norm_nonneg _), ← Finset.mul_sum]

private noncomputable def mkLpSeqCLM (T : (ℕ → E) → ℕ → E)
    (hadd : ∀ (x y : ℕ → E) (k : ℕ), T (x + y) k = T x k + T y k)
    (hsmul : ∀ (c : ℂ) (x : ℕ → E) (k : ℕ), T (c • x) k = c • T x k) (M : ℝ)
    (hrange : ∀ (ψ : lp (fun _ : ℕ ↦ E) 2) (n : ℕ),
      ∑ k ∈ Finset.range n, ‖T ψ k‖ ^ (2 : ℝ≥0∞).toReal ≤ (max M 0 * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal) :
    lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  have hall : ∀ (ψ : lp (fun _ : ℕ ↦ E) 2) (s : Finset ℕ),
      ∑ k ∈ s, ‖T ψ k‖ ^ (2 : ℝ≥0∞).toReal ≤ (max M 0 * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal := fun ψ s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)))
      fun _ _ _ ↦ by positivity).trans (hrange ψ (s.sup id + 1))
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨T ψ, memℓp_gen' (hall ψ)⟩
      map_add' := fun ψ φ ↦ by ext k; exact hadd ψ φ k
      map_smul' := fun c ψ ↦ by ext k; exact hsmul c ψ k }
    (max M 0) fun ψ ↦ lp.norm_le_of_forall_sum_le (by simp) (by positivity) (hall ψ)
private noncomputable def diagSeqCLM (G : ℕ → E →L[ℂ] E) (M : ℝ) (hG : ∀ k, ‖G k‖ ≤ M) :
    lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  mkLpSeqCLM (fun ψ k ↦ G k (ψ k)) (fun x y k ↦ map_add (G k) (x k) (y k))
    (fun c x k ↦ map_smul (G k) c (x k)) M fun ψ n ↦ by
      rw [Real.mul_rpow (le_max_right M 0) (norm_nonneg _)]
      exact (sum_range_opNorm_rpow_le G M hG ψ n).trans <|
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow (by simp) ψ _) (by positivity)
private noncomputable def superdiagSeqCLM (W : ℕ → E →L[ℂ] E) (M : ℝ) (hW : ∀ k, ‖W k‖ ≤ M) :
    lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  mkLpSeqCLM (fun ψ k ↦ W k (ψ (k + 1))) (fun x y k ↦ map_add (W k) (x (k + 1)) (y (k + 1)))
    (fun c x k ↦ map_smul (W k) c (x (k + 1))) M fun ψ n ↦ by
      have h1 := lp.sum_rpow_le_norm_rpow (by simp) ψ (Finset.range (n + 1))
      rw [Finset.sum_range_succ'] at h1; have h0 : 0 ≤ ‖ψ 0‖ ^ (2 : ℝ≥0∞).toReal := by positivity
      rw [Real.mul_rpow (le_max_right M 0) (norm_nonneg _)]
      exact (sum_range_opNorm_rpow_le W M hW (fun k ↦ ψ (k + 1)) n).trans <|
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
private def subdiagSeqFun (V : ℕ → E →L[ℂ] E) (ψ : ℕ → E) : ℕ → E
  | 0 => 0 | k + 1 => V k (ψ k)
private noncomputable def subdiagSeqCLM (V : ℕ → E →L[ℂ] E) (M : ℝ) (hV : ∀ k, ‖V k‖ ≤ M) :
    lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  mkLpSeqCLM (subdiagSeqFun V)
    (fun x y k ↦ by cases k with | zero => simp [subdiagSeqFun] | succ k => exact map_add _ _ _)
    (fun c x k ↦ by cases k with | zero => simp [subdiagSeqFun] | succ k => exact map_smul _ _ _)
    M fun ψ n ↦ by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
      cases n with
      | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
      | succ n =>
        rw [Finset.sum_range_succ', subdiagSeqFun, norm_zero, Real.zero_rpow hp.ne', add_zero,
          Real.mul_rpow (le_max_right M 0) (norm_nonneg _)]
        exact (sum_range_opNorm_rpow_le V M hV ψ n).trans <|
          mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp ψ _) (by positivity)
section InfTridiagAPI
variable (A B C : ℕ → E →L[ℂ] E) (hbdd : ∃ M : ℝ, ∀ k, ‖A k‖ ≤ M ∧ ‖B k‖ ≤ M ∧ ‖C k‖ ≤ M)
/-- Bounded infinite block-tridiagonal operator on `lp (fun _ : ℕ ↦ E) 2`. -/
noncomputable def infTridiagCLM : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  subdiagSeqCLM C hbdd.choose (fun k ↦ (hbdd.choose_spec k).2.2) +
  diagSeqCLM A hbdd.choose (fun k ↦ (hbdd.choose_spec k).1) +
  superdiagSeqCLM B hbdd.choose (fun k ↦ (hbdd.choose_spec k).2.1)
theorem infTridiagCLM_def (ψ : lp (fun _ : ℕ ↦ E) 2) : (infTridiagCLM A B C hbdd ψ : ℕ → E) =
    fun k ↦ (match k with | 0 => 0 | n + 1 => C n (ψ n)) + A k (ψ k) + B k (ψ (k + 1)) := by
  ext k; cases k <;> rfl
@[simp, grind =] theorem infTridiagCLM_apply_zero (ψ : lp (fun _ : ℕ ↦ E) 2) :
    infTridiagCLM A B C hbdd ψ 0 = A 0 (ψ 0) + B 0 (ψ 1) := by
  change (0 : E) + A 0 (ψ 0) + B 0 (ψ 1) = _; rw [zero_add]
@[simp, grind =] theorem infTridiagCLM_apply_succ (ψ : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) :
    infTridiagCLM A B C hbdd ψ (k + 1) =
      C k (ψ k) + A (k + 1) (ψ (k + 1)) + B (k + 1) (ψ (k + 2)) := by rfl
end InfTridiagAPI
section InfUpperAPI
variable (B F : ℕ → E →L[ℂ] E) (hbdd : ∃ M : ℝ, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ M)
/-- Bounded unit upper bidiagonal operator `𝒰` on `lp (fun _ : ℕ ↦ E) 2`. -/
noncomputable def infUpperCLM : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ E) 2) +
    superdiagSeqCLM (fun k ↦ (B k).comp (F (k + 1))) hbdd.choose hbdd.choose_spec
theorem infUpperCLM_def (ψ : lp (fun _ : ℕ ↦ E) 2) :
    (infUpperCLM B F hbdd ψ : ℕ → E) = fun k ↦ ψ k + B k (F (k + 1) (ψ (k + 1))) := by rfl
@[simp, grind =] theorem infUpperCLM_apply (ψ : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) :
    infUpperCLM B F hbdd ψ k = ψ k + B k (F (k + 1) (ψ (k + 1))) := by rfl
end InfUpperAPI
section InfDiagAPI
variable (D : ℕ → E →L[ℂ] E) (hbdd : ∃ M : ℝ, ∀ k, ‖D k‖ ≤ M)
/-- Bounded block-diagonal operator `ℱ` on `lp (fun _ : ℕ ↦ E) 2` acting coordinatewise by `D k`. -/
noncomputable def infDiagCLM : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  diagSeqCLM D hbdd.choose hbdd.choose_spec
theorem infDiagCLM_def (ψ : lp (fun _ : ℕ ↦ E) 2) :
    (infDiagCLM D hbdd ψ : ℕ → E) = fun k ↦ D k (ψ k) := by rfl
@[simp, grind =] theorem infDiagCLM_apply (ψ : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) :
    infDiagCLM D hbdd ψ k = D k (ψ k) := by rfl
end InfDiagAPI
section InfLowerAPI
variable (F C : ℕ → E →L[ℂ] E) (hbdd : ∃ M : ℝ, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ M)
/-- Bounded unit lower bidiagonal operator `ℒ` on `lp (fun _ : ℕ ↦ E) 2`. -/
noncomputable def infLowerCLM : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  subdiagSeqCLM (fun k ↦ (F (k + 1)).comp (C k)) hbdd.choose hbdd.choose_spec +
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ E) 2)
theorem infLowerCLM_def (ψ : lp (fun _ : ℕ ↦ E) 2) : (infLowerCLM F C hbdd ψ : ℕ → E) =
    fun k ↦ (match k with | 0 => 0 | n + 1 => F (n + 1) (C n (ψ n))) + ψ k := by
  ext k; cases k <;> rfl
@[simp, grind =] theorem infLowerCLM_apply_zero (ψ : lp (fun _ : ℕ ↦ E) 2) :
    infLowerCLM F C hbdd ψ 0 = ψ 0 := by change (0 : E) + ψ 0 = ψ 0; rw [zero_add]
@[simp, grind =] theorem infLowerCLM_apply_succ (ψ : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) :
    infLowerCLM F C hbdd ψ (k + 1) = F (k + 1) (C k (ψ k)) + ψ (k + 1) := by rfl
end InfLowerAPI
section InfDiagEquiv
variable (F D : ℕ → E →L[ℂ] E) (hFD_bdd : ∃ M_F : ℝ, ∀ k, ‖F k‖ ≤ M_F ∧ ‖D k‖ ≤ M_F)
  (hDF : ∀ k, (D k).comp (F k) = ContinuousLinearMap.id ℂ E)
  (hFD : ∀ k, (F k).comp (D k) = ContinuousLinearMap.id ℂ E)
/-- Coordinatewise continuous linear equivalence for `infDiagCLM` with inverse `infDiagCLM F`. -/
noncomputable def infDiagCLE : lp (fun _ : ℕ ↦ E) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (infDiagCLM D ⟨hFD_bdd.choose, fun k ↦ (hFD_bdd.choose_spec k).2⟩)
    (infDiagCLM F ⟨hFD_bdd.choose, fun k ↦ (hFD_bdd.choose_spec k).1⟩)
    (fun ψ ↦ by apply lp.ext; ext k; exact DFunLike.congr_fun (hFD k) (ψ k))
    (fun ψ ↦ by apply lp.ext; ext k; exact DFunLike.congr_fun (hDF k) (ψ k))
@[simp] theorem toContinuousLinearMap_infDiagCLE (hD_bdd : ∃ M : ℝ, ∀ k, ‖D k‖ ≤ M) :
    (infDiagCLE F D hFD_bdd hDF hFD).toContinuousLinearMap = infDiagCLM D hD_bdd := by
  ext ψ : 1; apply lp.ext; ext k; rfl
@[simp] theorem symm_apply_infDiagCLE (ψ : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) :
    (infDiagCLE F D hFD_bdd hDF hFD).symm ψ k = F k (ψ k) := by rfl
end InfDiagEquiv
/-- Exact infinite-dimensional bounded operator UFL factorization `T - z • id = 𝒰 ∘ ℱ ∘ ℒ`. -/
theorem infTridiagCLM_sub_smul_eq_ufl {A B C F D : ℕ → E →L[ℂ] E} {z : ℂ}
    (hbdd : ∃ M : ℝ, ∀ k, ‖A k‖ ≤ M ∧ ‖B k‖ ≤ M ∧ ‖C k‖ ≤ M)
    (hFD_bdd : ∃ M_F : ℝ, ∀ k, ‖F k‖ ≤ M_F ∧ ‖D k‖ ≤ M_F)
    (hD : ∀ k, D k = A k - z • ContinuousLinearMap.id ℂ E - (B k).comp ((F (k + 1)).comp (C k)))
    (hDF : ∀ k, (D k).comp (F k) = ContinuousLinearMap.id ℂ E)
    (hFD : ∀ k, (F k).comp (D k) = ContinuousLinearMap.id ℂ E) :
    infTridiagCLM A B C hbdd - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ E) 2) =
      (infUpperCLM B F (by
        obtain ⟨M, hM⟩ := hbdd; obtain ⟨MF, hMF⟩ := hFD_bdd
        exact ⟨max M 0 * max MF 0, fun k ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_mul ((hM k).2.1.trans (le_max_left _ _))
            ((hMF (k + 1)).1.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩)).comp
        ((infDiagCLM D ⟨hFD_bdd.choose, fun k ↦ (hFD_bdd.choose_spec k).2⟩).comp
          (infLowerCLM F C (by
            obtain ⟨M, hM⟩ := hbdd; obtain ⟨MF, hMF⟩ := hFD_bdd
            exact ⟨max MF 0 * max M 0, fun k ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
              mul_le_mul ((hMF (k + 1)).1.trans (le_max_left _ _))
                ((hM k).2.2.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩))) := by
  ext ψ : 1; apply lp.ext; ext k
  have hFD_app : ∀ m (v : E), F m (D m v) = v := fun m v ↦ DFunLike.congr_fun (hFD m) v
  have hDF_app : ∀ m (v : E), D m (F m v) = v := fun m v ↦ DFunLike.congr_fun (hDF m) v
  cases k with
  | zero =>
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, infTridiagCLM_apply_zero, ContinuousLinearMap.comp_apply,
      infUpperCLM_apply, infDiagCLM_apply, infLowerCLM_apply_zero, infLowerCLM_apply_succ, hFD_app]
    have hD0 := DFunLike.congr_fun (hD 0) (ψ 0)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hD0
    rw [hD0, map_add]; abel
  | succ k =>
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, infTridiagCLM_apply_succ, ContinuousLinearMap.comp_apply,
      infUpperCLM_apply, infDiagCLM_apply, infLowerCLM_apply_succ, hFD_app]
    rw [map_add (D (k + 1)), hDF_app, map_add (B (k + 1))]
    have hDk := DFunLike.congr_fun (hD (k + 1)) (ψ (k + 1))
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hDk
    rw [hDk]; abel

variable [CompleteSpace E]
private noncomputable def oneAddCLE (N : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2)
    (hN : ‖N‖ < 1) : lp (fun _ : ℕ ↦ E) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  ContinuousLinearEquiv.unitsEquiv ℂ (lp (fun _ : ℕ ↦ E) 2)
    (Units.oneSub (-N) ((norm_neg N).le.trans_lt hN))
private lemma oneAddCLE_apply (N : lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2) (hN : ‖N‖ < 1)
    (ψ : lp (fun _ : ℕ ↦ E) 2) :
    oneAddCLE N hN ψ = (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ E) 2) + N) ψ := by
  change (Units.oneSub (-N) ((norm_neg N).le.trans_lt hN) :
    lp (fun _ : ℕ ↦ E) 2 →L[ℂ] lp (fun _ : ℕ ↦ E) 2) ψ = _
  rw [Units.val_oneSub, sub_neg_eq_add]; rfl
/-- Neumann-series continuous linear equivalence for `infUpperCLM` when `q < 1`. -/
noncomputable def infUpperCLE (B F : ℕ → E →L[ℂ] E)
    (hq : ∃ q < 1, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ q) :
    lp (fun _ : ℕ ↦ E) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  oneAddCLE (superdiagSeqCLM (fun k ↦ (B k).comp (F (k + 1))) hq.choose hq.choose_spec.2) <| by
    have hq0 : 0 ≤ hq.choose := (norm_nonneg _).trans (hq.choose_spec.2 0)
    rw [superdiagSeqCLM, mkLpSeqCLM]
    exact (LinearMap.mkContinuous_norm_le _ (le_max_right _ 0) _).trans_lt
      ((max_eq_left hq0).trans_lt hq.choose_spec.1)
@[simp] theorem toContinuousLinearMap_infUpperCLE (B F : ℕ → E →L[ℂ] E)
    (hq : ∃ q < 1, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ q)
    (hbdd : ∃ M : ℝ, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ M) :
    (infUpperCLE B F hq).toContinuousLinearMap = infUpperCLM B F hbdd := by
  ext ψ : 1; rw [ContinuousLinearEquiv.coe_coe, infUpperCLE, oneAddCLE_apply]; apply lp.ext; ext k
  rfl
/-- Neumann-series continuous linear equivalence for `infLowerCLM` when `q < 1`. -/
noncomputable def infLowerCLE (F C : ℕ → E →L[ℂ] E)
    (hq : ∃ q < 1, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ q) :
    lp (fun _ : ℕ ↦ E) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  oneAddCLE (subdiagSeqCLM (fun k ↦ (F (k + 1)).comp (C k)) hq.choose hq.choose_spec.2) <| by
    have hq0 : 0 ≤ hq.choose := (norm_nonneg _).trans (hq.choose_spec.2 0)
    rw [subdiagSeqCLM, mkLpSeqCLM]
    exact (LinearMap.mkContinuous_norm_le _ (le_max_right _ 0) _).trans_lt
      ((max_eq_left hq0).trans_lt hq.choose_spec.1)
@[simp] theorem toContinuousLinearMap_infLowerCLE (F C : ℕ → E →L[ℂ] E)
    (hq : ∃ q < 1, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ q)
    (hbdd : ∃ M : ℝ, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ M) :
    (infLowerCLE F C hq).toContinuousLinearMap = infLowerCLM F C hbdd := by
  ext ψ : 1; rw [ContinuousLinearEquiv.coe_coe, infLowerCLE, oneAddCLE_apply]; apply lp.ext; ext k
  cases k <;> simp [infLowerCLM, subdiagSeqCLM, mkLpSeqCLM, add_comm]
/-- Infinite-dimensional bounded operator UFL invertibility and `(0, 0)` Green's-function theorem
on `lp (fun _ : ℕ ↦ E) 2`. -/
theorem exists_infTridiagCLM_resolvent_equiv {A B C F D : ℕ → E →L[ℂ] E} {z : ℂ}
    (hbdd : ∃ M : ℝ, ∀ k, ‖A k‖ ≤ M ∧ ‖B k‖ ≤ M ∧ ‖C k‖ ≤ M)
    (hFD_bdd : ∃ M_F : ℝ, ∀ k, ‖F k‖ ≤ M_F ∧ ‖D k‖ ≤ M_F)
    (hD : ∀ k, D k = A k - z • ContinuousLinearMap.id ℂ E - (B k).comp ((F (k + 1)).comp (C k)))
    (hDF : ∀ k, (D k).comp (F k) = ContinuousLinearMap.id ℂ E)
    (hFD : ∀ k, (F k).comp (D k) = ContinuousLinearMap.id ℂ E)
    (hq : ∃ q < 1, (∀ k, ‖(B k).comp (F (k + 1))‖ ≤ q) ∧ (∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ q)) :
    ∃ R_equiv : lp (fun _ : ℕ ↦ E) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ E) 2,
      R_equiv.toContinuousLinearMap =
        infTridiagCLM A B C hbdd - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ E) 2) ∧
      ∀ v : E, (R_equiv.symm (lp.single 2 0 v)) 0 = F 0 v := by
  let hqB : ∃ q < 1, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ q :=
    ⟨hq.choose, hq.choose_spec.1, hq.choose_spec.2.1⟩
  let hqC : ∃ q < 1, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ q :=
    ⟨hq.choose, hq.choose_spec.1, hq.choose_spec.2.2⟩
  let hbB : ∃ M : ℝ, ∀ k, ‖(B k).comp (F (k + 1))‖ ≤ M := ⟨hq.choose, hq.choose_spec.2.1⟩
  let hbC : ∃ M : ℝ, ∀ k, ‖(F (k + 1)).comp (C k)‖ ≤ M := ⟨hq.choose, hq.choose_spec.2.2⟩
  let eU := infUpperCLE B F hqB; let eD := infDiagCLE F D hFD_bdd hDF hFD
  let eL := infLowerCLE F C hqC
  refine ⟨eL.trans (eD.trans eU), ?_, fun v ↦ ?_⟩
  · rw [infTridiagCLM_sub_smul_eq_ufl hbdd hFD_bdd hD hDF hFD]
    change eU.toContinuousLinearMap.comp
      (eD.toContinuousLinearMap.comp eL.toContinuousLinearMap) = _
    rw [toContinuousLinearMap_infUpperCLE, toContinuousLinearMap_infDiagCLE,
      toContinuousLinearMap_infLowerCLE]
  · have heU_fix : eU (lp.single 2 0 v) = lp.single 2 0 v := by
      have h1 := DFunLike.congr_fun (toContinuousLinearMap_infUpperCLE B F hqB hbB)
        (lp.single 2 0 v)
      change eU (lp.single 2 0 v) = infUpperCLM B F hbB (lp.single 2 0 v) at h1
      rw [h1]; apply lp.ext; ext k; rw [infUpperCLM_apply]; simp
    let η := eD.symm (eU.symm (lp.single 2 0 v))
    have hη0 : η 0 = F 0 v := by
      dsimp [η]; rw [eU.symm_apply_eq.mpr heU_fix.symm, symm_apply_infDiagCLE]; simp
    have heL_zero : ∀ χ : lp (fun _ : ℕ ↦ E) 2, (eL χ) 0 = χ 0 := fun χ ↦ by
      have h1 := DFunLike.congr_fun (toContinuousLinearMap_infLowerCLE F C hqC hbC) χ
      change eL χ = infLowerCLM F C hbC χ at h1; rw [h1, infLowerCLM_apply_zero]
    change (eL.symm η) 0 = F 0 v; rw [← heL_zero (eL.symm η), eL.apply_symm_apply, hη0]
end InfiniteDimensional
end Papers.arxiv_2504_16424
