module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Flexible Hessenberg Process with Pivoting and Matrix Extension Infrastructure

Formalization of the flexible inner-product free Hessenberg process with partial pivoting from
Section 3.1 (Algorithm 1, `\eqref{eq:Hessenberg_factorization}`) of
Malena Sabaté Landman, *"Flexible inner-product free Krylov methods for inverse problems"*
(`arXiv:2510.18853v1`), together with unit lower trapezoidal rank guarantees, matrix extension
operators, and sequential elimination routines.

## Main declarations

- **Unit lower trapezoidal matrices and pivoted full column rank**: `IsUnitLowerTrap`,
  `isUnitLowerTrap_def`, `isUnitLowerTrap_iff`, `IsUnitLowerTrap.prefix`,
  `IsUnitLowerTrap.mulVec_injective`, `IsUnitLowerTrap.rank_eq`,
  `mulVec_injective_of_permMatrix_mul_isUnitLowerTrap`,
  `rank_eq_of_permMatrix_mul_isUnitLowerTrap`.
- **Partial pivoting helper**: `pivotArgmax`, `le_pivotArgmax`,
  `abs_le_pivotArgmax`, `apply_perm_pivotArgmax_ne_zero`,
  `perm_mul_swap_spec`, `perm_mul_swap_apply_self`,
  `perm_mul_swap_apply_of_lt`.
- **Matrix extensions and sequential elimination**: `appendCol`, `submatrix_castLE_succ_col`,
  `submatrix_castLE_succ_sq`, `extendHessenberg`, `extendUpperTri`, `elimStepAt`,
  `elimStepAt_def`, `elimVec`, `elimCoeff`.
- **Algorithm 1 (Flexible Hessenberg process with pivoting)**: `FlexHessState`,
  `flexHessInit`, `flexHessStep`, `flexHessRun`,
  `flexHessRun_succ_Z_firstCols`, `flexHessRun_succ_V_firstCols`,
  `flexHessRun_succ_H_submatrix`, `flexHessRun_prefix`,
  `flexHessRun_range_Z_le_succ`, `flexHessRun_range_Z_mono`,
  `flexHessRun_spec`, `flexHessRun_elimVec_eq_zero_of_eq`,
  `flexHessRun_lucky_breakdown`, `flexHessRun_lucky_breakdown_of_stopped`.
- **Concrete non-trivial witness**: `exists_flexHessRun_witness_fin_three`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{alg:Hessenberg}`,
  `\eqref{eq:Hessenberg_factorization}`): `FlexHessState`, `flexHessInit`, `flexHessStep`,
  `flexHessRun`, `flexHessRun_spec`, `flexHessRun_lucky_breakdown`.

## Formalization notes

- In `\eqref{eq:Hessenberg_factorization}` (line 140), `Z_k` has `k` columns
  `[P 0 *ᵥ v_0, ..., P (k - 1) *ᵥ v_{k - 1}]`, while `P k *ᵥ v_k` is precomputed at the end of
  step `k - 1` for step `k`.
- In line 143, the pivoting matrix `Π_k` places row `p(i)` in row `i`, matching Mathlib's
  `p.permMatrix ℝ * V` (`(p.permMatrix ℝ * V) i j = V (p i) j`).
- In Algorithm 1 lines 160 and 162, `u` is a typographical slip for `v`.
-/

public section

namespace Papers.arxiv_2510_18853

open Matrix
open scoped Matrix

/-! ### 1. Unit lower trapezoidal matrices and pivoted full column rank -/

section UnitLowerTrap

/-- A matrix `U : Matrix (Fin m) (Fin r) R` is *unit lower trapezoidal* if all strictly
superdiagonal entries vanish and every diagonal entry inside the row range equals `1`. -/
@[expose] def IsUnitLowerTrap {m r : ℕ} {R : Type*} [Zero R] [One R]
    (U : Matrix (Fin m) (Fin r) R) : Prop :=
  (∀ i : Fin m, ∀ j : Fin r, (i : ℕ) < (j : ℕ) → U i j = 0) ∧
    (∀ j : Fin r, (hj : (j : ℕ) < m) → U ⟨j, hj⟩ j = 1)

/-- Definitional expansion of `IsUnitLowerTrap`. -/
theorem isUnitLowerTrap_def {m r : ℕ} {R : Type*} [Zero R] [One R]
    (U : Matrix (Fin m) (Fin r) R) :
    IsUnitLowerTrap U ↔
      (∀ i : Fin m, ∀ j : Fin r, (i : ℕ) < (j : ℕ) → U i j = 0) ∧
        (∀ j : Fin r, (hj : (j : ℕ) < m) → U ⟨j, hj⟩ j = 1) := Iff.rfl

/-- Simplification characterization of `IsUnitLowerTrap`. -/
@[grind =]
theorem isUnitLowerTrap_iff {m r : ℕ} {R : Type*} [Zero R] [One R]
    {U : Matrix (Fin m) (Fin r) R} :
    IsUnitLowerTrap U ↔
      (∀ i : Fin m, ∀ j : Fin r, (i : ℕ) < (j : ℕ) → U i j = 0) ∧
        (∀ j : Fin r, (hj : (j : ℕ) < m) → U ⟨j, hj⟩ j = 1) := Iff.rfl

/-- Restricting a unit lower trapezoidal matrix to its leading `k ≤ r` columns preserves
`IsUnitLowerTrap`. -/
theorem IsUnitLowerTrap.prefix {m r k : ℕ} {R : Type*} [Zero R] [One R]
    {U : Matrix (Fin m) (Fin r) R} (hU : IsUnitLowerTrap U) (hkr : k ≤ r) :
    IsUnitLowerTrap (U.submatrix id (Fin.castLE hkr)) := by
  refine ⟨fun i j hij ↦ hU.1 i (Fin.castLE hkr j) (by simpa using hij), fun j hj ↦ ?_⟩
  simpa using hU.2 (Fin.castLE hkr j) (by simpa using hj)

/-- Every unit lower trapezoidal matrix with at least as many rows as columns has injective
`mulVec`. -/
theorem IsUnitLowerTrap.mulVec_injective {m r : ℕ} {R : Type*} [Ring R]
    {U : Matrix (Fin m) (Fin r) R} (hrm : r ≤ m) (hU : IsUnitLowerTrap U) :
    Function.Injective U.mulVec := by
  have hker : ∀ x : Fin r → R, U *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hcoord : ∀ j : ℕ, ∀ hj : j < r, x ⟨j, hj⟩ = 0 := by
      intro j; induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj; have hjm : j < m := lt_of_lt_of_le hj hrm
        have hrow := congr_fun hx ⟨j, hjm⟩; simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single ⟨j, hj⟩] at hrow
        · rwa [hU.2 ⟨j, hj⟩ hjm, one_mul] at hrow
        · intro s _ hsne
          rcases lt_or_gt_of_ne (fun h ↦ hsne (Fin.ext h)) with hlt | hgt
          · rw [show x s = 0 from ih s.1 hlt s.2, mul_zero]
          · rw [hU.1 ⟨j, hjm⟩ s hgt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin r)) hmem
    ext ⟨j, hj⟩; exact hcoord j hj
  intro x y hxy; exact sub_eq_zero.mp (hker (x - y) (by rw [mulVec_sub, hxy, sub_self]))

/-- A unit lower trapezoidal matrix with `r ≤ m` over a field has full column rank `r`. -/
theorem IsUnitLowerTrap.rank_eq {m r : ℕ} {K : Type*} [Field K]
    {U : Matrix (Fin m) (Fin r) K} (hrm : r ≤ m) (hU : IsUnitLowerTrap U) : U.rank = r := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (IsUnitLowerTrap.mulVec_injective hrm hU),
    Module.finrank_pi, Fintype.card_fin]

/-- If `p.permMatrix R * U` is unit lower trapezoidal with `r ≤ m`, then `U.mulVec` is injective. -/
theorem mulVec_injective_of_permMatrix_mul_isUnitLowerTrap {m r : ℕ} {R : Type*} [Ring R]
    {p : Equiv.Perm (Fin m)} {U : Matrix (Fin m) (Fin r) R} (hrm : r ≤ m)
    (hU : IsUnitLowerTrap (p.permMatrix R * U)) : Function.Injective U.mulVec := fun _ _ hxy ↦
  IsUnitLowerTrap.mulVec_injective hrm hU (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy])

/-- If `p.permMatrix K * U` is unit lower trapezoidal with `r ≤ m` over a field `K`, then
`U.rank = r`. -/
theorem rank_eq_of_permMatrix_mul_isUnitLowerTrap {m r : ℕ} {K : Type*} [Field K]
    {p : Equiv.Perm (Fin m)} {U : Matrix (Fin m) (Fin r) K} (hrm : r ≤ m)
    (hU : IsUnitLowerTrap (p.permMatrix K * U)) : U.rank = r := by
  rw [Matrix.rank,
    LinearMap.finrank_range_of_inj (mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hrm hU),
    Module.finrank_pi, Fintype.card_fin]

end UnitLowerTrap

/-! ### 2. Partial pivoting helper -/

section PivotHelper

/-- Chooses a pivot index `i ≥ k` maximizing `|v (p i)|` over `Fin n`. -/
@[expose]
noncomputable def pivotArgmax {n : ℕ} (v : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (k : Fin n) :
    Fin n :=
  Classical.choose <|
    (Finset.univ.filter (fun i : Fin n ↦ k ≤ i)).exists_max_image (fun i ↦ |v (p i)|)
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩

/-- The index chosen by `pivotArgmax` satisfies `k ≤ pivotArgmax v p k`. -/
theorem le_pivotArgmax {n : ℕ} (v : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (k : Fin n) :
    k ≤ pivotArgmax v p k :=
  (Finset.mem_filter.mp
    (Classical.choose_spec ((Finset.univ.filter (fun i : Fin n ↦ k ≤ i)).exists_max_image
      (fun i ↦ |v (p i)|) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩)).1).2

/-- The index chosen by `pivotArgmax` maximizes `|v (p j)|` over all `j ≥ k`. -/
theorem abs_le_pivotArgmax {n : ℕ} (v : Fin n → ℝ) (p : Equiv.Perm (Fin n)) {k j : Fin n}
    (hj : k ≤ j) : |v (p j)| ≤ |v (p (pivotArgmax v p k))| :=
  (Classical.choose_spec ((Finset.univ.filter (fun i : Fin n ↦ k ≤ i)).exists_max_image
    (fun i ↦ |v (p i)|) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩)).2
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- If `v (p j) = 0` for all `j < k` and `v ≠ 0`, then `v (p (pivotArgmax v p k)) ≠ 0`. -/
theorem apply_perm_pivotArgmax_ne_zero {n : ℕ} {v : Fin n → ℝ} (p : Equiv.Perm (Fin n))
    {k : Fin n} (hzero : ∀ j : Fin n, j < k → v (p j) = 0) (hv : v ≠ 0) :
    v (p (pivotArgmax v p k)) ≠ 0 := by
  obtain ⟨r, hr⟩ : ∃ r : Fin n, v r ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  have hvpj : v (p (p.symm r)) ≠ 0 := by simpa using hr
  have hkj : k ≤ p.symm r := by by_contra hlt; exact hvpj (hzero _ (lt_of_not_ge hlt))
  exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hvpj) (abs_le_pivotArgmax v p hkj))

/-- Swapping `k` and `i` in `p` sends `k` to `p i` and preserves `p j` for all `j < k` when
`k ≤ i`. -/
theorem perm_mul_swap_spec {n : ℕ} (p : Equiv.Perm (Fin n)) {k i : Fin n} (hki : k ≤ i) :
    (p * Equiv.swap k i) k = p i ∧ ∀ j : Fin n, j < k → (p * Equiv.swap k i) j = p j :=
  ⟨by simp [Equiv.Perm.mul_apply], fun j hjk ↦ by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hjk)
      (ne_of_lt (lt_of_lt_of_le hjk hki))]⟩

/-- Evaluating `p * Equiv.swap k i` at `k` gives `p i`. -/
theorem perm_mul_swap_apply_self {n : ℕ} (p : Equiv.Perm (Fin n)) (k i : Fin n) :
    (p * Equiv.swap k i) k = p i := by simp [Equiv.Perm.mul_apply]

/-- For `k ≤ i` and `j < k`, `(p * Equiv.swap k i) j = p j`. -/
theorem perm_mul_swap_apply_of_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {k i j : Fin n}
    (hki : k ≤ i) (hjk : j < k) : (p * Equiv.swap k i) j = p j :=
  (perm_mul_swap_spec p hki).2 j hjk

/-- Uniqueness criterion for `pivotArgmax`. -/
theorem pivotArgmax_eq_of_unique_max {n : ℕ} {v : Fin n → ℝ} {p : Equiv.Perm (Fin n)}
    {k idx : Fin n} (hidx : k ≤ idx)
    (huniq : ∀ j : Fin n, k ≤ j → |v (p idx)| ≤ |v (p j)| → j = idx) : pivotArgmax v p k = idx :=
  huniq (pivotArgmax v p k) (le_pivotArgmax v p k) (abs_le_pivotArgmax v p hidx)

end PivotHelper

/-! ### 3. Matrix extensions and sequential elimination -/

section MatrixExtensions

/-- Append a column vector `v : Fin m → R` as the final column of `M : Matrix (Fin m) (Fin k) R`. -/
@[expose] def appendCol {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    Matrix (Fin m) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ M i j') j

/-- Entry `(i, j.castSucc)` of `appendCol M v` equals `M i j`. -/
@[simp] theorem appendCol_apply_castSucc {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) (i : Fin m) (j : Fin k) :
    appendCol M v i j.castSucc = M i j := by simp [appendCol]
/-- Entry `(i, Fin.last k)` of `appendCol M v` equals `v i`. -/
@[simp] theorem appendCol_apply_last {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) (i : Fin m) : appendCol M v i (Fin.last k) = v i := by simp [appendCol]
/-- Leading `k` columns of `appendCol M v` recover `M`. -/
@[simp] theorem firstCols_appendCol {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) : (appendCol M v).firstCols = M := by ext i j; simp [firstCols_apply]
/-- Column `j.castSucc` of `appendCol M v` equals `M.col j`. -/
@[simp] theorem col_appendCol_castSucc {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) (j : Fin k) : (appendCol M v).col j.castSucc = M.col j := by ext i; simp
/-- Last column `Fin.last k` of `appendCol M v` equals `v`. -/
@[simp] theorem col_appendCol_last {m k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) : (appendCol M v).col (Fin.last k) = v := by ext i; simp

/-- Left matrix multiplication distributes over `appendCol`. -/
theorem mul_appendCol {l m k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin l) (Fin m) R) (M : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    A * appendCol M v = appendCol (A * M) (A *ᵥ v) := by
  ext i j; cases j using Fin.lastCases <;> simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Appending a column does not shrink the `mulVecLin` range. -/
theorem range_mulVecLin_le_appendCol {m k : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range (appendCol M v).mulVecLin := by
  rintro _ ⟨y, rfl⟩; refine ⟨Fin.snoc y 0, ?_⟩; ext i
  simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, appendCol_apply_castSucc,
    appendCol_apply_last, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]

/-- Extend a `(k + 1) × k` rectangular upper Hessenberg matrix `H` by a zero bottom row and a new
right column `(c, hSub)`. -/
@[expose] def extendHessenberg {k : ℕ} {R : Type*} [Zero R] (H : Matrix (Fin (k + 1)) (Fin k) R)
    (c : Fin (k + 1) → R) (hSub : R) : Matrix (Fin (k + 2)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases hSub (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ H i' j') j) i

/-- Upper-left `(k + 1) × k` entry of `extendHessenberg H c hSub` equals `H i j`. -/
@[simp] theorem extendHessenberg_apply_castSucc_castSucc {k : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R)
    (i : Fin (k + 1)) (j : Fin k) :
    extendHessenberg H c hSub i.castSucc j.castSucc = H i j := by simp [extendHessenberg]
/-- Bottom-row entry `(Fin.last (k + 1), j.castSucc)` of `extendHessenberg H c hSub` is `0`. -/
@[simp] theorem extendHessenberg_apply_last_castSucc {k : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R) (j : Fin k) :
    extendHessenberg H c hSub (Fin.last (k + 1)) j.castSucc = 0 := by simp [extendHessenberg]
/-- Right-column entry `(i.castSucc, Fin.last k)` of `extendHessenberg H c hSub` equals `c i`. -/
@[simp] theorem extendHessenberg_apply_castSucc_last {k : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R) (i : Fin (k + 1)) :
    extendHessenberg H c hSub i.castSucc (Fin.last k) = c i := by simp [extendHessenberg]
/-- Bottom-right entry of `extendHessenberg H c hSub` equals `hSub`. -/
@[simp] theorem extendHessenberg_apply_last_last {k : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R) :
    extendHessenberg H c hSub (Fin.last (k + 1)) (Fin.last k) = hSub := by simp [extendHessenberg]
/-- Leading `(k + 1) × k` submatrix of `extendHessenberg H c hSub` recovers `H`. -/
@[simp] theorem submatrix_extendHessenberg {k : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R) :
    (extendHessenberg H c hSub).submatrix Fin.castSucc Fin.castSucc = H := by ext i j; simp

/-- `extendHessenberg` preserves `Matrix.IsRectUpperHessenberg`. -/
theorem isRectUpperHessenberg_extendHessenberg {k : ℕ} {R : Type*} [Zero R]
    {H : Matrix (Fin (k + 1)) (Fin k) R} (hH : H.IsRectUpperHessenberg)
    (c : Fin (k + 1) → R) (hSub : R) : (extendHessenberg H c hSub).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]; intro i j hij
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases with | last => simp at hij | cast j' => simp
  | cast i' => cases j using Fin.lastCases with
    | last => simp at hij; omega
    | cast j' =>
      rw [extendHessenberg_apply_castSucc_castSucc]
      exact isRectUpperHessenberg_iff.mp hH i' j' (by simpa using hij)

/-- Multiplying `appendCol V vNext` on the right by `extendHessenberg H c hSub`. -/
theorem appendCol_mul_extendHessenberg {m k : ℕ} {R : Type*} [CommSemiring R]
    (V : Matrix (Fin m) (Fin (k + 1)) R) (vNext : Fin m → R)
    (H : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin (k + 1) → R) (hSub : R) :
    appendCol V vNext * extendHessenberg H c hSub =
      appendCol (V * H) (V *ᵥ c + hSub • vNext) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simp [mulVec, dotProduct, mul_comm (vNext i) hSub]
  | cast j' => simp [Matrix.mul_apply]

/-- Extend a `k × k` upper triangular matrix `T` by a zero bottom row and a new right column
`(c, d)`. -/
@[expose] def extendUpperTri {k : ℕ} {R : Type*} [Zero R] (T : Matrix (Fin k) (Fin k) R)
    (c : Fin k → R) (d : R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases d (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ T i' j') j) i

/-- Upper-left `k × k` entry of `extendUpperTri T c d` equals `T i j`. -/
@[simp] theorem extendUpperTri_apply_castSucc_castSucc {k : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin k) (Fin k) R) (c : Fin k → R) (d : R) (i j : Fin k) :
    extendUpperTri T c d i.castSucc j.castSucc = T i j := by simp [extendUpperTri]
/-- Bottom-row entry `(Fin.last k, j.castSucc)` of `extendUpperTri T c d` is `0`. -/
@[simp] theorem extendUpperTri_apply_last_castSucc {k : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin k) (Fin k) R) (c : Fin k → R) (d : R) (j : Fin k) :
    extendUpperTri T c d (Fin.last k) j.castSucc = 0 := by simp [extendUpperTri]
/-- Right-column entry `(i.castSucc, Fin.last k)` of `extendUpperTri T c d` equals `c i`. -/
@[simp] theorem extendUpperTri_apply_castSucc_last {k : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin k) (Fin k) R) (c : Fin k → R) (d : R) (i : Fin k) :
    extendUpperTri T c d i.castSucc (Fin.last k) = c i := by simp [extendUpperTri]
/-- Bottom-right diagonal entry of `extendUpperTri T c d` equals `d`. -/
@[simp] theorem extendUpperTri_apply_last_last {k : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin k) (Fin k) R) (c : Fin k → R) (d : R) :
    extendUpperTri T c d (Fin.last k) (Fin.last k) = d := by simp [extendUpperTri]
/-- Leading `k × k` submatrix of `extendUpperTri T c d` recovers `T`. -/
@[simp] theorem submatrix_extendUpperTri {k : ℕ} {R : Type*} [Zero R]
    (T : Matrix (Fin k) (Fin k) R) (c : Fin k → R) (d : R) :
    (extendUpperTri T c d).submatrix Fin.castSucc Fin.castSucc = T := by ext i j; simp

/-- `extendUpperTri` preserves `Matrix.IsUpperTriangular`. -/
theorem isUpperTriangular_extendUpperTri {k : ℕ} {R : Type*} [Zero R]
    {T : Matrix (Fin k) (Fin k) R} (hT : T.IsUpperTriangular) (c : Fin k → R) (d : R) :
    (extendUpperTri T c d).IsUpperTriangular := by
  intro i j hij; cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with | last => exact (lt_irrefl _ hij).elim | cast j' => simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last => exact (not_lt_of_gt (Fin.castSucc_lt_last i') hij).elim
    | cast j' =>
      rw [extendUpperTri_apply_castSucc_castSucc]; exact hT (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Multiplying `appendCol V vNext` on the right by `extendUpperTri T c d`. -/
theorem appendCol_mul_extendUpperTri {m k : ℕ} {R : Type*} [CommSemiring R]
    (V : Matrix (Fin m) (Fin k) R) (vNext : Fin m → R) (T : Matrix (Fin k) (Fin k) R)
    (c : Fin k → R) (d : R) :
    appendCol V vNext * extendUpperTri T c d = appendCol (V * T) (V *ᵥ c + d • vNext) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simp [mulVec, dotProduct, mul_comm (vNext i) d]
  | cast j' => simp [Matrix.mul_apply]

/-- Row-permuted matrix multiplication entry formula `(p.permMatrix R * U) i j = U (p i) j`. -/
theorem permMatrix_mul_apply {m r : ℕ} {R : Type*} [CommRing R]
    (p : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin r) R) (i : Fin m) (j : Fin r) :
    (p.permMatrix R * U) i j = U (p i) j := by
  change (p.permMatrix R *ᵥ (fun k ↦ U k j)) i = U (p i) j; rw [permMatrix_mulVec]; rfl

/-- Lifting column-prefix submatrix equality from `M.firstCols` to `M`. -/
theorem submatrix_castLE_succ_col {m n s j : ℕ} {R : Type*} (hjs : j ≤ s)
    (M : Matrix (Fin m) (Fin (s + 1)) R) (N : Matrix (Fin n) (Fin j) R)
    (f : Fin n → Fin m) (h : M.firstCols.submatrix f (Fin.castLE hjs) = N) :
    M.submatrix f (Fin.castLE (Nat.le_succ_of_le hjs)) = N := by
  rw [← h]; ext r c; simp [firstCols_apply]

/-- Lifting leading-submatrix equality from `M.submatrix Fin.castSucc Fin.castSucc` to `M`. -/
theorem submatrix_castLE_succ_sq {a b r₀ c₀ : ℕ} {R : Type*} (ha : a ≤ r₀) (hb : b ≤ c₀)
    (M : Matrix (Fin (r₀ + 1)) (Fin (c₀ + 1)) R) (N : Matrix (Fin a) (Fin b) R)
    (h : (M.submatrix Fin.castSucc Fin.castSucc).submatrix (Fin.castLE ha) (Fin.castLE hb) = N) :
    M.submatrix (Fin.castLE (Nat.le_succ_of_le ha)) (Fin.castLE (Nat.le_succ_of_le hb)) = N := by
  rw [← h]; ext r c; simp

/-- Appending a normalized pivoted residual column preserves `IsUnitLowerTrap` under the swapped
row permutation. -/
theorem isUnitLowerTrap_permMatrix_mul_appendCol {m r : ℕ} (hr : r < m)
    (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (hV : IsUnitLowerTrap (p.permMatrix ℝ * V))
    {i : Fin m} (hri : ⟨r, hr⟩ ≤ i) {vNext : Fin m → ℝ}
    (hv_zero : ∀ t : Fin m, (t : ℕ) < r → vNext (p t) = 0)
    (hv_one : vNext ((p * Equiv.swap ⟨r, hr⟩ i) ⟨r, hr⟩) = 1) :
    IsUnitLowerTrap ((p * Equiv.swap ⟨r, hr⟩ i).permMatrix ℝ * appendCol V vNext) := by
  set p' := p * Equiv.swap ⟨r, hr⟩ i; have hp' := perm_mul_swap_spec p hri
  refine ⟨fun a b hab ↦ ?_, fun b hb ↦ ?_⟩
  · rw [permMatrix_mul_apply]; have har : a < ⟨r, hr⟩ := by change (a : ℕ) < r; omega
    rw [hp'.2 a har]; cases b using Fin.lastCases with
    | last => simpa using hv_zero a har
    | cast b' =>
      rw [appendCol_apply_castSucc, ← permMatrix_mul_apply p V]
      exact hV.1 a b' (by simpa using hab)
  · rw [permMatrix_mul_apply]; cases b using Fin.lastCases with
    | last => simpa using hv_one
    | cast b' =>
      have hpeq := hp'.2 ⟨b'.castSucc.1, hb⟩ (b'.isLt : (⟨b'.castSucc.1, hb⟩ : Fin m) < ⟨r, hr⟩)
      rw [hpeq, appendCol_apply_castSucc, ← permMatrix_mul_apply p V]; exact hV.2 b' hb

/-- One sequential elimination step at index `s` against pivot `p s` and column `V.col s`. -/
@[expose] def elimStepAt {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (s : ℕ) (w : Fin m → ℝ) : ℝ × (Fin m → ℝ) :=
  if hsr : s < r then
    if hsm : s < m then let c := w (p ⟨s, hsm⟩); (c, w - c • V.col ⟨s, hsr⟩) else (0, w)
  else (0, w)

/-- Unfolding equation for `elimStepAt`. -/
theorem elimStepAt_def {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (s : ℕ) (w : Fin m → ℝ) :
    elimStepAt p V s w =
      if hsr : s < r then
        if hsm : s < m then let c := w (p ⟨s, hsm⟩); (c, w - c • V.col ⟨s, hsr⟩) else (0, w)
      else (0, w) := rfl

/-- Residual vector after `d` sequential elimination steps starting from `w`. -/
@[expose] def elimVec {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (w : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => w
  | d + 1 => (elimStepAt p V d (elimVec p V w d)).2

/-- Elimination scalar extracted at step `s` during sequential elimination from `w`. -/
@[expose] def elimCoeff {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (w : Fin m → ℝ) (s : ℕ) : ℝ := (elimStepAt p V s (elimVec p V w s)).1

/-- Residual vector after zero sequential elimination steps equals `w`. -/
@[simp] theorem elimVec_zero {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (w : Fin m → ℝ) : elimVec p V w 0 = w := rfl
/-- Recursive step equation for sequential elimination `elimVec`. -/
@[simp] theorem elimVec_succ {m r : ℕ} (p : Equiv.Perm (Fin m)) (V : Matrix (Fin m) (Fin r) ℝ)
    (w : Fin m → ℝ) (d : ℕ) :
    elimVec p V w (d + 1) = (elimStepAt p V d (elimVec p V w d)).2 := rfl

private lemma elimVec_decompose {m r : ℕ} (hrm : r ≤ m) (p : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin r) ℝ) (w : Fin m → ℝ) :
    ∀ d : ℕ, d ≤ r →
      w = (∑ s : Fin r, (if (s : ℕ) < d then elimCoeff p V w s else 0) • V.col s) +
        elimVec p V w d
  | 0, _ => by simp
  | d + 1, hd => by
    have hdr : d < r := hd; have hdm : d < m := lt_of_lt_of_le hdr hrm
    have ih := elimVec_decompose hrm p V w d (Nat.le_of_succ_le hd)
    have hstep : elimVec p V w (d + 1) = elimVec p V w d - elimCoeff p V w d • V.col ⟨d, hdr⟩ := by
      simp [elimVec_succ, elimCoeff, elimStepAt, hdr, hdm]
    have hsum :
        (∑ s : Fin r, (if (s : ℕ) < d + 1 then elimCoeff p V w s else 0) • V.col s) =
          (∑ s : Fin r, (if (s : ℕ) < d then elimCoeff p V w s else 0) • V.col s) +
            elimCoeff p V w d • V.col ⟨d, hdr⟩ := by
      rw [show elimCoeff p V w d • V.col ⟨d, hdr⟩ =
          ∑ s : Fin r, (if s = ⟨d, hdr⟩ then elimCoeff p V w d else 0) • V.col s by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s = ⟨d, hdr⟩
      · subst hs; simp
      · have hlt : ((s : ℕ) < d + 1) ↔ ((s : ℕ) < d) := by
          have : (s : ℕ) ≠ d := fun h ↦ hs (Fin.ext h); omega
        simp [hlt, hs]
    rw [hsum, hstep]
    calc w = (∑ s : Fin r, (if (s : ℕ) < d then elimCoeff p V w s else 0) • V.col s) +
            elimVec p V w d := ih
      _ = _ := by abel

/-- Decomposition of `w` into `V *ᵥ elimCoeff` plus the `r`-step elimination residual `elimVec`. -/
theorem elimVec_decompose_full {m r : ℕ} (hrm : r ≤ m) (p : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin r) ℝ) (w : Fin m → ℝ) :
    w = V *ᵥ (fun s : Fin r ↦ elimCoeff p V w s) + elimVec p V w r := by
  have hdec := elimVec_decompose hrm p V w r le_rfl
  have hmul : V *ᵥ (fun s : Fin r ↦ elimCoeff p V w s) =
      ∑ s : Fin r, (if (s : ℕ) < r then elimCoeff p V w s else 0) • V.col s := by
    ext i; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [s.isLt, mul_comm]
  rwa [← hmul] at hdec

/-- After `d` elimination steps against a pivoted unit lower trapezoidal `V`, entries at pivot
indices `p t` (`t < d`) vanish. -/
theorem elimVec_apply_perm_eq_zero {m r : ℕ} (hrm : r ≤ m) (p : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin r) ℝ) (hV : IsUnitLowerTrap (p.permMatrix ℝ * V))
    (w : Fin m → ℝ) :
    ∀ d : ℕ, d ≤ r → ∀ t : Fin m, (t : ℕ) < d → elimVec p V w d (p t) = 0
  | 0, _, t, ht => (Nat.not_lt_zero _ ht).elim
  | d + 1, hd, t, ht => by
    have hdr : d < r := hd; have hdm : d < m := lt_of_lt_of_le hdr hrm
    have hstep : elimVec p V w (d + 1) =
        elimVec p V w d - (elimVec p V w d (p ⟨d, hdm⟩)) • V.col ⟨d, hdr⟩ := by
      simp [elimVec_succ, elimStepAt, hdr, hdm]
    rw [hstep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply, ← permMatrix_mul_apply p V]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
    · rw [elimVec_apply_perm_eq_zero hrm p V hV w d (Nat.le_of_succ_le hd) t hlt,
        hV.1 t ⟨d, hdr⟩ hlt, mul_zero, sub_zero]
    · have hteq : t = ⟨d, hdm⟩ := Fin.ext heq; subst hteq
      rw [hV.2 ⟨d, hdr⟩ hdm, mul_one, sub_self]

private lemma elimVec_eq_zero_of_full {m : ℕ} (p : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin m) ℝ) (hV : IsUnitLowerTrap (p.permMatrix ℝ * V))
    (w : Fin m → ℝ) : elimVec p V w m = 0 := by
  ext row; simpa using
    elimVec_apply_perm_eq_zero le_rfl p V hV w m le_rfl (p.symm row) (p.symm row).isLt

end MatrixExtensions

/-! ### 4. Algorithm 1: Flexible Hessenberg process with pivoting -/

section FlexHess

/-- State after `k` steps of Algorithm 1 (flexible Hessenberg process with pivoting). -/
structure FlexHessState (n k : ℕ) where
  /-- Current row pivot permutation on `Fin n`. -/
  p : Equiv.Perm (Fin n)
  /-- Initial residual pivot entry `β = r₀ (p₀ 0)`. -/
  beta : ℝ
  /-- Basis matrix `V_{k+1} : Matrix (Fin n) (Fin (k + 1)) ℝ`. -/
  V : Matrix (Fin n) (Fin (k + 1)) ℝ
  /-- Preconditioned search-direction matrix `Z_k : Matrix (Fin n) (Fin k) ℝ`. -/
  Z : Matrix (Fin n) (Fin k) ℝ
  /-- Rectangular upper Hessenberg matrix `H_{k+1,k} : Matrix (Fin (k + 1)) (Fin k) ℝ`. -/
  H : Matrix (Fin (k + 1)) (Fin k) ℝ
  /-- Preconditioned next search direction `z_k = P k *ᵥ v_k` for step `k`. -/
  zNext : Fin n → ℝ
  /-- Termination flag (`true` upon zero initial residual, breakdown, or `k + 1 ≥ n`). -/
  stopped : Bool

/-- Initialization (lines 1–5) of Algorithm 1. -/
@[expose] noncomputable def flexHessInit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) : FlexHessState n 0 :=
  let r₀ := b - A *ᵥ x₀
  if hr : 0 < n ∧ r₀ ≠ 0 then
    let p₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
    let β := r₀ (p₀ ⟨0, hr.1⟩); let v₀ := β⁻¹ • r₀
    { p := p₀, beta := β, V := appendCol 0 v₀, Z := 0, H := 0,
      zNext := P 0 *ᵥ v₀, stopped := false }
  else { p := 1, beta := 0, V := 0, Z := 0, H := 0, zNext := 0, stopped := true }

/-- One iteration (lines 6–16) of Algorithm 1. -/
@[expose] noncomputable def flexHessStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (st : FlexHessState n k) :
    FlexHessState n (k + 1) :=
  if st.stopped then
    { p := st.p, beta := st.beta, V := appendCol st.V 0, Z := appendCol st.Z st.zNext,
      H := extendHessenberg st.H 0 0, zNext := 0, stopped := true }
  else
    let w₀ := A *ᵥ st.zNext; let c : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.p st.V w₀ s
    let wFinal := elimVec st.p st.V w₀ (k + 1)
    if h : k + 1 < n ∧ wFinal ≠ 0 then
      let p' := st.p * Equiv.swap ⟨k + 1, h.1⟩ (pivotArgmax wFinal st.p ⟨k + 1, h.1⟩)
      let hSub := wFinal (p' ⟨k + 1, h.1⟩); let vNext := hSub⁻¹ • wFinal
      { p := p', beta := st.beta, V := appendCol st.V vNext, Z := appendCol st.Z st.zNext,
        H := extendHessenberg st.H c hSub, zNext := P (k + 1) *ᵥ vNext, stopped := false }
    else
      { p := st.p, beta := st.beta, V := appendCol st.V 0, Z := appendCol st.Z st.zNext,
        H := extendHessenberg st.H c 0, zNext := 0, stopped := true }

/-- `k`-step execution of Algorithm 1. -/
@[expose] noncomputable def flexHessRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) : (k : ℕ) → FlexHessState n k
  | 0 => flexHessInit A b x₀ P
  | k + 1 => flexHessStep A P (flexHessRun A b x₀ P k)

/-- Step `0` of `flexHessRun` equals `flexHessInit`. -/
@[simp] theorem flexHessRun_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) : flexHessRun A b x₀ P 0 = flexHessInit A b x₀ P := rfl
/-- Step `k + 1` of `flexHessRun` applies `flexHessStep` to step `k`. -/
@[simp] theorem flexHessRun_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    flexHessRun A b x₀ P (k + 1) = flexHessStep A P (flexHessRun A b x₀ P k) := rfl

private lemma flexHessInit_of_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (hr0 : b - A *ᵥ x₀ ≠ 0) :
    let r₀ := b - A *ᵥ x₀
    let p₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hn⟩ (pivotArgmax r₀ 1 ⟨0, hn⟩)
    let β := r₀ (p₀ ⟨0, hn⟩); let v₀ := β⁻¹ • r₀
    flexHessInit A b x₀ P =
      { p := p₀, beta := β, V := appendCol 0 v₀, Z := 0, H := 0,
        zNext := P 0 *ᵥ v₀, stopped := false } := by
  dsimp only [flexHessInit]; simp only [hn, hr0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

private lemma flexHessStep_of_pos {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (st : FlexHessState n k) (hst : st.stopped = false)
    (hkn : k + 1 < n) (hw : elimVec st.p st.V (A *ᵥ st.zNext) (k + 1) ≠ 0) :
    let w₀ := A *ᵥ st.zNext; let wFinal := elimVec st.p st.V w₀ (k + 1)
    let p' := st.p * Equiv.swap ⟨k + 1, hkn⟩ (pivotArgmax wFinal st.p ⟨k + 1, hkn⟩)
    let hSub := wFinal (p' ⟨k + 1, hkn⟩); let vNext := hSub⁻¹ • wFinal
    flexHessStep A P st =
      { p := p', beta := st.beta, V := appendCol st.V vNext, Z := appendCol st.Z st.zNext,
        H := extendHessenberg st.H (fun s ↦ elimCoeff st.p st.V w₀ s) hSub,
        zNext := P (k + 1) *ᵥ vNext, stopped := false } := by
  dsimp only [flexHessStep]
  simp only [hst, Bool.false_eq_true, ↓reduceIte, hkn, hw, ne_eq, not_false_eq_true, and_self,
    ↓reduceDIte]

private lemma flexHessStep_of_stop_branch {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (st : FlexHessState n k) (hst : st.stopped = false)
    (hnot : ¬ (k + 1 < n ∧ elimVec st.p st.V (A *ᵥ st.zNext) (k + 1) ≠ 0)) :
    flexHessStep A P st =
      { p := st.p, beta := st.beta, V := appendCol st.V 0, Z := appendCol st.Z st.zNext,
        H := extendHessenberg st.H (fun s ↦ elimCoeff st.p st.V (A *ᵥ st.zNext) s) 0,
        zNext := 0, stopped := true } := by
  dsimp only [flexHessStep]; simp only [hst, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]

/-- Prefix consistency for `Z`: the leading `k` columns of `Z_{k+1}` recover `Z_k`. -/
theorem flexHessRun_succ_Z_firstCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexHessRun A b x₀ P (k + 1)).Z.firstCols = (flexHessRun A b x₀ P k).Z := by
  dsimp only [flexHessRun, flexHessStep]; split <;> [simp; split <;> simp]

/-- Prefix consistency for `V`: the leading `k + 1` columns of `V_{k+2}` recover `V_{k+1}`. -/
theorem flexHessRun_succ_V_firstCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexHessRun A b x₀ P (k + 1)).V.firstCols = (flexHessRun A b x₀ P k).V := by
  dsimp only [flexHessRun, flexHessStep]; split <;> [simp; split <;> simp]

/-- Prefix consistency for `H`: the leading `(k + 1) × k` block of `H_{k+2,k+1}` recovers
`H_{k+1,k}`. -/
theorem flexHessRun_succ_H_submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexHessRun A b x₀ P (k + 1)).H.submatrix Fin.castSucc Fin.castSucc =
      (flexHessRun A b x₀ P k).H := by
  dsimp only [flexHessRun, flexHessStep]; split <;> [simp; split <;> simp]

/-- General `j ≤ k` prefix consistency for `flexHessRun`. -/
theorem flexHessRun_prefix {n j k : ℕ} (hjk : j ≤ k) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (flexHessRun A b x₀ P k).Z.submatrix id (Fin.castLE hjk) = (flexHessRun A b x₀ P j).Z ∧
      (flexHessRun A b x₀ P k).V.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)) =
        (flexHessRun A b x₀ P j).V ∧
      (flexHessRun A b x₀ P k).H.submatrix (Fin.castLE (Nat.succ_le_succ hjk))
        (Fin.castLE hjk) = (flexHessRun A b x₀ P j).H := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨by ext; simp, by ext; simp, by ext; simp⟩
  | succ m hjm ih =>
    rcases ih with ⟨ihZ, ihV, ihH⟩
    exact ⟨submatrix_castLE_succ_col hjm _ _ id (by rwa [flexHessRun_succ_Z_firstCols]),
      submatrix_castLE_succ_col (Nat.succ_le_succ hjm) _ _ id
        (by rwa [flexHessRun_succ_V_firstCols]),
      submatrix_castLE_succ_sq (Nat.succ_le_succ hjm) hjm _ _
        (by rwa [flexHessRun_succ_H_submatrix])⟩

/-- Search-space monotonicity (`k` to `k + 1`) for `flexHessRun`. -/
theorem flexHessRun_range_Z_le_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (flexHessRun A b x₀ P k).Z.mulVecLin ≤
      LinearMap.range (flexHessRun A b x₀ P (k + 1)).Z.mulVecLin := by
  dsimp only [flexHessRun, flexHessStep]; split
  · exact range_mulVecLin_le_appendCol _ _
  · split <;> exact range_mulVecLin_le_appendCol _ _

/-- Search-space monotonicity (`j ≤ k`) for `flexHessRun`. -/
theorem flexHessRun_range_Z_mono {n j k : ℕ} (hjk : j ≤ k) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (flexHessRun A b x₀ P j).Z.mulVecLin ≤
      LinearMap.range (flexHessRun A b x₀ P k).Z.mulVecLin := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (flexHessRun_range_Z_le_succ A b x₀ P m)

private lemma flexHessRun_core {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (flexHessRun A b x₀ P k).stopped = false →
      let st := flexHessRun A b x₀ P k
      k + 1 ≤ n ∧ A * st.Z = st.V * st.H ∧
      (∀ j : Fin k, st.Z.col j = P j *ᵥ st.V.col j.castSucc) ∧
      st.zNext = P k *ᵥ st.V.col (Fin.last k) ∧ st.H.IsRectUpperHessenberg ∧
      IsUnitLowerTrap (st.p.permMatrix ℝ * st.V) ∧
      b - A *ᵥ x₀ = st.beta • (st.V *ᵥ Pi.single 0 1) ∧ st.beta ≠ 0
  | 0, hstop => by
    by_cases hr : 0 < n ∧ b - A *ᵥ x₀ ≠ 0
    · obtain ⟨hn, hr0⟩ := hr
      rw [flexHessRun_zero, flexHessInit_of_pos A b x₀ P hn hr0]; dsimp only
      set r₀ := b - A *ᵥ x₀
      set p₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hn⟩ (pivotArgmax r₀ 1 ⟨0, hn⟩)
      set β := r₀ (p₀ ⟨0, hn⟩)
      have hβ : β ≠ 0 := by
        simpa [β, p₀, Equiv.Perm.mul_apply] using
          apply_perm_pivotArgmax_ne_zero (k := ⟨0, hn⟩) (v := r₀) 1
            (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)) hr0
      have hpv : IsUnitLowerTrap (p₀.permMatrix ℝ *
          appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) (β⁻¹ • r₀)) :=
        isUnitLowerTrap_permMatrix_mul_appendCol hn 1 0
          ⟨fun _ j _ ↦ j.elim0, fun j _ ↦ j.elim0⟩ (le_pivotArgmax _ _ _)
          (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim) (by change β⁻¹ * β = 1; exact inv_mul_cancel₀ hβ)
      have hcol0 : (appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) (β⁻¹ • r₀)).col 0 = β⁻¹ • r₀ := by
        rw [show (0 : Fin 1) = Fin.last 0 from rfl, col_appendCol_last]
      refine ⟨hn, by ext r c; exact c.elim0, fun j ↦ j.elim0, by rw [col_appendCol_last],
        by rw [isRectUpperHessenberg_iff]; intro _ j; exact j.elim0, hpv,
        by rw [mulVec_single_one, hcol0, smul_smul, mul_inv_cancel₀ hβ, one_smul], hβ⟩
    · have htrue : (flexHessInit A b x₀ P).stopped = true := by
        dsimp only [flexHessInit]; simp only [hr, ↓reduceDIte]
      rw [flexHessRun_zero, htrue] at hstop; cases hstop
  | k + 1, hstop => by
    set st := flexHessRun A b x₀ P k
    by_cases hst : st.stopped = true
    · have htrue : (flexHessStep A P st).stopped = true := by
        dsimp only [flexHessStep]; simp only [hst, ↓reduceIte]
      rw [flexHessRun_succ, htrue] at hstop; cases hstop
    · have hst_false : st.stopped = false := Bool.eq_false_iff.mpr hst
      by_cases h : k + 1 < n ∧ elimVec st.p st.V (A *ᵥ st.zNext) (k + 1) ≠ 0
      · obtain ⟨hkn, hw⟩ := h
        obtain ⟨_, ihAZ, ihZcol, ihzNext, ihH, ihV, ihres, ihβ⟩ :=
          flexHessRun_core A b x₀ P k hst_false
        rw [flexHessRun_succ, flexHessStep_of_pos A P st hst_false hkn hw]; dsimp only
        set w₀ := A *ᵥ st.zNext; set c : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.p st.V w₀ s
        set wFinal := elimVec st.p st.V w₀ (k + 1)
        set p' := st.p * Equiv.swap ⟨k + 1, hkn⟩ (pivotArgmax wFinal st.p ⟨k + 1, hkn⟩)
        set hSub := wFinal (p' ⟨k + 1, hkn⟩); set vNext := hSub⁻¹ • wFinal
        have hwzero : ∀ t : Fin n, t < ⟨k + 1, hkn⟩ → wFinal (st.p t) = 0 := fun t ht ↦
          elimVec_apply_perm_eq_zero hkn.le st.p st.V ihV w₀ (k + 1) le_rfl t ht
        have hhSub : hSub ≠ 0 := by
          simpa [hSub, p', Equiv.Perm.mul_apply] using apply_perm_pivotArgmax_ne_zero st.p hwzero hw
        have hdec : w₀ = st.V *ᵥ c + hSub • vNext := by
          have hd := elimVec_decompose_full hkn.le st.p st.V w₀
          rwa [show elimVec st.p st.V w₀ (k + 1) = wFinal from rfl,
            show wFinal = hSub • vNext by simp [vNext, smul_smul, mul_inv_cancel₀ hhSub]] at hd
        have hpV' : IsUnitLowerTrap (p'.permMatrix ℝ * appendCol st.V vNext) :=
          isUnitLowerTrap_permMatrix_mul_appendCol hkn st.p st.V ihV (le_pivotArgmax _ _ _)
            (fun t ht ↦ by dsimp only [vNext]; simp [hwzero t ht])
            (by dsimp only [vNext, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hhSub)
        refine ⟨hkn, by rw [mul_appendCol, appendCol_mul_extendHessenberg, ihAZ, ← hdec], ?_,
          by rw [col_appendCol_last], isRectUpperHessenberg_extendHessenberg ihH c hSub, hpV',
          by rw [mulVec_single_one, show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
              col_appendCol_castSucc, ← mulVec_single_one]; exact ihres, ihβ⟩
        intro j; cases j using Fin.lastCases with
        | last => rw [col_appendCol_last, col_appendCol_castSucc]; exact ihzNext
        | cast j' => rw [col_appendCol_castSucc, col_appendCol_castSucc]; exact ihZcol j'
      · rw [flexHessRun_succ, flexHessStep_of_stop_branch A P st hst_false h] at hstop; cases hstop

/-- **Main correctness theorem for Algorithm 1**: when `k + 1 ≤ n` and
no breakdown occurred through step `k`, `flexHessRun A b x₀ P k` produces:
1. the flexible Hessenberg factorization `A * Z_k = V_{k+1} * H_{k+1,k}`,
2. variable-preconditioned columns `Z_k.col j = P j *ᵥ V_{k+1}.col j.castSucc`,
3. rectangular upper Hessenberg `H_{k+1,k}`,
4. unit lower trapezoidal `p.permMatrix ℝ * V_{k+1}` (hence injective `V_{k+1}.mulVec` and
   `V_{k+1}.rank = k + 1`),
5. initial residual alignment `b - A *ᵥ x₀ = beta • (V_{k+1} *ᵥ Pi.single 0 1)`, and
6. prefix consistency and nested search subspaces `range Z_k ≤ range Z_{k+1}`. -/
theorem flexHessRun_spec {n k : ℕ} (hkn : k + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexHessRun A b x₀ P k).stopped = false) :
    let st := flexHessRun A b x₀ P k
    let st' := flexHessRun A b x₀ P (k + 1)
    A * st.Z = st.V * st.H ∧
      (∀ j : Fin k, st.Z.col j = P j *ᵥ st.V.col j.castSucc) ∧
      st.H.IsRectUpperHessenberg ∧ IsUnitLowerTrap (st.p.permMatrix ℝ * st.V) ∧
      Function.Injective st.V.mulVec ∧ st.V.rank = k + 1 ∧
      b - A *ᵥ x₀ = st.beta • (st.V *ᵥ Pi.single 0 1) ∧
      st'.Z.firstCols = st.Z ∧ st'.V.firstCols = st.V ∧
      st'.H.submatrix Fin.castSucc Fin.castSucc = st.H ∧
      LinearMap.range st.Z.mulVecLin ≤ LinearMap.range st'.Z.mulVecLin := by
  obtain ⟨_, hAZ, hZcol, _, hH, hpV, hres, _⟩ := flexHessRun_core A b x₀ P k hstop
  exact ⟨hAZ, hZcol, hH, hpV, mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkn hpV,
    rank_eq_of_permMatrix_mul_isUnitLowerTrap hkn hpV, hres,
    flexHessRun_succ_Z_firstCols A b x₀ P k, flexHessRun_succ_V_firstCols A b x₀ P k,
    flexHessRun_succ_H_submatrix A b x₀ P k, flexHessRun_range_Z_le_succ A b x₀ P k⟩

/-- At the maximal step `k = n` (`0 < n`), if no breakdown occurred through step `n - 1`, the
elimination residual vanishes automatically. -/
theorem flexHessRun_elimVec_eq_zero_of_eq {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hm : (flexHessRun A b x₀ P (n - 1)).stopped = false) :
    let st := flexHessRun A b x₀ P (n - 1)
    elimVec st.p st.V (A *ᵥ st.zNext) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact elimVec_eq_zero_of_full _ _ (flexHessRun_core A b x₀ P m hm).2.2.2.2.2.1 _

/-- **Lucky-breakdown exactness for Algorithm 1**: if `0 < k ≤ n`, no breakdown occurred before step
`k - 1`, and the elimination residual `wFinal` vanishes at step `k - 1`, then `h_{k, k-1} = 0`,
`A * Z_k = V_k * H_{k,k}`, `V_k` has full column rank `k`, `H_{k,k}` is upper Hessenberg, and when
`H_{k,k}` is invertible, `x₀ + Z_k *ᵥ (H_{k,k}⁻¹ *ᵥ (β e₀))` solves `A x = b` exactly. -/
theorem flexHessRun_lucky_breakdown {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hm : (flexHessRun A b x₀ P (k - 1)).stopped = false)
    (hw : let st₀ := flexHessRun A b x₀ P (k - 1)
      elimVec st₀.p st₀.V (A *ᵥ st₀.zNext) k = 0) :
    let st := flexHessRun A b x₀ P k
    let Vk := st.V.firstCols
    let Hkk := st.H.topSquare
    st.stopped = true ∧ st.H (Fin.last k) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 0 ∧
      A * st.Z = Vk * Hkk ∧ Hkk.IsUpperHessenberg ∧
      IsUnitLowerTrap (st.p.permMatrix ℝ * Vk) ∧ Function.Injective Vk.mulVec ∧ Vk.rank = k ∧
      b - A *ᵥ x₀ = st.beta • (Vk *ᵥ Pi.single ⟨0, hk⟩ 1) ∧
      (IsUnit Hkk → A *ᵥ (x₀ + st.Z *ᵥ (Hkk⁻¹ *ᵥ (st.beta • Pi.single ⟨0, hk⟩ 1))) = b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  dsimp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at hm hw ⊢
  obtain ⟨_, ihAZ, _, _, ihH, ihV, ihres, _⟩ := flexHessRun_core A b x₀ P m hm
  set st₀ := flexHessRun A b x₀ P m
  have hnot : ¬ (m + 1 < n ∧ elimVec st₀.p st₀.V (A *ᵥ st₀.zNext) (m + 1) ≠ 0) := fun h ↦ h.2 hw
  have hst_eq := flexHessStep_of_stop_branch A P st₀ hm hnot
  change flexHessRun A b x₀ P (m + 1) = _ at hst_eq
  have hdec : A *ᵥ st₀.zNext =
      st₀.V *ᵥ (fun s : Fin (m + 1) ↦ elimCoeff st₀.p st₀.V (A *ᵥ st₀.zNext) s) := by
    have hd := elimVec_decompose_full hkn st₀.p st₀.V (A *ᵥ st₀.zNext)
    rwa [show elimVec st₀.p st₀.V (A *ᵥ st₀.zNext) (m + 1) = 0 from hw, add_zero] at hd
  have hVk_eq : (flexHessRun A b x₀ P (m + 1)).V.firstCols = st₀.V := by
    rw [hst_eq]; exact firstCols_appendCol _ _
  have hH_rect : (flexHessRun A b x₀ P (m + 1)).H.IsRectUpperHessenberg := by
    rw [hst_eq]; exact isRectUpperHessenberg_extendHessenberg ihH _ 0
  have hAZ_top : A * (flexHessRun A b x₀ P (m + 1)).Z =
      (flexHessRun A b x₀ P (m + 1)).V.firstCols *
        (flexHessRun A b x₀ P (m + 1)).H.topSquare := by
    calc A * (flexHessRun A b x₀ P (m + 1)).Z
        = (flexHessRun A b x₀ P (m + 1)).V * (flexHessRun A b x₀ P (m + 1)).H := by
            rw [hst_eq, mul_appendCol, appendCol_mul_extendHessenberg, ihAZ, zero_smul, add_zero,
              ← hdec]
      _ = _ := by
          rw [hst_eq]; ext i j
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, firstCols_apply, topSquare_apply,
            appendCol_apply_castSucc, appendCol_apply_last]
          have hbot : extendHessenberg st₀.H (fun s ↦ elimCoeff st₀.p st₀.V (A *ᵥ st₀.zNext) s)
              0 (Fin.last (m + 1)) j = 0 := by cases j using Fin.lastCases <;> simp
          rw [hbot, mul_zero, add_zero]
  have hpVk : IsUnitLowerTrap ((flexHessRun A b x₀ P (m + 1)).p.permMatrix ℝ *
      (flexHessRun A b x₀ P (m + 1)).V.firstCols) := by
    rw [hVk_eq, show (flexHessRun A b x₀ P (m + 1)).p = st₀.p by rw [hst_eq]]; exact ihV
  have hres' : b - A *ᵥ x₀ = (flexHessRun A b x₀ P (m + 1)).beta •
      ((flexHessRun A b x₀ P (m + 1)).V.firstCols *ᵥ Pi.single ⟨0, hk⟩ 1) := by
    rw [hVk_eq, show (flexHessRun A b x₀ P (m + 1)).beta = st₀.beta by rw [hst_eq]]; exact ihres
  refine ⟨by rw [hst_eq], by rw [hst_eq]; exact extendHessenberg_apply_last_last _ _ _, hAZ_top,
    hH_rect.topSquare_isUpperHessenberg, hpVk,
    mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkn hpVk,
    rank_eq_of_permMatrix_mul_isUnitLowerTrap hkn hpVk, hres', fun hunit ↦ ?_⟩
  have hdet : IsUnit (flexHessRun A b x₀ P (m + 1)).H.topSquare.det :=
    (isUnit_iff_isUnit_det _).mp hunit
  rw [mulVec_add, mulVec_mulVec, hAZ_top, ← mulVec_mulVec]
  conv_lhs => rhs; rhs; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [mulVec_smul, ← hres', add_sub_cancel]

/-- Variant of `flexHessRun_lucky_breakdown` triggered directly by
`(flexHessRun ... k).stopped = true` when `0 < k ≤ n` and
`(flexHessRun ... (k - 1)).stopped = false`. -/
theorem flexHessRun_lucky_breakdown_of_stopped {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hm : (flexHessRun A b x₀ P (k - 1)).stopped = false)
    (hst : (flexHessRun A b x₀ P k).stopped = true) :
    let st := flexHessRun A b x₀ P k
    let Vk := st.V.firstCols
    let Hkk := st.H.topSquare
    st.H (Fin.last k) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 0 ∧
      A * st.Z = Vk * Hkk ∧ Hkk.IsUpperHessenberg ∧
      IsUnitLowerTrap (st.p.permMatrix ℝ * Vk) ∧ Function.Injective Vk.mulVec ∧ Vk.rank = k ∧
      b - A *ᵥ x₀ = st.beta • (Vk *ᵥ Pi.single ⟨0, hk⟩ 1) ∧
      (IsUnit Hkk → A *ᵥ (x₀ + st.Z *ᵥ (Hkk⁻¹ *ᵥ (st.beta • Pi.single ⟨0, hk⟩ 1))) = b) := by
  have hw : let st₀ := flexHessRun A b x₀ P (k - 1)
      elimVec st₀.p st₀.V (A *ᵥ st₀.zNext) k = 0 := by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact flexHessRun_elimVec_eq_zero_of_eq hk A b x₀ P hm
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hm' : (flexHessRun A b x₀ P m).stopped = false := hm
      by_contra hne; have hfalse : (flexHessRun A b x₀ P (m + 1)).stopped = false := by
        rw [flexHessRun_succ, flexHessStep_of_pos A P _ hm' hlt hne]
      rw [hfalse] at hst; cases hst
  exact (flexHessRun_lucky_breakdown hk hkn A b x₀ P hm hw).2

end FlexHess

/-! ### 5. Concrete non-trivial witness for Algorithm 1 -/

section ConcreteWitnessHess

private lemma elimVec_one_step {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin m)) (v₀ w : Fin m → ℝ) :
    elimVec p (appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) v₀) w 1 = w - w (p ⟨0, hm⟩) • v₀ := by
  rw [elimVec_succ, elimVec_zero]; dsimp only [elimStepAt]
  rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one), dite_eq_left_of_eq_true (eq_true hm),
    show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl, col_appendCol_last]

private lemma elimVec_two_step {m : ℕ} (hm : 1 < m) (p : Equiv.Perm (Fin m)) (v₀ v₁ w : Fin m → ℝ) :
    let w₁ := w - w (p ⟨0, Nat.zero_lt_of_lt hm⟩) • v₀
    elimVec p (appendCol (appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) v₀) v₁) w 2 =
      w₁ - w₁ (p ⟨1, hm⟩) • v₁ := by
  have h1 : elimVec p (appendCol (appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) v₀) v₁) w 1 =
      w - w (p ⟨0, Nat.zero_lt_of_lt hm⟩) • v₀ := by
    rw [elimVec_succ, elimVec_zero]; dsimp only [elimStepAt]
    rw [dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2)),
      dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_of_lt hm)),
      show (⟨0, by decide⟩ : Fin 2) = (0 : Fin 1).castSucc from rfl, col_appendCol_castSucc,
      show (0 : Fin 1) = Fin.last 0 from rfl, col_appendCol_last]
  rw [elimVec_succ, h1]; dsimp only [elimStepAt]
  rw [dite_eq_left_of_eq_true (eq_true (by decide : 1 < 2)), dite_eq_left_of_eq_true (eq_true hm),
    show (⟨1, by decide⟩ : Fin 2) = Fin.last 1 from rfl, col_appendCol_last]

private def witHessA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 1], ![2, 1, 0]]
private def witHessB : Fin 3 → ℝ := ![1, 0, 0]
private def witHessP (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := if k = 1 then diagonal ![1, 1, 2] else 1

/-- Concrete `Fin 3` witness for Algorithm 1 (`flexHessRun`) with non-diagonal `A`,
genuinely varying preconditioners `P 0 ≠ P 1`, non-identity pivot permutation `p ≠ 1`,
non-breakdown through `k = 2`, full column rank `V.rank = 3`, exact Hessenberg factorization
`A * Z = V * H`, and full-dimension exact termination at `k = 3`. -/
theorem exists_flexHessRun_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : Fin 3 → ℝ) (P : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      (∃ i j : Fin 3, i ≠ j ∧ A i j ≠ 0) ∧ P 0 ≠ P 1 ∧
      let st₂ := flexHessRun A b x₀ P 2; let st₃ := flexHessRun A b x₀ P 3
      st₂.stopped = false ∧ st₂.p ≠ 1 ∧ st₂.V.rank = 3 ∧ A * st₂.Z = st₂.V * st₂.H ∧
      IsUnitLowerTrap (st₂.p.permMatrix ℝ * st₂.V) ∧ st₃.stopped = true ∧
      st₃.H (Fin.last 3) (Fin.last 2) = 0 ∧ A * st₃.Z = st₃.V.firstCols * st₃.H.topSquare := by
  set run := flexHessRun witHessA witHessB 0 witHessP
  have hA_nondiag : ∃ i j : Fin 3, i ≠ j ∧ witHessA i j ≠ 0 :=
    ⟨1, 2, by decide, by simp [witHessA]⟩
  have hP_ne : witHessP 0 ≠ witHessP 1 := fun h ↦ by
    have h22 := congr_fun (congr_fun h 2) 2; simp [witHessP] at h22
  have hr₀ : witHessB - witHessA *ᵥ 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [witHessA, witHessB]
  have hr₀_ne : witHessB - witHessA *ᵥ 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; rw [hr₀] at h0; simp at h0
  have hp0 : ∀ h : 0 < 3, (1 : Equiv.Perm (Fin 3)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (witHessB - witHessA *ᵥ 0) 1 ⟨0, h⟩) = 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 3) = 0 from rfl]
    rw [show pivotArgmax (witHessB - witHessA *ᵥ 0) 1 0 = 0 from
      pivotArgmax_eq_of_unique_max (Fin.zero_le 0) fun j _ hle ↦ by
        rw [hr₀] at hle; fin_cases j <;> [rfl; (simp at hle; norm_num at hle);
          (simp at hle; norm_num at hle)], Equiv.swap_self, show Equiv.refl (Fin 3) = 1 from rfl,
      mul_one]
  have hinit := flexHessInit_of_pos witHessA witHessB 0 witHessP (by decide) hr₀_ne
  change run 0 = _ at hinit
  have hst0_stop : (run 0).stopped = false := by rw [hinit]
  have hst0_p : (run 0).p = 1 := by rw [hinit]; exact hp0 (by decide)
  have hst0_V : (run 0).V = appendCol 0 ![1, 0, 0] := by
    rw [hinit]; dsimp only; rw [hp0, hr₀]; simp [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
  have hwfin1 : elimVec (run 0).p (run 0).V (witHessA *ᵥ (run 0).zNext) 1 = ![0, 0, 2] := by
    have hw0_1 : witHessA *ᵥ (run 0).zNext = ![1, 0, 2] := by
      have hst0_z : (run 0).zNext = ![1, 0, 0] := by
        rw [hinit]; dsimp only; rw [hp0, hr₀]
        simp [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, witHessP]
      rw [hst0_z]; ext i; fin_cases i <;> simp [witHessA, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hst0_p, hst0_V, hw0_1, elimVec_one_step (by decide)]; ext i; fin_cases i <;> simp
  have hwfin1_ne : elimVec (run 0).p (run 0).V (witHessA *ᵥ (run 0).zNext) 1 ≠ 0 := by
    rw [hwfin1]; intro h; have h2 := congr_fun h 2; simp at h2
  have hstep1 := flexHessStep_of_pos witHessA witHessP (run 0) hst0_stop (by decide) hwfin1_ne
  change run 1 = _ at hstep1
  have hpiv1 : ∀ h : 0 + 1 < 3, pivotArgmax (![0, 0, 2] : Fin 3 → ℝ) 1 ⟨0 + 1, h⟩ = 2 := fun h ↦ by
    rw [show (⟨0 + 1, h⟩ : Fin 3) = 1 from rfl]
    refine pivotArgmax_eq_of_unique_max (by decide) fun j hj hle ↦ ?_
    fin_cases j <;> [simp at hj; (simp at hle; norm_num at hle); rfl]
  have hv1 : ((![0, 0, 2] : Fin 3 → ℝ) ((1 * Equiv.swap (1 : Fin 3) 2) 1))⁻¹ •
      (![0, 0, 2] : Fin 3 → ℝ) = ![0, 0, 1] := by
    rw [show (![0, 0, 2] : Fin 3 → ℝ) ((1 * Equiv.swap (1 : Fin 3) 2) 1) = 2 by simp]
    ext i; fin_cases i <;> simp
  have hst1_stop : (run 1).stopped = false := by rw [hstep1]
  have hst1_p : (run 1).p = Equiv.swap 1 2 := by
    rw [hstep1]; dsimp only; rw [hwfin1, hst0_p, hpiv1]; exact one_mul (Equiv.swap (1 : Fin 3) 2)
  have hst1_V : (run 1).V = appendCol (appendCol 0 ![1, 0, 0]) ![0, 0, 1] := by
    rw [hstep1]; dsimp only
    rw [hwfin1, hst0_p, hst0_V, hpiv1, show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl, hv1]
  have hwfin2 : elimVec (run 1).p (run 1).V (witHessA *ᵥ (run 1).zNext) 2 = ![0, 2, 0] := by
    have hw0_2 : witHessA *ᵥ (run 1).zNext = ![0, 2, 0] := by
      have hst1_z : (run 1).zNext = ![0, 0, 2] := by
        rw [hstep1]; dsimp only
        rw [hwfin1, hst0_p, hpiv1, show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl, hv1]
        ext i; fin_cases i <;> simp [witHessP, mulVec_diagonal]
      rw [hst1_z]; ext i; fin_cases i <;> simp [witHessA, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hst1_p, hst1_V, hw0_2, elimVec_two_step (by decide), show (⟨0, _⟩ : Fin 3) = 0 from rfl,
      show (⟨1, _⟩ : Fin 3) = 1 from rfl, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_left]; ext i; fin_cases i <;> simp
  have hwfin2_ne : elimVec (run 1).p (run 1).V (witHessA *ᵥ (run 1).zNext) 2 ≠ 0 := by
    rw [hwfin2]; intro h; have h1 := congr_fun h 1; simp at h1
  have hstep2 := flexHessStep_of_pos witHessA witHessP (run 1) hst1_stop (by decide) hwfin2_ne
  change run 2 = _ at hstep2
  have hpiv2 : ∀ h : 1 + 1 < 3,
      pivotArgmax (![0, 2, 0] : Fin 3 → ℝ) (Equiv.swap 1 2) ⟨1 + 1, h⟩ = 2 := fun h ↦ by
    rw [show (⟨1 + 1, h⟩ : Fin 3) = 2 from rfl]
    refine pivotArgmax_eq_of_unique_max le_rfl fun j hj _ ↦ ?_
    fin_cases j <;> [simp at hj; simp at hj; rfl]
  have hst2_stop : (run 2).stopped = false := by rw [hstep2]
  have hst2_pne : (run 2).p ≠ 1 := by
    rw [hstep2]; dsimp only; rw [hwfin2, hst1_p, hpiv2, show (⟨1 + 1, _⟩ : Fin 3) = 2 from rfl,
      Equiv.swap_self, show Equiv.refl (Fin 3) = 1 from rfl, mul_one]
    intro h; have h1 := Equiv.congr_fun h 1; simp at h1
  obtain ⟨hAZ2, _, _, hpV2, _, hrank2, _, _, _, _, _⟩ :=
    flexHessRun_spec (k := 2) (n := 3) le_rfl witHessA witHessB 0 witHessP hst2_stop
  have hst3_stop : (run 3).stopped = true :=
    congrArg FlexHessState.stopped
      (flexHessStep_of_stop_branch witHessA witHessP _ hst2_stop fun h ↦ Nat.lt_irrefl 3 h.1)
  obtain ⟨hH3, hAZ3, _, _, _, _, _, _⟩ :=
    flexHessRun_lucky_breakdown_of_stopped (k := 3) (n := 3) (by decide) le_rfl
      witHessA witHessB 0 witHessP hst2_stop hst3_stop
  exact ⟨witHessA, witHessB, 0, witHessP, hA_nondiag, hP_ne, hst2_stop, hst2_pne, hrank2, hAZ2,
    hpV2, hst3_stop, hH3, hAZ3⟩

end ConcreteWitnessHess

end Papers.arxiv_2510_18853
