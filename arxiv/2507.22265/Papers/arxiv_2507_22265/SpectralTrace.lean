module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Matrix Spectral Norm and Trace Method Engine

Self-contained real symmetric matrix spectral-norm bounds, similarity invariance of traces,
Markov tail bounds over `PMF`, and walk expansions of `trace ((diagonal γ⁻¹ * A) ^ ℓ)` used by
both the even-arity and odd-arity Kikuchi matrix analyses in Section 4 (`main.tex:494-644`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Spectral Norm of Real Symmetric Matrices -/

/-- Spectral norm `‖B‖_{2 → 2} = max_i |λ_i(B)|` of a real symmetric (Hermitian) matrix `B`.
Returns `0` on an empty index type. -/
noncomputable def symmOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B.IsHermitian) : ℝ :=
  if hne : (univ : Finset ι).Nonempty then
    univ.sup' hne (fun i ↦ |hB.eigenvalues i|)
  else 0

/-- The spectral norm of a real symmetric matrix is nonnegative. -/
theorem symmOpNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) : 0 ≤ symmOpNorm B hB := by
  unfold symmOpNorm
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact (abs_nonneg _).trans (le_sup' (fun j ↦ |hB.eigenvalues j|) hi)
  · exact le_rfl

/-- Every eigenvalue of a real symmetric matrix has absolute value at most `symmOpNorm B hB`. -/
theorem abs_eigenvalues_le_symmOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (i : ι) :
    |hB.eigenvalues i| ≤ symmOpNorm B hB := by
  unfold symmOpNorm
  have hne : (univ : Finset ι).Nonempty := ⟨i, mem_univ i⟩
  rw [dite_eq_left hne]
  exact le_sup' (fun j ↦ |hB.eigenvalues j|) (mem_univ i)

/-- Diagonalization of integer powers of a real symmetric matrix. -/
theorem isHermitian_pow_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (ℓ : ℕ) :
    B ^ ℓ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hB.eigenvectorUnitary
      (diagonal (fun i ↦ hB.eigenvalues i ^ ℓ)) := by
  have h1 : B = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hB.eigenvectorUnitary
      (diagonal hB.eigenvalues) := by
    simpa [Function.comp_def] using hB.spectral_theorem
  conv_lhs => rw [h1]
  rw [← map_pow, diagonal_pow]
  rfl

/-- Trace of the `ℓ`-th power of a real symmetric matrix equals the sum of `ℓ`-th powers of its
eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (ℓ : ℕ) :
    (B ^ ℓ).trace = ∑ i : ι, hB.eigenvalues i ^ ℓ := by
  rw [isHermitian_pow_spectral hB ℓ, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Trace power dominates spectral norm** (`main.tex:527`): for any real symmetric matrix `B`
and any positive even integer `ℓ = 2 * k`, `symmOpNorm B hB ^ (2 * k) ≤ (B ^ (2 * k)).trace`. -/
theorem symmOpNorm_pow_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {k : ℕ} (hk : 0 < k) :
    symmOpNorm B hB ^ (2 * k) ≤ (B ^ (2 * k)).trace := by
  rw [trace_pow_eq_sum_eigenvalues_pow hB (2 * k)]
  unfold symmOpNorm
  split_ifs with hne
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' hne (fun i ↦ |hB.eigenvalues i|)
    rw [hi₀]
    have hpow : |hB.eigenvalues i₀| ^ (2 * k) = hB.eigenvalues i₀ ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [hpow]
    refine single_le_sum (f := fun i ↦ hB.eigenvalues i ^ (2 * k)) (fun i _ ↦ ?_) (mem_univ i₀)
    rw [pow_mul]
    positivity
  · rw [zero_pow (by omega)]
    exact sum_nonneg fun i _ ↦ by rw [pow_mul]; positivity

/-- Trace of an even power of a real symmetric matrix is nonnegative. -/
theorem trace_pow_even_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (k : ℕ) :
    0 ≤ (B ^ (2 * k)).trace := by
  rw [trace_pow_eq_sum_eigenvalues_pow hB (2 * k)]
  exact sum_nonneg fun i _ ↦ by rw [pow_mul]; positivity

/-- Orthonormal unitary change of coordinates preserves `ℓ₂` squared norm. -/
private theorem sum_sq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (x : ι → ℝ) :
    ∑ i : ι, ((star (U : Matrix ι ι ℝ)) *ᵥ x) i ^ 2 = ∑ i : ι, x i ^ 2 := by
  have hstar : star (U : Matrix ι ι ℝ) = (U : Matrix ι ι ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
    simpa [hstar] using Unitary.coe_mul_star_self U
  have h1 : ∑ i : ι, ((star (U : Matrix ι ι ℝ)) *ᵥ x) i ^ 2 =
      ((U : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((U : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    simp [hstar, dotProduct, sq]
  rw [h1, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, hUU, vecMul_one]
  simp [dotProduct, sq]

/-- **Bilinear spectral norm bound**: for any real symmetric matrix `B` and vectors `x, y : ι → ℝ`,
`|x ⬝ᵥ (B *ᵥ y)| ≤ symmOpNorm B hB * √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2)`. -/
theorem abs_dotProduct_mulVec_le_symmOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x y : ι → ℝ) :
    |x ⬝ᵥ (B *ᵥ y)| ≤ symmOpNorm B hB * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
  let U := hB.eigenvectorUnitary
  let u : ι → ℝ := (star (U : Matrix ι ι ℝ)) *ᵥ x
  let v : ι → ℝ := (star (U : Matrix ι ι ℝ)) *ᵥ y
  have hspec : B = (U : Matrix ι ι ℝ) * diagonal hB.eigenvalues * star (U : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, U] using hB.spectral_theorem
  have hbil : x ⬝ᵥ (B *ᵥ y) = ∑ i : ι, hB.eigenvalues i * (u i * v i) := by
    conv_lhs => rw [hspec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hxu : x ᵥ* (U : Matrix ι ι ℝ) = u := by
      simp only [u, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
    rw [hxu, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec_diagonal, v]
    ring
  have hcs : (∑ i : ι, |u i| * |v i|) ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun i _ ↦ sq_nonneg (u i))]
    refine Real.le_sqrt_of_sq_le ?_
    simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i ↦ |u i|) (fun i ↦ |v i|)
  have hu : ∑ i, u i ^ 2 = ∑ i, x i ^ 2 := sum_sq_unitary_mulVec U x
  have hv : ∑ i, v i ^ 2 = ∑ i, y i ^ 2 := sum_sq_unitary_mulVec U y
  rw [hu, hv] at hcs
  calc |x ⬝ᵥ (B *ᵥ y)|
      = |∑ i : ι, hB.eigenvalues i * (u i * v i)| := by rw [hbil]
    _ ≤ ∑ i : ι, |hB.eigenvalues i * (u i * v i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, symmOpNorm B hB * (|u i| * |v i|) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_eigenvalues_le_symmOpNorm hB i) (by positivity)
    _ = symmOpNorm B hB * ∑ i : ι, |u i| * |v i| := (mul_sum _ _ _).symm
    _ ≤ symmOpNorm B hB * (Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (symmOpNorm_nonneg hB)
    _ = symmOpNorm B hB * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by ring

/-! ### Diagonal Reweighting and Similarity Invariance (`main.tex:494-528`) -/

/-- The symmetrically reweighted matrix `B = Γ^{-1/2} A Γ^{-1/2}` for positive diagonal weights
`γ : ι → ℝ` (`main.tex:496`). -/
noncomputable def reweightMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ (Real.sqrt (γ i))⁻¹) * A * diagonal (fun i ↦ (Real.sqrt (γ i))⁻¹)

/-- Reweighting preserves symmetry of a real symmetric matrix. -/
theorem reweightMatrix_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → ℝ} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (reweightMatrix γ A).IsHermitian := by
  unfold reweightMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hstar : (star (fun i ↦ (Real.sqrt (γ i))⁻¹) : ι → ℝ) = fun i ↦ (Real.sqrt (γ i))⁻¹ := rfl
  rw [hstar, hA.eq]

/-- **Reweighted bilinear bound (`equ: standard vs reweighted even`, `main.tex:500`)**: for any
symmetric matrix `A`, positive diagonal weights `γ`, and sign vectors `x, y : ι → ℝ` with
`|x i| ≤ 1` and `|y i| ≤ 1`, `|x ⬝ᵥ (A *ᵥ y)| ≤ symmOpNorm B hB * ∑ i, γ i`. -/
theorem abs_dotProduct_mulVec_le_reweighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |x ⬝ᵥ (A *ᵥ y)| ≤
      symmOpNorm (reweightMatrix γ A) (reweightMatrix_isHermitian hA) * ∑ i : ι, γ i := by
  let x' : ι → ℝ := fun i ↦ Real.sqrt (γ i) * x i
  let y' : ι → ℝ := fun i ↦ Real.sqrt (γ i) * y i
  have heq : x ⬝ᵥ (A *ᵥ y) = x' ⬝ᵥ ((reweightMatrix γ A) *ᵥ y') := by
    have hentry : ∀ i j : ι,
        x' i * (reweightMatrix γ A i j * y' j) = x i * (A i j * y j) := by
      intro i j
      have hi : Real.sqrt (γ i) ≠ 0 := (Real.sqrt_pos.mpr (hγ i)).ne'
      have hj : Real.sqrt (γ j) ≠ 0 := (Real.sqrt_pos.mpr (hγ j)).ne'
      simp only [reweightMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, x', y']
      field_simp
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ (hentry i j).symm
  have hx' : ∑ i : ι, x' i ^ 2 ≤ ∑ i : ι, γ i := by
    refine sum_le_sum fun i _ ↦ ?_
    simp only [x', mul_pow, Real.sq_sqrt (hγ i).le]
    have hsq : x i ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one (x i) |>.mpr (hx i)
    nlinarith [hγ i]
  have hy' : ∑ i : ι, y' i ^ 2 ≤ ∑ i : ι, γ i := by
    refine sum_le_sum fun i _ ↦ ?_
    simp only [y', mul_pow, Real.sq_sqrt (hγ i).le]
    have hsq : y i ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one (y i) |>.mpr (hy i)
    nlinarith [hγ i]
  have hsum_nonneg : 0 ≤ ∑ i : ι, γ i := sum_nonneg fun i _ ↦ (hγ i).le
  have hB := abs_dotProduct_mulVec_le_symmOpNorm (reweightMatrix_isHermitian (γ := γ) hA) x' y'
  rw [← heq] at hB
  calc |x ⬝ᵥ (A *ᵥ y)|
      ≤ symmOpNorm (reweightMatrix γ A) (reweightMatrix_isHermitian hA) *
          Real.sqrt (∑ i, x' i ^ 2) * Real.sqrt (∑ i, y' i ^ 2) := hB
    _ ≤ symmOpNorm (reweightMatrix γ A) (reweightMatrix_isHermitian hA) *
          Real.sqrt (∑ i, γ i) * Real.sqrt (∑ i, γ i) := by
        have h1 : Real.sqrt (∑ i, x' i ^ 2) ≤ Real.sqrt (∑ i, γ i) := Real.sqrt_le_sqrt hx'
        have h2 : Real.sqrt (∑ i, y' i ^ 2) ≤ Real.sqrt (∑ i, γ i) := Real.sqrt_le_sqrt hy'
        have h3 := symmOpNorm_nonneg (reweightMatrix_isHermitian (γ := γ) hA)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (Real.sqrt_nonneg _)
          (mul_nonneg h3 (Real.sqrt_nonneg _))
    _ = symmOpNorm (reweightMatrix γ A) (reweightMatrix_isHermitian hA) * ∑ i : ι, γ i := by
        rw [mul_assoc, Real.mul_self_sqrt hsum_nonneg]

/-- **Trace similarity invariance (`main.tex:527`)**:
`trace ((Γ^{-1/2} A Γ^{-1/2}) ^ ℓ) = trace ((Γ^{-1} A) ^ ℓ)` for all `ℓ` and positive `γ`. -/
theorem trace_reweightMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (A : Matrix ι ι ℝ) (ℓ : ℕ) :
    ((reweightMatrix γ A) ^ ℓ).trace = ((diagonal (fun i ↦ (γ i)⁻¹) * A) ^ ℓ).trace := by
  let D : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (γ i))⁻¹)
  have hDD : D * D = diagonal (fun i ↦ (γ i)⁻¹) := by
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← mul_inv, Real.mul_self_sqrt (hγ i).le]
  have h1 : reweightMatrix γ A = D * (A * D) := by
    simp [reweightMatrix, D, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_pow_comm D (A * D) ℓ]
  have h2 : A * D * D = A * diagonal (fun i ↦ (γ i)⁻¹) := by
    rw [Matrix.mul_assoc, hDD]
  rw [h2, Matrix.trace_mul_pow_comm A (diagonal (fun i ↦ (γ i)⁻¹)) ℓ]

/-! ### Closed-Walk Expansion of `trace (M ^ ℓ)` and Markov's Inequality over `PMF` -/

/-- Entry `(i, j)` of `M ^ (k + 1)` as a sum over intermediate vertices. -/
private theorem matrix_pow_apply_eq_sum_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    ∀ (k : ℕ) (i j : ι),
      (M ^ (k + 1)) i j =
        ∑ w : Fin k → ι,
          ∏ s : Fin (k + 1),
            M (if hs : s.val = 0 then i else w ⟨s.val - 1, by omega⟩)
              (if hs' : s.val = k then j else w ⟨s.val, by omega⟩)
  | 0, i, j => by
    simp
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : ∀ mid : ι,
        (M ^ (k + 1)) i mid * M mid j =
          ∑ w : Fin k → ι,
            (∏ s : Fin (k + 1),
              M (if hs : s.val = 0 then i else w ⟨s.val - 1, by omega⟩)
                (if hs' : s.val = k then mid else w ⟨s.val, by omega⟩)) * M mid j := by
      intro mid
      rw [matrix_pow_apply_eq_sum_walks M k i mid, sum_mul]
    simp_rw [hsplit]
    let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
      { toFun := fun w ↦ (w ⟨k, by omega⟩, fun r ↦ w ⟨r.val, by omega⟩)
        invFun := fun p r ↦ if hr : r.val = k then p.1 else p.2 ⟨r.val, by omega⟩
        left_inv := fun w ↦ by
          funext r
          by_cases hr : r.val = k
          · simp only [hr, ↓reduceDIte]
            congr 1
            exact Fin.ext hr.symm
          · simp [hr]
        right_inv := fun ⟨mid, w⟩ ↦ by
          ext
          · simp
          · rename_i r
            have hne : r.val ≠ k := Nat.ne_of_lt r.isLt
            simp [hne] }
    rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin k → ι) ↦
      (∏ s : Fin (k + 1),
        M (if hs : s.val = 0 then i else p.2 ⟨s.val - 1, by omega⟩)
          (if hs' : s.val = k then p.1 else p.2 ⟨s.val, by omega⟩)) * M p.1 j)]
    rw [← e.sum_comp]
    refine sum_congr rfl fun w _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (fun (a b : ℝ) ↦ a * b) (Finset.prod_congr rfl fun s _ ↦ ?_) ?_
    · have hne : s.val ≠ k + 1 := by omega
      simp only [Fin.val_castSucc, hne, ↓reduceDIte, e, Equiv.coe_fn_mk]
      congr 1
      split_ifs with hk
      · exact congrArg w (Fin.ext hk.symm)
      · rfl
    · simp only [Fin.val_last, ↓reduceDIte, e, Equiv.coe_fn_mk]
      have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hne0, ↓reduceDIte]
      rfl

/-- **Closed-walk expansion of `trace (M ^ ℓ)`** for any `ℓ ≥ 1`:
`trace (M ^ ℓ) = ∑ w : Fin ℓ → ι, ∏ s : Fin ℓ, M (w s) (w ⟨(s.val + 1) % ℓ, ...⟩)`. -/
theorem trace_pow_eq_sum_closedWalks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (M ^ ℓ).trace =
      ∑ w : Fin ℓ → ι,
        ∏ s : Fin ℓ, M (w s) (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, matrix_pow_apply_eq_sum_walks M k]
  let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
    { toFun := fun w ↦ (w 0, fun r ↦ w r.succ)
      invFun := fun p r ↦ Fin.cases p.1 p.2 r
      left_inv := fun w ↦ by
        funext r
        refine Fin.cases rfl (fun _ ↦ rfl) r
      right_inv := fun ⟨i, w⟩ ↦ by
        ext
        · rfl
        · rfl }
  rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin k → ι) ↦
    ∏ s : Fin (k + 1),
      M (if hs : s.val = 0 then p.1 else p.2 ⟨s.val - 1, by omega⟩)
        (if hs' : s.val = k then p.1 else p.2 ⟨s.val, by omega⟩))]
  rw [← e.sum_comp]
  refine sum_congr rfl fun w _ ↦ ?_
  refine prod_congr rfl fun s _ ↦ ?_
  congr 1
  · by_cases h0 : s.val = 0
    · simp only [h0, ↓reduceDIte, e, Equiv.coe_fn_mk]
      exact congrArg w (Fin.ext h0.symm)
    · simp only [h0, ↓reduceDIte, e, Equiv.coe_fn_mk]
      exact congrArg w (Fin.ext (by change (s.val - 1) + 1 = s.val; omega))
  · by_cases hk : s.val = k
    · simp only [hk, ↓reduceDIte, e, Equiv.coe_fn_mk]
      exact congrArg w (Fin.ext (by change 0 = (k + 1) % (k + 1); simp [Nat.mod_self]))
    · simp only [hk, ↓reduceDIte, e, Equiv.coe_fn_mk]
      have hlt : s.val + 1 < k + 1 := by omega
      exact congrArg w (Fin.ext (by
        change s.val + 1 = (s.val + 1) % (k + 1)
        exact (Nat.mod_eq_of_lt hlt).symm))

/-- **Markov's inequality over a finite `PMF`**: if `0 ≤ X b` for all `b` and `0 < t`, then
`Pr_{b ~ D}[t ≤ X b] ≤ (∑ b, (D b).toReal * X b) / t`. -/
theorem pmf_prob_ge_le_expect_div {α : Type*} [Fintype α] (D : PMF α)
    {X : α → ℝ} (hX : ∀ a, 0 ≤ X a) {t : ℝ} (ht : 0 < t) :
    (D.toOuterMeasure {a | t ≤ X a}).toReal ≤ (∑ a, (D a).toReal * X a) / t := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite, le_div_iff₀ ht, sum_mul]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases ha : t ≤ X a
  · simp only [Set.mem_ofPred_eq, ha, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_left ha ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, ha, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hX a)

/-- **Strict Markov's inequality over a finite `PMF`**: if `0 ≤ X b` for all `b` and `0 < t`, then
`Pr_{b ~ D}[t < X b] ≤ (∑ b, (D b).toReal * X b) / t`. -/
theorem pmf_prob_gt_le_expect_div {α : Type*} [Fintype α] (D : PMF α)
    {X : α → ℝ} (hX : ∀ a, 0 ≤ X a) {t : ℝ} (ht : 0 < t) :
    (D.toOuterMeasure {a | t < X a}).toReal ≤ (∑ a, (D a).toReal * X a) / t := by
  have hsub : {a | t < X a} ⊆ {a | t ≤ X a} := fun a ha ↦ le_of_lt (Set.mem_ofPred_eq.mp ha)
  have hmono : (D.toOuterMeasure {a | t < X a}).toReal ≤
      (D.toOuterMeasure {a | t ≤ X a}).toReal := by
    apply ENNReal.toReal_mono (toOuterMeasure_ne_top D _)
    exact D.toOuterMeasure.mono hsub
  exact hmono.trans (pmf_prob_ge_le_expect_div D hX ht)

/-- **Finite union bound over a `PMF`**: the probability of a finite union of events is at most
the sum of their probabilities. -/
theorem pmf_prob_biUnion_le {α ι : Type*} (D : PMF α) (s : Finset ι) (E : ι → Set α) :
    (D.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (D.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x
      simp
    rw [hunion, sum_insert ha]
    have hreal : (D.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal ≤
        (D.toOuterMeasure (E a)).toReal + (D.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le (μ := D.toOuterMeasure) _ _)
        (toOuterMeasure_ne_top D _) (toOuterMeasure_ne_top D _)
    linarith

/-- Symmetric-difference parity set of a finite list of indices: the coordinates appearing an
odd number of times in `seq : Fin L → Fin m`. -/
def oddSupport {L m : ℕ} (seq : Fin L → Fin m) : Finset (Fin m) :=
  univ.filter (fun c : Fin m ↦ Odd #{s : Fin L | seq s = c})

/-- Cardinality of `oddSupport seq` is at most `L`. -/
theorem card_oddSupport_le {L m : ℕ} (seq : Fin L → Fin m) : #(oddSupport seq) ≤ L := by
  have hsub : oddSupport seq ⊆ univ.image seq := by
    intro c hc
    have hodd := (mem_filter.mp hc).2
    have hne : ({s : Fin L | seq s = c} : Finset (Fin L)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, card_empty] at hodd
      exact Nat.not_odd_zero hodd
    obtain ⟨s, hs⟩ := hne
    exact mem_image.mpr ⟨s, mem_univ s, (mem_filter.mp hs).2⟩
  calc #(oddSupport seq) ≤ #(univ.image seq) := card_le_card hsub
    _ ≤ #(univ : Finset (Fin L)) := card_image_le
    _ = L := by simp

/-- The product of `signVal (b (seq s))` over `s : Fin L` equals the character
`chi ℝ (oddSupport seq) b`. -/
theorem prod_signVal_eq_chi_oddSupport {L m : ℕ} (seq : Fin L → Fin m) (b : Fin m → Bool) :
    (∏ s : Fin L, signVal (b (seq s))) = chi ℝ (oddSupport seq) b := by
  have hgroup : (∏ s : Fin L, signVal (b (seq s))) =
      ∏ c : Fin m, signVal (b c) ^ #{s : Fin L | seq s = c} := by
    rw [← prod_fiberwise_of_maps_to (t := (univ : Finset (Fin m)))
      (g := seq) (fun _ _ ↦ mem_univ _)]
    refine prod_congr rfl fun c _ ↦ ?_
    rw [prod_congr rfl (fun s hs ↦ by rw [(mem_filter.mp hs).2]), prod_const]
  rw [hgroup, chi_eq_prod_signVal]
  have hpow : ∀ c : Fin m,
      signVal (b c) ^ #{s : Fin L | seq s = c} =
        if c ∈ oddSupport seq then signVal (b c) else 1 := by
    intro c
    by_cases hodd : Odd #{s : Fin L | seq s = c}
    · have hmem : c ∈ oddSupport seq := mem_filter.mpr ⟨mem_univ c, hodd⟩
      rw [ite_eq_left hmem]
      obtain ⟨k, hk⟩ := hodd
      rw [hk, pow_succ, pow_mul, show signVal (b c) ^ 2 = 1 by rw [sq, signVal_mul_self],
        one_pow, one_mul]
    · have hmem : c ∉ oddSupport seq := by
        simp [oddSupport, hodd]
      rw [ite_eq_right hmem]
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨k, hk⟩ := hodd
      rw [hk, ← two_mul, pow_mul, show signVal (b c) ^ 2 = 1 by rw [sq, signVal_mul_self],
        one_pow]
  simp_rw [hpow, prod_ite_mem, univ_inter]

/-- Expectation of `∏ s : Fin L, signVal (b (seq s))` under an `L`-wise `η`-biased distribution
equals `1` if `oddSupport seq = ∅` and has magnitude at most `η` otherwise. -/
theorem abs_expect_prod_signVal_le_of_isKWiseSmallBias {L m : ℕ} {η : ℝ}
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias L η D) (seq : Fin L → Fin m)
    (hne : (oddSupport seq).Nonempty) :
    |∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin L, signVal (b (seq s))| ≤ η := by
  simp_rw [prod_signVal_eq_chi_oddSupport]
  exact hD (oddSupport seq) hne (card_oddSupport_le seq)

/-- If `oddSupport seq = ∅`, then every index in `seq` occurs at least twice, so the number of
distinct entries `#(univ.image seq)` is at most `L / 2`. -/
theorem card_image_le_div_two_of_oddSupport_empty {L m : ℕ} {seq : Fin L → Fin m}
    (hempty : oddSupport seq = ∅) : #(univ.image seq) ≤ L / 2 := by
  have hge2 : ∀ c ∈ univ.image seq, 2 ≤ #{s : Fin L | seq s = c} := by
    intro c hc
    obtain ⟨s₀, _, rfl⟩ := mem_image.mp hc
    have hpos : 0 < #{s : Fin L | seq s = seq s₀} :=
      card_pos.mpr ⟨s₀, mem_filter.mpr ⟨mem_univ s₀, rfl⟩⟩
    have hnot_odd : ¬Odd #{s : Fin L | seq s = seq s₀} := by
      intro hodd
      have hmem : seq s₀ ∈ oddSupport seq := mem_filter.mpr ⟨mem_univ _, hodd⟩
      rw [hempty] at hmem
      exact notMem_empty _ hmem
    rw [Nat.not_odd_iff_even] at hnot_odd
    obtain ⟨k, hk⟩ := hnot_odd
    omega
  have hsum : ∑ c ∈ univ.image seq, #{s : Fin L | seq s = c} = L := by
    have h := card_eq_sum_card_fiberwise (f := seq) (s := (univ : Finset (Fin L)))
      (t := univ.image seq) (fun s _ ↦ mem_image_of_mem seq (mem_univ s))
    simpa using h.symm
  have hmul : 2 * #(univ.image seq) ≤ L := by
    calc 2 * #(univ.image seq) = ∑ _c ∈ univ.image seq, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ univ.image seq, #{s : Fin L | seq s = c} := sum_le_sum hge2
      _ = L := hsum
  omega

/-- If `oddSupport seq = ∅`, then the set of first-occurrence step indices
`{s : Fin L | ∀ r < s, seq r ≠ seq s}` has cardinality at most `L / 2`. -/
theorem card_firstOccurrences_le_div_two {L m : ℕ} {seq : Fin L → Fin m}
    (hempty : oddSupport seq = ∅) :
    #{s : Fin L | ∀ r : Fin L, r < s → seq r ≠ seq s} ≤ L / 2 := by
  have hinj : Set.InjOn seq ({s : Fin L | ∀ r : Fin L, r < s → seq r ≠ seq s} :
      Finset (Fin L)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (mem_filter.mp hs₁).2
    have h2 := (mem_filter.mp hs₂).2
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact absurd heq (h2 s₁ hlt)
    · rfl
    · exact absurd heq.symm (h1 s₂ hgt)
  have hsub : (univ.filter (fun s : Fin L ↦ ∀ r : Fin L, r < s → seq r ≠ seq s)).image seq ⊆
      univ.image seq := image_subset_image (subset_univ _)
  calc #{s : Fin L | ∀ r : Fin L, r < s → seq r ≠ seq s}
      = #((univ.filter (fun s : Fin L ↦ ∀ r : Fin L, r < s → seq r ≠ seq s)).image seq) :=
        (card_image_of_injOn hinj).symm
    _ ≤ #(univ.image seq) := card_le_card hsub
    _ ≤ L / 2 := card_image_le_div_two_of_oddSupport_empty hempty

end Papers.arxiv_2507_22265
